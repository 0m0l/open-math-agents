import OMAStatements.S_oeis_a085680

namespace Stage1
export OMA.S_oeis_a085680 (Adj IsPacking a)
def dist1 (p q : ℕ × ℕ) : ℕ :=
  ((p.1 : ℤ) - q.1).natAbs + ((p.2 : ℤ) - q.2).natAbs
def PackingPairs (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 3 ≤ dist1 p q
instance : DecidablePred PackingPairs := fun P =>
  inferInstanceAs (Decidable (∀ p ∈ P, ∀ q ∈ P, p ≠ q → 3 ≤ dist1 p q))
def PT (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m) ×ˢ (Finset.range m)).filter fun p => p.1 ≤ p.2
lemma mem_PT {m : ℕ} {p : ℕ × ℕ} : p ∈ PT m ↔ p.1 ≤ p.2 ∧ p.2 < m := by
  simp only [PT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega
noncomputable def packNum (S : Finset (ℕ × ℕ)) : ℕ :=
  sSup {k : ℕ | ∃ P ⊆ S, PackingPairs P ∧ P.card = k}
lemma packNum_le_card (S : Finset (ℕ × ℕ)) : packNum S ≤ S.card := by
  unfold packNum
  apply csSup_le
  · refine ⟨0, ∅, Finset.empty_subset S, ?_, rfl⟩
    intro p hp; exact absurd hp (Finset.notMem_empty p)
  · rintro k ⟨P, hPS, -, rfl⟩
    exact Finset.card_le_card hPS
lemma le_packNum {S P : Finset (ℕ × ℕ)} (hPS : P ⊆ S) (hP : PackingPairs P) :
    P.card ≤ packNum S := by
  unfold packNum
  apply le_csSup
  · refine ⟨S.card, ?_⟩
    rintro k ⟨Q, hQS, -, rfl⟩
    exact Finset.card_le_card hQS
  · exact ⟨P, hPS, hP, rfl⟩
lemma packNum_eq_of_le {S : Finset (ℕ × ℕ)} {k : ℕ} (hk1 : k ≤ packNum S)
    (hk2 : ∀ P ⊆ S, PackingPairs P → P.card ≤ k) : packNum S = k := by
  apply le_antisymm _ hk1
  unfold packNum
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset S, fun p hp => absurd hp (Finset.notMem_empty p), rfl⟩
  · rintro m ⟨P, hPS, hP, rfl⟩
    exact hk2 P hPS hP
def pairToSet (n : ℕ) (p : ℕ × ℕ) : Finset (Fin n) :=
  if h : p.1 ≤ p.2 ∧ p.2 + 1 < n then
    {⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩}
  else ∅
lemma pairToSet_card {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ PT (n - 1)) :
    (pairToSet n p).card = 2 := by
  rw [mem_PT] at hp
  have h1 : p.1 ≤ p.2 ∧ p.2 + 1 < n := ⟨hp.1, by omega⟩
  rw [pairToSet, dif_pos h1, Finset.card_pair]
  intro heq
  have : p.1 = p.2 + 1 := congrArg Fin.val heq
  omega
lemma pairToSet_inj {n : ℕ} : Set.InjOn (pairToSet n) (PT (n - 1) : Set (ℕ × ℕ)) := by
  intro p hp q hq hpq
  rw [Finset.mem_coe, mem_PT] at hp hq
  have hp1 : p.1 ≤ p.2 ∧ p.2 + 1 < n := ⟨hp.1, by omega⟩
  have hq1 : q.1 ≤ q.2 ∧ q.2 + 1 < n := ⟨hq.1, by omega⟩
  rw [pairToSet, dif_pos hp1, pairToSet, dif_pos hq1] at hpq
  have h1 : (⟨p.1, by omega⟩ : Fin n) ∈ ({⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} : Finset (Fin n)) := by
    rw [← hpq]; exact Finset.mem_insert_self _ _
  have h2 : (⟨p.2 + 1, by omega⟩ : Fin n) ∈ ({⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} : Finset (Fin n)) := by
    rw [← hpq]; simp
  have h3 : (⟨q.1, by omega⟩ : Fin n) ∈ ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n)) := by
    rw [hpq]; exact Finset.mem_insert_self _ _
  have h4 : (⟨q.2 + 1, by omega⟩ : Fin n) ∈ ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n)) := by
    rw [hpq]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at h1 h2 h3 h4
  ext <;> omega
lemma adj_iff_dist1_one {n : ℕ} {p q : ℕ × ℕ} (hp : p ∈ PT (n - 1)) (hq : q ∈ PT (n - 1)) :
    Adj (pairToSet n p) (pairToSet n q) ↔ dist1 p q = 1 := by
  rw [mem_PT] at hp hq
  have hp1 : p.1 ≤ p.2 ∧ p.2 + 1 < n := ⟨hp.1, by omega⟩
  have hq1 : q.1 ≤ q.2 ∧ q.2 + 1 < n := ⟨hq.1, by omega⟩
  rw [pairToSet, dif_pos hp1, pairToSet, dif_pos hq1]
  constructor
  · rintro ⟨i, j, hij, hsym⟩
    have hi : i ∈ ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n)) ∨
              i ∈ ({⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} : Finset (Fin n)) := by
      have : i ∈ symmDiff ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n))
          {⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} := by rw [hsym]; exact Finset.mem_insert_self _ _
      exact (Finset.mem_symmDiff.mp this).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hj : j ∈ ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n)) ∨
              j ∈ ({⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} : Finset (Fin n)) := by
      have : j ∈ symmDiff ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n))
          {⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} := by rw [hsym]; simp
      exact (Finset.mem_symmDiff.mp this).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
    have hmem : ∀ x : Fin n,
        x ∈ ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n)) →
        x ∉ ({⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} : Finset (Fin n)) → x = i ∨ x = j := by
      intro x hx1 hx2
      have : x ∈ ({i, j} : Finset (Fin n)) := by
        rw [← hsym]; exact Finset.mem_symmDiff.mpr (Or.inl ⟨hx1, hx2⟩)
      simpa using this
    have hmem2 : ∀ x : Fin n,
        x ∈ ({⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} : Finset (Fin n)) →
        x ∉ ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n)) → x = i ∨ x = j := by
      intro x hx1 hx2
      have : x ∈ ({i, j} : Finset (Fin n)) := by
        rw [← hsym]; exact Finset.mem_symmDiff.mpr (Or.inr ⟨hx1, hx2⟩)
      simpa using this
    have h1 := hmem ⟨p.1, by omega⟩ (Finset.mem_insert_self _ _)
    have h2 := hmem ⟨p.2 + 1, by omega⟩ (by simp)
    have h3 := hmem2 ⟨q.1, by omega⟩ (Finset.mem_insert_self _ _)
    have h4 := hmem2 ⟨q.2 + 1, by omega⟩ (by simp)
    have hij' : (i : ℕ) + 1 = (j : ℕ) := hij
    have hne : i ≠ j := by intro h; rw [h] at hij'; omega
    have hi_sd : i ∈ symmDiff ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n))
        {⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} := by rw [hsym]; exact Finset.mem_insert_self _ _
    have hj_sd : j ∈ symmDiff ({⟨p.1, by omega⟩, ⟨p.2 + 1, by omega⟩} : Finset (Fin n))
        {⟨q.1, by omega⟩, ⟨q.2 + 1, by omega⟩} := by rw [hsym]; simp
    simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi_sd hj_sd
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hi hj h1 h2 h3 h4
    simp only [dist1]
    omega
  · intro hd
    simp only [dist1] at hd
    have hcases : (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨
                  ((p.1 + 1 = q.1 ∨ q.1 + 1 = p.1) ∧ p.2 = q.2) := by omega
    rcases hcases with ⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩
    · refine ⟨⟨p.2 + 1, by omega⟩, ⟨q.2 + 1, by omega⟩, by aesop, ?_⟩
      ext ⟨x, hx⟩; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · refine ⟨⟨q.2 + 1, by omega⟩, ⟨p.2 + 1, by omega⟩, by aesop, ?_⟩
      ext ⟨x, hx⟩; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · refine ⟨⟨p.1, by omega⟩, ⟨q.1, by omega⟩, by aesop, ?_⟩
      ext ⟨x, hx⟩; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    · refine ⟨⟨q.1, by omega⟩, ⟨p.1, by omega⟩, by aesop, ?_⟩
      ext ⟨x, hx⟩; simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
theorem card_two_eq_pairToSet {n : ℕ} {u : Finset (Fin n)} (hu : u.card = 2) :
    ∃ p ∈ PT (n - 1), pairToSet n p = u := by
  rcases Finset.card_eq_two.mp hu with ⟨a, b, hab, rfl⟩
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · refine ⟨(a.1, b.1 - 1), ?_, ?_⟩
    · rw [mem_PT]; have ha := a.isLt; have hb := b.isLt; simp only [Fin.lt_def] at hlt; omega
    · have ha := a.isLt; have hb := b.isLt; simp only [Fin.lt_def] at hlt
      rw [pairToSet, dif_pos ⟨by omega, by omega⟩]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  · refine ⟨(b.1, a.1 - 1), ?_, ?_⟩
    · rw [mem_PT]; have ha := a.isLt; have hb := b.isLt; simp only [Fin.lt_def] at hlt; omega
    · have ha := a.isLt; have hb := b.isLt; simp only [Fin.lt_def] at hlt
      rw [pairToSet, dif_pos ⟨by omega, by omega⟩]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
theorem packingPairs_iff_isPacking {n : ℕ} {P : Finset (ℕ × ℕ)} (hP : P ⊆ PT (n - 1)) :
    PackingPairs P ↔ IsPacking (P.image (pairToSet n)) := by
  constructor
  · intro hpack
    refine ⟨?_, ?_⟩
    · intro u hu
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      exact pairToSet_card (hP hp)
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨q, hq, rfl⟩
      have hpq : p ≠ q := fun h => huv (congrArg _ h)
      have hd : 3 ≤ dist1 p q := hpack p hp q hq hpq
      refine ⟨?_, ?_⟩
      · rw [adj_iff_dist1_one (hP hp) (hP hq)]; omega
      · rintro w hw ⟨haw, hwb⟩
        rcases card_two_eq_pairToSet hw with ⟨r, hr, rfl⟩
        rw [adj_iff_dist1_one (hP hp) hr] at haw
        rw [adj_iff_dist1_one hr (hP hq)] at hwb
        simp only [dist1] at hd haw hwb
        omega
  · rintro ⟨-, hpack⟩ p hp q hq hpq
    have hu : pairToSet n p ∈ P.image (pairToSet n) := Finset.mem_image_of_mem _ hp
    have hv : pairToSet n q ∈ P.image (pairToSet n) := Finset.mem_image_of_mem _ hq
    have huv : pairToSet n p ≠ pairToSet n q := fun h => hpq (pairToSet_inj (hP hp) (hP hq) h)
    obtain ⟨hadj, hmid⟩ := hpack _ hu _ hv huv
    rw [adj_iff_dist1_one (hP hp) (hP hq)] at hadj
    by_contra! hlt
    have hd2 : dist1 p q = 2 := by
      have : dist1 p q ≠ 0 := by simp only [dist1]; intro h0; apply hpq; ext <;> omega
      omega
    have hp' := mem_PT.mp (hP hp)
    have hq' := mem_PT.mp (hP hq)
    simp only [dist1] at hd2
    have hmid_pt : ∃ r ∈ PT (n - 1), dist1 p r = 1 ∧ dist1 r q = 1 := by
      by_cases h1 : p.1 + 2 = q.1
      · refine ⟨(p.1 + 1, p.2), mem_PT.mpr (by omega), ?_, ?_⟩ <;> simp only [dist1] <;> omega
      · by_cases h2 : q.1 + 2 = p.1
        · refine ⟨(q.1 + 1, q.2), mem_PT.mpr (by omega), ?_, ?_⟩ <;> simp only [dist1] <;> omega
        · by_cases h3 : p.2 + 2 = q.2
          · refine ⟨(q.1, p.2 + 1), mem_PT.mpr (by omega), ?_, ?_⟩ <;> simp only [dist1] <;> omega
          · by_cases h4 : q.2 + 2 = p.2
            · refine ⟨(p.1, q.2 + 1), mem_PT.mpr (by omega), ?_, ?_⟩ <;> simp only [dist1] <;> omega
            · by_cases h5 : p.1 + 1 = q.1 ∧ p.2 + 1 = q.2
              · refine ⟨(p.1, p.2 + 1), mem_PT.mpr (by omega), ?_, ?_⟩ <;> simp only [dist1] <;> omega
              · by_cases h6 : q.1 + 1 = p.1 ∧ q.2 + 1 = p.2
                · refine ⟨(q.1, q.2 + 1), mem_PT.mpr (by omega), ?_, ?_⟩ <;> simp only [dist1] <;> omega
                · by_cases h7 : p.1 + 1 = q.1 ∧ q.2 + 1 = p.2
                  · refine ⟨(p.1, q.2), mem_PT.mpr (by omega), ?_, ?_⟩ <;> simp only [dist1] <;> omega
                  · refine ⟨(q.1, p.2), mem_PT.mpr (by omega), ?_, ?_⟩ <;> simp only [dist1] <;> omega
    rcases hmid_pt with ⟨r, hr, hpr, hrq⟩
    apply hmid (pairToSet n r) (pairToSet_card hr)
    exact ⟨(adj_iff_dist1_one (hP hp) hr).mpr hpr, (adj_iff_dist1_one hr (hP hq)).mpr hrq⟩
theorem a_eq_packNum (n : ℕ) : a n = packNum (PT (n - 1)) := by
  unfold a packNum
  congr 1
  ext k
  constructor
  · rintro ⟨S, ⟨hcard, hpack⟩, rfl⟩
    let P : Finset (ℕ × ℕ) := (PT (n - 1)).filter fun p => pairToSet n p ∈ S
    have hPS : P ⊆ PT (n - 1) := Finset.filter_subset _ _
    have himg : P.image (pairToSet n) = S := by
      ext u
      simp only [Finset.mem_image, Finset.mem_filter, P]
      constructor
      · rintro ⟨p, ⟨-, hpS⟩, rfl⟩; exact hpS
      · intro hu
        rcases card_two_eq_pairToSet (hcard u hu) with ⟨p, hp, rfl⟩
        exact ⟨p, ⟨hp, hu⟩, rfl⟩
    refine ⟨P, hPS, (packingPairs_iff_isPacking hPS).mpr ?_, ?_⟩
    · rw [himg]; exact ⟨hcard, hpack⟩
    · rw [← himg, Finset.card_image_of_injOn (pairToSet_inj.mono hPS)]
  · rintro ⟨P, hPS, hP, rfl⟩
    refine ⟨P.image (pairToSet n), (packingPairs_iff_isPacking hPS).mp hP, ?_⟩
    exact Finset.card_image_of_injOn (pairToSet_inj.mono hPS)
def f5 (p : ℕ × ℕ) : ℕ := (p.1 + 2 * p.2) % 5
lemma f5_ne_of_dist1_le_two {p q : ℕ × ℕ} (hpq : p ≠ q) (hd : dist1 p q ≤ 2) :
    f5 p ≠ f5 q := by
  simp only [dist1] at hd
  simp only [f5]
  have h1 : p.1 ≠ q.1 ∨ p.2 ≠ q.2 := by
    by_contra! h
    exact hpq (Prod.ext h.1 h.2)
  have hd_cases :
      ((p.1 : ℤ) - q.1 = 0 ∧ ((p.2 : ℤ) - q.2 = 1 ∨ (p.2 : ℤ) - q.2 = -1 ∨
        (p.2 : ℤ) - q.2 = 2 ∨ (p.2 : ℤ) - q.2 = -2)) ∨
      (((p.1 : ℤ) - q.1 = 1 ∨ (p.1 : ℤ) - q.1 = -1) ∧ ((p.2 : ℤ) - q.2 = 0 ∨
        (p.2 : ℤ) - q.2 = 1 ∨ (p.2 : ℤ) - q.2 = -1)) ∨
      (((p.1 : ℤ) - q.1 = 2 ∨ (p.1 : ℤ) - q.1 = -2) ∧ (p.2 : ℤ) - q.2 = 0) := by
    omega
  intro hmod
  have h5 : (5 : ℤ) ∣ ((p.1 : ℤ) - q.1) + 2 * ((p.2 : ℤ) - q.2) := by
    have : ((p.1 + 2 * p.2 : ℕ) : ℤ) % 5 = ((q.1 + 2 * q.2 : ℕ) : ℤ) % 5 := by exact_mod_cast hmod
    omega
  rcases hd_cases with ⟨h0, h2 | h2 | h2 | h2⟩ | ⟨h0 | h0, h2 | h2 | h2⟩ | ⟨h0 | h0, h2⟩ <;>
    simp only [h0, h2] at h5 <;> norm_num at h5
lemma strip_card (k c : ℕ) (hc : c < 5) :
    ((PT (k + 5) \ PT k).filter (fun p => f5 p = c)).card = k + 3 := by
  have hpart : (PT (k + 5) \ PT k).filter (fun p => f5 p = c) =
      (((Finset.range k) ×ˢ (Finset.Ico k (k + 5))).filter (fun p => f5 p = c)) ∪
      (((Finset.Ico k (k + 5)) ×ˢ (Finset.Ico k (k + 5))).filter (fun p => p.1 ≤ p.2 ∧ f5 p = c)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, mem_PT, Finset.mem_product,
      Finset.mem_range, Finset.mem_Ico]
    omega
  rw [hpart, Finset.card_union_of_disjoint]
  · have hleft : (((Finset.range k) ×ˢ (Finset.Ico k (k + 5))).filter (fun p => f5 p = c)).card = k := by
      have himg : ((Finset.range k).image (fun i => (i, k + (3 * c + 2 * i + 4 * k) % 5))) =
          ((Finset.range k) ×ˢ (Finset.Ico k (k + 5))).filter (fun p => f5 p = c) := by
        ext ⟨i, j⟩
        rw [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
        simp only [Prod.ext_iff, f5]
        constructor
        · rintro ⟨a, ha, rfl, rfl⟩
          refine ⟨⟨Finset.mem_range.mp ha, ⟨by omega, by omega⟩⟩, ?_⟩
          omega
        · rintro ⟨⟨hi, hj1, hj2⟩, hf⟩
          refine ⟨i, Finset.mem_range.mpr hi, rfl, ?_⟩
          omega
      rw [← himg, Finset.card_image_of_injOn]
      · exact Finset.card_range k
      · intro a _ b _ hab; exact (Prod.ext_iff.mp hab).1
    have hright : (((Finset.Ico k (k + 5)) ×ˢ (Finset.Ico k (k + 5))).filter
        (fun p => p.1 ≤ p.2 ∧ f5 p = c)).card = 3 := by
      let S0 := (((Finset.range 5) ×ˢ (Finset.range 5)).filter
        (fun p => p.1 ≤ p.2 ∧ (p.1 + 2 * p.2 + 3 * (k % 5)) % 5 = c))
      have himg : S0.image (fun p => (k + p.1, k + p.2)) =
          ((Finset.Ico k (k + 5)) ×ˢ (Finset.Ico k (k + 5))).filter (fun p => p.1 ≤ p.2 ∧ f5 p = c) := by
        ext ⟨i, j⟩
        rw [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
        simp only [S0, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.ext_iff, f5]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hab, hmod⟩, rfl, rfl⟩
          refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_⟩
          omega
        · rintro ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hij, hf⟩
          refine ⟨(i - k, j - k), ⟨⟨by omega, by omega⟩, by omega, ?_⟩, by omega, by omega⟩
          omega
      rw [← himg, Finset.card_image_of_injOn]
      · have hS0 : ∀ r < 5, ∀ c' < 5,
            ((((Finset.range 5) ×ˢ (Finset.range 5)).filter
              (fun p => p.1 ≤ p.2 ∧ (p.1 + 2 * p.2 + 3 * r) % 5 = c')).card = 3) := by
          decide
        exact hS0 (k % 5) (Nat.mod_lt k (by omega)) c hc
      · intro p _ q _ hpq; simp only [Prod.ext_iff] at hpq; ext <;> omega
    rw [hleft, hright]
  · rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico] at h1 h2
    omega
lemma f5_pt_step (k c : ℕ) (hc : c < 5) :
    ((PT (k + 5)).filter (fun p => f5 p = c)).card =
      ((PT k).filter (fun p => f5 p = c)).card + k + 3 := by
  have hsub : PT k ⊆ PT (k + 5) := by
    intro p hp; rw [mem_PT] at hp ⊢; omega
  have hdisj : Disjoint ((PT k).filter (fun p => f5 p = c)) ((PT (k + 5) \ PT k).filter (fun p => f5 p = c)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_sdiff] at h1 h2
    exact h2.1.2 h1.1
  have hunion : (PT (k + 5)).filter (fun p => f5 p = c) =
      ((PT k).filter (fun p => f5 p = c)) ∪ ((PT (k + 5) \ PT k).filter (fun p => f5 p = c)) := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨hp, hf⟩
      by_cases hk : p ∈ PT k
      · exact Or.inl ⟨hk, hf⟩
      · exact Or.inr ⟨⟨hp, hk⟩, hf⟩
    · rintro (⟨hk, hf⟩ | ⟨⟨hp, -⟩, hf⟩)
      · exact ⟨hsub hk, hf⟩
      · exact ⟨hp, hf⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, strip_card k c hc]
  omega
lemma f5_pt_card_t1 (q : ℕ) :
    10 * ((PT (5 * q + 1)).filter (fun p => f5 p = 1)).card + 2 = (5 * q + 1) ^ 2 + (5 * q + 1) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hstep := f5_pt_step (5 * q + 1) 1 (by omega)
    have heq : 5 * (q + 1) + 1 = 5 * q + 1 + 5 := by omega
    rw [heq, hstep]
    linarith
lemma f5_pt_card_t2 (q : ℕ) :
    10 * ((PT (5 * q + 2)).filter (fun p => f5 p = 2)).card = (5 * q + 2) ^ 2 + (5 * q + 2) + 4 := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hstep := f5_pt_step (5 * q + 2) 2 (by omega)
    have heq : 5 * (q + 1) + 2 = 5 * q + 2 + 5 := by omega
    rw [heq, hstep]
    linarith
lemma f5_pt_card_t3 (q : ℕ) :
    10 * ((PT (5 * q + 3)).filter (fun p => f5 p = 2)).card + 2 = (5 * q + 3) ^ 2 + (5 * q + 3) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hstep := f5_pt_step (5 * q + 3) 2 (by omega)
    have heq : 5 * (q + 1) + 3 = 5 * q + 3 + 5 := by omega
    rw [heq, hstep]
    linarith
lemma f5_pt_card_t4 (q : ℕ) :
    10 * ((PT (5 * q + 4)).filter (fun p => f5 p = 2)).card = (5 * q + 4) ^ 2 + (5 * q + 4) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hstep := f5_pt_step (5 * q + 4) 2 (by omega)
    have heq : 5 * (q + 1) + 4 = 5 * q + 4 + 5 := by omega
    rw [heq, hstep]
    linarith
lemma f5_pt_card_t0 (q : ℕ) :
    10 * ((PT (5 * q)).filter (fun p => f5 p = 3)).card = (5 * q) ^ 2 + (5 * q) := by
  induction q with
  | zero => decide
  | succ q ih =>
    have hstep := f5_pt_step (5 * q) 3 (by omega)
    have heq : 5 * (q + 1) = 5 * q + 5 := by omega
    rw [heq, hstep]
    linarith
def formula (n : ℕ) : ℕ :=
  if n % 5 = 0 ∨ n % 5 = 1 then (n ^ 2 - n + 20) / 10
  else if n % 5 = 2 ∨ n % 5 = 4 then (n ^ 2 - n + 18) / 10
  else (n ^ 2 - n + 14) / 10
lemma lower_small :
    1 ≤ a 2 ∧ 1 ≤ a 3 ∧ 2 ≤ a 4 ∧ 3 ≤ a 5 ∧ 4 ≤ a 6 ∧ 6 ≤ a 7 ∧ 7 ≤ a 8 ∧ 9 ≤ a 9 := by
  simp only [a_eq_packNum]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by decide) (le_packNum (P := {(0,0)}) (by decide) (by decide))
  · exact le_trans (by decide) (le_packNum (P := {(0,0)}) (by decide) (by decide))
  · exact le_trans (by decide) (le_packNum (P := {(0,0),(1,2)}) (by decide) (by decide))
  · exact le_trans (by decide) (le_packNum (P := {(0,0),(1,2),(3,3)}) (by decide) (by decide))
  · exact le_trans (by decide) (le_packNum (P := {(0,0),(1,2),(3,3),(0,4)}) (by decide) (by decide))
  · exact le_trans (by decide) (le_packNum (P := {(0,0),(1,2),(3,3),(0,4),(2,5),(5,5)}) (by decide) (by decide))
  · exact le_trans (by decide) (le_packNum (P := {(0,0),(1,2),(3,3),(0,4),(4,5),(1,6),(6,6)}) (by decide) (by decide))
  · exact le_trans (by decide) (le_packNum (P := {(0,0),(1,2),(3,3),(0,4),(2,5),(5,5),(0,7),(3,7),(6,7)}) (by decide) (by decide))
lemma dist1_comm (p q : ℕ × ℕ) : dist1 p q = dist1 q p := by
  simp only [dist1]; omega
lemma packing_patch {m c : ℕ} (rm add : Finset (ℕ × ℕ))
    (hadd_pack : PackingPairs add)
    (hpatch : ∀ p ∈ add, ∀ q ∈ PT m, f5 q = c → q ∉ rm → dist1 p q ≤ 2 → False) :
    PackingPairs (((PT m).filter (fun p => f5 p = c) \ rm) ∪ add) := by
  intro p hp q hq hpq
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter] at hp hq
  rcases hp with ⟨⟨hpPT, hpf⟩, hprm⟩ | hp_add
  · rcases hq with ⟨⟨hqPT, hqf⟩, hqrm⟩ | hq_add
    · by_contra! hlt
      exact f5_ne_of_dist1_le_two hpq (by omega) (hpf.trans hqf.symm)
    · by_contra! hlt
      exact hpatch q hq_add p hpPT hpf hprm (by rw [dist1_comm]; omega)
  · rcases hq with ⟨⟨hqPT, hqf⟩, hqrm⟩ | hq_add
    · by_contra! hlt
      exact hpatch p hp_add q hqPT hqf hqrm (by omega)
    · exact hadd_pack p hp_add q hq_add hpq
lemma pack_patch_bound {m c : ℕ} (rm add : Finset (ℕ × ℕ))
    (hadd_sub : add ⊆ PT m)
    (hadd_pack : PackingPairs add)
    (hpatch : ∀ p ∈ add, ∀ q ∈ PT m, f5 q = c → q ∉ rm → dist1 p q ≤ 2 → False)
    (hrm_sub : rm ⊆ (PT m).filter (fun p => f5 p = c))
    (hdisj : Disjoint ((PT m).filter (fun p => f5 p = c) \ rm) add) :
    ((PT m).filter (fun p => f5 p = c)).card - rm.card + add.card ≤ packNum (PT m) := by
  have hsub : ((PT m).filter (fun p => f5 p = c) \ rm) ∪ add ⊆ PT m := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter] at hp
    rcases hp with ⟨⟨hp, -⟩, -⟩ | hp
    · exact hp
    · exact hadd_sub hp
  have hcard : (((PT m).filter (fun p => f5 p = c) \ rm) ∪ add).card =
      ((PT m).filter (fun p => f5 p = c)).card - rm.card + add.card := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hrm_sub]
  rw [← hcard]
  exact le_packNum hsub (packing_patch rm add hadd_pack hpatch)
lemma packingPairs_union_disjoint {A B : Finset (ℕ × ℕ)} (hA : PackingPairs A) (hB : PackingPairs B)
    (hAB : ∀ p ∈ A, ∀ q ∈ B, 3 ≤ dist1 p q) : PackingPairs (A ∪ B) := by
  intro p hp q hq hpq
  simp only [Finset.mem_union] at hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hA p hp q hq hpq
  · exact hAB p hp q hq
  · rw [dist1_comm]; exact hAB q hq p hp
  · exact hB p hp q hq hpq
lemma patch_near_zero (c : ℕ) (rm addF : Finset (ℕ × ℕ))
    (hdec : ∀ p ∈ addF, ∀ q ∈ PT 9, f5 q = c → q ∉ rm → dist1 p q ≤ 2 → False)
    (haddF_small : ∀ p ∈ addF, p.2 ≤ 6) :
    ∀ p ∈ addF, ∀ q ∈ PT m, f5 q = c → q ∉ rm → dist1 p q ≤ 2 → False := by
  intro p hp q hq hqf hqrm hd
  apply hdec p hp q _ hqf hqrm hd
  rw [mem_PT] at hq ⊢
  have hps := haddF_small p hp
  simp only [dist1] at hd
  omega
lemma patch_diag_last (m c : ℕ) (hm : 3 ≤ m) (hf : f5 (m - 1, m - 1) ≠ c)
    (h1 : f5 (m - 2, m - 1) ≠ c) (h2 : f5 (m - 3, m - 1) ≠ c) (h3 : f5 (m - 2, m - 2) ≠ c) :
    ∀ q ∈ PT m, f5 q = c → dist1 (m - 1, m - 1) q ≤ 2 → False := by
  intro q hq hqf hd
  rw [mem_PT] at hq
  simp only [dist1] at hd
  have hcases : (q.1 = m - 1 ∧ q.2 = m - 1) ∨ (q.1 = m - 2 ∧ q.2 = m - 1) ∨
      (q.1 = m - 3 ∧ q.2 = m - 1) ∨ (q.1 = m - 2 ∧ q.2 = m - 2) := by omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [show q = (m - 1, m - 1) from Prod.ext h1 h2] at hqf; contradiction
  · rw [show q = (m - 2, m - 1) from Prod.ext h1 h2] at hqf; contradiction
  · rw [show q = (m - 3, m - 1) from Prod.ext h1 h2] at hqf; contradiction
  · rw [show q = (m - 2, m - 2) from Prod.ext h1 h2] at hqf; contradiction
lemma patch_shift_5q (q : ℕ) (hq1 : 1 ≤ q) :
    ∀ p ∈ ({(5 * q, 5 * q + 3), (5 * q + 1, 5 * q + 1), (5 * q + 3, 5 * q + 3)} : Finset (ℕ × ℕ)),
      ∀ r ∈ PT (5 * q + 4), f5 r = 2 →
        r ∉ ({(5 * q + 1, 5 * q + 3), (5 * q, 5 * q + 1)} : Finset (ℕ × ℕ)) →
        dist1 p r ≤ 2 → False := by
  have hdec : ∀ a b : Fin 9, (a.1 = 5 ∧ b.1 = 8) ∨ (a.1 = 6 ∧ b.1 = 6) ∨ (a.1 = 8 ∧ b.1 = 8) →
      ∀ c d : Fin 9, c.1 ≤ d.1 → f5 (c.1, d.1) = 2 →
        ¬ (c.1 = 6 ∧ d.1 = 8) → ¬ (c.1 = 5 ∧ d.1 = 6) →
        dist1 (a.1, b.1) (c.1, d.1) ≤ 2 → False := by decide
  intro p hp r hr hrf hrrm hd
  rw [mem_PT] at hr
  simp only [dist1] at hd
  have hbound : 5 * (q - 1) + 3 ≤ r.1 ∧ r.1 ≤ 5 * (q - 1) + 8 ∧
      5 * (q - 1) + 3 ≤ r.2 ∧ r.2 ≤ 5 * (q - 1) + 8 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> omega
  let c := r.1 - 5 * (q - 1)
  let d := r.2 - 5 * (q - 1)
  have hrc : r.1 = 5 * (q - 1) + c := by omega
  have hrd : r.2 = 5 * (q - 1) + d := by omega
  have hc9 : c < 9 := by omega
  have hd9 : d < 9 := by omega
  have hcd : c ≤ d := by omega
  have hf_eq : f5 (c, d) = 2 := by
    have hf_orig : f5 r = 2 := hrf
    simp only [f5] at hf_orig ⊢
    rw [hrc, hrd] at hf_orig
    have hmod : (5 * (q - 1) + c + 2 * (5 * (q - 1) + d)) % 5 = (c + 2 * d) % 5 := by
      have hre : 5 * (q - 1) + c + 2 * (5 * (q - 1) + d) = (c + 2 * d) + 5 * (3 * (q - 1)) := by ring
      rw [hre, Nat.add_mul_mod_self_left]
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hrrm
  have hnot1 : ¬ (c = 6 ∧ d = 8) := by
    intro ⟨hc, hd'⟩; apply hrrm; left; apply Prod.ext <;> omega
  have hnot2 : ¬ (c = 5 ∧ d = 6) := by
    intro ⟨hc, hd'⟩; apply hrrm; right; apply Prod.ext <;> omega
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl
  · exact hdec ⟨5, by omega⟩ ⟨8, by omega⟩ (Or.inl ⟨rfl, rfl⟩) ⟨c, hc9⟩ ⟨d, hd9⟩
      hcd hf_eq hnot1 hnot2 (by simp only [dist1]; omega)
  · exact hdec ⟨6, by omega⟩ ⟨6, by omega⟩ (Or.inr (Or.inl ⟨rfl, rfl⟩)) ⟨c, hc9⟩ ⟨d, hd9⟩
      hcd hf_eq hnot1 hnot2 (by simp only [dist1]; omega)
  · exact hdec ⟨8, by omega⟩ ⟨8, by omega⟩ (Or.inr (Or.inr ⟨rfl, rfl⟩)) ⟨c, hc9⟩ ⟨d, hd9⟩
      hcd hf_eq hnot1 hnot2 (by simp only [dist1]; omega)
lemma lower_ge_10 {n : ℕ} (hn : 10 ≤ n) : formula n ≤ a n := by
  rw [a_eq_packNum]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
  rw [hm_sub]
  have hm9 : 9 ≤ m := by omega
  have hnum_eq : (m + 1) ^ 2 - (m + 1) = m ^ 2 + m := by
    have hle : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    zify [hle]; ring
  have hmod5 : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hmod5 with h0 | h1 | h2 | h3 | h4
  · obtain ⟨q, hq⟩ : ∃ q, m = 5 * q := ⟨m / 5, by omega⟩
    subst hq
    have hq2 : 2 ≤ q := by omega
    let rm : Finset (ℕ × ℕ) := {(0, 4), (1, 1), (1, 6), (2, 3), (3, 5)}
    let addF : Finset (ℕ × ℕ) := {(0, 0), (0, 3), (0, 6), (2, 2), (2, 5), (4, 4)}
    let add : Finset (ℕ × ℕ) := addF ∪ {(5 * q - 1, 5 * q - 1)}
    have hadd_pack : PackingPairs add := by
      refine packingPairs_union_disjoint (by decide) (fun p hp q' hq' hpq => ?_) (fun p hp q' hq' => ?_)
      · simp only [Finset.mem_singleton] at hp hq'; exact absurd (hp.trans hq'.symm) hpq
      · simp only [addF, Finset.mem_insert, Finset.mem_singleton] at hp hq'
        rcases hq' with rfl
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [dist1] <;> omega
    have hpatchF := patch_near_zero (m := 5 * q) 3 rm addF (by decide) (by decide)
    have hpatchL := patch_diag_last (5 * q) 3 (by omega)
      (by simp only [f5]; omega) (by simp only [f5]; omega)
      (by simp only [f5]; omega) (by simp only [f5]; omega)
    have hle := pack_patch_bound (m := 5 * q) (c := 3) rm add
      (by intro p hp; simp only [add, addF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> rw [mem_PT] <;> omega)
      hadd_pack
      (by intro p hp q' hq' hqf hqrm hd
          simp only [add, Finset.mem_union, Finset.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hpatchF p hp q' hq' hqf hqrm hd
          · exact hpatchL q' hq' hqf hd)
      (by intro p hp; simp only [rm, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl <;>
            (rw [Finset.mem_filter, mem_PT]; exact ⟨⟨by omega, by omega⟩, by decide⟩))
      (by rw [Finset.disjoint_left]; intro p h1 h2
          rw [Finset.mem_sdiff, Finset.mem_filter, mem_PT] at h1; simp only [f5] at h1
          simp only [add, addF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with (rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> omega)
    have hrm_c : rm.card = 5 := by decide
    have haddF_c : addF.card = 6 := by decide
    have hadd_c : add.card = 7 := by
      rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [addF, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h1 h2; omega),
        haddF_c, Finset.card_singleton]
    have hf5 := f5_pt_card_t0 q
    have hge5 : 5 ≤ ((PT (5 * q)).filter (fun p => f5 p = 3)).card := by nlinarith
    simp only [formula]
    have hnmod : (5 * q + 1) % 5 = 1 := by omega
    simp only [hnmod, hnum_eq]
    exact Nat.div_le_of_le_mul (by omega)
  · obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 1 := ⟨m / 5, by omega⟩
    subst hq
    have hq2 : 2 ≤ q := by omega
    let rm : Finset (ℕ × ℕ) := ∅
    let addF : Finset (ℕ × ℕ) := {(0, 0)}
    let add : Finset (ℕ × ℕ) := addF ∪ {(5 * q, 5 * q)}
    have hadd_pack : PackingPairs add := by
      refine packingPairs_union_disjoint (by decide) (fun p hp q' hq' hpq => ?_) (fun p hp q' hq' => ?_)
      · simp only [Finset.mem_singleton] at hp hq'; exact absurd (hp.trans hq'.symm) hpq
      · simp only [addF, Finset.mem_singleton] at hp hq'
        rcases hp with rfl; rcases hq' with rfl; simp only [dist1]; omega
    have hpatchF := patch_near_zero (m := 5 * q + 1) 1 rm addF (by decide) (by decide)
    have hpatchL := patch_diag_last (5 * q + 1) 1 (by omega)
      (by simp only [f5]; omega) (by simp only [f5]; omega)
      (by simp only [f5]; omega) (by simp only [f5]; omega)
    have hle := pack_patch_bound (m := 5 * q + 1) (c := 1) rm add
      (by intro p hp; simp only [add, addF, Finset.mem_union, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;> rw [mem_PT] <;> omega)
      hadd_pack
      (by intro p hp q' hq' hqf hqrm hd
          simp only [add, Finset.mem_union, Finset.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hpatchF p hp q' hq' hqf hqrm hd
          · exact hpatchL q' hq' hqf hd)
      (Finset.empty_subset _)
      (by rw [Finset.disjoint_left]; intro p h1 h2
          rw [Finset.mem_sdiff, Finset.mem_filter, mem_PT] at h1; simp only [f5] at h1
          simp only [add, addF, Finset.mem_union, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl <;> omega)
    have hrm_c : rm.card = 0 := rfl
    have hadd_c : add.card = 2 := by
      rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [addF, Finset.mem_singleton, Prod.ext_iff] at h1 h2; omega)]
      simp [addF]
    have hf5 := f5_pt_card_t1 q
    simp only [formula]
    have hnmod : (5 * q + 1 + 1) % 5 = 2 := by omega
    simp only [hnmod, hnum_eq, ↓reduceIte, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, or_false]
    exact Nat.div_le_of_le_mul (by omega)
  · obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 2 := ⟨m / 5, by omega⟩
    subst hq
    have hq2 : 2 ≤ q := by omega
    let rm : Finset (ℕ × ℕ) := {(0, 1), (1, 3)}
    let add : Finset (ℕ × ℕ) := {(0, 0), (0, 3), (2, 2)}
    have hpatchF := patch_near_zero (m := 5 * q + 2) 2 rm add (by decide) (by decide)
    have hle := pack_patch_bound (m := 5 * q + 2) (c := 2) rm add
      (by intro p hp; simp only [add, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl | rfl <;> rw [mem_PT] <;> omega)
      (by decide)
      hpatchF
      (by intro p hp; simp only [rm, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;>
            (rw [Finset.mem_filter, mem_PT]; exact ⟨⟨by omega, by omega⟩, by decide⟩))
      (by rw [Finset.disjoint_left]; intro p h1 h2
          rw [Finset.mem_sdiff, Finset.mem_filter, mem_PT] at h1; simp only [f5] at h1
          simp only [add, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with rfl | rfl | rfl <;> omega)
    have hrm_c : rm.card = 2 := by decide
    have hadd_c : add.card = 3 := by decide
    have hf5 := f5_pt_card_t2 q
    have hge2 : 2 ≤ ((PT (5 * q + 2)).filter (fun p => f5 p = 2)).card := by nlinarith
    simp only [formula]
    have hnmod : (5 * q + 2 + 1) % 5 = 3 := by omega
    simp only [hnmod, hnum_eq, ↓reduceIte, Nat.reduceEqDiff, or_self]
    exact Nat.div_le_of_le_mul (by omega)
  · obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 3 := ⟨m / 5, by omega⟩
    subst hq
    have hq2 : 2 ≤ q := by omega
    let rm : Finset (ℕ × ℕ) := {(0, 1), (1, 3)}
    let addF : Finset (ℕ × ℕ) := {(0, 0), (0, 3), (2, 2)}
    let add : Finset (ℕ × ℕ) := addF ∪ {(5 * q + 2, 5 * q + 2)}
    have hadd_pack : PackingPairs add := by
      refine packingPairs_union_disjoint (by decide) (fun p hp q' hq' hpq => ?_) (fun p hp q' hq' => ?_)
      · simp only [Finset.mem_singleton] at hp hq'; exact absurd (hp.trans hq'.symm) hpq
      · simp only [addF, Finset.mem_insert, Finset.mem_singleton] at hp hq'
        rcases hq' with rfl; rcases hp with rfl | rfl | rfl <;> simp only [dist1] <;> omega
    have hpatchF := patch_near_zero (m := 5 * q + 3) 2 rm addF (by decide) (by decide)
    have hpatchL := patch_diag_last (5 * q + 3) 2 (by omega)
      (by simp only [f5]; omega) (by simp only [f5]; omega)
      (by simp only [f5]; omega) (by simp only [f5]; omega)
    have hle := pack_patch_bound (m := 5 * q + 3) (c := 2) rm add
      (by intro p hp; simp only [add, addF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with (rfl | rfl | rfl) | rfl <;> rw [mem_PT] <;> omega)
      hadd_pack
      (by intro p hp q' hq' hqf hqrm hd
          simp only [add, Finset.mem_union, Finset.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hpatchF p hp q' hq' hqf hqrm hd
          · exact hpatchL q' hq' hqf hd)
      (by intro p hp; simp only [rm, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with rfl | rfl <;>
            (rw [Finset.mem_filter, mem_PT]; exact ⟨⟨by omega, by omega⟩, by decide⟩))
      (by rw [Finset.disjoint_left]; intro p h1 h2
          rw [Finset.mem_sdiff, Finset.mem_filter, mem_PT] at h1; simp only [f5] at h1
          simp only [add, addF, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with (rfl | rfl | rfl) | rfl <;> omega)
    have hrm_c : rm.card = 2 := by decide
    have haddF_c : addF.card = 3 := by decide
    have hadd_c : add.card = 4 := by
      rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [addF, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h1 h2; omega),
        haddF_c, Finset.card_singleton]
    have hf5 := f5_pt_card_t3 q
    have hge2 : 2 ≤ ((PT (5 * q + 3)).filter (fun p => f5 p = 2)).card := by nlinarith
    simp only [formula]
    have hnmod : (5 * q + 3 + 1) % 5 = 4 := by omega
    simp only [hnmod, hnum_eq, ↓reduceIte, Nat.reduceEqDiff, false_or, or_true]
    exact Nat.div_le_of_le_mul (by omega)
  · obtain ⟨q, hq⟩ : ∃ q, m = 5 * q + 4 := ⟨m / 5, by omega⟩
    subst hq
    have hq1 : 1 ≤ q := by omega
    let rmF : Finset (ℕ × ℕ) := {(0, 1), (1, 3)}
    let rmR : Finset (ℕ × ℕ) := {(5 * q + 1, 5 * q + 3), (5 * q, 5 * q + 1)}
    let rm : Finset (ℕ × ℕ) := rmF ∪ rmR
    let addF : Finset (ℕ × ℕ) := {(0, 0), (0, 3), (2, 2)}
    let addR : Finset (ℕ × ℕ) := {(5 * q, 5 * q + 3), (5 * q + 1, 5 * q + 1), (5 * q + 3, 5 * q + 3)}
    let add : Finset (ℕ × ℕ) := addF ∪ addR
    have haddR_pack : PackingPairs addR := by
      intro p hp q' hq' hpq
      simp only [addR, Finset.mem_insert, Finset.mem_singleton] at hp hq'
      rcases hp with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl
      · exact absurd rfl hpq
      · simp only [dist1]; omega
      · simp only [dist1]; omega
      · simp only [dist1]; omega
      · exact absurd rfl hpq
      · simp only [dist1]; omega
      · simp only [dist1]; omega
      · simp only [dist1]; omega
      · exact absurd rfl hpq
    have hadd_pack : PackingPairs add := by
      refine packingPairs_union_disjoint (by decide) haddR_pack (fun p hp q' hq' => ?_)
      simp only [addF, addR, Finset.mem_insert, Finset.mem_singleton] at hp hq'
      rcases hp with rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl <;> simp only [dist1] <;> omega
    have hpatchF := patch_near_zero (m := 5 * q + 4) 2 rmF addF (by decide) (by decide)
    have hpatchR := patch_shift_5q q hq1
    have hle := pack_patch_bound (m := 5 * q + 4) (c := 2) rm add
      (by intro p hp; simp only [add, addF, addR, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
          rcases hp with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> rw [mem_PT] <;> omega)
      hadd_pack
      (by intro p hp q' hq' hqf hqrm hd
          simp only [add, Finset.mem_union] at hp
          simp only [rm, Finset.mem_union, not_or] at hqrm
          rcases hp with hp | hp
          · exact hpatchF p hp q' hq' hqf hqrm.1 hd
          · exact hpatchR p hp q' hq' hqf hqrm.2 hd)
      (by intro p hp; simp only [rm, rmF, rmR, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hp
          rw [Finset.mem_filter, mem_PT]
          rcases hp with (rfl | rfl) | (rfl | rfl)
          · exact ⟨⟨by omega, by omega⟩, by decide⟩
          · exact ⟨⟨by omega, by omega⟩, by decide⟩
          · refine ⟨⟨by omega, by omega⟩, ?_⟩; simp only [f5]; omega
          · refine ⟨⟨by omega, by omega⟩, ?_⟩; simp only [f5]; omega)
      (by rw [Finset.disjoint_left]; intro p h1 h2
          rw [Finset.mem_sdiff, Finset.mem_filter, mem_PT] at h1; simp only [f5] at h1
          simp only [add, addF, addR, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at h2
          rcases h2 with (rfl | rfl | rfl) | (rfl | rfl | rfl) <;> omega)
    have hrmF_c : rmF.card = 2 := by decide
    have hrmR_c : rmR.card = 2 := by
      simp only [rmR]
      rw [Finset.card_insert_of_notMem (by intro h; simp only [Finset.mem_singleton, Prod.ext_iff] at h; omega),
          Finset.card_singleton]
    have hrm_c : rm.card = 4 := by
      rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [rmF, rmR, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h1 h2; omega),
        hrmF_c, hrmR_c]
    have haddF_c : addF.card = 3 := by decide
    have haddR_c : addR.card = 3 := by
      simp only [addR]
      rw [Finset.card_insert_of_notMem (by intro h; simp only [Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h; omega),
          Finset.card_insert_of_notMem (by intro h; simp only [Finset.mem_singleton, Prod.ext_iff] at h; omega),
          Finset.card_singleton]
    have hadd_c : add.card = 6 := by
      rw [Finset.card_union_of_disjoint (by
        rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [addF, addR, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff] at h1 h2; omega),
        haddF_c, haddR_c]
    have hf5 := f5_pt_card_t4 q
    have hge4 : 4 ≤ ((PT (5 * q + 4)).filter (fun p => f5 p = 2)).card := by nlinarith
    simp only [formula]
    have hnmod : (5 * q + 4 + 1) % 5 = 0 := by omega
    simp only [hnmod, hnum_eq, ↓reduceIte, true_or]
    exact Nat.div_le_of_le_mul (by omega)
end Stage1

namespace Stage2
def dist1 (p q : ℕ × ℕ) : ℕ :=
  ((p.1 : ℤ) - q.1).natAbs + ((p.2 : ℤ) - q.2).natAbs
def PackingPairs (P : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ P, ∀ q ∈ P, p ≠ q → 3 ≤ dist1 p q
def PT (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range m) ×ˢ (Finset.range m)).filter fun p => p.1 ≤ p.2
lemma mem_PT {m : ℕ} {p : ℕ × ℕ} : p ∈ PT m ↔ p.1 ≤ p.2 ∧ p.2 < m := by
  simp only [PT, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega
noncomputable def packNum (S : Finset (ℕ × ℕ)) : ℕ :=
  sSup {k : ℕ | ∃ P ⊆ S, PackingPairs P ∧ P.card = k}
lemma packNum_le_of {S : Finset (ℕ × ℕ)} {k : ℕ}
    (hk : ∀ P ⊆ S, PackingPairs P → P.card ≤ k) : packNum S ≤ k := by
  unfold packNum
  apply csSup_le
  · exact ⟨0, ∅, Finset.empty_subset S, fun p hp => absurd hp (Finset.notMem_empty p), rfl⟩
  · rintro m ⟨P, hPS, hP, rfl⟩; exact hk P hPS hP
def a_pap (m : ℕ) : ℕ :=
  let n := m + 1
  if n % 5 = 0 ∨ n % 5 = 1 then (n ^ 2 - n + 20) / 10
  else if n % 5 = 2 ∨ n % 5 = 4 then (n ^ 2 - n + 18) / 10
  else (n ^ 2 - n + 14) / 10
lemma packingPairs_subset {P Q : Finset (ℕ × ℕ)} (hPQ : Q ⊆ P) (hP : PackingPairs P) :
    PackingPairs Q :=
  fun p hp q hq hpq => hP p (hPQ hp) q (hPQ hq) hpq
def colAt (h : ℕ) (P : Finset (ℕ × ℕ)) (j : ℕ) : Finset ℕ :=
  (P.filter (fun p => p.1 < h ∧ p.2 = j)).image Prod.fst
def sliceCount (h : ℕ) (P : Finset (ℕ × ℕ)) (y0 t : ℕ) : ℕ :=
  (P.filter (fun p => p.1 < h ∧ y0 ≤ p.2 ∧ p.2 < y0 + t)).card
lemma mem_colAt {h : ℕ} {P : Finset (ℕ × ℕ)} {j x : ℕ} :
    x ∈ colAt h P j ↔ (x, j) ∈ P ∧ x < h := by
  simp only [colAt, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hab, ha, rfl⟩, rfl⟩; exact ⟨hab, ha⟩
  · rintro ⟨hxP, hxh⟩; exact ⟨x, j, ⟨hxP, hxh, rfl⟩, rfl⟩
lemma colAt_card_eq {h : ℕ} {P : Finset (ℕ × ℕ)} {j : ℕ} :
    (colAt h P j).card = (P.filter (fun p => p.1 < h ∧ p.2 = j)).card := by
  unfold colAt
  rw [Finset.card_image_of_injOn]
  intro p hp q hq hpq
  simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
  exact Prod.ext hpq (hp.2.2.trans hq.2.2.symm)
lemma sliceCount_zero (h : ℕ) (P : Finset (ℕ × ℕ)) (y0 : ℕ) :
    sliceCount h P y0 0 = 0 := by
  simp [sliceCount]
lemma sliceCount_succ (h : ℕ) (P : Finset (ℕ × ℕ)) (y0 k : ℕ) :
    sliceCount h P y0 (k + 1) = sliceCount h P y0 k + (colAt h P (y0 + k)).card := by
  rw [colAt_card_eq]
  simp only [sliceCount]
  have hdisj : Disjoint (P.filter (fun p => p.1 < h ∧ y0 ≤ p.2 ∧ p.2 < y0 + k))
      (P.filter (fun p => p.1 < h ∧ p.2 = y0 + k)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p
  by_cases hpP : p ∈ P <;> simp [Finset.mem_union, Finset.mem_filter, hpP]
  all_goals omega
lemma sliceCount_split (h : ℕ) (P : Finset (ℕ × ℕ)) (y0 k t : ℕ) (hk : k ≤ t) :
    sliceCount h P y0 t = sliceCount h P y0 k + sliceCount h P (y0 + k) (t - k) := by
  simp only [sliceCount]
  have hdisj : Disjoint (P.filter (fun p => p.1 < h ∧ y0 ≤ p.2 ∧ p.2 < y0 + k))
      (P.filter (fun p => p.1 < h ∧ y0 + k ≤ p.2 ∧ p.2 < y0 + k + (t - k))) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p
  by_cases hpP : p ∈ P <;> simp [Finset.mem_union, Finset.mem_filter, hpP]
  all_goals omega
lemma colAt_gap {h : ℕ} {P : Finset (ℕ × ℕ)} (hP : PackingPairs P) (j : ℕ) :
    ∀ x ∈ colAt h P j, ∀ y ∈ colAt h P j, x ≠ y → x + 2 < y ∨ y + 2 < x := by
  intro x hx y hy hxy
  rw [mem_colAt] at hx hy
  have hd := hP (x, j) hx.1 (y, j) hy.1 (fun heq => hxy (congrArg Prod.fst heq))
  simp only [dist1] at hd; omega
lemma colAt_adj {h : ℕ} {P : Finset (ℕ × ℕ)} (hP : PackingPairs P) (j : ℕ) :
    ∀ x ∈ colAt h P j, ∀ y ∈ colAt h P (j + 1), x + 1 < y ∨ y + 1 < x := by
  intro x hx y hy
  rw [mem_colAt] at hx hy
  have hd := hP (x, j) hx.1 (y, j + 1) hy.1 (fun heq => by cases heq)
  simp only [dist1] at hd; omega
lemma colAt_ok2 {h : ℕ} {P : Finset (ℕ × ℕ)} (hP : PackingPairs P) (j : ℕ) :
    ∀ x ∈ colAt h P j, ∀ y ∈ colAt h P (j + 2), x ≠ y := by
  intro x hx y hy hxy
  rw [mem_colAt] at hx hy
  have hd := hP (x, j) hx.1 (y, j + 2) hy.1 (fun heq => by cases heq)
  simp only [dist1] at hd; omega
def genColsStep (h : Nat) : Nat → Nat → List Nat → Nat → List (List Nat × Nat)
  | 0, _, cur, cnt => [(cur, cnt)]
  | fuel + 1, r, cur, cnt =>
    if h ≤ r then [(cur, cnt)]
    else
      genColsStep h fuel (r + 1) cur cnt ++
      match fuel with
      | 0 => [(r :: cur, cnt + 1)]
      | 1 => [(r :: cur, cnt + 1)]
      | fuel2 + 2 => genColsStep h fuel2 (r + 3) (r :: cur) (cnt + 1)
def okAdj (c1 c2 : List Nat) : Bool :=
  c1.all fun x => c2.all fun y => (x + 1 < y) || (y + 1 < x)
def ok2 (c1 c3 : List Nat) : Bool :=
  c1.all fun x => c3.all fun y => x != y
def maxRow (c : List Nat) : Nat :=
  c.foldl (fun acc x => max acc (x + 1)) 0
lemma okAdj_of_finset {c1 c2 : List Nat}
    (h : ∀ x ∈ c1.toFinset, ∀ y ∈ c2.toFinset, x + 1 < y ∨ y + 1 < x) :
    okAdj c1 c2 = true := by
  simp only [okAdj, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  intro x hx y hy
  exact h x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy)
lemma ok2_of_finset {c1 c3 : List Nat}
    (h : ∀ x ∈ c1.toFinset, ∀ y ∈ c3.toFinset, x ≠ y) :
    ok2 c1 c3 = true := by
  simp only [ok2, List.all_eq_true, bne_iff_ne]
  intro x hx y hy
  exact h x (List.mem_toFinset.mpr hx) y (List.mem_toFinset.mpr hy)
lemma maxRow_le_of_finset_aux (c : List Nat) (acc y : Nat) (hacc : acc ≤ y)
    (hc : ∀ x ∈ c, x < y) : c.foldl (fun a x => max a (x + 1)) acc ≤ y := by
  induction c generalizing acc with
  | nil => exact hacc
  | cons a l ih =>
    simp only [List.foldl_cons]
    apply ih
    · have ha := hc a List.mem_cons_self
      omega
    · intro x hx; exact hc x (List.mem_cons_of_mem _ hx)
lemma maxRow_le_of_finset {c : List Nat} {y : Nat}
    (h : ∀ x ∈ c.toFinset, x < y) : maxRow c ≤ y :=
  maxRow_le_of_finset_aux c 0 y (Nat.zero_le y) (fun x hx => h x (List.mem_toFinset.mpr hx))
def maskOfList (c : List Nat) : Nat :=
  c.foldl (fun acc x => acc ||| (1 <<< x)) 0
def validMask (m : Nat) : Bool :=
  ((m &&& (m >>> 1)) == 0) && ((m &&& (m >>> 2)) == 0)
def checkColsComplete (h : Nat) : Bool :=
  let cols := genColsStep h h 0 [] 0
  let pow2 := 1 <<< h
  (List.range pow2).all (fun m =>
    if validMask m then cols.any (fun cw => maskOfList cw.1 == m) else true) &&
  cols.all (fun cw => cw.1.Nodup && cw.2 == cw.1.length && cw.1.all (· < h)) &&
  (cols.length ≤ 64) &&
  match cols with
  | (c0, w0) :: _ => c0 == [] && w0 == 0
  | [] => false
lemma cols_complete_5 : checkColsComplete 5 = true := by decide
set_option maxRecDepth 80000 in
lemma cols_complete_9 : checkColsComplete 9 = true := by decide
set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
lemma cols_complete_10 : checkColsComplete 10 = true := by decide
instance : Std.Associative (fun a b : Nat => a ||| b) := ⟨Nat.or_assoc⟩
instance : Std.Commutative (fun a b : Nat => a ||| b) := ⟨Nat.or_comm⟩
def maskOfFinset (s : Finset ℕ) : ℕ :=
  s.fold (· ||| ·) 0 (fun x => 1 <<< x)
lemma testBit_maskOfFinset (s : Finset ℕ) (k : ℕ) :
    (maskOfFinset s).testBit k = decide (k ∈ s) := by
  induction s using Finset.induction_on with
  | empty => simp [maskOfFinset]
  | @insert a s ha ih =>
    rw [maskOfFinset, Finset.fold_insert ha]
    change ((1 <<< a) ||| maskOfFinset s).testBit k = _
    rw [Nat.testBit_or, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    by_cases hka : a = k
    · subst hka; simp
    · have hka' : k ≠ a := Ne.symm hka
      simp [hka, hka']
lemma maskOfFinset_lt {s : Finset ℕ} {h : ℕ} (hs : ∀ x ∈ s, x < h) :
    maskOfFinset s < 1 <<< h := by
  rw [Nat.shiftLeft_eq, one_mul]
  induction s using Finset.induction_on with
  | empty => simp [maskOfFinset]
  | @insert a s ha ih =>
    rw [maskOfFinset, Finset.fold_insert ha]
    have ha_lt : a < h := hs a (Finset.mem_insert_self a s)
    have h1 : 1 <<< a < 2 ^ h := by
      rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by omega) ha_lt
    have h2 : maskOfFinset s < 2 ^ h := ih (fun x hx => hs x (Finset.mem_insert_of_mem hx))
    exact Nat.or_lt_two_pow h1 h2
lemma validMask_of_finset {s : Finset ℕ}
    (hgap : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x + 2 < y ∨ y + 2 < x) :
    validMask (maskOfFinset s) = true := by
  simp only [validMask, Bool.and_eq_true, beq_iff_eq]
  constructor
  · apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_maskOfFinset, Nat.zero_testBit]
    by_cases hk1 : k ∈ s
    · have hk2 : 1 + k ∉ s := fun h => by have := hgap k hk1 (1 + k) h (by omega); omega
      simp [hk1, hk2]
    · simp [hk1]
  · apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, testBit_maskOfFinset, Nat.zero_testBit]
    by_cases hk1 : k ∈ s
    · have hk2 : 2 + k ∉ s := fun h => by have := hgap k hk1 (2 + k) h (by omega); omega
      simp [hk1, hk2]
    · simp [hk1]
lemma testBit_maskOfList_aux (l : List ℕ) (acc k : ℕ) :
    (l.foldl (fun a x => a ||| (1 <<< x)) acc).testBit k =
      (acc.testBit k || decide (k ∈ l)) := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp only [List.mem_cons]
    by_cases hka : a = k
    · subst hka; simp
    · have hka' : k ≠ a := Ne.symm hka
      simp [hka, hka']
lemma testBit_maskOfList (l : List ℕ) (k : ℕ) :
    (maskOfList l).testBit k = decide (k ∈ l) := by
  simp [maskOfList, testBit_maskOfList_aux]
lemma col_finset_to_idx {h : ℕ} (hc : checkColsComplete h = true) {s : Finset ℕ}
    (hs : ∀ x ∈ s, x < h) (hgap : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x + 2 < y ∨ y + 2 < x) :
    ∃ i : Fin (genColsStep h h 0 [] 0).length,
      ((genColsStep h h 0 [] 0)[i]).1.toFinset = s ∧
      ((genColsStep h h 0 [] 0)[i]).2 = s.card := by
  simp only [checkColsComplete, Bool.and_eq_true] at hc
  rcases hc with ⟨⟨⟨hcomp, hprops⟩, _⟩, _⟩
  rw [List.all_eq_true] at hcomp hprops
  have hm := hcomp (maskOfFinset s) (List.mem_range.mpr (maskOfFinset_lt hs))
  rw [validMask_of_finset hgap, if_pos rfl, List.any_eq_true] at hm
  rcases hm with ⟨cw, hcw_mem, hmask⟩
  simp only [beq_iff_eq] at hmask
  have hcw_p := hprops cw hcw_mem
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcw_p
  rcases hcw_p with ⟨⟨hnodup, hlen⟩, _⟩
  rcases List.mem_iff_getElem.mp hcw_mem with ⟨idx, hidx, rfl⟩
  have hset : ((genColsStep h h 0 [] 0)[idx]).1.toFinset = s := by
    ext k
    simp only [List.mem_toFinset]
    have hb := congrArg (fun n => n.testBit k) hmask
    rw [testBit_maskOfList, testBit_maskOfFinset] at hb
    simpa using hb
  refine ⟨⟨idx, hidx⟩, hset, ?_⟩
  simp only [Fin.getElem_fin]
  rw [← hset, List.toFinset_card_of_nodup hnodup, hlen]
lemma cols_head_zero {h : ℕ} (hc : checkColsComplete h = true) :
    ∃ hl : 0 < (genColsStep h h 0 [] 0).length,
      ((genColsStep h h 0 [] 0)[0]).1 = [] ∧ ((genColsStep h h 0 [] 0)[0]).2 = 0 ∧
      (genColsStep h h 0 [] 0).length ≤ 64 := by
  simp only [checkColsComplete, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with ⟨⟨_, hlen⟩, hhead⟩
  cases hcols : genColsStep h h 0 [] 0 with
  | nil => rw [hcols] at hhead; simp at hhead
  | cons a l =>
    rw [hcols] at hhead hlen
    simp only [Bool.and_eq_true, beq_iff_eq] at hhead
    refine ⟨by simp, hhead.1, hhead.2, hlen⟩
structure Vec8 (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  x5 : α
  x6 : α
  x7 : α
def Vec8.get {α : Type} (v : Vec8 α) : Nat → α
  | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3
  | 4 => v.x4 | 5 => v.x5 | 6 => v.x6 | _ => v.x7
def Vec8.ofList {α : Type} (d : α) (xs : List α) : Vec8 α :=
  ⟨xs.getD 0 d, xs.getD 1 d, xs.getD 2 d, xs.getD 3 d,
   xs.getD 4 d, xs.getD 5 d, xs.getD 6 d, xs.getD 7 d⟩
abbrev Vec64 (α : Type) := Vec8 (Vec8 α)
def Vec64.get {α : Type} (v : Vec64 α) (hi lo : Nat) : α :=
  Vec8.get (Vec8.get v hi) lo
def Vec64.ofList {α : Type} (d : α) (xs : List α) : Vec64 α :=
  ⟨Vec8.ofList d xs,
   Vec8.ofList d (xs.drop 8),
   Vec8.ofList d (xs.drop 16),
   Vec8.ofList d (xs.drop 24),
   Vec8.ofList d (xs.drop 32),
   Vec8.ofList d (xs.drop 40),
   Vec8.ofList d (xs.drop 48),
   Vec8.ofList d (xs.drop 56)⟩
lemma vec8_get_ofList {α : Type} (d : α) (xs : List α) (i : Nat) (hi : i < 8) (hxs : i < xs.length) :
    (Vec8.ofList d xs).get i = xs[i] := by
  have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Vec8.ofList, Vec8.get, List.getD_eq_getElem?_getD, hxs]
lemma vec64_get_ofList {α : Type} (d : α) (xs : List α) (i : Nat) (hi : i < 64) (hxs : i < xs.length) :
    (Vec64.ofList d xs).get (i / 8) (i % 8) = xs[i] := by
  have hdiv : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
              i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  have hmod : i % 8 < 8 := Nat.mod_lt i (by omega)
  have hsub : Vec8.get (Vec64.ofList d xs) (i / 8) = Vec8.ofList d (xs.drop (8 * (i / 8))) := by
    rcases hdiv with h | h | h | h | h | h | h | h <;> rw [h] <;> rfl
  simp only [Vec64.get, hsub]
  rw [vec8_get_ofList d _ (i % 8) hmod (by simp [List.length_drop]; omega)]
  rw [List.getElem_drop]
  have hcongr : ∀ a b (ha : a < xs.length) (hb : b < xs.length), a = b → xs[a] = xs[b] := by
    intro a b ha hb hab; subst hab; rfl
  have heq : 8 * (i / 8) + i % 8 = i := Nat.div_add_mod i 8
  exact hcongr _ _ (by omega) (by omega) heq
def checkRow {R : Type} (w3 mr3 : Nat) (chk : Nat → Nat → R → R → Bool)
    (n : R) : List R → List Bool → Bool
  | [], [] => true
  | p :: ps, ok :: oks =>
    (if ok then chk w3 mr3 p n else true) && checkRow w3 mr3 chk n ps oks
  | _, _ => false
def goAdj {R : Type} (p3 : List Nat × Nat) (uVec : Vec64 (List R))
    (chk : Nat → Nat → R → R → Bool) :
    List (List Nat × Nat × Nat × List (List Nat)) → List R → Bool
  | [], [] => true
  | q :: _qs, [] => !okAdj q.1 p3.1 && goAdj p3 uVec chk _qs []
  | q :: qs, n :: rest =>
    if okAdj q.1 p3.1 then
      let oks := q.2.2.2.map fun c1 => ok2 c1 p3.1
      checkRow p3.2 (maxRow p3.1) chk n (Vec64.get uVec q.2.1 q.2.2.1) oks &&
        goAdj p3 uVec chk qs rest
    else goAdj p3 uVec chk qs (n :: rest)
  | _, _ => false
def goCols {R : Type} (idxAdj : List (List Nat × Nat × Nat × List (List Nat)))
    (uVec : Vec64 (List R)) (chk : Nat → Nat → R → R → Bool) :
    List (List Nat × Nat) → List (List R) → Bool
  | [], [] => true
  | p3 :: p3s, ns :: nss =>
    goAdj p3 uVec chk idxAdj ns && goCols idxAdj uVec chk p3s nss
  | _, _ => false
def checkFused {R : Type} (h : Nat) (chk : Nat → Nat → R → R → Bool)
    (table : List (List R)) : Bool :=
  let cols := genColsStep h h 0 [] 0
  let idx := cols.zipIdx.map fun ((c, _w), i) => (c, i / 8, i % 8)
  let idxAdj := idx.map fun p2 =>
    (p2.1, p2.2.1, p2.2.2, idx.filterMap fun p1 => if okAdj p1.1 p2.1 then some p1.1 else none)
  let uVec := Vec64.ofList ([] : List R) table
  goCols idxAdj uVec chk cols table
def getEntry {R : Type} (d : R) (c2 : List Nat) :
    List (List Nat × Nat) → List R → Nat → R
  | [], _, _ => d
  | q :: _qs, ns, 0 =>
    if okAdj q.1 c2 then
      match ns with
      | [] => d
      | n :: _ => n
    else d
  | q :: qs, ns, c1 + 1 =>
    if okAdj q.1 c2 then
      match ns with
      | [] => d
      | _ :: rest => getEntry d c2 qs rest c1
    else getEntry d c2 qs ns c1
lemma getEntry_mem_or {R : Type} (d : R) (c2 : List Nat)
    (qs : List (List Nat × Nat)) (ns : List R) (c1 : Nat) :
    getEntry d c2 qs ns c1 = d ∨ getEntry d c2 qs ns c1 ∈ ns := by
  induction qs generalizing ns c1 with
  | nil => exact Or.inl rfl
  | cons qh qt ih =>
    cases c1 with
    | zero =>
      by_cases hq : okAdj qh.1 c2 = true
      · simp only [getEntry, hq, ↓reduceIte]
        cases ns with
        | nil => exact Or.inl rfl
        | cons n rest => exact Or.inr List.mem_cons_self
      · simp [getEntry, hq]
    | succ c1' =>
      by_cases hq : okAdj qh.1 c2 = true
      · simp only [getEntry, hq, ↓reduceIte]
        cases ns with
        | nil => exact Or.inl rfl
        | cons n rest =>
          rcases ih rest c1' with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
      · simp only [getEntry, hq, Bool.false_eq_true, ↓reduceIte]
        exact ih ns c1'
lemma checkRow_getEntry {R : Type} (d : R) (w3 mr3 : Nat) (chk : Nat → Nat → R → R → Bool)
    (n : R) (c2 c3 : List Nat) (qs : List (List Nat × Nat)) (ps : List R)
    (hrow : checkRow w3 mr3 chk n ps
      ((qs.filterMap fun q => if okAdj q.1 c2 then some q.1 else none).map fun c1 => ok2 c1 c3) = true)
    {c1 : Nat} (hc1 : c1 < qs.length)
    (hadj : okAdj qs[c1].1 c2 = true) (hok2 : ok2 qs[c1].1 c3 = true) :
    chk w3 mr3 (getEntry d c2 qs ps c1) n = true := by
  induction qs generalizing ps c1 with
  | nil => simp at hc1
  | cons qh qt ih =>
    cases c1 with
    | zero =>
      simp only [List.getElem_cons_zero] at hadj hok2
      simp only [getEntry, hadj, ↓reduceIte]
      simp only [List.filterMap_cons, hadj, ↓reduceIte, List.map_cons] at hrow
      cases ps with
      | nil => simp [checkRow] at hrow
      | cons p0 ps' =>
        simp only [checkRow, hok2, ↓reduceIte, Bool.and_eq_true] at hrow
        exact hrow.1
    | succ c1' =>
      simp only [List.getElem_cons_succ] at hadj hok2
      by_cases hq : okAdj qh.1 c2 = true
      · simp only [getEntry, hq, ↓reduceIte]
        simp only [List.filterMap_cons, hq, ↓reduceIte, List.map_cons] at hrow
        cases ps with
        | nil => simp [checkRow] at hrow
        | cons p0 ps' =>
          simp only [checkRow, Bool.and_eq_true] at hrow
          exact ih ps' hrow.2 (by simp at hc1; omega) hadj hok2
      · have hqf : okAdj qh.1 c2 = false := Bool.eq_false_iff.mpr hq
        simp only [getEntry, hqf, Bool.false_eq_true, ↓reduceIte]
        simp only [List.filterMap_cons, hqf, Bool.false_eq_true, ↓reduceIte] at hrow
        exact ih ps hrow (by simp at hc1; omega) hadj hok2
def mkAdjItems (cols : List (List Nat × Nat)) :
    List (List Nat × Nat × Nat) → List (List Nat × Nat × Nat × List (List Nat))
  | [] => []
  | p2 :: rest =>
    (p2.1, p2.2.1, p2.2.2,
      cols.filterMap fun p1 => if okAdj p1.1 p2.1 then some p1.1 else none) ::
      mkAdjItems cols rest
lemma mkAdjItems_eq (cols : List (List Nat × Nat)) :
    let idx := cols.zipIdx.map fun ((c, _w), i) => (c, i / 8, i % 8)
    (idx.map fun p2 =>
      (p2.1, p2.2.1, p2.2.2, idx.filterMap fun p1 => if okAdj p1.1 p2.1 then some p1.1 else none)) =
    mkAdjItems cols idx := by
  intro idx
  have hf : ∀ p2 : List Nat, (idx.filterMap fun p1 => if okAdj p1.1 p2 then some p1.1 else none) =
      (cols.filterMap fun p1 => if okAdj p1.1 p2 then some p1.1 else none) := by
    intro p2
    dsimp only [idx]
    suffices ∀ k (l : List (List Nat × Nat)),
        ((l.zipIdx k).map (fun ((c, _), i) => (c, i / 8, i % 8))).filterMap
          (fun p1 => if okAdj p1.1 p2 then some p1.1 else none) =
        l.filterMap (fun p1 => if okAdj p1.1 p2 then some p1.1 else none) from this 0 cols
    intro k l
    induction l generalizing k with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.zipIdx_cons, List.map_cons, List.filterMap_cons, ih (k + 1)]
  suffices ∀ l : List (List Nat × Nat × Nat),
      (l.map fun p2 => (p2.1, p2.2.1, p2.2.2,
        idx.filterMap fun p1 => if okAdj p1.1 p2.1 then some p1.1 else none)) =
      mkAdjItems cols l from this idx
  intro l
  induction l with
  | nil => rfl
  | cons p2 rest ih => simp [mkAdjItems, hf p2.1, ih]
lemma goAdj_getEntry {R : Type} (d : R) (cols : List (List Nat × Nat))
    (uVec : Vec64 (List R)) (table : List (List R))
    (_hcols : cols.length ≤ 64) (htbl : table.length = cols.length)
    (hvec : ∀ j (hj : j < cols.length), Vec64.get uVec (j / 8) (j % 8) = table[j])
    (chk : Nat → Nat → R → R → Bool) (p3 : List Nat × Nat)
    (qs : List (List Nat × Nat)) (k : Nat) (hk : k + qs.length = cols.length)
    (hqs : ∀ j (hj : j < qs.length), qs[j] = cols[k + j]'(by omega))
    (ns : List R)
    (hgo : goAdj p3 uVec chk
      (mkAdjItems cols ((qs.zipIdx k).map fun ((c, _), i) => (c, i / 8, i % 8))) ns = true) :
    ∀ c2 (hc2 : c2 < qs.length), okAdj qs[c2].1 p3.1 = true →
      ∀ c1 (hc1 : c1 < cols.length), okAdj cols[c1].1 qs[c2].1 = true →
        ok2 cols[c1].1 p3.1 = true →
        chk p3.2 (maxRow p3.1) (getEntry d qs[c2].1 cols (table.getD (k + c2) []) c1)
          (getEntry d p3.1 qs ns c2) = true := by
  induction qs generalizing k ns with
  | nil => intro c2 hc2; simp at hc2
  | cons qh qt ih =>
    intro c2 hc2 hadj23 c1 hc1 hadj12 hok13
    simp only [List.zipIdx_cons, List.map_cons, mkAdjItems] at hgo
    have hqh_eq : qh = cols[k]'(by simp at hk; omega) := by
      have h0 := hqs 0 (by simp)
      simp only [List.getElem_cons_zero, Nat.add_zero] at h0
      exact h0
    have hqt : ∀ j (hj : j < qt.length), qt[j] = cols[(k + 1) + j]'(by simp at hk; omega) := by
      intro j hj
      have := hqs (j + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using this
    have hk' : (k + 1) + qt.length = cols.length := by simp at hk; omega
    cases ns with
    | nil =>
      simp only [goAdj, Bool.and_eq_true, Bool.not_eq_true'] at hgo
      cases c2 with
      | zero => simp only [List.getElem_cons_zero] at hadj23; rw [hgo.1] at hadj23; cases hadj23
      | succ c2' =>
        simp only [List.getElem_cons_succ] at hadj23 hadj12 ⊢
        simp only [getEntry, hgo.1, Bool.false_eq_true, ↓reduceIte]
        have := ih (k + 1) hk' hqt [] hgo.2 c2' (by simp at hc2; omega) hadj23 c1 hc1 hadj12 hok13
        rw [show k + (c2' + 1) = (k + 1) + c2' by omega]
        exact this
    | cons n0 nrest =>
      by_cases hq23 : okAdj qh.1 p3.1 = true
      · simp only [goAdj, hq23, ↓reduceIte, Bool.and_eq_true] at hgo
        cases c2 with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.add_zero] at hadj23 hadj12 ⊢
          simp only [getEntry, hq23, ↓reduceIte]
          have hrow := hgo.1
          have hk_lt : k < cols.length := by simp at hk; omega
          rw [hvec k hk_lt] at hrow
          have hgetD : table.getD k [] = table[k] := by
            simp [List.getD_eq_getElem?_getD, htbl, hk_lt]
          rw [hgetD]
          have := checkRow_getEntry d p3.2 (maxRow p3.1) chk n0 qh.1 p3.1 cols table[k] hrow hc1 hadj12 hok13
          simpa [hqh_eq] using this
        | succ c2' =>
          simp only [List.getElem_cons_succ] at hadj23 hadj12 ⊢
          simp only [getEntry, hq23, ↓reduceIte]
          have := ih (k + 1) hk' hqt nrest hgo.2 c2' (by simp at hc2; omega) hadj23 c1 hc1 hadj12 hok13
          rw [show k + (c2' + 1) = (k + 1) + c2' by omega]
          exact this
      · have hq23f : okAdj qh.1 p3.1 = false := Bool.eq_false_iff.mpr hq23
        simp only [goAdj, hq23f, Bool.false_eq_true, ↓reduceIte] at hgo
        cases c2 with
        | zero => simp only [List.getElem_cons_zero] at hadj23; rw [hq23f] at hadj23; cases hadj23
        | succ c2' =>
          simp only [List.getElem_cons_succ] at hadj23 hadj12 ⊢
          simp only [getEntry, hq23f, Bool.false_eq_true, ↓reduceIte]
          have := ih (k + 1) hk' hqt (n0 :: nrest) hgo c2' (by simp at hc2; omega) hadj23 c1 hc1 hadj12 hok13
          rw [show k + (c2' + 1) = (k + 1) + c2' by omega]
          exact this
lemma goCols_length_eq {R : Type} (idxAdj : List (List Nat × Nat × Nat × List (List Nat)))
    (uVec : Vec64 (List R)) (chk : Nat → Nat → R → R → Bool)
    (l1 : List (List Nat × Nat)) (l2 : List (List R))
    (h : goCols idxAdj uVec chk l1 l2 = true) : l1.length = l2.length := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp [goCols] at h
  | cons a l1' ih =>
    cases l2 with
    | nil => simp [goCols] at h
    | cons b l2' =>
      simp only [goCols, Bool.and_eq_true] at h
      simp [ih l2' h.2]
lemma goCols_get {R : Type} (idxAdj : List (List Nat × Nat × Nat × List (List Nat)))
    (uVec : Vec64 (List R)) (chk : Nat → Nat → R → R → Bool)
    (l1 : List (List Nat × Nat)) (l2 : List (List R))
    (h : goCols idxAdj uVec chk l1 l2 = true) :
    ∀ k (hk1 : k < l1.length) (hk2 : k < l2.length),
      goAdj l1[k] uVec chk idxAdj l2[k] = true := by
  induction l1 generalizing l2 with
  | nil => intro k hk1; simp at hk1
  | cons a l1' ih =>
    cases l2 with
    | nil => intro k _ hk2; simp at hk2
    | cons b l2' =>
      simp only [goCols, Bool.and_eq_true] at h
      intro k hk1 hk2
      cases k with
      | zero => exact h.1
      | succ k' => exact ih l2' h.2 k' (by simp at hk1; omega) (by simp at hk2; omega)
theorem checkFused_spec {R : Type} (d : R) (h : Nat)
    (chk : Nat → Nat → R → R → Bool) (table : List (List R))
    (hcols64 : (genColsStep h h 0 [] 0).length ≤ 64)
    (hfused : checkFused h chk table = true) :
    let cols := genColsStep h h 0 [] 0
    table.length = cols.length ∧
    ∀ c1 c2 c3 (hc1 : c1 < cols.length) (hc2 : c2 < cols.length) (hc3 : c3 < cols.length),
      okAdj cols[c1].1 cols[c2].1 = true →
      okAdj cols[c2].1 cols[c3].1 = true →
      ok2 cols[c1].1 cols[c3].1 = true →
      chk cols[c3].2 (maxRow cols[c3].1)
        (getEntry d cols[c2].1 cols (table.getD c2 []) c1)
        (getEntry d cols[c3].1 cols (table.getD c3 []) c2) = true := by
  intro cols
  simp only [checkFused] at hfused
  have hlen : table.length = cols.length := (goCols_length_eq _ _ _ cols table hfused).symm
  refine ⟨hlen, ?_⟩
  intro c1 c2 c3 hc1 hc2 hc3 hadj12 hadj23 hok13
  have hc3' : c3 < table.length := by rw [hlen]; exact hc3
  have hc2' : c2 < table.length := by rw [hlen]; exact hc2
  have hgo3 := goCols_get _ _ _ cols table hfused c3 hc3 hc3'
  rw [mkAdjItems_eq] at hgo3
  have hvec : ∀ j (hj : j < cols.length),
      Vec64.get (Vec64.ofList ([] : List R) table) (j / 8) (j % 8) = table[j]'(by rw [hlen]; exact hj) := by
    intro j hj
    exact vec64_get_ofList [] table j (by dsimp [cols] at *; omega) (by rw [hlen]; exact hj)
  have hres := goAdj_getEntry d cols (Vec64.ofList [] table) table hcols64 hlen hvec chk
    cols[c3] cols 0 (by simp) (fun j hj => by simp) (table[c3]'hc3') hgo3 c2 hc2 hadj23 c1 hc1 hadj12 hok13
  have hgetD3 : table.getD c3 [] = table[c3]'hc3' := by simp [List.getD_eq_getElem?_getD, hc3']
  rw [hgetD3]
  simpa only [Nat.zero_add] using hres
theorem dp_walk_bound {R : Type} (d : R) (h : Nat) (hc : checkColsComplete h = true)
    (chk : Nat → Nat → R → R → Bool) (table : List (List R))
    (hfused : checkFused h chk table = true)
    (get : R → Nat → Nat) (stepCost tMax : Nat) (isTri : Bool)
    (hchk : ∀ w3 mr3 p n, chk w3 mr3 p n = true →
      ∀ k < tMax, (if isTri then mr3 ≤ k + 1 else true) → get p k > 0 →
        get p k + w3 ≤ get n (k + 1) + stepCost)
    (offset : Nat)
    (hinit : ∀ (hl : 0 < table.length),
      offset > 0 ∧ offset ≤ get (getEntry d [] (genColsStep h h 0 [] 0) table[0] 0) 0)
    (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (y0 t : ℕ) (htMax : t ≤ tMax)
    (htri : isTri = true → ∀ j < t, ∀ x ∈ colAt h P (y0 + j), x < j + 1)
    (hpos : ∀ k ≤ t, stepCost * k < offset + sliceCount h P y0 k) :
    ∃ (c1 c2 : Fin (genColsStep h h 0 [] 0).length),
      let e := getEntry d (genColsStep h h 0 [] 0)[c2].1 (genColsStep h h 0 [] 0)
          (table.getD c2.1 []) c1.1
      okAdj (genColsStep h h 0 [] 0)[c1].1 (genColsStep h h 0 [] 0)[c2].1 = true ∧
      (e = d ∨ e ∈ table.getD c2.1 []) ∧
      offset + sliceCount h P y0 t ≤ get e t + stepCost * t := by
  let cols := genColsStep h h 0 [] 0
  obtain ⟨hl0, hc0, hw0, hcols64⟩ := cols_head_zero hc
  obtain ⟨htbl_len, hspec⟩ := checkFused_spec d h chk table hcols64 hfused
  change ∀ c1 c2 c3 (hc1 : c1 < cols.length) (hc2 : c2 < cols.length) (hc3 : c3 < cols.length),
    okAdj cols[c1].1 cols[c2].1 = true → okAdj cols[c2].1 cols[c3].1 = true →
    ok2 cols[c1].1 cols[c3].1 = true →
    chk cols[c3].2 (maxRow cols[c3].1)
      (getEntry d cols[c2].1 cols (table.getD c2 []) c1)
      (getEntry d cols[c3].1 cols (table.getD c3 []) c2) = true at hspec
  have hcol_exists : ∀ j : ℕ, ∃ i : Fin cols.length,
      (cols[i]).1.toFinset = colAt h P (y0 + j) ∧ (cols[i]).2 = (colAt h P (y0 + j)).card := by
    intro j
    exact col_finset_to_idx hc
      (fun x hx => (mem_colAt.mp hx).2)
      (colAt_gap hP (y0 + j))
  let idx : ℕ → Fin cols.length
    | 0 => ⟨0, hl0⟩
    | 1 => ⟨0, hl0⟩
    | j + 2 => Classical.choose (hcol_exists j)
  have hidx_adj : ∀ k, okAdj (cols[idx k]).1 (cols[idx (k + 1)]).1 = true := by
    intro k
    have hc0' : (cols[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
      | succ j =>
        apply okAdj_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 1))).1
        change (cols[idx (j + 2)]).1.toFinset = colAt h P (y0 + j) at h1
        change (cols[idx (j + 3)]).1.toFinset = colAt h P (y0 + (j + 1)) at h2
        rw [h1, h2]
        simpa [Nat.add_assoc] using colAt_adj hP (y0 + j)
  have hidx_ok2 : ∀ k, ok2 (cols[idx k]).1 (cols[idx (k + 2)]).1 = true := by
    intro k
    have hc0' : (cols[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
      | succ j =>
        apply ok2_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 2))).1
        change (cols[idx (j + 2)]).1.toFinset = colAt h P (y0 + j) at h1
        change (cols[idx (j + 4)]).1.toFinset = colAt h P (y0 + (j + 2)) at h2
        rw [h1, h2]
        simpa [Nat.add_assoc] using colAt_ok2 hP (y0 + j)
  have hwalk : ∀ k ≤ t,
      get (getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1) k > 0 ∧
      offset + sliceCount h P y0 k ≤
        get (getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1) k + stepCost * k := by
    intro k hk
    induction k with
    | zero =>
      simp only [sliceCount_zero, Nat.mul_zero, Nat.add_zero]
      have hl_tbl : 0 < table.length := by dsimp [cols] at *; rw [htbl_len]; exact hl0
      have h0 := hinit hl_tbl
      change get (getEntry d (cols[idx 1]).1 cols (table.getD (idx 1).1 []) (idx 0).1) 0 > 0 ∧
        offset ≤ get (getEntry d (cols[idx 1]).1 cols (table.getD (idx 1).1 []) (idx 0).1) 0
      simp only [idx, Fin.getElem_fin]
      dsimp only [cols] at h0 hc0 ⊢
      rw [hc0]
      have hgetD0 : table.getD 0 [] = table[0] := by simp [List.getD_eq_getElem?_getD, hl_tbl]
      rw [hgetD0]
      exact ⟨by omega, h0.2⟩
    | succ k' ih =>
      have hk' : k' ≤ t := by omega
      obtain ⟨hpos_prev, hle_prev⟩ := ih hk'
      have hchk_step := hspec (idx k').1 (idx (k' + 1)).1 (idx (k' + 2)).1
        (idx k').2 (idx (k' + 1)).2 (idx (k' + 2)).2
        (hidx_adj k') (hidx_adj (k' + 1)) (hidx_ok2 k')
      have hallow : (if isTri then maxRow (cols[idx (k' + 2)]).1 ≤ k' + 1 else true) := by
        cases hit : isTri with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          apply maxRow_le_of_finset
          have hset := (Classical.choose_spec (hcol_exists k')).1
          change (cols[idx (k' + 2)]).1.toFinset = colAt h P (y0 + k') at hset
          rw [hset]
          exact htri hit k' (by omega)
      have hstep := hchk _ _ _ _ hchk_step k' (by omega) hallow hpos_prev
      have hw : (cols[(idx (k' + 2)).1]).2 = (colAt h P (y0 + k')).card :=
        (Classical.choose_spec (hcol_exists k')).2
      have hsc := sliceCount_succ h P y0 k'
      have hpk := hpos (k' + 1) hk
      have hmul : stepCost * (k' + 1) = stepCost * k' + stepCost := by ring
      change _ ≤ get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) + stepCost at hstep
      change get (getEntry d (cols[(idx (k' + 1)).1]).1 cols (table.getD (idx (k' + 1)).1 []) (idx k').1) k' + (cols[(idx (k' + 2)).1]).2 ≤ _ at hstep
      have hres : get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) > 0 ∧
          offset + sliceCount h P y0 (k' + 1) ≤
            get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) +
            stepCost * (k' + 1) := ⟨by omega, by omega⟩
      exact hres
  refine ⟨idx t, idx (t + 1), hidx_adj t, ?_, (hwalk t le_rfl).2⟩
  exact getEntry_mem_or d (cols[idx (t + 1)]).1 cols _ (idx t).1
theorem dp_tail_bound {R : Type} (d : R) (h : Nat) (hc : checkColsComplete h = true)
    (chk : Nat → Nat → R → R → Bool) (table : List (List R))
    (hfused : checkFused h chk table = true)
    (get : R → Nat → Nat) (tailGet : R → Nat) (stepCost K_base delta M : Nat) (isTri : Bool)
    (hchk : ∀ w3 mr3 p n, chk w3 mr3 p n = true →
      ∀ k < K_base, (if isTri then mr3 ≤ k + 1 else true) → get p k > 0 →
        get p k + w3 ≤ get n (k + 1) + stepCost)
    (htail_chk : ∀ w3 mr3 p n, chk w3 mr3 p n = true →
      tailGet p > 0 → tailGet p + w3 ≤ tailGet n + stepCost)
    (hbridge : get d K_base ≤ tailGet d + delta ∧
      table.all (fun row => row.all fun r => get r K_base ≤ tailGet r + delta) = true)
    (hmax : tailGet d ≤ M ∧ table.all (fun row => row.all fun r => tailGet r ≤ M) = true)
    (offset : Nat) (hdelta : delta ≤ offset)
    (hinit : ∀ (hl : 0 < table.length),
      offset > 0 ∧ offset ≤ get (getEntry d [] (genColsStep h h 0 [] 0) table[0] 0) 0)
    (hpos_base : ∀ P : Finset (ℕ × ℕ), ∀ y0 k, k ≤ K_base → stepCost * k < offset + sliceCount h P y0 k)
    (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (y0 t : ℕ) (ht : K_base ≤ t)
    (htri : isTri = true → ∀ j < K_base, ∀ x ∈ colAt h P (y0 + j), x < j + 1) :
    (offset - delta) + sliceCount h P y0 t ≤ M + stepCost * t ∨
    ∃ k, K_base ≤ k ∧ k ≤ t ∧ sliceCount h P y0 k ≤ stepCost * k - (offset - delta) := by
  let cols := genColsStep h h 0 [] 0
  obtain ⟨hl0, hc0, hw0, hcols64⟩ := cols_head_zero hc
  obtain ⟨htbl_len, hspec⟩ := checkFused_spec d h chk table hcols64 hfused
  change ∀ c1 c2 c3 (hc1 : c1 < cols.length) (hc2 : c2 < cols.length) (hc3 : c3 < cols.length),
    okAdj cols[c1].1 cols[c2].1 = true → okAdj cols[c2].1 cols[c3].1 = true →
    ok2 cols[c1].1 cols[c3].1 = true →
    chk cols[c3].2 (maxRow cols[c3].1)
      (getEntry d cols[c2].1 cols (table.getD c2 []) c1)
      (getEntry d cols[c3].1 cols (table.getD c3 []) c2) = true at hspec
  have hcol_exists : ∀ j : ℕ, ∃ i : Fin cols.length,
      (cols[i]).1.toFinset = colAt h P (y0 + j) ∧ (cols[i]).2 = (colAt h P (y0 + j)).card := by
    intro j
    exact col_finset_to_idx hc (fun x hx => (mem_colAt.mp hx).2) (colAt_gap hP (y0 + j))
  let idx : ℕ → Fin cols.length
    | 0 => ⟨0, hl0⟩
    | 1 => ⟨0, hl0⟩
    | j + 2 => Classical.choose (hcol_exists j)
  have hidx_adj : ∀ k, okAdj (cols[idx k]).1 (cols[idx (k + 1)]).1 = true := by
    intro k
    have hc0' : (cols[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
      | succ j =>
        apply okAdj_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 1))).1
        change (cols[idx (j + 2)]).1.toFinset = colAt h P (y0 + j) at h1
        change (cols[idx (j + 3)]).1.toFinset = colAt h P (y0 + (j + 1)) at h2
        rw [h1, h2]
        simpa [Nat.add_assoc] using colAt_adj hP (y0 + j)
  have hidx_ok2 : ∀ k, ok2 (cols[idx k]).1 (cols[idx (k + 2)]).1 = true := by
    intro k
    have hc0' : (cols[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
      | succ j =>
        apply ok2_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 2))).1
        change (cols[idx (j + 2)]).1.toFinset = colAt h P (y0 + j) at h1
        change (cols[idx (j + 4)]).1.toFinset = colAt h P (y0 + (j + 2)) at h2
        rw [h1, h2]
        simpa [Nat.add_assoc] using colAt_ok2 hP (y0 + j)
  have htbl_fin : ∀ i : Fin cols.length, i.1 < table.length := by
    intro i; dsimp [cols] at *; rw [htbl_len]; exact i.2
  have hbase_walk : ∀ k ≤ K_base,
      get (getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1) k > 0 ∧
      offset + sliceCount h P y0 k ≤
        get (getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1) k + stepCost * k := by
    intro k hk
    induction k with
    | zero =>
      simp only [sliceCount_zero, Nat.mul_zero, Nat.add_zero]
      have hl_tbl : 0 < table.length := by dsimp [cols] at *; rw [htbl_len]; exact hl0
      have h0 := hinit hl_tbl
      change get (getEntry d (cols[idx 1]).1 cols (table.getD (idx 1).1 []) (idx 0).1) 0 > 0 ∧
        offset ≤ get (getEntry d (cols[idx 1]).1 cols (table.getD (idx 1).1 []) (idx 0).1) 0
      simp only [idx, Fin.getElem_fin]
      dsimp only [cols] at h0 hc0 ⊢
      rw [hc0]
      have hgetD0 : table.getD 0 [] = table[0] := by simp [List.getD_eq_getElem?_getD, hl_tbl]
      rw [hgetD0]
      exact ⟨by omega, h0.2⟩
    | succ k' ih =>
      obtain ⟨hpos_prev, hle_prev⟩ := ih (by omega)
      have hchk_step := hspec (idx k').1 (idx (k' + 1)).1 (idx (k' + 2)).1
        (idx k').2 (idx (k' + 1)).2 (idx (k' + 2)).2
        (hidx_adj k') (hidx_adj (k' + 1)) (hidx_ok2 k')
      have hallow : (if isTri then maxRow (cols[idx (k' + 2)]).1 ≤ k' + 1 else true) := by
        cases hit : isTri with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          apply maxRow_le_of_finset
          have hset := (Classical.choose_spec (hcol_exists k')).1
          change (cols[idx (k' + 2)]).1.toFinset = colAt h P (y0 + k') at hset
          rw [hset]
          exact htri hit k' (by omega)
      have hstep := hchk _ _ _ _ hchk_step k' (by omega) hallow hpos_prev
      have hw : (cols[(idx (k' + 2)).1]).2 = (colAt h P (y0 + k')).card :=
        (Classical.choose_spec (hcol_exists k')).2
      have hsc := sliceCount_succ h P y0 k'
      have hpk := hpos_base P y0 (k' + 1) hk
      have hmul : stepCost * (k' + 1) = stepCost * k' + stepCost := by ring
      change _ ≤ get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) + stepCost at hstep
      change get (getEntry d (cols[(idx (k' + 1)).1]).1 cols (table.getD (idx (k' + 1)).1 []) (idx k').1) k' + (cols[(idx (k' + 2)).1]).2 ≤ _ at hstep
      have hres : get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) > 0 ∧
          offset + sliceCount h P y0 (k' + 1) ≤
            get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) +
            stepCost * (k' + 1) := ⟨by omega, by omega⟩
      exact hres
  by_cases hdrop : ∃ k, K_base ≤ k ∧ k ≤ t ∧
      sliceCount h P y0 k ≤ stepCost * k - (offset - delta)
  · exact Or.inr hdrop
  · left
    push Not at hdrop
    have hpos_tail : ∀ k, K_base ≤ k → k ≤ t →
        stepCost * k < (offset - delta) + sliceCount h P y0 k := by
      intro k hk1 hk2; have := hdrop k hk1 hk2; omega
    have hbridge_e : ∀ r ∈ table.getD (idx (K_base + 1)).1 [],
        get r K_base ≤ tailGet r + delta := by
      have hb := hbridge.2
      rw [List.all_eq_true] at hb
      have hlt := htbl_fin (idx (K_base + 1))
      have hgetD : table.getD (idx (K_base + 1)).1 [] = table[(idx (K_base + 1)).1]'hlt := by
        simp [List.getD_eq_getElem?_getD, hlt]
      rw [hgetD]
      have hr := hb (table[(idx (K_base + 1)).1]'hlt) (List.getElem_mem _)
      rw [List.all_eq_true] at hr
      intro r hr'; simpa using hr r hr'
    have hmax_e : ∀ j (hj : j < table.length), ∀ r ∈ table[j], tailGet r ≤ M := by
      intro j hj r hr
      have hm := hmax.2
      rw [List.all_eq_true] at hm
      have hrow := hm table[j] (List.getElem_mem _)
      rw [List.all_eq_true] at hrow
      simpa using hrow r hr
    have hstep_tail : ∀ k, K_base ≤ k → k ≤ t →
        tailGet (getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1) > 0 ∧
        (offset - delta) + sliceCount h P y0 k ≤
          tailGet (getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1) + stepCost * k := by
      intro k hk1 hk2
      obtain ⟨m, rfl⟩ : ∃ m, k = K_base + m := ⟨k - K_base, by omega⟩
      induction m with
      | zero =>
        simp only [Nat.add_zero]
        have hbw := (hbase_walk K_base le_rfl).2
        let e := getEntry d (cols[(idx (K_base + 1)).1]).1 cols (table.getD (idx (K_base + 1)).1 []) (idx K_base).1
        have hmem := getEntry_mem_or d (cols[(idx (K_base + 1)).1]).1 cols (table.getD (idx (K_base + 1)).1 []) (idx K_base).1
        have hbr : get e K_base ≤ tailGet e + delta := by
          rcases hmem with h0 | hmem'
          · rw [show e = d from h0]; exact hbridge.1
          · exact hbridge_e e hmem'
        have hpt := hpos_tail K_base le_rfl hk2
        dsimp only [e] at hbr
        refine ⟨by omega, by omega⟩
      | succ m' ih =>
        have hk'1 : K_base ≤ K_base + m' := by omega
        have hk'2 : K_base + m' ≤ t := by omega
        obtain ⟨hpos_prev, hle_prev⟩ := ih hk'1 hk'2
        have hchk_step := hspec (idx (K_base + m')).1 (idx (K_base + m' + 1)).1 (idx (K_base + m' + 2)).1
          (idx (K_base + m')).2 (idx (K_base + m' + 1)).2 (idx (K_base + m' + 2)).2
          (hidx_adj (K_base + m')) (hidx_adj (K_base + m' + 1)) (hidx_ok2 (K_base + m'))
        have hstep := htail_chk _ _ _ _ hchk_step hpos_prev
        have hw : (cols[(idx (K_base + m' + 2)).1]).2 = (colAt h P (y0 + (K_base + m'))).card :=
          (Classical.choose_spec (hcol_exists (K_base + m'))).2
        have hsc := sliceCount_succ h P y0 (K_base + m')
        have hpt := hpos_tail (K_base + (m' + 1)) (by omega) hk2
        have hmul : stepCost * (K_base + (m' + 1)) = stepCost * (K_base + m') + stepCost := by ring
        rw [show K_base + (m' + 1) = K_base + m' + 1 from rfl] at hpt hmul
        have hres : tailGet (getEntry d (cols[(idx (K_base + m' + 2)).1]).1 cols
              (table.getD (idx (K_base + m' + 2)).1 []) (idx (K_base + m' + 1)).1) > 0 ∧
            (offset - delta) + sliceCount h P y0 (K_base + m' + 1) ≤
              tailGet (getEntry d (cols[(idx (K_base + m' + 2)).1]).1 cols
                (table.getD (idx (K_base + m' + 2)).1 []) (idx (K_base + m' + 1)).1) +
              stepCost * (K_base + m' + 1) := ⟨by omega, by omega⟩
        exact hres
    obtain ⟨_, hfin⟩ := hstep_tail t ht le_rfl
    have hmem := getEntry_mem_or d (cols[(idx (t + 1)).1]).1 cols (table.getD (idx (t + 1)).1 []) (idx t).1
    have hleM : tailGet (getEntry d (cols[(idx (t + 1)).1]).1 cols (table.getD (idx (t + 1)).1 []) (idx t).1) ≤ M := by
      rcases hmem with h0 | hmem'
      · rw [h0]; exact hmax.1
      · have hlt := htbl_fin (idx (t + 1))
        have hgetD : table.getD (idx (t + 1)).1 [] = table[(idx (t + 1)).1]'hlt := by
          simp [List.getD_eq_getElem?_getD, hlt]
        have hmem'' : getEntry d (cols[(idx (t + 1)).1]).1 cols (table.getD (idx (t + 1)).1 []) (idx t).1 ∈
            table[(idx (t + 1)).1]'hlt := hgetD ▸ hmem'
        exact hmax_e (idx (t + 1)).1 hlt _ hmem''
    omega
def chkK (cost w3 p n : Nat) : Bool :=
  if p > 0 then p + w3 ≤ n + cost else true
lemma chkK_mp {cost w3 p n : Nat} (h : chkK cost w3 p n = true) (hp : p > 0) :
    p + w3 ≤ n + cost := by
  simpa [chkK, hp] using h
structure U20 where
  u0 : Nat
  u1 : Nat
  u2 : Nat
  u3 : Nat
  u4 : Nat
  u5 : Nat
  u6 : Nat
  u7 : Nat
  u8 : Nat
  u9 : Nat
  u10 : Nat
  u11 : Nat
  u12 : Nat
  u13 : Nat
  u14 : Nat
  u15 : Nat
  u16 : Nat
  u17 : Nat
  u18 : Nat
  uE : Nat
def U20.zero : U20 := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def U20.get (r : U20) : Nat → Nat
  | 0 => r.u0 | 1 => r.u1 | 2 => r.u2 | 3 => r.u3 | 4 => r.u4
  | 5 => r.u5 | 6 => r.u6 | 7 => r.u7 | 8 => r.u8 | 9 => r.u9
  | 10 => r.u10 | 11 => r.u11 | 12 => r.u12 | 13 => r.u13 | 14 => r.u14
  | 15 => r.u15 | 16 => r.u16 | 17 => r.u17 | 18 => r.u18 | _ => r.uE
def chkU20 (w3 _mr3 : Nat) (p n : U20) : Bool :=
  chkK 2 w3 p.u0 n.u1 && chkK 2 w3 p.u1 n.u2 && chkK 2 w3 p.u2 n.u3 &&
  chkK 2 w3 p.u3 n.u4 && chkK 2 w3 p.u4 n.u5 && chkK 2 w3 p.u5 n.u6 &&
  chkK 2 w3 p.u6 n.u7 && chkK 2 w3 p.u7 n.u8 && chkK 2 w3 p.u8 n.u9 &&
  chkK 2 w3 p.u9 n.u10 && chkK 2 w3 p.u10 n.u11 && chkK 2 w3 p.u11 n.u12 &&
  chkK 2 w3 p.u12 n.u13 && chkK 2 w3 p.u13 n.u14 && chkK 2 w3 p.u14 n.u15 &&
  chkK 2 w3 p.u15 n.u16 && chkK 2 w3 p.u16 n.u17 && chkK 2 w3 p.u17 n.u18 &&
  chkK 2 w3 p.uE n.uE
def tableU20 : List (List U20) := [[⟨40,38,36,38,37,37,37,37,37,37,37,36,36,36,36,36,36,36,36,1⟩,⟨0,0,37,38,38,38,38,37,37,37,37,37,37,37,37,37,37,37,37,1⟩,⟨0,0,37,38,38,38,37,38,37,37,37,37,37,37,37,
  37,37,37,37,1⟩,⟨0,0,37,38,38,38,38,38,38,37,37,37,37,37,37,37,37,37,37,1⟩,⟨0,0,37,38,38,38,38,37,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,2⟩,⟨0,0,37,
  38,38,38,38,38,37,37,37,37,37,37,37,37,37,37,37,1⟩,⟨0,0,38,39,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,2⟩,⟨0,0,37,38,38,38,38,38,37,37,
  37,37,37,37,37,37,37,37,37,1⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,
  38,38,2⟩,⟨0,0,37,38,38,38,38,37,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,38,
  38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,2⟩,⟨0,0,39,38,39,38,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,37,38,38,38,38,38,38,37,37,37,
  37,37,37,37,37,37,37,1⟩,⟨0,0,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,
  2⟩,⟨0,0,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,38,39,38,
  39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,37,38,38,38,37,38,37,37,37,37,37,37,37,37,37,37,37,1⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,
  38,37,37,37,37,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,
  39,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,38,39,38,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,38,39,39,38,39,38,
  38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,2⟩,⟨0,0,39,38,39,38,38,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,38,39,39,38,39,38,38,38,38,38,38,38,38,
  38,38,38,2⟩,⟨0,0,39,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,37,38,38,38,38,37,37,37,37,37,37,37,37,37,37,37,37,1⟩,⟨0,0,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,38,
  38,38,38,38,38,38,38,38,38,38,38,37,37,37,37,2⟩,⟨0,0,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,38,39,39,39,38,38,38,38,
  38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,38,39,38,38,39,38,38,38,38,38,38,38,38,38,38,
  38,2⟩,⟨0,0,38,39,38,38,38,38,38,38,38,38,38,37,37,37,37,37,37,2⟩,⟨0,0,39,39,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,38,39,38,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,38,39,
  38,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,38,38,38,38,38,38,38,38,38,38,37,37,37,37,37,2⟩,⟨0,0,39,38,39,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,38,39,39,38,38,38,38,38,38,38,
  38,38,38,38,38,38,2⟩,⟨0,0,39,39,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,38,39,38,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,40,38,39,39,39,39,38,39,38,38,38,38,38,38,38,38,38,3⟩],
  [⟨0,39,37,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,
  38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,38,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,39,39,38,38,38,38,38,38,38,38,
  38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,
  39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,38,39,38,38,38,38,
  38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,
  39,39,39,3⟩,⟨0,0,39,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,39,39,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,
  39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,
  39,39,38,38,38,38,38,38,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,
  39,3⟩,⟨0,0,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,39,37,39,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,39,39,38,39,38,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,39,
  39,39,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,38,39,38,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,
  38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,
  3⟩,⟨0,0,38,39,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,
  39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,
  39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,40,39,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,
  39,37,39,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,
  39,38,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,38,39,39,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,39,39,39,38,39,39,39,38,38,38,38,
  38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,
  39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,
  39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,
  38,38,3⟩,⟨0,0,40,39,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,
  39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,40,40,39,39,40,39,39,39,39,39,
  39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,40,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,39,37,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,
  37,2⟩,⟨0,0,38,39,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,
  39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,38,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,
  39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,
  ⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,3⟩,⟨0,0,39,38,39,39,39,39,
  39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,39,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,38,40,39,39,39,39,39,39,39,38,38,38,
  38,38,38,38,3⟩,⟨0,0,38,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,
  39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,40,40,39,40,39,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,
  39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,
  38,38,38,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,
  40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,
  40,40,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩],[⟨0,39,37,39,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,39,39,39,39,38,38,38,38,38,38,38,38,38,38,
  38,38,2⟩,⟨0,0,38,39,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,
  39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,38,39,39,39,38,38,38,38,
  38,38,38,38,38,38,38,2⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,
  3⟩,⟨0,0,38,39,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,
  39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,
  39,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,40,39,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,
  40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,40,39,39,39,
  39,39,39,39,39,39,39,38,38,38,38,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,40,39,39,39,39,39,39,39,39,
  39,39,39,39,3⟩,⟨0,0,40,40,40,39,40,40,40,40,39,40,39,39,39,39,39,39,39,4⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩,⟨0,0,39,
  39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,39,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,41,39,40,40,40,40,40,40,
  40,39,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,40,39,39,39,39,39,39,39,39,
  39,39,39,3⟩,⟨0,0,39,40,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,39,37,
  39,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,38,39,39,39,38,38,
  38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,39,39,39,39,39,38,38,38,38,38,38,38,38,
  38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,
  39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,
  39,39,39,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,
  3⟩,⟨0,0,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,
  39,39,39,39,39,39,39,39,38,38,38,38,3⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,40,39,40,39,40,39,39,39,39,39,39,39,
  39,39,39,39,39,3⟩],[⟨0,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,
  ⟨0,0,39,40,39,40,39,39,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,
  39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,39,40,40,40,39,39,39,39,39,39,39,39,39,
  39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,
  39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,40,40,39,40,39,
  39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,
  39,39,39,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,
  40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,39,40,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,4⟩,⟨0,0,39,40,39,40,40,39,39,39,
  39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,39,37,38,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,39,39,39,39,38,38,38,38,38,38,38,38,38,
  38,38,38,2⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,38,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,
  39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,38,39,39,39,39,39,38,38,
  38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,
  38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,38,39,39,
  39,39,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,38,38,38,3⟩,⟨0,0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,38,39,39,38,38,38,38,38,38,
  38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,3⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,
  ⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,39,40,39,40,
  40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,40,38,39,39,39,39,38,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,
  39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,38,38,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,
  40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,39,39,39,
  39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,
  40,40,40,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,40,39,40,39,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,
  39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,40,39,39,39,
  39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,39,38,38,38,38,38,
  38,38,38,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,
  40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,41,39,40,40,40,40,40,40,40,
  39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,
  39,4⟩,⟨0,0,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,
  39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,
  39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,39,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,
  4⟩],[⟨0,41,39,40,40,40,40,39,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,41,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,39,37,39,38,
  38,38,38,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,39,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,39,39,38,38,38,
  38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,38,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,38,39,38,39,39,39,38,38,38,38,38,38,38,38,38,38,38,
  2⟩,⟨0,0,39,40,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,
  39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,38,39,39,38,38,38,38,38,38,38,38,38,
  38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,
  39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,39,39,40,39,39,
  39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,38,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,40,39,39,39,39,39,39,39,39,39,39,39,39,39,
  39,39,39,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,
  39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,
  39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,39,39,39,39,39,39,39,39,39,
  39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,41,39,40,
  40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,40,39,40,39,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,39,40,40,40,39,39,39,
  39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,
  40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,39,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,39,
  39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,39,40,40,40,40,39,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,39,40,40,40,39,39,39,39,
  39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,
  4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,39,40,40,40,40,39,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,41,40,40,40,40,
  40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,
  39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,4⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,
  ⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,39,40,
  39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,
  39,39,39,39,39,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,41,40,41,41,40,41,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,
  40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,40,40,
  40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,39,39,
  39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,39,39,39,39,4⟩,⟨0,0,
  40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,41,40,41,40,41,41,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,41,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,41,41,40,40,40,
  40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,39,37,39,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,38,39,38,38,38,38,38,38,
  38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,38,39,38,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,
  38,39,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,40,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,38,39,39,39,39,39,38,
  38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,
  39,39,39,3⟩,⟨0,0,38,39,39,38,39,38,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,
  39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,40,39,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,40,38,39,39,39,39,39,39,39,
  38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,
  39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,
  40,40,40,40,40,40,40,40,40,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,40,39,40,39,40,40,40,
  39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,39,40,39,40,40,40,39,39,39,39,39,39,39,
  39,4⟩,⟨0,0,40,40,40,39,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,
  40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,39,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,
  39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,40,39,40,39,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,
  38,3⟩,⟨0,0,39,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,
  40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,39,40,39,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,
  40,40,40,40,40,40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,
  4⟩,⟨0,0,40,41,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,
  39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,
  39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,
  4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,39,39,39,39,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,41,40,41,40,41,41,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,41,40,40,
  40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,41,41,40,41,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,40,39,40,39,39,39,39,39,
  39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,
  3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,41,40,40,
  41,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,41,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,41,41,40,41,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,41,40,40,40,40,40,40,40,
  39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,41,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,39,37,38,38,38,38,38,38,38,37,37,37,37,37,37,37,37,37,2⟩,⟨0,0,38,39,39,39,38,38,38,38,38,38,38,38,38,38,38,
  38,38,2⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,38,39,39,38,39,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,
  39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,3⟩,⟨0,0,39,38,39,39,39,39,39,38,38,38,
  38,38,38,38,38,38,38,2⟩,⟨0,0,38,39,39,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,
  3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,38,39,38,39,39,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,
  39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,40,39,39,39,39,39,39,39,39,39,39,39,
  39,39,39,39,39,3⟩,⟨0,0,38,38,39,38,38,38,38,38,38,38,38,38,38,38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,38,39,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩,⟨0,0,
  39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,38,38,38,38,38,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,38,39,39,39,39,39,
  39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,40,39,39,40,39,39,39,39,39,39,39,39,39,39,38,38,38,3⟩,⟨0,0,40,38,40,39,39,39,39,39,39,39,38,38,38,38,38,38,38,3⟩],[⟨0,40,38,39,39,39,39,38,39,38,38,38,38,38,38,
  38,38,38,38,2⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,
  39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,39,40,40,40,40,40,
  39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,39,40,40,40,39,39,39,39,39,39,39,39,
  39,39,3⟩,⟨0,0,40,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,
  40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,40,39,39,39,39,
  39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,39,39,39,39,
  39,4⟩,⟨0,0,40,39,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,
  39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,
  40,40,40,40,40,40,40,4⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,
  3⟩,⟨0,0,40,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,40,38,39,39,39,
  39,38,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,40,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,
  39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,39,39,39,39,39,39,39,39,39,39,38,38,3⟩,
  ⟨0,0,40,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,
  40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,41,39,40,40,40,40,39,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,
  40,40,40,40,40,4⟩,⟨0,0,40,41,40,41,40,40,40,40,40,40,40,40,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,
  ⟨0,0,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,39,39,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,40,39,
  39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,39,40,40,40,40,39,39,39,39,39,39,
  39,39,39,39,3⟩,⟨0,0,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩,⟨0,0,40,
  40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,40,40,40,40,39,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,40,40,40,40,
  40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,41,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,41,40,41,40,41,41,41,40,40,40,40,40,40,40,
  40,40,40,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,41,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,
  38,39,39,39,39,39,39,39,38,38,38,38,38,38,38,38,38,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,39,40,39,39,
  39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,39,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,38,
  38,38,38,3⟩,⟨0,0,40,39,40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,39,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,40,39,40,40,40,40,39,40,39,39,39,39,39,39,39,4⟩,⟨0,0,40,39,
  40,40,40,40,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,4⟩],[⟨0,41,39,40,40,40,40,39,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,
  40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,39,39,39,39,39,39,4⟩,⟨0,0,41,40,41,40,41,41,41,40,40,40,40,40,40,40,40,
  40,40,4⟩,⟨0,0,41,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,
  41,40,40,40,40,40,40,40,40,40,40,39,39,39,39,4⟩,⟨0,0,41,40,41,40,41,41,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,41,40,40,40,40,40,
  40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,39,39,39,39,4⟩,⟨0,0,41,40,41,40,41,41,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,40,38,39,39,39,39,39,39,39,38,38,38,38,38,38,
  38,38,38,3⟩,⟨0,0,39,40,40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,39,40,40,39,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,39,40,
  40,40,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,39,39,40,39,39,39,39,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,
  40,40,39,39,39,39,39,39,4⟩,⟨0,0,40,39,40,40,40,40,40,39,39,39,39,39,39,39,39,39,39,3⟩],[⟨0,41,39,40,40,40,40,39,40,39,39,39,39,39,39,39,39,39,39,3⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,
  40,40,4⟩,⟨0,0,40,41,40,41,40,40,40,40,40,40,40,40,39,39,39,39,39,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,41,
  41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,40,40,40,40,40,40,40,39,39,39,39,39,39,39,39,39,4⟩,⟨0,0,40,40,41,40,40,40,40,40,
  40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,41,40,41,41,40,41,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,41,39,40,40,40,40,39,40,40,39,39,39,39,39,39,
  39,39,39,4⟩,⟨0,0,40,41,40,41,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩,⟨0,0,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,40,4⟩],[⟨0,42,40,41,41,41,41,40,41,40,40,40,40,40,40,40,40,40,40,4⟩]]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
lemma u20_fused_ok : checkFused 10 chkU20 tableU20 = true := by decide
lemma u20_init_ok : 40 ≤ (getEntry U20.zero [] (genColsStep 10 10 0 [] 0) tableU20[0]! 0).u0 := by decide
lemma u20_bridge_ok : tableU20.all (fun row => row.all fun r => r.u9 ≤ r.uE + 36) = true := by decide
lemma u20_maxE_ok : tableU20.all (fun row => row.all fun r => r.uE ≤ 4) = true := by decide
lemma u20_maxQ_ok : tableU20.all (fun row => row.all fun r =>
    (List.range 19).all fun k => r.get k ≤ 42) = true := by decide
lemma chkU20_step (w3 mr3 : Nat) (p n : U20) (h : chkU20 w3 mr3 p n = true)
    (k : Nat) (hk : k < 18) (_ : (if false then mr3 ≤ k + 1 else true)) (hp : p.get k > 0) :
    p.get k + w3 ≤ n.get (k + 1) + 2 := by
  simp only [chkU20, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, _⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · exact chkK_mp h0 hp
  · exact chkK_mp h1 hp
  · exact chkK_mp h2 hp
  · exact chkK_mp h3 hp
  · exact chkK_mp h4 hp
  · exact chkK_mp h5 hp
  · exact chkK_mp h6 hp
  · exact chkK_mp h7 hp
  · exact chkK_mp h8 hp
  · exact chkK_mp h9 hp
  · exact chkK_mp h10 hp
  · exact chkK_mp h11 hp
  · exact chkK_mp h12 hp
  · exact chkK_mp h13 hp
  · exact chkK_mp h14 hp
  · exact chkK_mp h15 hp
  · exact chkK_mp h16 hp
  · exact chkK_mp h17 hp
  · omega
lemma chkU20_tail (w3 mr3 : Nat) (p n : U20) (h : chkU20 w3 mr3 p n = true)
    (hp : p.uE > 0) : p.uE + w3 ≤ n.uE + 2 := by
  simp only [chkU20, Bool.and_eq_true] at h
  exact chkK_mp h.2 hp
structure V25 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat
  v16 : Nat
  v17 : Nat
  v18 : Nat
  v19 : Nat
  v20 : Nat
  v21 : Nat
  v22 : Nat
  v23 : Nat
  vE : Nat
def V25.zero : V25 := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def V25.get (r : V25) : Nat → Nat
  | 0 => r.v0 | 1 => r.v1 | 2 => r.v2 | 3 => r.v3 | 4 => r.v4 | 5 => r.v5
  | 6 => r.v6 | 7 => r.v7 | 8 => r.v8 | 9 => r.v9 | 10 => r.v10 | 11 => r.v11
  | 12 => r.v12 | 13 => r.v13 | 14 => r.v14 | 15 => r.v15 | 16 => r.v16 | 17 => r.v17
  | 18 => r.v18 | 19 => r.v19 | 20 => r.v20 | 21 => r.v21 | 22 => r.v22 | 23 => r.v23
  | _ => r.vE
def chkV25 (w3 mr3 : Nat) (p n : V25) : Bool :=
  (if mr3 ≤ 1 then chkK 2 w3 p.v0 n.v1 else true) &&
  (if mr3 ≤ 2 then chkK 2 w3 p.v1 n.v2 else true) &&
  (if mr3 ≤ 3 then chkK 2 w3 p.v2 n.v3 else true) &&
  (if mr3 ≤ 4 then chkK 2 w3 p.v3 n.v4 else true) &&
  (if mr3 ≤ 5 then chkK 2 w3 p.v4 n.v5 else true) &&
  (if mr3 ≤ 6 then chkK 2 w3 p.v5 n.v6 else true) &&
  (if mr3 ≤ 7 then chkK 2 w3 p.v6 n.v7 else true) &&
  (if mr3 ≤ 8 then chkK 2 w3 p.v7 n.v8 else true) &&
  (if mr3 ≤ 9 then chkK 2 w3 p.v8 n.v9 else true) &&
  chkK 2 w3 p.v9 n.v10 && chkK 2 w3 p.v10 n.v11 && chkK 2 w3 p.v11 n.v12 &&
  chkK 2 w3 p.v12 n.v13 && chkK 2 w3 p.v13 n.v14 && chkK 2 w3 p.v14 n.v15 &&
  chkK 2 w3 p.v15 n.v16 && chkK 2 w3 p.v16 n.v17 && chkK 2 w3 p.v17 n.v18 &&
  chkK 2 w3 p.v18 n.v19 && chkK 2 w3 p.v19 n.v20 && chkK 2 w3 p.v20 n.v21 &&
  chkK 2 w3 p.v21 n.v22 && chkK 2 w3 p.v22 n.v23 &&
  chkK 2 w3 p.vE n.vE
def tableV25 : List (List V25) := [[⟨60,58,56,55,53,52,51,50,50,49,49,49,49,49,48,48,48,48,48,48,48,48,48,48,11⟩,⟨0,0,0,0,0,0,0,0,0,0,0,49,49,49,49,49,49,49,49,49,49,49,49,49,11⟩,⟨0,0,0,0,0,0,0,0,0,0,
  50,49,49,49,49,49,49,49,49,49,49,49,49,49,11⟩,⟨0,0,0,0,0,0,0,0,0,50,49,49,49,49,49,49,49,49,49,49,49,49,49,49,11⟩,⟨0,0,0,0,0,0,0,0,50,49,49,49,49,49,49,49,49,49,49,49,49,49,49,49,11⟩,⟨0,0,0,0,0,0,0,0,
  0,0,0,50,50,50,50,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,51,50,49,50,49,49,49,49,49,49,49,49,49,49,49,49,49,11⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,49,50,50,50,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,
  0,0,0,50,50,49,50,50,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,52,51,50,50,49,49,49,49,49,49,49,49,49,49,49,49,49,49,11⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,
  0,0,0,0,0,50,50,49,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,50,50,49,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,53,52,50,50,50,49,49,50,49,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,
  0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,50,49,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,
  ⟨0,0,0,0,0,0,0,0,51,50,49,50,50,50,50,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,54,52,51,51,50,49,50,50,49,49,49,49,49,49,49,49,49,49,
  49,49,11⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,49,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,
  50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,52,50,49,50,50,49,50,50,50,50,50,50,
  50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,49,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,55,54,52,51,51,50,49,50,49,49,49,49,49,
  49,49,49,49,49,49,49,49,11⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,49,50,50,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,49,50,50,50,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,50,50,49,50,50,50,
  50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,52,50,49,50,50,49,
  50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,49,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,52,51,50,50,50,
  50,50,50,50,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,
  50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,57,55,53,53,52,50,50,50,49,49,49,49,49,49,49,49,49,49,49,49,49,49,11⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,
  0,0,0,0,50,49,49,50,49,50,50,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,50,50,49,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,49,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,
  0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,
  0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,52,51,50,50,50,49,50,50,49,50,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,
  0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,50,49,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,53,52,50,50,50,49,49,50,50,49,50,50,49,49,49,49,49,49,49,
  12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,50,49,51,50,50,50,50,50,50,50,50,50,50,
  50,13⟩,⟨0,0,0,0,0,0,0,0,51,51,49,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,13⟩],[⟨0,0,0,0,0,0,0,0,0,0,50,50,49,50,49,49,49,49,49,49,49,
  49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,
  50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,
  50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,50,51,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,
  50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,50,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,
  51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,
  51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,50,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,
  50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,50,51,51,50,
  50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,51,
  51,51,51,51,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,51,51,50,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,50,51,
  51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,0,50,50,49,50,50,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,50,
  51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,
  0,51,50,50,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,50,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,
  0,0,0,50,51,51,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,50,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,
  0,0,0,0,0,50,51,51,50,51,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,
  0,0,0,0,0,0,0,51,50,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,51,50,50,50,50,50,50,50,50,13⟩,
  ⟨0,0,0,0,0,0,0,0,0,51,50,50,51,51,50,51,51,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,52,50,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,49,49,49,49,49,49,49,49,49,
  49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,
  50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,50,50,51,50,50,50,50,50,50,50,
  50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,50,50,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,
  51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,50,51,51,50,51,51,50,51,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,
  50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,51,51,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,
  51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,50,50,50,50,
  50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,
  51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,51,50,51,51,50,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,50,
  50,51,51,50,51,51,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,51,51,50,50,50,50,50,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,
  0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,52,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,
  0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,51,51,51,50,50,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,
  0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,51,50,51,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,
  0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,52,51,50,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,
  0,0,0,0,0,0,0,0,0,0,51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,52,51,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,
  ⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,
  12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,52,51,51,51,50,51,51,50,50,50,50,50,50,50,50,50,
  50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,51,51,51,50,50,51,50,50,51,51,50,50,50,50,50,
  50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,50,50,50,50,50,50,50,
  50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,
  51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,
  51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,52,51,50,50,50,50,50,50,49,49,
  49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,
  50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,53,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,
  51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,52,52,51,50,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,
  51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,52,52,51,
  50,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,51,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,
  0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,53,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,
  0,0,0,0,0,51,50,50,51,50,51,51,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,53,51,51,51,50,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,
  0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],
  [⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,
  13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,52,52,51,51,51,51,51,51,51,51,
  51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,
  51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,52,52,51,51,51,51,51,51,51,
  51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,
  51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,52,51,51,51,
  51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,53,52,51,51,50,50,50,50,50,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,50,
  50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,
  51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,53,52,52,51,50,50,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,
  51,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,50,51,50,50,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,
  0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,53,52,52,51,50,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,
  0,0,0,51,51,50,51,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,
  0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,54,53,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,
  0,0,0,0,0,0,0,51,50,50,51,50,51,51,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,52,51,50,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,
  0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,
  ⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,
  14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,52,51,51,51,51,51,51,51,51,51,
  51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,52,51,51,51,51,51,51,51,51,51,
  51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,
  51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,52,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,
  51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,52,51,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,52,51,51,
  51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,52,51,51,
  51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,
  51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,54,53,52,51,51,
  50,50,50,50,50,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,
  0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,
  0,52,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,50,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,
  55,53,52,52,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,
  0,0,0,0,0,0,0,0,51,51,50,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,52,51,50,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,
  ⟨0,0,0,0,0,0,0,52,51,50,50,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,50,51,51,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,
  13⟩,⟨0,0,0,0,54,54,52,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,51,50,51,51,50,50,50,50,50,
  50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,50,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,
  51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,
  51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,50,
  50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,
  51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,
  51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,51,52,52,52,
  52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,
  51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,
  51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,52,
  52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,52,51,50,51,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,
  52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,
  0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,
  0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,53,52,51,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,
  0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,52,52,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,
  0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,53,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,52,51,51,51,51,51,51,51,51,51,51,14⟩,
  ⟨0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,51,51,51,51,51,51,51,51,51,51,
  14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,
  52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,56,54,53,52,51,51,50,50,50,50,50,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,
  50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,
  50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,52,51,50,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,51,51,50,50,
  50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,53,52,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,
  51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,56,54,53,53,51,51,51,50,50,
  50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,51,50,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,
  50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,50,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,51,
  51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,53,
  52,51,51,50,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,
  0,0,0,0,52,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,
  0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,
  0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,
  0,0,0,0,0,0,0,0,0,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,51,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,
  ⟨0,0,0,0,0,0,0,0,0,0,52,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,
  51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,50,51,51,51,51,51,51,51,51,51,
  51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,52,52,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,52,51,51,51,51,51,
  51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,
  51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,
  52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,52,52,52,52,52,52,
  52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,52,52,51,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,
  52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,52,52,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,
  51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,53,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,52,52,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,
  52,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,
  0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,53,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,
  0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,
  0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,53,52,51,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,
  ⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,
  13⟩,⟨0,0,0,0,0,0,54,52,51,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,52,51,52,51,51,51,51,51,51,
  51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,52,52,51,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,51,51,
  51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,53,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,52,52,51,52,52,51,51,51,51,
  51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,53,52,51,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,57,56,54,53,52,51,51,50,50,50,50,50,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,
  50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,
  50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,52,51,50,51,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,
  51,50,51,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,53,52,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,
  0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,51,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,53,53,
  51,51,51,50,50,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,
  0,0,0,0,52,51,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,51,51,50,50,51,51,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,
  0,0,0,0,0,0,0,0,51,51,50,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,
  0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,
  ⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,
  13⟩],[⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,
  51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,52,52,51,51,51,51,51,
  51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,
  51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,
  51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,52,52,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,52,52,51,51,51,51,51,
  50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,53,52,51,51,51,51,
  51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,52,52,51,51,
  52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,0,52,
  52,51,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,53,52,
  51,51,51,51,51,51,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,
  0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,54,52,51,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,
  0,0,0,0,0,0,52,51,51,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,52,52,51,51,52,52,51,51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,
  0,0,0,0,0,0,0,0,52,52,52,52,52,51,52,52,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,53,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],
  [⟨0,0,0,0,0,0,0,0,0,52,52,51,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,53,52,51,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,54,53,52,52,51,51,51,51,51,50,50,50,50,50,50,50,
  50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,
  51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,51,51,51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,
  51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,52,52,51,52,52,51,51,
  51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,53,52,52,52,52,52,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,
  52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,59,57,55,54,53,52,51,51,50,50,50,50,49,49,49,49,49,49,49,49,49,49,49,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,
  50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,
  0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,52,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,50,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,
  0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,52,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,
  0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,54,52,51,51,51,50,50,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,
  0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,50,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,50,50,51,51,50,51,50,50,50,50,50,50,50,50,13⟩,
  ⟨0,0,0,0,0,0,0,0,52,51,50,51,51,50,51,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,55,53,52,52,51,50,50,50,50,50,50,50,50,50,50,50,50,50,
  50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,
  51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,50,51,51,50,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,51,50,50,51,50,50,50,50,50,50,50,
  50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,50,50,50,50,50,50,50,50,50,13⟩],[⟨0,0,0,0,0,0,0,0,0,0,51,51,50,50,50,50,50,50,
  50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,
  51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,
  51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,
  51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,51,51,
  51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,0,51,51,50,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,
  51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,
  51,51,52,51,52,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,51,52,52,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,
  0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,52,51,50,51,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,
  0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,
  0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,
  0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,
  ⟨0,0,0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,14⟩],[⟨0,0,0,0,0,0,0,52,52,50,51,51,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,
  13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,
  52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,50,51,51,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,
  51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,53,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,
  51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,
  52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,53,52,51,51,51,50,50,50,50,50,50,
  50,50,50,50,50,50,50,12⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,50,51,51,51,51,
  51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,53,52,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,52,
  52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,53,53,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,
  51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,52,51,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,0,
  52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,51,52,52,52,52,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,
  0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,53,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,
  0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,53,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,
  0,54,53,52,52,51,51,51,51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,
  0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,
  ⟨0,0,0,0,0,54,53,52,52,51,51,51,51,51,51,51,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,
  51,13⟩,⟨0,0,0,0,0,0,0,0,0,52,51,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,
  51,51,14⟩],[⟨0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,
  52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,51,52,52,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,
  52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,51,51,
  51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,53,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,53,52,51,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,
  52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,53,52,51,52,52,52,52,52,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,53,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,55,54,52,52,52,51,51,51,
  51,50,50,50,50,50,50,50,50,50,50,50,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,51,51,
  51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,52,51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,52,52,
  51,51,51,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,51,51,52,52,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,51,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩],[⟨0,0,0,0,0,0,0,
  0,0,0,52,52,51,51,51,51,51,51,51,51,51,51,51,51,13⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,51,52,52,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,
  0,0,0,0,52,52,51,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,52,52,51,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,
  0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,53,52,51,52,52,51,51,51,51,51,51,51,51,51,51,51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,
  ⟨0,0,0,0,0,0,0,0,53,52,51,52,52,51,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,53,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,53,53,51,52,52,52,51,51,51,51,51,51,51,51,51,51,
  51,14⟩,⟨0,0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩,⟨0,0,0,0,0,0,0,0,0,0,52,52,52,52,52,52,52,52,52,52,52,52,52,52,14⟩],[⟨0,0,0,0,0,0,0,0,0,0,53,53,52,52,52,52,52,52,52,52,52,52,
  52,52,14⟩]]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
lemma v25_fused_ok : checkFused 10 chkV25 tableV25 = true := by decide
lemma v25_init_ok : 60 ≤ (getEntry V25.zero [] (genColsStep 10 10 0 [] 0) tableV25[0]! 0).v0 := by decide
lemma v25_bridge_ok : tableV25.all (fun row => row.all fun r => r.v12 ≤ r.vE + 38) = true := by decide
lemma v25_maxE_ok : tableV25.all (fun row => row.all fun r => r.vE ≤ 14) = true := by decide
def v25Cap : Nat → Nat
  | 0 => 60 | 1 => 59 | 2 => 57 | 3 => 56 | 4 => 55 | 5 => 54
  | 6 => 54 | 7 => 53 | 8 => 53 | 9 => 53 | 10 => 53 | 11 => 53 | 12 => 52 | _ => 60
lemma v25_maxV_ok : tableV25.all (fun row => row.all fun r =>
    (List.range 13).all fun m => r.get m ≤ v25Cap m) = true := by decide
lemma chkV25_step (w3 mr3 : Nat) (p n : V25) (h : chkV25 w3 mr3 p n = true)
    (k : Nat) (hk : k < 23) (hmr : (if true then mr3 ≤ k + 1 else true)) (hp : p.get k > 0) :
    p.get k + w3 ≤ n.get (k + 1) + 2 := by
  simp only [↓reduceIte] at hmr
  simp only [chkV25, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, _⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · simp [hmr] at h0; exact chkK_mp h0 hp
  · simp [hmr] at h1; exact chkK_mp h1 hp
  · simp [hmr] at h2; exact chkK_mp h2 hp
  · simp [hmr] at h3; exact chkK_mp h3 hp
  · simp [hmr] at h4; exact chkK_mp h4 hp
  · simp [hmr] at h5; exact chkK_mp h5 hp
  · simp [hmr] at h6; exact chkK_mp h6 hp
  · simp [hmr] at h7; exact chkK_mp h7 hp
  · simp [hmr] at h8; exact chkK_mp h8 hp
  · exact chkK_mp h9 hp
  · exact chkK_mp h10 hp
  · exact chkK_mp h11 hp
  · exact chkK_mp h12 hp
  · exact chkK_mp h13 hp
  · exact chkK_mp h14 hp
  · exact chkK_mp h15 hp
  · exact chkK_mp h16 hp
  · exact chkK_mp h17 hp
  · exact chkK_mp h18 hp
  · exact chkK_mp h19 hp
  · exact chkK_mp h20 hp
  · exact chkK_mp h21 hp
  · exact chkK_mp h22 hp
  · omega
lemma chkV25_tail (w3 mr3 : Nat) (p n : V25) (h : chkV25 w3 mr3 p n = true)
    (hp : p.vE > 0) : p.vE + w3 ≤ n.vE + 2 := by
  simp only [chkV25, Bool.and_eq_true] at h
  exact chkK_mp h.2 hp
structure H5 where
  u0 : Nat
  u1 : Nat
  u2 : Nat
  u3 : Nat
  u4 : Nat
  uE : Nat
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  vE : Nat
def H5.zero : H5 := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
def H5.getU (r : H5) : Nat → Nat
  | 0 => r.u0 | 1 => r.u1 | 2 => r.u2 | 3 => r.u3 | 4 => r.u4 | _ => r.uE
def H5.getV (r : H5) : Nat → Nat
  | 0 => r.v0 | 1 => r.v1 | 2 => r.v2 | 3 => r.v3 | 4 => r.v4 | 5 => r.v5 | 6 => r.v6 | _ => r.vE
def chkH5 (w3 mr3 : Nat) (p n : H5) : Bool :=
  chkK 1 w3 p.u0 n.u1 && chkK 1 w3 p.u1 n.u2 && chkK 1 w3 p.u2 n.u3 &&
  chkK 1 w3 p.u3 n.u4 && chkK 1 w3 p.uE n.uE &&
  (if mr3 ≤ 1 then chkK 1 w3 p.v0 n.v1 else true) &&
  (if mr3 ≤ 2 then chkK 1 w3 p.v1 n.v2 else true) &&
  (if mr3 ≤ 3 then chkK 1 w3 p.v2 n.v3 else true) &&
  (if mr3 ≤ 4 then chkK 1 w3 p.v3 n.v4 else true) &&
  (if mr3 ≤ 5 then chkK 1 w3 p.v4 n.v5 else true) &&
  chkK 1 w3 p.v5 n.v6 && chkK 1 w3 p.vE n.vE
def tableH5 : List (List H5) := [[⟨20,19,18,19,19,3,20,19,18,18,17,17,17,3⟩,⟨0,0,19,19,19,3,0,0,0,0,0,0,18,4⟩,⟨0,0,19,19,19,3,0,0,0,0,0,18,18,4⟩,⟨0,0,19,20,19,4,0,0,0,0,18,17,17,4⟩,⟨0,0,19,19,19,3,0,
  0,0,18,18,17,17,4⟩,⟨0,0,20,19,20,4,0,0,0,0,0,0,18,4⟩,⟨0,0,19,19,19,3,0,0,19,18,17,18,18,4⟩,⟨0,0,20,20,19,4,0,0,0,0,0,0,18,4⟩,⟨0,0,20,19,20,4,0,0,0,0,0,18,18,4⟩],[⟨0,20,19,20,20,4,0,0,0,0,0,18,18,4⟩,
  ⟨0,0,20,20,20,4,0,0,0,0,0,18,18,5⟩,⟨0,0,20,20,20,4,0,0,0,0,0,18,18,5⟩,⟨0,0,20,20,20,4,0,0,0,0,0,19,19,5⟩],[⟨0,20,19,20,20,4,0,0,0,0,18,18,18,4⟩,⟨0,0,20,20,20,4,0,0,0,0,19,18,18,5⟩,⟨0,0,20,20,20,4,0,0,
  0,0,18,19,18,5⟩],[⟨0,20,19,20,20,4,0,0,0,19,18,18,18,4⟩,⟨0,0,20,20,20,4,0,0,0,0,0,0,19,5⟩,⟨0,0,20,20,20,4,0,0,0,19,18,18,19,5⟩,⟨0,0,21,20,20,5,0,0,0,0,0,0,19,5⟩],[⟨0,20,19,20,20,4,0,0,19,19,18,18,18,
  4⟩,⟨0,0,20,20,20,4,0,0,0,0,0,0,19,5⟩,⟨0,0,20,20,20,4,0,0,0,0,0,18,19,5⟩],[⟨0,21,20,21,21,5,0,0,0,0,0,19,19,5⟩],[⟨0,20,19,20,20,4,0,20,19,18,18,18,18,4⟩,⟨0,0,20,20,20,4,0,0,0,0,0,0,18,5⟩,⟨0,0,20,20,20,
  4,0,0,0,0,0,19,18,5⟩,⟨0,0,20,20,20,4,0,0,0,0,19,18,18,5⟩],[⟨0,21,20,20,21,5,0,0,0,0,0,19,19,5⟩,⟨0,0,21,20,21,5,0,0,0,0,0,19,19,5⟩],[⟨0,21,20,21,21,5,0,0,0,0,19,19,18,5⟩]]
lemma h5_fused_ok : checkFused 5 chkH5 tableH5 = true := by decide
lemma h5_initU_ok : 20 ≤ (getEntry H5.zero [] (genColsStep 5 5 0 [] 0) tableH5[0]! 0).u0 := by decide
lemma h5_initV_ok : 20 ≤ (getEntry H5.zero [] (genColsStep 5 5 0 [] 0) tableH5[0]! 0).v0 := by decide
lemma h5_bridgeU_ok : tableH5.all (fun row => row.all fun r => r.u4 ≤ r.uE + 16) = true := by decide
lemma h5_bridgeV_ok : tableH5.all (fun row => row.all fun r => r.v6 ≤ r.vE + 14) = true := by decide
lemma h5_maxU_ok : tableH5.all (fun row => row.all fun r =>
    ((List.range 5).all fun k => r.getU k ≤ 21) && (r.uE ≤ 5)) = true := by decide
lemma h5_maxV_ok : tableH5.all (fun row => row.all fun r =>
    ((List.range 7).all fun k => r.getV k ≤ (if k ≤ 1 then 20 else 19)) && (r.vE ≤ 5)) = true := by decide
lemma chkH5_stepU (w3 mr3 : Nat) (p n : H5) (h : chkH5 w3 mr3 p n = true)
    (k : Nat) (hk : k < 4) (_ : (if false then mr3 ≤ k + 1 else true)) (hp : p.getU k > 0) :
    p.getU k + w3 ≤ n.getU (k + 1) + 1 := by
  simp only [chkH5, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  rcases k with _ | _ | _ | _ | _
  · exact chkK_mp h0 hp
  · exact chkK_mp h1 hp
  · exact chkK_mp h2 hp
  · exact chkK_mp h3 hp
  · omega
lemma chkH5_tailU (w3 mr3 : Nat) (p n : H5) (h : chkH5 w3 mr3 p n = true)
    (hp : p.uE > 0) : p.uE + w3 ≤ n.uE + 1 := by
  simp only [chkH5, Bool.and_eq_true] at h
  exact chkK_mp h.1.1.1.1.1.1.1.2 hp
lemma chkH5_stepV (w3 mr3 : Nat) (p n : H5) (h : chkH5 w3 mr3 p n = true)
    (k : Nat) (hk : k < 6) (hmr : (if true then mr3 ≤ k + 1 else true)) (hp : p.getV k > 0) :
    p.getV k + w3 ≤ n.getV (k + 1) + 1 := by
  simp only [↓reduceIte] at hmr
  simp only [chkH5, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, _⟩
  rcases k with _ | _ | _ | _ | _ | _ | _
  · simp [hmr] at h0; exact chkK_mp h0 hp
  · simp [hmr] at h1; exact chkK_mp h1 hp
  · simp [hmr] at h2; exact chkK_mp h2 hp
  · simp [hmr] at h3; exact chkK_mp h3 hp
  · simp [hmr] at h4; exact chkK_mp h4 hp
  · exact chkK_mp h5 hp
  · omega
lemma chkH5_tailV (w3 mr3 : Nat) (p n : H5) (h : chkH5 w3 mr3 p n = true)
    (hp : p.vE > 0) : p.vE + w3 ≤ n.vE + 1 := by
  simp only [chkH5, Bool.and_eq_true] at h
  exact chkK_mp h.2 hp
structure T9 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
def T9.zero : T9 := ⟨0,0,0,0,0,0,0,0,0,0,0,0⟩
def T9.get (r : T9) : Nat → Nat
  | 0 => r.v0 | 1 => r.v1 | 2 => r.v2 | 3 => r.v3 | 4 => r.v4 | 5 => r.v5
  | 6 => r.v6 | 7 => r.v7 | 8 => r.v8 | 9 => r.v9 | 10 => r.v10 | _ => r.v11
def chkT9 (w3 mr3 : Nat) (p n : T9) : Bool :=
  (if mr3 ≤ 1 then chkK 0 w3 p.v0 n.v1 else true) &&
  (if mr3 ≤ 2 then chkK 0 w3 p.v1 n.v2 else true) &&
  (if mr3 ≤ 3 then chkK 0 w3 p.v2 n.v3 else true) &&
  (if mr3 ≤ 4 then chkK 0 w3 p.v3 n.v4 else true) &&
  (if mr3 ≤ 5 then chkK 0 w3 p.v4 n.v5 else true) &&
  (if mr3 ≤ 6 then chkK 0 w3 p.v5 n.v6 else true) &&
  (if mr3 ≤ 7 then chkK 0 w3 p.v6 n.v7 else true) &&
  (if mr3 ≤ 8 then chkK 0 w3 p.v7 n.v8 else true) &&
  (if mr3 ≤ 9 then chkK 0 w3 p.v8 n.v9 else true) &&
  chkK 0 w3 p.v9 n.v10 && chkK 0 w3 p.v10 n.v11
def tableT9 : List (List T9) := [[⟨1,1,1,2,2,3,4,5,7,8,10,12⟩,⟨0,0,0,0,0,0,0,0,0,0,11,12⟩,⟨0,0,0,0,0,0,0,0,0,9,10,12⟩,⟨0,0,0,0,0,0,0,0,7,8,10,12⟩,⟨0,0,0,0,0,0,0,6,7,8,11,12⟩,⟨0,0,0,0,0,0,0,0,0,0,11,
  13⟩,⟨0,0,0,0,0,0,5,6,7,9,10,12⟩,⟨0,0,0,0,0,0,0,0,0,0,11,13⟩,⟨0,0,0,0,0,0,0,0,0,9,11,12⟩,⟨0,0,0,0,0,4,5,5,7,9,10,12⟩,⟨0,0,0,0,0,0,0,0,0,0,11,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,12⟩,⟨0,0,0,0,0,0,0,0,8,9,10,
  13⟩,⟨0,0,0,0,3,3,4,6,7,8,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,11,13⟩,⟨0,0,0,0,0,0,0,0,0,9,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,0,0,7,7,8,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,2,3,3,4,6,7,8,11,12⟩,
  ⟨0,0,0,0,0,0,0,0,0,0,11,13⟩,⟨0,0,0,0,0,0,0,0,0,9,11,12⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,0,0,7,7,8,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,5,6,7,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,11,13⟩,⟨0,
  0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,2,2,2,4,5,5,7,9,10,12⟩,⟨0,0,0,0,0,0,0,0,0,0,11,12⟩,⟨0,0,0,0,0,0,0,0,0,9,11,12⟩,⟨0,0,0,0,0,0,0,0,8,9,10,13⟩,⟨0,0,0,0,0,0,0,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,
  0,0,0,0,5,6,7,9,11,12⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,12⟩,⟨0,0,0,0,0,4,5,5,7,9,10,12⟩,⟨0,0,0,0,0,0,0,0,0,0,11,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,12⟩,⟨0,0,0,0,0,0,0,0,8,10,10,13⟩],[⟨0,
  0,0,0,0,0,0,0,0,9,11,12⟩,⟨0,0,0,0,0,0,0,0,0,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,9,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,9,12,13⟩,⟨0,
  0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,9,12,14⟩,⟨0,0,0,0,0,0,0,0,0,9,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,9,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,
  0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,11,11,14⟩],[⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,
  ⟨0,0,0,0,0,0,0,0,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,11,14⟩,⟨0,0,0,0,0,0,0,0,8,9,12,14⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,12,14⟩,⟨0,0,0,0,0,0,0,0,8,10,11,14⟩,
  ⟨0,0,0,0,0,0,0,0,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,8,10,12,13⟩,⟨0,0,0,0,0,0,0,0,8,10,11,13⟩],[⟨0,0,0,0,0,0,0,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,11,13⟩,⟨0,0,0,0,0,0,0,7,8,9,11,
  13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,6,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,7,8,9,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,7,8,9,12,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,
  14⟩,⟨0,0,0,0,0,0,0,7,8,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,7,8,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,6,8,10,11,
  13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩],[⟨0,0,0,0,0,0,5,6,7,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,9,11,13⟩,⟨0,0,0,0,0,0,6,6,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,
  13⟩,⟨0,0,0,0,0,0,5,7,8,9,12,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,5,7,8,9,12,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,6,6,8,10,11,
  13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,6,6,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,13⟩],[⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,11,
  12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,13,14⟩,⟨0,0,0,0,0,0,0,0,0,10,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩],[⟨0,0,0,0,0,4,5,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,
  10,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,4,5,7,8,9,11,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,8,10,11,14⟩,⟨0,0,0,0,0,4,5,7,8,9,12,13⟩,⟨0,0,0,0,0,0,0,0,0,
  0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,8,10,12,14⟩,⟨0,0,0,0,0,5,6,6,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,9,10,11,14⟩],[⟨0,0,0,0,0,0,0,
  0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,
  0,0,0,0,11,12,14⟩],[⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,15⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩],[⟨0,0,0,0,3,4,5,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,11,13⟩,⟨0,0,
  0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,0,0,7,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,4,4,5,7,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,
  0,0,0,0,0,9,10,11,14⟩,⟨0,0,0,0,0,0,0,7,8,9,11,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,3,5,5,6,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,9,10,11,14⟩,⟨0,0,0,
  0,0,0,0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩],[⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,
  0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,13,15⟩],[⟨0,0,0,0,0,0,0,0,9,10,11,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,
  14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,15⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩,⟨0,0,0,0,0,0,0,0,10,11,12,15⟩],[⟨0,0,0,0,0,0,0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,8,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,
  0,13,15⟩,⟨0,0,0,0,0,0,0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩],[⟨0,0,0,3,3,4,5,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,0,0,7,8,
  9,12,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,6,7,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,3,3,4,6,6,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,
  10,12,13⟩,⟨0,0,0,0,0,0,0,0,8,10,11,13⟩,⟨0,0,0,0,0,0,0,7,8,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,0,6,7,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,13⟩],[⟨0,0,0,0,0,0,0,
  0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,13⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,13,14⟩,⟨0,0,0,0,0,
  0,0,0,0,11,12,14⟩],[⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩,⟨0,0,0,0,0,0,0,0,9,11,13,15⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩],[⟨0,
  0,0,0,0,0,0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,8,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,15⟩,⟨0,0,0,0,0,0,0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,0,0,8,9,11,12,14⟩,⟨0,
  0,0,0,0,0,0,0,0,0,13,15⟩],[⟨0,0,0,0,0,0,6,7,8,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,7,7,8,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,13,14⟩],
  [⟨0,0,0,0,0,0,0,0,0,11,13,14⟩,⟨0,0,0,0,0,0,0,0,0,12,13,14⟩],[⟨0,0,2,3,3,4,5,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,0,0,7,8,9,12,
  13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,6,7,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,4,6,6,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,
  13⟩,⟨0,0,0,0,0,0,0,0,8,10,11,13⟩],[⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,
  11,12,14⟩],[⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩],[⟨0,0,0,0,0,0,0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,
  0,8,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,0,0,7,9,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,15⟩],[⟨0,0,0,0,0,0,6,7,8,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,
  0,7,7,8,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,13,14⟩],[⟨0,0,0,0,0,0,0,0,0,11,13,14⟩,⟨0,0,0,0,0,0,0,0,0,12,13,14⟩],[⟨0,0,0,0,0,5,6,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,
  0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩],[⟨0,0,0,0,0,0,0,0,0,11,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,13,15⟩],[⟨0,0,0,0,0,0,0,0,10,11,13,15⟩],[⟨0,2,2,2,3,4,5,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,11,
  13⟩,⟨0,0,0,0,0,0,0,0,0,9,11,13⟩,⟨0,0,0,0,0,0,0,0,8,9,11,13⟩,⟨0,0,0,0,0,0,0,7,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,5,6,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,11,
  13⟩,⟨0,0,0,0,0,5,5,6,8,10,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,11,13⟩,⟨0,0,0,0,0,0,0,0,9,10,11,14⟩,⟨0,0,0,0,4,4,5,7,8,9,11,13⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,
  13⟩,⟨0,0,0,0,0,0,0,0,9,10,11,14⟩,⟨0,0,0,0,0,0,0,7,8,9,11,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩],[⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,
  12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩],[⟨0,0,0,0,0,0,0,0,9,10,11,14⟩,⟨0,0,0,0,0,0,0,0,
  9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,15⟩],[⟨0,0,0,0,0,0,0,7,9,9,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,
  0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,15⟩,⟨0,0,0,0,0,0,0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,8,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,15⟩],[⟨0,0,0,0,0,0,6,7,8,10,12,13⟩,⟨0,0,0,0,0,
  0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,13⟩,⟨0,0,0,0,0,0,6,7,9,11,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,6,8,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,13,14⟩,⟨0,0,0,0,0,
  0,0,0,0,11,13,14⟩],[⟨0,0,0,0,0,0,0,0,0,11,13,14⟩,⟨0,0,0,0,0,0,0,0,0,12,13,15⟩,⟨0,0,0,0,0,0,0,0,0,11,13,15⟩],[⟨0,0,0,0,0,5,6,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,10,12,14⟩,⟨0,0,
  0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,5,6,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,15⟩,⟨0,0,0,0,0,0,0,0,0,11,12,14⟩,⟨0,0,0,0,0,0,0,0,9,11,12,14⟩],[⟨0,0,0,0,0,0,0,0,0,11,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,13,15⟩,
  ⟨0,0,0,0,0,0,0,0,0,11,13,15⟩,⟨0,0,0,0,0,0,0,0,0,12,13,15⟩],[⟨0,0,0,0,0,0,0,0,10,11,12,15⟩,⟨0,0,0,0,0,0,0,0,10,11,12,15⟩],[⟨0,0,0,0,4,5,5,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,14⟩,⟨0,0,0,0,0,0,0,0,0,
  10,12,14⟩,⟨0,0,0,0,0,0,0,0,9,10,12,14⟩,⟨0,0,0,0,0,0,0,7,9,10,12,14⟩,⟨0,0,0,0,0,0,0,0,0,0,12,15⟩],[⟨0,0,0,0,0,0,0,0,0,11,13,14⟩,⟨0,0,0,0,0,0,0,0,0,11,13,15⟩,⟨0,0,0,0,0,0,0,0,0,11,13,15⟩],[⟨0,0,0,0,0,0,
  0,0,10,11,12,15⟩,⟨0,0,0,0,0,0,0,0,10,11,12,15⟩],[⟨0,0,0,0,0,0,0,8,10,10,13,15⟩,⟨0,0,0,0,0,0,0,0,0,0,13,15⟩]]
set_option maxRecDepth 80000 in
set_option maxHeartbeats 800000 in
lemma t9_fused_ok : checkFused 9 chkT9 tableT9 = true := by decide
lemma t9_init_ok : 1 ≤ (getEntry T9.zero [] (genColsStep 9 9 0 [] 0) tableT9[0]! 0).v0 := by decide
lemma t9_max11_ok : tableT9.all (fun row => row.all fun r => r.v11 ≤ 15) = true := by decide
lemma chkT9_step (w3 mr3 : Nat) (p n : T9) (h : chkT9 w3 mr3 p n = true)
    (k : Nat) (hk : k < 11) (hmr : (if true then mr3 ≤ k + 1 else true)) (hp : p.get k > 0) :
    p.get k + w3 ≤ n.get (k + 1) + 0 := by
  simp only [↓reduceIte] at hmr
  simp only [chkT9, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  · simp [hmr] at h0; exact chkK_mp h0 hp
  · simp [hmr] at h1; exact chkK_mp h1 hp
  · simp [hmr] at h2; exact chkK_mp h2 hp
  · simp [hmr] at h3; exact chkK_mp h3 hp
  · simp [hmr] at h4; exact chkK_mp h4 hp
  · simp [hmr] at h5; exact chkK_mp h5 hp
  · simp [hmr] at h6; exact chkK_mp h6 hp
  · simp [hmr] at h7; exact chkK_mp h7 hp
  · simp [hmr] at h8; exact chkK_mp h8 hp
  · exact chkK_mp h9 hp
  · exact chkK_mp h10 hp
  · omega
lemma table_all_mem {R : Type} {table : List (List R)} {P : R → Bool}
    (d : R) (hd : P d = true) (h : table.all (fun row => row.all P) = true)
    {j} {r : R} (hr : r = d ∨ r ∈ table.getD j []) : P r = true := by
  rcases hr with rfl | hmem
  · exact hd
  · by_cases hj : j < table.length
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hmem
      rw [List.all_eq_true] at h
      have hrow := h table[j] (List.getElem_mem _)
      rw [List.all_eq_true] at hrow
      exact hrow r hmem
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (show table.length ≤ j by omega)] at hmem
lemma sliceCount_all_of_subset_PT {h m : ℕ} {P : Finset (ℕ × ℕ)} (hPm : P ⊆ PT m)
    (hrow : ∀ p ∈ P, p.1 < h) : sliceCount h P 0 m = P.card := by
  unfold sliceCount
  congr 1; ext p
  simp only [Finset.mem_filter, and_iff_left_iff_imp]
  intro hp
  have := mem_PT.mp (hPm hp)
  exact ⟨hrow p hp, Nat.zero_le _, by omega⟩
lemma split_PT_by_row {P : Finset (ℕ × ℕ)} {m h : ℕ} (hPm : P ⊆ PT m)
    (hP : PackingPairs P) :
    ∃ Q ⊆ PT (m - h), PackingPairs Q ∧ Q.card = (P.filter fun p => h ≤ p.1).card := by
  let S := P.filter fun p => h ≤ p.1
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 - h, p.2 - h)
  refine ⟨S.image f, ?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [S, Finset.mem_filter] at hp
    have := mem_PT.mp (hPm hp.1)
    rw [mem_PT]; dsimp only [f]; omega
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨pa, hpa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
    simp only [S, Finset.mem_filter] at hpa hpb
    have hpa_pt := mem_PT.mp (hPm hpa.1)
    have hpb_pt := mem_PT.mp (hPm hpb.1)
    have hne : pa ≠ pb := fun h0 => hab (by rw [h0])
    have hd := hP pa hpa.1 pb hpb.1 hne
    simp only [dist1, f] at hd ⊢
    omega
  · rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    simp only [S, Finset.mem_coe, Finset.mem_filter] at ha hb
    have ha_pt := mem_PT.mp (hPm ha.1)
    have hb_pt := mem_PT.mp (hPm hb.1)
    simp only [f, Prod.ext_iff] at hab
    exact Prod.ext (by omega) (by omega)
lemma card_eq_sliceCount_add_top {P : Finset (ℕ × ℕ)} {m h : ℕ} (hPm : P ⊆ PT m) :
    P.card = sliceCount h P 0 m + (P.filter fun p => h ≤ p.1).card := by
  have hdisj : Disjoint (P.filter (fun p => p.1 < h ∧ 0 ≤ p.2 ∧ p.2 < 0 + m))
      (P.filter (fun p => h ≤ p.1)) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter] at h1 h2; omega
  rw [sliceCount, ← Finset.card_union_of_disjoint hdisj]
  congr 1; ext p
  by_cases hpP : p ∈ P
  · simp only [Finset.mem_union, Finset.mem_filter, hpP, true_and]
    constructor
    · intro _; have := mem_PT.mp (hPm hpP); omega
    · intro _; trivial
  · simp [Finset.mem_union, Finset.mem_filter, hpP]
lemma g10_le_short (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (y0 t : ℕ) (ht : t ≤ 18) :
    sliceCount 10 P y0 t ≤ 2 * t + 2 := by
  have hwalk := dp_walk_bound U20.zero 10 cols_complete_10 chkU20 tableU20 u20_fused_ok
    U20.get 2 18 false chkU20_step 40
    (fun _ => ⟨by omega, u20_init_ok⟩) P hP y0 t ht (fun h => by cases h)
    (fun k hk => by omega)
  rcases hwalk with ⟨c1, c2, -, he_mem, hle⟩
  have hmax := table_all_mem U20.zero (by decide) u20_maxQ_ok he_mem
  rw [List.all_eq_true] at hmax
  have hm := hmax t (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hm
  omega
lemma g10_le_tail (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) :
    ∀ t y0, 9 ≤ t → sliceCount 10 P y0 t ≤ 2 * t := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro y0 ht
    have htail := dp_tail_bound U20.zero 10 cols_complete_10 chkU20 tableU20 u20_fused_ok
      U20.get U20.uE 2 9 36 4 false
      (fun w3 mr3 p n h k hk => chkU20_step w3 mr3 p n h k (by omega)) chkU20_tail
      ⟨by decide, u20_bridge_ok⟩ ⟨by decide, u20_maxE_ok⟩
      40 (by omega) (fun _ => ⟨by omega, u20_init_ok⟩)
      (fun Q z k hk => by omega)
      P hP y0 t ht (fun h => by cases h)
    rcases htail with hle | ⟨k, hk1, hk2, hdrop⟩
    · omega
    · rw [sliceCount_split 10 P y0 k t hk2]
      by_cases hrem : t - k < 9
      · have hs := g10_le_short P hP (y0 + k) (t - k) (by omega)
        omega
      · have hs := ih (t - k) (by omega) (y0 + k) (by omega)
        omega
lemma g10_le_all (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (y0 t : ℕ) :
    sliceCount 10 P y0 t ≤ 2 * t + 2 := by
  by_cases ht : t ≤ 18
  · exact g10_le_short P hP y0 t ht
  · have := g10_le_tail P hP t y0 (by omega); omega
lemma t10_le_short (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) {m : ℕ} (hmP : P ⊆ PT m)
    (hm : m ≤ 12) : sliceCount 10 P 0 m ≤ v25Cap m + 2 * m - 60 := by
  have hwalk := dp_walk_bound V25.zero 10 cols_complete_10 chkV25 tableV25 v25_fused_ok
    V25.get 2 23 true chkV25_step 60
    (fun _ => ⟨by omega, v25_init_ok⟩) P hP 0 m (by omega)
    (fun _ j hj x hx => by
      rw [mem_colAt] at hx
      have := mem_PT.mp (hmP hx.1)
      omega)
    (fun k hk => by omega)
  rcases hwalk with ⟨c1, c2, -, he_mem, hle⟩
  have hmax := table_all_mem V25.zero (by decide) v25_maxV_ok he_mem
  rw [List.all_eq_true] at hmax
  have hm' := hmax m (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at hm'
  omega
lemma t10_le_tail (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) {m : ℕ} (hmP : P ⊆ PT m)
    (hm : 12 ≤ m) : sliceCount 10 P 0 m ≤ 2 * m - 8 := by
  have htail := dp_tail_bound V25.zero 10 cols_complete_10 chkV25 tableV25 v25_fused_ok
    V25.get V25.vE 2 12 38 14 true
    (fun w3 mr3 p n h k hk => chkV25_step w3 mr3 p n h k (by omega)) chkV25_tail
    ⟨by decide, v25_bridge_ok⟩ ⟨by decide, v25_maxE_ok⟩
    60 (by omega) (fun _ => ⟨by omega, v25_init_ok⟩)
    (fun Q z k hk => by omega)
    P hP 0 m hm (fun _ j hj x hx => by
      rw [mem_colAt] at hx
      have := mem_PT.mp (hmP hx.1)
      omega)
  rcases htail with hle | ⟨k, hk1, hk2, hdrop⟩
  · omega
  · rw [sliceCount_split 10 P 0 k m hk2]
    have hs := g10_le_all P hP (0 + k) (m - k)
    omega
lemma g5_le_short (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (y0 t : ℕ) (ht : t ≤ 4) :
    sliceCount 5 P y0 t ≤ t + 1 := by
  have hwalk := dp_walk_bound H5.zero 5 cols_complete_5 chkH5 tableH5 h5_fused_ok
    H5.getU 1 4 false chkH5_stepU 20
    (fun _ => ⟨by omega, h5_initU_ok⟩) P hP y0 t ht (fun h => by cases h)
    (fun k hk => by omega)
  rcases hwalk with ⟨c1, c2, -, he_mem, hle⟩
  have hmax := table_all_mem H5.zero (by decide) h5_maxU_ok he_mem
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmax
  have hm := hmax.1 t (List.mem_range.mpr (by omega))
  omega
lemma g5_le_all (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) :
    ∀ t y0, sliceCount 5 P y0 t ≤ t + 1 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro y0
    by_cases ht : t < 4
    · exact g5_le_short P hP y0 t (by omega)
    · have htail := dp_tail_bound H5.zero 5 cols_complete_5 chkH5 tableH5 h5_fused_ok
        H5.getU H5.uE 1 4 16 5 false
        chkH5_stepU chkH5_tailU
        ⟨by decide, h5_bridgeU_ok⟩ ⟨by decide, by
          have h := h5_maxU_ok
          rw [List.all_eq_true] at h; rw [List.all_eq_true]
          intro row hr; have h' := h row hr; rw [List.all_eq_true] at h' ⊢
          intro r hr'; have := h' r hr'; simp only [Bool.and_eq_true] at this; exact this.2⟩
        20 (by omega) (fun _ => ⟨by omega, h5_initU_ok⟩)
        (fun Q z k hk => by omega)
        P hP y0 t (by omega) (fun h => by cases h)
      rcases htail with hle | ⟨k, hk1, hk2, hdrop⟩
      · omega
      · rw [sliceCount_split 5 P y0 k t hk2]
        have hs := ih (t - k) (by omega) (y0 + k)
        omega
lemma t5_le_short (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) {m : ℕ} (hmP : P ⊆ PT m)
    (hm2 : 2 ≤ m) (hm6 : m ≤ 6) : sliceCount 5 P 0 m ≤ m - 1 := by
  have hwalk := dp_walk_bound H5.zero 5 cols_complete_5 chkH5 tableH5 h5_fused_ok
    H5.getV 1 6 true chkH5_stepV 20
    (fun _ => ⟨by omega, h5_initV_ok⟩) P hP 0 m hm6
    (fun _ j hj x hx => by
      rw [mem_colAt] at hx; have := mem_PT.mp (hmP hx.1); omega)
    (fun k hk => by omega)
  rcases hwalk with ⟨c1, c2, -, he_mem, hle⟩
  have hmax := table_all_mem H5.zero (by decide) h5_maxV_ok he_mem
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hmax
  have hm := hmax.1 m (List.mem_range.mpr (by omega))
  have hm_n : ¬ (m ≤ 1) := by omega
  simp only [hm_n, ↓reduceIte] at hm
  omega
lemma t5_le_all (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) {m : ℕ} (hmP : P ⊆ PT m)
    (hm : 2 ≤ m) : sliceCount 5 P 0 m ≤ m - 1 := by
  by_cases hm6 : m ≤ 6
  · exact t5_le_short P hP hmP hm hm6
  · have htail := dp_tail_bound H5.zero 5 cols_complete_5 chkH5 tableH5 h5_fused_ok
      H5.getV H5.vE 1 6 14 5 true
      chkH5_stepV chkH5_tailV
      ⟨by decide, h5_bridgeV_ok⟩ ⟨by decide, by
        have h := h5_maxV_ok
        rw [List.all_eq_true] at h; rw [List.all_eq_true]
        intro row hr; have h' := h row hr; rw [List.all_eq_true] at h' ⊢
        intro r hr'; have := h' r hr'; simp only [Bool.and_eq_true] at this; exact this.2⟩
      20 (by omega) (fun _ => ⟨by omega, h5_initV_ok⟩)
      (fun Q z k hk => by omega)
      P hP 0 m (by omega)
      (fun _ j hj x hx => by
        rw [mem_colAt] at hx; have := mem_PT.mp (hmP hx.1); omega)
    rcases htail with hle | ⟨k, hk1, hk2, hdrop⟩
    · omega
    · rw [sliceCount_split 5 P 0 k m hk2]
      have hs := g5_le_all P hP (m - k) (0 + k)
      omega
lemma t9_11_le (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (hmP : P ⊆ PT 11) :
    sliceCount 9 P 0 11 ≤ 14 := by
  have hwalk := dp_walk_bound T9.zero 9 cols_complete_9 chkT9 tableT9 t9_fused_ok
    T9.get 0 11 true chkT9_step 1
    (fun _ => ⟨by omega, t9_init_ok⟩) P hP 0 11 le_rfl
    (fun _ j hj x hx => by
      rw [mem_colAt] at hx; have := mem_PT.mp (hmP hx.1); omega)
    (fun k hk => by omega)
  rcases hwalk with ⟨c1, c2, -, he_mem, hle⟩
  have hmax := table_all_mem T9.zero (by decide) t9_max11_ok he_mem
  simp only [decide_eq_true_eq] at hmax
  simp only [T9.get] at hle
  omega
theorem upper_1_to_15 : ∀ m, 1 ≤ m → m ≤ 15 → packNum (PT m) ≤ a_pap m := by
  intro m hm1 hm15
  apply packNum_le_of
  intro P hmP hP
  by_cases hm10 : m ≤ 10
  · have hrow : ∀ p ∈ P, p.1 < 10 := fun p hp => by have := mem_PT.mp (hmP hp); omega
    have hsc := sliceCount_all_of_subset_PT hmP hrow
    have hle := t10_le_short P hP hmP (by omega)
    rw [← hsc]
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 := by omega
    rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [v25Cap, a_pap] at hle ⊢; omega
  · by_cases hm11 : m = 11
    · subst hm11
      rw [card_eq_sliceCount_add_top hmP (h := 9)]
      have hbot := t9_11_le P hP hmP
      obtain ⟨Q, hQ2, hQP, hQcard⟩ := split_PT_by_row hmP (h := 9) hP
      have hQle := t10_le_short Q hQP hQ2 (by omega)
      have hQsc := sliceCount_all_of_subset_PT (h := 10) hQ2 (fun p hp => by have := mem_PT.mp (hQ2 hp); omega)
      rw [← hQcard, ← hQsc]
      have hcap : v25Cap (11 - 9) = 57 := by decide
      have hap : a_pap 11 = 15 := by decide
      rw [hcap] at hQle; rw [hap]; omega
    · have hm12 : 12 ≤ m := by omega
      rw [card_eq_sliceCount_add_top hmP (h := 10)]
      have hbot := t10_le_tail P hP hmP hm12
      obtain ⟨Q, hQtop, hQP, hQcard⟩ := split_PT_by_row hmP (h := 10) hP
      have hQle := t10_le_short Q hQP hQtop (by omega)
      have hQsc := sliceCount_all_of_subset_PT (h := 10) hQtop (fun p hp => by have := mem_PT.mp (hQtop hp); omega)
      rw [← hQcard, ← hQsc]
      have hm_cases : m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 := by omega
      rcases hm_cases with rfl | rfl | rfl | rfl
      · have hcap : v25Cap (12 - 10) = 57 := by decide
        have hap : a_pap 12 = 17 := by decide
        rw [hcap] at hQle; rw [hap]; omega
      · have hcap : v25Cap (13 - 10) = 56 := by decide
        have hap : a_pap 13 = 20 := by decide
        rw [hcap] at hQle; rw [hap]; omega
      · have hcap : v25Cap (14 - 10) = 55 := by decide
        have hap : a_pap 14 = 23 := by decide
        rw [hcap] at hQle; rw [hap]; omega
      · have hcap : v25Cap (15 - 10) = 54 := by decide
        have hap : a_pap 15 = 26 := by decide
        rw [hcap] at hQle; rw [hap]; omega
end Stage2

namespace Stage3
open Stage2
lemma cols_complete_6 : checkColsComplete 6 = true := by decide
lemma cols10_masks_nodup : ((genColsStep 10 10 0 [] 0).map (fun cw => maskOfList cw.1)).Nodup = true := by decide
lemma cols10_unique {i j : Fin (genColsStep 10 10 0 [] 0).length}
    (h : ((genColsStep 10 10 0 [] 0)[i]).1.toFinset = ((genColsStep 10 10 0 [] 0)[j]).1.toFinset) :
    i = j := by
  have hm : maskOfList ((genColsStep 10 10 0 [] 0)[i]).1 = maskOfList ((genColsStep 10 10 0 [] 0)[j]).1 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [testBit_maskOfList, testBit_maskOfList]
    simp only [decide_eq_decide]
    rw [← List.mem_toFinset, ← List.mem_toFinset, h]
  have hnd : ((genColsStep 10 10 0 [] 0).map (fun cw => maskOfList cw.1)).Nodup := by
    simpa using cols10_masks_nodup
  have hm' : (List.map (fun cw => maskOfList cw.1) (genColsStep 10 10 0 [] 0))[i.1] =
      (List.map (fun cw => maskOfList cw.1) (genColsStep 10 10 0 [] 0))[j.1] := by
    simpa [List.getElem_map] using hm
  have heq := (List.Nodup.getElem_inj_iff hnd).mp hm'
  exact Fin.ext heq
lemma vec64_get_table {α : Type} (d : α) (xs : List α) (hxs : xs.length ≤ 64) (i : Nat) (hi : i < xs.length) :
    (Vec64.ofList d xs).get (i / 8) (i % 8) = xs.getD i d := by
  rw [vec64_get_ofList d xs i (by omega) hi]
  simp [List.getD_eq_getElem?_getD, hi]
lemma cols10_len : (genColsStep 10 10 0 [] 0).length = 60 := by decide
structure T6 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
def T6.zero : T6 := ⟨0,0,0,0,0,0,0⟩
def T6.get (r : T6) : Nat → Nat
  | 0 => r.v0 | 1 => r.v1 | 2 => r.v2 | 3 => r.v3 | 4 => r.v4 | 5 => r.v5 | _ => r.v6
def chkT6 (w3 mr3 : Nat) (p n : T6) : Bool :=
  (if mr3 == 0 then chkK 0 w3 p.v0 n.v1 else true) &&
  (if mr3 ≤ 2 then chkK 0 w3 p.v1 n.v2 else true) &&
  (if mr3 ≤ 3 then chkK 0 w3 p.v2 n.v3 else true) &&
  (if mr3 ≤ 4 then chkK 0 w3 p.v3 n.v4 else true) &&
  (if mr3 ≤ 5 then chkK 0 w3 p.v4 n.v5 else true) &&
  (if mr3 ≤ 6 then chkK 0 w3 p.v5 n.v6 else true)
def tableT6 : List (List T6) := [[⟨1,1,1,1,2,3,4⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,4⟩,⟨0,0,0,0,0,3,4⟩,⟨0,0,0,0,3,3,4⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,2,2,3,4⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,5⟩,⟨0,0,0,2,2,3,4⟩,⟨0,0,
  0,0,0,0,0⟩,⟨0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,4,5⟩],[⟨0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,0,6⟩],[⟨0,0,0,0,0,4,5⟩,⟨0,0,0,0,0,4,5⟩,⟨0,0,0,0,0,4,5⟩,⟨0,0,0,0,
  0,4,5⟩],[⟨0,0,0,0,3,4,4⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,3,4,5⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,3,4,5⟩,⟨0,0,0,0,0,0,0⟩],[⟨0,0,0,2,3,3,5⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,5⟩,⟨0,0,0,3,3,4,5⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,
  6⟩],[⟨0,0,0,0,0,0,6⟩,⟨0,0,0,0,0,0,6⟩],[⟨0,0,2,2,3,4,5⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,4,5⟩],[⟨0,0,0,0,0,0,6⟩,⟨0,0,0,0,0,0,6⟩],[⟨0,0,0,0,0,5,6⟩],[⟨0,0,2,2,3,4,4⟩,⟨0,0,0,0,0,0,0⟩,⟨0,0,0,0,0,
  0,5⟩,⟨0,0,0,0,0,4,5⟩,⟨0,0,0,0,3,4,4⟩,⟨0,0,0,0,0,0,0⟩],[⟨0,0,0,0,0,0,5⟩,⟨0,0,0,0,0,0,6⟩,⟨0,0,0,0,0,0,5⟩],[⟨0,0,0,0,0,5,5⟩,⟨0,0,0,0,0,5,5⟩],[⟨0,0,0,0,4,5,5⟩,⟨0,0,0,0,0,0,0⟩]]
lemma t6_fused_ok : checkFused 6 chkT6 tableT6 = true := by decide
lemma t6_init_ok : 1 ≤ (getEntry T6.zero [] (genColsStep 6 6 0 [] 0) (tableT6.getD 0 []) 0).v0 := by decide
lemma t6_max6_ok : tableT6.all (fun row => row.all fun r => r.v6 ≤ 6) = true := by decide
lemma pt6_no_origin_le_5 (R : Finset (ℕ × ℕ)) (hR : PackingPairs R) (hmR : R ⊆ PT 6)
    (h00 : (0, 0) ∉ R) : R.card ≤ 5 := by
  let cols := genColsStep 6 6 0 [] 0
  have hc := cols_complete_6
  obtain ⟨hl0, hc0, _, hcols64⟩ := cols_head_zero hc
  obtain ⟨htbl_len, hspec⟩ := checkFused_spec T6.zero 6 chkT6 tableT6 hcols64 t6_fused_ok
  change ∀ c1 c2 c3 (hc1 : c1 < cols.length) (hc2 : c2 < cols.length) (hc3 : c3 < cols.length),
    okAdj cols[c1].1 cols[c2].1 = true → okAdj cols[c2].1 cols[c3].1 = true →
    ok2 cols[c1].1 cols[c3].1 = true →
    chkT6 cols[c3].2 (maxRow cols[c3].1)
      (getEntry T6.zero cols[c2].1 cols (tableT6.getD c2 []) c1)
      (getEntry T6.zero cols[c3].1 cols (tableT6.getD c3 []) c2) = true at hspec
  have hcol_exists : ∀ j : ℕ, ∃ i : Fin cols.length,
      (cols[i]).1.toFinset = colAt 6 R j ∧ (cols[i]).2 = (colAt 6 R j).card := by
    intro j
    exact col_finset_to_idx hc (fun x hx => (mem_colAt.mp hx).2) (colAt_gap hR j)
  let idx : ℕ → Fin cols.length
    | 0 => ⟨0, hl0⟩
    | 1 => ⟨0, hl0⟩
    | j + 2 => Classical.choose (hcol_exists j)
  have hidx_adj : ∀ k, okAdj (cols[idx k]).1 (cols[idx (k + 1)]).1 = true := by
    intro k
    have hc0' : (cols[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
      | succ j =>
        apply okAdj_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 1))).1
        change (cols[idx (j + 2)]).1.toFinset = colAt 6 R j at h1
        change (cols[idx (j + 3)]).1.toFinset = colAt 6 R (j + 1) at h2
        rw [h1, h2]; exact colAt_adj hR j
  have hidx_ok2 : ∀ k, ok2 (cols[idx k]).1 (cols[idx (k + 2)]).1 = true := by
    intro k
    have hc0' : (cols[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx, Fin.getElem_fin]; rw [hc0']; rfl
      | succ j =>
        apply ok2_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 2))).1
        change (cols[idx (j + 2)]).1.toFinset = colAt 6 R j at h1
        change (cols[idx (j + 4)]).1.toFinset = colAt 6 R (j + 2) at h2
        rw [h1, h2]; exact colAt_ok2 hR j
  have hwalk : ∀ k ≤ 6,
      (getEntry T6.zero (cols[(idx (k + 1)).1]).1 cols (tableT6.getD (idx (k + 1)).1 []) (idx k).1).get k > 0 ∧
      1 + sliceCount 6 R 0 k ≤
        (getEntry T6.zero (cols[(idx (k + 1)).1]).1 cols (tableT6.getD (idx (k + 1)).1 []) (idx k).1).get k := by
    intro k hk
    induction k with
    | zero =>
      simp only [sliceCount_zero, Nat.add_zero, idx]
      have h0 := t6_init_ok
      have hc0' : (cols[0]'hl0).1 = [] := hc0
      rw [hc0']
      dsimp only [cols] at h0 ⊢
      exact ⟨Nat.lt_of_lt_of_le Nat.zero_lt_one h0, h0⟩
    | succ k' ih =>
      obtain ⟨hpos_prev, hle_prev⟩ := ih (by omega)
      have hchk_step := hspec (idx k').1 (idx (k' + 1)).1 (idx (k' + 2)).1
        (idx k').2 (idx (k' + 1)).2 (idx (k' + 2)).2
        (hidx_adj k') (hidx_adj (k' + 1)) (hidx_ok2 k')
      have hmr : maxRow (cols[idx (k' + 2)]).1 ≤ if k' = 0 then 0 else k' + 1 := by
        apply maxRow_le_of_finset
        have hset := (Classical.choose_spec (hcol_exists k')).1
        change (cols[idx (k' + 2)]).1.toFinset = colAt 6 R k' at hset
        rw [hset]; intro x hx; rw [mem_colAt] at hx; have := mem_PT.mp (hmR hx.1)
        by_cases hk0 : k' = 0
        · subst hk0; have hx0 : x = 0 := by omega
          subst hx0; exact absurd hx.1 h00
        · simp [hk0]; omega
      have hw : (cols[(idx (k' + 2)).1]).2 = (colAt 6 R k').card :=
        (Classical.choose_spec (hcol_exists k')).2
      have hsc := sliceCount_succ 6 R 0 k'
      rw [Nat.zero_add] at hsc
      have hstep : (getEntry T6.zero (cols[(idx (k' + 1)).1]).1 cols (tableT6.getD (idx (k' + 1)).1 []) (idx k').1).get k' +
          (cols[(idx (k' + 2)).1]).2 ≤
          (getEntry T6.zero (cols[(idx (k' + 2)).1]).1 cols (tableT6.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1).get (k' + 1) := by
        simp only [chkT6, Bool.and_eq_true] at hchk_step
        rcases hchk_step with ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩
        rcases k' with _ | _ | _ | _ | _ | _ | _
        · have hm0 : maxRow (cols[(idx 2).1]).1 = 0 := by simpa using hmr
          simp only [hm0, beq_self_eq_true, ↓reduceIte] at h0; exact chkK_mp h0 hpos_prev
        · have hm2 : maxRow (cols[(idx 3).1]).1 ≤ 2 := by simpa using hmr
          simp only [hm2, ↓reduceIte] at h1; exact chkK_mp h1 hpos_prev
        · have hm3 : maxRow (cols[(idx 4).1]).1 ≤ 3 := by simpa using hmr
          simp only [hm3, ↓reduceIte] at h2; exact chkK_mp h2 hpos_prev
        · have hm4 : maxRow (cols[(idx 5).1]).1 ≤ 4 := by simpa using hmr
          simp only [hm4, ↓reduceIte] at h3; exact chkK_mp h3 hpos_prev
        · have hm5 : maxRow (cols[(idx 6).1]).1 ≤ 5 := by simpa using hmr
          simp only [hm5, ↓reduceIte] at h4; exact chkK_mp h4 hpos_prev
        · have hm6 : maxRow (cols[(idx 7).1]).1 ≤ 6 := hmr
          simp only [hm6, ↓reduceIte] at h5; exact chkK_mp h5 hpos_prev
        · omega
      have hres : (getEntry T6.zero (cols[(idx (k' + 2)).1]).1 cols (tableT6.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1).get (k' + 1) > 0 ∧
          1 + sliceCount 6 R 0 (k' + 1) ≤
            (getEntry T6.zero (cols[(idx (k' + 2)).1]).1 cols (tableT6.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1).get (k' + 1) :=
        ⟨by omega, by omega⟩
      exact hres
  have hmem := getEntry_mem_or T6.zero (cols[(idx 7).1]).1 cols (tableT6.getD (idx 7).1 []) (idx 6).1
  have hmax := table_all_mem T6.zero (by decide) t6_max6_ok hmem
  simp only [decide_eq_true_eq] at hmax
  have h6 : 1 + sliceCount 6 R 0 6 ≤
      (getEntry T6.zero (cols[(idx 7).1]).1 cols (tableT6.getD (idx 7).1 []) (idx 6).1).get 6 :=
    (hwalk 6 le_rfl).2
  have hsc_all : sliceCount 6 R 0 6 = R.card :=
    sliceCount_all_of_subset_PT (h := 6) hmR (fun p hp => by have := mem_PT.mp (hmR hp); omega)
  have hv6 : (getEntry T6.zero (cols[(idx 7).1]).1 cols (tableT6.getD (idx 7).1 []) (idx 6).1).get 6 =
      (getEntry T6.zero (cols[(idx 7).1]).1 cols (tableT6.getD (idx 7).1 []) (idx 6).1).v6 := rfl
  omega
theorem dp_walk_seq {R : Type} (d : R) (h : Nat) (hc : checkColsComplete h = true)
    (chk : Nat → Nat → R → R → Bool) (table : List (List R))
    (hfused : checkFused h chk table = true)
    (get : R → Nat → Nat) (stepCost tMax : Nat) (isTri : Bool)
    (hchk : ∀ w3 mr3 p n, chk w3 mr3 p n = true →
      ∀ k < tMax, (if isTri then mr3 ≤ k + 1 else true) → get p k > 0 →
        get p k + w3 ≤ get n (k + 1) + stepCost)
    (offset : Nat)
    (hinit : ∀ (hl : 0 < table.length),
      offset > 0 ∧ offset ≤ get (getEntry d [] (genColsStep h h 0 [] 0) table[0] 0) 0)
    (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (y0 t : ℕ) (htMax : t ≤ tMax)
    (htri : isTri = true → ∀ j < t, ∀ x ∈ colAt h P (y0 + j), x < j + 1)
    (hpos : ∀ k ≤ t, stepCost * k < offset + sliceCount h P y0 k) :
    let cols := genColsStep h h 0 [] 0
    ∃ idx : ℕ → Fin cols.length,
      idx 0 = idx 1 ∧
      (cols[(idx 0).1]).1 = [] ∧
      (∀ j, (cols[(idx (j + 2)).1]).1.toFinset = colAt h P (y0 + j) ∧
            (cols[(idx (j + 2)).1]).2 = (colAt h P (y0 + j)).card) ∧
      (∀ k, okAdj (cols[(idx k).1]).1 (cols[(idx (k + 1)).1]).1 = true) ∧
      (∀ k, ok2 (cols[(idx k).1]).1 (cols[(idx (k + 2)).1]).1 = true) ∧
      (∀ k ≤ t,
        let e := getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1
        get e k > 0 ∧ offset + sliceCount h P y0 k ≤ get e k + stepCost * k) := by
  let cols := genColsStep h h 0 [] 0
  obtain ⟨hl0, hc0, hw0, hcols64⟩ := cols_head_zero hc
  obtain ⟨htbl_len, hspec⟩ := checkFused_spec d h chk table hcols64 hfused
  change ∀ c1 c2 c3 (hc1 : c1 < cols.length) (hc2 : c2 < cols.length) (hc3 : c3 < cols.length),
    okAdj cols[c1].1 cols[c2].1 = true → okAdj cols[c2].1 cols[c3].1 = true →
    ok2 cols[c1].1 cols[c3].1 = true →
    chk cols[c3].2 (maxRow cols[c3].1)
      (getEntry d cols[c2].1 cols (table.getD c2 []) c1)
      (getEntry d cols[c3].1 cols (table.getD c3 []) c2) = true at hspec
  have hcol_exists : ∀ j : ℕ, ∃ i : Fin cols.length,
      (cols[i]).1.toFinset = colAt h P (y0 + j) ∧ (cols[i]).2 = (colAt h P (y0 + j)).card := by
    intro j
    exact col_finset_to_idx hc (fun x hx => (mem_colAt.mp hx).2) (colAt_gap hP (y0 + j))
  let idx : ℕ → Fin cols.length
    | 0 => ⟨0, hl0⟩
    | 1 => ⟨0, hl0⟩
    | j + 2 => Classical.choose (hcol_exists j)
  have hidx_adj : ∀ k, okAdj (cols[(idx k).1]).1 (cols[(idx (k + 1)).1]).1 = true := by
    intro k
    have hc0' : (cols[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx]; rw [hc0']; rfl
      | succ j =>
        apply okAdj_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 1))).1
        change (cols[(idx (j + 2)).1]).1.toFinset = colAt h P (y0 + j) at h1
        change (cols[(idx (j + 3)).1]).1.toFinset = colAt h P (y0 + (j + 1)) at h2
        rw [h1, h2]; simpa [Nat.add_assoc] using colAt_adj hP (y0 + j)
  have hidx_ok2 : ∀ k, ok2 (cols[(idx k).1]).1 (cols[(idx (k + 2)).1]).1 = true := by
    intro k
    have hc0' : (cols[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx]; rw [hc0']; rfl
      | succ j =>
        apply ok2_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 2))).1
        change (cols[(idx (j + 2)).1]).1.toFinset = colAt h P (y0 + j) at h1
        change (cols[(idx (j + 4)).1]).1.toFinset = colAt h P (y0 + (j + 2)) at h2
        rw [h1, h2]; simpa [Nat.add_assoc] using colAt_ok2 hP (y0 + j)
  have hwalk : ∀ k ≤ t,
      get (getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1) k > 0 ∧
      offset + sliceCount h P y0 k ≤
        get (getEntry d (cols[(idx (k + 1)).1]).1 cols (table.getD (idx (k + 1)).1 []) (idx k).1) k + stepCost * k := by
    intro k hk
    induction k with
    | zero =>
      simp only [sliceCount_zero, Nat.mul_zero, Nat.add_zero, idx]
      have hl_tbl : 0 < table.length := by dsimp [cols] at *; rw [htbl_len]; exact hl0
      have h0 := hinit hl_tbl
      have hc0' : (cols[0]'hl0).1 = [] := hc0
      have hgetD0 : table.getD 0 [] = table[0] := by simp [List.getD_eq_getElem?_getD, hl_tbl]
      rw [hc0', hgetD0]
      dsimp only [cols] at *
      exact ⟨by omega, h0.2⟩
    | succ k' ih =>
      have hk' : k' ≤ t := by omega
      obtain ⟨hpos_prev, hle_prev⟩ := ih hk'
      have hchk_step := hspec (idx k').1 (idx (k' + 1)).1 (idx (k' + 2)).1
        (idx k').2 (idx (k' + 1)).2 (idx (k' + 2)).2
        (hidx_adj k') (hidx_adj (k' + 1)) (hidx_ok2 k')
      have hallow : (if isTri then maxRow (cols[idx (k' + 2)]).1 ≤ k' + 1 else true) := by
        cases hit : isTri with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          apply maxRow_le_of_finset
          have hset := (Classical.choose_spec (hcol_exists k')).1
          change (cols[idx (k' + 2)]).1.toFinset = colAt h P (y0 + k') at hset
          rw [hset]; exact htri hit k' (by omega)
      have hstep := hchk _ _ _ _ hchk_step k' (by omega) hallow hpos_prev
      have hw : (cols[(idx (k' + 2)).1]).2 = (colAt h P (y0 + k')).card :=
        (Classical.choose_spec (hcol_exists k')).2
      have hsc := sliceCount_succ h P y0 k'
      have hpk := hpos (k' + 1) hk
      have hmul : stepCost * (k' + 1) = stepCost * k' + stepCost := by ring
      change _ ≤ get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) + stepCost at hstep
      change get (getEntry d (cols[(idx (k' + 1)).1]).1 cols (table.getD (idx (k' + 1)).1 []) (idx k').1) k' + (cols[(idx (k' + 2)).1]).2 ≤ _ at hstep
      have hres : get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) > 0 ∧
          offset + sliceCount h P y0 (k' + 1) ≤
            get (getEntry d (cols[(idx (k' + 2)).1]).1 cols (table.getD (idx (k' + 2)).1 []) (idx (k' + 1)).1) (k' + 1) +
            stepCost * (k' + 1) := ⟨by omega, by omega⟩
      exact hres
  refine ⟨idx, rfl, hc0, ?_, hidx_adj, hidx_ok2, hwalk⟩
  intro j
  exact Classical.choose_spec (hcol_exists j)
structure V26 where
  v23 : Nat
  v24 : Nat
  v25 : Nat
  v26 : Nat
def V26.zero : V26 := ⟨0, 0, 0, 0⟩
def V26.get (r : V26) : Nat → Nat
  | 0 => r.v23 | 1 => r.v24 | 2 => r.v25 | _ => r.v26
def chkV26 (w3 _mr3 : Nat) (p n : V26) : Bool :=
  chkK 2 w3 p.v23 n.v24 && chkK 2 w3 p.v24 n.v25 && chkK 2 w3 p.v25 n.v26
def tableV26 : List (List V26) := [[⟨48,48,48,48⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,
  50⟩,⟨50,50,50,50⟩,⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,
  ⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,
  50,50,50⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨49,49,
  49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,
  50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,
  51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,
  51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,
  50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,
  ⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,
  ⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,
  50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,
  51,51,51⟩,⟨51,51,51,51⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,
  50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,
  51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,
  51,51,51⟩,⟨51,51,51,51⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,
  50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,
  51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,
  51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,
  50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,
  50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,
  51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,
  51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,
  51,51⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨49,
  49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,
  50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,
  51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,
  51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩,⟨51,51,
  51,51⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩],[⟨51,51,
  51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,
  52,52⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,
  51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,
  51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,
  51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨52,52,
  52,52⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩],[⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨51,
  51,51,51⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,
  ⟨52,52,52,52⟩],[⟨49,49,49,49⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,
  ⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨50,50,50,50⟩,⟨50,
  50,50,50⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,
  50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,
  52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,
  51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,
  51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨52,
  52,52,52⟩,⟨52,52,52,52⟩],[⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨51,
  51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩],
  [⟨50,50,50,50⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩,⟨51,51,51,51⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨51,51,51,51⟩,⟨52,52,52,52⟩],[⟨51,51,51,
  51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨51,51,51,51⟩,⟨52,52,52,52⟩,⟨52,52,52,52⟩],[⟨52,52,52,52⟩]]
lemma v26_fused_ok : checkFused 10 chkV26 tableV26 = true := by decide +kernel
lemma chkV26_step (w3 mr3 : Nat) (p n : V26) (h : chkV26 w3 mr3 p n = true)
    (k : Nat) (hk : k < 3) (hp : p.get k > 0) :
    p.get k + w3 ≤ n.get (k + 1) + 2 := by
  simp only [chkV26, Bool.and_eq_true] at h
  rcases h with ⟨⟨h0, h1⟩, h2⟩
  rcases k with _ | _ | _ | _
  · exact chkK_mp h0 hp
  · exact chkK_mp h1 hp
  · exact chkK_mp h2 hp
  · omega
def adjList10 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,
  57,58,59],[0,3,4,6,9,12,13,16,17,19,22,23,25,28,31,32,34,37,40,41,44,45,47,50,53,54,57,58],[0,4,6,9,13,17,19,23,25,28,32,34,37,41,45,47,50,54,58],[0,1,6,7,9,10,13,14,19,20,25,26,28,29,34,35,37,38,41,
  42,47,48,50,51,54,55],[0,1,2,9,10,11,13,14,15,19,20,21,28,29,30,37,38,39,41,42,43,50,51,52,54,55,56],[0,9,13,19,28,37,41,50,54],[0,1,2,3,13,14,15,16,19,20,21,22,28,29,30,31,41,42,43,44,54,55,56,57],
  [0,3,13,16,19,22,28,31,41,44,54,57],[0,13,19,28,41,54],[0,1,2,3,4,5,19,20,21,22,23,24,28,29,30,31,32,33,41,42,43,44,45,46],[0,3,4,19,22,23,28,31,32,41,44,45],[0,4,19,23,28,32,41,45],[0,1,19,20,28,29,
  41,42],[0,1,2,3,4,5,6,7,8,28,29,30,31,32,33,34,35,36,41,42,43,44,45,46,47,48,49],[0,3,4,6,28,31,32,34,41,44,45,47],[0,4,6,28,32,34,41,45,47],[0,1,6,7,28,29,34,35,41,42,47,48],[0,1,2,28,29,30,41,42,
  43],[0,28,41],[0,1,2,3,4,5,6,7,8,9,10,11,12,41,42,43,44,45,46,47,48,49,50,51,52,53],[0,3,4,6,9,12,41,44,45,47,50,53],[0,4,6,9,41,45,47,50],[0,1,6,7,9,10,41,42,47,48,50,51],[0,1,2,9,10,11,41,42,43,50,
  51,52],[0,9,41,50],[0,1,2,3,41,42,43,44],[0,3,41,44],[0,41],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18],[0,3,4,6,9,12,13,16,17],[0,4,6,9,13,17],[0,1,6,7,9,10,13,14],[0,1,2,9,10,11,13,14,15],[0,9,
  13],[0,1,2,3,13,14,15,16],[0,3,13,16],[0,13],[0,1,2,3,4,5],[0,3,4],[0,4],[0,1],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27],[0,3,4,6,9,12,13,16,17,19,22,23,25],[0,4,6,9,
  13,17,19,23,25],[0,1,6,7,9,10,13,14,19,20,25,26],[0,1,2,9,10,11,13,14,15,19,20,21],[0,9,13,19],[0,1,2,3,13,14,15,16,19,20,21,22],[0,3,13,16,19,22],[0,13,19],[0,1,2,3,4,5,19,20,21,22,23,24],[0,3,4,19,
  22,23],[0,4,19,23],[0,1,19,20],[0,1,2,3,4,5,6,7,8],[0,3,4,6],[0,4,6],[0,1,6,7],[0,1,2],[0]]
def adjVec10 : Vec64 (List Nat) := Vec64.ofList [] adjList10
def cols10Vec : Vec64 (List Nat × Nat) := Vec64.ofList ([], 0) (genColsStep 10 10 0 [] 0)
def u20Vec : Vec64 (List U20) := Vec64.ofList [] tableU20
def v25Vec : Vec64 (List V25) := Vec64.ofList [] tableV25
def v26Vec : Vec64 (List V26) := Vec64.ofList [] tableV26
lemma adjList10_len : adjList10.length = 60 := by decide
lemma tableU20_len : tableU20.length = 60 := by decide
lemma tableV25_len : tableV25.length = 60 := by decide
lemma tableV26_len : tableV26.length = 60 := by decide
def checkAdjMatch : Bool :=
  let cols := genColsStep 10 10 0 [] 0
  (List.range 60).all fun c2 =>
    let expected := (cols.zipIdx 0).filterMap fun (q, i) =>
      if okAdj q.1 (cols.getD c2 ([], 0)).1 then some i else none
    adjList10.getD c2 [] == expected
lemma adjMatch_ok : checkAdjMatch = true := by decide +kernel
def getEntryAdj {R : Type} (d : R) : List Nat → List R → Nat → R
  | [], _, _ => d
  | _, [], _ => d
  | a :: as, r :: rs, c1 => if a == c1 then r else getEntryAdj d as rs c1
lemma getEntryAdj_gt {R : Type} (d : R) (off : Nat) :
    ∀ (as : List Nat) (ns : List R), (∀ a ∈ as, off < a) → getEntryAdj d as ns off = d
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | a :: as, _ :: rs, h => by
    have hlt : off < a := h a (by simp)
    have hne : (a == off) = false := by rw [beq_eq_false_iff_ne]; omega
    simp only [getEntryAdj, hne]
    exact getEntryAdj_gt d off as rs (fun x hx => h x (by simp [hx]))
lemma getEntryAdj_eq_aux {R : Type} (d : R) (c2 : List Nat) :
    ∀ (qs : List (List Nat × Nat)) (off : Nat) (as : List Nat) (ns : List R) (c1 : Nat),
    as = (qs.zipIdx off).filterMap (fun (q, i) => if okAdj q.1 c2 then some i else none) →
    getEntryAdj d as ns (off + c1) = getEntry d c2 qs ns c1 := by
  intro qs
  induction qs with
  | nil =>
    intro off as ns c1 has; subst has; simp [getEntryAdj, getEntry]
  | cons q qs ih =>
    intro off as ns c1 has; subst has
    simp only [List.zipIdx_cons, List.filterMap_cons]
    by_cases hq : okAdj q.1 c2 = true
    · simp only [hq, ↓reduceIte]
      cases ns with
      | nil => cases c1 <;> simp [getEntryAdj, getEntry, hq]
      | cons n rest =>
        cases c1 with
        | zero => simp [getEntryAdj, getEntry, hq]
        | succ c1' =>
          have hne : (off == off + (c1' + 1)) = false := by rw [beq_eq_false_iff_ne]; omega
          simp only [getEntryAdj, getEntry, hq, hne, ↓reduceIte]
          rw [show off + (c1' + 1) = (off + 1) + c1' from by omega]
          exact ih (off + 1) _ rest c1' rfl
    · have hq' : okAdj q.1 c2 = false := Bool.eq_false_iff.mpr hq
      simp only [hq', Bool.false_eq_true, ↓reduceIte]
      cases c1 with
      | zero =>
        simp only [Nat.add_zero, getEntry, hq', Bool.false_eq_true, ↓reduceIte]
        apply getEntryAdj_gt
        intro x hx
        rw [List.mem_filterMap] at hx
        rcases hx with ⟨⟨p, i⟩, hp, hif⟩
        split_ifs at hif
        cases hif
        have hlt := List.mem_zipIdx hp
        omega
      | succ c1' =>
        simp only [getEntry, hq', Bool.false_eq_true, ↓reduceIte]
        rw [show off + (c1' + 1) = (off + 1) + c1' from by omega]
        exact ih (off + 1) _ ns c1' rfl
lemma getEntryAdj_eq {R : Type} (d : R) (ns : List R) (c1 c2 : Nat) (hc2 : c2 < 60) :
    getEntryAdj d (Vec64.get adjVec10 (c2 / 8) (c2 % 8)) ns c1 =
      getEntry d ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1
        (genColsStep 10 10 0 [] 0) ns c1 := by
  have hm := adjMatch_ok
  simp only [checkAdjMatch, List.all_eq_true, beq_iff_eq] at hm
  have h1 := hm c2 (List.mem_range.mpr hc2)
  dsimp only [adjVec10]
  rw [vec64_get_table [] adjList10 (by rw [adjList10_len]; omega) c2 (by rw [adjList10_len]; exact hc2), h1]
  have hgetD : (genColsStep 10 10 0 [] 0).getD c2 ([], 0) =
      (genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2) := by
    simp [List.getD_eq_getElem?_getD, cols10_len, hc2]
  rw [hgetD]
  simpa [Nat.zero_add] using getEntryAdj_eq_aux d
    ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1
    (genColsStep 10 10 0 [] 0) 0 _ ns c1 rfl
def getV (y c1 c2 : Nat) : Nat :=
  if y ≤ 23 then
    (getEntryAdj V25.zero (Vec64.get adjVec10 (c2 / 8) (c2 % 8)) (Vec64.get v25Vec (c2 / 8) (c2 % 8)) c1).get y
  else
    (getEntryAdj V26.zero (Vec64.get adjVec10 (c2 / 8) (c2 % 8)) (Vec64.get v26Vec (c2 / 8) (c2 % 8)) c1).get (y - 23)
def getU (q c1 c2 : Nat) : Nat :=
  (getEntryAdj U20.zero (Vec64.get adjVec10 (c2 / 8) (c2 % 8)) (Vec64.get u20Vec (c2 / 8) (c2 % 8)) c1).get q
lemma getV_eq (y c1 c2 : Nat) (hc2 : c2 < 60) :
    getV y c1 c2 =
      if y ≤ 23 then
        (getEntry V25.zero ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1
          (genColsStep 10 10 0 [] 0) (tableV25.getD c2 []) c1).get y
      else
        (getEntry V26.zero ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1
          (genColsStep 10 10 0 [] 0) (tableV26.getD c2 []) c1).get (y - 23) := by
  simp only [getV]
  split_ifs
  · rw [getEntryAdj_eq V25.zero _ c1 c2 hc2]
    dsimp only [v25Vec]
    rw [vec64_get_table [] tableV25 (by rw [tableV25_len]; omega) c2 (by rw [tableV25_len]; exact hc2)]
  · rw [getEntryAdj_eq V26.zero _ c1 c2 hc2]
    dsimp only [v26Vec]
    rw [vec64_get_table [] tableV26 (by rw [tableV26_len]; omega) c2 (by rw [tableV26_len]; exact hc2)]
lemma getU_eq (q c1 c2 : Nat) (hc2 : c2 < 60) :
    getU q c1 c2 =
      (getEntry U20.zero ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1
        (genColsStep 10 10 0 [] 0) (tableU20.getD c2 []) c1).get q := by
  simp only [getU]
  rw [getEntryAdj_eq U20.zero _ c1 c2 hc2]
  dsimp only [u20Vec]
  rw [vec64_get_table [] tableU20 (by rw [tableU20_len]; omega) c2 (by rw [tableU20_len]; exact hc2)]
lemma getEntry_zip_eq {R1 R2 : Type} (d1 : R1) (d2 : R2) (f1 : R1 → Nat) (f2 : R2 → Nat)
    (hf0 : f1 d1 = f2 d2) (c2 : List Nat) (cols : List (List Nat × Nat)) :
    ∀ (r1 : List R1) (r2 : List R2) (c1 : Nat),
      r1.length = r2.length →
      (List.zipWith (fun a b => f1 a == f2 b) r1 r2).all id = true →
      f1 (getEntry d1 c2 cols r1 c1) = f2 (getEntry d2 c2 cols r2 c1) := by
  intro r1 r2 c1 hlen hall
  induction cols generalizing r1 r2 c1 with
  | nil => simp [getEntry, hf0]
  | cons q qs ih =>
    cases c1 with
    | zero =>
      simp only [getEntry]
      split_ifs
      · cases r1 with
        | nil => cases r2 <;> simp at hlen ⊢; exact hf0
        | cons a as =>
          cases r2 with
          | nil => simp at hlen
          | cons b bs =>
            simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true, beq_iff_eq] at hall
            exact hall.1
      · exact hf0
    | succ c1' =>
      simp only [getEntry]
      split_ifs
      · cases r1 with
        | nil => cases r2 <;> simp at hlen ⊢; exact hf0
        | cons a as =>
          cases r2 with
          | nil => simp at hlen
          | cons b bs =>
            simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true] at hall
            exact ih as bs c1' (by simpa using hlen) hall.2
      · exact ih r1 r2 c1' hlen hall
lemma tableV26_anchor_ok :
    (tableV26.length == tableV25.length &&
     (List.zipWith (fun r26 r25 =>
       (r26.length == r25.length) &&
       (List.zipWith (fun a b => a.v23 == b.v23) r26 r25).all id) tableV26 tableV25).all id) = true := by decide +kernel
lemma hall_zip_idx (xs : List (List V26)) (ys : List (List V25)) (i : Nat)
    (hix : i < xs.length) (hiy : i < ys.length)
    (ha : (List.zipWith (fun r26 r25 => (r26.length == r25.length) &&
      (List.zipWith (fun a b => a.v23 == b.v23) r26 r25).all id) xs ys).all id = true) :
    (xs[i]'hix).length = (ys[i]'hiy).length ∧
    (List.zipWith (fun a b => a.v23 == b.v23) (xs[i]'hix) (ys[i]'hiy)).all id = true := by
  induction xs generalizing ys i with
  | nil => simp at hix
  | cons x xs ih =>
    cases ys with
    | nil => simp at hiy
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.all_cons, id_eq, Bool.and_eq_true, beq_iff_eq] at ha
      cases i with
      | zero => exact ha.1
      | succ i' => exact ih ys i' (by simpa using hix) (by simpa using hiy) ha.2
lemma getEntry_v26_anchor (c1 c2 : Nat) (_hc1 : c1 < 60) (hc2 : c2 < 60) :
    (getEntry V26.zero ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1
      (genColsStep 10 10 0 [] 0) (tableV26.getD c2 []) c1).v23 =
    (getEntry V25.zero ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1
      (genColsStep 10 10 0 [] 0) (tableV25.getD c2 []) c1).v23 := by
  have h := tableV26_anchor_ok
  rw [Bool.and_eq_true] at h
  have hc2_26 : c2 < tableV26.length := by rw [tableV26_len]; exact hc2
  have hc2_25 : c2 < tableV25.length := by rw [tableV25_len]; exact hc2
  obtain ⟨hlen, hok⟩ := hall_zip_idx tableV26 tableV25 c2 hc2_26 hc2_25 h.2
  have hd26 : tableV26.getD c2 [] = tableV26[c2]'hc2_26 := by simp [List.getD_eq_getElem?_getD, hc2_26]
  have hd25 : tableV25.getD c2 [] = tableV25[c2]'hc2_25 := by simp [List.getD_eq_getElem?_getD, hc2_25]
  rw [hd26, hd25]
  exact getEntry_zip_eq V26.zero V25.zero V26.v23 V25.v23 rfl _ _ _ _ c1 hlen hok
def r89 (c : List Nat) : Nat :=
  if 9 ∈ c then 2 else if 8 ∈ c then 1 else 0
inductive Trie3 where
  | empty : Trie3
  | leaf : Trie3
  | node : Trie3 → Trie3 → Trie3 → Trie3
def Trie3.child (t : Trie3) (b : Nat) : Trie3 :=
  match t, b with
  | .node c0 _ _, 0 => c0
  | .node _ c1 _, 1 => c1
  | .node _ _ c2, 2 => c2
  | _, _ => .empty
def memTrie (t : Trie3) : List Nat → Bool
  | [] => match t with | .leaf => true | _ => false
  | b :: bs => match t with
    | .node c0 c1 c2 =>
      match b with
      | 0 => memTrie c0 bs
      | 1 => memTrie c1 bs
      | 2 => memTrie c2 bs
      | _ => false
    | _ => false
def allPaths (t : Trie3) : List (List Nat) :=
  match t with
  | .empty => []
  | .leaf => [[]]
  | .node c0 c1 c2 =>
    (allPaths c0).map (0 :: ·) ++ (allPaths c1).map (1 :: ·) ++ (allPaths c2).map (2 :: ·)
lemma memTrie_allPaths (t : Trie3) (bs : List Nat) (h : memTrie t bs = true) :
    bs ∈ allPaths t := by
  induction t generalizing bs with
  | empty => cases bs <;> simp [memTrie] at h
  | leaf =>
    cases bs with
    | nil => simp [allPaths]
    | cons _ _ => simp [memTrie] at h
  | node c0 c1 c2 ih0 ih1 ih2 =>
    cases bs with
    | nil => simp [memTrie] at h
    | cons b bs =>
      simp only [allPaths, List.mem_append, List.mem_map]
      match b with
      | 0 => left; left; exact ⟨bs, ih0 bs h, rfl⟩
      | 1 => left; right; exact ⟨bs, ih1 bs h, rfl⟩
      | 2 => right; exact ⟨bs, ih2 bs h, rfl⟩
      | n + 3 => simp [memTrie] at h
def colW10 (c : Nat) : Nat := (Vec64.get cols10Vec (c / 8) (c % 8)).2
def colL10 (c : Nat) : List Nat := (Vec64.get cols10Vec (c / 8) (c % 8)).1
structure ColMeta where
  w : Nat
  mr : Nat
  h0 : Bool
  h1 : Bool
  h8 : Bool
  h9 : Bool
def ok2MaskVec : Vec64 Nat := Vec64.ofList 0 [1152921504606846975,537823595253709661,1075787945209722619,999780423426830327,288124810124984271,249558030426422093,1151936221694393919,
  537119821744814621,1075365681104385595,1136030944419897855,523185109758353757,1063401534405959931,991898162006254071,18014398508965887,15406038478494557,12938433149802235,8988505404870647,
  17908832482631631,15370849803049805,1152921504338935807,537823595070733149,1075787945078126331,999780423163113463,288124809882238927,249558030251834189,1151936221661363775,537119821729610269,
  1075365681073452603,1152919305852026879,537821714863340381,1075786366003934971,999779326331121655,288122624255066063,249556154331020109,1151934143198658111,537118027253791261,1075364153438205499,
  1136030807249379839,523185016074379613,1063401467028660475,991898026983219703,2199023255551,1880573590365,1579337873147,1097359880183,2186112794575,1876270103373,2078529289791,1794506471965,
  1527697602107,137438945791,93867188573,67509379323,135287202295,2199022739455,1880573352797,1579337389819,1097359429623,2186112671695,1876269996877]
def colMetaVec : Vec64 ColMeta := Vec64.ofList ⟨0,0,false,false,false,false⟩ [⟨0,0,false,false,false,false⟩,⟨1,10,false,false,false,true⟩,⟨1,9,false,false,true,false⟩,⟨1,8,false,false,false,false⟩,⟨1,
  7,false,false,false,false⟩,⟨2,10,false,false,false,true⟩,⟨1,6,false,false,false,false⟩,⟨2,10,false,false,false,true⟩,⟨2,9,false,false,true,false⟩,⟨1,5,false,false,false,false⟩,⟨2,10,false,false,false,
  true⟩,⟨2,9,false,false,true,false⟩,⟨2,8,false,false,false,false⟩,⟨1,4,false,false,false,false⟩,⟨2,10,false,false,false,true⟩,⟨2,9,false,false,true,false⟩,⟨2,8,false,false,false,false⟩,⟨2,7,false,
  false,false,false⟩,⟨3,10,false,false,false,true⟩,⟨1,3,false,false,false,false⟩,⟨2,10,false,false,false,true⟩,⟨2,9,false,false,true,false⟩,⟨2,8,false,false,false,false⟩,⟨2,7,false,false,false,false⟩,
  ⟨3,10,false,false,false,true⟩,⟨2,6,false,false,false,false⟩,⟨3,10,false,false,false,true⟩,⟨3,9,false,false,true,false⟩,⟨1,2,false,true,false,false⟩,⟨2,10,false,true,false,true⟩,⟨2,9,false,true,true,
  false⟩,⟨2,8,false,true,false,false⟩,⟨2,7,false,true,false,false⟩,⟨3,10,false,true,false,true⟩,⟨2,6,false,true,false,false⟩,⟨3,10,false,true,false,true⟩,⟨3,9,false,true,true,false⟩,⟨2,5,false,true,
  false,false⟩,⟨3,10,false,true,false,true⟩,⟨3,9,false,true,true,false⟩,⟨3,8,false,true,false,false⟩,⟨1,1,true,false,false,false⟩,⟨2,10,true,false,false,true⟩,⟨2,9,true,false,true,false⟩,⟨2,8,true,
  false,false,false⟩,⟨2,7,true,false,false,false⟩,⟨3,10,true,false,false,true⟩,⟨2,6,true,false,false,false⟩,⟨3,10,true,false,false,true⟩,⟨3,9,true,false,true,false⟩,⟨2,5,true,false,false,false⟩,⟨3,10,
  true,false,false,true⟩,⟨3,9,true,false,true,false⟩,⟨3,8,true,false,false,false⟩,⟨2,4,true,false,false,false⟩,⟨3,10,true,false,false,true⟩,⟨3,9,true,false,true,false⟩,⟨3,8,true,false,false,false⟩,⟨3,7,
  true,false,false,false⟩,⟨4,10,true,false,false,true⟩]
def ok2Fast (c0 c2 : Nat) : Bool := (Vec64.get ok2MaskVec (c0 / 8) (c0 % 8)).testBit c2
def metaFast (c : Nat) : ColMeta := Vec64.get colMetaVec (c / 8) (c % 8)
def r89Fast (c : Nat) : Nat := let m := metaFast c; if m.h9 then 2 else if m.h8 then 1 else 0
def getVStruct (c1 c2 : Nat) : V25 × V26 :=
  let a := Vec64.get adjVec10 (c2 / 8) (c2 % 8)
  (getEntryAdj V25.zero a (Vec64.get v25Vec (c2 / 8) (c2 % 8)) c1,
   getEntryAdj V26.zero a (Vec64.get v26Vec (c2 / 8) (c2 % 8)) c1)
def getUStruct (c2 c1 : Nat) : U20 :=
  getEntryAdj U20.zero (Vec64.get adjVec10 (c1 / 8) (c1 % 8)) (Vec64.get u20Vec (c1 / 8) (c1 % 8)) c2
def edgeStructs : List (Nat × Nat × Nat × V25 × V26 × U20) :=
  (List.range 60).foldl (fun acc c2 =>
    let w2 := (metaFast c2).w
    (Vec64.get adjVec10 (c2 / 8) (c2 % 8)).foldl (fun acc2 c1 =>
      let w12 := 88 + (metaFast c1).w + w2
      let (r25, r26) := getVStruct c1 c2
      let ru := getUStruct c2 c1
      (c1, c2, w12, r25, r26, ru) :: acc2) acc) []
def pairExcessOk (w12 : Nat) (r25 : V25) (r26 : V26) (ru : U20) : Bool :=
  (List.range' 10 17).all fun y =>
    let v := if y ≤ 23 then r25.get y else r26.get (y - 23)
    if v == 0 then true else
      (List.range' 2 17).all fun u_idx =>
        let m := y + u_idx - 2
        if m < 16 || m > 26 then true else
          let u := ru.get u_idx
          if u == 0 then true else v + u ≤ w12
def checkExcessAllF : Bool :=
  edgeStructs.all fun (_, _, w12, r25, r26, ru) => pairExcessOk w12 r25 r26 ru
def pushPairB (b : Nat) (p : Nat × Nat × Nat)
    (acc : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  match b with
  | 0 => (if p ∈ acc.1 then acc.1 else p :: acc.1, acc.2.1, acc.2.2)
  | 1 => (acc.1, if p ∈ acc.2.1 then acc.2.1 else p :: acc.2.1, acc.2.2)
  | _ => (acc.1, acc.2.1, if p ∈ acc.2.2 then acc.2.2 else p :: acc.2.2)
def reachEdgesM (edges : List (Nat × Nat × Nat × V25 × V26 × U20)) (m y : Nat) :
    List (Nat × Nat × Nat) :=
  edges.foldl (fun acc (c1, c2, w12, r25, r26, ru) =>
    let v := if y ≤ 23 then r25.get y else r26.get (y - 23)
    let u := ru.get (m - y + 2)
    if v > 0 && u > 0 && v + u == w12 then (c1, c2, v) :: acc else acc) []
def stepPatLayer (edgesY : List (Nat × Nat × Nat)) (active : List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  active.foldl (fun acc (c1, c2, v1) =>
    edgesY.foldl (fun acc2 (c2', c3, v2) =>
      if c2 == c2' && ok2Fast c1 c3 && (v2 == v1 + (metaFast c3).w - 2) then
        pushPairB (r89Fast c3) (c2, c3, v2) acc2
      else acc2) acc) ([], [], [])
def initPatBucketsF2 (edges : List (Nat × Nat × Nat × V25 × V26 × U20)) (m : Nat) :
    List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat) :=
  (reachEdgesM edges m 10).foldl (fun acc (c1, c2, v) => pushPairB (r89Fast c2) (c1, c2, v) acc) ([], [], [])
def dfsPatF2 (layerEdges : List (List (Nat × Nat × Nat))) (nd : Trie3) (active : List (Nat × Nat × Nat)) : Bool :=
  match layerEdges, nd with
  | [], .leaf => true
  | edgesY :: rest, .node c0 c1 c2 =>
    let (b0, b1, b2) := stepPatLayer edgesY active
    (if b0.isEmpty then true else dfsPatF2 rest c0 b0) &&
    (if b1.isEmpty then true else dfsPatF2 rest c1 b1) &&
    (if b2.isEmpty then true else dfsPatF2 rest c2 b2)
  | _, _ => false
def checkPatTrieMF2 (edges : List (Nat × Nat × Nat × V25 × V26 × U20)) (m : Nat) (pt : Trie3) : Bool :=
  let (b0, b1, b2) := initPatBucketsF2 edges m
  let layers := (List.range' 11 (m - 10)).map (reachEdgesM edges m)
  match pt with
  | .node c0 c1 c2 =>
    (if b0.isEmpty then true else dfsPatF2 layers c0 b0) &&
    (if b1.isEmpty then true else dfsPatF2 layers c1 b1) &&
    (if b2.isEmpty then true else dfsPatF2 layers c2 b2)
  | _ => false
def patToForbAux : Nat → List Nat → List Nat
  | _, [] => []
  | p0, p1 :: rest =>
    let p2 := match rest with | x :: _ => x | [] => 0
    let fb := if p1 == 2 then 2 else if p1 == 1 || p0 == 2 || p2 == 2 then 1 else 0
    fb :: patToForbAux p1 rest
def patToForb (p : List Nat) : List Nat :=
  match p with
  | [] => []
  | p0 :: rest => patToForbAux p0 rest
def checkPatToForb (pt ft : Trie3) (w : Nat) : Bool :=
  (allPaths pt).all fun p => (p.length == w + 1) && memTrie ft (patToForb p)
def insBucket (c2 c1 v : Nat) : List (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat))
  | [] => [(c2, [(c1, v)])]
  | (k, xs) :: rest => if k == c2 then (k, (c1, v) :: xs) :: rest else (k, xs) :: insBucket c2 c1 v rest
def stepQB (k fb : Nat) (extra10 : Bool) (buckets : List (Nat × List (Nat × Nat))) :
    List (Nat × List (Nat × Nat)) :=
  buckets.foldl (fun acc (c1, c0vs) =>
    (Vec64.get adjVec10 (c1 / 8) (c1 % 8)).foldl (fun acc2 c2 =>
      let m2 := metaFast c2
      let okmr := m2.mr ≤ k + 1
      let okfb := if fb == 2 then !m2.h0 && !m2.h1 else if fb == 1 then !m2.h0 else true
      let okex := if extra10 then
                    (if k ≥ 9 then !m2.h9 && (if k == 10 then !m2.h8 else true) else true)
                  else true
      if okmr && okfb && okex then
        let best := c0vs.foldl (fun mx (c0, v) => if ok2Fast c0 c2 then max mx v else mx) 0
        if best > 0 then insBucket c2 c1 (best + m2.w) acc2 else acc2
      else acc2) acc) []
def dfsQB (w target : Nat) (extra10 : Bool) (nd : Trie3) (k rem : Nat)
    (buckets : List (Nat × List (Nat × Nat))) : Bool :=
  match rem with
  | 0 => buckets.all fun (_, xs) => xs.all fun (_, v) => v ≤ target
  | r + 1 =>
    let surv := if k < 2 then buckets else buckets.filterMap fun (c1, c0vs) =>
      let w1 := (metaFast c1).w
      let xs := c0vs.filter fun (c0, v) =>
        let u := getU (r + 3) c1 c0
        u == 0 || v + u + 2 * (r + 3) ≥ target + 41 + (metaFast c0).w + w1
      if xs.isEmpty then none else some (c1, xs)
    match nd with
    | .node o0 o1 o2 =>
      (match o0 with | .empty => true | ch => dfsQB w target extra10 ch (k + 1) r (stepQB k 0 extra10 surv)) &&
      (match o1 with | .empty => true | ch => dfsQB w target extra10 ch (k + 1) r (stepQB k 1 extra10 surv)) &&
      (match o2 with | .empty => true | ch => dfsQB w target extra10 ch (k + 1) r (stepQB k 2 extra10 surv))
    | _ => false
def checkQTrieF (w target : Nat) (extra10 : Bool) (ft : Trie3) : Bool :=
  dfsQB w target extra10 ft 0 w [(0, [(0, 1)])]
abbrev N := Trie3.node
abbrev E := Trie3.empty
abbrev L := Trie3.leaf
def patTrie16 : Trie3 := (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) E (N L E E)) (N (N L E L) E E) E) E E)) (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E)
  (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E) E) E E)) E E) (N (N (N (N E (N (N E E
  L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) (N (N (N E L L) (N L E E) E) E E)) (N (N (N (N E E L) E (N L E E)) E (N (N L L E) E E)) E E) E) E E))
def forbTrie16 : Trie3 := (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) (N (N (N E (N E E L) E) (N E E (N E
  L E)) E) (N E E (N E (N L L E) E)) (N E (N (N E L E) (N L E L) E) E)) (N E (N (N E (N L E L) E) (N (N L E E) (N E E L) (N E L E)) E) E)) (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E
  (N E L E)) (N E (N E L E) E)) E) E))
def patTrie17 : Trie3 := (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) (N (N E E (N (N (N (N E E L)
  (N L E E) (N L E E)) (N (N E E L) E E) E) E E)) E E) (N (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N E E (N L E E)) E E) (N (N (N E L L) (N L E E) E) E E)) (N (N (N (N E E L) E (N L E E)) E
  (N (N E L E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N E E (N L E E)) E E) E) E E)) E E) (N (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E))
  (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) (N L E E) (N L E E)) (N (N L E L) E E) E) E E)) (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) E E) E E)) E E) E) E E))
def forbTrie17 : Trie3 := (N (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) (N (N (N E (N E (N E E (N E L E)) E) E) (N (N (N E (N E E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E)
  E)) E) (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N E E L) E) E)) (N E (N (N E (N L E L) E) (N (N L E E) (N E E L) (N E L E)) E) E)) (N E (N (N E (N E (N E E L) E) E) (N (N E (N E
  E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N (N (N E (N E (N E E L) E) E) (N E (N E E (N E L E)) (N E (N E L E) E)) E) (N (N (N E (N E E L) E) (N E E (N E L E)) E) (N E E (N E (N E L
  E) E)) (N E (N (N E L E) (N L E L) E) E)) E) E))
def patTrie18 : Trie3 := (N (N (N E E (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E (N L E E)) E (N (N E L E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E
  L) E E) (N (N E L E) E E)) E E) E E)) E E) (N (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L E E)) (N (N L
  E L) E E) E) E E)) (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) E E) E E)) E E) E) E E)) (N (N (N E E (N (N E (N (N (N E E L) E (N L E E)) E E) E) E E)) E (N (N (N E (N (N E E (N L E E)) E E) (N
  (N (N E L L) E E) E E)) E E) E E)) E E) (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E
  (N L E E)) E E) E) E E)) (N (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) (N L E E) E) E E)) E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E))
def forbTrie18 : Trie3 := (N (N E (N E E (N E (N E (N (N E (N E E L) E) (N E E (N E L E)) E) E) E)) E) (N (N E (N E (N E E (N E (N (N E L E) (N E E L) E) E)) (N E (N E (N E (N E E L) E) E) E)) E) (N
  (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N L E L) E) E)) E) (N E E (N E (N (N E (N L E L) E) (N E (N E E L) (N E L E)) E) E)) (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L)
  E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N (N E (N E (N E E (N E L E)) E) E) (N (N (N E (N E E L) E) (N E E (N E L E)) E) (N E E (N E (N E L E) E)) (N E (N (N E L E) (N E E L) E) E)) E)
  E)) (N E (N (N (N E (N E (N E E (N E L E)) E) E) (N (N (N E (N E E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E) E)) E) (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N
  E E L) E) E)) (N E (N (N E (N E E L) E) (N (N L E E) (N E E L) (N E L E)) E) E)) E) E))
def patTrie19 : Trie3 := (N (N (N E E (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) E E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N L E
  E)) E E) (N (N (N E L L) E E) E E)) E E) E E)) E E) (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N
  (N E E L) E (N L E E)) E E) E) E E)) (N (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) (N L E E) E) E E)) E (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) (N (N E E (N (N (N (N E
  E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L E E)) (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) (N (N
  (N E (N (N E E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E) E) E E)) E E) (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E L L) E E) E E)) (N (N (N (N E E L) E (N L E E)) E (N (N E L E) E
  E)) E E) E) E E)) (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) E (N L E E)) (N (N L E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E
  E)) E E) E) E E)) E E) E) E E))
def forbTrie19 : Trie3 := (N E (N (N E (N E (N E E (N E (N (N E (N L E L) E) (N E (N E E L) (N E L E)) E) E)) E) E) (N (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N E E (N E (N (N E (N E E L) E) (N
  (N L E E) (N E E L) (N E L E)) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N (N E (N E (N E E (N E L E)) E) E) (N (N (N E
  (N E E L) E) (N E E (N E L E)) E) (N E E (N E (N E L E) E)) (N E (N (N E L E) (N E E L) E) E)) E) E)) (N E (N (N E (N (N (N E (N E E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E) E)) E)
  (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N E E L) E) E)) (N E (N (N E (N E E L) E) (N E (N E E L) (N E L E)) E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E L E) (N E E L)
  E) E)) (N E (N E (N E (N E E L) E) E) E)) E) (N (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N L E L) E) E)) E) (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) (N E (N (N E (N E
  (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) E) E))
def patTrie20 : Trie3 := (N (N (N E E (N (N (N E E (N (N (N E E (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) (N (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) (N L E E) E) E E)) E
  (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) (N (N E E (N (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L E E))
  (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) (N (N (N E (N (N E E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E) E) E E)) E E) (N (N (N E (N (N E E (N
  L E E)) E E) (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E (N L E E)) E (N (N E L E) E E)) E E) E) E E)) (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) E (N L E E)) (N (N L E L) E
  E) E) E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N
  E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) E E) E E)) E E) (N (N (N (N E E (N (N (N
  E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L E E)) (N (N E E L) E E) E) E E)) (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) E E) E E)) E E) E) E
  E)) (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) E) (N (N (N E E L) E (N L E E)) E E) E) E E)) E (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E L L) E E) E E)) E
  E) E E)) E E) E) E E))
def forbTrie20 : Trie3 := (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E L) E) E) (N E E (N E (N E L E) E)) E) E)) E) E) (N (N (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) (N E E (N E (N (N E
  (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) E) E) E)) E) (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E)) (N E (N (N E (N (N (N E (N E
  E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E) E)) E) (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N E E L) E) E)) (N E (N (N E (N E E L) E) (N E (N E E L) (N E L E))
  E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) (N (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N L E L) E) E)) E) (N E E (N E (N E (N E (N E E L) (N
  E L E)) E) E)) (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E (N L E L) E) (N E (N E E L) (N E L E))
  E) E)) E) E) (N (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N E E (N E (N (N E (N E E L) E) (N (N L E E) (N E E L) (N E L E)) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E)
  (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N (N E (N E (N E E (N E L E)) E) E) (N (N (N E (N E E L) E) (N E E (N E L E)) E) (N E E (N E (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E) E))
def patTrie21 : Trie3 := (N (N (N E E (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) E E) E E)) (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) E (N L E E)) (N (N L E L) E E) E)
  E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L)
  E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) E E) E E)) E E) (N (N (N E E (N (N E (N (N E E
  L) E E) E) E E)) (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) E E) E E)) E E) E) E E)) (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) E) (N (N (N E E L) E (N L
  E E)) E E) E) E E)) E (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) E E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E)
  E) E E)) E E) (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) (N (N E E (N (N E L E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N L E E)) E E) (N
  (N (N E L L) E E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) (N (N (N (N E E
  (N (N E L E) E E)) E (N (N (N E L L) (N L E E) E) E E)) E (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E (N
  L E E)) E (N (N E L E) E E)) E E) E) E E)) E (N (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L E E)) (N (N E E L) E E) E) E E)) (N
  (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) E) E E))
def forbTrie21 : Trie3 := (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N E E L) E) (N
  E E (N E L E)) E) (N E E (N E (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E) (N E E (N E (N (N E (N (N (N E (N E E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E) E)) E) (N E (N E E
  (N E (N E (N E E L) E) E)) (N E (N (N E (N E E L) E) (N E (N E E L) (N E L E)) E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) (N (N (N E (N E E (N E (N E L E) E)) E)
  (N E E (N E (N (N E L E) (N L E L) E) E)) E) (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) E)
  E)) (N E (N (N E (N E (N E E (N E (N (N E (N L E L) E) (N E (N E E L) (N E L E)) E) E)) E) E) (N (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N E E (N E (N (N E (N E E L) E) (N (N L E E) (N E E L)
  (N E L E)) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N (N E (N E (N E E (N E L E)) E) E) (N E (N E E (N E (N E L E) E))
  (N E (N E (N E E L) E) E)) E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E L) E) E) (N E E (N E (N E L E) E)) E) E)) E) E) (N (N (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) (N E
  E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) E) E) E)) E) (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E E (N E (N E (N E E L) E) E)) E) E)) (N E (N E (N (N E (N
  E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N E E L) E) E)) (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E))
def patTrie22 : Trie3 := (N (N (N E E (N (N (N E E (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E E) E E)) (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) E) (N
  (N (N E E L) E (N L E E)) E E) E) E E)) E (N (N (N E E (N (N (N E E L) E E) E E)) E E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E) E)
  E E)) E E) (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) (N (N E E (N (N E L E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N L E E)) E E) (N (N
  (N E L L) E E) E E)) E E) E E)) E E) (N (N (N E E (N (N (N E E (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) (N (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) (N L E E) E) E E)) E
  (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E (N L E E)) E (N (N E L E) E E)) E E) E) E E)) E (N (N (N E E
  (N (N E (N (N E E L) E E) E) E E)) E E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) E E) E E)) E E) (N (N (N E E (N (N E (N (N E E L) E E) E) E
  E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E
  E L) E (N L E E)) (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) (N (N (N E (N (N E E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E) E) E E)) E E) (N (N
  (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) (N (N E E (N (N E L E) E E)) E E) E) E E)) (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) E (N L E E)) (N (N L E L) E E) E)
  E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E) E E)) (N (N (N E E (N (N E (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) E E) E E)) E E)
  E) E E)) E (N (N (N E (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E E)) E E) E) E E))
def forbTrie22 : Trie3 := (N E (N (N E (N E (N E E (N E (N (N E (N (N (N E (N E E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E) E)) E) (N E (N E E (N E (N E (N E E L) E) E)) (N E (N (N
  E (N E E L) E) (N E (N E E L) (N E L E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) E)) E) (N E E (N E (N (N E
  (N E (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N
  (N E (N L E L) E) (N E (N E E L) (N E L E)) E) E)) E) E) (N (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N E E (N E (N (N E (N E E L) E) (N (N L E E) (N E E L) (N E L E)) E) E)) E) (N E E (N E (N (N
  E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N (N E (N E (N E E (N E L E)) E) E) (N E (N E E (N E (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E)
  E)) (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E L) E) E) (N E E (N E (N E L E) E)) E) E)) E) E) (N (N (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E)
  (N (N E (N E E L) E) (N E E (N E L E)) E) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E E L) E) E)) E) E)) (N E (N E (N E (N E E (N E (N E (N E E L) E) E)) (N E (N E (N E (N E E L) E) E) E)) E)
  E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N E E L) E) (N E E (N E L E))
  E) (N E E (N E (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) E)) (N E (N E (N (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N
  E L E) (N L E L) E) E)) E) (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) (N E (N E (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) E) E)) E) E))
def patTrie23 : Trie3 := (N (N (N E E (N (N E (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E (N L E E)) E (N (N E L E) E E)) E E) E) E E)) E (N (N (N E E (N (N E (N (N E E
  L) E E) E) E E)) E E) E E)) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) E E) E E)) E E) (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) (N (N E E (N
  (N (N E E L) E E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L E E))
  (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) E E) E E)) (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N
  (N (N E E L) E (N L E E)) (N (N L E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E) E E)) (N (N (N E E (N (N E (N (N (N E E (N (N
  E L E) E E)) E (N (N (N E L L) E E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E L L) E E) E E)) E E) E E)) E E) (N (N E (N (N
  E E (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E) (N (N E L
  E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) E E) E E)) E E) (N (N (N E E (N (N E (N (N E E L) E E) E) E
  E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) E) (N (N (N E E L) E (N L E E)) E E) E) E E)) E (N (N (N E E
  (N (N (N E E L) E E) E E)) E E) E E)) E E) E) E E)) (N (N (N E E (N (N (N E E (N (N (N E E (N (N E L E) E E)) E E) E E)) (N (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) (N L E E) E) E E)) E (N
  (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) E (N (N (N E (N (N E E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E) E) E E)) E E) (N (N (N E (N (N E E (N L E E)) E E) (N (N
  (N E E L) E E) E E)) (N (N E E (N (N E L E) E E)) E E) E) E E)) E E) E E)) E E) E) E E))
def forbTrie23 : Trie3 := (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N
  E (N E L E) E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N L E L) E) E)) E) (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) (N
  E (N E (N E E (N E (N E L E) E)) E) E)) E) E)) E) (N E E (N E (N (N E (N E (N E E (N E (N (N E (N L E L) E) (N E (N E E L) (N E L E)) E) E)) E) E) (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N
  E (N E E (N E (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E L) E) E) (N E E (N E (N E L E) E)) E) E)) E) E) (N (N (N E (N E E (N E (N E (N E
  (N E E L) E) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) E) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E E L) E) E)) E) E)) (N E (N E (N E (N E E (N
  E (N E (N E E L) E) E)) (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E)) E) E) (N
  (N E (N E E (N E (N E (N (N (N E (N E E L) E) (N E E (N E L E)) E) (N E E (N E (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) E)) (N
  E (N E (N E (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) E) E) E)) E) E)) (N E (N (N E (N E (N E E (N E (N (N E (N (N (N E (N E E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E) E))
  E) (N E (N E E (N E (N E (N E E L) E) E)) (N E (N (N E (N E E L) E) (N E (N E E L) (N E L E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L
  E) (N E E L) E) E)) E) E) E)) E) E (N E (N E (N (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N E E (N E (N (N E (N E E L) E) (N (N L E E) (N E E L) (N E L E)) E) E)) E) (N E E (N E (N (N E (N E (N E
  E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N E (N E E (N E (N E (N E E L) E) E)) E) E)) E) E)) E) E))
def patTrie24 : Trie3 := (N (N (N E E (N (N E (N (N (N E E (N (N E (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) E E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N
  (N E (N (N E E (N L E E)) E E) (N (N (N E L L) E E) E E)) E E) E E)) E E) (N (N E (N (N E E (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N
  (N E (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E E (N (N (N E E (N (N E (N (N E E
  L) E E) E) E E)) E E) E E)) (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) E) (N (N (N E E L) E (N L E E)) E E) E) E E)) E (N (N (N E E (N (N (N E E L) E E) E E)) E
  E) E E)) E E) E) E E)) (N (N (N E E (N (N (N E E (N (N (N E E (N (N E L E) E E)) E E) E E)) (N (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) (N L E E) E) E E)) E (N (N (N E E (N L E E)) (N (N E E
  L) E E) E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L
  E E)) (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) E) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E
  L) E E) E) E E)) E E) (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) (N (N E E (N (N E L E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N L E E)) E
  E) (N (N (N E L L) E E) E E)) E E) E E)) E E) (N (N E (N (N E E (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E
  L) E (N L E E)) E (N (N E L E) E E)) E E) E) E E)) E (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E E) E E)) E E) E) E E)) (N (N (N E E (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) E E) E
  E)) (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) E (N L E E)) (N (N L E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E
  E)) E E) E) E E)) E (N (N (N E (N (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) E E) E E)) E E) (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E
  E)) E E) E E)) E E) E) E E))
def forbTrie24 : Trie3 := (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E (N (N E (N L E L) E) (N E (N E E L) (N E L E)) E) E)) E) E) (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E (N E
  E (N E (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N E E (N E (N (N E (N E E L) E) (N (N L E E) (N E E L) (N
  E L E)) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N E (N E E (N E (N E (N E E L) E) E)) E) E)) E) E)) E) (N E E (N E (N
  (N E (N E (N E E (N E (N (N E (N E (N E E L) E) E) (N E E (N E (N E L E) E)) E) E)) E) E) (N E E (N E (N E (N E (N E E (N E (N E (N E E L) E) E)) (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E)) (N E
  (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N E E L) E) (N E E (N E L E)) E) (N E E (N E
  (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) E)) (N E (N E (N E (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) E) E) E)) E) E))
  (N E (N (N E (N E (N E E (N E (N (N E (N (N (N E (N E E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E) E)) E) (N E (N E E (N E (N E (N E E L) E) E)) (N E (N (N E (N E E L) E) (N E (N E E
  L) (N E L E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) E)) E) E E) E) E)) (N E (N (N E (N E (N E E (N E (N (N
  E (N E (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E
  (N (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N L E L) E) E)) E) (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) (N E (N E (N E E (N E (N E L E) E)) E) E)) E) E)) E) E (N E (N E
  (N (N (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) E) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E E L) E) E))
  E) E)) (N E (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E)) E) E))
def patTrie25 : Trie3 := (N (N (N E E (N (N E (N (N (N E E (N (N (N E E (N (N (N E E (N (N E L E) E E)) E E) E E)) (N (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) (N L E E) E) E E)) E (N (N (N E
  E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E E) E (N (N L L E) E E)) E E) (N
  (N (N (N E E L) E (N L E E)) (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) E) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N (N (N (N E E L) (N L E
  E) (N L E E)) (N (N E E L) E E) E) E E)) E E) (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) (N (N E E (N (N E L E) E E)) E E) E) E E)) E E) E E)) E E) (N (N E (N (N (N E E (N (N (N
  E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E (N L E E)) E (N (N E L E) E E)) E E) E) E E)) E (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E E) E E)) E E) E) E E)) (N (N (N E E (N (N (N E E
  (N (N (N E E (N (N (N E E L) E E) E E)) E E) E E)) (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) E (N L E E)) (N (N L E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E)
  E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N E (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E) (N
  (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E E)) E E) E) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) E E) E E)) E E)
  (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E L) E
  E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L E E)) (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) E) (N (N (N E E (N (N E (N (N (N E E (N (N E L E) E E))
  E (N (N (N E L L) E E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N (N E E (N (N (N E E (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E E) E E)) (N (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E
  (N (N (N E (N (N E E L) E E) E) (N (N (N E E L) E (N L E E)) E E) E) E E)) E (N (N (N E E (N (N (N E E L) E E) E E)) E E) E E)) E E) E) E E)) E (N (N (N E (N (N E E (N (N (N E (N (N E E (N L E E)) E
  E) (N (N (N E L L) E E) E E)) E E) E E)) E E) (N (N E (N (N E E (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) E E) E E)) E E) E) E E))
def forbTrie25 : Trie3 := (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E L) E) E) (N E E (N E (N E L E) E)) E) E)) E) E) (N E E (N E (N E (N E (N E E (N E (N E (N E E L)
  E) E)) (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E
  L) E) (N E E (N E L E)) E) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E E L) E) E)) E) E)) (N E (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E)) E) (N E E (N E (N (N E (N E (N E E (N
  E (N (N E (N E (N E E (N E L E)) E) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E)) E) E) (N E E (N E (N E (N E (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) E) E) E)) E) E)) (N E (N (N E (N
  E (N E E (N E (N (N E (N (N (N E (N E E L) E) E E) (N E E (N E (N L L E) E)) (N E (N E (N E E L) E) E)) E) (N E (N E E (N E (N E (N E E L) E) E)) (N E (N (N E (N E E L) E) (N E (N E E L) (N E L E))
  E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) E)) E) E E) E) E)) (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E
  (N E (N (N E L E) (N E E L) E) E)) E) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N
  E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N L E L) E) E)) E) (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) (N E (N E (N E E (N E (N E L E) E)) E) E)) E) E)) E) E E) E) E)) (N E (N (N E
  (N E (N E E (N E (N (N E (N E (N E E (N E (N (N E (N L E L) E) (N E (N E E L) (N E L E)) E) E)) E) E) (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E (N E E (N E (N E L E) E)) (N E (N E (N E E
  L) E) E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N E E (N E (N (N E (N E E L) E) (N (N L E E) (N E E L) (N E L E)) E) E)) E) (N E E (N E (N (N E
  (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N E (N E E (N E (N E (N E E L) E) E)) E) E)) E) E)) E) E (N E (N E (N (N E (N E E (N E (N E (N (N (N E (N E
  E L) E) (N E E (N E L E)) E) (N E E (N E (N E L E) E)) (N E (N E (N E E L) E) E)) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E) E)) E) E))
def patTrie26 : Trie3 := (N (N (N E E (N (N E (N (N (N E E (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) E E) E E)) (N (N (N (N E E (N (N (N E E L) E E) E E)) E (N (N (N (N E E L) E (N L E E))
  (N (N L E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N E (N
  (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E E)) E E) E) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N
  (N E E (N (N (N E (N (N E E L) E E) (N (N E L E) E E)) E E) E E)) E E) (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) E E)) E E) (N (N E (N (N
  (N E E (N (N E (N (N (N E E (N (N E L E) E E)) E (N (N (N E L L) E E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N (N E E (N (N (N E E (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E E) E E)) (N (N
  (N (N E E (N (N E (N (N E E L) E E) E) E E)) E (N (N (N E (N (N E E L) E E) E) (N (N (N E E L) E (N L E E)) E E) E) E E)) E (N (N (N E E (N (N (N E E L) E E) E E)) E E) E E)) E E) E) E E)) E E) E E)
  E) E E)) (N (N E E (N (N (N E (N (N E E (N (N (N E (N (N E E (N (N (N (N E E L) (N L E E) (N L E E)) (N (N E E L) E E) E) E E)) E E) (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E E L) E E) E E)) (N
  (N E E (N (N E L E) E E)) E E) E) E E)) E E) E E)) E E) E) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N (N (N E (N (N E E (N L E E)) E E) (N (N (N E L L) E E) E E)) E E) E E)) E E) (N
  (N E (N (N E E (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) E E) E E)) E E) (N (N (N E (N (N E E (N (N (N E (N (N E E (N (N (N E L L) E E) E E)) E E) (N (N (N E (N (N E E L) E E)
  (N (N E L E) E E)) (N (N (N E E L) E (N L E E)) E E) E) E E)) E E) E E)) E E) E) (N (N (N E E (N (N (N E E (N (N (N E E (N (N E L E) E E)) E E) E E)) (N (N (N (N E E (N (N E L E) E E)) E (N (N (N E L
  L) (N L E E) E) E E)) E (N (N (N E E (N L E E)) (N (N E E L) E E) E) E E)) E E) E) E E)) E E) E E) E) E E)) (N (N (N E E (N (N E (N (N (N E E (N (N (N E E (N (N (N E E L) E E) E E)) (N (N (N (N E E
  L) E (N L E E)) E (N (N E L E) E E)) E E) E) E E)) E (N (N (N E E (N (N E (N (N E E L) E E) E) E E)) E E) E E)) E E) E) E E)) E (N (N (N E (N (N E E (N (N (N (N E E (N (N (N E E L) E E) E E)) (N (N
  (N (N E E L) E E) E (N (N L L E) E E)) E E) (N (N (N (N E E L) E (N L E E)) (N (N E E L) E E) E) E E)) (N (N E E (N (N (N E E L) E E) E E)) E E) E) E E)) E E) E) E E) E E)) E E) E) E E))
def forbTrie26 : Trie3 := (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E E (N E (N (N E L E) (N E E L) E) E)) E) E)) E) E) (N E E (N E (N E (N E (N E
  E (N E (N E (N E (N E E L) (N E L E)) E) E)) E) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N E (N E E (N E (N E (N (N (N E (N E E L) E) (N E E (N E L E)) E) (N E E (N E (N E L E) E)) (N E (N E
  (N E E L) E) E)) E) E)) E) (N E E (N E (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E) E)) E) (N E E (N E (N (N E (N E (N E E (N E (N (N E (N (N (N E (N E E L) E) E E) (N E E (N E (N L L
  E) E)) (N E (N E (N E E L) E) E)) E) (N E (N E E (N E (N E (N E E L) E) E)) (N E (N (N E (N E E L) E) (N E (N E E L) (N E L E)) E) E)) E) E)) E) E) E E) E)) (N E (N (N E (N E (N E E (N E (N (N E (N E
  (N E E (N E (N (N E L E) (N E E L) E) E)) E) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N
  (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E L E) (N L E L) E) E)) E) (N E E (N E (N E (N E (N E E L) (N E L E)) E) E)) (N E (N E (N E E (N E (N E L E) E)) E) E)) E) E)) E) E E) E) E)) (N E
  (N (N E (N E (N E E (N E (N (N E (N E (N E E (N E (N (N E (N L E L) E) (N E (N E E L) (N E L E)) E) E)) E) E) (N E E (N E (N (N E (N E (N E E (N E L E)) E) E) (N E (N E E (N E (N E L E) E)) (N E (N E
  (N E E L) E) E)) E) E)) E) E)) E) E) (N (N E (N E E (N E (N E (N (N (N E (N E E (N E (N E (N E E L) E) E)) E) (N E E (N E (N (N E (N E E L) E) (N (N L E E) (N E E L) (N E L E)) E) E)) E) (N E E (N E
  (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) (N E (N E L E) E)) E) E)) (N E (N E (N E E (N E (N E (N E E L) E) E)) E) E)) E) E)) E) E E) E) E)) (N E (N (N E (N E (N E E (N E (N
  (N E (N E (N E E (N E (N (N E (N E (N E E L) E) E) (N E E (N E (N E L E) E)) E) E)) E) E) (N E E (N E (N E (N E (N E E (N E (N E (N E E L) E) E)) (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E)) E)
  E) (N (N E (N E E (N E (N E (N (N (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) (N E E (N E (N (N E (N E (N E E L) E) E) (N (N E (N E E L) E) (N E E (N E L E)) E) E) E)) E) (N E E (N E (N E (N E
  E (N E (N E (N E E L) E) E)) E) E)) (N E (N E (N E E (N E (N E (N E (N E E L) E) E) E)) E) E)) E) E)) E) E (N E (N E (N (N E (N E E (N E (N E (N (N E (N E E (N E (N E L E) E)) E) (N E E (N E (N (N E
  L E) (N E E L) E) E)) E) E) E)) E) E E) E) E)) E) E))
def checkAllPat : Bool :=
  let e := edgeStructs
  checkPatTrieMF2 e 16 patTrie16 && checkPatTrieMF2 e 17 patTrie17 && checkPatTrieMF2 e 18 patTrie18 && checkPatTrieMF2 e 19 patTrie19 && checkPatTrieMF2 e 20 patTrie20 && checkPatTrieMF2 e 21
    patTrie21 && checkPatTrieMF2 e 22 patTrie22 && checkPatTrieMF2 e 23 patTrie23 && checkPatTrieMF2 e 24 patTrie24 && checkPatTrieMF2 e 25 patTrie25 && checkPatTrieMF2 e 26 patTrie26
def checkAllP2F : Bool :=
  checkPatToForb patTrie16 forbTrie16 6 && checkPatToForb patTrie17 forbTrie17 7 && checkPatToForb patTrie18 forbTrie18 8 && checkPatToForb patTrie19 forbTrie19 9 && checkPatToForb patTrie20
    forbTrie20 10 && checkPatToForb patTrie21 forbTrie21 11 && checkPatToForb patTrie22 forbTrie22 12 && checkPatToForb patTrie23 forbTrie23 13 && checkPatToForb patTrie24 forbTrie24 14 && checkPatToForb
    patTrie25 forbTrie25 15 && checkPatToForb patTrie26 forbTrie26 16
def checkAllQ : Bool :=
  checkQTrieF 6 6 false forbTrie16 && checkQTrieF 7 7 false forbTrie17 && checkQTrieF 8 9 false forbTrie18 && checkQTrieF 9 11 false forbTrie19 && checkQTrieF 10 13 false forbTrie20 && checkQTrieF 11
    14 false forbTrie21 && checkQTrieF 12 16 false forbTrie22 && checkQTrieF 13 18 false forbTrie23 && checkQTrieF 14 20 false forbTrie24 && checkQTrieF 15 22 false forbTrie25 && checkQTrieF 16 24 false
    forbTrie26 && checkQTrieF 16 23 true forbTrie26
lemma excess_all_ok : checkExcessAllF = true := by decide +kernel
lemma pat_all_ok : checkAllPat = true := by decide +kernel
lemma p2f_all_ok : checkAllP2F = true := by decide +kernel
lemma q_all_ok : checkAllQ = true := by decide +kernel
open Stage2
lemma ok2Match_ok :
    ((List.range 60).all fun c0 => (List.range 60).all fun c2 =>
      ok2Fast c0 c2 == ok2 ((genColsStep 10 10 0 [] 0).getD c0 ([], 0)).1
                           ((genColsStep 10 10 0 [] 0).getD c2 ([], 0)).1) = true := by decide +kernel
lemma metaMatch_ok :
    ((List.range 60).all fun c =>
      let col := (genColsStep 10 10 0 [] 0).getD c ([], 0)
      let m := metaFast c
      (m.w == col.2) &&
      (m.mr == maxRow col.1) &&
      (m.h0 == decide (0 ∈ col.1)) &&
      (m.h1 == decide (1 ∈ col.1)) &&
      (m.h8 == decide (8 ∈ col.1)) &&
      (m.h9 == decide (9 ∈ col.1))) = true := by decide +kernel
lemma ok2Fast_eq {c0 c2 : Nat} (hc0 : c0 < 60) (hc2 : c2 < 60) :
    ok2Fast c0 c2 = ok2 ((genColsStep 10 10 0 [] 0)[c0]'(by rw [cols10_len]; exact hc0)).1
                        ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 := by
  have h := ok2Match_ok
  rw [List.all_eq_true] at h
  have h1 := List.all_eq_true.mp (h c0 (List.mem_range.mpr hc0)) c2 (List.mem_range.mpr hc2)
  rw [beq_iff_eq] at h1
  have hd0 : (genColsStep 10 10 0 [] 0).getD c0 ([], 0) =
      (genColsStep 10 10 0 [] 0)[c0]'(by rw [cols10_len]; exact hc0) := by
    simp [List.getD_eq_getElem?_getD, cols10_len, hc0]
  have hd2 : (genColsStep 10 10 0 [] 0).getD c2 ([], 0) =
      (genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2) := by
    simp [List.getD_eq_getElem?_getD, cols10_len, hc2]
  rw [← hd0, ← hd2]; exact h1
lemma metaFast_spec {c : Nat} (hc : c < 60) :
    let col := (genColsStep 10 10 0 [] 0)[c]'(by rw [cols10_len]; exact hc)
    let m := metaFast c
    m.w = col.2 ∧ m.mr = maxRow col.1 ∧
    m.h0 = decide (0 ∈ col.1) ∧ m.h1 = decide (1 ∈ col.1) ∧
    m.h8 = decide (8 ∈ col.1) ∧ m.h9 = decide (9 ∈ col.1) := by
  have h := metaMatch_ok
  rw [List.all_eq_true] at h
  have h1 := h c (List.mem_range.mpr hc)
  have hd : (genColsStep 10 10 0 [] 0).getD c ([], 0) =
      (genColsStep 10 10 0 [] 0)[c]'(by rw [cols10_len]; exact hc) := by
    simp [List.getD_eq_getElem?_getD, cols10_len, hc]
  rw [hd] at h1
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact ⟨h1.1.1.1.1.1, h1.1.1.1.1.2, h1.1.1.1.2, h1.1.1.2, h1.1.2, h1.2⟩
lemma r89Fast_eq {c : Nat} (hc : c < 60) :
    r89Fast c = r89 ((genColsStep 10 10 0 [] 0)[c]'(by rw [cols10_len]; exact hc)).1 := by
  obtain ⟨_, _, _, _, h8, h9⟩ := metaFast_spec hc
  simp only [r89Fast, r89, h8, h9, decide_eq_true_eq]
lemma adjVec10_mem {c1 c2 : Nat} (hc1 : c1 < 60) (hc2 : c2 < 60)
    (hadj : okAdj ((genColsStep 10 10 0 [] 0)[c1]'(by rw [cols10_len]; exact hc1)).1
                  ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 = true) :
    c1 ∈ Vec64.get adjVec10 (c2 / 8) (c2 % 8) := by
  have hm := adjMatch_ok
  simp only [checkAdjMatch, List.all_eq_true, beq_iff_eq] at hm
  have h1 := hm c2 (List.mem_range.mpr hc2)
  dsimp only [adjVec10]
  rw [vec64_get_table [] adjList10 (by rw [adjList10_len]; omega) c2 (by rw [adjList10_len]; exact hc2), h1]
  rw [List.mem_filterMap]
  let cols := genColsStep 10 10 0 [] 0
  refine ⟨(cols[c1]'(by rw [cols10_len]; exact hc1), c1), ?_, ?_⟩
  · rw [List.mem_iff_getElem]
    exact ⟨c1, by simp [cols10_len, hc1], by simp [cols]⟩
  · have hd2 : cols.getD c2 ([], 0) = cols[c2]'(by rw [cols10_len]; exact hc2) := by
      simp [List.getD_eq_getElem?_getD, cols, cols10_len, hc2]
    rw [hd2, hadj]; rfl
lemma mem_foldl_prepend {α β : Type} (xs : List α) (g : α → β) (init : List β) :
    (∀ y ∈ init, y ∈ xs.foldl (fun acc x => g x :: acc) init) ∧
    (∀ x ∈ xs, g x ∈ xs.foldl (fun acc x => g x :: acc) init) := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have ih' := ih (g a :: init)
    refine ⟨fun y hy => ih'.1 y (List.mem_cons_of_mem _ hy), ?_⟩
    rintro x (rfl | hx)
    · exact ih'.1 _ List.mem_cons_self
    · exact ih'.2 x hx
lemma mem_edgeStructs {c1 c2 : Nat} (hc1 : c1 < 60) (hc2 : c2 < 60)
    (hadj : okAdj ((genColsStep 10 10 0 [] 0)[c1]'(by rw [cols10_len]; exact hc1)).1
                  ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 = true) :
    (c1, c2, 88 + (metaFast c1).w + (metaFast c2).w,
      (getVStruct c1 c2).1, (getVStruct c1 c2).2, getUStruct c2 c1) ∈ edgeStructs := by
  have hc1_mem := adjVec10_mem hc1 hc2 hadj
  have hfold : ∀ (cs : List Nat) (init : List (Nat × Nat × Nat × V25 × V26 × U20)),
      (∀ z ∈ init, z ∈ cs.foldl (fun acc d2 =>
        let w2 := (metaFast d2).w
        (Vec64.get adjVec10 (d2 / 8) (d2 % 8)).foldl (fun acc2 d1 =>
          let w12 := 88 + (metaFast d1).w + w2
          let (r25, r26) := getVStruct d1 d2
          let ru := getUStruct d2 d1
          (d1, d2, w12, r25, r26, ru) :: acc2) acc) init) ∧
      (∀ d2 ∈ cs, ∀ d1 ∈ Vec64.get adjVec10 (d2 / 8) (d2 % 8),
        (d1, d2, 88 + (metaFast d1).w + (metaFast d2).w,
          (getVStruct d1 d2).1, (getVStruct d1 d2).2, getUStruct d2 d1) ∈
        cs.foldl (fun acc d2 =>
          let w2 := (metaFast d2).w
          (Vec64.get adjVec10 (d2 / 8) (d2 % 8)).foldl (fun acc2 d1 =>
            let w12 := 88 + (metaFast d1).w + w2
            let (r25, r26) := getVStruct d1 d2
            let ru := getUStruct d2 d1
            (d1, d2, w12, r25, r26, ru) :: acc2) acc) init) := by
    intro cs
    induction cs with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      have inner := mem_foldl_prepend (Vec64.get adjVec10 (a / 8) (a % 8))
        (fun d1 => (d1, a, 88 + (metaFast d1).w + (metaFast a).w,
          (getVStruct d1 a).1, (getVStruct d1 a).2, getUStruct a d1)) init
      have outer := ih ((Vec64.get adjVec10 (a / 8) (a % 8)).foldl (fun acc2 d1 =>
        let w12 := 88 + (metaFast d1).w + (metaFast a).w
        let (r25, r26) := getVStruct d1 a
        let ru := getUStruct a d1
        (d1, a, w12, r25, r26, ru) :: acc2) init)
      refine ⟨fun z hz => outer.1 z (inner.1 z hz), ?_⟩
      rintro d2 (rfl | hd2) d1 hd1
      · exact outer.1 _ (inner.2 d1 hd1)
      · exact outer.2 d2 hd2 d1 hd1
  exact (hfold (List.range 60) []).2 c2 (List.mem_range.mpr hc2) c1 hc1_mem
lemma dp_walk_v26 {m : ℕ} (hm : m ≤ 26) {P : Finset (ℕ × ℕ)} (hP : PackingPairs P)
    (hmP : P ⊆ PT m) :
    let cols := genColsStep 10 10 0 [] 0
    ∃ idx : ℕ → Fin cols.length,
      idx 0 = idx 1 ∧
      (cols[(idx 0).1]).1 = [] ∧
      (∀ j, (cols[(idx (j + 2)).1]).1.toFinset = colAt 10 P j ∧
            (cols[(idx (j + 2)).1]).2 = (colAt 10 P j).card) ∧
      (∀ k, okAdj (cols[(idx k).1]).1 (cols[(idx (k + 1)).1]).1 = true) ∧
      (∀ k, ok2 (cols[(idx k).1]).1 (cols[(idx (k + 2)).1]).1 = true) ∧
      (∀ y, 10 ≤ y → y ≤ m →
        getV y (idx y).1 (idx (y + 1)).1 > 0 ∧
        60 + sliceCount 10 P 0 y ≤ getV y (idx y).1 (idx (y + 1)).1 + 2 * y) := by
  let cols := genColsStep 10 10 0 [] 0
  have hc := cols_complete_10
  obtain ⟨hl0, hc0, _, hcols64⟩ := cols_head_zero hc
  have hw := dp_walk_seq V25.zero 10 hc chkV25 tableV25 v25_fused_ok
    V25.get 2 23 true chkV25_step 60 (fun _ => ⟨by omega, v25_init_ok⟩)
    P hP 0 (min m 23) (Nat.min_le_right m 23)
    (fun _ j hj x hx => by
      rw [mem_colAt] at hx
      have := mem_PT.mp (hmP hx.1)
      omega)
    (fun k hk => by omega)
  rcases hw with ⟨idx, h01, h0nil, hcol, hadj, hok2, hwalk⟩
  refine ⟨idx, h01, h0nil, (fun j => by simpa [Nat.zero_add] using hcol j), hadj, hok2, ?_⟩
  have hid_lt : ∀ k, (idx k).1 < 60 := fun k => by rw [← cols10_len]; exact (idx k).2
  have h25_eq : ∀ k ≤ min m 23,
      getV k (idx k).1 (idx (k + 1)).1 =
      (getEntry V25.zero ((genColsStep 10 10 0 [] 0)[(idx (k + 1)).1]).1 (genColsStep 10 10 0 [] 0)
        (tableV25.getD (idx (k + 1)).1 []) (idx k).1).get k := by
    intro k hk
    rw [getV_eq k (idx k).1 (idx (k + 1)).1 (hid_lt (k + 1)), if_pos (by omega)]
  have h26_step_all : ∀ k, 23 ≤ k → k < m →
      getV k (idx k).1 (idx (k + 1)).1 > 0 →
      60 + sliceCount 10 P 0 k ≤ getV k (idx k).1 (idx (k + 1)).1 + 2 * k →
      getV (k + 1) (idx (k + 1)).1 (idx (k + 2)).1 > 0 ∧
      60 + sliceCount 10 P 0 (k + 1) ≤ getV (k + 1) (idx (k + 1)).1 (idx (k + 2)).1 + 2 * (k + 1) := by
    intro k hk23 hkm hpos_k hle_k
    obtain ⟨_, hspec⟩ := checkFused_spec V26.zero 10 chkV26 tableV26 hcols64 v26_fused_ok
    change ∀ c1 c2 c3 (hc1 : c1 < cols.length) (hc2 : c2 < cols.length) (hc3 : c3 < cols.length),
      okAdj cols[c1].1 cols[c2].1 = true → okAdj cols[c2].1 cols[c3].1 = true →
      ok2 cols[c1].1 cols[c3].1 = true →
      chkV26 cols[c3].2 (maxRow cols[c3].1)
        (getEntry V26.zero cols[c2].1 cols (tableV26.getD c2 []) c1)
        (getEntry V26.zero cols[c3].1 cols (tableV26.getD c3 []) c2) = true at hspec
    have hchk := hspec (idx k).1 (idx (k + 1)).1 (idx (k + 2)).1
      (idx k).2 (idx (k + 1)).2 (idx (k + 2)).2 (hadj k) (hadj (k + 1)) (hok2 k)
    have hpos_v26 : (getEntry V26.zero (cols[(idx (k + 1)).1]).1 cols (tableV26.getD (idx (k + 1)).1 []) (idx k).1).get (k - 23) > 0 := by
      by_cases hk23_eq : k = 23
      · subst hk23_eq
        have hanc := getEntry_v26_anchor (idx 23).1 (idx 24).1 (hid_lt 23) (hid_lt 24)
        have hv23 : getV 23 (idx 23).1 (idx 24).1 =
            (getEntry V25.zero (cols[(idx 24).1]).1 cols (tableV25.getD (idx 24).1 []) (idx 23).1).v23 := by
          rw [getV_eq 23 (idx 23).1 (idx 24).1 (hid_lt 24), if_pos le_rfl]; rfl
        have hv26_0 : (getEntry V26.zero (cols[(idx 24).1]).1 cols (tableV26.getD (idx 24).1 []) (idx 23).1).get 0 =
            (getEntry V26.zero (cols[(idx 24).1]).1 cols (tableV26.getD (idx 24).1 []) (idx 23).1).v23 := rfl
        rw [Nat.sub_self, hv26_0, hanc, ← hv23]; exact hpos_k
      · rw [getV_eq k (idx k).1 (idx (k + 1)).1 (hid_lt (k + 1)), if_neg (by omega)] at hpos_k
        exact hpos_k
    have hstep := chkV26_step _ _ _ _ hchk (k - 23) (by omega) hpos_v26
    have hw : (cols[(idx (k + 2)).1]).2 = (colAt 10 P k).card := by simpa [Nat.zero_add] using (hcol k).2
    have hsc := sliceCount_succ 10 P 0 k
    rw [Nat.zero_add] at hsc
    have hprev_eq : getV k (idx k).1 (idx (k + 1)).1 =
        (getEntry V26.zero (cols[(idx (k + 1)).1]).1 cols (tableV26.getD (idx (k + 1)).1 []) (idx k).1).get (k - 23) := by
      by_cases hk23_eq : k = 23
      · subst hk23_eq
        have hanc := getEntry_v26_anchor (idx 23).1 (idx 24).1 (hid_lt 23) (hid_lt 24)
        rw [getV_eq 23 (idx 23).1 (idx 24).1 (hid_lt 24), if_pos le_rfl]
        change (getEntry V25.zero _ _ _ _).v23 = (getEntry V26.zero _ _ _ _).v23
        exact hanc.symm
      · rw [getV_eq k (idx k).1 (idx (k + 1)).1 (hid_lt (k + 1)), if_neg (by omega)]
    have hnext_eq : getV (k + 1) (idx (k + 1)).1 (idx (k + 2)).1 =
        (getEntry V26.zero (cols[(idx (k + 2)).1]).1 cols (tableV26.getD (idx (k + 2)).1 []) (idx (k + 1)).1).get (k - 23 + 1) := by
      rw [getV_eq (k + 1) (idx (k + 1)).1 (idx (k + 2)).1 (hid_lt (k + 2)), if_neg (by omega)]
      have : k + 1 - 23 = k - 23 + 1 := by omega
      rw [this]
    rw [← hprev_eq, ← hnext_eq, hw] at hstep
    omega
  intro y hy10 hym
  by_cases hy23 : y ≤ 23
  · have hk := hwalk y (by omega)
    dsimp only at hk
    rw [← h25_eq y (by omega)] at hk
    exact ⟨hk.1, by simpa [Nat.zero_add] using hk.2⟩
  · have h23 := hwalk (min m 23) le_rfl
    have hmin23 : min m 23 = 23 := by omega
    rw [hmin23] at h23
    dsimp only at h23
    rw [← h25_eq 23 (by omega)] at h23
    have hy_cases : y = 24 ∨ y = 25 ∨ y = 26 := by omega
    have h24 := h26_step_all 23 le_rfl (by omega) h23.1 h23.2
    rcases hy_cases with rfl | rfl | rfl
    · exact h24
    · exact h26_step_all 24 (by omega) (by omega) h24.1 h24.2
    · have h25 := h26_step_all 24 (by omega) (by omega) h24.1 h24.2
      exact h26_step_all 25 (by omega) (by omega) h25.1 h25.2
def revP (L : ℕ) (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (P.filter (fun p => p.1 < 10 ∧ p.2 < L)).image (fun p => (p.1, L - 1 - p.2))
lemma packingPairs_revP {L : ℕ} {P : Finset (ℕ × ℕ)} (hP : PackingPairs P) :
    PackingPairs (revP L P) := by
  intro a ha b hb hab
  rcases Finset.mem_image.mp ha with ⟨pa, hpa, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
  simp only [Finset.mem_filter] at hpa hpb
  have hne : pa ≠ pb := fun h0 => hab (by rw [h0])
  have hd := hP pa hpa.1 pb hpb.1 hne
  simp only [dist1] at hd ⊢; omega
lemma colAt_revP {L : ℕ} {P : Finset (ℕ × ℕ)} {j : ℕ} (hj : j < L) :
    colAt 10 (revP L P) j = colAt 10 P (L - 1 - j) := by
  ext x
  simp only [mem_colAt, revP, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨⟨a, b, ⟨hp, ha, hb⟩, heq⟩, hx⟩
    simp only [Prod.ext_iff] at heq
    have : a = x := heq.1
    have : b = L - 1 - j := by omega
    subst a; subst b; exact ⟨hp, hx⟩
  · rintro ⟨hp, hx⟩
    exact ⟨⟨x, L - 1 - j, ⟨hp, hx, by omega⟩, Prod.ext rfl (by omega)⟩, hx⟩
lemma sliceCount_revP_sum (L y : ℕ) (P : Finset (ℕ × ℕ)) (hy2 : 2 ≤ y) (hyL : y ≤ L) :
    sliceCount 10 P 0 y + sliceCount 10 (revP L P) 0 (L - y + 2) =
      sliceCount 10 P 0 L + (colAt 10 P (y - 2)).card + (colAt 10 P (y - 1)).card := by
  have hrev_sum : ∀ k ≤ L - y + 2,
      sliceCount 10 (revP L P) 0 k = sliceCount 10 P (L - k) k := by
    intro k hk
    induction k with
    | zero => simp [sliceCount_zero]
    | succ k' ih =>
      rw [sliceCount_succ, Nat.zero_add, ih (by omega), colAt_revP (by omega)]
      have hs := sliceCount_split 10 P (L - (k' + 1)) 1 (k' + 1) (by omega)
      have h1 : sliceCount 10 P (L - (k' + 1)) 1 = (colAt 10 P (L - 1 - k')).card := by
        have h0 := sliceCount_succ 10 P (L - (k' + 1)) 0
        have heq_sub : L - (k' + 1) + 0 = L - 1 - k' := by omega
        simp only [sliceCount_zero, Nat.zero_add, heq_sub] at h0
        exact h0
      have hsub : k' + 1 - 1 = k' := by omega
      rw [h1, hsub, show L - (k' + 1) + 1 = L - k' from by omega] at hs
      omega
  rw [hrev_sum (L - y + 2) le_rfl, show L - (L - y + 2) = y - 2 from by omega]
  have hL := sliceCount_split 10 P 0 (y - 2) L (by omega)
  have hy_sp := sliceCount_split 10 P 0 (y - 2) y (by omega)
  have hy_two : sliceCount 10 P (y - 2) 2 = (colAt 10 P (y - 2)).card + (colAt 10 P (y - 1)).card := by
    have hs1 := sliceCount_succ 10 P (y - 2) 1
    have hs0 := sliceCount_succ 10 P (y - 2) 0
    simp only [sliceCount_zero, Nat.zero_add, Nat.add_zero] at hs0
    rw [hs0, show y - 2 + 1 = y - 1 from by omega, show (1 : ℕ) + 1 = 2 from rfl] at hs1
    exact hs1
  rw [Nat.zero_add, show y - (y - 2) = 2 from by omega, hy_two] at hy_sp
  rw [Nat.zero_add, show L - (y - 2) = L - y + 2 from by omega] at hL
  omega
lemma dp_walk_u20_rev {L : ℕ} (hL18 : L ≤ 18) (hL2 : 2 ≤ L) {P : Finset (ℕ × ℕ)}
    (hP : PackingPairs P)
    (idx : ℕ → Fin (genColsStep 10 10 0 [] 0).length)
    (hcol : ∀ j, ((genColsStep 10 10 0 [] 0)[(idx (j + 2)).1]).1.toFinset = colAt 10 P j) :
    ∀ y, 2 ≤ y → y ≤ L →
      let q := L - y + 2
      getU q (idx (y + 1)).1 (idx y).1 > 0 ∧
      40 + sliceCount 10 (revP L P) 0 q ≤ getU q (idx (y + 1)).1 (idx y).1 + 2 * q := by
  have hc := cols_complete_10
  have hw := dp_walk_seq U20.zero 10 hc chkU20 tableU20 u20_fused_ok
    U20.get 2 18 false chkU20_step 40 (fun _ => ⟨by omega, u20_init_ok⟩)
    (revP L P) (packingPairs_revP hP) 0 L hL18 (fun h => by cases h)
    (fun k hk => by omega)
  rcases hw with ⟨idx_r, _, _, hcol_r, _, _, hwalk_r⟩
  intro y hy2 hyL
  let q := L - y + 2
  have hq : q ≤ L := by dsimp [q]; omega
  have hr := hwalk_r q hq
  dsimp only at hr
  have heq1 : idx_r q = idx (y + 1) := by
    apply cols10_unique
    have h1 := (hcol_r (L - y)).1
    have h2 := hcol (y - 1)
    rw [Nat.zero_add, colAt_revP (by omega), show L - 1 - (L - y) = y - 1 from by omega] at h1
    have hcongr_r : idx_r (L - y + 2) = idx_r q := rfl
    have hcongr_i : idx (y - 1 + 2) = idx (y + 1) := congrArg idx (by omega)
    have ha1 : ((genColsStep 10 10 0 [] 0)[(idx_r (L - y + 2)).1]).1.toFinset =
        ((genColsStep 10 10 0 [] 0)[(idx_r q).1]).1.toFinset :=
      congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset) hcongr_r
    have ha2 : ((genColsStep 10 10 0 [] 0)[(idx (y - 1 + 2)).1]).1.toFinset =
        ((genColsStep 10 10 0 [] 0)[(idx (y + 1)).1]).1.toFinset :=
      congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset) hcongr_i
    exact ha1.symm.trans (h1.trans (h2.symm.trans ha2))
  have heq2 : idx_r (q + 1) = idx y := by
    apply cols10_unique
    have h1 := (hcol_r (L - y + 1)).1
    have h2 := hcol (y - 2)
    rw [Nat.zero_add, colAt_revP (by omega), show L - 1 - (L - y + 1) = y - 2 from by omega] at h1
    have hq_eq : L - y + 1 + 2 = q + 1 := by dsimp [q]; try omega
    have hcongr_r : idx_r (L - y + 1 + 2) = idx_r (q + 1) := congrArg idx_r hq_eq
    have hcongr_i : idx (y - 2 + 2) = idx y := congrArg idx (by omega)
    have ha1 : ((genColsStep 10 10 0 [] 0)[(idx_r (L - y + 1 + 2)).1]).1.toFinset =
        ((genColsStep 10 10 0 [] 0)[(idx_r (q + 1)).1]).1.toFinset :=
      congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset) hcongr_r
    have ha2 : ((genColsStep 10 10 0 [] 0)[(idx (y - 2 + 2)).1]).1.toFinset =
        ((genColsStep 10 10 0 [] 0)[(idx y).1]).1.toFinset :=
      congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset) hcongr_i
    exact ha1.symm.trans (h1.trans (h2.symm.trans ha2))
  have hlt_y : (idx y).1 < 60 := by rw [← cols10_len]; exact (idx y).2
  let F : Fin (genColsStep 10 10 0 [] 0).length → Fin (genColsStep 10 10 0 [] 0).length → Prop :=
    fun a b => (getEntry U20.zero ((genColsStep 10 10 0 [] 0)[a.1]).1 (genColsStep 10 10 0 [] 0)
        (tableU20.getD a.1 []) b.1).get q > 0 ∧
      40 + sliceCount 10 (revP L P) 0 q ≤
        (getEntry U20.zero ((genColsStep 10 10 0 [] 0)[a.1]).1 (genColsStep 10 10 0 [] 0)
          (tableU20.getD a.1 []) b.1).get q + 2 * q
  have hr' : F (idx y) (idx (y + 1)) := by
    have hF : F (idx_r (q + 1)) (idx_r q) := hr
    rw [heq2, heq1] at hF
    exact hF
  dsimp only [F] at hr'
  rw [← getU_eq q (idx (y + 1)).1 (idx y).1 hlt_y] at hr'
  exact ⟨hr'.1, by simpa [Nat.zero_add] using hr'.2⟩
lemma dp_walk_u20_rev_tail {m : ℕ} (hm10 : 10 ≤ m) (hm26 : m ≤ 26) {P : Finset (ℕ × ℕ)}
    (hP : PackingPairs P)
    (idx : ℕ → Fin (genColsStep 10 10 0 [] 0).length)
    (hcol : ∀ j, ((genColsStep 10 10 0 [] 0)[(idx (j + 2)).1]).1.toFinset = colAt 10 P j) :
    ∀ y, 10 ≤ y → y ≤ m →
      let q := m - y + 2
      getU q (idx (y + 1)).1 (idx y).1 > 0 ∧
      40 + sliceCount 10 (revP m P) 0 q ≤ getU q (idx (y + 1)).1 (idx y).1 + 2 * q := by
  have hc := cols_complete_10
  have hw := dp_walk_seq U20.zero 10 hc chkU20 tableU20 u20_fused_ok
    U20.get 2 18 false chkU20_step 40 (fun _ => ⟨by omega, u20_init_ok⟩)
    (revP m P) (packingPairs_revP hP) 0 (m - 8) (by omega) (fun h => by cases h)
    (fun k hk => by omega)
  rcases hw with ⟨idx_r, _, _, hcol_r, _, _, hwalk_r⟩
  intro y hy10 hym
  let q := m - y + 2
  have hq : q ≤ m - 8 := by dsimp [q]; omega
  have hr := hwalk_r q hq
  dsimp only at hr
  have heq1 : idx_r q = idx (y + 1) := by
    apply cols10_unique
    have h1 := (hcol_r (m - y)).1
    have h2 := hcol (y - 1)
    rw [Nat.zero_add, colAt_revP (by omega), show m - 1 - (m - y) = y - 1 from by omega] at h1
    have hcongr_r : idx_r (m - y + 2) = idx_r q := rfl
    have hcongr_i : idx (y - 1 + 2) = idx (y + 1) := congrArg idx (by omega)
    have ha1 : ((genColsStep 10 10 0 [] 0)[(idx_r (m - y + 2)).1]).1.toFinset =
        ((genColsStep 10 10 0 [] 0)[(idx_r q).1]).1.toFinset :=
      congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset) hcongr_r
    have ha2 : ((genColsStep 10 10 0 [] 0)[(idx (y - 1 + 2)).1]).1.toFinset =
        ((genColsStep 10 10 0 [] 0)[(idx (y + 1)).1]).1.toFinset :=
      congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset) hcongr_i
    exact ha1.symm.trans (h1.trans (h2.symm.trans ha2))
  have heq2 : idx_r (q + 1) = idx y := by
    apply cols10_unique
    have h1 := (hcol_r (m - y + 1)).1
    have h2 := hcol (y - 2)
    rw [Nat.zero_add, colAt_revP (by omega), show m - 1 - (m - y + 1) = y - 2 from by omega] at h1
    have hq_eq : m - y + 1 + 2 = q + 1 := by dsimp [q]; try omega
    have hcongr_r : idx_r (m - y + 1 + 2) = idx_r (q + 1) := congrArg idx_r hq_eq
    have hcongr_i : idx (y - 2 + 2) = idx y := congrArg idx (by omega)
    have ha1 : ((genColsStep 10 10 0 [] 0)[(idx_r (m - y + 1 + 2)).1]).1.toFinset =
        ((genColsStep 10 10 0 [] 0)[(idx_r (q + 1)).1]).1.toFinset :=
      congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset) hcongr_r
    have ha2 : ((genColsStep 10 10 0 [] 0)[(idx (y - 2 + 2)).1]).1.toFinset =
        ((genColsStep 10 10 0 [] 0)[(idx y).1]).1.toFinset :=
      congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset) hcongr_i
    exact ha1.symm.trans (h1.trans (h2.symm.trans ha2))
  have hlt_y : (idx y).1 < 60 := by rw [← cols10_len]; exact (idx y).2
  let F : Fin (genColsStep 10 10 0 [] 0).length → Fin (genColsStep 10 10 0 [] 0).length → Prop :=
    fun a b => (getEntry U20.zero ((genColsStep 10 10 0 [] 0)[a.1]).1 (genColsStep 10 10 0 [] 0)
        (tableU20.getD a.1 []) b.1).get q > 0 ∧
      40 + sliceCount 10 (revP m P) 0 q ≤
        (getEntry U20.zero ((genColsStep 10 10 0 [] 0)[a.1]).1 (genColsStep 10 10 0 [] 0)
          (tableU20.getD a.1 []) b.1).get q + 2 * q
  have hr' : F (idx y) (idx (y + 1)) := by
    have hF : F (idx_r (q + 1)) (idx_r q) := hr
    rw [heq2, heq1] at hF
    exact hF
  dsimp only [F] at hr'
  rw [← getU_eq q (idx (y + 1)).1 (idx y).1 hlt_y] at hr'
  exact ⟨hr'.1, by simpa [Nat.zero_add] using hr'.2⟩
lemma excess_pair_le {m y c1 c2 : Nat} (hm16 : 16 ≤ m) (hm26 : m ≤ 26)
    (hy10 : 10 ≤ y) (hym : y ≤ m) (hc1 : c1 < 60) (hc2 : c2 < 60)
    (hadj : okAdj ((genColsStep 10 10 0 [] 0)[c1]'(by rw [cols10_len]; exact hc1)).1
                  ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 = true)
    (hv : getV y c1 c2 > 0) (hu : getU (m - y + 2) c2 c1 > 0) :
    getV y c1 c2 + getU (m - y + 2) c2 c1 ≤
      88 + ((genColsStep 10 10 0 [] 0)[c1]'(by rw [cols10_len]; exact hc1)).2 +
           ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).2 := by
  have hexc := excess_all_ok
  simp only [checkExcessAllF, List.all_eq_true] at hexc
  have hmem := mem_edgeStructs hc1 hc2 hadj
  have hp := hexc _ hmem
  simp only [pairExcessOk, List.all_eq_true] at hp
  have hy_mem : y ∈ List.range' 10 17 := List.mem_range'.mpr ⟨y - 10, by omega, by omega⟩
  have hpy := hp y hy_mem
  have hv_def : (if y ≤ 23 then (getVStruct c1 c2).1.get y else (getVStruct c1 c2).2.get (y - 23)) =
      getV y c1 c2 := by simp [getV, getVStruct]
  rw [hv_def] at hpy
  have hv0 : (getV y c1 c2 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  simp only [hv0, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at hpy
  let u_idx := m - y + 2
  have hu_mem : u_idx ∈ List.range' 2 17 := List.mem_range'.mpr ⟨u_idx - 2, by omega, by omega⟩
  have hpu := hpy u_idx hu_mem
  have hm_eq : y + u_idx - 2 = m := by dsimp [u_idx]; omega
  have hcond : (decide (m < 16) || decide (m > 26)) = false := by
    have h1 : decide (m < 16) = false := decide_eq_false (by omega)
    have h2 : decide (m > 26) = false := decide_eq_false (by omega)
    simp [h1, h2]
  have hu_def : (getUStruct c2 c1).get u_idx = getU u_idx c2 c1 := rfl
  have hu0 : (getU u_idx c2 c1 == 0) = false := by
    rw [beq_eq_false_iff_ne]; dsimp [u_idx]; omega
  rw [hm_eq, hcond, hu_def] at hpu
  have hu0' : (getU u_idx c2 c1 == 0) = false := hu0
  rw [hu0'] at hpu
  simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hpu
  have hw1 := (metaFast_spec hc1).1
  have hw2 := (metaFast_spec hc2).1
  dsimp only [u_idx] at hpu
  simp only [getV, getU] at *
  simp only [getVStruct, getUStruct] at *
  omega
lemma lt10_le_2m_sub_8 {m : ℕ} (hm16 : 16 ≤ m) (hm26 : m ≤ 26)
    {P : Finset (ℕ × ℕ)} (hP : PackingPairs P) (hmP : P ⊆ PT m) :
    sliceCount 10 P 0 m ≤ 2 * m - 8 := by
  obtain ⟨idx, _, _, hcol, hadj, _, hv⟩ := dp_walk_v26 hm26 hP hmP
  have hu := dp_walk_u20_rev_tail (by omega) hm26 hP idx (fun j => (hcol j).1)
  have h10 := hv 10 (le_rfl) (by omega)
  have hu10 := hu 10 (le_rfl) (by omega)
  rw [show (10 + 1 : ℕ) = 11 from rfl] at h10 hu10
  have hid10 : (idx 10).1 < 60 := by rw [← cols10_len]; exact (idx 10).2
  have hid11 : (idx 11).1 < 60 := by rw [← cols10_len]; exact (idx 11).2
  have hex := excess_pair_le hm16 hm26 (le_rfl) (by omega) hid10 hid11 (hadj 10) h10.1 hu10.1
  have hrev := sliceCount_revP_sum m 10 P (by omega) (by omega)
  rw [show (10 - 2 : ℕ) = 8 from rfl, show (10 - 1 : ℕ) = 9 from rfl] at hrev
  have hw8 : ((genColsStep 10 10 0 [] 0)[(idx 10).1]).2 = (colAt 10 P 8).card := (hcol 8).2
  have hw9 : ((genColsStep 10 10 0 [] 0)[(idx 11).1]).2 = (colAt 10 P 9).card := (hcol 9).2
  omega
def patList (P : Finset (ℕ × ℕ)) (j : ℕ) : ℕ → List ℕ
  | 0 => []
  | len + 1 => (if 9 ∈ colAt 10 P j then 2 else if 8 ∈ colAt 10 P j then 1 else 0) :: patList P (j + 1) len
lemma r89_colAt_eq {P : Finset (ℕ × ℕ)} {c : ℕ} (hc : c < 60) {j : ℕ}
    (heq : ((genColsStep 10 10 0 [] 0)[c]'(by rw [cols10_len]; exact hc)).1.toFinset = colAt 10 P j) :
    r89Fast c = if 9 ∈ colAt 10 P j then 2 else if 8 ∈ colAt 10 P j then 1 else 0 := by
  rw [r89Fast_eq hc, r89]
  simp only [← heq, List.mem_toFinset]
lemma pushPairB_mem (b : Nat) (p : Nat × Nat × Nat)
    (acc : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :
    (b = 0 → p ∈ (pushPairB b p acc).1) ∧
    (b = 1 → p ∈ (pushPairB b p acc).2.1) ∧
    (b ≠ 0 → b ≠ 1 → p ∈ (pushPairB b p acc).2.2) ∧
    (∀ q, q ∈ acc.1 → q ∈ (pushPairB b p acc).1) ∧
    (∀ q, q ∈ acc.2.1 → q ∈ (pushPairB b p acc).2.1) ∧
    (∀ q, q ∈ acc.2.2 → q ∈ (pushPairB b p acc).2.2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · cases b with
    | zero => dsimp only [pushPairB]; split_ifs <;> simp_all
    | succ b' =>
      cases b' with
      | zero => dsimp only [pushPairB]; split_ifs <;> simp_all
      | succ b'' => dsimp only [pushPairB]; split_ifs <;> simp_all
lemma foldl_pushPairB_mono {α : Type} (xs : List α) (f : α → Option (Nat × (Nat × Nat × Nat)))
    (init : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)) :
    let res := xs.foldl (fun acc x => match f x with | none => acc | some (b, p) => pushPairB b p acc) init
    (∀ q, q ∈ init.1 → q ∈ res.1) ∧
    (∀ q, q ∈ init.2.1 → q ∈ res.2.1) ∧
    (∀ q, q ∈ init.2.2 → q ∈ res.2.2) ∧
    (∀ x ∈ xs, ∀ b p, f x = some (b, p) →
      (b = 0 → p ∈ res.1) ∧ (b = 1 → p ∈ res.2.1) ∧ (b ≠ 0 → b ≠ 1 → p ∈ res.2.2)) := by
  induction xs generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, List.mem_cons]
    cases hfa : f a with
    | none =>
      have ih' := ih init
      refine ⟨ih'.1, ih'.2.1, ih'.2.2.1, ?_⟩
      rintro x (rfl | hx) b p hfx
      · rw [hfa] at hfx; cases hfx
      · exact ih'.2.2.2 x hx b p hfx
    | some bp =>
      rcases bp with ⟨ba, pa⟩
      have hp := pushPairB_mem ba pa init
      have ih' := ih (pushPairB ba pa init)
      refine ⟨fun q hq => ih'.1 q (hp.2.2.2.1 q hq),
              fun q hq => ih'.2.1 q (hp.2.2.2.2.1 q hq),
              fun q hq => ih'.2.2.1 q (hp.2.2.2.2.2 q hq), ?_⟩
      rintro x (rfl | hx) b p hfx
      · rw [hfa] at hfx; cases hfx
        exact ⟨fun h0 => ih'.1 _ (hp.1 h0),
               fun h1 => ih'.2.1 _ (hp.2.1 h1),
               fun h0 h1 => ih'.2.2.1 _ (hp.2.2.1 h0 h1)⟩
      · exact ih'.2.2.2 x hx b p hfx
lemma mem_reachEdgesM {m y c1 c2 : Nat} (_hm16 : 16 ≤ m) (_hm26 : m ≤ 26)
    (_hy10 : 10 ≤ y) (_hym : y ≤ m) (hc1 : c1 < 60) (hc2 : c2 < 60)
    (hadj : okAdj ((genColsStep 10 10 0 [] 0)[c1]'(by rw [cols10_len]; exact hc1)).1
                  ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 = true)
    (hv : getV y c1 c2 > 0) (hu : getU (m - y + 2) c2 c1 > 0)
    (heq : getV y c1 c2 + getU (m - y + 2) c2 c1 =
      88 + ((genColsStep 10 10 0 [] 0)[c1]'(by rw [cols10_len]; exact hc1)).2 +
           ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).2) :
    (c1, c2, getV y c1 c2) ∈ reachEdgesM edgeStructs m y := by
  have hm_edge := mem_edgeStructs hc1 hc2 hadj
  let step : List (Nat × Nat × Nat) → (Nat × Nat × Nat × V25 × V26 × U20) → List (Nat × Nat × Nat) :=
    fun acc (d1, d2, w12, r25, r26, ru) =>
      let v := if y ≤ 23 then r25.get y else r26.get (y - 23)
      let u := ru.get (m - y + 2)
      if v > 0 && u > 0 && v + u == w12 then (d1, d2, v) :: acc else acc
  have hfold : ∀ (es : List (Nat × Nat × Nat × V25 × V26 × U20)) (init : List (Nat × Nat × Nat)),
      (∀ z ∈ init, z ∈ es.foldl step init) ∧
      (∀ e ∈ es,
        let v := if y ≤ 23 then e.2.2.2.1.get y else e.2.2.2.2.1.get (y - 23)
        let u := e.2.2.2.2.2.get (m - y + 2)
        v > 0 → u > 0 → v + u = e.2.2.1 →
        (e.1, e.2.1, v) ∈ es.foldl step init) := by
    intro es
    induction es with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      rcases a with ⟨d1, d2, w12, r25, r26, ru⟩
      simp only [List.foldl_cons, List.mem_cons]
      have hstep_def : step init (d1, d2, w12, r25, r26, ru) =
          if (if y ≤ 23 then r25.get y else r26.get (y - 23)) > 0 &&
             ru.get (m - y + 2) > 0 &&
             (if y ≤ 23 then r25.get y else r26.get (y - 23)) + ru.get (m - y + 2) == w12
          then (d1, d2, if y ≤ 23 then r25.get y else r26.get (y - 23)) :: init else init := rfl
      rw [hstep_def]
      by_cases hif : ((if y ≤ 23 then r25.get y else r26.get (y - 23)) > 0 &&
          ru.get (m - y + 2) > 0 &&
          (if y ≤ 23 then r25.get y else r26.get (y - 23)) + ru.get (m - y + 2) == w12) = true
      · rw [if_pos hif]
        have ih' := ih ((d1, d2, if y ≤ 23 then r25.get y else r26.get (y - 23)) :: init)
        refine ⟨fun z hz => ih'.1 z (List.mem_cons_of_mem _ hz), ?_⟩
        rintro e (rfl | he) hv' hu' hvu
        · exact ih'.1 _ List.mem_cons_self
        · exact ih'.2 e he hv' hu' hvu
      · rw [if_neg hif]
        have ih' := ih init
        refine ⟨ih'.1, ?_⟩
        rintro e (rfl | he) hv' hu' hvu
        · have hcon : ((if y ≤ 23 then r25.get y else r26.get (y - 23)) > 0 &&
              ru.get (m - y + 2) > 0 &&
              (if y ≤ 23 then r25.get y else r26.get (y - 23)) + ru.get (m - y + 2) == w12) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
            exact ⟨⟨hv', hu'⟩, hvu⟩
          exact absurd hcon hif
        · exact ih'.2 e he hv' hu' hvu
  have hw1 := (metaFast_spec hc1).1
  have hw2 := (metaFast_spec hc2).1
  have hv_def : (if y ≤ 23 then (getVStruct c1 c2).1.get y else (getVStruct c1 c2).2.get (y - 23)) =
      getV y c1 c2 := by simp [getV, getVStruct]
  have hu_def : (getUStruct c2 c1).get (m - y + 2) = getU (m - y + 2) c2 c1 := rfl
  have res := (hfold edgeStructs []).2 _ hm_edge
  dsimp only at res
  change (if y ≤ 23 then (getVStruct c1 c2).1.get y else (getVStruct c1 c2).2.get (y - 23)) > 0 →
      (getUStruct c2 c1).get (m - y + 2) > 0 → _ → _ ∈ reachEdgesM edgeStructs m y at res
  rw [hv_def, hu_def] at res
  exact res hv hu (by omega)
lemma stepPatLayer_mem (edgesY : List (Nat × Nat × Nat)) (active : List (Nat × Nat × Nat))
    {c1 c2 v1 c3 v2 : Nat} (hc1 : c1 < 60) (hc3 : c3 < 60)
    (hact : (c1, c2, v1) ∈ active) (hedg : (c2, c3, v2) ∈ edgesY)
    (hok : ok2 ((genColsStep 10 10 0 [] 0)[c1]'(by rw [cols10_len]; exact hc1)).1
               ((genColsStep 10 10 0 [] 0)[c3]'(by rw [cols10_len]; exact hc3)).1 = true)
    (hveq : v2 = v1 + ((genColsStep 10 10 0 [] 0)[c3]'(by rw [cols10_len]; exact hc3)).2 - 2) :
    let res := stepPatLayer edgesY active
    let b := r89Fast c3
    (b = 0 → (c2, c3, v2) ∈ res.1) ∧
    (b = 1 → (c2, c3, v2) ∈ res.2.1) ∧
    (b ≠ 0 → b ≠ 1 → (c2, c3, v2) ∈ res.2.2) := by
  have hinner : ∀ (es : List (Nat × Nat × Nat)) (d1 d2 u1 : Nat)
      (init : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)),
      let res := es.foldl (fun acc2 (c2', c3', v2') =>
        if d2 == c2' && ok2Fast d1 c3' && (v2' == u1 + (metaFast c3').w - 2) then
          pushPairB (r89Fast c3') (d2, c3', v2') acc2
        else acc2) init
      (∀ q, q ∈ init.1 → q ∈ res.1) ∧
      (∀ q, q ∈ init.2.1 → q ∈ res.2.1) ∧
      (∀ q, q ∈ init.2.2 → q ∈ res.2.2) ∧
      (∀ (c3' v2' : Nat), (d2, c3', v2') ∈ es →
        ok2Fast d1 c3' = true → v2' = u1 + (metaFast c3').w - 2 →
        (r89Fast c3' = 0 → (d2, c3', v2') ∈ res.1) ∧
        (r89Fast c3' = 1 → (d2, c3', v2') ∈ res.2.1) ∧
        (r89Fast c3' ≠ 0 → r89Fast c3' ≠ 1 → (d2, c3', v2') ∈ res.2.2)) := by
    intro es d1 d2 u1 init
    have hfp := foldl_pushPairB_mono es (fun (c2', c3', v2') =>
      if d2 == c2' && ok2Fast d1 c3' && (v2' == u1 + (metaFast c3').w - 2) then
        some (r89Fast c3', (d2, c3', v2'))
      else none) init
    have hsame : es.foldl (fun acc2 (c2', c3', v2') =>
        if d2 == c2' && ok2Fast d1 c3' && (v2' == u1 + (metaFast c3').w - 2) then
          pushPairB (r89Fast c3') (d2, c3', v2') acc2
        else acc2) init =
        es.foldl (fun acc x => match (fun (c2', c3', v2') =>
          if d2 == c2' && ok2Fast d1 c3' && (v2' == u1 + (metaFast c3').w - 2) then
            some (r89Fast c3', (d2, c3', v2'))
          else none) x with | none => acc | some (b, p) => pushPairB b p acc) init := by
      congr 1; funext acc x; rcases x with ⟨c2', c3', v2'⟩
      by_cases h : (d2 == c2' && ok2Fast d1 c3' && (v2' == u1 + (metaFast c3').w - 2)) = true <;> simp [h]
    rw [hsame]
    refine ⟨hfp.1, hfp.2.1, hfp.2.2.1, ?_⟩
    intro c3' v2' hm hok' hv'
    refine hfp.2.2.2 (d2, c3', v2') hm (r89Fast c3') (d2, c3', v2') ?_
    simp [hok', hv']
  have houter : ∀ (act : List (Nat × Nat × Nat))
      (init : List (Nat × Nat × Nat) × List (Nat × Nat × Nat) × List (Nat × Nat × Nat)),
      let res := act.foldl (fun acc (d1, d2, u1) =>
        edgesY.foldl (fun acc2 (c2', c3', v2') =>
          if d2 == c2' && ok2Fast d1 c3' && (v2' == u1 + (metaFast c3').w - 2) then
            pushPairB (r89Fast c3') (d2, c3', v2') acc2
          else acc2) acc) init
      (∀ q, q ∈ init.1 → q ∈ res.1) ∧
      (∀ q, q ∈ init.2.1 → q ∈ res.2.1) ∧
      (∀ q, q ∈ init.2.2 → q ∈ res.2.2) ∧
      (∀ d1 d2 u1, (d1, d2, u1) ∈ act →
        ∀ c3' v2', (d2, c3', v2') ∈ edgesY →
        ok2Fast d1 c3' = true → v2' = u1 + (metaFast c3').w - 2 →
        (r89Fast c3' = 0 → (d2, c3', v2') ∈ res.1) ∧
        (r89Fast c3' = 1 → (d2, c3', v2') ∈ res.2.1) ∧
        (r89Fast c3' ≠ 0 → r89Fast c3' ≠ 1 → (d2, c3', v2') ∈ res.2.2)) := by
    intro act
    induction act with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      rcases a with ⟨d1, d2, u1⟩
      simp only [List.foldl_cons, List.mem_cons]
      have inn := hinner edgesY d1 d2 u1 init
      have out := ih (edgesY.foldl (fun acc2 (c2', c3', v2') =>
        if d2 == c2' && ok2Fast d1 c3' && (v2' == u1 + (metaFast c3').w - 2) then
          pushPairB (r89Fast c3') (d2, c3', v2') acc2
        else acc2) init)
      refine ⟨fun q hq => out.1 q (inn.1 q hq),
              fun q hq => out.2.1 q (inn.2.1 q hq),
              fun q hq => out.2.2.1 q (inn.2.2.1 q hq), ?_⟩
      rintro e1 e2 u (heq | he) c3' v2' hed hok' hv'
      · cases heq
        have r := inn.2.2.2 c3' v2' hed hok' hv'
        exact ⟨fun h0 => out.1 _ (r.1 h0), fun h1 => out.2.1 _ (r.2.1 h1), fun h0 h1 => out.2.2.1 _ (r.2.2 h0 h1)⟩
      · exact out.2.2.2 e1 e2 u he c3' v2' hed hok' hv'
  have hok_fast : ok2Fast c1 c3 = true := by rw [ok2Fast_eq hc1 hc3]; exact hok
  have hw3 := (metaFast_spec hc3).1
  exact (houter active ([], [], [])).2.2.2 c1 c2 v1 hact c3 v2 hedg hok_fast (by omega)
private lemma checkPatTrieMF2_node (edges : List (Nat × Nat × Nat × V25 × V26 × U20)) (m : Nat)
    (c0 c1 c2 : Trie3) :
    checkPatTrieMF2 edges m (.node c0 c1 c2) =
      let b := initPatBucketsF2 edges m
      let layers := (List.range' 11 (m - 10)).map (reachEdgesM edges m)
      (if b.1.isEmpty then true else dfsPatF2 layers c0 b.1) &&
      (if b.2.1.isEmpty then true else dfsPatF2 layers c1 b.2.1) &&
      (if b.2.2.isEmpty then true else dfsPatF2 layers c2 b.2.2) := by
  dsimp only [checkPatTrieMF2]
private lemma dfsPatF2_node (edgesY : List (Nat × Nat × Nat)) (rest : List (List (Nat × Nat × Nat)))
    (c0 c1 c2 : Trie3) (active : List (Nat × Nat × Nat)) :
    dfsPatF2 (edgesY :: rest) (.node c0 c1 c2) active =
      let b := stepPatLayer edgesY active
      (if b.1.isEmpty then true else dfsPatF2 rest c0 b.1) &&
      (if b.2.1.isEmpty then true else dfsPatF2 rest c1 b.2.1) &&
      (if b.2.2.isEmpty then true else dfsPatF2 rest c2 b.2.2) := by
  dsimp only [dfsPatF2]
private lemma ok2_fin_congr2 {cols : List (List ℕ × ℕ)} (f : ℕ → Fin cols.length)
    {a b c d : ℕ} (h1 : a = b) (h2 : c = d) :
    ok2 (cols[(f a).1]).1 (cols[(f c).1]).1 = true →
    ok2 (cols[(f b).1]).1 (cols[(f d).1]).1 = true := by
  subst h1; subst h2; exact id
lemma pat_mem_of_lt10_eq {m : ℕ} (hm16 : 16 ≤ m) (hm26 : m ≤ 26)
    (pt : Trie3) (hpt : checkPatTrieMF2 edgeStructs m pt = true)
    {P : Finset (ℕ × ℕ)} (hP : PackingPairs P) (hmP : P ⊆ PT m)
    (hlt10 : sliceCount 10 P 0 m = 2 * m - 8) :
    memTrie pt (patList P 9 (m - 9)) = true := by
  obtain ⟨idx, _, _, hcol, hadj, hok2, hv⟩ := dp_walk_v26 hm26 hP hmP
  have hu := dp_walk_u20_rev_tail (by omega) hm26 hP idx (fun j => (hcol j).1)
  have hid_lt : ∀ k, (idx k).1 < 60 := fun k => by rw [← cols10_len]; exact (idx k).2
  have hzero_slack : ∀ y, 10 ≤ y → y ≤ m →
      getV y (idx y).1 (idx (y + 1)).1 + getU (m - y + 2) (idx (y + 1)).1 (idx y).1 =
        88 + ((genColsStep 10 10 0 [] 0)[(idx y).1]).2 +
             ((genColsStep 10 10 0 [] 0)[(idx (y + 1)).1]).2 ∧
      60 + sliceCount 10 P 0 y = getV y (idx y).1 (idx (y + 1)).1 + 2 * y := by
    intro y hy10 hym
    have hvy := hv y hy10 hym
    have huy := hu y hy10 hym
    have hex := excess_pair_le hm16 hm26 hy10 hym (hid_lt y) (hid_lt (y + 1)) (hadj y) hvy.1 huy.1
    have hrev := sliceCount_revP_sum m y P (by omega) hym
    have hwy2' := (hcol (y - 2)).2
    have hwy1' := (hcol (y - 1)).2
    have hwy2 : ((genColsStep 10 10 0 [] 0)[(idx y).1]).2 = (colAt 10 P (y - 2)).card :=
      (congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).2)
        (congrArg idx (by omega : y - 2 + 2 = y))).symm.trans hwy2'
    have hwy1 : ((genColsStep 10 10 0 [] 0)[(idx (y + 1)).1]).2 = (colAt 10 P (y - 1)).card :=
      (congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).2)
        (congrArg idx (by omega : y - 1 + 2 = y + 1))).symm.trans hwy1'
    omega
  have hedge : ∀ y, 10 ≤ y → y ≤ m →
      ((idx y).1, (idx (y + 1)).1, getV y (idx y).1 (idx (y + 1)).1) ∈ reachEdgesM edgeStructs m y := by
    intro y hy10 hym
    exact mem_reachEdgesM hm16 hm26 hy10 hym (hid_lt y) (hid_lt (y + 1)) (hadj y)
      (hv y hy10 hym).1 (hu y hy10 hym).1 (hzero_slack y hy10 hym).1
  have hv_step : ∀ y, 11 ≤ y → y ≤ m →
      getV y (idx y).1 (idx (y + 1)).1 =
      getV (y - 1) (idx (y - 1)).1 (idx y).1 +
        ((genColsStep 10 10 0 [] 0)[(idx (y + 1)).1]).2 - 2 := by
    intro y hy11 hym
    have hz1 := (hzero_slack (y - 1) (by omega) (by omega)).2
    have hz2 := (hzero_slack y (by omega) hym).2
    have hsc := sliceCount_succ 10 P 0 (y - 1)
    rw [Nat.zero_add, show y - 1 + 1 = y from by omega] at hsc
    have hw' := (hcol (y - 1)).2
    have hw : ((genColsStep 10 10 0 [] 0)[(idx (y + 1)).1]).2 = (colAt 10 P (y - 1)).card :=
      (congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).2)
        (congrArg idx (by omega : y - 1 + 2 = y + 1))).symm.trans hw'
    have hpos_v1 := (hv (y - 1) (by omega) (by omega)).1
    have heq_y0 : (idx (y - 1 + 1)).1 = (idx y).1 := congrArg Fin.val (congrArg idx (by omega : y - 1 + 1 = y))
    rw [heq_y0] at hz1 hpos_v1
    have hgc : getV (y - 1) (idx (y - 1)).1 (idx y).1 + ((genColsStep 10 10 0 [] 0)[(idx (y + 1)).1]).2 ≥ 2 := by omega
    omega
  have hr89 : ∀ y, 10 ≤ y → y ≤ m →
      r89Fast (idx (y + 1)).1 =
        if 9 ∈ colAt 10 P (y - 1) then 2 else if 8 ∈ colAt 10 P (y - 1) then 1 else 0 :=
    fun y _ _ => r89_colAt_eq (hid_lt (y + 1))
      ((congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).1.toFinset)
        (congrArg idx (by omega : y - 1 + 2 = y + 1))).symm.trans (hcol (y - 1)).1)
  have hinit := hedge 10 le_rfl (by omega)
  have hfp_init := foldl_pushPairB_mono (reachEdgesM edgeStructs m 10)
    (fun (c1, c2, v) => some (r89Fast c2, (c1, c2, v))) ([], [], [])
  have h0_mem := hfp_init.2.2.2 _ hinit (r89Fast (idx 11).1) ((idx 10).1, (idx 11).1, getV 10 (idx 10).1 (idx 11).1) rfl
  have hinit_eq : (reachEdgesM edgeStructs m 10).foldl
      (fun acc x => match match x with | (c1, c2, v) => some (r89Fast c2, c1, c2, v) with
        | none => acc | some (b, p) => pushPairB b p acc) ([], [], []) =
      initPatBucketsF2 edgeStructs m := by
    dsimp only [initPatBucketsF2]
  rw [hinit_eq] at h0_mem
  have hok_step : ∀ y ≥ 1, ok2 ((genColsStep 10 10 0 [] 0)[(idx (y - 1)).1]'(idx (y - 1)).2).1
      ((genColsStep 10 10 0 [] 0)[(idx (y + 1)).1]'(idx (y + 1)).2).1 = true :=
    fun y hy => ok2_fin_congr2 idx rfl (by omega : y - 1 + 2 = y + 1) (hok2 (y - 1))
  have hdfs : ∀ (rem y : Nat) (nd : Trie3) (active : List (Nat × Nat × Nat)),
      11 ≤ y → y + rem = m + 1 →
      ((idx (y - 1)).1, (idx y).1, getV (y - 1) (idx (y - 1)).1 (idx y).1) ∈ active →
      dfsPatF2 ((List.range' y rem).map (reachEdgesM edgeStructs m)) nd active = true →
      memTrie nd (patList P (y - 1) rem) = true := by
    intro rem
    induction rem with
    | zero =>
      intro y nd active _ _ _ hd
      simp only [List.range'_zero, List.map_nil] at hd
      cases nd
      · simp [dfsPatF2] at hd
      · simp [patList, memTrie]
      · simp [dfsPatF2] at hd
    | succ r ih =>
      intro y nd active hy11 hyrem hact hd
      simp only [List.range'_succ, List.map_cons] at hd
      cases nd with
      | empty => simp [dfsPatF2] at hd
      | leaf => simp [dfsPatF2] at hd
      | node c0 c1 c2 =>
        rw [dfsPatF2_node] at hd
        dsimp only at hd
        simp only [Bool.and_eq_true] at hd
        have he_y := hedge y (by omega) (by omega)
        have hok_y' := hok_step y (by omega)
        have hstep := stepPatLayer_mem (reachEdgesM edgeStructs m y) active
          (hid_lt (y - 1)) (hid_lt (y + 1)) hact he_y hok_y' (hv_step y hy11 (by omega))
        have hrb := hr89 y (by omega) (by omega)
        simp only [patList, memTrie]
        have hlen_rem : y - 1 + 1 = y := by omega
        rw [hlen_rem]
        split_ifs with h9 h8
        · have hb2 : r89Fast (idx (y + 1)).1 = 2 := by rw [hrb]; simp [h9]
          have hmem2 := hstep.2.2 (by omega) (by omega)
          have hne : ¬ (stepPatLayer (reachEdgesM edgeStructs m y) active).2.2.isEmpty = true := by
            intro he; rw [List.isEmpty_iff] at he; rw [he] at hmem2; simp at hmem2
          have hd2 := hd.2
          rw [if_neg hne] at hd2
          exact ih (y + 1) c2 (stepPatLayer (reachEdgesM edgeStructs m y) active).2.2 (by omega) (by omega) hmem2 hd2
        · have hb1 : r89Fast (idx (y + 1)).1 = 1 := by rw [hrb]; simp [h9, h8]
          have hmem1 := hstep.2.1 hb1
          have hd1 := hd.1.2
          have hne : ¬ (stepPatLayer (reachEdgesM edgeStructs m y) active).2.1.isEmpty = true := by
            intro he; rw [List.isEmpty_iff] at he; rw [he] at hmem1; simp at hmem1
          rw [if_neg hne] at hd1
          exact ih (y + 1) c1 (stepPatLayer (reachEdgesM edgeStructs m y) active).2.1 (by omega) (by omega) hmem1 hd1
        · have hb0 : r89Fast (idx (y + 1)).1 = 0 := by rw [hrb]; simp [h9, h8]
          have hmem0 := hstep.1 hb0
          have hd0 := hd.1.1
          have hne : ¬ (stepPatLayer (reachEdgesM edgeStructs m y) active).1.isEmpty = true := by
            intro he; rw [List.isEmpty_iff] at he; rw [he] at hmem0; simp at hmem0
          rw [if_neg hne] at hd0
          exact ih (y + 1) c0 (stepPatLayer (reachEdgesM edgeStructs m y) active).1 (by omega) (by omega) hmem0 hd0
  cases pt with
  | empty => simp [checkPatTrieMF2] at hpt
  | leaf => simp [checkPatTrieMF2] at hpt
  | node c0 c1 c2 =>
    rw [checkPatTrieMF2_node] at hpt
    dsimp only at hpt
    simp only [Bool.and_eq_true] at hpt
    have hrb0 := hr89 10 le_rfl (by omega)
    simp only [patList, show m - 9 = (m - 10) + 1 from by omega, show 9 + 1 = 10 from rfl, memTrie]
    split_ifs with h9 h8
    · have hb2 : r89Fast (idx 11).1 = 2 := by rw [hrb0]; simp [h9]
      have hmem := h0_mem.2.2 (by omega) (by omega)
      have hne : ¬ (initPatBucketsF2 edgeStructs m).2.2.isEmpty = true := by
        intro he; rw [List.isEmpty_iff] at he; rw [he] at hmem; simp at hmem
      have hpt2 := hpt.2; rw [if_neg hne] at hpt2
      exact hdfs (m - 10) 11 c2 (initPatBucketsF2 edgeStructs m).2.2 le_rfl (by omega) hmem hpt2
    · have hb1 : r89Fast (idx 11).1 = 1 := by rw [hrb0]; simp [h9, h8]
      have hmem := h0_mem.2.1 hb1
      have hne : ¬ (initPatBucketsF2 edgeStructs m).2.1.isEmpty = true := by
        intro he; rw [List.isEmpty_iff] at he; rw [he] at hmem; simp at hmem
      have hpt1 := hpt.1.2; rw [if_neg hne] at hpt1
      exact hdfs (m - 10) 11 c1 (initPatBucketsF2 edgeStructs m).2.1 le_rfl (by omega) hmem hpt1
    · have hb0 : r89Fast (idx 11).1 = 0 := by rw [hrb0]; simp [h9, h8]
      have hmem := h0_mem.1 hb0
      have hne : ¬ (initPatBucketsF2 edgeStructs m).1.isEmpty = true := by
        intro he; rw [List.isEmpty_iff] at he; rw [he] at hmem; simp at hmem
      have hpt0 := hpt.1.1; rw [if_neg hne] at hpt0
      exact hdfs (m - 10) 11 c0 (initPatBucketsF2 edgeStructs m).1 le_rfl (by omega) hmem hpt0
def shiftTop10 (P : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  (P.filter fun p => 10 ≤ p.1).image fun p => (p.1 - 10, p.2 - 10)
lemma shiftTop10_mem {P : Finset (ℕ × ℕ)} {m x j : ℕ} (hmP : P ⊆ PT m) :
    (x, j) ∈ shiftTop10 P ↔ (x + 10, j + 10) ∈ P := by
  simp only [shiftTop10, Finset.mem_image, Finset.mem_filter, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨hp, ha⟩, heq⟩
    simp only [Prod.ext_iff] at heq
    have := mem_PT.mp (hmP hp)
    rw [show x + 10 = a from by omega, show j + 10 = b from by omega]
    exact hp
  · intro hp
    exact ⟨x + 10, j + 10, ⟨hp, by omega⟩, by simp⟩
lemma shiftTop10_props {P : Finset (ℕ × ℕ)} {m : ℕ} (hmP : P ⊆ PT m) (hP : PackingPairs P) :
    shiftTop10 P ⊆ PT (m - 10) ∧ PackingPairs (shiftTop10 P) ∧
    (shiftTop10 P).card = (P.filter fun p => 10 ≤ p.1).card := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [Finset.mem_filter] at hp
    have := mem_PT.mp (hmP hp.1); rw [mem_PT]; omega
  · intro a ha b hb hab
    rcases Finset.mem_image.mp ha with ⟨pa, hpa, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨pb, hpb, rfl⟩
    simp only [Finset.mem_filter] at hpa hpb
    have hpa' := mem_PT.mp (hmP hpa.1)
    have hpb' := mem_PT.mp (hmP hpb.1)
    have hd := hP pa hpa.1 pb hpb.1 (fun h0 => hab (by rw [h0]))
    simp only [dist1] at hd ⊢; omega
  · unfold shiftTop10
    rw [Finset.card_image_of_injOn]
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
    have ha' := mem_PT.mp (hmP ha.1)
    have hb' := mem_PT.mp (hmP hb.1)
    simp only [Prod.ext_iff] at hab
    exact Prod.ext (by omega) (by omega)
lemma patList_len (P : Finset (ℕ × ℕ)) (j len : ℕ) : (patList P j len).length = len := by
  induction len generalizing j with
  | zero => rfl
  | succ _ ih => simp [patList, ih]
lemma patList_get (P : Finset (ℕ × ℕ)) (j len k : ℕ) (hk : k < len) :
    (patList P j len)[k]'(by rw [patList_len]; exact hk) =
      if 9 ∈ colAt 10 P (j + k) then 2 else if 8 ∈ colAt 10 P (j + k) then 1 else 0 := by
  induction len generalizing j k with
  | zero => omega
  | succ l ih =>
    cases k with
    | zero => simp [patList]
    | succ k' =>
      simp only [patList, List.getElem_cons_succ]
      rw [ih (j + 1) k' (by omega), show j + 1 + k' = j + (k' + 1) from by omega]
lemma patToForb_drop (P : Finset (ℕ × ℕ)) (j len k : ℕ) (hk : k + 1 < len) :
    patToForbAux ((patList P j len)[k]'(by rw [patList_len]; exact Nat.lt_of_succ_lt hk))
      ((patList P j len).drop (k + 1)) =
    (patToForb (patList P j len)).drop k := by
  induction k generalizing j len with
  | zero =>
    cases len with
    | zero => omega
    | succ l' =>
      simp only [List.drop_zero, patToForb, patList, List.getElem_cons_zero]
      rfl
  | succ k' ih =>
    cases len with
    | zero => omega
    | succ l' =>
      cases l' with
      | zero => omega
      | succ l'' =>
        simp only [patList, patToForb, patToForbAux, List.getElem_cons_succ, List.drop_succ_cons]
        exact ih (j + 1) (l'' + 1) (by omega)
lemma patToForb_patList_len (m : ℕ) (P : Finset (ℕ × ℕ)) (hm16 : 16 ≤ m) :
    (patToForb (patList P 9 (m - 9))).length = m - 10 := by
  have haux_len : ∀ (p0 : ℕ) (ps : List ℕ), (patToForbAux p0 ps).length = ps.length := by
    intro p0 ps; induction ps generalizing p0 with
    | nil => rfl
    | cons _ _ ih => simp [patToForbAux, ih]
  rw [show m - 9 = (m - 10) + 1 from by omega]
  simp [patList, patToForb, haux_len, patList_len]
lemma forb_respected {m : ℕ} {P : Finset (ℕ × ℕ)} (hmP : P ⊆ PT m) (hP : PackingPairs P)
    (hm16 : 16 ≤ m) :
    let Q := shiftTop10 P
    let fb := patToForb (patList P 9 (m - 9))
    ∀ k (hk : k < m - 10),
      let fbk := fb[k]'(by rw [patToForb_patList_len m P hm16]; exact hk)
      (fbk = 2 → 0 ∉ colAt 10 Q k ∧ 1 ∉ colAt 10 Q k) ∧
      (fbk = 1 → 0 ∉ colAt 10 Q k) := by
  have hfb_len := patToForb_patList_len m P hm16
  dsimp only
  intro k hk
  have hdrop := patToForb_drop P 9 (m - 9) k (by omega)
  have hget_drop : ∀ (xs : List ℕ) (k : ℕ) (hk : k < xs.length),
      (xs.drop k).head? = some (xs[k]'hk) := by
    intro xs k hk; rw [List.drop_eq_getElem_cons hk]; rfl
  have hpat_eq : ∀ j (hj : j < m - 9),
      (patList P 9 (m - 9))[j]'(by rw [patList_len]; exact hj) =
        if 9 ∈ colAt 10 P (9 + j) then 2 else if 8 ∈ colAt 10 P (9 + j) then 1 else 0 :=
    fun j hj => patList_get P 9 (m - 9) j hj
  have h9_mem : ∀ j, 9 ∈ colAt 10 P j → (9, j) ∈ P := fun j h => (mem_colAt.mp h).1
  have h8_mem : ∀ j, 8 ∈ colAt 10 P j → (8, j) ∈ P := fun j h => (mem_colAt.mp h).1
  have h0_mem : ∀ j, 0 ∈ colAt 10 (shiftTop10 P) j → (10, j + 10) ∈ P := by
    intro j h; rw [← shiftTop10_mem hmP]; exact (mem_colAt.mp h).1
  have h1_mem : ∀ j, 1 ∈ colAt 10 (shiftTop10 P) j → (11, j + 10) ∈ P := by
    intro j h; rw [← shiftTop10_mem hmP]; exact (mem_colAt.mp h).1
  have hpl_drop : (patList P 9 (m - 9)).drop (k + 1) =
      (patList P 9 (m - 9))[k + 1]'(by rw [patList_len]; omega) :: (patList P 9 (m - 9)).drop (k + 2) :=
    List.drop_eq_getElem_cons (by rw [patList_len]; omega)
  let p0 := (patList P 9 (m - 9))[k]'(by rw [patList_len]; omega)
  let p1 := (patList P 9 (m - 9))[k + 1]'(by rw [patList_len]; omega)
  let p2 := match (patList P 9 (m - 9)).drop (k + 2) with | x :: _ => x | [] => 0
  have hfbk_eq : (patToForb (patList P 9 (m - 9)))[k]'(by rw [hfb_len]; exact hk) =
      if p1 == 2 then 2 else if p1 == 1 || p0 == 2 || p2 == 2 then 1 else 0 := by
    have hhd := hget_drop _ k (by rw [hfb_len]; exact hk)
    rw [← hdrop, hpl_drop] at hhd
    simp only [patToForbAux, List.head?_cons, Option.some.injEq] at hhd
    exact hhd.symm
  rw [hfbk_eq]
  by_cases hp12 : (p1 == 2) = true
  · rw [if_pos hp12]
    simp only [beq_iff_eq] at hp12
    have h9 : 9 ∈ colAt 10 P (9 + (k + 1)) := by
      dsimp only [p1] at hp12
      rw [hpat_eq (k + 1) (by omega)] at hp12
      split_ifs at hp12 with h9 <;> first | exact h9 | omega
    have hp9 := h9_mem _ h9
    refine ⟨fun _ => ⟨fun h0 => ?_, fun h1 => ?_⟩, fun h => by omega⟩
    · have hd := hP _ hp9 _ (h0_mem k h0) (fun heq => by cases heq)
      simp only [dist1] at hd; omega
    · have hd := hP _ hp9 _ (h1_mem k h1) (fun heq => by cases heq)
      simp only [dist1] at hd; omega
  · rw [if_neg hp12]
    by_cases hp102 : (p1 == 1 || p0 == 2 || p2 == 2) = true
    · rw [if_pos hp102]
      simp only [Bool.or_eq_true, beq_iff_eq] at hp102
      refine ⟨fun h => by omega, fun _ h0 => ?_⟩
      have hq10 := h0_mem k h0
      rcases hp102 with (hp11 | hp02) | hp22
      · have h8 : 8 ∈ colAt 10 P (9 + (k + 1)) := by
          dsimp only [p1] at hp11
          rw [hpat_eq (k + 1) (by omega)] at hp11
          split_ifs at hp11 with h9 h8 <;> first | exact h8 | omega
        have hd := hP _ (h8_mem _ h8) _ hq10 (fun heq => by cases heq)
        simp only [dist1] at hd; omega
      · have h9 : 9 ∈ colAt 10 P (9 + k) := by
          dsimp only [p0] at hp02
          rw [hpat_eq k (by omega)] at hp02
          split_ifs at hp02 with h9 h8 <;> first | exact h9 | omega
        have hd := hP _ (h9_mem _ h9) _ hq10 (fun heq => by cases heq)
        simp only [dist1] at hd; omega
      · dsimp only [p2] at hp22
        cases hdrop2 : (patList P 9 (m - 9)).drop (k + 2) with
        | nil => simp [hdrop2] at hp22
        | cons x xs =>
          simp only [hdrop2] at hp22
          have hlen_d := congrArg List.length hdrop2
          rw [List.length_drop, patList_len] at hlen_d
          have hk2 : k + 2 < m - 9 := by simp at hlen_d; omega
          have hx : x = (patList P 9 (m - 9))[k + 2]'(by rw [patList_len]; exact hk2) := by
            have hcons := List.drop_eq_getElem_cons (show k + 2 < (patList P 9 (m - 9)).length by rw [patList_len]; exact hk2)
            rw [hdrop2] at hcons
            exact (List.cons.inj hcons).1
          rw [hx, hpat_eq (k + 2) hk2] at hp22
          have h9 : 9 ∈ colAt 10 P (9 + (k + 2)) := by
            split_ifs at hp22 with h9 h8 <;> first | exact h9 | omega
          have hd := hP _ (h9_mem _ h9) _ hq10 (fun heq => by cases heq)
          simp only [dist1] at hd; omega
    · rw [if_neg hp102]
      refine ⟨fun h => by omega, fun h => by omega⟩
def BucketInv (c0 c1 minV : Nat) (buckets : List (Nat × List (Nat × Nat))) : Prop :=
  ∃ c0vs, (c1, c0vs) ∈ buckets ∧ ∃ v, (c0, v) ∈ c0vs ∧ minV ≤ v
lemma insBucket_mem {c2 c1 v : Nat} (buckets : List (Nat × List (Nat × Nat))) :
    (∀ d0 d1 minV, BucketInv d0 d1 minV buckets → BucketInv d0 d1 minV (insBucket c2 c1 v buckets)) ∧
    BucketInv c1 c2 v (insBucket c2 c1 v buckets) := by
  induction buckets with
  | nil =>
    simp only [insBucket, BucketInv]
    exact ⟨fun _ _ _ ⟨_, h, _⟩ => by simp at h, ⟨[(c1, v)], List.mem_cons_self, v, List.mem_cons_self, le_rfl⟩⟩
  | cons b bs ih =>
    rcases b with ⟨k, xs⟩
    simp only [insBucket]
    by_cases hk : k == c2
    · simp only [hk, ↓reduceIte, BucketInv]
      have hk_eq : k = c2 := beq_iff_eq.mp hk
      subst hk_eq
      refine ⟨?_, ⟨(c1, v) :: xs, List.mem_cons_self, v, List.mem_cons_self, le_rfl⟩⟩
      rintro d0 d1 minV ⟨c0vs, hc0vs, u, hu, hmin⟩
      rcases List.mem_cons.mp hc0vs with heq | hmem
      · cases heq
        exact ⟨(c1, v) :: xs, List.mem_cons_self, u, List.mem_cons_of_mem _ hu, hmin⟩
      · exact ⟨c0vs, List.mem_cons_of_mem _ hmem, u, hu, hmin⟩
    · simp only [hk, Bool.false_eq_true, ↓reduceIte, BucketInv]
      refine ⟨?_, ?_⟩
      · rintro d0 d1 minV ⟨c0vs, hc0vs, u, hu, hmin⟩
        rcases List.mem_cons.mp hc0vs with heq | hmem
        · cases heq; exact ⟨xs, List.mem_cons_self, u, hu, hmin⟩
        · obtain ⟨c0vs', hc0vs', hrest⟩ := ih.1 d0 d1 minV ⟨c0vs, hmem, u, hu, hmin⟩
          exact ⟨c0vs', List.mem_cons_of_mem _ hc0vs', hrest⟩
      · obtain ⟨c0vs', hc0vs', hrest⟩ := ih.2
        exact ⟨c0vs', List.mem_cons_of_mem _ hc0vs', hrest⟩
def stepQBBest (xs : List (Nat × Nat)) (d2 : Nat) : Nat :=
  xs.foldl (fun mx (c0, v) => if ok2Fast c0 d2 then max mx v else mx) 0
def stepQBCell (k fb : Nat) (extra10 : Bool) (c1 : Nat) (c0vs : List (Nat × Nat))
    (acc2 : List (Nat × List (Nat × Nat))) (c2 : Nat) : List (Nat × List (Nat × Nat)) :=
  let m2 := metaFast c2
  let okmr := m2.mr ≤ k + 1
  let okfb := if fb == 2 then !m2.h0 && !m2.h1 else if fb == 1 then !m2.h0 else true
  let okex := if extra10 then
                (if k ≥ 9 then !m2.h9 && (if k == 10 then !m2.h8 else true) else true)
              else true
  if okmr && okfb && okex then
    let best := stepQBBest c0vs c2
    if best > 0 then insBucket c2 c1 (best + m2.w) acc2 else acc2
  else acc2
def stepQBRow (k fb : Nat) (extra10 : Bool)
    (acc : List (Nat × List (Nat × Nat))) (p : Nat × List (Nat × Nat)) :
    List (Nat × List (Nat × Nat)) :=
  (Vec64.get adjVec10 (p.1 / 8) (p.1 % 8)).foldl (stepQBCell k fb extra10 p.1 p.2) acc
lemma stepQB_eq_foldl (k fb : Nat) (extra10 : Bool) (buckets : List (Nat × List (Nat × Nat))) :
    stepQB k fb extra10 buckets = buckets.foldl (stepQBRow k fb extra10) [] := rfl
lemma stepQBBest_le {xs : List (Nat × Nat)} {d2 d0 wv : Nat}
    (hxs : (d0, wv) ∈ xs) (hok : ok2Fast d0 d2 = true) :
    wv ≤ stepQBBest xs d2 := by
  have hfold : ∀ (ys : List (Nat × Nat)) (init : Nat),
      init ≤ ys.foldl (fun mx (c0, v) => if ok2Fast c0 d2 then max mx v else mx) init ∧
      ((d0, wv) ∈ ys → wv ≤ ys.foldl (fun mx (c0, v) => if ok2Fast c0 d2 then max mx v else mx) init) := by
    intro ys
    induction ys with
    | nil => intro init; simp
    | cons a as ih =>
      intro init
      rcases a with ⟨c0, v⟩
      simp only [List.foldl_cons, List.mem_cons]
      split_ifs with hif
      · have ih' := ih (max init v)
        refine ⟨le_trans (le_max_left _ _) ih'.1, ?_⟩
        rintro (heq | hm)
        · cases heq; exact le_trans (le_max_right _ _) ih'.1
        · exact ih'.2 hm
      · have ih' := ih init
        refine ⟨ih'.1, ?_⟩
        rintro (heq | hm)
        · cases heq; rw [hok] at hif; exact absurd rfl hif
        · exact ih'.2 hm
  exact (hfold xs 0).2 hxs
lemma stepQB_sound {k fb : Nat} {extra10 : Bool} {buckets : List (Nat × List (Nat × Nat))}
    {c0 c1 c2 minV : Nat} (hc0 : c0 < 60) (hc1 : c1 < 60) (hc2 : c2 < 60)
    (hinv : BucketInv c0 c1 minV buckets) (hpos : 1 ≤ minV)
    (hadj : okAdj ((genColsStep 10 10 0 [] 0)[c1]'(by rw [cols10_len]; exact hc1)).1
                  ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 = true)
    (hok2 : ok2 ((genColsStep 10 10 0 [] 0)[c0]'(by rw [cols10_len]; exact hc0)).1
                ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 = true)
    (hmr : maxRow ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 ≤ k + 1)
    (hfb : (fb = 2 → 0 ∉ ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1 ∧
                     1 ∉ ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1) ∧
           (fb = 1 → 0 ∉ ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1))
    (hex : extra10 = true →
           (k ≥ 9 → 9 ∉ ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1) ∧
           (k = 10 → 8 ∉ ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).1)) :
    BucketInv c1 c2 (minV + ((genColsStep 10 10 0 [] 0)[c2]'(by rw [cols10_len]; exact hc2)).2)
      (stepQB k fb extra10 buckets) := by
  rw [stepQB_eq_foldl]
  rcases hinv with ⟨c0vs, hc0vs_mem, v, hv_mem, hv_ge⟩
  have hok_fast : ok2Fast c0 c2 = true := by rw [ok2Fast_eq hc0 hc2]; exact hok2
  obtain ⟨hw2, hmr2, hh0, hh1, hh8, hh9⟩ := metaFast_spec hc2
  have hc2_adj : c2 ∈ Vec64.get adjVec10 (c1 / 8) (c1 % 8) := by
    apply adjVec10_mem hc2 hc1
    simp only [okAdj, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadj ⊢
    intro x hx y hy; exact (hadj y hy x hx).symm
  have hcond_c2 : decide ((metaFast c2).mr ≤ k + 1) = true ∧
      (if fb == 2 then !(metaFast c2).h0 && !(metaFast c2).h1 else if fb == 1 then !(metaFast c2).h0 else true) = true ∧
      (if extra10 then (if k ≥ 9 then !(metaFast c2).h9 && (if k == 10 then !(metaFast c2).h8 else true) else true) else true) = true := by
    refine ⟨decide_eq_true (by rw [hmr2]; exact hmr), ?_, ?_⟩
    · split_ifs with h2 h1
      · have hfb2 := hfb.1 (beq_iff_eq.mp h2)
        simp only [hh0, hh1, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true]
        exact ⟨hfb2.1, hfb2.2⟩
      · have hfb1 := hfb.2 (beq_iff_eq.mp h1)
        simp only [hh0, Bool.not_eq_true', decide_eq_false_iff_not]
        exact hfb1
      · rfl
    · cases hex_bool : extra10 with
      | false => rfl
      | true =>
        simp only [↓reduceIte]
        have hex' := hex hex_bool
        split_ifs with h9 h10
        · simp only [hh9, hh8, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true]
          exact ⟨hex'.1 h9, hex'.2 (beq_iff_eq.mp h10)⟩
        · simp only [hh9, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_true]
          exact hex'.1 h9
        · rfl
  have hinner : ∀ (d1 : Nat) (cs : List Nat) (xs : List (Nat × Nat)) (init : List (Nat × List (Nat × Nat))),
      (∀ e0 e1 mV, BucketInv e0 e1 mV init →
        BucketInv e0 e1 mV (cs.foldl (stepQBCell k fb extra10 d1 xs) init)) ∧
      (∀ d0 d2 wv, d2 ∈ cs → (d0, wv) ∈ xs → ok2Fast d0 d2 = true → 1 ≤ wv →
        decide ((metaFast d2).mr ≤ k + 1) = true →
        (if fb == 2 then !(metaFast d2).h0 && !(metaFast d2).h1 else if fb == 1 then !(metaFast d2).h0 else true) = true →
        (if extra10 then (if k ≥ 9 then !(metaFast d2).h9 && (if k == 10 then !(metaFast d2).h8 else true) else true) else true) = true →
        BucketInv d1 d2 (wv + (metaFast d2).w)
          (cs.foldl (stepQBCell k fb extra10 d1 xs) init)) := by
    intro d1 cs xs
    induction cs with
    | nil =>
      intro init
      refine ⟨fun _ _ _ h => h, fun _ _ _ h => by simp at h⟩
    | cons a as ih =>
      intro init
      simp only [List.foldl_cons, List.mem_cons]
      have hcell_unfold : stepQBCell k fb extra10 d1 xs init a =
          if decide ((metaFast a).mr ≤ k + 1) &&
             (if fb == 2 then !(metaFast a).h0 && !(metaFast a).h1 else if fb == 1 then !(metaFast a).h0 else true) &&
             (if extra10 then (if k ≥ 9 then !(metaFast a).h9 && (if k == 10 then !(metaFast a).h8 else true) else true) else true) then
            if stepQBBest xs a > 0 then insBucket a d1 (stepQBBest xs a + (metaFast a).w) init else init
          else init := rfl
      by_cases hok_a : (decide ((metaFast a).mr ≤ k + 1) &&
          (if fb == 2 then !(metaFast a).h0 && !(metaFast a).h1 else if fb == 1 then !(metaFast a).h0 else true) &&
          (if extra10 then (if k ≥ 9 then !(metaFast a).h9 && (if k == 10 then !(metaFast a).h8 else true) else true) else true)) = true
      · by_cases hbest_a : stepQBBest xs a > 0
        · have hstep_eq : stepQBCell k fb extra10 d1 xs init a =
              insBucket a d1 (stepQBBest xs a + (metaFast a).w) init := by
            rw [hcell_unfold, if_pos hok_a, if_pos hbest_a]
          rw [hstep_eq]
          have hins := insBucket_mem (c2 := a) (c1 := d1) (v := stepQBBest xs a + (metaFast a).w) init
          have ih' := ih (insBucket a d1 (stepQBBest xs a + (metaFast a).w) init)
          refine ⟨fun e0 e1 mV h => ih'.1 e0 e1 mV (hins.1 e0 e1 mV h), ?_⟩
          rintro d0 d2 wv (rfl | ha) hxs hok' hv1 hm hf he
          · have hb := stepQBBest_le hxs hok'
            obtain ⟨ys, hys, w, hw, hmin⟩ := ih'.1 d1 d2 (stepQBBest xs d2 + (metaFast d2).w) hins.2
            exact ⟨ys, hys, w, hw, by omega⟩
          · exact ih'.2 d0 d2 wv ha hxs hok' hv1 hm hf he
        · have hstep_eq : stepQBCell k fb extra10 d1 xs init a = init := by
            rw [hcell_unfold, if_pos hok_a, if_neg hbest_a]
          rw [hstep_eq]
          have ih' := ih init
          refine ⟨ih'.1, ?_⟩
          rintro d0 d2 wv (rfl | ha) hxs hok' hv1 hm hf he
          · have hb := stepQBBest_le hxs hok'; omega
          · exact ih'.2 d0 d2 wv ha hxs hok' hv1 hm hf he
      · have hstep_eq : stepQBCell k fb extra10 d1 xs init a = init := by
          rw [hcell_unfold, if_neg hok_a]
        rw [hstep_eq]
        have ih' := ih init
        refine ⟨ih'.1, ?_⟩
        rintro d0 d2 wv (rfl | ha) hxs hok' hv1 hm hf he
        · have hcon : (decide ((metaFast d2).mr ≤ k + 1) &&
              (if fb == 2 then !(metaFast d2).h0 && !(metaFast d2).h1 else if fb == 1 then !(metaFast d2).h0 else true) &&
              (if extra10 then (if k ≥ 9 then !(metaFast d2).h9 && (if k == 10 then !(metaFast d2).h8 else true) else true) else true)) = true := by
            simp only [Bool.and_eq_true]; exact ⟨⟨hm, hf⟩, he⟩
          exact absurd hcon hok_a
        · exact ih'.2 d0 d2 wv ha hxs hok' hv1 hm hf he
  have houter : ∀ (bs : List (Nat × List (Nat × Nat))) (init : List (Nat × List (Nat × Nat))),
      ((c1, c0vs) ∈ bs →
        BucketInv c1 c2 (v + (metaFast c2).w) (bs.foldl (stepQBRow k fb extra10) init)) ∧
      (∀ e0 e1 mV, BucketInv e0 e1 mV init →
        BucketInv e0 e1 mV (bs.foldl (stepQBRow k fb extra10) init)) := by
    intro bs
    induction bs with
    | nil =>
      intro init
      refine ⟨fun h => by simp at h, fun _ _ _ h => h⟩
    | cons b rest ih =>
      intro init
      rcases b with ⟨d1, d0vs⟩
      simp only [List.foldl_cons, List.mem_cons]
      have hrow : stepQBRow k fb extra10 init (d1, d0vs) =
          (Vec64.get adjVec10 (d1 / 8) (d1 % 8)).foldl (stepQBCell k fb extra10 d1 d0vs) init := rfl
      rw [hrow]
      have inn := hinner d1 (Vec64.get adjVec10 (d1 / 8) (d1 % 8)) d0vs init
      have out := ih ((Vec64.get adjVec10 (d1 / 8) (d1 % 8)).foldl (stepQBCell k fb extra10 d1 d0vs) init)
      refine ⟨?_, fun e0 e1 mV h => out.2 e0 e1 mV (inn.1 e0 e1 mV h)⟩
      rintro (heq | hmem)
      · cases heq
        have bi := inn.2 c0 c2 v hc2_adj hv_mem hok_fast (by omega) hcond_c2.1 hcond_c2.2.1 hcond_c2.2.2
        exact out.2 c1 c2 (v + (metaFast c2).w) bi
      · exact out.1 hmem
  obtain ⟨ys, hys, wv, hwv, hmin⟩ := (houter buckets []).1 hc0vs_mem
  refine ⟨ys, hys, wv, hwv, ?_⟩
  rw [← hw2]; omega
lemma dfsQB_sound {w target : Nat} (hw2 : 2 ≤ w) (hw16 : w ≤ 16) {extra10 : Bool}
    {ft : Trie3} (hft : checkQTrieF w target extra10 ft = true)
    {Q : Finset (ℕ × ℕ)} (hQ : PackingPairs Q) (hmQ : Q ⊆ PT w)
    (fbs : List Nat) (hmem_ft : memTrie ft fbs = true)
    (hfbs_len : fbs.length = w)
    (hfb : ∀ k (hk : k < w),
      (fbs[k]'(by rw [hfbs_len]; exact hk) = 2 → 0 ∉ colAt 10 Q k ∧ 1 ∉ colAt 10 Q k) ∧
      (fbs[k]'(by rw [hfbs_len]; exact hk) = 1 → 0 ∉ colAt 10 Q k))
    (hex : extra10 = true →
      (∀ k, 9 ≤ k → k < w → 9 ∉ colAt 10 Q k) ∧
      (10 < w → 8 ∉ colAt 10 Q 10)) :
    sliceCount 10 Q 0 w < target := by
  by_contra hge
  push Not at hge
  let cols := genColsStep 10 10 0 [] 0
  have hc := cols_complete_10
  obtain ⟨hl0, hc0, _, _⟩ := cols_head_zero hc
  have hw_v := dp_walk_v26 (by omega) hQ hmQ
  rcases hw_v with ⟨idxQ, hq01, hq0nil, hcolQ, hadjQ, hok2Q, _⟩
  have hid_lt : ∀ k, (idxQ k).1 < 60 := fun k => by rw [← cols10_len]; exact (idxQ k).2
  have hu_rev := dp_walk_u20_rev (by omega) hw2 hQ idxQ (fun j => (hcolQ j).1)
  have hall : ∀ (rem k : Nat) (nd : Trie3) (buckets : List (Nat × List (Nat × Nat))),
      k + rem = w →
      memTrie nd (fbs.drop k) = true →
      dfsQB w target extra10 nd k rem buckets = true →
      BucketInv (idxQ k).1 (idxQ (k + 1)).1 (1 + sliceCount 10 Q 0 k) buckets →
      False := by
    intro rem
    induction rem with
    | zero =>
      intro k nd buckets hkrem _ hd hinv
      simp only [dfsQB, List.all_eq_true] at hd
      rcases hinv with ⟨xs, hxs, v, hv, hle⟩
      have h1 := hd _ hxs _ hv
      simp only [decide_eq_true_eq] at h1
      have : k = w := by omega
      subst this
      omega
    | succ r ih =>
      intro k nd buckets hkrem hmem_nd hd hinv
      have hsurv : BucketInv (idxQ k).1 (idxQ (k + 1)).1 (1 + sliceCount 10 Q 0 k)
          (if k < 2 then buckets else buckets.filterMap fun (c1, c0vs) =>
            let w1 := (metaFast c1).w
            let xs := c0vs.filter fun (c0, v) =>
              let u := getU (r + 3) c1 c0
              u == 0 || v + u + 2 * (r + 3) ≥ target + 41 + (metaFast c0).w + w1
            if xs.isEmpty then none else some (c1, xs)) := by
        split_ifs with hk2
        · exact hinv
        · rcases hinv with ⟨xs, hxs, v, hv, hle⟩
          have hy2 : 2 ≤ k := by omega
          have hyw : k ≤ w := by omega
          have huy := hu_rev k hy2 hyw
          have hr_eq : w - k + 2 = r + 3 := by omega
          rw [hr_eq] at huy
          have hrev := sliceCount_revP_sum w k Q hy2 hyw
          rw [hr_eq] at hrev
          have hw0' := (hcolQ (k - 2)).2
          have hw1' := (hcolQ (k - 1)).2
          have hw0 : ((genColsStep 10 10 0 [] 0)[(idxQ k).1]).2 = (colAt 10 Q (k - 2)).card :=
            (congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).2)
              (congrArg idxQ (by omega : k - 2 + 2 = k))).symm.trans hw0'
          have hw1 : ((genColsStep 10 10 0 [] 0)[(idxQ (k + 1)).1]).2 = (colAt 10 Q (k - 1)).card :=
            (congrArg (fun f : Fin _ => ((genColsStep 10 10 0 [] 0)[f.1]).2)
              (congrArg idxQ (by omega : k - 1 + 2 = k + 1))).symm.trans hw1'
          have hm0 := (metaFast_spec (hid_lt k)).1
          have hm1 := (metaFast_spec (hid_lt (k + 1))).1
          have hkeep : (getU (r + 3) (idxQ (k + 1)).1 (idxQ k).1 == 0 ||
              v + getU (r + 3) (idxQ (k + 1)).1 (idxQ k).1 + 2 * (r + 3) ≥
                target + 41 + (metaFast (idxQ k).1).w + (metaFast (idxQ (k + 1)).1).w) = true := by
            simp only [Bool.or_eq_true, decide_eq_true_eq]
            right
            rw [hm0, hm1, hw0, hw1]
            omega
          let xs' := xs.filter fun (c0, v) =>
            let u := getU (r + 3) (idxQ (k + 1)).1 c0
            u == 0 || v + u + 2 * (r + 3) ≥ target + 41 + (metaFast c0).w + (metaFast (idxQ (k + 1)).1).w
          have hv_mem' : ((idxQ k).1, v) ∈ xs' := List.mem_filter.mpr ⟨hv, hkeep⟩
          have hxs_ne : xs'.isEmpty = false := by
            cases hxs' : xs' with
            | nil => rw [hxs'] at hv_mem'; simp at hv_mem'
            | cons _ _ => rfl
          have hsome : (if xs'.isEmpty then none else some ((idxQ (k + 1)).1, xs')) =
              some ((idxQ (k + 1)).1, xs') := by
            simp [xs', hxs_ne]
          exact ⟨xs', List.mem_filterMap.mpr ⟨((idxQ (k + 1)).1, xs), hxs, hsome⟩, v, hv_mem', hle⟩
      have hk_w : k < w := by omega
      have hdrop : fbs.drop k = fbs[k]'(by rw [hfbs_len]; exact hk_w) :: fbs.drop (k + 1) :=
        List.drop_eq_getElem_cons (by rw [hfbs_len]; exact hk_w)
      rw [hdrop] at hmem_nd
      cases nd with
      | empty => simp [memTrie] at hmem_nd
      | leaf => simp [memTrie] at hmem_nd
      | node o0 o1 o2 =>
        unfold dfsQB at hd
        dsimp only at hd
        simp only [Bool.and_eq_true] at hd
        have hmr_k : maxRow (cols[(idxQ (k + 2)).1]).1 ≤ k + 1 := by
          apply maxRow_le_of_finset
          have hc_eq := (hcolQ k).1
          dsimp only [cols] at *; rw [hc_eq]; intro x hx; rw [mem_colAt] at hx
          have := mem_PT.mp (hmQ hx.1); omega
        have hfb_k : (fbs[k]'(by rw [hfbs_len]; exact hk_w) = 2 →
            0 ∉ (cols[(idxQ (k + 2)).1]).1 ∧ 1 ∉ (cols[(idxQ (k + 2)).1]).1) ∧
            (fbs[k]'(by rw [hfbs_len]; exact hk_w) = 1 →
            0 ∉ (cols[(idxQ (k + 2)).1]).1) := by
          have hc_eq := (hcolQ k).1
          have hq := hfb k hk_w
          dsimp only [cols] at *
          simp only [← List.mem_toFinset, hc_eq]
          exact hq
        have hex_k : extra10 = true →
            (k ≥ 9 → 9 ∉ (cols[(idxQ (k + 2)).1]).1) ∧
            (k = 10 → 8 ∉ (cols[(idxQ (k + 2)).1]).1) := by
          intro htr
          have hc_eq := (hcolQ k).1
          dsimp only [cols] at *
          simp only [← List.mem_toFinset, hc_eq]
          exact ⟨fun hk9 => (hex htr).1 k hk9 hk_w, fun hk10 => by subst hk10; exact (hex htr).2 hk_w⟩
        have hstep := stepQB_sound (hid_lt k) (hid_lt (k + 1)) (hid_lt (k + 2))
          hsurv (by omega) (hadjQ (k + 1)) (hok2Q k) hmr_k hfb_k hex_k
        have hsc_k := sliceCount_succ 10 Q 0 k
        rw [Nat.zero_add] at hsc_k
        have hw_k := (hcolQ k).2
        have hinv' : BucketInv (idxQ (k + 1)).1 (idxQ (k + 2)).1 (1 + sliceCount 10 Q 0 (k + 1))
            (stepQB k (fbs[k]'(by rw [hfbs_len]; exact hk_w)) extra10 (if k < 2 then buckets else buckets.filterMap fun (c1, c0vs) =>
              let w1 := (metaFast c1).w
              let xs := c0vs.filter fun (c0, v) =>
                let u := getU (r + 3) c1 c0
                u == 0 || v + u + 2 * (r + 3) ≥ target + 41 + (metaFast c0).w + w1
              if xs.isEmpty then none else some (c1, xs))) := by
          rw [hsc_k, ← hw_k, ← Nat.add_assoc]
          exact hstep
        match hfb_val : fbs[k]'(by rw [hfbs_len]; exact hk_w) with
        | 0 =>
          rw [hfb_val] at hmem_nd hinv'
          have ho0 : o0 ≠ .empty := by
            cases o0 with
            | empty =>
              have hf0 : memTrie .empty (List.drop (k + 1) fbs) = false := by
                cases List.drop (k + 1) fbs <;> rfl
              simp only [memTrie] at hmem_nd; rw [hf0] at hmem_nd; exact absurd hmem_nd Bool.false_ne_true
            | _ => intro h; cases h
          simp only [memTrie] at hmem_nd
          have hd0 := hd.1.1
          cases ho0_eq : o0 with
          | empty => exact absurd ho0_eq ho0
          | leaf => rw [ho0_eq] at hmem_nd hd0; exact ih (k + 1) .leaf _ (by omega) hmem_nd hd0 hinv'
          | node a b c => rw [ho0_eq] at hmem_nd hd0; exact ih (k + 1) (.node a b c) _ (by omega) hmem_nd hd0 hinv'
        | 1 =>
          rw [hfb_val] at hmem_nd hinv'
          have ho1 : o1 ≠ .empty := by
            cases o1 with
            | empty =>
              have hf1 : memTrie .empty (List.drop (k + 1) fbs) = false := by
                cases List.drop (k + 1) fbs <;> rfl
              simp only [memTrie] at hmem_nd; rw [hf1] at hmem_nd; exact absurd hmem_nd Bool.false_ne_true
            | _ => intro h; cases h
          simp only [memTrie] at hmem_nd
          have hd1 := hd.1.2
          cases ho1_eq : o1 with
          | empty => exact absurd ho1_eq ho1
          | leaf => rw [ho1_eq] at hmem_nd hd1; exact ih (k + 1) .leaf _ (by omega) hmem_nd hd1 hinv'
          | node a b c => rw [ho1_eq] at hmem_nd hd1; exact ih (k + 1) (.node a b c) _ (by omega) hmem_nd hd1 hinv'
        | 2 =>
          rw [hfb_val] at hmem_nd hinv'
          have ho2 : o2 ≠ .empty := by
            cases o2 with
            | empty =>
              have hf2 : memTrie .empty (List.drop (k + 1) fbs) = false := by
                cases List.drop (k + 1) fbs <;> rfl
              simp only [memTrie] at hmem_nd; rw [hf2] at hmem_nd; exact absurd hmem_nd Bool.false_ne_true
            | _ => intro h; cases h
          simp only [memTrie] at hmem_nd
          have hd2 := hd.2
          cases ho2_eq : o2 with
          | empty => exact absurd ho2_eq ho2
          | leaf => rw [ho2_eq] at hmem_nd hd2; exact ih (k + 1) .leaf _ (by omega) hmem_nd hd2 hinv'
          | node a b c => rw [ho2_eq] at hmem_nd hd2; exact ih (k + 1) (.node a b c) _ (by omega) hmem_nd hd2 hinv'
        | n + 3 => rw [hfb_val] at hmem_nd; simp [memTrie] at hmem_nd
  have hinit_inv : BucketInv (idxQ 0).1 (idxQ 1).1 (1 + sliceCount 10 Q 0 0) [(0, [(0, 1)])] := by
    have hi0 : idxQ 0 = ⟨0, hl0⟩ := by
      apply cols10_unique
      simp only [Fin.getElem_fin]
      change ((genColsStep 10 10 0 [] 0)[(idxQ 0).1]).1 = [] at hq0nil
      rw [hq0nil]; exact congrArg List.toFinset hc0.symm
    have hi1 : idxQ 1 = ⟨0, hl0⟩ := by rw [← hq01, hi0]
    rw [hi0, hi1, sliceCount_zero, Nat.add_zero]
    exact ⟨[(0, 1)], List.mem_cons_self, 1, List.mem_cons_self, le_rfl⟩
  exact hall w 0 ft [(0, [(0, 1)])] (Nat.zero_add w) (by simpa using hmem_ft) hft hinit_inv
def R6ForbTargets : List (Nat × Nat) :=
  [(9, 9), (8, 10), (9, 10), (9, 11), (9, 12), (9, 13), (9, 14), (9, 15)]
def okR6Seq (seq : List Nat) : Bool :=
  let cols6 := genColsStep 6 6 0 [] 0
  R6ForbTargets.all fun (row, k) =>
    (List.range 6).any fun j =>
      let c := (cols6.getD (seq.getD j 0) ([], 0)).1
      c.any fun x => decide (dist1 (row, k) (x + 10, j + 10) ≤ 2)
def dfsR6 (j c0 c1 w : Nat) (seq : List Nat) : Bool :=
  let cols6 := genColsStep 6 6 0 [] 0
  if _hj : 6 ≤ j then
    if w == 6 then okR6Seq seq.reverse else true
  else
    (List.range cols6.length).all fun c2 =>
      let col2 := cols6.getD c2 ([], 0)
      if okAdj (cols6.getD c1 ([], 0)).1 col2.1 &&
         ok2 (cols6.getD c0 ([], 0)).1 col2.1 &&
         (maxRow col2.1 ≤ j + 1) &&
         (w + col2.2 + 2 * (5 - j) ≥ 6) then
        dfsR6 (j + 1) c1 c2 (w + col2.2) (c2 :: seq)
      else true
termination_by 6 - j
lemma dfsR6_ok : dfsR6 0 0 0 0 [] = true := by decide +kernel
lemma cols6_w_le_2 : (genColsStep 6 6 0 [] 0).all (fun cw => cw.2 ≤ 2) = true := by decide
lemma r6_forbids {R : Finset (ℕ × ℕ)} (hR : PackingPairs R) (hmR : R ⊆ PT 6) (hcard : R.card = 6) :
    ∀ p ∈ R6ForbTargets, ∃ r ∈ R, dist1 p (r.1 + 10, r.2 + 10) ≤ 2 := by
  let cols6 := genColsStep 6 6 0 [] 0
  have hc := cols_complete_6
  obtain ⟨hl0, hc0, _, _⟩ := cols_head_zero hc
  have hcol_exists : ∀ j : ℕ, ∃ i : Fin cols6.length,
      (cols6[i]).1.toFinset = colAt 6 R j ∧ (cols6[i]).2 = (colAt 6 R j).card :=
    fun j => col_finset_to_idx hc (fun x hx => (mem_colAt.mp hx).2) (colAt_gap hR j)
  let idx : ℕ → Fin cols6.length
    | 0 => ⟨0, hl0⟩
    | 1 => ⟨0, hl0⟩
    | j + 2 => Classical.choose (hcol_exists j)
  have hidx_adj : ∀ k, okAdj (cols6[(idx k).1]).1 (cols6[(idx (k + 1)).1]).1 = true := by
    intro k
    have hc0' : (cols6[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx]; rw [hc0']; rfl
      | succ j =>
        apply okAdj_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 1))).1
        change (cols6[(idx (j + 2)).1]).1.toFinset = colAt 6 R j at h1
        change (cols6[(idx (j + 3)).1]).1.toFinset = colAt 6 R (j + 1) at h2
        rw [h1, h2]; exact colAt_adj hR j
  have hidx_ok2 : ∀ k, ok2 (cols6[(idx k).1]).1 (cols6[(idx (k + 2)).1]).1 = true := by
    intro k
    have hc0' : (cols6[0]).1 = [] := hc0
    cases k with
    | zero => simp only [idx]; rw [hc0']; rfl
    | succ k' =>
      cases k' with
      | zero => simp only [idx]; rw [hc0']; rfl
      | succ j =>
        apply ok2_of_finset
        have h1 := (Classical.choose_spec (hcol_exists j)).1
        have h2 := (Classical.choose_spec (hcol_exists (j + 2))).1
        change (cols6[(idx (j + 2)).1]).1.toFinset = colAt 6 R j at h1
        change (cols6[(idx (j + 4)).1]).1.toFinset = colAt 6 R (j + 2) at h2
        rw [h1, h2]; exact colAt_ok2 hR j
  have hw_le2 : ∀ j, (colAt 6 R j).card ≤ 2 := by
    intro j
    have hw := (Classical.choose_spec (hcol_exists j)).2
    have hmem : cols6[(idx (j + 2)).1] ∈ cols6 := List.getElem_mem (idx (j + 2)).2
    have hall := List.all_eq_true.mp cols6_w_le_2 _ hmem
    simp only [decide_eq_true_eq] at hall
    rw [← hw]; exact hall
  have hsc_all : sliceCount 6 R 0 6 = 6 := by
    rw [sliceCount_all_of_subset_PT (h := 6) hmR (fun p hp => by have := mem_PT.mp (hmR hp); omega), hcard]
  have hrem_le : ∀ j ≤ 6, sliceCount 6 R 0 j + 2 * (6 - j) ≥ 6 := by
    intro j hj
    have hs := sliceCount_split 6 R 0 j 6 hj
    have htail : ∀ t y0, sliceCount 6 R y0 t ≤ 2 * t := by
      intro t; induction t with
      | zero => intro y0; rw [sliceCount_zero]
      | succ t' ih =>
        intro y0; rw [sliceCount_succ]
        have := ih y0; have := hw_le2 (y0 + t'); omega
    have := htail (6 - j) (0 + j)
    omega
  have hinv : ∀ j ≤ 6, ∀ seq (hlen : seq.length = j),
      (∀ t (ht : t < j), seq.reverse[t]'(by rw [List.length_reverse, hlen]; exact ht) = (idx (t + 2)).1) →
      dfsR6 j (idx j).1 (idx (j + 1)).1 (sliceCount 6 R 0 j) seq = true := by
    intro j hj
    induction j with
    | zero =>
      intro seq hlen _
      have : seq = [] := List.eq_nil_of_length_eq_zero hlen
      subst this
      have hi0 : (idx 0).1 = 0 := rfl
      have hi1 : (idx 1).1 = 0 := rfl
      have hsc0 : sliceCount 6 R 0 0 = 0 := sliceCount_zero 6 R 0
      simp only [Nat.zero_add, hi0, hi1, hsc0]
      exact dfsR6_ok
    | succ j' ih =>
      intro seq hlen hseq
      cases seq with
      | nil => simp at hlen
      | cons c2 seq' =>
        have hlen' : seq'.length = j' := by simpa using hlen
        have hc2_eq : c2 = (idx (j' + 2)).1 := by
          have := hseq j' (by omega)
          simpa [List.reverse_cons, hlen'] using this
        have hseq' : ∀ t (ht : t < j'), seq'.reverse[t]'(by simp [hlen', ht]) = (idx (t + 2)).1 := by
          intro t ht
          have := hseq t (by omega)
          simp only [List.reverse_cons] at this
          rw [List.getElem_append_left (by simp [hlen', ht])] at this
          exact this
        have hd := ih (by omega) seq' hlen' hseq'
        unfold dfsR6 at hd
        have hne : ¬ (6 ≤ j') := by omega
        simp only [dif_neg hne, List.all_eq_true] at hd
        have hc2_lt : (idx (j' + 2)).1 < cols6.length := (idx (j' + 2)).2
        have hd_c2 := hd (idx (j' + 2)).1 (List.mem_range.mpr hc2_lt)
        have hgetD1 : cols6.getD (idx (j' + 1)).1 ([], 0) = cols6[(idx (j' + 1)).1] := by
          simp [List.getD_eq_getElem?_getD, (idx (j' + 1)).2]
        have hgetD0 : cols6.getD (idx j').1 ([], 0) = cols6[(idx j').1] := by
          simp [List.getD_eq_getElem?_getD, (idx j').2]
        have hgetD2 : cols6.getD (idx (j' + 2)).1 ([], 0) = cols6[(idx (j' + 2)).1] := by
          simp [List.getD_eq_getElem?_getD, hc2_lt]
        have hmr : maxRow (cols6[(idx (j' + 2)).1]).1 ≤ j' + 1 := by
          apply maxRow_le_of_finset
          have h1 := (Classical.choose_spec (hcol_exists j')).1
          change (cols6[(idx (j' + 2)).1]).1.toFinset = colAt 6 R j' at h1
          rw [h1]; intro x hx; rw [mem_colAt] at hx; have := mem_PT.mp (hmR hx.1); omega
        have hw := (Classical.choose_spec (hcol_exists j')).2
        change (cols6[(idx (j' + 2)).1]).2 = (colAt 6 R j').card at hw
        have hsc := sliceCount_succ 6 R 0 j'
        rw [Nat.zero_add] at hsc
        have hrem := hrem_le (j' + 1) hj
        dsimp only [cols6] at hd_c2 hgetD1 hgetD0 hgetD2 hmr hw
        rw [hgetD1, hgetD0, hgetD2] at hd_c2
        have hcond : (okAdj (cols6[(idx (j' + 1)).1]).1 (cols6[(idx (j' + 2)).1]).1 &&
            ok2 (cols6[(idx j').1]).1 (cols6[(idx (j' + 2)).1]).1 &&
            decide (maxRow (cols6[(idx (j' + 2)).1]).1 ≤ j' + 1) &&
            decide (sliceCount 6 R 0 j' + (cols6[(idx (j' + 2)).1]).2 + 2 * (5 - j') ≥ 6)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨⟨⟨hidx_adj (j' + 1), hidx_ok2 j'⟩, hmr⟩, ?_⟩
          rw [hw]; omega
        dsimp only [cols6] at hcond
        rw [if_pos hcond] at hd_c2
        rw [hw, ← hsc] at hd_c2
        rw [hc2_eq]
        exact hd_c2
  let seq := [(idx 7).1, (idx 6).1, (idx 5).1, (idx 4).1, (idx 3).1, (idx 2).1]
  have hd6 := hinv 6 le_rfl seq rfl (by
    intro t ht
    have ht_cases : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases ht_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
  unfold dfsR6 at hd6
  rw [dif_pos le_rfl, hsc_all] at hd6
  simp only [beq_self_eq_true, ↓reduceIte] at hd6
  intro p hp
  simp only [okR6Seq, List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq] at hd6
  obtain ⟨j, hj, x, hx, hdist⟩ := hd6 p hp
  have hget : seq.reverse.getD j 0 = (idx (j + 2)).1 := by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [hget] at hx
  have hgetD : cols6.getD (idx (j + 2)).1 ([], 0) = cols6[(idx (j + 2)).1] := by
    simp [List.getD_eq_getElem?_getD, (idx (j + 2)).2]
  dsimp only [cols6] at hgetD
  rw [hgetD] at hx
  have h1 := (Classical.choose_spec (hcol_exists j)).1
  change (cols6[(idx (j + 2)).1]).1.toFinset = colAt 6 R j at h1
  have hx' : x ∈ colAt 6 R j := by rw [← h1, List.mem_toFinset]; exact hx
  exact ⟨(x, j), (mem_colAt.mp hx').1, hdist⟩
lemma card_le_packNum {S P : Finset (ℕ × ℕ)} (hPS : P ⊆ S) (hP : PackingPairs P) :
    P.card ≤ packNum S :=
  le_csSup ⟨S.card, by rintro k ⟨Q, hQS, _, rfl⟩; exact Finset.card_le_card hQS⟩ ⟨P, hPS, hP, rfl⟩
lemma pt_short_le {r : ℕ} (hr : r ≤ 6) {R : Finset (ℕ × ℕ)} (hR : PackingPairs R) (hmR : R ⊆ PT r) :
    R.card ≤ v25Cap r + 2 * r - 60 := by
  have hsc := sliceCount_all_of_subset_PT (h := 10) hmR (fun p hp => by have := mem_PT.mp (hmR hp); omega)
  have hle := t10_le_short R hR hmR (by omega)
  omega
lemma upper_m_of_checks {m w target : ℕ} (hm16 : 16 ≤ m) (hm26 : m ≤ 26)
    (hw : w = m - 10)
    (pt ft : Trie3)
    (hpat : checkPatTrieMF2 edgeStructs m pt = true)
    (hp2f : checkPatToForb pt ft w = true)
    (hq_no10 : checkQTrieF w target false ft = true)
    (htop_ub : packNum (PT w) ≤ a_pap w)
    (hsplit_case : ∀ Q ⊆ PT w, PackingPairs Q → Q.card = a_pap w →
      (Q.filter fun q => q.1 < 10).card ≥ target ∨
      (m = 26 ∧ checkQTrieF 16 23 true ft = true ∧
        (Q.filter fun q => q.1 < 10).card = 23 ∧
        (∀ k, 9 ≤ k → k < 16 → 9 ∉ colAt 10 Q k) ∧ 8 ∉ colAt 10 Q 10))
    (harith : a_pap m + 1 - a_pap w = 2 * m - 8) :
    packNum (PT m) ≤ a_pap m := by
  subst hw
  apply packNum_le_of
  intro P hmP hP
  by_contra hgt
  push Not at hgt
  obtain ⟨P', hP'P, hP'card⟩ := Finset.exists_subset_card_eq hgt
  have hmP' : P' ⊆ PT m := Finset.Subset.trans hP'P hmP
  have hP' : PackingPairs P' := packingPairs_subset hP'P hP
  have hlt10_le := lt10_le_2m_sub_8 hm16 hm26 hP' hmP'
  have hcard_split := card_eq_sliceCount_add_top hmP' (h := 10)
  obtain ⟨hQsub, hQP, hQcard⟩ := shiftTop10_props hmP' hP'
  have hQ_le : (shiftTop10 P').card ≤ a_pap (m - 10) :=
    le_trans (card_le_packNum hQsub hQP) htop_ub
  have hQ_ge : (shiftTop10 P').card ≥ a_pap (m - 10) := by omega
  have hQ_eq : (shiftTop10 P').card = a_pap (m - 10) := le_antisymm hQ_le hQ_ge
  have hlt10_eq : sliceCount 10 P' 0 m = 2 * m - 8 := by omega
  have hmem_pt := pat_mem_of_lt10_eq hm16 hm26 pt hpat hP' hmP' hlt10_eq
  have hmem_all := memTrie_allPaths pt _ hmem_pt
  simp only [checkPatToForb, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hp2f
  have hmem_ft := (hp2f _ hmem_all).2
  have hfb_len := patToForb_patList_len m P' hm16
  have hfb := forb_respected hmP' hP' hm16
  have hsc_lt10 : sliceCount 10 (shiftTop10 P') 0 (m - 10) = ((shiftTop10 P').filter fun q => q.1 < 10).card := by
    unfold sliceCount
    congr 1; ext q
    simp only [Finset.mem_filter]
    constructor
    · intro h; exact ⟨h.1, h.2.1⟩
    · intro h; have := mem_PT.mp (hQsub h.1); exact ⟨h.1, h.2, Nat.zero_le _, by omega⟩
  rcases hsplit_case (shiftTop10 P') hQsub hQP hQ_eq with hge_tgt | ⟨rfl, hq23, h23, h9s, h8s⟩
  · have hlt := dfsQB_sound (by omega) (by omega) hq_no10 hQP hQsub
      _ hmem_ft hfb_len hfb (fun h => by cases h)
    omega
  · have hlt := dfsQB_sound (by omega) (by omega) hq23 hQP hQsub
      _ hmem_ft hfb_len hfb (fun _ => ⟨h9s, fun _ => h8s⟩)
    rw [show (26 - 10 : ℕ) = 16 from rfl] at hsc_lt10
    omega
private lemma filter_lt10_card_eq_sliceCount {w : ℕ} {Q : Finset (ℕ × ℕ)} (hQw : Q ⊆ PT w) :
    (Q.filter fun q => q.1 < 10).card = sliceCount 10 Q 0 w := by
  unfold sliceCount; congr 1; ext q
  simp only [Finset.mem_filter]
  constructor
  · intro h; have := mem_PT.mp (hQw h.1); exact ⟨h.1, h.2, Nat.zero_le _, by omega⟩
  · intro h; exact ⟨h.1, h.2.1⟩
private lemma upper_le25 (m target : ℕ) (hm16 : 16 ≤ m) (hm25 : m ≤ 25) (pt ft : Trie3)
    (hpat : checkPatTrieMF2 edgeStructs m pt = true)
    (hp2f : checkPatToForb pt ft (m - 10) = true)
    (hqq : checkQTrieF (m - 10) target false ft = true)
    (htarg : if m ≤ 20 then a_pap (m - 10) ≥ target else a_pap (m - 10) - (v25Cap (m - 20) + 2 * (m - 20) - 60) ≥ target)
    (harith : a_pap m + 1 - a_pap (m - 10) = 2 * m - 8) :
    packNum (PT m) ≤ a_pap m := by
  refine upper_m_of_checks hm16 (by omega) rfl pt ft hpat hp2f hqq
    (upper_1_to_15 (m - 10) (by omega) (by omega)) ?_ harith
  intro Q hQw hQ hQcard
  left
  have hcs := card_eq_sliceCount_add_top hQw (h := 10)
  obtain ⟨R, hRsub, hR, hRcard⟩ := split_PT_by_row hQw (h := 10) hQ
  have hQlt := filter_lt10_card_eq_sliceCount hQw
  by_cases hm20' : m ≤ 20
  · simp only [hm20', ↓reduceIte] at htarg
    have hRemp : R = ∅ := by
      ext r; simp only [Finset.notMem_empty, iff_false]
      intro hr; have := mem_PT.mp (hRsub hr); omega
    have hR0 : (Q.filter fun q => 10 ≤ q.1).card = 0 := by rw [← hRcard, hRemp, Finset.card_empty]
    omega
  · simp only [hm20', ↓reduceIte] at htarg
    have : m - 10 - 10 = m - 20 := by omega
    rw [this] at hRsub
    have hR_le := pt_short_le (by omega) hR hRsub
    omega
private lemma band_l {a b : Bool} (h : (a && b) = true) : a = true := ((Bool.and_eq_true _ _).mp h).1
private lemma band_r {a b : Bool} (h : (a && b) = true) : b = true := ((Bool.and_eq_true _ _).mp h).2
lemma upper_16_to_26 : ∀ m, 16 ≤ m → m ≤ 26 → packNum (PT m) ≤ a_pap m := by
  have hp : checkAllPat = true := pat_all_ok
  have hf : checkAllP2F = true := p2f_all_ok
  have hq : checkAllQ = true := q_all_ok
  dsimp only [checkAllPat] at hp
  dsimp only [checkAllP2F] at hf
  dsimp only [checkAllQ] at hq
  have hp26 := band_r hp; have hp25r := band_l hp
  have hp25 := band_r hp25r; have hp24r := band_l hp25r
  have hp24 := band_r hp24r; have hp23r := band_l hp24r
  have hp23 := band_r hp23r; have hp22r := band_l hp23r
  have hp22 := band_r hp22r; have hp21r := band_l hp22r
  have hp21 := band_r hp21r; have hp20r := band_l hp21r
  have hp20 := band_r hp20r; have hp19r := band_l hp20r
  have hp19 := band_r hp19r; have hp18r := band_l hp19r
  have hp18 := band_r hp18r; have hp17r := band_l hp18r
  have hp17 := band_r hp17r; have hp16 := band_l hp17r
  have hf26 := band_r hf; have hf25r := band_l hf
  have hf25 := band_r hf25r; have hf24r := band_l hf25r
  have hf24 := band_r hf24r; have hf23r := band_l hf24r
  have hf23 := band_r hf23r; have hf22r := band_l hf23r
  have hf22 := band_r hf22r; have hf21r := band_l hf22r
  have hf21 := band_r hf21r; have hf20r := band_l hf21r
  have hf20 := band_r hf20r; have hf19r := band_l hf20r
  have hf19 := band_r hf19r; have hf18r := band_l hf19r
  have hf18 := band_r hf18r; have hf17r := band_l hf18r
  have hf17 := band_r hf17r; have hf16 := band_l hf17r
  have hq26e := band_r hq; have hq26nr := band_l hq
  have hq26n := band_r hq26nr; have hq25r := band_l hq26nr
  have hq25 := band_r hq25r; have hq24r := band_l hq25r
  have hq24 := band_r hq24r; have hq23r := band_l hq24r
  have hq23 := band_r hq23r; have hq22r := band_l hq23r
  have hq22 := band_r hq22r; have hq21r := band_l hq22r
  have hq21 := band_r hq21r; have hq20r := band_l hq21r
  have hq20 := band_r hq20r; have hq19r := band_l hq20r
  have hq19 := band_r hq19r; have hq18r := band_l hq19r
  have hq18 := band_r hq18r; have hq17r := band_l hq18r
  have hq17 := band_r hq17r; have hq16 := band_l hq17r
  have h16 : packNum (PT 16) ≤ a_pap 16 :=
    upper_le25 16 6 (by omega) (by omega) patTrie16 forbTrie16 hp16 hf16 hq16 (by decide) (by decide)
  have h17 : packNum (PT 17) ≤ a_pap 17 :=
    upper_le25 17 7 (by omega) (by omega) patTrie17 forbTrie17 hp17 hf17 hq17 (by decide) (by decide)
  have h18 : packNum (PT 18) ≤ a_pap 18 :=
    upper_le25 18 9 (by omega) (by omega) patTrie18 forbTrie18 hp18 hf18 hq18 (by decide) (by decide)
  have h19 : packNum (PT 19) ≤ a_pap 19 :=
    upper_le25 19 11 (by omega) (by omega) patTrie19 forbTrie19 hp19 hf19 hq19 (by decide) (by decide)
  have h20 : packNum (PT 20) ≤ a_pap 20 :=
    upper_le25 20 13 (by omega) (by omega) patTrie20 forbTrie20 hp20 hf20 hq20 (by decide) (by decide)
  have h21 : packNum (PT 21) ≤ a_pap 21 :=
    upper_le25 21 14 (by omega) (by omega) patTrie21 forbTrie21 hp21 hf21 hq21 (by decide) (by decide)
  have h22 : packNum (PT 22) ≤ a_pap 22 :=
    upper_le25 22 16 (by omega) (by omega) patTrie22 forbTrie22 hp22 hf22 hq22 (by decide) (by decide)
  have h23 : packNum (PT 23) ≤ a_pap 23 :=
    upper_le25 23 18 (by omega) (by omega) patTrie23 forbTrie23 hp23 hf23 hq23 (by decide) (by decide)
  have h24 : packNum (PT 24) ≤ a_pap 24 :=
    upper_le25 24 20 (by omega) (by omega) patTrie24 forbTrie24 hp24 hf24 hq24 (by decide) (by decide)
  have h25 : packNum (PT 25) ≤ a_pap 25 :=
    upper_le25 25 22 (by omega) (by omega) patTrie25 forbTrie25 hp25 hf25 hq25 (by decide) (by decide)
  have h26 : packNum (PT 26) ≤ a_pap 26 := by
    refine upper_m_of_checks (m := 26) (w := 16) (target := 24) (by omega) (by omega) rfl
      patTrie26 forbTrie26 hp26 hf26 hq26n h16 ?_ (by decide)
    intro Q hQw hQ hQcard
    have hcs := card_eq_sliceCount_add_top hQw (h := 10)
    obtain ⟨hRsub, hR, hRcard⟩ := shiftTop10_props hQw hQ
    let R := shiftTop10 Q
    have hRsub' : R ⊆ PT 6 := by simpa [R] using hRsub
    have hQlt := filter_lt10_card_eq_sliceCount hQw
    have hRub := upper_1_to_15 6 (by omega) (by omega)
    have hR_le : R.card ≤ 6 := by
      have ha6 : a_pap 6 = 6 := by decide
      rw [← ha6]
      exact le_trans (card_le_packNum hRsub' hR) hRub
    have ha16 : a_pap 16 = 29 := by decide
    rw [ha16] at hQcard
    have hRcard' : R.card = (Q.filter fun q => 10 ≤ q.1).card := hRcard
    by_cases hR6 : R.card = 6
    · right
      refine ⟨rfl, hq26e, by omega, ?_, ?_⟩
      · intro k hk9 hk16 h9mem
        have hpt_mem : (9, k) ∈ R6ForbTargets := by
          have : k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        obtain ⟨r, hrR, hdist⟩ := r6_forbids hR hRsub' hR6 (9, k) hpt_mem
        have hq_r : (r.1 + 10, r.2 + 10) ∈ Q := (shiftTop10_mem hQw).mp hrR
        have hq_9k : (9, k) ∈ Q := (mem_colAt.mp h9mem).1
        have hd := hQ _ hq_9k _ hq_r (fun heq => by cases heq)
        simp only [dist1] at hd hdist; omega
      · intro h8mem
        obtain ⟨r, hrR, hdist⟩ := r6_forbids hR hRsub' hR6 (8, 10) (by decide)
        have hq_r : (r.1 + 10, r.2 + 10) ∈ Q := (shiftTop10_mem hQw).mp hrR
        have hq_810 : (8, 10) ∈ Q := (mem_colAt.mp h8mem).1
        have hd := hQ _ hq_810 _ hq_r (fun heq => by cases heq)
        simp only [dist1] at hd hdist; omega
    · left; omega
  intro m hm16 hm26
  have hm_cases : m = 16 ∨ m = 17 ∨ m = 18 ∨ m = 19 ∨ m = 20 ∨
                  m = 21 ∨ m = 22 ∨ m = 23 ∨ m = 24 ∨ m = 25 ∨ m = 26 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
end Stage3

namespace Stage4
open Stage2 Stage3
def h10_0Vec : Vec64 (Vec64 Nat) := (Vec64.ofList (Vec64.ofList 0 []) [(Vec64.ofList 0 [2,1,1,1,1,0,1,1,0,1,0,0,0,1,0,0,1,0,0,1,1,0,1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,0,
  0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,0,0,0,1,0,1,0,0,1,0,0,0,1,0,0,0,
  0,0,1,0,0,0,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,
  0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,
  0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList
  0 [2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,
  0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0]),(Vec64.ofList 0 [2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,
  0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,1,1,1,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (Vec64.ofList 0 [2,0,0,0,1,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,1,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,1,1,
  1,0,1,1,0,1,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,0,0,0,1,0,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (Vec64.ofList 0 [2,1,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,0,0,0,0,0,0,0,0,0,
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (Vec64.ofList 0 [1,1,1,1,1,0,1,0,0,1,0,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,1,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,0,0,0,1,0,0,0,
  1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])])
def h5_0Vec : Vec64 (Vec64 Nat) := (Vec64.ofList (Vec64.ofList 0 []) [(Vec64.ofList 0 [1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,
  0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList
  0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0]),(Vec64.ofList 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,
  1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (Vec64.ofList 0 [1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,
  1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (Vec64.ofList 0 [1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),
  (Vec64.ofList 0 [1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,1,1,0,1,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,1,1,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(Vec64.ofList 0 [1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0])])
def w5Vec : Vec64 Nat := (Vec64.ofList 0 [0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,2,2,2,2,1,1,1,1,1,1,1,1,1,2,2,2,2,2,2,2,2,2,2])
def matGet (m : Vec64 (Vec64 Nat)) (a b : Nat) : Nat :=
  Vec64.get (Vec64.get m (a / 8) (a % 8)) (b / 8) (b % 8)
def w10Fast (c : Nat) : Nat := (metaFast c).w
def w5Fast (c : Nat) : Nat := Vec64.get w5Vec (c / 8) (c % 8)
lemma w5Match_ok :
    (List.range 60).all (fun c =>
      decide (w5Fast c = ((colL10 c).filter (· < 5)).length)) = true := by
  decide +kernel
lemma colL10_nodup_ok :
    (List.range 60).all (fun c => decide (colL10 c).Nodup) = true := by
  decide +kernel
lemma colL10_eq {c : Nat} (hc : c < 60) :
    colL10 c = ((genColsStep 10 10 0 [] 0)[c]'(by rw [cols10_len]; exact hc)).1 := by
  dsimp only [colL10, cols10Vec]
  rw [vec64_get_table ([], 0) (genColsStep 10 10 0 [] 0) (by rw [cols10_len]; omega) c
    (by rw [cols10_len]; exact hc)]
  simp [List.getD_eq_getElem?_getD, cols10_len, hc]
lemma colL10_nodup {c : Nat} (hc : c < 60) : (colL10 c).Nodup := by
  have h := colL10_nodup_ok
  rw [List.all_eq_true] at h
  exact decide_eq_true_eq.mp (h c (List.mem_range.mpr hc))
lemma w5Fast_eq {c : Nat} (hc : c < 60) :
    w5Fast c = ((colL10 c).filter (· < 5)).length := by
  have h := w5Match_ok
  rw [List.all_eq_true] at h
  exact decide_eq_true_eq.mp (h c (List.mem_range.mpr hc))
def checkH0 (m : Vec64 (Vec64 Nat)) (w : Nat → Nat) (cost : Nat) : Bool :=
  (List.range 60).all fun a =>
    (Vec64.get adjVec10 (a / 8) (a % 8)).all fun b =>
      (Vec64.get adjVec10 (b / 8) (b % 8)).all fun c =>
        if ok2Fast a c then
          decide (w c + matGet m b c ≤ matGet m a b + cost)
        else true
lemma h10_0_ok : checkH0 h10_0Vec w10Fast 2 = true := by decide +kernel
lemma h5_0_ok : checkH0 h5_0Vec w5Fast 1 = true := by decide +kernel
def stepMat (m : Vec64 (Vec64 Nat)) (w : Nat → Nat) (triLimit : Nat) : Vec64 (Vec64 Nat) :=
  Vec64.ofList (Vec64.ofList 0 []) <| (List.range 60).map fun a =>
    Vec64.ofList 0 <| (List.range 60).map fun b =>
      (Vec64.get adjVec10 (b / 8) (b % 8)).foldl (fun best c =>
        if ok2Fast a c && (triLimit ≥ 10 || (metaFast c).mr ≤ triLimit + 1) then
          Nat.max best (w c + matGet m b c)
        else best) 0
def stepN (k : Nat) (m : Vec64 (Vec64 Nat)) (w : Nat → Nat) : Vec64 (Vec64 Nat) :=
  match k with
  | 0 => m
  | k + 1 => stepMat (stepN k m w) w 10
def h10_9Vec : Vec64 (Vec64 Nat) := stepN 9 h10_0Vec w10Fast
def h10_12Vec : Vec64 (Vec64 Nat) := stepN 3 h10_9Vec w10Fast
def h5_12Vec : Vec64 (Vec64 Nat) := stepN 12 h5_0Vec w5Fast
lemma h10_9_ok : (List.range 60).all (fun a =>
    (Vec64.get adjVec10 (a / 8) (a % 8)).all fun b =>
      decide (matGet h10_9Vec a b ≤ 18)) = true := by
  decide +kernel
def buildUgo (w : Nat → Nat) : Nat → Vec64 (Vec64 Nat) → List (Vec64 (Vec64 Nat)) → List (Vec64 (Vec64 Nat))
  | 0, cur, acc =>
    let nxt := stepMat cur w 0
    nxt :: acc
  | s + 1, cur, acc =>
    let nxt := stepMat cur w (s + 1)
    buildUgo w s nxt (nxt :: acc)
def u10List : List (Vec64 (Vec64 Nat)) := buildUgo w10Fast 14 h10_12Vec [h10_12Vec]
def u5List : List (Vec64 (Vec64 Nat)) := buildUgo w5Fast 14 h5_12Vec [h5_12Vec]
def validBots : List (List (Nat × Nat)) := [[(5,7),(7,8),(9,9),(6,10),(8,11),(5,12),(7,13),(9,14)],[(6,6),(7,8),(9,9),(6,10),(8,11),(5,12),(7,13),(9,14)],[(5,6),(6,8),(9,9),(7,10),(5,11),(8,12),(6,
  13),(9,14)],[(5,6),(7,7),(9,9),(7,10),(5,11),(8,12),(6,13),(9,14)],[(6,6),(7,8),(9,9),(5,10),(7,11),(9,12),(6,13),(8,14)],[(7,7),(5,8),(8,9),(6,10),(9,11),(7,12),(5,13),(8,14)],[(6,6),(7,8),(9,9),(5,
  10),(8,11),(6,12),(9,13),(7,14)],[(6,6),(5,8),(7,9),(9,10),(6,11),(8,12),(5,13),(7,14)],[(6,6),(8,8),(5,8),(9,10),(6,11),(8,12),(5,13),(7,14)],[(6,6),(8,8),(6,9),(9,10),(5,11),(7,12),(9,13),(6,14)],
  [(5,7),(8,8),(6,9),(9,10),(7,11),(5,12),(8,13),(6,14)],[(6,6),(8,8),(6,9),(9,10),(7,11),(5,12),(8,13),(6,14)],[(6,7),(8,8),(5,9),(7,10),(9,11),(6,12),(8,13),(5,14)],[(6,6),(7,8),(5,9),(8,10),(6,11),
  (9,12),(7,13),(5,14)],[(6,6),(7,8),(9,9),(5,9),(6,11),(9,12),(7,13),(5,14)]]
def validPairs : List (List (Nat × Nat) × List (Nat × Nat)) := [([(5,7),(7,8),(9,9),(6,10),(8,11),(5,12),(7,13),(9,14)],[(5,5),(7,7),(5,8),(9,9),(6,10),(8,11),(5,12),(7,13),(9,14)]),([(6,6),(7,8),(9,
  9),(6,10),(8,11),(5,12),(7,13),(9,14)],[(5,5),(7,7),(5,8),(9,9),(6,10),(8,11),(5,12),(7,13),(9,14)]),([(5,6),(6,8),(9,9),(7,10),(5,11),(8,12),(6,13),(9,14)],[(5,5),(7,7),(5,8),(9,9),(7,10),(5,11),(8,
  12),(6,13),(9,14)]),([(5,6),(7,7),(9,9),(7,10),(5,11),(8,12),(6,13),(9,14)],[(5,5),(7,7),(5,8),(9,9),(7,10),(5,11),(8,12),(6,13),(9,14)]),([(6,6),(7,8),(9,9),(5,10),(7,11),(9,12),(6,13),(8,14)],[(5,
  5),(7,7),(5,8),(9,9),(7,10),(5,11),(9,12),(6,13),(8,14)]),([(7,7),(5,8),(8,9),(6,10),(9,11),(7,12),(5,13),(8,14)],[(5,5),(7,7),(5,8),(8,9),(6,10),(9,11),(7,12),(5,13),(8,14)]),([(6,6),(7,8),(9,9),(5,
  10),(8,11),(6,12),(9,13),(7,14)],[(5,5),(6,7),(8,8),(5,9),(9,10),(7,11),(5,12),(9,13),(7,14)]),([(6,6),(5,8),(7,9),(9,10),(6,11),(8,12),(5,13),(7,14)],[(5,5),(6,7),(8,8),(5,9),(9,10),(6,11),(8,12),(5,
  13),(7,14)]),([(6,6),(8,8),(5,8),(9,10),(6,11),(8,12),(5,13),(7,14)],[(5,5),(6,7),(8,8),(5,9),(9,10),(6,11),(8,12),(5,13),(7,14)]),([(6,6),(8,8),(6,9),(9,10),(5,11),(7,12),(9,13),(6,14)],[(5,5),(6,7),
  (8,8),(5,9),(9,10),(7,11),(5,12),(9,13),(6,14)]),([(5,7),(8,8),(6,9),(9,10),(7,11),(5,12),(8,13),(6,14)],[(5,5),(6,7),(8,8),(5,9),(9,10),(7,11),(5,12),(8,13),(6,14)]),([(6,6),(8,8),(6,9),(9,10),(7,
  11),(5,12),(8,13),(6,14)],[(5,5),(6,7),(8,8),(5,9),(9,10),(7,11),(5,12),(8,13),(6,14)]),([(6,7),(8,8),(5,9),(7,10),(9,11),(6,12),(8,13),(5,14)],[(5,5),(6,7),(8,8),(5,9),(7,10),(9,11),(6,12),(8,13),(5,
  14)]),([(6,6),(7,8),(5,9),(8,10),(6,11),(9,12),(7,13),(5,14)],[(5,5),(7,7),(5,8),(9,9),(7,10),(5,11),(9,12),(7,13),(5,14)]),([(6,6),(7,8),(9,9),(5,9),(6,11),(9,12),(7,13),(5,14)],[(5,5),(7,7),(5,8),
  (9,9),(7,10),(5,11),(9,12),(7,13),(5,14)])]
def boxOfColsGo (y : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | c :: rest => ((colL10 c).filter (5 ≤ ·)).map (fun x => (x, y)) ++ boxOfColsGo (y + 1) rest
def boxOfCols (cols : List Nat) : List (Nat × Nat) :=
  boxOfColsGo 5 cols
def dfsCheck (step a b s10 s5 : Nat) (cols5_14 : List Nat)
    (u10 : List (Vec64 (Vec64 Nat))) (u5 : List (Vec64 (Vec64 Nat))) : Bool :=
  match u10, u5 with
  | m10 :: r10, m5 :: r5 =>
    if s10 + matGet m10 a b < 46 then true
    else if s5 + matGet m5 a b < 26 then true
    else if step == 15 then
      validBots.contains (boxOfCols cols5_14.reverse)
    else
      (Vec64.get adjVec10 (b / 8) (b % 8)).all fun c =>
        if ok2Fast a c && (step ≥ 10 || (metaFast c).mr ≤ step + 1) then
          let ncols := if step ≥ 5 then c :: cols5_14 else cols5_14
          dfsCheck (step + 1) b c (s10 + w10Fast c) (s5 + w5Fast c) ncols r10 r5
        else true
  | _, _ => false
lemma dfsCheck_ok : dfsCheck 0 0 0 0 0 [] u10List u5List = true := by decide +kernel
def boxPt (p : Nat × Nat) : Bool :=
  decide (5 ≤ p.1 ∧ p.1 ≤ 9 ∧ p.1 ≤ p.2 ∧ p.2 ≤ 14)
def outExtPt (q : Nat × Nat) : Bool :=
  decide (5 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ 16 ∧ (9 < q.1 ∨ 14 < q.2))
def outExtList : List (Nat × Nat) :=
  (List.range 17).flatMap fun y =>
    (List.range 17).filterMap fun x =>
      if outExtPt (x, y) then some (x, y) else none
def pairValid (pr : List (Nat × Nat) × List (Nat × Nat)) : Bool :=
  decide (pr.2.length = pr.1.length + 1) &&
  decide pr.1.Nodup &&
  decide pr.2.Nodup &&
  pr.2.all boxPt &&
  pr.2.all (fun p => pr.2.all (fun q => decide (p = q ∨ 3 ≤ dist1 p q))) &&
  outExtList.all (fun q =>
    pr.1.any (fun b => decide (dist1 b q < 3)) ||
    pr.2.all (fun p => decide (3 ≤ dist1 p q)))
lemma pairs_ok : validPairs.all pairValid = true := by decide +kernel
lemma bots_match_ok : validPairs.map Prod.fst = validBots := by decide +kernel
lemma foldl_max_ge {α : Type} (P : α → Bool) (f : α → Nat) :
    ∀ (xs : List α) (init : Nat) {c : α}, c ∈ xs → P c = true →
      f c ≤ xs.foldl (fun best x => if P x then Nat.max best (f x) else best) init := by
  intro xs
  induction xs with
  | nil => intro init c hc; cases hc
  | cons x rest ih =>
    intro init c hc hPc
    simp only [List.foldl_cons]
    have hfold_ge_init : ∀ (ys : List α) (i : Nat),
        i ≤ ys.foldl (fun best z => if P z then Nat.max best (f z) else best) i := by
      intro ys
      induction ys with
      | nil => intro i; exact le_rfl
      | cons y ys ihy =>
        intro i
        simp only [List.foldl_cons]
        have h1 : i ≤ (if P y then Nat.max i (f y) else i) := by
          split_ifs
          · exact Nat.le_max_left i (f y)
          · exact le_rfl
        exact h1.trans (ihy _)
    rcases List.mem_cons.mp hc with rfl | hcre
    · have h1 : f c ≤ (if P c then Nat.max init (f c) else init) := by
        rw [if_pos hPc]; exact Nat.le_max_right init (f c)
      exact h1.trans (hfold_ge_init rest _)
    · exact ih _ hcre hPc
lemma vec64_get_ofList_map {α : Type} (d : α) (f : Nat → α) {i : Nat} (hi : i < 60) :
    Vec64.get (Vec64.ofList d ((List.range 60).map f)) (i / 8) (i % 8) = f i := by
  rw [vec64_get_table d ((List.range 60).map f) (by simp) i (by simp [hi])]
  simp [List.getD_eq_getElem?_getD, hi]
lemma matGet_stepMat_ge (m : Vec64 (Vec64 Nat)) (w : Nat → Nat) (triLimit : Nat)
    {a b c : Nat} (ha : a < 60) (hb : b < 60)
    (hcb : c ∈ Vec64.get adjVec10 (b / 8) (b % 8))
    (hok2 : ok2Fast a c = true)
    (htri : triLimit ≥ 10 ∨ (metaFast c).mr ≤ triLimit + 1) :
    w c + matGet m b c ≤ matGet (stepMat m w triLimit) a b := by
  dsimp only [matGet, stepMat]
  rw [vec64_get_ofList_map (Vec64.ofList 0 []) _ ha]
  rw [vec64_get_ofList_map 0 _ hb]
  apply foldl_max_ge
    (P := fun x => ok2Fast a x && (decide (triLimit ≥ 10) || decide ((metaFast x).mr ≤ triLimit + 1)))
    (f := fun x => w x + Vec64.get (Vec64.get m (b / 8) (b % 8)) (x / 8) (x % 8))
  · exact hcb
  · simp only [Bool.and_eq_true, hok2, true_and, Bool.or_eq_true, decide_eq_true_eq]
    exact htri
lemma adjVec10_symm {a b : Nat} (ha : a < 60) (hb : b < 60)
    (hadj : okAdj ((genColsStep 10 10 0 [] 0)[a]'(by rw [cols10_len]; exact ha)).1
                  ((genColsStep 10 10 0 [] 0)[b]'(by rw [cols10_len]; exact hb)).1 = true) :
    b ∈ Vec64.get adjVec10 (a / 8) (a % 8) := by
  apply adjVec10_mem hb ha
  dsimp only [okAdj] at hadj ⊢
  simp only [List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hadj ⊢
  intro y hy x hx
  rcases hadj x hx y hy with h | h <;> omega
lemma bound_walk_0 (m0 : Vec64 (Vec64 Nat)) (w : Nat → Nat) (cost : Nat)
    (hm0 : checkH0 m0 w cost = true)
    (idx : Nat → Fin 60)
    (hadj : ∀ k, okAdj ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                       ((genColsStep 10 10 0 [] 0)[(idx (k + 1)).1]'(by rw [cols10_len]; exact (idx (k + 1)).2)).1 = true)
    (hok2 : ∀ k, ok2 ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                     ((genColsStep 10 10 0 [] 0)[(idx (k + 2)).1]'(by rw [cols10_len]; exact (idx (k + 2)).2)).1 = true) :
    ∀ t k, (∑ j ∈ Finset.range t, w (idx (k + 2 + j)).1) ≤ cost * t + matGet m0 (idx k).1 (idx (k + 1)).1 := by
  intro t
  induction t with
  | zero => intro k; simp
  | succ t ih =>
    intro k
    rw [Finset.sum_range_succ']
    have hih := ih (k + 1)
    have hstep : w (idx (k + 2)).1 + matGet m0 (idx (k + 1)).1 (idx (k + 2)).1 ≤
        matGet m0 (idx k).1 (idx (k + 1)).1 + cost := by
      have hm := hm0
      simp only [checkH0, List.all_eq_true] at hm
      have h1 := hm (idx k).1 (List.mem_range.mpr (idx k).2)
      have hb := adjVec10_symm (idx k).2 (idx (k + 1)).2 (hadj k)
      have h2 := h1 (idx (k + 1)).1 hb
      have hc := adjVec10_symm (idx (k + 1)).2 (idx (k + 2)).2 (hadj (k + 1))
      have h3 := h2 (idx (k + 2)).1 hc
      have hok : ok2Fast (idx k).1 (idx (k + 2)).1 = true := by
        rw [ok2Fast_eq (idx k).2 (idx (k + 2)).2]; exact hok2 k
      simp only [hok, ↓reduceIte, decide_eq_true_eq] at h3
      exact h3
    simp only [Nat.add_zero] at *
    have hsum_eq : ∑ j ∈ Finset.range t, w (idx (k + 1 + 2 + j)).1 =
        ∑ j ∈ Finset.range t, w (idx (k + 2 + (j + 1))).1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show k + 1 + 2 + j = k + 2 + (j + 1) from by omega]
    rw [hsum_eq] at hih
    have hm_mul : cost * (t + 1) = cost * t + cost := by ring
    rw [hm_mul]
    linarith
lemma bound_walk_step (m : Vec64 (Vec64 Nat)) (w : Nat → Nat) (cost t0 off : Nat)
    (idx : Nat → Fin 60)
    (hadj : ∀ k, okAdj ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                       ((genColsStep 10 10 0 [] 0)[(idx (k + 1)).1]'(by rw [cols10_len]; exact (idx (k + 1)).2)).1 = true)
    (hok2 : ∀ k, ok2 ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                     ((genColsStep 10 10 0 [] 0)[(idx (k + 2)).1]'(by rw [cols10_len]; exact (idx (k + 2)).2)).1 = true)
    (hm : ∀ t k, t0 ≤ t → (∑ j ∈ Finset.range t, w (idx (k + 2 + j)).1) + off ≤
        cost * t + matGet m (idx k).1 (idx (k + 1)).1) :
    ∀ t k, t0 + 1 ≤ t → (∑ j ∈ Finset.range t, w (idx (k + 2 + j)).1) + (off + cost) ≤
        cost * t + matGet (stepMat m w 10) (idx k).1 (idx (k + 1)).1 := by
  intro t k ht
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  have hih := hm t' (k + 1) (by omega)
  rw [Finset.sum_range_succ']
  have hsum_eq : ∑ j ∈ Finset.range t', w (idx (k + 1 + 2 + j)).1 =
      ∑ j ∈ Finset.range t', w (idx (k + 2 + (j + 1))).1 :=
    Finset.sum_congr rfl fun j _ => by rw [show k + 1 + 2 + j = k + 2 + (j + 1) from by omega]
  rw [hsum_eq] at hih
  have hstep := matGet_stepMat_ge m w 10 (idx k).2 (idx (k + 1)).2
    (adjVec10_symm (idx (k + 1)).2 (idx (k + 2)).2 (hadj (k + 1)))
    (by rw [ok2Fast_eq (idx k).2 (idx (k + 2)).2]; exact hok2 k)
    (Or.inl le_rfl)
  simp only [Nat.add_zero]
  have hm_mul : cost * (t' + 1) = cost * t' + cost := by ring
  rw [hm_mul]
  linarith
lemma bound_stepN (n : Nat) (m0 : Vec64 (Vec64 Nat)) (w : Nat → Nat) (cost t0 off : Nat)
    (idx : Nat → Fin 60)
    (hadj : ∀ k, okAdj ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                       ((genColsStep 10 10 0 [] 0)[(idx (k + 1)).1]'(by rw [cols10_len]; exact (idx (k + 1)).2)).1 = true)
    (hok2 : ∀ k, ok2 ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                     ((genColsStep 10 10 0 [] 0)[(idx (k + 2)).1]'(by rw [cols10_len]; exact (idx (k + 2)).2)).1 = true)
    (hm0 : ∀ t k, t0 ≤ t → (∑ j ∈ Finset.range t, w (idx (k + 2 + j)).1) + off ≤
        cost * t + matGet m0 (idx k).1 (idx (k + 1)).1) :
    ∀ t k, t0 + n ≤ t → (∑ j ∈ Finset.range t, w (idx (k + 2 + j)).1) + (off + cost * n) ≤
        cost * t + matGet (stepN n m0 w) (idx k).1 (idx (k + 1)).1 := by
  induction n with
  | zero =>
    intro t k ht
    dsimp only [stepN]
    have h0 := hm0 t k (by omega)
    simpa [Nat.mul_zero, Nat.add_zero] using h0
  | succ n ih =>
    intro t k ht
    have hstep := bound_walk_step (stepN n m0 w) w cost (t0 + n) (off + cost * n) idx hadj hok2 ih t k (by omega)
    dsimp only [stepN]
    rw [show off + cost * (n + 1) = off + cost * n + cost from by ring]
    exact hstep
lemma packing_col10_seq (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (y0 : ℕ) :
    ∃ idx : ℕ → Fin 60,
      idx 0 = idx 1 ∧
      (idx 0).1 = 0 ∧
      (∀ j, (colL10 (idx (j + 2)).1).toFinset = colAt 10 P (y0 + j) ∧
            w10Fast (idx (j + 2)).1 = (colAt 10 P (y0 + j)).card ∧
            w5Fast (idx (j + 2)).1 = (colAt 5 P (y0 + j)).card) ∧
      (∀ k, okAdj ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                  ((genColsStep 10 10 0 [] 0)[(idx (k + 1)).1]'(by rw [cols10_len]; exact (idx (k + 1)).2)).1 = true) ∧
      (∀ k, ok2 ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                ((genColsStep 10 10 0 [] 0)[(idx (k + 2)).1]'(by rw [cols10_len]; exact (idx (k + 2)).2)).1 = true) := by
  have hc := cols_complete_10
  obtain ⟨_, hc0, _, _⟩ := cols_head_zero hc
  let cols := genColsStep 10 10 0 [] 0
  have hcol_exists : ∀ j : ℕ, ∃ i : Fin 60,
      (cols[i.1]'(by rw [cols10_len]; exact i.2)).1.toFinset = colAt 10 P (y0 + j) ∧
      (cols[i.1]'(by rw [cols10_len]; exact i.2)).2 = (colAt 10 P (y0 + j)).card := by
    intro j
    obtain ⟨i, hi1, hi2⟩ := col_finset_to_idx (h := 10) hc (s := colAt 10 P (y0 + j))
      (fun x hx => (mem_colAt.mp hx).2) (colAt_gap hP (y0 + j))
    exact ⟨⟨i.1, by rw [← cols10_len]; exact i.2⟩, hi1, hi2⟩
  let idx : ℕ → Fin 60
    | 0 => ⟨0, by decide⟩
    | 1 => ⟨0, by decide⟩
    | j + 2 => Classical.choose (hcol_exists j)
  have hc_eq : ∀ j, (cols[(idx (j + 2)).1]'(by rw [cols10_len]; exact (idx (j + 2)).2)).1.toFinset = colAt 10 P (y0 + j) ∧
      (cols[(idx (j + 2)).1]'(by rw [cols10_len]; exact (idx (j + 2)).2)).2 = (colAt 10 P (y0 + j)).card :=
    fun j => Classical.choose_spec (hcol_exists j)
  have hcol0 : (cols[(idx 0).1]'(by rw [cols10_len]; exact (idx 0).2)).1 = [] := hc0
  have hcol1 : (cols[(idx 1).1]'(by rw [cols10_len]; exact (idx 1).2)).1 = [] := hc0
  have hadj : ∀ k, okAdj (cols[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                         (cols[(idx (k + 1)).1]'(by rw [cols10_len]; exact (idx (k + 1)).2)).1 = true := by
    intro k
    cases k with
    | zero => rw [hcol0]; rfl
    | succ k =>
      cases k with
      | zero => rw [hcol1]; simp only [okAdj, List.all_nil]
      | succ j =>
        apply okAdj_of_finset
        rw [(hc_eq j).1, (hc_eq (j + 1)).1]
        exact colAt_adj hP (y0 + j)
  have hok2 : ∀ k, ok2 (cols[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                       (cols[(idx (k + 2)).1]'(by rw [cols10_len]; exact (idx (k + 2)).2)).1 = true := by
    intro k
    cases k with
    | zero => rw [hcol0]; rfl
    | succ k =>
      cases k with
      | zero => rw [hcol1]; rfl
      | succ j =>
        apply ok2_of_finset
        rw [(hc_eq j).1, (hc_eq (j + 2)).1]
        exact colAt_ok2 hP (y0 + j)
  refine ⟨idx, rfl, rfl, ?_, hadj, hok2⟩
  intro j
  have h1 := (hc_eq j).1
  have h2 := (hc_eq j).2
  rw [← colL10_eq (idx (j + 2)).2] at h1
  have hw10 : w10Fast (idx (j + 2)).1 = (colAt 10 P (y0 + j)).card := by
    have hm := (metaFast_spec (idx (j + 2)).2).1
    dsimp only [w10Fast]
    exact hm.trans h2
  have hw5 : w5Fast (idx (j + 2)).1 = (colAt 5 P (y0 + j)).card := by
    rw [w5Fast_eq (idx (j + 2)).2]
    have hnodup : ((colL10 (idx (j + 2)).1).filter (· < 5)).Nodup :=
      List.Nodup.filter _ (colL10_nodup (idx (j + 2)).2)
    rw [← List.toFinset_card_of_nodup hnodup]
    refine congrArg Finset.card ?_
    ext x
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, ← List.mem_toFinset, h1, mem_colAt, mem_colAt]
    constructor
    · rintro ⟨⟨hxP, _⟩, hx5⟩; exact ⟨hxP, hx5⟩
    · rintro ⟨hxP, hx5⟩; exact ⟨⟨hxP, by omega⟩, hx5⟩
  exact ⟨h1, hw10, hw5⟩
lemma sliceCount_sum_colAt (h : ℕ) (P : Finset (ℕ × ℕ)) (y0 t : ℕ) :
    sliceCount h P y0 t = ∑ j ∈ Finset.range t, (colAt h P (y0 + j)).card := by
  induction t with
  | zero => simp [sliceCount_zero]
  | succ t ih => rw [sliceCount_succ, Finset.sum_range_succ, ih]
lemma g10_le_2t (P : Finset (ℕ × ℕ)) (hP : PackingPairs P) (y0 t : ℕ) (ht : 9 ≤ t) :
    sliceCount 10 P y0 t ≤ 2 * t := by
  obtain ⟨idx, _, _, hcol, hadj, hok2⟩ := packing_col10_seq P hP y0
  have hb0 := bound_walk_0 h10_0Vec w10Fast 2 h10_0_ok idx hadj hok2
  have hb9 := bound_stepN 9 h10_0Vec w10Fast 2 0 0 idx hadj hok2 (fun t k _ => hb0 t k) t 0 (by omega)
  have h9ok : matGet h10_9Vec (idx 0).1 (idx 1).1 ≤ 18 := by
    have h := h10_9_ok
    rw [List.all_eq_true] at h
    have h1 := h (idx 0).1 (List.mem_range.mpr (idx 0).2)
    have hadj0 := adjVec10_symm (idx 0).2 (idx 1).2 (hadj 0)
    exact decide_eq_true_eq.mp (List.all_eq_true.mp h1 (idx 1).1 hadj0)
  have hsum : sliceCount 10 P y0 t = ∑ j ∈ Finset.range t, w10Fast (idx (0 + 2 + j)).1 := by
    rw [sliceCount_sum_colAt]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (hcol j).2.1.symm
    rwa [show j + 2 = 0 + 2 + j from by omega] at this
  rw [← hsum] at hb9
  have h9def : stepN 9 h10_0Vec w10Fast = h10_9Vec := rfl
  rw [h9def, show (0 + 1 : Nat) = 1 from rfl] at hb9
  omega
lemma buildUgo_sound (w : Nat → Nat) (cap off12 : Nat)
    (_h12 : Vec64 (Vec64 Nat))
    (idx : Nat → Fin 60)
    (hadj : ∀ k, okAdj ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                       ((genColsStep 10 10 0 [] 0)[(idx (k + 1)).1]'(by rw [cols10_len]; exact (idx (k + 1)).2)).1 = true)
    (hok2 : ∀ k, ok2 ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                     ((genColsStep 10 10 0 [] 0)[(idx (k + 2)).1]'(by rw [cols10_len]; exact (idx (k + 2)).2)).1 = true)
    (htri : ∀ j < 10, (metaFast (idx (j + 2)).1).mr ≤ j + 1)
    (tailSum : Nat) :
    ∀ (s : Nat) (cur : Vec64 (Vec64 Nat)) (acc : List (Vec64 (Vec64 Nat))),
      s ≤ 14 →
      acc.length = 15 - s →
      (hlen0 : 0 < acc.length) →
      acc[0]'hlen0 = cur →
      (∀ i (hi : i < acc.length),
        let st := s + 1 + i
        (∑ j ∈ Finset.Ico st 15, w (idx (j + 2)).1) + tailSum + off12 ≤
          cap + matGet (acc[i]'hi) (idx st).1 (idx (st + 1)).1) →
      let res := buildUgo w s cur acc
      res.length = 16 ∧
      ∀ i (hi : i < res.length),
        (∑ j ∈ Finset.Ico i 15, w (idx (j + 2)).1) + tailSum + off12 ≤
          cap + matGet (res[i]'hi) (idx i).1 (idx (i + 1)).1 := by
  intro s
  induction s with
  | zero =>
    intro cur acc _ hlen _ hcur hacc
    dsimp only [buildUgo]
    let nxt := stepMat cur w 0
    have hstep_nxt : (∑ j ∈ Finset.Ico 0 15, w (idx (j + 2)).1) + tailSum + off12 ≤
        cap + matGet nxt (idx 0).1 (idx 1).1 := by
      have hprev := hacc 0 (by omega)
      have hst1 : (0 + 1 + 0 : Nat) = 1 := rfl
      have hst2 : (0 + 1 + 0 + 1 : Nat) = 2 := rfl
      dsimp only at hprev
      rw [hst1, hst2, hcur] at hprev
      have hge : w (idx 2).1 + matGet cur (idx 1).1 (idx 2).1 ≤ matGet nxt (idx 0).1 (idx 1).1 :=
        matGet_stepMat_ge cur w 0 (idx 0).2 (idx 1).2
          (adjVec10_symm (idx 1).2 (idx 2).2 (hadj 1))
          (by rw [ok2Fast_eq (idx 0).2 (idx 2).2]; exact hok2 0)
          (Or.inr (htri 0 (by omega)))
      have hico : ∑ j ∈ Finset.Ico 0 15, w (idx (j + 2)).1 =
          w (idx 2).1 + ∑ j ∈ Finset.Ico 1 15, w (idx (j + 2)).1 := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [hico]
      omega
    refine ⟨by simp [hlen], ?_⟩
    intro i hi
    cases i with
    | zero => exact hstep_nxt
    | succ i' =>
      have hi' : i' < acc.length := by simp only [List.length_cons] at hi; omega
      have hp := hacc i' hi'
      simpa only [List.getElem_cons_succ, Nat.zero_add, show 1 + i' = i' + 1 from by omega] using hp
  | succ s ih =>
    intro cur acc hs hlen _ hcur hacc
    dsimp only [buildUgo]
    let nxt := stepMat cur w (s + 1)
    have hstep_nxt : (∑ j ∈ Finset.Ico (s + 1) 15, w (idx (j + 2)).1) + tailSum + off12 ≤
        cap + matGet nxt (idx (s + 1)).1 (idx (s + 2)).1 := by
      have hprev := hacc 0 (by omega)
      have hidx1 : s + 1 + 1 + 0 = s + 2 := by omega
      have hidx2 : s + 1 + 1 + 0 + 1 = s + 3 := by omega
      dsimp only at hprev
      rw [hidx1, hidx2, hcur] at hprev
      have htri_s : s + 1 ≥ 10 ∨ (metaFast (idx (s + 3)).1).mr ≤ s + 2 := by
        by_cases h10 : s + 1 < 10
        · exact Or.inr (htri (s + 1) h10)
        · exact Or.inl (by omega)
      have hge : w (idx (s + 3)).1 + matGet cur (idx (s + 2)).1 (idx (s + 3)).1 ≤
          matGet nxt (idx (s + 1)).1 (idx (s + 2)).1 :=
        matGet_stepMat_ge cur w (s + 1) (idx (s + 1)).2 (idx (s + 2)).2
          (adjVec10_symm (idx (s + 2)).2 (idx (s + 3)).2 (hadj (s + 2)))
          (by rw [ok2Fast_eq (idx (s + 1)).2 (idx (s + 3)).2]; exact hok2 (s + 1))
          htri_s
      have hico : ∑ j ∈ Finset.Ico (s + 1) 15, w (idx (j + 2)).1 =
          w (idx (s + 3)).1 + ∑ j ∈ Finset.Ico (s + 2) 15, w (idx (j + 2)).1 := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)]
      rw [hico]
      omega
    apply ih nxt (nxt :: acc) (by omega) (by simp only [List.length_cons, hlen]; omega) (by simp) rfl
    intro i hi
    cases i with
    | zero => exact hstep_nxt
    | succ i' =>
      have hi' : i' < acc.length := by simp only [List.length_cons] at hi; omega
      have hp := hacc i' hi'
      simpa only [List.getElem_cons_succ, show s + 1 + (i' + 1) = s + 1 + 1 + i' from by omega] using hp
lemma dfsCheck_sound (idx : Nat → Fin 60)
    (hadj : ∀ k, okAdj ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                       ((genColsStep 10 10 0 [] 0)[(idx (k + 1)).1]'(by rw [cols10_len]; exact (idx (k + 1)).2)).1 = true)
    (hok2 : ∀ k, ok2 ((genColsStep 10 10 0 [] 0)[(idx k).1]'(by rw [cols10_len]; exact (idx k).2)).1
                     ((genColsStep 10 10 0 [] 0)[(idx (k + 2)).1]'(by rw [cols10_len]; exact (idx (k + 2)).2)).1 = true)
    (htri : ∀ j < 10, (metaFast (idx (j + 2)).1).mr ≤ j + 1) :
    ∀ (k : Nat) (step : Nat) (u10 u5 : List (Vec64 (Vec64 Nat))) (cols5_14 : List Nat),
      k = 15 - step →
      step ≤ 15 →
      u10.length = 16 - step →
      u5.length = 16 - step →
      cols5_14 = (List.range (step - 5)).reverse.map (fun t => (idx (5 + t + 2)).1) →
      (∀ i (hi : i < u10.length),
        46 ≤ (∑ j ∈ Finset.range (step + i), w10Fast (idx (j + 2)).1) +
          matGet (u10[i]'hi) (idx (step + i)).1 (idx (step + i + 1)).1) →
      (∀ i (hi : i < u5.length),
        26 ≤ (∑ j ∈ Finset.range (step + i), w5Fast (idx (j + 2)).1) +
          matGet (u5[i]'hi) (idx (step + i)).1 (idx (step + i + 1)).1) →
      dfsCheck step (idx step).1 (idx (step + 1)).1
        (∑ j ∈ Finset.range step, w10Fast (idx (j + 2)).1)
        (∑ j ∈ Finset.range step, w5Fast (idx (j + 2)).1)
        cols5_14 u10 u5 = true →
      validBots.contains (boxOfCols ((List.range 10).map (fun t => (idx (5 + t + 2)).1))) = true := by
  intro k
  induction k with
  | zero =>
    intro step u10 u5 cols5_14 hk hstep hlen10 hlen5 hcols h10 h5 hdfs
    have hs15 : step = 15 := by omega
    subst hs15
    cases u10 with
    | nil => exfalso; simp at hlen10
    | cons m10 r10 =>
      cases u5 with
      | nil => exfalso; simp at hlen5
      | cons m5 r5 =>
        dsimp only [dfsCheck] at hdfs
        have hb10 := h10 0 (by simp)
        have hb5 := h5 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hb10 hb5
        rw [if_neg (by omega), if_neg (by omega), if_pos (by decide)] at hdfs
        rw [hcols, List.map_reverse, List.reverse_reverse] at hdfs
        exact hdfs
  | succ k ih =>
    intro step u10 u5 cols5_14 hk hstep hlen10 hlen5 hcols h10 h5 hdfs
    have hs15 : step < 15 := by omega
    cases u10 with
    | nil => exfalso; simp at hlen10; omega
    | cons m10 r10 =>
      cases u5 with
      | nil => exfalso; simp at hlen5; omega
      | cons m5 r5 =>
        dsimp only [dfsCheck] at hdfs
        have hb10 := h10 0 (by simp)
        have hb5 := h5 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at hb10 hb5
        have hne15 : ¬ ((step == 15) = true) := by simp [beq_iff_eq]; omega
        rw [if_neg (by omega), if_neg (by omega), if_neg hne15] at hdfs
        rw [List.all_eq_true] at hdfs
        have hmem_c := adjVec10_symm (idx (step + 1)).2 (idx (step + 2)).2 (hadj (step + 1))
        have hc_res := hdfs (idx (step + 2)).1 hmem_c
        have hok2_c : ok2Fast (idx step).1 (idx (step + 2)).1 = true := by
          rw [ok2Fast_eq (idx step).2 (idx (step + 2)).2]; exact hok2 step
        have htri_c : (decide (step ≥ 10) || decide ((metaFast (idx (step + 2)).1).mr ≤ step + 1)) = true := by
          by_cases h10s : step ≥ 10
          · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h10s))
          · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (htri step (by omega))))
        have hcond : (ok2Fast (idx step).1 (idx (step + 2)).1 &&
            (decide (step ≥ 10) || decide ((metaFast (idx (step + 2)).1).mr ≤ step + 1))) = true := by
          rw [hok2_c, htri_c]; rfl
        rw [if_pos hcond] at hc_res
        have hsum10 : ∑ j ∈ Finset.range (step + 1), w10Fast (idx (j + 2)).1 =
            ∑ j ∈ Finset.range step, w10Fast (idx (j + 2)).1 + w10Fast (idx (step + 2)).1 := by
          rw [Finset.sum_range_succ]
        have hsum5 : ∑ j ∈ Finset.range (step + 1), w5Fast (idx (j + 2)).1 =
            ∑ j ∈ Finset.range step, w5Fast (idx (j + 2)).1 + w5Fast (idx (step + 2)).1 := by
          rw [Finset.sum_range_succ]
        rw [← hsum10, ← hsum5] at hc_res
        have hncols : (if step ≥ 5 then (idx (step + 2)).1 :: cols5_14 else cols5_14) =
            (List.range (step + 1 - 5)).reverse.map (fun t => (idx (5 + t + 2)).1) := by
          by_cases h5s : step ≥ 5
          · rw [if_pos h5s, hcols]
            rw [show step + 1 - 5 = (step - 5) + 1 from by omega, List.range_succ, List.reverse_append,
              List.reverse_singleton, List.singleton_append, List.map_cons,
              show step + 2 = 5 + (step - 5) + 2 from by omega]
          · rw [if_neg h5s, hcols]
            rw [show step - 5 = 0 from by omega, show step + 1 - 5 = 0 from by omega]
        apply ih (step + 1) r10 r5 _ (by omega) (by omega) (by simp at hlen10; omega) (by simp at hlen5; omega) hncols
        · intro i hi
          have hprev := h10 (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ, show step + (i + 1) = step + 1 + i from by omega] using hprev
        · intro i hi
          have hprev := h5 (i + 1) (by simp; omega)
          simpa only [List.getElem_cons_succ, show step + (i + 1) = step + 1 + i from by omega] using hprev
        · exact hc_res
lemma a_pap_sub5 {m : ℕ} (hm : 5 ≤ m) : a_pap m = a_pap (m - 5) + m - 2 := by
  unfold a_pap
  have h5 : (m + 1) % 5 = (m - 5 + 1) % 5 := by omega
  have hmod : (m + 1) % 5 = 0 ∨ (m + 1) % 5 = 1 ∨ (m + 1) % 5 = 2 ∨ (m + 1) % 5 = 3 ∨ (m + 1) % 5 = 4 := by omega
  have hid : (m + 1) ^ 2 - (m + 1) = (m - 5 + 1) ^ 2 - (m - 5 + 1) + 10 * (m - 2) := by
    zify [hm, show 2 ≤ m from by omega, show 1 ≤ m from by omega, show m + 1 ≤ (m + 1) ^ 2 from Nat.le_self_pow (by omega) _, show m - 5 + 1 ≤ (m - 5 + 1) ^ 2 from Nat.le_self_pow (by omega) _]; ring
  rcases hmod with hr | hr | hr | hr | hr <;> simp [hr, ← h5] <;> omega
lemma a_pap_sub10 {m : ℕ} (hm : 10 ≤ m) : a_pap m = a_pap (m - 10) + 2 * m - 9 := by
  have h1 := a_pap_sub5 (by omega : 5 ≤ m)
  have h2 := a_pap_sub5 (by omega : 5 ≤ m - 5)
  rw [show m - 5 - 5 = m - 10 from by omega] at h2
  omega
lemma dist1_sub5 {p q : ℕ × ℕ} (hp : 5 ≤ p.1 ∧ 5 ≤ p.2) (hq : 5 ≤ q.1 ∧ 5 ≤ q.2) :
    dist1 (p.1 - 5, p.2 - 5) (q.1 - 5, q.2 - 5) = dist1 p q := by
  simp only [dist1]
  zify [hp.1, hp.2, hq.1, hq.2]
  ring_nf
lemma mem_boxOfColsGo (cs : List Nat) (y0 : Nat) (p : Nat × Nat) :
    p ∈ boxOfColsGo y0 cs ↔ ∃ (i : Nat) (hi : i < cs.length), p.2 = y0 + i ∧ 5 ≤ p.1 ∧ p.1 ∈ colL10 (cs[i]'hi) := by
  induction cs generalizing y0 with
  | nil => simp [boxOfColsGo]
  | cons c rest ih =>
    simp only [boxOfColsGo, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨x, ⟨hx, hx5⟩, rfl⟩ | hrest)
      · exact ⟨0, by simp, rfl, hx5, hx⟩
      · obtain ⟨i, hi, hy, hx5, hx⟩ := (ih (y0 + 1)).mp hrest
        exact ⟨i + 1, by simp [hi], by omega, hx5, hx⟩
    · rintro ⟨i, hi, hy, hx5, hx⟩
      cases i with
      | zero =>
        left; exact ⟨p.1, ⟨hx, hx5⟩, Prod.ext rfl hy.symm⟩
      | succ i' =>
        right
        exact (ih (y0 + 1)).mpr ⟨i', by simp at hi; omega, by omega, hx5, hx⟩
lemma boxOfCols_eq_filter {P0 : Finset (ℕ × ℕ)} {m : ℕ} (hmP0 : P0 ⊆ PT m) (_hm27 : 27 ≤ m)
    (idx : Nat → Fin 60)
    (hcol : ∀ j, (colL10 (idx (j + 2)).1).toFinset = colAt 10 P0 j) :
    (boxOfCols ((List.range 10).map (fun t => (idx (5 + t + 2)).1))).toFinset =
      P0.filter (fun p => boxPt p) := by
  ext p
  rw [List.mem_toFinset, Finset.mem_filter]
  dsimp only [boxOfCols]
  rw [mem_boxOfColsGo]
  simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
  constructor
  · rintro ⟨i, hi, hy, hx5, hx⟩
    have hmem_col : p.1 ∈ (colL10 (idx (5 + i + 2)).1).toFinset := List.mem_toFinset.mpr hx
    rw [hcol (5 + i), mem_colAt] at hmem_col
    have hmem1 := hmem_col.1
    have hpP0 : p ∈ P0 := by rwa [show (p.1, 5 + i) = p from Prod.ext rfl hy.symm] at hmem1
    have hPT := mem_PT.mp (hmP0 hpP0)
    have hx9 : p.1 ≤ 9 := by have := hmem_col.2; omega
    refine ⟨hpP0, decide_eq_true ⟨hx5, hx9, hPT.1, by omega⟩⟩
  · rintro ⟨hpP0, hbox⟩
    simp only [boxPt, decide_eq_true_eq] at hbox
    refine ⟨p.2 - 5, by omega, by omega, hbox.1, ?_⟩
    rw [← List.mem_toFinset, show 5 + (p.2 - 5) + 2 = p.2 + 2 from by omega, hcol p.2, mem_colAt]
    exact ⟨by simpa using hpP0, by omega⟩
theorem upper_all : ∀ m, 1 ≤ m → packNum (PT m) ≤ a_pap m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm1
    by_cases hm15 : m ≤ 15
    · exact upper_1_to_15 m hm1 hm15
    by_cases hm26 : m ≤ 26
    · exact upper_16_to_26 m (by omega) hm26
    have hm27 : 27 ≤ m := by omega
    apply packNum_le_of
    intro P hmP hP
    by_contra hgt
    have hcard_ge : a_pap m + 1 ≤ P.card := by omega
    obtain ⟨P0, hP0P, hP0card⟩ := Finset.exists_subset_card_eq hcard_ge
    have hmP0 : P0 ⊆ PT m := hP0P.trans hmP
    have hP0 : PackingPairs P0 := packingPairs_subset hP0P hP
    let Pge5 := (P0.filter (fun p => 5 ≤ p.1)).image (fun p => (p.1 - 5, p.2 - 5))
    have hPge5_sub : Pge5 ⊆ PT (m - 5) := by
      intro q hq
      rw [Finset.mem_image] at hq
      rcases hq with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      have hpt := mem_PT.mp (hmP0 hp.1)
      exact mem_PT.mpr ⟨by omega, by omega⟩
    have hPge5_pair : PackingPairs Pge5 := by
      intro a ha b hb hab
      rw [Finset.mem_image] at ha hb
      rcases ha with ⟨p, hp, rfl⟩
      rcases hb with ⟨q, hq, rfl⟩
      rw [Finset.mem_filter] at hp hq
      have hp_pt := mem_PT.mp (hmP0 hp.1)
      have hq_pt := mem_PT.mp (hmP0 hq.1)
      have hpq : p ≠ q := fun h => hab (by subst h; rfl)
      rw [dist1_sub5 ⟨hp.2, by omega⟩ ⟨hq.2, by omega⟩]
      exact hP0 p hp.1 q hq.1 hpq
    have hPge5_card_eq : Pge5.card = (P0.filter (fun p => 5 ≤ p.1)).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      have hpt := mem_PT.mp (hmP0 hp.1)
      have hqt := mem_PT.mp (hmP0 hq.1)
      exact Prod.ext (by have := congrArg Prod.fst hpq; dsimp at this; omega)
        (by have := congrArg Prod.snd hpq; dsimp at this; omega)
    have hPge5_ub : Pge5.card ≤ a_pap (m - 5) :=
      (card_le_packNum hPge5_sub hPge5_pair).trans (ih (m - 5) (by omega) (by omega))
    have hlt5_eq : (P0.filter (fun p => p.1 < 5)).card = sliceCount 5 P0 0 m := by
      refine congrArg Finset.card ?_
      ext p
      by_cases hp : p ∈ P0
      · have := mem_PT.mp (hmP0 hp); simp [hp]; omega
      · simp [hp]
    have hlt5_ub : (P0.filter (fun p => p.1 < 5)).card ≤ m - 1 := by
      rw [hlt5_eq]; exact t5_le_all P0 hP0 hmP0 (by omega)
    have hsplit5 : P0.card = (P0.filter (fun p => p.1 < 5)).card + (P0.filter (fun p => 5 ≤ p.1)).card := by
      have hdisj : Disjoint (P0.filter (fun p => p.1 < 5)) (P0.filter (fun p => 5 ≤ p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      refine congrArg Finset.card ?_
      ext p; by_cases hp : p ∈ P0 <;> simp [Finset.mem_union, Finset.mem_filter, hp]; omega
    have hsub5 := a_pap_sub5 (by omega : 5 ≤ m)
    have h5_eq : sliceCount 5 P0 0 m = m - 1 := by omega
    have hge5_eq : (P0.filter (fun p => 5 ≤ p.1)).card = a_pap (m - 5) := by omega
    let Pge10 := (P0.filter (fun p => 10 ≤ p.1)).image (fun p => (p.1 - 10, p.2 - 10))
    have hPge10_sub : Pge10 ⊆ PT (m - 10) := by
      intro q hq
      rw [Finset.mem_image] at hq
      rcases hq with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      have hpt := mem_PT.mp (hmP0 hp.1)
      exact mem_PT.mpr ⟨by omega, by omega⟩
    have hPge10_pair : PackingPairs Pge10 := by
      intro a ha b hb hab
      rw [Finset.mem_image] at ha hb
      rcases ha with ⟨p, hp, rfl⟩
      rcases hb with ⟨q, hq, rfl⟩
      rw [Finset.mem_filter] at hp hq
      have hp_pt := mem_PT.mp (hmP0 hp.1)
      have hq_pt := mem_PT.mp (hmP0 hq.1)
      have hpq : p ≠ q := fun h => hab (by subst h; rfl)
      have hd : dist1 (p.1 - 10, p.2 - 10) (q.1 - 10, q.2 - 10) = dist1 p q := by
        simp only [dist1]; zify [hp.2, hq.2, show 10 ≤ p.2 from by omega, show 10 ≤ q.2 from by omega]; ring_nf
      rw [hd]
      exact hP0 p hp.1 q hq.1 hpq
    have hPge10_card_eq : Pge10.card = (P0.filter (fun p => 10 ≤ p.1)).card := by
      apply Finset.card_image_of_injOn
      intro p hp q hq hpq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      have hpt := mem_PT.mp (hmP0 hp.1)
      have hqt := mem_PT.mp (hmP0 hq.1)
      exact Prod.ext (by have := congrArg Prod.fst hpq; dsimp at this; omega)
        (by have := congrArg Prod.snd hpq; dsimp at this; omega)
    have hPge10_ub : (P0.filter (fun p => 10 ≤ p.1)).card ≤ a_pap (m - 10) := by
      rw [← hPge10_card_eq]
      exact (card_le_packNum hPge10_sub hPge10_pair).trans (ih (m - 10) (by omega) (by omega))
    have hlt10_ub : sliceCount 10 P0 0 m ≤ 2 * m - 8 := t10_le_tail P0 hP0 hmP0 (by omega)
    have hsc_eq10 : sliceCount 10 P0 0 m = (P0.filter (fun p => p.1 < 10)).card := by
      refine congrArg Finset.card ?_
      ext p
      by_cases hp : p ∈ P0
      · have := mem_PT.mp (hmP0 hp); simp [hp]; omega
      · simp [hp]
    have hsplit10 : P0.card = sliceCount 10 P0 0 m + (P0.filter (fun p => 10 ≤ p.1)).card := by
      rw [hsc_eq10]
      have hdisj : Disjoint (P0.filter (fun p => p.1 < 10)) (P0.filter (fun p => 10 ≤ p.1)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
      rw [← Finset.card_union_of_disjoint hdisj]
      refine congrArg Finset.card ?_
      ext p; by_cases hp : p ∈ P0 <;> simp [Finset.mem_union, Finset.mem_filter, hp]; omega
    have hsub10 := a_pap_sub10 (by omega : 10 ≤ m)
    have h10_eq : sliceCount 10 P0 0 m = 2 * m - 8 := by omega
    obtain ⟨idx, hidx01, hidx0, hcol, hadj, hok2⟩ := packing_col10_seq P0 hP0 0
    have hcol0 : ∀ j, (colL10 (idx (j + 2)).1).toFinset = colAt 10 P0 j := fun j => by
      simpa only [Nat.zero_add] using (hcol j).1
    have hw10_eq : ∀ j, w10Fast (idx (j + 2)).1 = (colAt 10 P0 j).card := fun j => by
      simpa only [Nat.zero_add] using (hcol j).2.1
    have hw5_eq : ∀ j, w5Fast (idx (j + 2)).1 = (colAt 5 P0 j).card := fun j => by
      simpa only [Nat.zero_add] using (hcol j).2.2
    have htri : ∀ j < 10, (metaFast (idx (j + 2)).1).mr ≤ j + 1 := by
      intro j hj
      have hmr := (metaFast_spec (idx (j + 2)).2).2.1
      rw [hmr]
      apply maxRow_le_of_finset
      intro x hx
      rw [← colL10_eq (idx (j + 2)).2] at hx
      rw [hcol0 j, mem_colAt] at hx
      have hpt := mem_PT.mp (hmP0 hx.1)
      omega
    have hb10_0 := bound_walk_0 h10_0Vec w10Fast 2 h10_0_ok idx hadj hok2
    have hb10_9_raw := bound_stepN 9 h10_0Vec w10Fast 2 0 0 idx hadj hok2 (fun t k _ => hb10_0 t k)
    have hb10_9 : ∀ t k, 9 ≤ t → (∑ j ∈ Finset.range t, w10Fast (idx (k + 2 + j)).1) + 18 ≤
        2 * t + matGet h10_9Vec (idx k).1 (idx (k + 1)).1 := by
      intro t k ht
      have hr := hb10_9_raw t k (by omega)
      change _ + (0 + 2 * 9) ≤ _ + matGet h10_9Vec _ _ at hr
      exact hr
    have hb10_12_raw := bound_stepN 3 h10_9Vec w10Fast 2 9 18 idx hadj hok2 hb10_9 (m - 15) 15 (by omega)
    have hb10_12 : (∑ j ∈ Finset.range (m - 15), w10Fast (idx (15 + 2 + j)).1) + 24 ≤
        2 * (m - 15) + matGet h10_12Vec (idx 15).1 (idx 16).1 := by
      change _ + (18 + 2 * 3) ≤ _ + matGet (stepN 3 h10_9Vec w10Fast) _ _ at hb10_12_raw
      exact hb10_12_raw
    have hb5_0 := bound_walk_0 h5_0Vec w5Fast 1 h5_0_ok idx hadj hok2
    have hb5_12 : (∑ j ∈ Finset.range (m - 15), w5Fast (idx (15 + 2 + j)).1) + 12 ≤
        1 * (m - 15) + matGet h5_12Vec (idx 15).1 (idx 16).1 := by
      have hraw := bound_stepN 12 h5_0Vec w5Fast 1 0 0 idx hadj hok2 (fun t k _ => hb5_0 t k) (m - 15) 15 (by omega)
      change _ + (0 + 1 * 12) ≤ _ + matGet (stepN 12 h5_0Vec w5Fast) _ _ at hraw
      exact hraw
    have hsum_15_split10 : sliceCount 10 P0 0 m =
        (∑ j ∈ Finset.range 15, w10Fast (idx (j + 2)).1) +
        (∑ j ∈ Finset.range (m - 15), w10Fast (idx (15 + 2 + j)).1) := by
      rw [sliceCount_split 10 P0 0 15 m (by omega), sliceCount_sum_colAt, sliceCount_sum_colAt]
      rw [Nat.zero_add]
      have hL : ∑ j ∈ Finset.range 15, (colAt 10 P0 (0 + j)).card =
          ∑ j ∈ Finset.range 15, w10Fast (idx (j + 2)).1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.zero_add, hw10_eq j]
      have hR : ∑ j ∈ Finset.range (m - 15), (colAt 10 P0 (15 + j)).card =
          ∑ j ∈ Finset.range (m - 15), w10Fast (idx (15 + 2 + j)).1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hw10_eq (15 + j), show 15 + j + 2 = 15 + 2 + j from by omega]
      rw [hL, hR]
    have hsum_15_split5 : sliceCount 5 P0 0 m =
        (∑ j ∈ Finset.range 15, w5Fast (idx (j + 2)).1) +
        (∑ j ∈ Finset.range (m - 15), w5Fast (idx (15 + 2 + j)).1) := by
      rw [sliceCount_split 5 P0 0 15 m (by omega), sliceCount_sum_colAt, sliceCount_sum_colAt]
      rw [Nat.zero_add]
      have hL : ∑ j ∈ Finset.range 15, (colAt 5 P0 (0 + j)).card =
          ∑ j ∈ Finset.range 15, w5Fast (idx (j + 2)).1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.zero_add, hw5_eq j]
      have hR : ∑ j ∈ Finset.range (m - 15), (colAt 5 P0 (15 + j)).card =
          ∑ j ∈ Finset.range (m - 15), w5Fast (idx (15 + 2 + j)).1 := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hw5_eq (15 + j), show 15 + j + 2 = 15 + 2 + j from by omega]
      rw [hL, hR]
    have hu10_inv := buildUgo_sound w10Fast (2 * (m - 15)) 24 h10_12Vec idx hadj hok2 htri
      (∑ j ∈ Finset.range (m - 15), w10Fast (idx (15 + 2 + j)).1)
      14 h10_12Vec [h10_12Vec] le_rfl rfl (by simp) rfl (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        change (∑ j ∈ Finset.Ico 15 15, _) + _ + 24 ≤ 2 * (m - 15) + matGet h10_12Vec (idx 15).1 (idx 16).1
        rw [Finset.Ico_self, Finset.sum_empty, Nat.zero_add]
        exact hb10_12)
    have hu5_inv := buildUgo_sound w5Fast (1 * (m - 15)) 12 h5_12Vec idx hadj hok2 htri
      (∑ j ∈ Finset.range (m - 15), w5Fast (idx (15 + 2 + j)).1)
      14 h5_12Vec [h5_12Vec] le_rfl rfl (by simp) rfl (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0
        change (∑ j ∈ Finset.Ico 15 15, _) + _ + 12 ≤ 1 * (m - 15) + matGet h5_12Vec (idx 15).1 (idx 16).1
        rw [Finset.Ico_self, Finset.sum_empty, Nat.zero_add]
        exact hb5_12)
    have hulen10 : u10List.length = 16 := hu10_inv.1
    have hu10_ok : ∀ i (hi : i < u10List.length),
        46 ≤ (∑ j ∈ Finset.range i, w10Fast (idx (j + 2)).1) +
          matGet (u10List[i]'hi) (idx i).1 (idx (i + 1)).1 := by
      intro i hi
      have h2 := hu10_inv.2 i hi
      have hico_sum : (∑ j ∈ Finset.range i, w10Fast (idx (j + 2)).1) +
          (∑ j ∈ Finset.Ico i 15, w10Fast (idx (j + 2)).1) =
          ∑ j ∈ Finset.range 15, w10Fast (idx (j + 2)).1 := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
        exact Finset.sum_Ico_consecutive _ (by omega) (by omega)
      change _ ≤ 2 * (m - 15) + matGet (u10List[i]'hi) (idx i).1 (idx (i + 1)).1 at h2
      omega
    have hulen5 : u5List.length = 16 := hu5_inv.1
    have hu5_ok : ∀ i (hi : i < u5List.length),
        26 ≤ (∑ j ∈ Finset.range i, w5Fast (idx (j + 2)).1) +
          matGet (u5List[i]'hi) (idx i).1 (idx (i + 1)).1 := by
      intro i hi
      have h2 := hu5_inv.2 i hi
      have hico_sum : (∑ j ∈ Finset.range i, w5Fast (idx (j + 2)).1) +
          (∑ j ∈ Finset.Ico i 15, w5Fast (idx (j + 2)).1) =
          ∑ j ∈ Finset.range 15, w5Fast (idx (j + 2)).1 := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
        exact Finset.sum_Ico_consecutive _ (by omega) (by omega)
      change _ ≤ 1 * (m - 15) + matGet (u5List[i]'hi) (idx i).1 (idx (i + 1)).1 at h2
      omega
    have hidx1 : (idx 1).1 = 0 := by rw [← hidx01]; exact hidx0
    have hdfs0 : dfsCheck 0 (idx 0).1 (idx (0 + 1)).1
        (∑ j ∈ Finset.range 0, w10Fast (idx (j + 2)).1)
        (∑ j ∈ Finset.range 0, w5Fast (idx (j + 2)).1) [] u10List u5List = true := by
      have hr := dfsCheck_ok
      rwa [show (idx 0).1 = 0 from hidx0, show (idx (0 + 1)).1 = 0 from hidx1,
        Finset.range_zero, Finset.sum_empty]
    have hu10_0 : ∀ i (hi : i < u10List.length),
        46 ≤ (∑ j ∈ Finset.range (0 + i), w10Fast (idx (j + 2)).1) +
          matGet (u10List[i]'hi) (idx (0 + i)).1 (idx (0 + i + 1)).1 := by
      intro i hi
      rw [Nat.zero_add]
      exact hu10_ok i hi
    have hu5_0 : ∀ i (hi : i < u5List.length),
        26 ≤ (∑ j ∈ Finset.range (0 + i), w5Fast (idx (j + 2)).1) +
          matGet (u5List[i]'hi) (idx (0 + i)).1 (idx (0 + i + 1)).1 := by
      intro i hi
      rw [Nat.zero_add]
      exact hu5_ok i hi
    have hdfs_res := dfsCheck_sound idx hadj hok2 htri 15 0 u10List u5List []
      rfl (by omega) hu10_inv.1 hu5_inv.1 (by simp) hu10_0 hu5_0 hdfs0
    rw [List.contains_iff_mem, ← bots_match_ok, List.mem_map] at hdfs_res
    rcases hdfs_res with ⟨pr, hpr_mem, hpr_fst⟩
    have hpr_ok := List.all_eq_true.mp pairs_ok pr hpr_mem
    simp only [pairValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hpr_ok
    rcases hpr_ok with ⟨⟨⟨⟨⟨hlen_pr, hnodup_b⟩, hnodup_r⟩, hbox_r⟩, hpack_r⟩, hout_r⟩
    have hbox_eq : pr.1.toFinset = P0.filter (fun p => boxPt p) := by
      rw [hpr_fst]
      exact boxOfCols_eq_filter hmP0 hm27 idx hcol0
    let P_rem := P0.filter (fun p => 5 ≤ p.1 ∧ ¬ boxPt p = true)
    let R_pre := P_rem ∪ pr.2.toFinset
    let R := R_pre.image (fun p => (p.1 - 5, p.2 - 5))
    have hdisj_rem : Disjoint P_rem pr.2.toFinset := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rw [Finset.mem_filter] at hp1
      rw [List.mem_toFinset] at hp2
      exact hp1.2.2 (hbox_r p hp2)
    have hR_sub : R ⊆ PT (m - 5) := by
      intro q hq
      rw [Finset.mem_image] at hq
      rcases hq with ⟨p, hp, rfl⟩
      rw [Finset.mem_union] at hp
      rcases hp with hp1 | hp2
      · rw [Finset.mem_filter] at hp1
        have hpt := mem_PT.mp (hmP0 hp1.1)
        exact mem_PT.mpr ⟨by omega, by omega⟩
      · rw [List.mem_toFinset] at hp2
        have hb := hbox_r p hp2
        simp only [boxPt, decide_eq_true_eq] at hb
        exact mem_PT.mpr ⟨by omega, by omega⟩
    have hR_pair : PackingPairs R := by
      intro a ha b hb hab
      rw [Finset.mem_image] at ha hb
      rcases ha with ⟨p, hp, rfl⟩
      rcases hb with ⟨q, hq, rfl⟩
      have hp5 : 5 ≤ p.1 ∧ 5 ≤ p.2 := by
        rw [Finset.mem_union] at hp
        rcases hp with hp1 | hp2
        · rw [Finset.mem_filter] at hp1; have := mem_PT.mp (hmP0 hp1.1); exact ⟨hp1.2.1, by omega⟩
        · have hb := hbox_r p (List.mem_toFinset.mp hp2); simp only [boxPt, decide_eq_true_eq] at hb; omega
      have hq5 : 5 ≤ q.1 ∧ 5 ≤ q.2 := by
        rw [Finset.mem_union] at hq
        rcases hq with hq1 | hq2
        · rw [Finset.mem_filter] at hq1; have := mem_PT.mp (hmP0 hq1.1); exact ⟨hq1.2.1, by omega⟩
        · have hb := hbox_r q (List.mem_toFinset.mp hq2); simp only [boxPt, decide_eq_true_eq] at hb; omega
      have hpq : p ≠ q := fun h => hab (by subst h; rfl)
      rw [dist1_sub5 hp5 hq5]
      rw [Finset.mem_union] at hp hq
      rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
      · rw [Finset.mem_filter] at hp1 hq1; exact hP0 p hp1.1 q hq1.1 hpq
      · rw [Finset.mem_filter] at hp1; rw [List.mem_toFinset] at hq2
        have hqb := hbox_r q hq2; simp only [boxPt, decide_eq_true_eq] at hqb
        by_cases h16 : p.2 ≤ 16
        · have hout_p : outExtPt p = true := by
            have hpt := mem_PT.mp (hmP0 hp1.1)
            have hnb := hp1.2.2
            simp only [boxPt, decide_eq_true_eq] at hnb
            simp only [outExtPt, decide_eq_true_eq]
            refine ⟨hp1.2.1, hpt.1, h16, by omega⟩
          have hp_mem : p ∈ outExtList := by
            have hpt := mem_PT.mp (hmP0 hp1.1)
            dsimp only [outExtList]
            rw [List.mem_flatMap]
            refine ⟨p.2, List.mem_range.mpr (by omega), ?_⟩
            rw [List.mem_filterMap]
            refine ⟨p.1, List.mem_range.mpr (by omega), ?_⟩
            simp [hout_p]
          have hcond_p := hout_r p hp_mem
          simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond_p
          rcases hcond_p with ⟨b, hb_mem, hbd⟩ | hall
          · have hb_P0 : b ∈ P0 := by
              have hb_f : b ∈ pr.1.toFinset := List.mem_toFinset.mpr hb_mem
              rw [hbox_eq, Finset.mem_filter] at hb_f
              exact hb_f.1
            have hbp : b ≠ p := by
              intro h; subst h
              have hb_f : b ∈ pr.1.toFinset := List.mem_toFinset.mpr hb_mem
              rw [hbox_eq, Finset.mem_filter] at hb_f
              exact hp1.2.2 hb_f.2
            have hd_real := hP0 b hb_P0 p hp1.1 hbp
            omega
          · have := hall q hq2
            simp only [dist1] at this ⊢; omega
        · simp only [dist1]; omega
      · rw [List.mem_toFinset] at hp2; rw [Finset.mem_filter] at hq1
        have hpb := hbox_r p hp2; simp only [boxPt, decide_eq_true_eq] at hpb
        by_cases h16 : q.2 ≤ 16
        · have hout_q : outExtPt q = true := by
            have hqt := mem_PT.mp (hmP0 hq1.1)
            have hnb := hq1.2.2
            simp only [boxPt, decide_eq_true_eq] at hnb
            simp only [outExtPt, decide_eq_true_eq]
            refine ⟨hq1.2.1, hqt.1, h16, by omega⟩
          have hq_mem : q ∈ outExtList := by
            have hqt := mem_PT.mp (hmP0 hq1.1)
            dsimp only [outExtList]
            rw [List.mem_flatMap]
            refine ⟨q.2, List.mem_range.mpr (by omega), ?_⟩
            rw [List.mem_filterMap]
            refine ⟨q.1, List.mem_range.mpr (by omega), ?_⟩
            simp [hout_q]
          have hcond_q := hout_r q hq_mem
          simp only [Bool.or_eq_true, List.any_eq_true, List.all_eq_true, decide_eq_true_eq] at hcond_q
          rcases hcond_q with ⟨b, hb_mem, hbd⟩ | hall
          · have hb_P0 : b ∈ P0 := by
              have hb_f : b ∈ pr.1.toFinset := List.mem_toFinset.mpr hb_mem
              rw [hbox_eq, Finset.mem_filter] at hb_f
              exact hb_f.1
            have hbq : b ≠ q := by
              intro h; subst h
              have hb_f : b ∈ pr.1.toFinset := List.mem_toFinset.mpr hb_mem
              rw [hbox_eq, Finset.mem_filter] at hb_f
              exact hq1.2.2 hb_f.2
            have hd_real := hP0 b hb_P0 q hq1.1 hbq
            omega
          · exact hall p hp2
        · simp only [dist1]; omega
      · rw [List.mem_toFinset] at hp2 hq2
        rcases hpack_r p hp2 q hq2 with rfl | hd
        · exact absurd rfl hpq
        · exact hd
    have hR_card : R.card = a_pap (m - 5) + 1 := by
      have hinj : R.card = R_pre.card := by
        apply Finset.card_image_of_injOn
        intro p hp q hq hpq
        have hp5 : 5 ≤ p.1 ∧ 5 ≤ p.2 := by
          rw [Finset.mem_coe, Finset.mem_union] at hp
          rcases hp with hp1 | hp2
          · rw [Finset.mem_filter] at hp1; have := mem_PT.mp (hmP0 hp1.1); exact ⟨hp1.2.1, by omega⟩
          · have hb := hbox_r p (List.mem_toFinset.mp hp2); simp only [boxPt, decide_eq_true_eq] at hb; omega
        have hq5 : 5 ≤ q.1 ∧ 5 ≤ q.2 := by
          rw [Finset.mem_coe, Finset.mem_union] at hq
          rcases hq with hq1 | hq2
          · rw [Finset.mem_filter] at hq1; have := mem_PT.mp (hmP0 hq1.1); exact ⟨hq1.2.1, by omega⟩
          · have hb := hbox_r q (List.mem_toFinset.mp hq2); simp only [boxPt, decide_eq_true_eq] at hb; omega
        exact Prod.ext (by have := congrArg Prod.fst hpq; dsimp at this; omega)
          (by have := congrArg Prod.snd hpq; dsimp at this; omega)
      have hsplit_ge5 : (P0.filter (fun p => 5 ≤ p.1)).card = P_rem.card + (P0.filter (fun p => boxPt p)).card := by
        have hbox_sub_ge5 : P0.filter (fun p => boxPt p) = P0.filter (fun p => 5 ≤ p.1 ∧ boxPt p = true) := by
          ext p; simp only [Finset.mem_filter, boxPt, decide_eq_true_eq]; constructor
          · rintro ⟨hp, h⟩; exact ⟨hp, h.1, h⟩
          · rintro ⟨hp, _, h⟩; exact ⟨hp, h⟩
        rw [hbox_sub_ge5]
        have hdisj : Disjoint P_rem (P0.filter (fun p => 5 ≤ p.1 ∧ boxPt p = true)) := by
          rw [Finset.disjoint_left]; intro p h1 h2; simp only [P_rem, Finset.mem_filter] at h1 h2; exact h1.2.2 h2.2.2
        rw [← Finset.card_union_of_disjoint hdisj]
        refine congrArg Finset.card ?_
        ext p; by_cases hp : p ∈ P0 <;> simp [P_rem, Finset.mem_union, Finset.mem_filter, hp]; cases boxPt p <;> tauto
      have hcard_r : pr.2.toFinset.card = (P0.filter (fun p => boxPt p)).card + 1 := by
        rw [← hbox_eq, List.toFinset_card_of_nodup hnodup_r, List.toFinset_card_of_nodup hnodup_b, hlen_pr]
      rw [hinj, Finset.card_union_of_disjoint hdisj_rem, hcard_r]
      omega
    have hR_ub := (card_le_packNum hR_sub hR_pair).trans (ih (m - 5) (by omega) (by omega))
    omega
end Stage4

namespace Stage5
open Stage1 Stage4 PowerSeries
lemma s1_eq_s2_packNum (m : ℕ) : Stage1.packNum (Stage1.PT m) = Stage2.packNum (Stage2.PT m) := rfl
lemma a_pap_eq_formula (m : ℕ) : Stage2.a_pap m = Stage1.formula (m + 1) := rfl
lemma a_eq_formula_ge_10 {n : ℕ} (hn : 10 ≤ n) : Stage1.a n = Stage1.formula n := by
  have hlo := Stage1.lower_ge_10 hn
  have hup : Stage1.a n ≤ Stage1.formula n := by
    rw [Stage1.a_eq_packNum, s1_eq_s2_packNum]
    have hm1 : 1 ≤ n - 1 := by omega
    have h := Stage4.upper_all (n - 1) hm1
    rwa [a_pap_eq_formula, show n - 1 + 1 = n from by omega] at h
  omega
lemma packNum_PT_le_of_le_5 {m : ℕ} (hm2 : 2 ≤ m) (_hm5 : m ≤ 5) :
    Stage2.packNum (Stage2.PT m) ≤ m - 1 := by
  apply Stage2.packNum_le_of
  intro P hmP hP
  have hsc : P.card = Stage2.sliceCount 5 P 0 m := by
    refine congrArg Finset.card ?_
    ext p
    by_cases hp : p ∈ P
    · have hpt := Stage2.mem_PT.mp (hmP hp)
      simp [hp]; omega
    · simp [hp]
  rw [hsc]
  exact Stage2.t5_le_all P hP hmP hm2
lemma a_small_exact :
    a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 2 ∧ a 5 = 3 ∧ a 6 = 4 ∧ a 7 = 6 ∧ a 8 = 7 ∧ a 9 = 9 := by
  obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := Stage1.lower_small
  have u2 : a 2 ≤ 1 := by
    rw [Stage1.a_eq_packNum, show 2 - 1 = 1 from rfl]
    have hle := Stage1.packNum_le_card (Stage1.PT 1)
    have hcard : (Stage1.PT 1).card = 1 := by decide
    omega
  have u3 : a 3 ≤ 1 := by rw [Stage1.a_eq_packNum, s1_eq_s2_packNum]; exact packNum_PT_le_of_le_5 (by omega) (by omega)
  have u4 : a 4 ≤ 2 := by rw [Stage1.a_eq_packNum, s1_eq_s2_packNum]; exact packNum_PT_le_of_le_5 (by omega) (by omega)
  have u5 : a 5 ≤ 3 := by rw [Stage1.a_eq_packNum, s1_eq_s2_packNum]; exact packNum_PT_le_of_le_5 (by omega) (by omega)
  have u6 : a 6 ≤ 4 := by rw [Stage1.a_eq_packNum, s1_eq_s2_packNum]; exact packNum_PT_le_of_le_5 (by omega) (by omega)
  have u7 : a 7 ≤ 6 := by
    rw [Stage1.a_eq_packNum, s1_eq_s2_packNum]; exact (Stage4.upper_all 6 (by omega)).trans (by decide)
  have u8 : a 8 ≤ 7 := by
    rw [Stage1.a_eq_packNum, s1_eq_s2_packNum]; exact (Stage4.upper_all 7 (by omega)).trans (by decide)
  have u9 : a 9 ≤ 9 := by
    rw [Stage1.a_eq_packNum, s1_eq_s2_packNum]; exact (Stage4.upper_all 8 (by omega)).trans (by decide)
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
lemma a_eq_formula_ge_7 {n : ℕ} (hn : 7 ≤ n) : a n = formula n := by
  by_cases hn7 : n = 7
  · subst hn7; rw [a_small_exact.2.2.2.2.2.1]; decide
  by_cases hn8 : n = 8
  · subst hn8; rw [a_small_exact.2.2.2.2.2.2.1]; decide
  by_cases hn9 : n = 9
  · subst hn9; rw [a_small_exact.2.2.2.2.2.2.2]; decide
  exact a_eq_formula_ge_10 (by omega)
lemma a_rec_ge_12 {n : ℕ} (hn : 12 ≤ n) : a n = a (n - 5) + n - 3 := by
  rw [a_eq_formula_ge_7 (by omega), a_eq_formula_ge_7 (by omega)]
  rw [show n = n - 1 + 1 from by omega, show n - 1 + 1 - 5 = n - 6 + 1 from by omega]
  rw [← a_pap_eq_formula, ← a_pap_eq_formula]
  have hs := Stage4.a_pap_sub5 (m := n - 1) (by omega)
  rw [show n - 1 - 5 = n - 6 from by omega] at hs
  have hle : 2 ≤ Stage2.a_pap (n - 6) + (n - 1) := by omega
  omega
lemma coeff_mul_X_pow_ite (F : PowerSeries ℚ) (d k : ℕ) :
    coeff k (F * X ^ d) = if d ≤ k then coeff (k - d) F else 0 := by
  rw [mul_comm]
  split_ifs with h
  · conv_lhs => rw [← Nat.sub_add_cancel h, coeff_X_pow_mul]
  · rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i, j⟩ hij
    simp at hij
    rw [coeff_X_pow, if_neg (by omega), zero_mul]
lemma coeff_mul_sub (F : PowerSeries ℚ) (k : ℕ) :
    coeff k (F * ((1 - X) ^ 2 * (1 - X ^ 5))) =
      (coeff k F) -
      (if 1 ≤ k then 2 * coeff (k - 1) F else 0) +
      (if 2 ≤ k then coeff (k - 2) F else 0) -
      (if 5 ≤ k then coeff (k - 5) F else 0) +
      (if 6 ≤ k then 2 * coeff (k - 6) F else 0) -
      (if 7 ≤ k then coeff (k - 7) F else 0) := by
  have hpoly : ((1 - X : PowerSeries ℚ) ^ 2 * (1 - X ^ 5)) =
      1 - C 2 * X + X ^ 2 - X ^ 5 + C 2 * X ^ 6 - X ^ 7 := by
    simp only [map_ofNat]; ring
  rw [hpoly]
  simp only [mul_sub, mul_add, mul_one, map_sub, map_add]
  have hc21 : coeff k (F * (C 2 * X)) = if 1 ≤ k then 2 * coeff (k - 1) F else 0 := by
    rw [show F * (C 2 * X) = C 2 * (F * X ^ 1) from by ring, coeff_C_mul, coeff_mul_X_pow_ite]
    split_ifs <;> simp
  have hc26 : coeff k (F * (C 2 * X ^ 6)) = if 6 ≤ k then 2 * coeff (k - 6) F else 0 := by
    rw [show F * (C 2 * X ^ 6) = C 2 * (F * X ^ 6) from by ring, coeff_C_mul, coeff_mul_X_pow_ite]
    split_ifs <;> simp
  rw [hc21, hc26, coeff_mul_X_pow_ite, coeff_mul_X_pow_ite, coeff_mul_X_pow_ite]
lemma gf_eq :
    (PowerSeries.mk fun n => (a (n + 2) : ℚ)) * ((1 - X) ^ 2 * (1 - X ^ 5)) =
      1 - X + X ^ 2 - X ^ 10 + X ^ 11 := by
  ext k
  rw [coeff_mul_sub]
  simp only [coeff_mk]
  have hR : coeff k (1 - X + X ^ 2 - X ^ 10 + X ^ 11 : PowerSeries ℚ) =
      (if k = 0 then 1 else 0) - (if k = 1 then 1 else 0) + (if k = 2 then 1 else 0) -
      (if k = 10 then 1 else 0) + (if k = 11 then 1 else 0) := by
    simp only [map_add, map_sub, coeff_one, coeff_X, coeff_X_pow]
  rw [hR]
  by_cases hk : k < 12
  · obtain ⟨h2, h3, h4, h5, h6, h7, h8, h9⟩ := a_small_exact
    have h10 : a 10 = 11 := by rw [a_eq_formula_ge_7 (by omega)]; decide
    have h11 : a 11 = 13 := by rw [a_eq_formula_ge_7 (by omega)]; decide
    have h12 : a 12 = 15 := by rw [a_eq_formula_ge_7 (by omega)]; decide
    have h13 : a 13 = 17 := by rw [a_eq_formula_ge_7 (by omega)]; decide
    interval_cases k <;> simp [h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13] <;> norm_num
  · have hk12 : 12 ≤ k := by omega
    have hif1 : 1 ≤ k := by omega
    have hif2 : 2 ≤ k := by omega
    have hif5 : 5 ≤ k := by omega
    have hif6 : 6 ≤ k := by omega
    have hif7 : 7 ≤ k := by omega
    simp only [hif1, hif2, hif5, hif6, hif7, ↓reduceIte]
    have hn0 : k ≠ 0 := by omega
    have hn1 : k ≠ 1 := by omega
    have hn2 : k ≠ 2 := by omega
    have hn10 : k ≠ 10 := by omega
    have hn11 : k ≠ 11 := by omega
    simp only [hn0, hn1, hn2, hn10, hn11, ↓reduceIte]
    have r2 := a_rec_ge_12 (n := k + 2) (by omega)
    have r1 := a_rec_ge_12 (n := k + 1) (by omega)
    have r0 := a_rec_ge_12 (n := k) (by omega)
    rw [show k + 2 - 5 = k - 3 from by omega] at r2
    rw [show k + 1 - 5 = k - 4 from by omega] at r1
    rw [show k - 1 + 2 = k + 1 from by omega, show k - 2 + 2 = k from by omega,
        show k - 5 + 2 = k - 3 from by omega, show k - 6 + 2 = k - 4 from by omega,
        show k - 7 + 2 = k - 5 from by omega]
    have ha2 : a (k - 3) + (k + 2) ≥ 3 := by omega
    have ha1 : a (k - 4) + (k + 1) ≥ 3 := by omega
    have ha0 : a (k - 5) + k ≥ 3 := by omega
    have q2 : (a (k + 2) : ℚ) = a (k - 3) + k - 1 := by
      have : a (k + 2) + 1 = a (k - 3) + k := by omega
      have hq : ((a (k + 2) + 1 : ℕ) : ℚ) = ((a (k - 3) + k : ℕ) : ℚ) := congrArg Nat.cast this
      push_cast at hq; linarith
    have q1 : (a (k + 1) : ℚ) = a (k - 4) + k - 2 := by
      have : a (k + 1) + 2 = a (k - 4) + k := by omega
      have hq : ((a (k + 1) + 2 : ℕ) : ℚ) = ((a (k - 4) + k : ℕ) : ℚ) := congrArg Nat.cast this
      push_cast at hq; linarith
    have q0 : (a k : ℚ) = a (k - 5) + k - 3 := by
      have : a k + 3 = a (k - 5) + k := by omega
      have hq : ((a k + 3 : ℕ) : ℚ) = ((a (k - 5) + k : ℕ) : ℚ) := congrArg Nat.cast this
      push_cast at hq; linarith
    linarith
end Stage5

theorem OMA.solution : type_of% @OMA.S_oeis_a085680.main := by
  refine ⟨fun n hn => ?_, Stage5.gf_eq⟩
  have h := Stage5.a_eq_formula_ge_10 hn
  have hm5 : n % 5 < 5 := Nat.mod_lt n (by omega)
  interval_cases hmod : n % 5 <;> simp_all [Stage1.formula]
