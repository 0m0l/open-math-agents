import OMAReductions.R_oeis_a257639_R1

-- Step oeis-a257639.R1.H1: hypothesis H1 of reduction oeis-a257639.R1
-- Credit: @shingokmg

open Finset OMA.S_oeis_a257639

private lemma two_mul_lt_pairs (t : Finset ℕ) :
    2 * (t.offDiag.filter fun p => p.1 < p.2).card = t.offDiag.card := by
  have hdisj : Disjoint (t.offDiag.filter fun p => p.1 < p.2)
      (t.offDiag.filter fun p => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [mem_filter] at h1 h2
    omega
  have hunion : (t.offDiag.filter fun p => p.1 < p.2) ∪
      (t.offDiag.filter fun p => p.2 < p.1) = t.offDiag := by
    ext p
    simp only [mem_union, mem_filter, mem_offDiag]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro ⟨h1, h2, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · left; exact ⟨⟨h1, h2, hne⟩, h⟩
      · right; exact ⟨⟨h1, h2, hne⟩, h⟩
  have hsym : (t.offDiag.filter fun p => p.2 < p.1).card =
      (t.offDiag.filter fun p => p.1 < p.2).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [mem_filter, mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
    · intro p1 _ p2 _ h
      ext <;> simp_all
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by ext <;> rfl⟩
      simp only [mem_filter, mem_offDiag] at hp ⊢
      exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, hp.2⟩
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, hsym] at hcard
  omega

theorem OMA.solution : OMA.R_oeis_a257639_R1.H1 := by
  intro n k hn hnk hpos
  have hk1 : 1 ≤ k := by nlinarith
  classical
  let fibers (m : ℕ) := (Icc 1 n).powerset.filter fun s => s.card = m ∧ ∑ i ∈ s, i = n
  let legalMerges (t : Finset ℕ) := t.offDiag.filter fun p => p.1 + p.2 ∉ t
  let cuts (s : Finset ℕ) := s.sigma fun m => Ico 1 m
  let legalSplits (s : Finset ℕ) := (cuts s).filter fun p => p.2 ∉ s
  -- 1. Lower bound on legalMerges for t ∈ fibers (k + 1)
  have hmerge_lb : ∀ t ∈ fibers (k + 1), k * (k + 1) ≤ 2 * (legalMerges t).card := by
    intro t ht
    have hmem : t ⊆ Icc 1 n ∧ t.card = k + 1 ∧ ∑ i ∈ t, i = n := by simpa [fibers] using ht
    have hbad_le : (t.offDiag.filter fun p => p.1 + p.2 ∈ t).card ≤
        (t.offDiag.filter fun p => p.1 < p.2).card := by
      apply Finset.card_le_card_of_injOn (fun p => (p.1, p.1 + p.2))
      · intro p hp
        simp only [Finset.mem_coe, mem_filter, mem_offDiag] at hp ⊢
        have hb1 : 1 ≤ p.2 := (mem_Icc.mp (hmem.1 hp.1.2.1)).1
        exact ⟨⟨hp.1.1, hp.2, by omega⟩, by omega⟩
      · intro p1 _ p2 _ h
        simp only [Prod.mk.injEq] at h
        ext
        · exact h.1
        · omega
    have hpart := Finset.card_filter_add_card_filter_not (s := t.offDiag) (fun p => p.1 + p.2 ∈ t)
    have h2 := two_mul_lt_pairs t
    have hoff : t.offDiag.card = k * (k + 1) := by
      rw [Finset.offDiag_card, hmem.2.1]
      have hle : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_self (k + 1)
      zify [hle]
      ring
    change _ ≤ 2 * (t.offDiag.filter fun p => p.1 + p.2 ∉ t).card
    omega
  -- 2. Upper bound on legalSplits for s ∈ fibers k
  have hsplit_ub : ∀ s ∈ fibers k, 2 * (legalSplits s).card + k * (k + 1) ≤ 2 * n := by
    intro s hs
    have hmem : s ⊆ Icc 1 n ∧ s.card = k ∧ ∑ i ∈ s, i = n := by simpa [fibers] using hs
    have hcuts_card : (cuts s).card + k = n := by
      simp only [cuts, card_sigma, Nat.card_Ico]
      have hge1 : ∀ i ∈ s, 1 ≤ i := fun i hi => (mem_Icc.mp (hmem.1 hi)).1
      rw [Finset.sum_tsub_distrib s hge1]
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hmem.2.1, hmem.2.2]
      have hkle : k ≤ n := by
        calc k = ∑ _ ∈ s, 1 := by simp [hmem.2.1]
          _ ≤ ∑ i ∈ s, i := Finset.sum_le_sum hge1
          _ = n := hmem.2.2
      omega
    have hbad_ge : (s.offDiag.filter fun p => p.1 < p.2).card ≤
        ((cuts s).filter fun p => p.2 ∈ s).card := by
      apply Finset.card_le_card_of_injOn (fun p => (⟨p.2, p.1⟩ : Σ _ : ℕ, ℕ))
      · intro p hp
        simp only [Finset.mem_coe, mem_filter, mem_offDiag] at hp
        simp only [Finset.mem_coe, cuts, mem_filter, mem_sigma, mem_Ico]
        have ha1 : 1 ≤ p.1 := (mem_Icc.mp (hmem.1 hp.1.1)).1
        exact ⟨⟨hp.1.2.1, ha1, hp.2⟩, hp.1.1⟩
      · intro p1 _ p2 _ h
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        ext
        · exact h.2
        · exact h.1
    have hpart := Finset.card_filter_add_card_filter_not (s := cuts s) (fun p => p.2 ∈ s)
    have h2 := two_mul_lt_pairs s
    have hoff : s.offDiag.card + k = k * k := by
      rw [Finset.offDiag_card, hmem.2.1]
      have : k ≤ k * k := Nat.le_mul_self k
      omega
    change 2 * ((cuts s).filter fun p => p.2 ∉ s).card + k * (k + 1) ≤ 2 * n
    have hkk : k * (k + 1) = k * k + k := by ring
    omega
  -- 3. Injection from (fibers (k + 1)).sigma legalMerges into (fibers k).sigma legalSplits
  let mergeSet (t : Finset ℕ) (a b : ℕ) := insert (a + b) ((t.erase a).erase b)
  let edgeMap (x : Σ _ : Finset ℕ, ℕ × ℕ) : Σ _ : Finset ℕ, Σ _ : ℕ, ℕ :=
    ⟨mergeSet x.1 x.2.1 x.2.2, ⟨x.2.1 + x.2.2, x.2.1⟩⟩
  let edgeInv (y : Σ _ : Finset ℕ, Σ _ : ℕ, ℕ) : Σ _ : Finset ℕ, ℕ × ℕ :=
    ⟨insert y.2.2 (insert (y.2.1 - y.2.2) (y.1.erase y.2.1)), (y.2.2, y.2.1 - y.2.2)⟩
  have hedges : ((fibers (k + 1)).sigma legalMerges).card ≤
      ((fibers k).sigma legalSplits).card := by
    apply Finset.card_le_card_of_injOn edgeMap
    · rintro ⟨t, a, b⟩ hx
      simp only [Finset.mem_coe, mem_sigma, legalMerges, mem_filter, mem_offDiag] at hx
      obtain ⟨ht, ⟨ha, hb, hab⟩, hab_not⟩ := hx
      have hmem : t ⊆ Icc 1 n ∧ t.card = k + 1 ∧ ∑ i ∈ t, i = n := by simpa [fibers] using ht
      have ha1 : 1 ≤ a := (mem_Icc.mp (hmem.1 ha)).1
      have hb1 : 1 ≤ b := (mem_Icc.mp (hmem.1 hb)).1
      have hsum_ab : a + b ≤ n := by
        have hsub : ({a, b} : Finset ℕ) ⊆ t := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have hle := Finset.sum_le_sum_of_subset (f := fun i => i) hsub
        rw [Finset.sum_pair hab, hmem.2.2] at hle
        exact hle
      have hb_er : b ∈ t.erase a := mem_erase.mpr ⟨hab.symm, hb⟩
      have hab_not_er : a + b ∉ (t.erase a).erase b := fun h =>
        hab_not (mem_of_mem_erase (mem_of_mem_erase h))
      have hms_sub : mergeSet t a b ⊆ Icc 1 n := by
        intro z hz
        simp only [mergeSet, mem_insert, mem_erase] at hz
        rcases hz with rfl | ⟨_, _, hzt⟩
        · exact mem_Icc.mpr ⟨by omega, hsum_ab⟩
        · exact hmem.1 hzt
      have hms_card : (mergeSet t a b).card = k := by
        rw [Finset.card_insert_of_notMem hab_not_er,
          Finset.card_erase_of_mem hb_er, Finset.card_erase_of_mem ha, hmem.2.1]
        omega
      have hms_sum : ∑ i ∈ mergeSet t a b, i = n := by
        have h1 := Finset.add_sum_erase t (fun i => i) ha
        have h2 := Finset.add_sum_erase (t.erase a) (fun i => i) hb_er
        dsimp only [mergeSet]
        rw [Finset.sum_insert hab_not_er]
        linarith [h1, h2, hmem.2.2]
      simp only [Finset.mem_coe, edgeMap, mem_sigma, legalSplits, cuts, mem_filter, mem_Ico]
      refine ⟨by simpa [fibers] using ⟨hms_sub, hms_card, hms_sum⟩,
        ⟨mem_insert_self _ _, ha1, by omega⟩, ?_⟩
      simp only [mergeSet, mem_insert, mem_erase]
      rintro (h | ⟨_, h, _⟩) <;> omega
    · have hinv : ∀ x ∈ ((fibers (k + 1)).sigma legalMerges : Set _), edgeInv (edgeMap x) = x := by
        rintro ⟨t, a, b⟩ hx
        simp only [Finset.mem_coe, mem_sigma, legalMerges, mem_filter, mem_offDiag] at hx
        obtain ⟨ht, ⟨ha, hb, hab⟩, hab_not⟩ := hx
        have hmem : t ⊆ Icc 1 n ∧ t.card = k + 1 ∧ ∑ i ∈ t, i = n := by simpa [fibers] using ht
        have ha1 : 1 ≤ a := (mem_Icc.mp (hmem.1 ha)).1
        have hb1 : 1 ≤ b := (mem_Icc.mp (hmem.1 hb)).1
        have hab_not_er : a + b ∉ (t.erase a).erase b := fun h =>
          hab_not (mem_of_mem_erase (mem_of_mem_erase h))
        simp only [edgeInv, edgeMap, mergeSet, Finset.erase_insert hab_not_er,
          Nat.add_sub_cancel_left]
        congr 1
        ext z
        simp only [mem_insert, mem_erase]
        by_cases hza : z = a
        · subst hza; simp [ha]
        · by_cases hzb : z = b
          · subst hzb; simp [hb]
          · simp [hza, hzb]
      intro x hx y hy hxy
      rw [← hinv x hx, ← hinv y hy, hxy]
  -- 4. Combine bounds
  have hQ1 : (fibers (k + 1)).card = Q n (k + 1) := rfl
  have hQ0 : (fibers k).card = Q n k := rfl
  have hsum_lb : k * (k + 1) * Q n (k + 1) ≤ 2 * ((fibers (k + 1)).sigma legalMerges).card := by
    rw [Finset.card_sigma, Finset.mul_sum, ← hQ1]
    calc k * (k + 1) * (fibers (k + 1)).card
        = ∑ _t ∈ fibers (k + 1), k * (k + 1) := by simp [mul_comm]
      _ ≤ ∑ t ∈ fibers (k + 1), 2 * (legalMerges t).card := Finset.sum_le_sum hmerge_lb
  have hsum_ub : 2 * ((fibers k).sigma legalSplits).card + k * (k + 1) * Q n k ≤ 2 * n * Q n k := by
    rw [Finset.card_sigma, Finset.mul_sum, ← hQ0]
    calc (∑ s ∈ fibers k, 2 * (legalSplits s).card) + k * (k + 1) * (fibers k).card
        = ∑ s ∈ fibers k, (2 * (legalSplits s).card + k * (k + 1)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ _s ∈ fibers k, 2 * n := Finset.sum_le_sum hsplit_ub
      _ = 2 * n * (fibers k).card := by simp [mul_comm]
  have hcomb : k * (k + 1) * (Q n (k + 1) + Q n k) ≤ 2 * n * Q n k := by
    have : 2 * ((fibers (k + 1)).sigma legalMerges).card ≤
        2 * ((fibers k).sigma legalSplits).card := Nat.mul_le_mul_left 2 hedges
    nlinarith
  have hkpos : 0 < k * (k + 1) := by nlinarith
  have h2n_lt : 2 * n < 2 * (k * (k + 1)) := by nlinarith
  nlinarith
