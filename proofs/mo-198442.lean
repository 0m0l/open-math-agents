import OMAStatements.S_mo_198442

open scoped Pointwise

lemma OMA.rep_lower (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (x : ZMod p) :
    A.card + B.card ≤ p + OMA.S_mo_198442.repCount p A B x := by
  have hT : (B.image (fun b => x - b)).card = B.card := by
    apply Finset.card_image_of_injective
    intro a b h
    simpa using h
  have hrep : OMA.S_mo_198442.repCount p A B x = (A ∩ B.image (fun b => x - b)).card := by
    unfold OMA.S_mo_198442.repCount
    apply Finset.card_bij (fun q _ => q.1)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      simp only [Finset.mem_inter, Finset.mem_image]
      exact ⟨hq.1.1, q.2, hq.1.2, by linear_combination -hq.2⟩
    · intro q1 hq1 q2 hq2 h
      simp only [Finset.mem_filter, Finset.mem_product] at hq1 hq2 h
      apply Prod.ext h
      linear_combination hq1.2 - hq2.2 - h
    · intro a ha
      simp only [Finset.mem_inter, Finset.mem_image] at ha
      obtain ⟨haA, b, hb, hba⟩ := ha
      refine ⟨(a, b), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨haA, hb⟩, by linear_combination -hba⟩
  have hunion := Finset.card_union_add_card_inter A (B.image (fun b => x - b))
  have hle : (A ∪ B.image (fun b => x - b)).card ≤ p := by
    have := Finset.card_le_univ (A ∪ B.image (fun b => x - b))
    rw [ZMod.card] at this
    exact this
  rw [hrep]
  rw [hT] at hunion
  omega

lemma OMA.sum_Icc_ite_min (t r : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, (if i ≤ r then (1 : ℕ) else 0) = min t r := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega), ih]
    by_cases h : n + 1 ≤ r
    · rw [if_pos h]
      simp only [min_def]
      split_ifs <;> omega
    · rw [if_neg h]
      simp only [min_def]
      split_ifs <;> omega

lemma OMA.sum_numAtLeast_eq (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (t : ℕ) :
    ∑ i ∈ Finset.Icc 1 t, OMA.S_mo_198442.numAtLeast p A B i =
      ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) := by
  simp only [OMA.S_mo_198442.numAtLeast, Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  exact OMA.sum_Icc_ite_min t (OMA.S_mo_198442.repCount p A B x)

lemma OMA.repCount_le (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (x : ZMod p) :
    OMA.S_mo_198442.repCount p A B x ≤ B.card := by
  unfold OMA.S_mo_198442.repCount
  apply Finset.card_le_card_of_injOn (fun q : ZMod p × ZMod p => q.2)
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq
    exact hq.1.2
  · intro q1 hq1 q2 hq2 h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq1 hq2
    dsimp only at h
    refine Prod.ext ?_ h
    linear_combination hq1.2 - hq2.2 - h

lemma OMA.sum_repCount (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) :
    ∑ x : ZMod p, OMA.S_mo_198442.repCount p A B x = A.card * B.card := by
  unfold OMA.S_mo_198442.repCount
  rw [← Finset.card_product]
  exact (Finset.card_eq_sum_card_fiberwise (f := fun q : ZMod p × ZMod p => q.1 + q.2)
    (fun _ _ => Finset.mem_univ _)).symm

lemma OMA.cd_zmod (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hA : A.Nonempty) (hB : B.Nonempty) :
    min p (A.card + B.card - 1) ≤ (A + B).card := by
  first
  | exact ZMod.min_le_card_add A B hA hB
  | exact ZMod.min_le_card_add hA hB
  | exact ZMod.cauchy_davenport A B hA hB
  | exact ZMod.cauchy_davenport A B Fact.out hA hB
  | exact ZMod.cauchy_davenport Fact.out A B hA hB
  | (apply ZMod.min_le_card_add <;> (first | assumption | exact Fact.out))
  | (apply ZMod.cauchy_davenport <;> (first | assumption | exact Fact.out))

lemma OMA.pollard_one (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hBA : B.card ≤ A.card)
    (hB : 2 ≤ B.card) (h : A.card + B.card ≤ p + 1) :
    1 * (A.card + B.card - 1) ≤ ∑ x : ZMod p, min 1 (OMA.S_mo_198442.repCount p A B x) := by
  have hsum : ∑ x : ZMod p, min 1 (OMA.S_mo_198442.repCount p A B x) = (A + B).card := by
    have hset : A + B = Finset.univ.filter (fun x : ZMod p => 1 ≤ OMA.S_mo_198442.repCount p A B x) := by
      ext x
      rw [Finset.mem_add, Finset.mem_filter]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        unfold OMA.S_mo_198442.repCount
        exact Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨(a, b), by simp [ha, hb]⟩)
      · rintro ⟨-, hpos⟩
        unfold OMA.S_mo_198442.repCount at hpos
        obtain ⟨⟨a, b⟩, hq⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos)
        simp only [Finset.mem_filter, Finset.mem_product] at hq
        exact ⟨a, hq.1.1, b, hq.1.2, hq.2⟩
    rw [hset, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with hx
    · exact min_eq_left hx
    · have h0 : OMA.S_mo_198442.repCount p A B x = 0 := by omega
      rw [h0]
      simp
  rw [hsum]
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hBne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hcd : min p (A.card + B.card - 1) ≤ (A + B).card := OMA.cd_zmod p A B hAne hBne
  have hp : min p (A.card + B.card - 1) = A.card + B.card - 1 := min_eq_right (by omega)
  rw [hp] at hcd
  rw [one_mul]
  exact hcd

lemma OMA.pollard_transform (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hBA : B.card ≤ A.card)
    (t : ℕ) (e : ZMod p) :
    ∃ A' B' : Finset (ZMod p), A'.card + B'.card = A.card + B.card ∧ B'.card ≤ A'.card ∧
      B'.card = (B.filter (fun b => b + e ∈ A)).card ∧
      ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A' B' x) ≤
        ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) := by
  have hC : (B.image (fun b => b + e)).card = B.card := by
    apply Finset.card_image_of_injective
    intro a b h
    simpa using h
  have hAC : (B.filter (fun b => b + e ∈ A)).card = (A ∩ B.image (fun b => b + e)).card := by
    apply Finset.card_bij (fun b _ => b + e)
    · intro b hb
      simp only [Finset.mem_filter] at hb
      simp only [Finset.mem_inter, Finset.mem_image]
      exact ⟨hb.2, b, hb.1, rfl⟩
    · intro b1 _ b2 _ h
      simpa using h
    · intro a ha
      simp only [Finset.mem_inter, Finset.mem_image] at ha
      obtain ⟨haA, b, hb, hba⟩ := ha
      refine ⟨b, ?_, hba⟩
      simp only [Finset.mem_filter]
      exact ⟨hb, by rw [hba]; exact haA⟩
  refine ⟨A ∪ B.image (fun b => b + e), B.filter (fun b => b + e ∈ A), ?_, ?_, rfl, ?_⟩
  · have hu := Finset.card_union_add_card_inter A (B.image (fun b => b + e))
    omega
  · have h1 := Finset.card_filter_le B (fun b => b + e ∈ A)
    have h2 : A.card ≤ (A ∪ B.image (fun b => b + e)).card :=
      Finset.card_le_card (fun y hy => Finset.mem_union_left _ hy)
    omega
  · apply Finset.sum_le_sum
    intro x _
    apply min_le_min le_rfl
    unfold OMA.S_mo_198442.repCount
    apply Finset.card_le_card_of_injOn
      (fun q : ZMod p × ZMod p => if q.1 ∈ A then q else (q.2 + e, q.1 - e))
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_image] at hq
      obtain ⟨⟨ha, hb, hbe⟩, hsum⟩ := hq
      by_cases hqa : q.1 ∈ A
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, if_pos hqa]
        exact ⟨⟨hqa, hb⟩, hsum⟩
      · rcases ha with ha | ⟨c, hc, hce⟩
        · exact absurd ha hqa
        · have hc' : q.1 - e ∈ B := by
            rw [← hce]
            simpa using hc
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, if_neg hqa]
          refine ⟨⟨hbe, hc'⟩, ?_⟩
          show q.2 + e + (q.1 - e) = x
          linear_combination hsum
    · intro q1 hq1 q2 hq2 h
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_image] at hq1 hq2
      obtain ⟨⟨ha1, hb1, hbe1⟩, hs1⟩ := hq1
      obtain ⟨⟨ha2, hb2, hbe2⟩, hs2⟩ := hq2
      by_cases h1 : q1.1 ∈ A <;> by_cases h2 : q2.1 ∈ A
      · simp only [if_pos h1, if_pos h2] at h
        exact h
      · simp only [if_pos h1, if_neg h2] at h
        have h' : q1.2 = q2.1 - e := congrArg Prod.snd h
        have h3 : q2.1 = q1.2 + e := by
          rw [h']
          ring
        exfalso
        apply h2
        rw [h3]
        exact hbe1
      · simp only [if_neg h1, if_pos h2] at h
        have h' : q1.1 - e = q2.2 := congrArg Prod.snd h
        have h3 : q1.1 = q2.2 + e := by
          rw [← h']
          ring
        exfalso
        apply h1
        rw [h3]
        exact hbe2
      · simp only [if_neg h1, if_neg h2] at h
        have hf : q1.2 + e = q2.2 + e := congrArg Prod.fst h
        have hs : q1.1 - e = q2.1 - e := congrArg Prod.snd h
        exact Prod.ext (by linear_combination hs) (by linear_combination hf)

lemma OMA.pg_E_shift (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (s : ZMod p) (t : ℕ) :
    ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) =
      ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p (A.image (fun a => a - s)) (B.image (fun b => b + s)) x) := by
  apply Finset.sum_congr rfl
  intro x _
  have hrc : OMA.S_mo_198442.repCount p A B x
      = OMA.S_mo_198442.repCount p (A.image (fun a => a - s)) (B.image (fun b => b + s)) x := by
    unfold OMA.S_mo_198442.repCount
    apply Finset.card_bij (fun q _ => (q.1 - s, q.2 + s))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨⟨Finset.mem_image_of_mem _ hq.1.1, Finset.mem_image_of_mem _ hq.1.2⟩, ?_⟩
      linear_combination hq.2
    · intro q1 _ q2 _ h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext ?_ ?_
      · linear_combination h.1
      · linear_combination h.2
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image] at hb
      obtain ⟨⟨⟨a, ha, ha'⟩, ⟨c, hc, hc'⟩⟩, hsum⟩ := hb
      refine ⟨(a, c), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨ha, hc⟩, ?_⟩
        show a + c = x
        linear_combination ha' + hc' + hsum
      · exact Prod.ext ha' hc'
  rw [hrc]

lemma OMA.pgE_sub_rc_ite (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (x : ZMod p) :
    OMA.S_mo_198442.repCount p A B x = ∑ b' ∈ B, (if x - b' ∈ A then (1 : ℕ) else 0) := by
  unfold OMA.S_mo_198442.repCount
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b' _
  have hiff : ∀ a : ZMod p, (a + b' = x) ↔ (a = x - b') := fun a => by
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  simp only [hiff]
  simp

lemma OMA.pgE_sub_pt (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (b : ZMod p) (hb : b ∈ B)
    (t : ℕ) (x : ZMod p) :
    min t (OMA.S_mo_198442.repCount p A B x) =
      min t (OMA.S_mo_198442.repCount p A (B.erase b) x) +
        (if x - b ∈ A ∧ OMA.S_mo_198442.repCount p A B x ≤ t then (1 : ℕ) else 0) := by
  have key := Finset.add_sum_erase B (fun b' => if x - b' ∈ A then (1 : ℕ) else 0) hb
  have h1 : OMA.S_mo_198442.repCount p A B x =
      (if x - b ∈ A then (1 : ℕ) else 0) + OMA.S_mo_198442.repCount p A (B.erase b) x := by
    rw [OMA.pgE_sub_rc_ite, OMA.pgE_sub_rc_ite]
    exact key.symm
  by_cases hm : x - b ∈ A
  · have h1' : OMA.S_mo_198442.repCount p A B x = 1 + OMA.S_mo_198442.repCount p A (B.erase b) x := by
      rw [h1, if_pos hm]
    rw [h1']
    simp only [hm, true_and]
    by_cases hs : 1 + OMA.S_mo_198442.repCount p A (B.erase b) x ≤ t
    · rw [if_pos hs]
      rw [min_def, min_def]
      split_ifs <;> omega
    · rw [if_neg hs]
      rw [min_def, min_def]
      split_ifs <;> omega
  · have h0 : OMA.S_mo_198442.repCount p A B x = OMA.S_mo_198442.repCount p A (B.erase b) x := by
      rw [h1, if_neg hm, zero_add]
    rw [h0]
    simp [hm]

lemma OMA.pgE_sub_dec (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (t : ℕ) (b : ZMod p) (hb : b ∈ B) :
    ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) =
      ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A (B.erase b) x) +
        (Finset.univ.filter (fun x : ZMod p => x - b ∈ A ∧ OMA.S_mo_198442.repCount p A B x ≤ t)).card := by
  have hsum : ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) =
      ∑ x : ZMod p, (min t (OMA.S_mo_198442.repCount p A (B.erase b) x) +
        (if x - b ∈ A ∧ OMA.S_mo_198442.repCount p A B x ≤ t then (1 : ℕ) else 0)) :=
    Finset.sum_congr rfl (fun x _ => OMA.pgE_sub_pt p A B b hb t x)
  rw [hsum, Finset.sum_add_distrib, Finset.card_filter]

lemma OMA.pg_E_sub_pick_dc (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (t : ℕ) :
    ∑ b ∈ B, (Finset.univ.filter (fun x : ZMod p => x - b ∈ A ∧ OMA.S_mo_198442.repCount p A B x ≤ t)).card =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod p => OMA.S_mo_198442.repCount p A B x ≤ t),
        (B.filter (fun b => x - b ∈ A)).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : OMA.S_mo_198442.repCount p A B x ≤ t
  · simp [hx]
  · simp [hx]

lemma OMA.repCount_sum_ite (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (x : ZMod p) :
    OMA.S_mo_198442.repCount p A B x = ∑ b' ∈ B, (if x - b' ∈ A then (1 : ℕ) else 0) := by
  unfold OMA.S_mo_198442.repCount
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b' _
  have hiff : ∀ a : ZMod p, (a + b' = x) ↔ (a = x - b') := fun a => by
    constructor
    · intro h
      linear_combination h
    · intro h
      linear_combination h
  simp only [hiff]
  simp

lemma OMA.pg_noE_pt (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (b : ZMod p) (hb : b ∈ B)
    (t : ℕ) (x : ZMod p) :
    min t (OMA.S_mo_198442.repCount p A B x) =
      min t (OMA.S_mo_198442.repCount p A (B.erase b) x) +
        (if x - b ∈ A ∧ OMA.S_mo_198442.repCount p A B x ≤ t then (1 : ℕ) else 0) := by
  have key := Finset.add_sum_erase B (fun b' => if x - b' ∈ A then (1 : ℕ) else 0) hb
  have h1 : OMA.S_mo_198442.repCount p A B x =
      (if x - b ∈ A then (1 : ℕ) else 0) + OMA.S_mo_198442.repCount p A (B.erase b) x := by
    rw [OMA.repCount_sum_ite, OMA.repCount_sum_ite]
    exact key.symm
  by_cases hm : x - b ∈ A
  · have h1' : OMA.S_mo_198442.repCount p A B x = 1 + OMA.S_mo_198442.repCount p A (B.erase b) x := by
      rw [h1, if_pos hm]
    rw [h1']
    simp only [hm, true_and]
    by_cases hs : 1 + OMA.S_mo_198442.repCount p A (B.erase b) x ≤ t
    · rw [if_pos hs]
      rw [min_def, min_def]
      split_ifs <;> omega
    · rw [if_neg hs]
      rw [min_def, min_def]
      split_ifs <;> omega
  · have h0 : OMA.S_mo_198442.repCount p A B x = OMA.S_mo_198442.repCount p A (B.erase b) x := by
      rw [h1, if_neg hm, zero_add]
    rw [h0]
    simp [hm]

lemma OMA.pg_noE_dec (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (t : ℕ) (b : ZMod p) (hb : b ∈ B) :
    ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) =
      ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A (B.erase b) x) +
        (Finset.univ.filter (fun x : ZMod p => x - b ∈ A ∧ OMA.S_mo_198442.repCount p A B x ≤ t)).card := by
  have hsum : ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) =
      ∑ x : ZMod p, (min t (OMA.S_mo_198442.repCount p A (B.erase b) x) +
        (if x - b ∈ A ∧ OMA.S_mo_198442.repCount p A B x ≤ t then (1 : ℕ) else 0)) :=
    Finset.sum_congr rfl (fun x _ => OMA.pg_noE_pt p A B b hb t x)
  rw [hsum, Finset.sum_add_distrib, Finset.card_filter]

lemma OMA.pg_noE_fiber (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (t : ℕ) :
    ∑ b ∈ B, (Finset.univ.filter (fun x : ZMod p => x - b ∈ A ∧ OMA.S_mo_198442.repCount p A B x ≤ t)).card =
      ∑ x ∈ Finset.univ.filter (fun x : ZMod p => OMA.S_mo_198442.repCount p A B x ≤ t),
        OMA.S_mo_198442.repCount p A B x := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : OMA.S_mo_198442.repCount p A B x ≤ t
  · simp only [hx, and_true, if_true, ite_true]
    exact (OMA.repCount_sum_ite p A B x).symm
  · simp [hx]

lemma OMA.plt_exists_e (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hBA : B.card ≤ A.card)
    (hA : A.card < p) (hB : 2 ≤ B.card) :
    ∃ e : ZMod p, 1 ≤ (B.filter (fun b => b + e ∈ A)).card ∧
      (B.filter (fun b => b + e ∈ A)).card < B.card := by
  by_contra hcon
  have key : ∀ e : ZMod p, ∀ b ∈ B, 1 ≤ (B.filter (fun b => b + e ∈ A)).card → b + e ∈ A := by
    intro e b hb h1
    have h2 : B.card ≤ (B.filter (fun b => b + e ∈ A)).card := by
      by_contra h
      exact hcon ⟨e, h1, by omega⟩
    have heq : B.filter (fun b => b + e ∈ A) = B :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h2
    have hmem : b ∈ B.filter (fun b => b + e ∈ A) := by
      rw [heq]
      exact hb
    exact (Finset.mem_filter.mp hmem).2
  obtain ⟨b0, hb0, b1, hb1, hne⟩ := Finset.one_lt_card.mp (show 1 < B.card by omega)
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  obtain ⟨d, hd_def⟩ : ∃ d : ZMod p, d = b1 - b0 := ⟨_, rfl⟩
  have hd : d ≠ 0 := by
    rw [hd_def]
    exact sub_ne_zero.mpr (Ne.symm hne)
  have step : ∀ a ∈ A, a + d ∈ A := by
    intro a ha
    have hb0a : b0 + (a - b0) = a := by ring
    have h1pos : 0 < (B.filter (fun b => b + (a - b0) ∈ A)).card :=
      Finset.card_pos.mpr ⟨b0, Finset.mem_filter.mpr ⟨hb0, by rw [hb0a]; exact ha⟩⟩
    have h1 : 1 ≤ (B.filter (fun b => b + (a - b0) ∈ A)).card := by omega
    have h2 := key (a - b0) b1 hb1 h1
    have e' : b1 + (a - b0) = a + d := by
      rw [hd_def]
      ring
    rw [e'] at h2
    exact h2
  have allk : ∀ k : ℕ, ∀ a ∈ A, a + (k : ZMod p) * d ∈ A := by
    intro k
    induction k with
    | zero =>
      intro a ha
      simpa using ha
    | succ n ih =>
      intro a ha
      have e : a + ((n + 1 : ℕ) : ZMod p) * d = (a + d) + (n : ZMod p) * d := by
        push_cast
        ring
      rw [e]
      exact ih (a + d) (step a ha)
  have hall : ∀ x : ZMod p, x ∈ A := by
    intro x
    have hinv : (x - a0) * d⁻¹ * d = x - a0 := by
      first
        | (rw [mul_assoc, inv_mul_cancel₀ hd, mul_one])
        | (simp [hd])
        | (field_simp)
    have hx : a0 + ((((x - a0) * d⁻¹).val : ℕ) : ZMod p) * d = x := by
      first
        | (rw [ZMod.natCast_zmod_val, hinv]; ring)
        | (rw [ZMod.nat_cast_zmod_val, hinv]; ring)
    have hm := allk ((x - a0) * d⁻¹).val a0 ha0
    rw [hx] at hm
    exact hm
  have hAu : A = Finset.univ := Finset.eq_univ_of_forall hall
  rw [hAu, Finset.card_univ, ZMod.card] at hA
  exact lt_irrefl _ hA

lemma OMA.plt_pw_aux (p : ℕ) [Fact p.Prime] (A B B1 : Finset (ZMod p)) (e x : ZMod p)
    (hB1 : ∀ b, b ∈ B1 ↔ b ∈ B ∧ b + e ∈ A) :
    OMA.S_mo_198442.repCount p (A ∪ B.image (fun b => b + e)) B1 x +
      OMA.S_mo_198442.repCount p (A \ B1.image (fun b => b + e)) (B \ B1) x ≤
      OMA.S_mo_198442.repCount p A B x := by
  unfold OMA.S_mo_198442.repCount
  have hinj : Set.InjOn (fun q : ZMod p × ZMod p => if q.1 ∈ A then q else (q.2 + e, q.1 - e))
      ↑(((A ∪ B.image (fun b => b + e)) ×ˢ B1).filter (fun q => q.1 + q.2 = x)) := by
    intro q1 hq1 q2 hq2 h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
      Finset.mem_image, hB1] at hq1 hq2
    obtain ⟨⟨ha1, hb1, hbe1⟩, hs1⟩ := hq1
    obtain ⟨⟨ha2, hb2, hbe2⟩, hs2⟩ := hq2
    by_cases h1 : q1.1 ∈ A <;> by_cases h2 : q2.1 ∈ A
    · simp only [if_pos h1, if_pos h2] at h
      exact h
    · simp only [if_pos h1, if_neg h2] at h
      have h' : q1.2 = q2.1 - e := congrArg Prod.snd h
      have h3 : q2.1 = q1.2 + e := by
        rw [h']
        ring
      exfalso
      apply h2
      rw [h3]
      exact hbe1
    · simp only [if_neg h1, if_pos h2] at h
      have h' : q1.1 - e = q2.2 := congrArg Prod.snd h
      have h3 : q1.1 = q2.2 + e := by
        rw [← h']
        ring
      exfalso
      apply h1
      rw [h3]
      exact hbe2
    · simp only [if_neg h1, if_neg h2] at h
      have hf : q1.2 + e = q2.2 + e := congrArg Prod.fst h
      have hs : q1.1 - e = q2.1 - e := congrArg Prod.snd h
      exact Prod.ext (by linear_combination hs) (by linear_combination hf)
  have hsub1 : (((A ∪ B.image (fun b => b + e)) ×ˢ B1).filter (fun q => q.1 + q.2 = x)).image
      (fun q : ZMod p × ZMod p => if q.1 ∈ A then q else (q.2 + e, q.1 - e)) ⊆
      (A ×ˢ B).filter (fun q => q.1 + q.2 = x) := by
    intro y hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image, hB1] at hq
    obtain ⟨⟨ha, hb, hbe⟩, hsum⟩ := hq
    by_cases hqa : q.1 ∈ A
    · simp only [Finset.mem_filter, Finset.mem_product, if_pos hqa]
      exact ⟨⟨hqa, hb⟩, hsum⟩
    · rcases ha with ha | ⟨c, hc, hce⟩
      · exact absurd ha hqa
      · have hc' : q.1 - e ∈ B := by
          rw [← hce]
          simpa using hc
        simp only [Finset.mem_filter, Finset.mem_product, if_neg hqa]
        refine ⟨⟨hbe, hc'⟩, ?_⟩
        show q.2 + e + (q.1 - e) = x
        linear_combination hsum
  have hsub2 : ((A \ B1.image (fun b => b + e)) ×ˢ (B \ B1)).filter (fun q => q.1 + q.2 = x) ⊆
      (A ×ˢ B).filter (fun q => q.1 + q.2 = x) := by
    intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff] at hq ⊢
    exact ⟨⟨hq.1.1.1, hq.1.2.1⟩, hq.2⟩
  have hdis : Disjoint ((((A ∪ B.image (fun b => b + e)) ×ˢ B1).filter (fun q => q.1 + q.2 = x)).image
      (fun q : ZMod p × ZMod p => if q.1 ∈ A then q else (q.2 + e, q.1 - e)))
      (((A \ B1.image (fun b => b + e)) ×ˢ (B \ B1)).filter (fun q => q.1 + q.2 = x)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy1
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image, hB1] at hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, Finset.mem_image, hB1] at hy2
    obtain ⟨⟨ha, hb, hbe⟩, hsum⟩ := hq
    by_cases hqa : q.1 ∈ A
    · simp only [if_pos hqa] at hy2
      first
        | exact hy2.1.2.2 ⟨hb, hbe⟩
        | aesop
    · simp only [if_neg hqa] at hy2
      first
        | exact hy2.1.1.2 ⟨q.2, ⟨hb, hbe⟩, rfl⟩
        | aesop
  have hci := Finset.card_union_add_card_inter
    ((((A ∪ B.image (fun b => b + e)) ×ˢ B1).filter (fun q => q.1 + q.2 = x)).image
      (fun q : ZMod p × ZMod p => if q.1 ∈ A then q else (q.2 + e, q.1 - e)))
    (((A \ B1.image (fun b => b + e)) ×ˢ (B \ B1)).filter (fun q => q.1 + q.2 = x))
  have h0 := Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdis)
  have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  have himg := Finset.card_image_of_injOn hinj
  omega

lemma OMA.plt_pointwise (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (e : ZMod p) :
    ∀ x : ZMod p, OMA.S_mo_198442.repCount p (A ∪ B.image (fun b => b + e)) (B.filter (fun b => b + e ∈ A)) x +
      OMA.S_mo_198442.repCount p (A \ (B.filter (fun b => b + e ∈ A)).image (fun b => b + e)) (B \ B.filter (fun b => b + e ∈ A)) x ≤
      OMA.S_mo_198442.repCount p A B x := by
  intro x
  exact OMA.plt_pw_aux p A B (B.filter (fun b => b + e ∈ A)) e x (fun b => Finset.mem_filter)

lemma OMA.plt_split (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (e : ZMod p) :
    ∃ A' B' A'' B'' : Finset (ZMod p), B'.card = (B.filter (fun b => b + e ∈ A)).card ∧
      A'.card + B'.card = A.card + B.card ∧ A''.card + B'.card = A.card ∧
      B''.card + B'.card = B.card ∧
      ∀ x : ZMod p, OMA.S_mo_198442.repCount p A' B' x + OMA.S_mo_198442.repCount p A'' B'' x ≤
        OMA.S_mo_198442.repCount p A B x := by
  have hC : (B.image (fun b => b + e)).card = B.card := by
    apply Finset.card_image_of_injective
    intro a b h
    simpa using h
  have hAC : (B.filter (fun b => b + e ∈ A)).card = (A ∩ B.image (fun b => b + e)).card := by
    apply Finset.card_bij (fun b _ => b + e)
    · intro b hb
      simp only [Finset.mem_filter] at hb
      simp only [Finset.mem_inter, Finset.mem_image]
      exact ⟨hb.2, b, hb.1, rfl⟩
    · intro b1 _ b2 _ h
      simpa using h
    · intro a ha
      simp only [Finset.mem_inter, Finset.mem_image] at ha
      obtain ⟨haA, b, hb, hba⟩ := ha
      refine ⟨b, ?_, hba⟩
      simp only [Finset.mem_filter]
      exact ⟨hb, by rw [hba]; exact haA⟩
  have hu := Finset.card_union_add_card_inter A (B.image (fun b => b + e))
  have hC2 : ((B.filter (fun b => b + e ∈ A)).image (fun b => b + e)).card = (B.filter (fun b => b + e ∈ A)).card := by
    apply Finset.card_image_of_injective
    intro a b h
    simpa using h
  have hsub : (B.filter (fun b => b + e ∈ A)).image (fun b => b + e) ⊆ A := by
    intro y hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact (Finset.mem_filter.mp hb).2
  have hs1 := Finset.card_sdiff_add_card_eq_card hsub
  have hsub2 : B.filter (fun b => b + e ∈ A) ⊆ B := Finset.filter_subset _ _
  have hs2 := Finset.card_sdiff_add_card_eq_card hsub2
  refine ⟨A ∪ B.image (fun b => b + e), B.filter (fun b => b + e ∈ A),
    A \ (B.filter (fun b => b + e ∈ A)).image (fun b => b + e), B \ B.filter (fun b => b + e ∈ A), rfl, ?_, ?_, ?_, OMA.plt_pointwise p A B e⟩
  · omega
  · omega
  · omega

lemma OMA.pollard_lt_two (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hBA : B.card ≤ A.card)
    (t : ℕ) (ht2 : 2 ≤ t) (hlt : t < B.card) (h : A.card + B.card ≤ p + t) :
    t * (A.card + B.card - t) ≤ ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) := by
  have key : ∀ n : ℕ, ∀ A B : Finset (ZMod p), B.card = n → B.card ≤ A.card → ∀ t : ℕ, 1 ≤ t →
      t ≤ B.card → A.card + B.card ≤ p + t →
      t * (A.card + B.card - t) ≤ ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) := by
    intro n
    induction n using Nat.strong_induction_on
    rename_i n ih
    intro A B hn hBA t ht1 htB h
    rcases Nat.lt_or_ge t B.card with hlt | hge
    · obtain ⟨e, he1, he2⟩ := OMA.plt_exists_e p A B hBA (by omega) (by omega)
      obtain ⟨A', B', A'', B'', hB', hA', hA'', hB'', hx⟩ := OMA.plt_split p A B e
      rcases Nat.lt_or_ge B'.card t with hst | hst
      · have ih2 := ih B''.card (by omega) A'' B'' rfl (by omega) (t - B'.card) (by omega) (by omega) (by omega)
        have h1 : ∑ x : ZMod p, min B'.card (OMA.S_mo_198442.repCount p A' B' x) = A'.card * B'.card := by
          rw [← OMA.sum_repCount p A' B']
          exact Finset.sum_congr rfl (fun x _ => min_eq_right (OMA.repCount_le p A' B' x))
        have hpt : ∀ x : ZMod p, min B'.card (OMA.S_mo_198442.repCount p A' B' x) +
            min (t - B'.card) (OMA.S_mo_198442.repCount p A'' B'' x) ≤
            min t (OMA.S_mo_198442.repCount p A B x) := by
          intro x
          have hxx := hx x
          simp only [min_def]
          split_ifs <;> omega
        obtain ⟨k, hk⟩ : ∃ k, t = B'.card + k := ⟨t - B'.card, by omega⟩
        obtain ⟨m, hm⟩ : ∃ m, A''.card + B''.card = k + m := ⟨A''.card + B''.card - k, by omega⟩
        have hval : t * (A.card + B.card - t) =
            A'.card * B'.card + (t - B'.card) * (A''.card + B''.card - (t - B'.card)) := by
          have e1 : t - B'.card = k := by omega
          have e2 : A''.card + B''.card - (t - B'.card) = m := by omega
          have e3 : A.card + B.card - t = m + B'.card := by omega
          have e4 : A'.card = m + k + B'.card := by omega
          rw [e2, e1, e3, e4, hk]
          ring
        calc t * (A.card + B.card - t)
            = A'.card * B'.card + (t - B'.card) * (A''.card + B''.card - (t - B'.card)) := hval
          _ ≤ ∑ x : ZMod p, min B'.card (OMA.S_mo_198442.repCount p A' B' x) +
              ∑ x : ZMod p, min (t - B'.card) (OMA.S_mo_198442.repCount p A'' B'' x) := by
            rw [h1]
            exact Nat.add_le_add_left ih2 _
          _ ≤ ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_le_sum (fun x _ => hpt x)
      · have ih1 := ih B'.card (by omega) A' B' rfl (by omega) t ht1 (by omega) (by omega)
        calc t * (A.card + B.card - t)
            = t * (A'.card + B'.card - t) := by rw [hA']
          _ ≤ ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A' B' x) := ih1
          _ ≤ ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) := by
            apply Finset.sum_le_sum
            intro x _
            apply min_le_min le_rfl
            have hxx := hx x
            omega
    · have ht : t = B.card := by omega
      have hsum : ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x)
          = ∑ x : ZMod p, OMA.S_mo_198442.repCount p A B x := by
        apply Finset.sum_congr rfl
        intro x _
        have hle := OMA.repCount_le p A B x
        exact min_eq_right (by omega)
      rw [hsum, OMA.sum_repCount, ht, Nat.add_sub_cancel]
      exact le_of_eq (mul_comm _ _)
  exact key B.card A B rfl hBA t (by omega) (by omega) h

lemma OMA.pollard_lt (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hBA : B.card ≤ A.card)
    (t : ℕ) (ht1 : 1 ≤ t) (hlt : t < B.card) (h : A.card + B.card ≤ p + t) :
    t * (A.card + B.card - t) ≤ ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) := by
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · have ht : t = 1 := by omega
    subst ht
    exact OMA.pollard_one p A B hBA (by omega) h
  · exact OMA.pollard_lt_two p A B hBA t h2 hlt h

lemma OMA.pollard_fiber (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hBA : B.card ≤ A.card)
    (t : ℕ) (ht1 : 1 ≤ t) (htB : t ≤ B.card) (h : A.card + B.card ≤ p + t) :
    t * (A.card + B.card - t) ≤ ∑ x : ZMod p, min t (OMA.S_mo_198442.repCount p A B x) := by
  rcases Nat.lt_or_ge t B.card with hlt | hge
  · exact OMA.pollard_lt p A B hBA t ht1 hlt h
  · have ht : t = B.card := le_antisymm htB hge
    subst ht
    have hsum : ∑ x : ZMod p, min B.card (OMA.S_mo_198442.repCount p A B x)
        = ∑ x : ZMod p, OMA.S_mo_198442.repCount p A B x :=
      Finset.sum_congr rfl (fun x _ => min_eq_right (OMA.repCount_le p A B x))
    rw [hsum, OMA.sum_repCount, Nat.add_sub_cancel]
    exact le_of_eq (mul_comm _ _)

lemma OMA.pollard_small (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)) (hBA : B.card ≤ A.card)
    (t : ℕ) (ht1 : 1 ≤ t) (htB : t ≤ B.card) (h : A.card + B.card ≤ p + t) :
    ∑ i ∈ Finset.Icc 1 t, OMA.S_mo_198442.numAtLeast p A B i ≥ t * (A.card + B.card - t) := by
  rw [OMA.sum_numAtLeast_eq]
  exact OMA.pollard_fiber p A B hBA t ht1 htB h

theorem OMA.solution : type_of% @OMA.S_mo_198442.main := by
  intro p _ A B hBA t ht1 htB
  by_cases h : A.card + B.card ≤ p + t
  · have hle : t * (A.card + B.card - t) ≤ t * p := by
      apply Nat.mul_le_mul le_rfl
      omega
    rw [min_eq_left hle]
    exact OMA.pollard_small p A B hBA t ht1 htB h
  · have hlt : t * p ≤ t * (A.card + B.card - t) := by
      apply Nat.mul_le_mul le_rfl
      omega
    rw [min_eq_right hlt]
    have hall : ∀ i ∈ Finset.Icc 1 t, OMA.S_mo_198442.numAtLeast p A B i = p := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      obtain ⟨_, hi2⟩ := hi
      unfold OMA.S_mo_198442.numAtLeast
      rw [Finset.filter_true_of_mem]
      · simp [Finset.card_univ, ZMod.card]
      · intro x _
        have h1 := OMA.rep_lower p A B x
        show i ≤ OMA.S_mo_198442.repCount p A B x
        omega
    rw [Finset.sum_congr rfl hall]
    simp [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
