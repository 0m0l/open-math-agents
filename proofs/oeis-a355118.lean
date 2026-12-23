import OMAStatements.S_oeis_a355118

-- Phylogenetics: maximum root ancestral configurations in matching gene/species trees (OEIS A355118)
-- Credit: @dr-jun

namespace OMA.P_oeis_a355118

open OMA.S_oeis_a355118

private lemma join_comm (a b : ℕ) : joinCode a b = joinCode b a := by
  simp only [joinCode, min_comm a b, max_comm a b]

private lemma join_eq {a b c d : ℕ} : joinCode a b = joinCode c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  simp only [joinCode, Nat.add_right_cancel_iff, Nat.pair_eq_pair]; omega

private lemma code_iso (u v : Tree) : shapeCode u = shapeCode v ↔ Iso u v := by
  induction u generalizing v with
  | leaf => cases v with
    | leaf => exact ⟨fun _ => .leaf, fun _ => rfl⟩
    | node _ _ => exact ⟨by simp [shapeCode, joinCode], fun h => by cases h⟩
  | node a b ia ib => cases v with
    | leaf => exact ⟨by simp [shapeCode, joinCode], fun h => by cases h⟩
    | node c d =>
      simp only [shapeCode, join_eq, ia, ib]
      exact ⟨fun h => h.elim (fun ⟨h1, h2⟩ => .aligned h1 h2) (fun ⟨h1, h2⟩ => .crossed h1 h2),
        fun h => by cases h with | aligned h1 h2 => exact .inl ⟨h1, h2⟩ | crossed h1 h2 => exact .inr ⟨h1, h2⟩⟩

private lemma mem_pairs {A B : Finset ℕ} {x : ℕ} : x ∈ pairs A B ↔ ∃ a ∈ A, ∃ b ∈ B, joinCode a b = x := by
  simp [pairs, and_assoc]

private lemma mem_restrictions (t : Tree) (x : ℕ) :
    x ∈ restrictions t ↔ ∃ u, Cut t u ∧ shapeCode u = x := by
  induction t generalizing x with
  | leaf =>
    exact ⟨fun h => ⟨.leaf, .stop _, (Finset.mem_singleton.mp h).symm⟩,
      fun ⟨u, hu, hx⟩ => by cases hu; simp [← hx, restrictions, shapeCode]⟩
  | node a b ia ib =>
    simp only [restrictions, Finset.mem_insert, mem_pairs]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨i, hi, j, hj, rfl⟩)
      · exact ⟨.leaf, .stop _, rfl⟩
      · obtain ⟨p, hp, rfl⟩ := (ia _).mp hi; obtain ⟨q, hq, rfl⟩ := (ib _).mp hj
        exact ⟨.node p q, .branches hp hq, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      cases hu with
      | stop => exact .inl rfl
      | branches hp hq => exact .inr ⟨_, (ia _).mpr ⟨_, hp, rfl⟩, _, (ib _).mpr ⟨_, hq, rfl⟩, rfl⟩

private lemma shared_leaf (t : Tree) : 0 ∈ restrictions t := by cases t <;> simp [restrictions]

private lemma pair_count (A B : Finset ℕ) :
    (pairs A B).card + (A ∩ B).card.choose 2 = A.card * B.card := by
  let I := A ∩ B
  let bad := (I ×ˢ I).filter (fun q => q.1 < q.2)
  have hsub : bad ⊆ A ×ˢ B := by
    intro ⟨a, b⟩ h; simp only [bad, I, Finset.mem_filter, Finset.mem_product, Finset.mem_inter] at h ⊢
    exact ⟨h.1.1.1, h.1.2.2⟩
  let key := fun q : ℕ × ℕ => joinCode q.1 q.2
  have hcov : ((A ×ˢ B) \ bad).image key = pairs A B := by
    ext x; simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_product, bad, I, Finset.mem_filter,
      Finset.mem_inter, mem_pairs, key, Prod.exists]
    refine ⟨fun ⟨a, b, ⟨⟨ha, hb⟩, _⟩, hx⟩ => ⟨a, ha, b, hb, hx⟩, fun ⟨a, ha, b, hb, hx⟩ => ?_⟩
    by_cases h : (a ∈ A ∧ a ∈ B) ∧ (b ∈ A ∧ b ∈ B) ∧ a < b
    · exact ⟨b, a, ⟨⟨h.2.1.1, h.1.2⟩, fun h' => by omega⟩, (join_comm a b).symm.trans hx⟩
    · exact ⟨a, b, ⟨⟨ha, hb⟩, fun h' => h ⟨h'.1.1, h'.1.2, h'.2⟩⟩, hx⟩
  have hinj : Set.InjOn key (↑((A ×ˢ B) \ bad)) := by
    rintro ⟨a, b⟩ h ⟨c, d⟩ h' eq
    simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_product, bad, I, Finset.mem_filter, Finset.mem_inter] at h h'
    rcases join_eq.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · have hab : a = b := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact h.2 ⟨⟨⟨h.1.1, h'.1.2⟩, ⟨h'.1.1, h.1.2⟩⟩, hlt⟩
        · exact h'.2 ⟨⟨⟨h'.1.1, h.1.2⟩, ⟨h.1.1, h'.1.2⟩⟩, hgt⟩
      simp [hab]
  calc (pairs A B).card + I.card.choose 2
      = ((A ×ˢ B) \ bad).card + bad.card := by rw [← hcov, Finset.card_image_of_injOn hinj, Finset.card_product_filter_lt]
    _ = (A ×ˢ B).card := Finset.card_sdiff_add_card_eq_card hsub
    _ = A.card * B.card := Finset.card_product _ _

private lemma counting_identity (a b : Tree) :
    configurations (.node a b) + (restrictions a ∩ restrictions b).card.choose 2 =
      (configurations a + 1) * (configurations b + 1) := by
  have hz : 0 ∉ pairs (restrictions a) (restrictions b) := by simp [mem_pairs, joinCode]
  simp only [configurations, restrictions, Finset.erase_insert hz, Finset.card_erase_add_one (shared_leaf _)]
  exact pair_count _ _

private def c2 : Tree := .node .leaf .leaf
private def c3 : Tree := .node .leaf c2

private lemma leaves_pos (t : Tree) : 0 < leaves t := by
  induction t with | leaf => decide | node _ _ ha hb => exact add_pos ha hb

private lemma cherry_mem (t : Tree) (ht : 2 ≤ leaves t) : joinCode 0 0 ∈ restrictions t := by
  cases t with
  | leaf => simp [leaves] at ht
  | node a b => exact Finset.mem_insert_of_mem (mem_pairs.mpr ⟨0, shared_leaf a, 0, shared_leaf b, rfl⟩)

private lemma comb_mem (t : Tree) (ht : 3 ≤ leaves t) : joinCode 0 (joinCode 0 0) ∈ restrictions t := by
  cases t with
  | leaf => simp [leaves] at ht
  | node a b =>
    refine Finset.mem_insert_of_mem (mem_pairs.mpr ?_)
    by_cases hb : 2 ≤ leaves b
    · exact ⟨_, shared_leaf a, _, cherry_mem b hb, rfl⟩
    · exact ⟨_, cherry_mem a (by simp [leaves] at ht; omega), _, shared_leaf b, join_comm _ _⟩

private lemma c2_sub (t : Tree) (ht : 2 ≤ leaves t) : restrictions c2 ⊆ restrictions t := by
  have h : restrictions c2 = {0, joinCode 0 0} := by decide
  rw [h]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl; exact shared_leaf t; exact cherry_mem t ht

private lemma c3_sub (t : Tree) (ht : 3 ≤ leaves t) : restrictions c3 ⊆ restrictions t := by
  have h : restrictions c3 = {0, joinCode 0 0, joinCode 0 (joinCode 0 0)} := by decide
  rw [h]; intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl; exact shared_leaf t; exact cherry_mem t (by omega); exact comb_mem t ht

private lemma maxSeq_plus_three {n : ℕ} (hn : 9 ≤ n) : maxSeq (n + 3) = 3 * maxSeq n := by
  simp only [maxSeq, if_neg (show ¬n + 3 < 9 by omega), if_neg (show ¬n < 9 by omega),
    show (n + 3) / 3 - 3 = (n / 3 - 3) + 1 by omega, show (n + 3) % 3 = n % 3 by omega, pow_succ]; ring

private lemma lift_right {i j : ℕ} (hj : 9 ≤ j)
    (h : (maxSeq i + 1) * (maxSeq j + 1) ≤ maxSeq (i + j) + overlapLoss i j) :
    (maxSeq i + 1) * (maxSeq (j + 3) + 1) ≤ maxSeq (i + (j + 3)) + overlapLoss i (j + 3) := by
  have hloss : overlapLoss i j ≤ maxSeq i + 1 := by
    by_cases hi : i < 9
    · interval_cases i <;> simp [maxSeq, overlapLoss] <;> split_ifs <;> omega
    · have hp : 1 ≤ 3 ^ (i / 3 - 3) := Nat.one_le_pow _ _ (by decide)
      have hge : 23 ≤ (23 + 8 * (i % 3) + 2 * (i % 3) ^ 2) * 3 ^ (i / 3 - 3) := by
        nlinarith [Nat.zero_le (i % 3), Nat.zero_le ((i % 3) ^ 2)]
      simp only [maxSeq, if_neg hi, overlapLoss]; split_ifs <;> omega
  have hd : overlapLoss i (j + 3) = overlapLoss i j := by
    simp [overlapLoss, show 3 ≤ j by omega, show 2 ≤ j by omega, show 3 ≤ j + 3 by omega, show 2 ≤ j + 3 by omega]
  rw [hd, maxSeq_plus_three hj, ← Nat.add_assoc, maxSeq_plus_three (by omega)]; nlinarith

private lemma maxSeq_split {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    (maxSeq i + 1) * (maxSeq j + 1) ≤ maxSeq (i + j) + overlapLoss i j := by
  have tiny : ∀ p q : Fin 11, (maxSeq (p.val + 1) + 1) * (maxSeq (q.val + 1) + 1) ≤
      maxSeq ((p.val + 1) + (q.val + 1)) + overlapLoss (p.val + 1) (q.val + 1) := by decide
  suffices H : ∀ N p q, p + q = N → 0 < p → 0 < q →
      (maxSeq p + 1) * (maxSeq q + 1) ≤ maxSeq (p + q) + overlapLoss p q from H _ i j rfl hi hj
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro p q hsum hp hq
    by_cases hq' : 12 ≤ q
    · obtain ⟨v, rfl⟩ : ∃ v, q = v + 3 := ⟨q - 3, by omega⟩
      exact lift_right (by omega) (ih (p + v) (by omega) p v rfl hp (by omega))
    by_cases hp' : 12 ≤ p
    · obtain ⟨v, rfl⟩ : ∃ v, p = v + 3 := ⟨p - 3, by omega⟩
      have hv := lift_right (i := q) (j := v) (by omega) (ih (q + v) (by omega) q v rfl hq (by omega))
      have hc : overlapLoss q (v + 3) = overlapLoss (v + 3) q := by simp [overlapLoss, and_comm]
      simpa only [Nat.mul_comm (maxSeq q + 1), Nat.add_comm q (v + 3), hc] using hv
    have ht := tiny ⟨p - 1, by omega⟩ ⟨q - 1, by omega⟩
    simpa only [show p - 1 + 1 = p by omega, show q - 1 + 1 = q by omega] using ht

private lemma upper (t : Tree) : configurations t ≤ maxSeq (leaves t) := by
  induction t with
  | leaf => decide
  | node a b ia ib =>
    have hcol : overlapLoss (leaves a) (leaves b) ≤ (restrictions a ∩ restrictions b).card.choose 2 := by
      unfold overlapLoss; split_ifs with h3 h2
      · exact le_trans (by decide : 3 ≤ Nat.choose 3 2) (Nat.choose_le_choose 2 (le_trans (by decide : 3 ≤ (restrictions c3).card)
          (Finset.card_le_card (Finset.subset_inter (c3_sub a h3.1) (c3_sub b h3.2)))))
      · exact le_trans (by decide : 1 ≤ Nat.choose 2 2) (Nat.choose_le_choose 2 (le_trans (by decide : 2 ≤ (restrictions c2).card)
          (Finset.card_le_card (Finset.subset_inter (c2_sub a h2.1) (c2_sub b h2.2)))))
      · exact Nat.zero_le _
    have hid := counting_identity a b
    have hsp := maxSeq_split (leaves_pos a) (leaves_pos b)
    have hmul := Nat.mul_le_mul (Nat.add_le_add_right ia 1) (Nat.add_le_add_right ib 1)
    simp only [leaves]; omega

private def seed : ℕ → Tree
  | 1 => .leaf
  | 2 => c2
  | 3 => c3
  | 4 => .node .leaf c3
  | 10 => .node c3 (seed 7)
  | n + 2 => .node c2 (seed n)
  | _ => .leaf

private lemma seed_ok (j : Fin 11) :
    leaves (seed (j.val + 1)) = j.val + 1 ∧ configurations (seed (j.val + 1)) = maxSeq (j.val + 1) := by
  fin_cases j <;> decide +kernel

private lemma attained (n : ℕ) (hn : 0 < n) : ∃ t, leaves t = n ∧ configurations t = maxSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n < 12
    · have s := seed_ok ⟨n - 1, by omega⟩; simp only [show n - 1 + 1 = n by omega] at s; exact ⟨_, s⟩
    · obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
      obtain ⟨t, ht, hm⟩ := ih j (by omega) (by omega)
      refine ⟨.node t c3, by change leaves t + 3 = j + 3; omega, ?_⟩
      have h := counting_identity t c3
      rw [Finset.inter_eq_right.mpr (c3_sub t (by omega))] at h
      have h1 : (restrictions c3).card.choose 2 = 3 := by decide
      have h2 : configurations c3 = 2 := by decide
      rw [h1, h2, hm] at h; rw [maxSeq_plus_three (by omega)]; omega

end OMA.P_oeis_a355118

theorem OMA.solution : type_of% @OMA.S_oeis_a355118.main := by
  open OMA.S_oeis_a355118 OMA.P_oeis_a355118 in
  refine ⟨code_iso, mem_restrictions, fun n hn => ⟨attained n hn, fun k ⟨t, ht, hkt⟩ => hkt ▸ ht ▸ upper t⟩, ?_, ?_⟩
  · intro n hn
    by_cases h : 9 ≤ n
    · have ep : 3 ^ (n / 3) = 3 ^ (n / 3 - 3) * 27 := by
        rw [show (27 : ℕ) = 3 ^ 3 by decide, ← pow_add, show n / 3 - 3 + 3 = n / 3 by omega]
      rw [maxSeq, if_neg (by omega), ep, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide)]; ring
    · interval_cases n <;> decide
  · intro n hn
    have hq : 3 ≤ n / 3 := by omega
    have hpow : 3 ^ n = 3 ^ (n % 3 + 9) * (3 ^ (n / 3 - 3)) ^ 3 := by
      rw [← pow_mul, ← pow_add, show n % 3 + 9 + (n / 3 - 3) * 3 = n by omega]
    have hm : (maxSeq n) ^ 3 = (23 + 8 * (n % 3) + 2 * (n % 3) ^ 2) ^ 3 * (3 ^ (n / 3 - 3)) ^ 3 := by
      rw [maxSeq, if_neg (by omega), mul_pow]
    rw [hpow, hm, ← mul_assoc]
    have hr : n % 3 < 3 := Nat.mod_lt _ (by decide)
    have h2 : 3 ^ (n % 3 + 9) ≤ 2 * (23 + 8 * (n % 3) + 2 * (n % 3) ^ 2) ^ 3 ∧
        (23 + 8 * (n % 3) + 2 * (n % 3) ^ 2) ^ 3 ≤ 3 ^ (n % 3 + 9) := by
      generalize n % 3 = r at hr; interval_cases r <;> decide
    exact ⟨Nat.mul_le_mul_right _ h2.1, Nat.mul_le_mul_right _ h2.2⟩
