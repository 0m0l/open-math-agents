import OMAReductions.R_arxiv_2203_16658_R2_H2_R1

/-!
Proof of `OMA.R_arxiv_2203_16658_R2_H2_R1.H2` (Height extension lemma in labelled form).

Following Zexin Lin, Strong sequencings in finite abelian groups, Lemma 9.1 and Theorem C:
1. Every subset of size at most 4 avoiding 0 is sequenceable, so the zero-height slice Z
   always admits a sequencing.
2. Any zero-sum sequencing of Z can be cut at any element to yield a linear sequencing
   (all nonempty interval sums nonzero) of the remainder.
3. By induction on |P| + |N|, the positive-height and negative-height parts can be ordered
   as lP and lN so that prefix sums satisfy u_i + z0 = v_j only at (0, 0) and (|P|, |N|).
4. Concatenating lP.reverse ++ lZ ++ lN solves the case where Z is empty or has nonzero
   sum; when Z is nonempty with zero sum, we WLOG orient heights so the total height is
   nonnegative, cut Z at an element z* with g z* != sum g, assemble the remainder as a
   linear sequencing L, and prepend z*.
-/

namespace OMA.P_arxiv_2203_16658_R2_H2_R1_H2

open OMA.S_arxiv_2203_16658

private lemma list_take_sum_sub {G : Type} [AddCommGroup G] (l : List G)
    {i j : ℕ} (hij : i ≤ j) :
    (l.take j).sum - (l.take i).sum = ((l.drop i).take (j - i)).sum := by
  have h : l.take j = l.take i ++ (l.drop i).take (j - i) := by
    have h1 : l.take j = (l.take i ++ l.drop i).take j := by rw [List.take_append_drop]
    rw [h1, List.take_append]
    have hlen : (l.take i).length ≤ j := (List.length_take_le i l).trans hij
    rw [List.take_of_length_le hlen]
    by_cases hi : i ≤ l.length
    · rw [List.length_take_of_le hi]
    · have hj : l.length ≤ j := by omega
      have hdrop : l.drop i = [] := List.drop_eq_nil_of_le (by omega)
      simp [hdrop]
  rw [h, List.sum_append, add_sub_cancel_left]

private lemma list_sum_take_eq_iff {G : Type} [AddCommGroup G] (l : List G)
    {i j : ℕ} (hij : i ≤ j) :
    (l.take i).sum = (l.take j).sum ↔ ((l.drop i).take (j - i)).sum = 0 := by
  rw [← list_take_sum_sub l hij, sub_eq_zero, eq_comm]

private lemma list_sum_pos {l : List ℤ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x) :
    0 < l.sum := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    simp only [List.sum_cons]
    have ha : 0 < a := hpos a (by simp)
    cases tl with
    | nil => simpa using ha
    | cons b tl' =>
      have htl : 0 < (b :: tl').sum := ih (by simp) (fun x hx => hpos x (by simp [hx]))
      omega

private lemma list_sum_nonneg {l : List ℤ} (hnn : ∀ x ∈ l, 0 ≤ x) : 0 ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons]
    have ha : 0 ≤ a := hnn a (by simp)
    have htl : 0 ≤ tl.sum := ih (fun x hx => hnn x (by simp [hx]))
    omega

private lemma list_sum_neg {l : List ℤ} (hne : l ≠ []) (hneg : ∀ x ∈ l, x < 0) :
    l.sum < 0 := by
  induction l with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    simp only [List.sum_cons]
    have ha : a < 0 := hneg a (by simp)
    cases tl with
    | nil => simpa using ha
    | cons b tl' =>
      have htl : (b :: tl').sum < 0 := ih (by simp) (fun x hx => hneg x (by simp [hx]))
      omega

private lemma list_sum_nonpos {l : List ℤ} (hnp : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons]
    have ha : a ≤ 0 := hnp a (by simp)
    have htl : tl.sum ≤ 0 := ih (fun x hx => hnp x (by simp [hx]))
    omega

private lemma list_reverse_drop {α : Type*} (l : List α) {i : ℕ} (hi : i ≤ l.length) :
    l.reverse.drop i = (l.take (l.length - i)).reverse := by
  have h : l.reverse = (l.drop (l.length - i)).reverse ++ (l.take (l.length - i)).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [h, List.drop_append]
  have hlen : (l.drop (l.length - i)).reverse.length = i := by
    rw [List.length_reverse, List.length_drop]
    omega
  rw [hlen, Nat.sub_self, List.drop_zero, List.drop_eq_nil_of_le (by rw [hlen])]
  simp

private lemma seq_of_three {G : Type} [AddCommGroup G] (a b c : G)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ ([a, b, c] : List G).length →
      (([a, b, c] : List G).take i).sum = (([a, b, c] : List G).take j).sum →
      i = 0 ∧ j = ([a, b, c] : List G).length := by
  intro i j hij hj hsum
  simp only [List.length_cons, List.length_nil] at hj ⊢
  have hi : i < 3 := by omega
  interval_cases i <;> interval_cases j <;> simp at hsum
  · exact absurd hsum.symm ha
  · exact absurd hsum.symm hab
  · exact ⟨rfl, rfl⟩
  · exact absurd hsum hb
  · exact absurd hsum hbc
  · exact absurd hsum hc

private lemma seq_of_four {G : Type} [AddCommGroup G] (a b c d : G)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a + b ≠ 0) (hbc : b + c ≠ 0) (hcd : c + d ≠ 0)
    (habc : a + b + c ≠ 0) (hbcd : b + c + d ≠ 0) :
    ∀ i j : ℕ, i < j → j ≤ ([a, b, c, d] : List G).length →
      (([a, b, c, d] : List G).take i).sum = (([a, b, c, d] : List G).take j).sum →
      i = 0 ∧ j = ([a, b, c, d] : List G).length := by
  intro i j hij hj hsum
  simp only [List.length_cons, List.length_nil] at hj ⊢
  have hi : i < 4 := by omega
  interval_cases i <;> interval_cases j <;> simp only [List.take, List.sum_nil, List.sum_cons, add_zero] at hsum
  · exact absurd hsum.symm ha
  · exact absurd hsum.symm hab
  · have : a + b + c = 0 := by rw [add_assoc]; exact hsum.symm
    exact absurd this habc
  · exact ⟨rfl, rfl⟩
  · have : b = 0 := by
      have h1 := congrArg (fun x => x - a) hsum
      simpa [add_comm, add_assoc] using h1.symm
    exact absurd this hb
  · have : b + c = 0 := by
      have h1 := congrArg (fun x => x - a) hsum
      simpa [add_assoc] using h1.symm
    exact absurd this hbc
  · have : b + c + d = 0 := by
      have h1 := congrArg (fun x => x - a) hsum
      simpa [add_assoc] using h1.symm
    exact absurd this hbcd
  · have : c = 0 := by
      have h1 := congrArg (fun x => x - (a + b)) hsum
      simpa [add_assoc] using h1.symm
    exact absurd this hc
  · have : c + d = 0 := by
      have h1 := congrArg (fun x => x - (a + b)) hsum
      simpa [add_assoc] using h1.symm
    exact absurd this hcd
  · have : d = 0 := by
      have h1 := congrArg (fun x => x - (a + (b + c))) hsum
      simpa [add_assoc] using h1.symm
    exact absurd this hd

private lemma seq4_with_pair {G : Type} [AddCommGroup G]
    (x y u v : G)
    (hx : x ≠ 0) (hy : y ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v) (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (hsum : x + y = 0) :
    ∃ l : List G, l.Nodup ∧ (∀ t, t ∈ l ↔ t = x ∨ t = y ∨ t = u ∨ t = v) ∧
      ∀ i j : ℕ, i < j → j ≤ l.length →
        (l.take i).sum = (l.take j).sum → i = 0 ∧ j = l.length := by
  have hy_eq : y = -x := eq_neg_of_add_eq_zero_right hsum
  have hx_eq : x = -y := eq_neg_of_add_eq_zero_left hsum
  by_cases huv0 : u + v = 0
  · refine ⟨[x, u, y, v], ?_, ?_, seq_of_four x u y v hx hu hy hv ?_ ?_ ?_ ?_ ?_⟩
    · simp [hxu, hxy, hxv, hyu.symm, huv, hyv]
    · intro t; simp; tauto
    · intro h; exact hyu (hy_eq.trans (eq_neg_of_add_eq_zero_right h).symm)
    · intro h; exact hxu (hx_eq.trans (eq_neg_of_add_eq_zero_left h).symm)
    · intro h; exact hxv (hx_eq.trans (eq_neg_of_add_eq_zero_right h).symm)
    · have : x + u + y = u := by rw [add_right_comm, hsum, zero_add]
      rw [this]; exact hu
    · have : u + y + v = y := by rw [add_right_comm, huv0, zero_add]
      rw [this]; exact hy
  · by_cases huvy : u + v = y
    · refine ⟨[u, y, v, x], ?_, ?_, seq_of_four u y v x hu hy hv hx ?_ ?_ ?_ ?_ ?_⟩
      · simp [hyu.symm, huv, hxu.symm, hyv, hxy.symm, hxv.symm]
      · intro t; simp; tauto
      · intro h; exact hxu (hx_eq.trans (eq_neg_of_add_eq_zero_left h).symm)
      · intro h; exact hxv (hx_eq.trans (eq_neg_of_add_eq_zero_right h).symm)
      · intro h; exact hyv (hy_eq.trans (eq_neg_of_add_eq_zero_left h).symm)
      · intro h
        have h1 : y + y = 0 := by
          have : u + y + v = (u + v) + y := by abel
          rw [this, huvy] at h
          exact h
        exact hxy (hx_eq.trans (eq_neg_of_add_eq_zero_left h1).symm)
      · have : y + v + x = v := by
          have : y + v + x = (x + y) + v := by abel
          rw [this, hsum, zero_add]
        rw [this]; exact hv
    · refine ⟨[u, x, v, y], ?_, ?_, seq_of_four u x v y hu hx hv hy ?_ ?_ ?_ ?_ ?_⟩
      · simp [hxu.symm, huv, hyu.symm, hxv, hxy, hyv.symm]
      · intro t; simp; tauto
      · intro h; exact hyu (hy_eq.trans (eq_neg_of_add_eq_zero_left h).symm)
      · intro h; exact hyv (hy_eq.trans (eq_neg_of_add_eq_zero_right h).symm)
      · intro h; exact hxv (hx_eq.trans (eq_neg_of_add_eq_zero_left h).symm)
      · intro h
        apply huvy
        have : u + v + x = 0 := by rw [← h]; abel
        exact (eq_neg_of_add_eq_zero_left this).trans hy_eq.symm
      · have : x + v + y = v := by rw [add_right_comm, hsum, zero_add]
        rw [this]; exact hv

private lemma sequenceable_card_le_four {G : Type} [AddCommGroup G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hcard : S.card ≤ 4) :
    Sequenceable S := by
  classical
  have hne : ∀ x ∈ S, x ≠ 0 := fun x hx h => h0 (h ▸ hx)
  interval_cases hc : S.card
  · rw [Finset.card_eq_zero] at hc
    subst hc
    refine ⟨[], List.nodup_nil, by simp, ?_⟩
    intro i j hij hj; simp at hj; omega
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hc
    refine ⟨[a], by simp, by simp, ?_⟩
    intro i j hij hj _
    simp at hj ⊢; omega
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha : a ≠ 0 := hne a (by simp)
    have hb : b ≠ 0 := hne b (by simp)
    refine ⟨[a, b], by simp [hab], by simp, ?_⟩
    intro i j hij hj hsum
    simp only [List.length_cons, List.length_nil] at hj ⊢
    have hi : i < 2 := by omega
    interval_cases i <;> interval_cases j <;> simp at hsum
    · exact absurd hsum.symm ha
    · exact ⟨rfl, rfl⟩
    · exact absurd hsum hb
  · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hc
    have ha : a ≠ 0 := hne a (by simp)
    have hb : b ≠ 0 := hne b (by simp)
    have hc0 : c ≠ 0 := hne c (by simp)
    by_cases hab0 : a + b = 0
    · have hb_eq : b = -a := eq_neg_of_add_eq_zero_right hab0
      have ha_eq : a = -b := eq_neg_of_add_eq_zero_left hab0
      refine ⟨[a, c, b], by simp [hac, hab, hbc.symm], by intro x; simp; tauto,
        seq_of_three a c b ha hc0 hb ?_ ?_⟩
      · intro h; exact hbc.symm (hb_eq.trans (eq_neg_of_add_eq_zero_right h).symm).symm
      · intro h; exact hac (ha_eq.trans (eq_neg_of_add_eq_zero_left h).symm)
    · by_cases hbc0 : b + c = 0
      · have hb_eq : b = -c := eq_neg_of_add_eq_zero_left hbc0
        refine ⟨[b, a, c], by simp [hab.symm, hbc, hac], by intro x; simp; tauto,
          seq_of_three b a c hb ha hc0 (by rwa [add_comm]) ?_⟩
        intro h
        exact hab ((eq_neg_of_add_eq_zero_left h).trans hb_eq.symm)
      · exact ⟨[a, b, c], by simp [hab, hac, hbc], by intro x; simp,
          seq_of_three a b c ha hb hc0 hab0 hbc0⟩
  · obtain ⟨a, S3, haS3, rfl, hcard3⟩ :
        ∃ a S3, a ∉ S3 ∧ insert a S3 = S ∧ S3.card = 3 := by
      have hneS : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, haS⟩ := hneS
      refine ⟨a, S.erase a, Finset.notMem_erase a S, Finset.insert_erase haS, ?_⟩
      rw [Finset.card_erase_of_mem haS, hc]
    obtain ⟨b, c, d, hbc, hbd, hcd, rfl⟩ := Finset.card_eq_three.mp hcard3
    have hab : a ≠ b := fun h => haS3 (by simp [h])
    have hac : a ≠ c := fun h => haS3 (by simp [h])
    have had : a ≠ d := fun h => haS3 (by simp [h])
    have ha : a ≠ 0 := hne a (by simp)
    have hb : b ≠ 0 := hne b (by simp)
    have hc0 : c ≠ 0 := hne c (by simp)
    have hd : d ≠ 0 := hne d (by simp)
    have hmem_iff : ∀ t, (t = a ∨ t = b ∨ t = c ∨ t = d) ↔ t ∈ ({a, b, c, d} : Finset G) := by
      intro t; simp
    by_cases hab0 : a + b = 0
    · obtain ⟨l, hnd, hm, hs⟩ := seq4_with_pair a b c d ha hb hc0 hd hab hac had hbc hbd hcd hab0
      exact ⟨l, hnd, fun t => (hm t).trans (hmem_iff t), hs⟩
    by_cases hac0 : a + c = 0
    · obtain ⟨l, hnd, hm, hs⟩ := seq4_with_pair a c b d ha hc0 hb hd hac hab had hbc.symm hcd hbd hac0
      refine ⟨l, hnd, fun t => (hm t).trans ?_, hs⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    by_cases had0 : a + d = 0
    · obtain ⟨l, hnd, hm, hs⟩ := seq4_with_pair a d b c ha hd hb hc0 had hab hac hbd.symm hcd.symm hbc had0
      refine ⟨l, hnd, fun t => (hm t).trans ?_, hs⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    by_cases hbc0 : b + c = 0
    · obtain ⟨l, hnd, hm, hs⟩ := seq4_with_pair b c a d hb hc0 ha hd hbc hab.symm hbd hac.symm hcd had hbc0
      refine ⟨l, hnd, fun t => (hm t).trans ?_, hs⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    by_cases hbd0 : b + d = 0
    · obtain ⟨l, hnd, hm, hs⟩ := seq4_with_pair b d a c hb hd ha hc0 hbd hab.symm hbc had.symm hcd.symm hac hbd0
      refine ⟨l, hnd, fun t => (hm t).trans ?_, hs⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    by_cases hcd0 : c + d = 0
    · obtain ⟨l, hnd, hm, hs⟩ := seq4_with_pair c d a b hc0 hd ha hb hcd hac.symm hbc.symm had.symm hbd.symm hab hcd0
      refine ⟨l, hnd, fun t => (hm t).trans ?_, hs⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
    let s := a + b + c + d
    by_cases has : a = s
    · have hbs : b ≠ s := fun h => hab (has.trans h.symm)
      have hcs : c ≠ s := fun h => hac (has.trans h.symm)
      refine ⟨[b, a, d, c], by simp [hab.symm, hbd, hbc, had, hac, hcd.symm],
        by intro t; simp; tauto, seq_of_four b a d c hb ha hd hc0
          (by rwa [add_comm]) had0 (by rwa [add_comm]) ?_ ?_⟩
      · intro h
        apply hcs
        have h1 : s = b + a + d + c := by dsimp [s]; abel
        rw [h1, h, zero_add]
      · intro h
        apply hbs
        have h1 : s = a + d + c + b := by dsimp [s]; abel
        rw [h1, h, zero_add]
    · by_cases hds : d = s
      · have hbs : b ≠ s := fun h => hbd (h.trans hds.symm)
        refine ⟨[a, c, d, b], by simp [hac, had, hab, hcd, hbc.symm, hbd.symm],
          by intro t; simp; tauto, seq_of_four a c d b ha hc0 hd hb
            hac0 hcd0 (by rwa [add_comm]) ?_ ?_⟩
        · intro h
          apply hbs
          have h1 : s = a + c + d + b := by dsimp [s]; abel
          rw [h1, h, zero_add]
        · intro h
          apply has
          have h1 : s = c + d + b + a := by dsimp [s]; abel
          rw [h1, h, zero_add]
      · refine ⟨[a, b, c, d], by simp [hab, hac, had, hbc, hbd, hcd],
          by intro t; simp, seq_of_four a b c d ha hb hc0 hd
            hab0 hbc0 hcd0 ?_ ?_⟩
        · intro h
          apply hds
          dsimp [s]
          rw [h, zero_add]
        · intro h
          apply has
          have h1 : s = b + c + d + a := by dsimp [s]; abel
          rw [h1, h, zero_add]

private lemma cut_zero_sum_sequencing {α G : Type} [AddCommGroup G]
    (f : α → G) (l : List α) (hnd : l.Nodup)
    (hsum0 : (l.map f).sum = 0)
    (hseq : ∀ i j : ℕ, i < j → j ≤ l.length →
      ((l.map f).take i).sum = ((l.map f).take j).sum → i = 0 ∧ j = l.length)
    {x : α} (hx : x ∈ l) :
    ∃ l' : List α, l'.Nodup ∧ (∀ y, y ∈ l' ↔ y ∈ l ∧ y ≠ x) ∧
      (l'.map f).sum = -f x ∧
      ∀ i j : ℕ, i < j → j ≤ l'.length →
        ((l'.map f).take i).sum ≠ ((l'.map f).take j).sum := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hx
  let l' := l2 ++ l1
  have hnd' : l'.Nodup := by
    have h1 : (l1 ++ x :: l2).Nodup := hnd
    rw [List.nodup_append] at h1
    rcases h1 with ⟨hnd1, hnd2, hdisj⟩
    rw [List.nodup_cons] at hnd2
    rw [List.nodup_append]
    refine ⟨hnd2.2, hnd1, fun a ha b hb hab => ?_⟩
    exact hdisj b hb a (by simp [ha]) hab.symm
  have hmem' : ∀ y, y ∈ l' ↔ y ∈ l1 ++ x :: l2 ∧ y ≠ x := by
    intro y
    have h1 := hnd
    rw [List.nodup_append] at h1
    rcases h1 with ⟨_, hnd2, hdisj⟩
    rw [List.nodup_cons] at hnd2
    simp only [l', List.mem_append, List.mem_cons]
    constructor
    · rintro (hy | hy)
      · exact ⟨Or.inr (Or.inr hy), fun h => hnd2.1 (h ▸ hy)⟩
      · exact ⟨Or.inl hy, fun h => hdisj y hy x (by simp) h⟩
    · rintro ⟨hy | rfl | hy, hne⟩
      · exact Or.inr hy
      · exact absurd rfl hne
      · exact Or.inl hy
  have hsum' : (l'.map f).sum = -f x := by
    have h1 : (l1.map f).sum + f x + (l2.map f).sum = 0 := by
      simpa [List.map_append, List.sum_append, add_assoc] using hsum0
    have h2 : (l'.map f).sum = (l2.map f).sum + (l1.map f).sum := by
      simp [l', List.map_append, List.sum_append]
    rw [h2]
    exact eq_neg_of_add_eq_zero_left (by rw [← h1]; abel)
  refine ⟨l', hnd', hmem', hsum', ?_⟩
  let k := l1.length
  let m := l2.length
  let P : ℕ → G := fun r => (((l1 ++ x :: l2).map f).take r).sum
  let ψ : ℕ → ℕ := fun t => if t < m then k + 1 + t else t - m
  have hP_l2 : (l2.map f).sum = -P (k + 1) := by
    have h1 : P (k + 1) = (l1.map f).sum + f x := by
      dsimp [P, k]
      rw [List.map_append, List.map_cons]
      have hre : l1.map f ++ f x :: l2.map f = (l1.map f ++ [f x]) ++ l2.map f := by simp
      rw [hre, List.take_append_of_le_length (by simp)]
      have hlen1 : (l1.map f ++ [f x]).length = l1.length + 1 := by simp
      rw [← hlen1, List.take_length, List.sum_append]
      simp
    have h2 : (l1.map f).sum + f x + (l2.map f).sum = 0 := by
      simpa [List.map_append, List.sum_append, add_assoc] using hsum0
    rw [h1]
    exact eq_neg_of_add_eq_zero_right h2
  have hψ_eval : ∀ t ≤ l'.length, ((l'.map f).take t).sum = P (ψ t) - P (k + 1) := by
    intro t ht
    have hlen' : l'.length = m + k := by simp [l', m, k]
    by_cases htm : t < m
    · have hψt : ψ t = k + 1 + t := if_pos htm
      rw [hψt]
      have hl't : (l'.map f).take t = (l2.map f).take t := by
        dsimp [l']
        rw [List.map_append, List.take_append_of_le_length (by simp [m]; omega)]
      have hPt : P (k + 1 + t) = P (k + 1) + ((l2.map f).take t).sum := by
        dsimp [P, k]
        have htake1 : ((l1 ++ x :: l2).map f).take (l1.length + 1 + t) =
            (l1.map f ++ [f x]) ++ (l2.map f).take t := by
          rw [List.map_append, List.map_cons]
          have hre : l1.map f ++ f x :: l2.map f = (l1.map f ++ [f x]) ++ l2.map f := by simp
          rw [hre, List.take_append]
          have hlen1 : (l1.map f ++ [f x]).length = l1.length + 1 := by simp
          rw [hlen1, List.take_of_length_le (by omega)]
          simp
        have htake2 : ((l1 ++ x :: l2).map f).take (l1.length + 1) = l1.map f ++ [f x] := by
          rw [List.map_append, List.map_cons]
          have hre : l1.map f ++ f x :: l2.map f = (l1.map f ++ [f x]) ++ l2.map f := by simp
          rw [hre, List.take_append_of_le_length (by simp)]
          have hlen1 : (l1.map f ++ [f x]).length = l1.length + 1 := by simp
          rw [← hlen1, List.take_length]
        rw [htake1, htake2, List.sum_append]
      rw [hl't, hPt, add_sub_cancel_left]
    · have hψt : ψ t = t - m := if_neg htm
      rw [hψt]
      have hl't : (l'.map f).take t = l2.map f ++ (l1.map f).take (t - m) := by
        dsimp [l']
        rw [List.map_append, List.take_append]
        have hlen2 : (l2.map f).length = m := by simp [m]
        rw [hlen2, List.take_of_length_le (by omega)]
      have hPt : P (t - m) = ((l1.map f).take (t - m)).sum := by
        dsimp [P]
        rw [List.map_append, List.take_append_of_le_length (by simp [k]; omega)]
      rw [hl't, List.sum_append, hP_l2, hPt, neg_add_eq_sub]
  have hψ_lt : ∀ t ≤ l'.length, ψ t < (l1 ++ x :: l2).length := by
    intro t ht
    have hlen' : l'.length = m + k := by simp [l', m, k]
    have hlen : (l1 ++ x :: l2).length = k + 1 + m := by simp [k, m]; omega
    dsimp [ψ]
    split_ifs <;> omega
  have hψ_inj : ∀ i j, i < j → j ≤ l'.length → ψ i ≠ ψ j := by
    intro i j hij hj
    have hlen' : l'.length = m + k := by simp [l', m, k]
    dsimp [ψ]
    split_ifs <;> omega
  intro i j hij hj hsum
  rw [hψ_eval i (by omega), hψ_eval j hj] at hsum
  have hPeq : P (ψ i) = P (ψ j) := sub_left_inj.mp hsum
  have hneψ : ψ i ≠ ψ j := hψ_inj i j hij hj
  have hlti : ψ i < (l1 ++ x :: l2).length := hψ_lt i (by omega)
  have hltj : ψ j < (l1 ++ x :: l2).length := hψ_lt j hj
  rcases lt_or_gt_of_ne hneψ with hlt | hgt
  · have := hseq (ψ i) (ψ j) hlt (le_of_lt hltj) hPeq
    omega
  · have := hseq (ψ j) (ψ i) hgt (le_of_lt hlti) hPeq.symm
    omega

private lemma list_sum_eq_finset_sum {α H : Type} [DecidableEq α] [AddCommMonoid H]
    (f : α → H) (l : List α) (hnd : l.Nodup) :
    (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons]
    rw [Finset.sum_insert (by simp [hnd.1]), ih hnd.2]

private lemma height_pair_lemma_aux {G : Type} [AddCommGroup G] [DecidableEq G] :
    ∀ m : ℕ, ∀ (P N : Finset (G × ℤ)), P.card + N.card = m →
      (∀ x ∈ P, 0 < x.2) → (∀ y ∈ N, 0 < y.2) →
      ∀ (z0 : G × ℤ), z0.2 = 0 →
      ∃ (lP lN : List (G × ℤ)),
        lP.Nodup ∧ (∀ x, x ∈ lP ↔ x ∈ P) ∧
        lN.Nodup ∧ (∀ y, y ∈ lN ↔ y ∈ N) ∧
        ∀ i j : ℕ, i ≤ lP.length → j ≤ lN.length →
          (lP.take i).sum + z0 = (lN.take j).sum →
          (i = 0 ∧ j = 0) ∨ (i = lP.length ∧ j = lN.length) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro P N hcard hP hN z0 hz0
    have hstep : ∀ (P' N' : Finset (G × ℤ)), P'.card + N'.card = m →
        (∀ x ∈ P', 0 < x.2) → (∀ y ∈ N', 0 < y.2) →
        ∀ (z' : G × ℤ), z'.2 = 0 →
        (∑ y ∈ N', y.2) ≤ (∑ x ∈ P', x.2) →
        ∃ (lP lN : List (G × ℤ)),
          lP.Nodup ∧ (∀ x, x ∈ lP ↔ x ∈ P') ∧
          lN.Nodup ∧ (∀ y, y ∈ lN ↔ y ∈ N') ∧
          ∀ i j : ℕ, i ≤ lP.length → j ≤ lN.length →
            (lP.take i).sum + z' = (lN.take j).sum →
            (i = 0 ∧ j = 0) ∨ (i = lP.length ∧ j = lN.length) := by
      intro P' N' hcard' hP' hN' z' hz' hge
      have hsnd_sum : ∀ l : List (G × ℤ), (l.sum).2 = (l.map Prod.snd).sum := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ihl => simp [ihl]
      have hfull_eq : ∀ (S : Finset (G × ℤ)) (l : List (G × ℤ)),
          l.Nodup → (∀ x, x ∈ l ↔ x ∈ S) → l.sum = ∑ x ∈ S, x := by
        intro S l hnd hm
        have hperm : l.toFinset = S := by ext x; simp [hm]
        have := list_sum_eq_finset_sum (fun x : G × ℤ => x) l hnd
        simpa [hperm] using this
      have htop_forces : ∀ (lP lN : List (G × ℤ)),
          lP.Nodup → (∀ x, x ∈ lP ↔ x ∈ P') →
          lN.Nodup → (∀ y, y ∈ lN ↔ y ∈ N') →
          ∀ j ≤ lN.length, (lP.take lP.length).sum + z' = (lN.take j).sum → j = lN.length := by
        intro lP lN hndP hmP hndN hmN j hj heq
        by_contra hlt
        have hjlt : j < lN.length := Nat.lt_of_le_of_ne hj hlt
        have h2 : ((lP.sum).2 : ℤ) = ((lN.take j).sum).2 := by
          have := congrArg Prod.snd heq
          simpa [hz'] using this
        have hPsum : (lP.sum).2 = ∑ x ∈ P', x.2 := by
          rw [hfull_eq P' lP hndP hmP, Prod.snd_sum]
        have hNsum : (lN.sum).2 = ∑ y ∈ N', y.2 := by
          rw [hfull_eq N' lN hndN hmN, Prod.snd_sum]
        have hsplit : (lN.sum).2 = ((lN.take j).sum).2 + ((lN.drop j).sum).2 := by
          conv_lhs => rw [← List.take_append_drop j lN]
          rw [List.sum_append, Prod.snd_add]
        have hdrop_pos : 0 < ((lN.drop j).sum).2 := by
          rw [hsnd_sum]
          apply list_sum_pos
          · simp [List.drop_eq_nil_iff]; omega
          · intro v hv
            rw [List.mem_map] at hv
            rcases hv with ⟨y, hy, rfl⟩
            exact hN' y ((hmN y).mp (List.mem_of_mem_drop hy))
        omega
      have hzero_forces : ∀ (lN : List (G × ℤ)),
          (∀ y, y ∈ lN ↔ y ∈ N') →
          ∀ j ≤ lN.length, (0 : G × ℤ) + z' = (lN.take j).sum → j = 0 := by
        intro lN hmN j hj heq
        by_contra hne0
        have hjpos : 0 < j := Nat.pos_of_ne_zero hne0
        have h2 : (0 : ℤ) = ((lN.take j).sum).2 := by
          have := congrArg Prod.snd heq
          simpa [hz'] using this
        have hpos : 0 < ((lN.take j).sum).2 := by
          rw [hsnd_sum]
          apply list_sum_pos
          · intro hnil
            have hlen := congrArg List.length hnil
            simp [List.length_take, Nat.min_eq_left hj] at hlen
            omega
          · intro v hv
            rw [List.mem_map] at hv
            rcases hv with ⟨y, hy, rfl⟩
            exact hN' y ((hmN y).mp (List.mem_of_mem_take hy))
        omega
      by_cases hPsmall : P'.card ≤ 1
      · refine ⟨P'.toList, N'.toList, Finset.nodup_toList P', by simp,
          Finset.nodup_toList N', by simp, ?_⟩
        intro i j hi hj heq
        have hlenP : P'.toList.length ≤ 1 := by simpa using hPsmall
        by_cases hi0 : i = 0
        · subst hi0
          left
          exact ⟨rfl, hzero_forces N'.toList (by simp) j hj (by simpa using heq)⟩
        · have hi1 : i = P'.toList.length := by omega
          subst hi1
          right
          exact ⟨rfl, htop_forces P'.toList N'.toList (Finset.nodup_toList P') (by simp)
            (Finset.nodup_toList N') (by simp) j hj heq⟩
      · have hP2 : 2 ≤ P'.card := by omega
        let sP := ∑ x ∈ P', x
        let sN := ∑ y ∈ N', y
        let bad := sP + z' - sN
        have hne_er : (P'.erase bad).Nonempty := by
          rw [← Finset.card_pos]
          have := Finset.card_erase_le (s := P') (a := bad)
          by_cases hmem : bad ∈ P'
          · rw [Finset.card_erase_of_mem hmem]; omega
          · rw [Finset.erase_eq_of_notMem hmem]; omega
        obtain ⟨p, hp_er⟩ := hne_er
        have hpP : p ∈ P' := Finset.mem_of_mem_erase hp_er
        have hp_ne : p ≠ bad := Finset.ne_of_mem_erase hp_er
        have hcard_lt : (P'.erase p).card + N'.card < m := by
          rw [Finset.card_erase_of_mem hpP]; omega
        obtain ⟨lP', lN, hndP', hmP', hndN, hmN, hgood'⟩ :=
          ih ((P'.erase p).card + N'.card) hcard_lt (P'.erase p) N' rfl
            (fun x hx => hP' x (Finset.mem_of_mem_erase hx)) hN' z' hz'
        let lP := lP' ++ [p]
        have hndP : lP.Nodup := by
          rw [List.nodup_append]
          refine ⟨hndP', by simp, ?_⟩
          rintro a ha _ hb rfl
          simp at hb
          exact Finset.notMem_erase p P' ((hmP' p).mp (hb ▸ ha))
        have hmP : ∀ x, x ∈ lP ↔ x ∈ P' := by
          intro x
          simp only [lP, List.mem_append, List.mem_singleton, hmP', Finset.mem_erase]
          constructor
          · rintro (⟨_, hx⟩ | rfl)
            · exact hx
            · exact hpP
          · intro hx
            by_cases hxp : x = p
            · exact Or.inr hxp
            · exact Or.inl ⟨hxp, hx⟩
        refine ⟨lP, lN, hndP, hmP, hndN, hmN, ?_⟩
        intro i j hi hj heq
        have hlenP : lP.length = lP'.length + 1 := by simp [lP]
        by_cases hil : i = lP.length
        · subst hil
          right
          exact ⟨rfl, htop_forces lP lN hndP hmP hndN hmN j hj heq⟩
        · have hi' : i ≤ lP'.length := by omega
          have htake : lP.take i = lP'.take i := by
            dsimp [lP]
            rw [List.take_append_of_le_length hi']
          rw [htake] at heq
          rcases hgood' i j hi' hj heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exfalso
            apply hp_ne
            have hsumP' : (lP'.take lP'.length).sum = ∑ x ∈ P'.erase p, x := by
              rw [List.take_length, hfull_eq (P'.erase p) lP' hndP' hmP']
            have hsumN : (lN.take lN.length).sum = sN := by
              rw [List.take_length, hfull_eq N' lN hndN hmN]
            rw [hsumP', hsumN] at heq
            have hsum_er : ∑ x ∈ P'.erase p, x + p = sP := Finset.sum_erase_add P' id hpP
            dsimp [bad]
            have h1 : sP - p + z' = sN := by
              have : ∑ x ∈ P'.erase p, x = sP - p := eq_sub_of_add_eq hsum_er
              rwa [this] at heq
            have h2 : sP + z' - sN = p := by
              rw [← h1]; abel
            exact h2.symm
    rcases le_or_gt (∑ y ∈ N, y.2) (∑ x ∈ P, x.2) with hge | hlt
    · exact hstep P N hcard hP hN z0 hz0 hge
    · obtain ⟨lN, lP, hndN, hmN, hndP, hmP, hgood⟩ :=
        hstep N P (by omega) hN hP (-z0) (by simp [hz0]) (le_of_lt hlt)
      refine ⟨lP, lN, hndP, hmP, hndN, hmN, ?_⟩
      intro i j hi hj heq
      have heq' : (lN.take j).sum + (-z0) = (lP.take i).sum := by
        rw [← heq]; abel
      rcases hgood j i hj hi heq' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

private lemma height_pair_lemma {G : Type} [AddCommGroup G] [DecidableEq G]
    (P N : Finset (G × ℤ))
    (hP : ∀ x ∈ P, 0 < x.2) (hN : ∀ y ∈ N, 0 < y.2)
    (z0 : G × ℤ) (hz0 : z0.2 = 0) :
    ∃ (lP lN : List (G × ℤ)),
      lP.Nodup ∧ (∀ x, x ∈ lP ↔ x ∈ P) ∧
      lN.Nodup ∧ (∀ y, y ∈ lN ↔ y ∈ N) ∧
      ∀ i j : ℕ, i ≤ lP.length → j ≤ lN.length →
        (lP.take i).sum + z0 = (lN.take j).sum →
        (i = 0 ∧ j = 0) ∨ (i = lP.length ∧ j = lN.length) :=
  height_pair_lemma_aux (P.card + N.card) P N rfl hP hN z0 hz0

private lemma lift_list_of_inj {α β : Type} [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (S : Finset α)
    (l : List β) (hnd : l.Nodup) (hm : ∀ y, y ∈ l ↔ y ∈ S.image f) :
    ∃ l' : List α, l'.Nodup ∧ (∀ a, a ∈ l' ↔ a ∈ S) ∧ l'.map f = l := by
  classical
  have hmem_l : ∀ y ∈ l, ∃ a ∈ S, f a = y := by
    intro y hy
    exact Finset.mem_image.mp ((hm y).mp hy)
  let pick : ∀ y, y ∈ l → α := fun y hy => (hmem_l y hy).choose
  have hpick_mem : ∀ y (hy : y ∈ l), pick y hy ∈ S := fun y hy => (hmem_l y hy).choose_spec.1
  have hpick_eq : ∀ y (hy : y ∈ l), f (pick y hy) = y := fun y hy => (hmem_l y hy).choose_spec.2
  let l' : List α := l.attach.map (fun ⟨y, hy⟩ => pick y hy)
  have hmap : l'.map f = l := by
    dsimp [l']
    rw [List.map_map]
    have : (f ∘ fun x : {y // y ∈ l} => pick x.1 x.2) = Subtype.val := by
      funext ⟨y, hy⟩
      exact hpick_eq y hy
    rw [this]
    simpa using (List.attach_map_val (l := l) (f := id))
  have hnd' : l'.Nodup := List.Nodup.of_map f (hmap.symm ▸ hnd)
  have hm' : ∀ a, a ∈ l' ↔ a ∈ S := by
    intro a
    constructor
    · intro ha
      rw [List.mem_map] at ha
      rcases ha with ⟨⟨y, hy⟩, _, rfl⟩
      exact hpick_mem y hy
    · intro ha
      have hfa : f a ∈ l := (hm (f a)).mpr (Finset.mem_image_of_mem f ha)
      rw [← hmap, List.mem_map] at hfa
      rcases hfa with ⟨a', ha', hfeq⟩
      exact (hf hfeq) ▸ ha'
  exact ⟨l', hnd', hm', hmap⟩

private lemma height_assemble {n : ℕ} {G : Type} [AddCommGroup G]
    (g : Fin n → G) (z : Fin n → ℤ) (hinj : Function.Injective g)
    (S : Finset (Fin n))
    (lZ : List (Fin n)) (hndZ : lZ.Nodup)
    (hmZ : ∀ a, a ∈ lZ ↔ a ∈ S ∧ z a = 0)
    (hlinZ : ∀ i j : ℕ, i < j → j ≤ lZ.length →
      ((lZ.map g).take i).sum ≠ ((lZ.map g).take j).sum) :
    ∃ (lP lN : List (Fin n)),
      lP.Nodup ∧ (∀ a, a ∈ lP ↔ a ∈ S ∧ 0 < z a) ∧
      lN.Nodup ∧ (∀ a, a ∈ lN ↔ a ∈ S ∧ z a < 0) ∧
      let L := lP.reverse ++ lZ ++ lN
      L.Nodup ∧ (∀ a, a ∈ L ↔ a ∈ S) ∧
      ∀ i j : ℕ, i < j → j ≤ L.length →
        ((L.map g).take i).sum = ((L.map g).take j).sum →
        ((L.map z).take i).sum = ((L.map z).take j).sum →
        i = 0 ∧ j = L.length := by
  classical
  let PS := S.filter (fun a => 0 < z a)
  let NS := S.filter (fun a => z a < 0)
  let e : Fin n → G × ℤ := fun a => (g a, z a)
  let eNeg : Fin n → G × ℤ := fun a => (-g a, -z a)
  have he_inj : Function.Injective e := fun a b h => hinj (congrArg Prod.fst h)
  have heNeg_inj : Function.Injective eNeg :=
    fun a b h => hinj (neg_injective (congrArg Prod.fst h))
  let Pimg := PS.image e
  let Nimg := NS.image eNeg
  let z0 : G × ℤ := ((lZ.map g).sum, 0)
  have hPimg : ∀ x ∈ Pimg, 0 < x.2 := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
    exact (Finset.mem_filter.mp ha).2
  have hNimg : ∀ y ∈ Nimg, 0 < y.2 := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨a, ha, rfl⟩
    have hneg : z a < 0 := (Finset.mem_filter.mp ha).2
    dsimp [eNeg]; omega
  obtain ⟨lPimg, lNimg, hndPimg, hmPimg, hndNimg, hmNimg, hpair⟩ :=
    height_pair_lemma Pimg Nimg hPimg hNimg z0 rfl
  obtain ⟨lP, hndP, hmP', hmapP⟩ := lift_list_of_inj e he_inj PS lPimg hndPimg hmPimg
  obtain ⟨lN, hndN, hmN', hmapN⟩ := lift_list_of_inj eNeg heNeg_inj NS lNimg hndNimg hmNimg
  have hmP : ∀ a, a ∈ lP ↔ a ∈ S ∧ 0 < z a := by
    intro a; rw [hmP']; simp [PS]
  have hmN : ∀ a, a ∈ lN ↔ a ∈ S ∧ z a < 0 := by
    intro a; rw [hmN']; simp [NS]
  refine ⟨lP, lN, hndP, hmP, hndN, hmN, ?_⟩
  dsimp only
  let L := lP.reverse ++ lZ ++ lN
  have hndL : L.Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨List.nodup_reverse.mpr hndP, hndZ, ?_⟩, hndN, ?_⟩
    · intro a ha b hb hab
      subst hab
      have h1 := ((hmP a).mp (List.mem_reverse.mp ha)).2
      have h2 := ((hmZ a).mp hb).2
      omega
    · intro a ha b hb hab
      subst hab
      have h2 := ((hmN a).mp hb).2
      rw [List.mem_append] at ha
      rcases ha with ha | ha
      · have h1 := ((hmP a).mp (List.mem_reverse.mp ha)).2; omega
      · have h1 := ((hmZ a).mp ha).2; omega
  have hmL : ∀ a, a ∈ L ↔ a ∈ S := by
    intro a
    simp only [L, List.mem_append, List.mem_reverse, hmP, hmZ, hmN]
    constructor
    · rintro ((⟨ha, _⟩ | ⟨ha, _⟩) | ⟨ha, _⟩) <;> exact ha
    · intro ha
      rcases lt_trichotomy (z a) 0 with hlt | heq | hgt
      · exact Or.inr ⟨ha, hlt⟩
      · exact Or.inl (Or.inr ⟨ha, heq⟩)
      · exact Or.inl (Or.inl ⟨ha, hgt⟩)
  refine ⟨hndL, hmL, ?_⟩
  intro i j hij hj hsumg hsumz
  have hseg_g : (((L.drop i).take (j - i)).map g).sum = 0 := by
    rw [List.map_take, List.map_drop]
    exact (list_sum_take_eq_iff (L.map g) (le_of_lt hij)).mp hsumg
  have hseg_z : (((L.drop i).take (j - i)).map z).sum = 0 := by
    rw [List.map_take, List.map_drop]
    exact (list_sum_take_eq_iff (L.map z) (le_of_lt hij)).mp hsumz
  let p := lP.length
  let q := lZ.length
  let r := lN.length
  have hlenL : L.length = p + q + r := by simp [L, p, q, r]; omega
  have hjL : j ≤ L.length := hj
  have hseg_ne : (L.drop i).take (j - i) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_take, List.length_drop, List.length_nil] at hlen
    omega
  by_cases h1 : i < p ∧ j ≤ p + q
  · exfalso
    have hsub : ∀ a ∈ (L.drop i).take (j - i), 0 ≤ z a := by
      intro a ha
      have ha' : a ∈ L.take j := by
        have hsub1 : (L.drop i).take (j - i) ⊆ L.take j := by
          intro x hx
          have hcat : L.take j = L.take i ++ (L.drop i).take (j - i) := by
            have := list_take_sum_sub (G := ℤ) (L.map z) (le_of_lt hij)
            have h1' : L.take j = (L.take i ++ L.drop i).take j := by rw [List.take_append_drop]
            rw [h1', List.take_append, List.take_of_length_le (by rw [List.length_take_of_le (by omega)]; omega),
              List.length_take_of_le (by omega)]
          rw [hcat, List.mem_append]
          exact Or.inr hx
        exact hsub1 ha
      have htakeL : L.take j = (lP.reverse ++ lZ).take j := by
        dsimp [L]
        rw [List.take_append_of_le_length (by simp [p, q]; exact h1.2)]
      rw [htakeL] at ha'
      have ha'' := List.mem_of_mem_take ha'
      rw [List.mem_append] at ha''
      rcases ha'' with ha'' | ha''
      · exact le_of_lt ((hmP a).mp (List.mem_reverse.mp ha'')).2
      · exact le_of_eq ((hmZ a).mp ha'').2.symm
    have hex_pos : ∃ a ∈ (L.drop i).take (j - i), 0 < z a := by
      have hiL : i < L.length := by omega
      have h0len : 0 < ((L.drop i).take (j - i)).length := by
        rw [List.length_take, List.length_drop]; omega
      let a := ((L.drop i).take (j - i))[0]
      refine ⟨a, List.getElem_mem h0len, ?_⟩
      have ha_eq : a = L[i] := by simp [a]
      have hLi : L[i] ∈ lP.reverse := by
        have hget : L[i] = (lP.reverse)[i]'(by simp [p]; exact h1.1) := by
          simp only [L]
          rw [List.getElem_append_left (by simp [p, q]; omega),
            List.getElem_append_left (by simp [p]; exact h1.1)]
        rw [hget]
        exact List.getElem_mem _
      rw [ha_eq]
      exact ((hmP L[i]).mp (List.mem_reverse.mp hLi)).2
    have hpos : 0 < (((L.drop i).take (j - i)).map z).sum := by
      obtain ⟨a, ha_mem, ha_pos⟩ := hex_pos
      obtain ⟨s1, s2, hs⟩ := List.append_of_mem ha_mem
      have hnn1 : 0 ≤ (s1.map z).sum := list_sum_nonneg fun v hv => by
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hsub u (hs ▸ by simp [hu])
      have hnn2 : 0 ≤ (s2.map z).sum := list_sum_nonneg fun v hv => by
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hsub u (hs ▸ by simp [hu])
      rw [hs, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    omega
  by_cases h2 : p ≤ i ∧ j ≤ p + q
  · exfalso
    have hseg_eq : (L.drop i).take (j - i) = (lZ.drop (i - p)).take (j - i) := by
      dsimp [L]
      rw [List.drop_append_of_le_length (by simp [p, q]; omega)]
      have hdrop1 : (lP.reverse ++ lZ).drop i = lZ.drop (i - p) := by
        rw [List.drop_append]
        have hlenP : lP.reverse.length = p := by simp [p]
        rw [hlenP, List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [hdrop1, List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    rw [hseg_eq] at hseg_g
    have hji : i - p < j - p := by omega
    have hjq : j - p ≤ lZ.length := by omega
    have hsub_eq : (j - p) - (i - p) = j - i := by omega
    rw [← hsub_eq] at hseg_g
    have hkeq : ((lZ.map g).take (i - p)).sum = ((lZ.map g).take (j - p)).sum := by
      rw [list_sum_take_eq_iff (lZ.map g) (le_of_lt hji), ← List.map_drop, ← List.map_take]
      exact hseg_g
    exact hlinZ (i - p) (j - p) hji hjq hkeq
  by_cases h3 : p ≤ i ∧ p + q < j
  · exfalso
    have hsub : ∀ a ∈ (L.drop i).take (j - i), z a ≤ 0 := by
      intro a ha
      have ha' : a ∈ L.drop i := List.mem_of_mem_take ha
      have hdropL : L.drop i = (lZ ++ lN).drop (i - p) := by
        dsimp [L]
        rw [List.append_assoc, List.drop_append]
        have hlenP : lP.reverse.length = p := by simp [p]
        rw [hlenP, List.drop_eq_nil_of_le (by omega), List.nil_append]
      rw [hdropL] at ha'
      have ha'' := List.mem_of_mem_drop ha'
      rw [List.mem_append] at ha''
      rcases ha'' with ha'' | ha''
      · exact le_of_eq ((hmZ a).mp ha'').2
      · exact le_of_lt ((hmN a).mp ha'').2
    have hex_neg : ∃ a ∈ (L.drop i).take (j - i), z a < 0 := by
      have hlast_len : j - i - 1 < ((L.drop i).take (j - i)).length := by
        rw [List.length_take, List.length_drop]; omega
      let a := ((L.drop i).take (j - i))[j - i - 1]
      refine ⟨a, List.getElem_mem hlast_len, ?_⟩
      have ha_eq : a = L[j - 1]'(by omega) := by
        dsimp [a]
        rw [List.getElem_take, List.getElem_drop]
        congr 1; omega
      have hLj : L[j - 1]'(by omega) ∈ lN := by
        have hget : L[j - 1]'(by omega) = lN[j - 1 - (p + q)]'(by omega) := by
          simp only [L]
          rw [List.getElem_append_right (by simp [p, q]; omega)]
          congr 1; simp [p, q]
        rw [hget]
        exact List.getElem_mem _
      rw [ha_eq]
      exact ((hmN _).mp hLj).2
    have hneg : (((L.drop i).take (j - i)).map z).sum < 0 := by
      obtain ⟨a, ha_mem, ha_neg⟩ := hex_neg
      obtain ⟨s1, s2, hs⟩ := List.append_of_mem ha_mem
      have hnp1 : (s1.map z).sum ≤ 0 := list_sum_nonpos fun v hv => by
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hsub u (hs ▸ by simp [hu])
      have hnp2 : (s2.map z).sum ≤ 0 := list_sum_nonpos fun v hv => by
        rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
        exact hsub u (hs ▸ by simp [hu])
      rw [hs, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      omega
    omega
  · have hi_lt : i < p := by omega
    have hj_gt : p + q < j := by omega
    let i' := p - i
    let j' := j - (p + q)
    have hseg_split : (L.drop i).take (j - i) =
        (lP.take i').reverse ++ lZ ++ lN.take j' := by
      dsimp [L]
      have hdrop : (lP.reverse ++ lZ ++ lN).drop i = (lP.reverse.drop i ++ lZ) ++ lN := by
        rw [List.drop_append_of_le_length (by simp [p, q]; omega),
          List.drop_append_of_le_length (by simp [p]; omega)]
      rw [hdrop, list_reverse_drop lP (le_of_lt hi_lt)]
      have hlen1 : ((lP.take i').reverse ++ lZ).length = i' + q := by
        simp [i', p, q]
      rw [List.take_append, hlen1, List.take_of_length_le (by rw [hlen1]; dsimp [i']; omega)]
      congr 2; dsimp [i', j']; omega
    have he_sum : ∀ l : List (Fin n), (l.map e).sum = ((l.map g).sum, (l.map z).sum) := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ihl => simp [e, ihl]
    have heNeg_sum : ∀ l : List (Fin n),
        (l.map eNeg).sum = (-((l.map g).sum), -((l.map z).sum)) := by
      intro l
      induction l with
      | nil => ext <;> simp
      | cons a tl ihl =>
        simp only [List.map_cons, List.sum_cons, ihl, eNeg, Prod.mk_add_mk]
        ext <;> abel
    have hseg_e : (((L.drop i).take (j - i)).map e).sum = 0 := by
      rw [he_sum, hseg_g, hseg_z]; rfl
    rw [hseg_split, List.map_append, List.map_append, List.sum_append, List.sum_append] at hseg_e
    have hPpart : ((lP.take i').reverse.map e).sum = (lPimg.take i').sum := by
      rw [List.map_reverse, List.sum_reverse, List.map_take, hmapP]
    have hZpart : (lZ.map e).sum = z0 := by
      rw [he_sum]
      have hZz : (lZ.map z).sum = 0 := by
        apply List.sum_eq_zero
        intro v hv
        rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
        exact ((hmZ a).mp ha).2
      simp [z0, hZz]
    have hNpart : ((lN.take j').map e).sum = -((lNimg.take j').sum) := by
      rw [← hmapN, ← List.map_take, he_sum, heNeg_sum]
      ext <;> simp
    rw [hPpart, hZpart, hNpart] at hseg_e
    have heq_pair : (lPimg.take i').sum + z0 = (lNimg.take j').sum :=
      sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hseg_e)
    have hlenPi : lPimg.length = p := by rw [← hmapP, List.length_map]
    have hlenNi : lNimg.length = r := by rw [← hmapN, List.length_map]
    have hj_pqr : j ≤ p + q + r := by
      have hlenL' : (lP.reverse ++ lZ ++ lN).length = p + q + r := hlenL
      omega
    rcases hpair i' j' (by dsimp [i']; omega) (by dsimp [j']; omega) heq_pair with ⟨hi'0, _⟩ | ⟨hi'p, hj'r⟩
    · dsimp [i'] at hi'0; omega
    · dsimp [i', j'] at hi'p hj'r
      have hlenL' : (lP.reverse ++ lZ ++ lN).length = p + q + r := hlenL
      exact ⟨by omega, by omega⟩

private lemma sequenceable_neg {G : Type} [AddCommGroup G] [DecidableEq G] (T : Finset G)
    (h : Sequenceable T) : Sequenceable (T.image (fun x => -x)) := by
  obtain ⟨l, hnd, hm, hseq⟩ := h
  refine ⟨l.map (fun x => -x), hnd.map neg_injective, ?_, ?_⟩
  · intro x
    simp only [List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).mp hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩; exact ⟨y, (hm y).mpr hy, rfl⟩
  · intro i j hij hj hsum
    rw [List.length_map] at hj ⊢
    apply hseq i j hij hj
    rw [← List.map_take, ← List.map_take] at hsum
    have hneg_sum : ∀ s : List G, (s.map (fun x => -x)).sum = -(s.sum) := by
      intro s
      induction s with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    rw [hneg_sum, hneg_sum] at hsum
    exact neg_injective hsum

private lemma H2_nonneg_total {n : ℕ} {G : Type} [AddCommGroup G]
    (g : Fin n → G) (z : Fin n → ℤ) (hinj : Function.Injective g)
    (hne : ∀ a, g a ≠ 0) (hz_ne : ∃ a, z a ≠ 0)
    (hsmall : ∀ T : Finset G, (∀ x, x ∈ T ↔ ∃ a, g a = x ∧ z a = 0) →
      5 ≤ T.card → Sequenceable T)
    (htot : 0 ≤ ∑ a : Fin n, z a) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ a, a ∈ l) ∧
      ∀ i j : ℕ, i < j → j ≤ l.length →
        ((l.map g).take i).sum = ((l.map g).take j).sum →
        ((l.map z).take i).sum = ((l.map z).take j).sum →
        i = 0 ∧ j = l.length := by
  classical
  let Z : Finset (Fin n) := Finset.univ.filter (fun a => z a = 0)
  let TZ : Finset G := Z.image g
  have hTZ : ∀ x, x ∈ TZ ↔ ∃ a, g a = x ∧ z a = 0 := by
    intro x
    simp only [TZ, Z, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨a, rfl, ha⟩
    · rintro ⟨a, rfl, ha⟩; exact ⟨a, ha, rfl⟩
  have h0TZ : (0 : G) ∉ TZ := by
    intro h0
    rcases (hTZ 0).mp h0 with ⟨a, ha, _⟩
    exact hne a ha
  have hseqTZ : Sequenceable TZ := by
    rcases lt_or_ge TZ.card 5 with hlt | hge
    · exact sequenceable_card_le_four TZ h0TZ (by omega)
    · exact hsmall TZ hTZ hge
  obtain ⟨lTZ, hndTZ, hmTZ, hgoodTZ⟩ := hseqTZ
  obtain ⟨lZ, hndZ, hmZ', hmapZ⟩ := lift_list_of_inj g hinj Z lTZ hndTZ hmTZ
  have hmZ : ∀ a, a ∈ lZ ↔ a ∈ Finset.univ ∧ z a = 0 := by
    intro a; rw [hmZ']; simp [Z]
  have hgoodZ : ∀ i j : ℕ, i < j → j ≤ lZ.length →
      ((lZ.map g).take i).sum = ((lZ.map g).take j).sum → i = 0 ∧ j = lZ.length := by
    intro i j hij hj hsum
    have hlen : lTZ.length = lZ.length := by rw [← hmapZ, List.length_map]
    rw [hmapZ] at hsum
    have := hgoodTZ i j hij (by omega) hsum
    omega
  by_cases hcaseA : lZ = [] ∨ (lZ.map g).sum ≠ 0
  · have hlinZ : ∀ i j : ℕ, i < j → j ≤ lZ.length →
        ((lZ.map g).take i).sum ≠ ((lZ.map g).take j).sum := by
      intro i j hij hj hsum
      obtain ⟨rfl, rfl⟩ := hgoodZ i j hij hj hsum
      rcases hcaseA with rfl | hne0
      · simp at hij
      · rw [List.take_zero, List.sum_nil, ← List.length_map (f := g), List.take_length] at hsum
        exact hne0 hsum.symm
    obtain ⟨lP, lN, _, _, _, _, hndL, hmL, hgoodL⟩ :=
      height_assemble g z hinj Finset.univ lZ hndZ hmZ hlinZ
    exact ⟨lP.reverse ++ lZ ++ lN, hndL, fun a => (hmL a).mpr (Finset.mem_univ a), hgoodL⟩
  · push_neg at hcaseA
    rcases hcaseA with ⟨hlZ_ne, hlZ_sum0⟩
    have hZcard : 2 ≤ Z.card := by
      have hlenZ : lZ.length = Z.card := by
        have : lZ.toFinset = Z := by ext a; simp [hmZ']
        rw [← this, List.toFinset_card_of_nodup hndZ]
      by_contra hlt
      have h1 : lZ.length = 1 := by
        have hpos : 0 < lZ.length := List.length_pos_iff.mpr hlZ_ne
        omega
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      simp at hlZ_sum0
      exact hne a hlZ_sum0
    let totG := ∑ a : Fin n, g a
    have hex_zstar : ∃ a ∈ Z, g a ≠ totG := by
      by_contra hall
      push_neg at hall
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Z.card)
      exact hab (hinj ((hall a ha).trans (hall b hb).symm))
    obtain ⟨zstar, hzstar_Z, hzstar_ne⟩ := hex_zstar
    have hzstar_z : z zstar = 0 := (Finset.mem_filter.mp hzstar_Z).2
    have hzstar_mem : zstar ∈ lZ := (hmZ' zstar).mpr hzstar_Z
    obtain ⟨lZ', hndZ', hmZ'', _, hlinZ'⟩ :=
      cut_zero_sum_sequencing g lZ hndZ hlZ_sum0 hgoodZ hzstar_mem
    let S' := Finset.univ.erase zstar
    have hmZ'S : ∀ a, a ∈ lZ' ↔ a ∈ S' ∧ z a = 0 := by
      intro a
      rw [hmZ'', hmZ']
      simp [S', Z, and_comm]
    obtain ⟨lP, lN, hndP, hmP, hndN, hmN, hndL, hmL, hgoodL⟩ :=
      height_assemble g z hinj S' lZ' hndZ' hmZ'S hlinZ'
    let L := lP.reverse ++ lZ' ++ lN
    have hL_sumg : (L.map g).sum ≠ 0 := by
      have hperm : L.toFinset = S' := by ext a; rw [List.mem_toFinset]; exact hmL a
      have hsumL : (L.map g).sum = ∑ a ∈ S', g a := by
        rw [← hperm]
        exact list_sum_eq_finset_sum g L hndL
      have htot_eq : ∑ a ∈ S', g a + g zstar = totG :=
        Finset.sum_erase_add Finset.univ g (Finset.mem_univ zstar)
      rw [hsumL]
      intro h0
      rw [h0, zero_add] at htot_eq
      exact hzstar_ne htot_eq
    have hL_sumz : (L.map z).sum = ∑ a : Fin n, z a := by
      have hperm : L.toFinset = S' := by ext a; rw [List.mem_toFinset]; exact hmL a
      have hsumL : (L.map z).sum = ∑ a ∈ S', z a := by
        rw [← hperm]
        exact list_sum_eq_finset_sum z L hndL
      have htot_eq : ∑ a ∈ S', z a + z zstar = ∑ a : Fin n, z a :=
        Finset.sum_erase_add Finset.univ z (Finset.mem_univ zstar)
      rw [hsumL]
      rw [hzstar_z, add_zero] at htot_eq
      exact htot_eq
    have hlinL : ∀ i j : ℕ, i < j → j ≤ L.length →
        ((L.map g).take i).sum = ((L.map g).take j).sum →
        ((L.map z).take i).sum = ((L.map z).take j).sum → False := by
      intro i j hij hj hsg hsz
      obtain ⟨rfl, rfl⟩ := hgoodL i j hij hj hsg hsz
      rw [List.take_zero, List.sum_nil, ← List.length_map (f := g), List.take_length] at hsg
      exact hL_sumg hsg.symm
    have hlP_ne : lP ≠ [] := by
      intro hnil
      have hno_pos : ∀ a : Fin n, z a ≤ 0 := by
        intro a
        by_contra hgt
        push_neg at hgt
        have haS : a ∈ S' := by
          simp only [S', Finset.mem_erase, Finset.mem_univ, and_true]
          intro h; subst h; omega
        have : a ∈ lP := (hmP a).mpr ⟨haS, hgt⟩
        simp [hnil] at this
      obtain ⟨a0, ha0⟩ := hz_ne
      have ha0_neg : z a0 < 0 := lt_of_le_of_ne (hno_pos a0) ha0
      have hsum_neg : ∑ a : Fin n, z a < 0 := by
        have hrest : ∑ a ∈ Finset.univ.erase a0, z a ≤ 0 :=
          Finset.sum_nonpos (fun a _ => hno_pos a)
        have hadd := Finset.sum_erase_add Finset.univ z (Finset.mem_univ a0)
        omega
      omega
    refine ⟨zstar :: L, ?_, ?_, ?_⟩
    · rw [List.nodup_cons]
      exact ⟨fun h => (Finset.notMem_erase zstar Finset.univ) ((hmL zstar).mp h), hndL⟩
    · intro a
      rw [List.mem_cons, hmL]
      simp only [S', Finset.mem_erase, Finset.mem_univ, and_true]
      tauto
    · intro i j hij hj hsg hsz
      rcases i with _ | i
      · by_cases hj1 : j = 1
        · subst hj1
          simp at hsg
          exact absurd hsg.symm (hne zstar)
        · by_cases hjend : j = (zstar :: L).length
          · exact ⟨rfl, hjend⟩
          · exfalso
            let k := j - 1
            have hk_pos : 0 < k := by omega
            have hk_lt : k < L.length := by simp at hj hjend; omega
            have hkz : ((L.map z).take k).sum = 0 := by
              have htake : ((zstar :: L).map z).take j = z zstar :: (L.map z).take k := by
                cases j with
                | zero => omega
                | succ j' => simp [k]
              rw [htake] at hsz
              simpa [hzstar_z] using hsz.symm
            by_cases hk_le : k ≤ lP.length + lZ'.length
            · have hnn : ∀ a ∈ L.take k, 0 ≤ z a := by
                intro a ha
                have htakeL : L.take k = (lP.reverse ++ lZ').take k := by
                  dsimp [L]
                  rw [List.take_append_of_le_length (by simp; exact hk_le)]
                rw [htakeL] at ha
                have ha' := List.mem_of_mem_take ha
                rw [List.mem_append] at ha'
                rcases ha' with ha' | ha'
                · exact le_of_lt ((hmP a).mp (List.mem_reverse.mp ha')).2
                · exact le_of_eq ((hmZ'S a).mp ha').2.symm
              have htk0 : 0 < (L.take k).length := by rw [List.length_take]; omega
              have h0_pos : 0 < z ((L.take k)[0]'htk0) := by
                have hget : (L.take k)[0]'htk0 =
                    lP.reverse[0]'(by simp [List.length_pos_iff.mpr hlP_ne]) := by
                  rw [List.getElem_take]
                  simp only [L]
                  rw [List.getElem_append_left (by simp; have := List.length_pos_iff.mpr hlP_ne; omega),
                    List.getElem_append_left (by simp [List.length_pos_iff.mpr hlP_ne])]
                rw [hget]
                exact ((hmP _).mp (List.mem_reverse.mp (List.getElem_mem _))).2
              have hpos : 0 < ((L.take k).map z).sum := by
                cases htk : L.take k with
                | nil =>
                  simp [htk] at htk0
                | cons hd tl =>
                  have hhd : 0 < z hd := by simpa [htk] using h0_pos
                  have htl : 0 ≤ (tl.map z).sum := list_sum_nonneg fun v hv => by
                    rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
                    exact hnn u (htk ▸ by simp [hu])
                  simp only [List.map_cons, List.sum_cons]
                  omega
              rw [← List.map_take] at hkz
              omega
            · have hdrop_sub : ∀ a ∈ L.drop k, z a < 0 := by
                intro a ha
                have hdropL : L.drop k = lN.drop (k - (lP.length + lZ'.length)) := by
                  dsimp [L]
                  rw [List.drop_append]
                  have hlen1 : (lP.reverse ++ lZ').length = lP.length + lZ'.length := by simp
                  rw [hlen1, List.drop_eq_nil_of_le (by omega), List.nil_append]
                rw [hdropL] at ha
                exact ((hmN a).mp (List.mem_of_mem_drop ha)).2
              have hdrop_ne : L.drop k ≠ [] := by
                simp [List.drop_eq_nil_iff]; omega
              have hdrop_neg : ((L.drop k).map z).sum < 0 := by
                apply list_sum_neg
                · simpa using hdrop_ne
                · intro v hv
                  rcases List.mem_map.mp hv with ⟨a, ha, rfl⟩
                  exact hdrop_sub a ha
              have hsplit : (L.map z).sum = ((L.map z).take k).sum + ((L.map z).drop k).sum := by
                rw [← List.sum_append, List.take_append_drop]
              rw [List.map_drop] at hdrop_neg
              omega
      · exfalso
        cases j with
        | zero => omega
        | succ j' =>
          simp only [List.map_cons, List.take_succ_cons, List.sum_cons, add_right_inj] at hsg hsz
          exact hlinL i j' (by omega) (by simpa using hj) hsg hsz

end OMA.P_arxiv_2203_16658_R2_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2203_16658_R2_H2_R1.H2 := by
  intro n _ G _ g z hinj hne hz_ne hsmall
  rcases le_or_gt (0 : ℤ) (∑ a : Fin n, z a) with hnn | hneg
  · exact OMA.P_arxiv_2203_16658_R2_H2_R1_H2.H2_nonneg_total g z hinj hne hz_ne hsmall hnn
  · have hneg_sum : 0 ≤ ∑ a : Fin n, (-z a) := by
      rw [Finset.sum_neg_distrib]; omega
    have hsmall_neg : ∀ T : Finset G, (∀ x, x ∈ T ↔ ∃ a, -g a = x ∧ -z a = 0) →
        5 ≤ T.card → OMA.S_arxiv_2203_16658.Sequenceable T := by
      classical
      intro T hT hcard
      let T' := T.image (fun x => -x)
      have hT' : ∀ x, x ∈ T' ↔ ∃ a, g a = x ∧ z a = 0 := by
        intro x
        simp only [T', Finset.mem_image, hT]
        constructor
        · rintro ⟨y, ⟨a, hga, hza⟩, rfl⟩
          exact ⟨a, by rw [← hga, neg_neg], neg_eq_zero.mp hza⟩
        · rintro ⟨a, rfl, hza⟩
          exact ⟨-g a, ⟨a, rfl, by simp [hza]⟩, neg_neg (g a)⟩
      have hcard' : 5 ≤ T'.card := by
        rw [Finset.card_image_of_injective T neg_injective]
        exact hcard
      have hseq' := hsmall T' hT' hcard'
      have hTeq : T'.image (fun x => -x) = T := by
        ext x
        simp only [T', Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
        · intro hx; exact ⟨-x, ⟨x, hx, rfl⟩, neg_neg x⟩
      rw [← hTeq]
      exact OMA.P_arxiv_2203_16658_R2_H2_R1_H2.sequenceable_neg T' hseq'
    obtain ⟨l, hnd, hm, hgood⟩ :=
      OMA.P_arxiv_2203_16658_R2_H2_R1_H2.H2_nonneg_total (fun a => -g a) (fun a => -z a)
        (neg_injective.comp hinj) (fun a => neg_ne_zero.mpr (hne a))
        (let ⟨a, ha⟩ := hz_ne; ⟨a, neg_ne_zero.mpr ha⟩) hsmall_neg hneg_sum
    refine ⟨l, hnd, hm, ?_⟩
    intro i j hij hj hsg hsz
    have hneg_map : ∀ {H : Type} [AddCommGroup H] (f : Fin n → H) (k : ℕ),
        ((l.map (fun a => -f a)).take k).sum = -(((l.map f).take k).sum) := by
      intro H _ f k
      rw [← List.map_take, ← List.map_take]
      induction (l.take k) with
      | nil => simp
      | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; abel
    exact hgood i j hij hj
      (by rw [hneg_map, hneg_map, hsg])
      (by rw [hneg_map, hneg_map, hsz])
