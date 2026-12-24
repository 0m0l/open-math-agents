import OMAReductions.R_oeis_a364969_R1_H2_R1

-- Reduction oeis-a364969.R1.H2.R1.H1.R1
-- Credit: @MMexicann

namespace OMA.R_oeis_a364969_R1_H2_R1_H1_R1

open OMA.S_oeis_a364969 OMA.R_oeis_a364969_R1_H2_R1

/-!
# Coverage at the first doubled multiplicity in A364969

Write C(t,x) for the number of occurrences of x in the first t terms.
The cutoff for m is the first time any C(t,x) reaches 2m. A value m is
late if it has still not appeared one step after its cutoff.

Two unconditional estimates are useful here.
* For 3q + 12 ≤ x ≤ n we prove q(C(n,x) + 3) ≤ n. Each even visit to a
  fixed label yields a distinct rank r and the next lookup a(r).
* When a count first reaches n, at most 1 + max_{j ≤ n} a(j) of the first
  n values are missing one step later. We inject them into predecessor
  values, allowing zero for the initial term.

In particular the range has natural density one (range_density_one).
To get every value it suffices to study cutoffs after a fixed length
run of hits. The open estimates ask for a second label reaching m,
and for at most one m-th visit at an odd position. These involve only
the finite prefix through the step following the cutoff.

The earlier record-source investigation on the problem board (#1784922)
and the wiki report on large-label bounds inspired this approach.
-/

lemma first_record {m : ℕ} (hm : 0 < m) :
    ∃ t : ℕ, 0 < t ∧ (pre t).count (a t) = m ∧
      ∀ j < t, ∀ x : ℕ, (pre j).count x < m := by
  classical
  have hit : ∃ t : ℕ, ∃ x : ℕ, m ≤ (pre t).count x := by
    by_contra h
    have small (t x : ℕ) : (pre t).count x < m :=
      lt_of_not_ge (fun hx ↦ h ⟨t, x, hx⟩)
    have bound (i : ℕ) (hi : 0 < i) : a i ≤ m := by
      induction i using Nat.strong_induction_on with
      | _ i ih =>
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
        by_cases hj : j = 0
        · subst j
          exact (show a 1 = 1 by rfl).le.trans hm
        by_cases he : (j + 1) % 2 = 0
        · rw [read_even (by omega) he]
          obtain ⟨hl, hu⟩ := bounds j (by omega)
          exact ih (a j) (by omega) hl
        · rw [odd_rank (by omega) (by omega)]
          exact (small _ _).le
    have total (n : ℕ) : (∑ x ∈ Finset.range (m + 1), (pre n).count x) = n := by
      induction n with
      | zero => simp [pre]
      | succ n ih =>
        have hmem : a (n + 1) ∈ Finset.range (m + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (bound _ (by omega)))
        simp only [rank_step, Finset.sum_add_distrib, ih]
        simp [hmem]
    let n := (m + 1) * m + 1
    have hle : n ≤ (m + 1) * m := calc
      n = ∑ x ∈ Finset.range (m + 1), (pre n).count x := (total n).symm
      _ ≤ ∑ _x ∈ Finset.range (m + 1), m := Finset.sum_le_sum fun x _ ↦ (small n x).le
      _ = (m + 1) * m := by simp
    exact Nat.not_succ_le_self _ hle
  have before : ∀ j < Nat.find hit, ∀ x : ℕ, (pre j).count x < m := by
    intro j hj x
    exact lt_of_not_ge (fun hx ↦ Nat.find_min hit hj ⟨x, hx⟩)
  obtain ⟨x, hx⟩ := Nat.find_spec hit
  refine ⟨Nat.find hit, ?_, ?_, before⟩
  · have := List.count_le_length (l := pre (Nat.find hit)) (a := x)
    rw [prefix_size] at this
    omega
  · cases h : Nat.find hit with
    | zero => rw [h] at hx; simp [pre] at hx; omega
    | succ j =>
      have hprev := before j (by omega) x
      rw [h, rank_step] at hx
      have he : a (j + 1) = x := by split at hx <;> omega
      rw [if_pos he] at hx
      rw [he, rank_step, if_pos he]
      omega

lemma missing_unbounded (h : ¬ H1) (N : ℕ) :
    ∃ m : ℕ, N < m ∧ ∀ i : ℕ, a i ≠ m := by
  have hfin : Set.Finite {i : ℕ | a i = a (N + 1)} := by
    by_contra hinf
    exact h ⟨a (N + 1), (bounds (N + 1) (by omega)).1, hinf⟩
  have hmem : N + 1 ∈ hfin.toFinset := by rw [hfin.mem_toFinset]; rfl
  let m := hfin.toFinset.max' ⟨N + 1, hmem⟩
  have hm : N + 1 ≤ m := Finset.le_max' _ _ hmem
  have heq : a m = a (N + 1) := by
    have hlast : m ∈ hfin.toFinset := Finset.max'_mem _ ⟨N + 1, hmem⟩
    exact hfin.mem_toFinset.mp hlast
  refine ⟨m, by omega, ?_⟩
  intro i hi
  have hhit : ∃ j : ℕ, a j = m := ⟨i, hi⟩
  let j := Nat.find hhit
  have hj : a j = m := Nat.find_spec hhit
  have hjpos : 0 < j := by
    by_contra! hz
    rw [show j = 0 by omega, show a 0 = 0 by rfl] at hj
    omega
  have hjodd : j % 2 = 1 := by
    by_contra! hpar
    obtain ⟨r, hr⟩ : ∃ r : ℕ, j = r + 1 := ⟨j - 1, by omega⟩
    have hrpos : 0 < r := by omega
    have hu := (bounds r hrpos).2
    have hlt : a r < Nat.find hhit := by change a r < j; omega
    apply Nat.find_min hhit hlt
    rw [hr, read_even hrpos (by omega)] at hj
    exact hj
  have hnext : a (j + 1) = a (N + 1) := by
    rw [read_even hjpos (by omega), hj, heq]
  have hmem' : j + 1 ∈ hfin.toFinset := by rw [hfin.mem_toFinset]; exact hnext
  have hle : j + 1 ≤ m := Finset.le_max' _ _ hmem'
  have hbound := (bounds j hjpos).2
  omega

lemma reach_rank {m t x : ℕ} (hm : 0 < m) (ht : m ≤ (pre t).count x) :
    ∃ i : ℕ, 0 < i ∧ i ≤ t ∧ a i = x ∧ (pre i).count x = m := by
  induction t with
  | zero =>
    simp [pre] at ht
    omega
  | succ t ih =>
    by_cases h : m ≤ (pre t).count x
    · obtain ⟨i, hi, hit, ha, hr⟩ := ih h
      exact ⟨i, hi, by omega, ha, hr⟩
    · rw [rank_step] at ht
      have ha : a (t + 1) = x := by
        by_contra hne
        rw [if_neg hne] at ht
        omega
      refine ⟨t + 1, by omega, le_rfl, ha, ?_⟩
      rw [rank_step, if_pos ha]
      rw [if_pos ha] at ht
      omega

lemma rank_unique {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (ha : a i = a j)
    (hr : (pre i).count (a i) = (pre j).count (a j)) : i = j := by
  have strict {u v : ℕ} (hv : 0 < v) (huv : u < v) :
      (pre u).count (a v) < (pre v).count (a v) := by
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, v = r + 1 := ⟨v - 1, (Nat.sub_add_cancel hv).symm⟩
    have hle : (pre u).count (a (r + 1)) ≤ (pre r).count (a (r + 1)) :=
      rank_monotone _ (show u ≤ r by omega)
    rw [rank_step, if_pos rfl]
    omega
  rcases lt_trichotomy i j with h | h | h
  · rw [ha] at hr
    exact False.elim ((strict hj h).ne hr)
  · exact h
  · rw [← ha] at hr
    exact False.elim ((strict hi h).ne hr.symm)

lemma early_bound {m t : ℕ} (hm : 0 < m) (ht : ∀ j < t, ∀ x : ℕ, (pre j).count x < m)
    (i : ℕ) (hi : i < t) : a i ≤ m := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hs : i ≤ 1
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact Nat.zero_le m
      · exact hm
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, i = r + 1 := ⟨i - 1, by omega⟩
    have hr : 0 < r := by omega
    by_cases he : (r + 1) % 2 = 0
    · rw [read_even hr he]
      have hbound := (bounds r hr).2
      exact ih (a r) (by omega) (by omega)
    · rw [odd_rank hr (by omega)]
      exact (ht r (by omega) (a r)).le

/-- If a value has not appeared by the step following the first count n,
the corresponding visit of the record label was at an odd position.
Except at index one, its even predecessor is a lookup in the first n
entries. Two different such visits cannot have the same predecessor value. -/
lemma missing_slots {n t B : ℕ} (hn : 0 < n)
    (ht : (pre t).count (a t) = n)
    (hfirst : ∀ j < t, ∀ x : ℕ, (pre j).count x < n)
    (hb : ∀ j ≤ n, a j ≤ B)
    (S : Finset ℕ) (hS : ∀ m ∈ S, 0 < m ∧ m ≤ n ∧ ∀ i ≤ t + 1, a i ≠ m) :
    S.card ≤ B + 1 := by
  classical
  have slots (m : ℕ) (hm : m ∈ S) :
      ∃ j : ℕ, j < t ∧ j % 2 = 0 ∧ a (j + 1) = a t ∧ (pre (j + 1)).count (a t) = m := by
    obtain ⟨hl, hu, miss⟩ := hS m hm
    obtain ⟨i, hi, hit, ha, hr⟩ := reach_rank hl (hu.trans ht.ge)
    have hodd : i % 2 = 1 := by
      by_contra he
      apply miss (i + 1) (by omega)
      rw [odd_rank hi (by omega), ha, hr]
    exact ⟨i - 1, by omega, by omega, by rwa [Nat.sub_add_cancel hi],
      by rwa [Nat.sub_add_cancel hi]⟩
  choose! j hj he hv hr using slots
  have small (m : ℕ) (hm : m ∈ S) : a (j m) ≤ B := by
    have e := he m hm
    have l := hj m hm
    by_cases hz : j m = 0
    · rw [hz]; exact Nat.zero_le _
    have hp : 0 < j m - 1 := by omega
    have hlook := read_even hp (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j m)] at hlook
    rw [hlook]
    exact hb _ (early_bound hn hfirst _ (by omega))
  have distinct : Set.InjOn (fun m ↦ a (j m)) (S : Set ℕ) := by
    intro m hm r hr' eq
    change a (j m) = a (j r) at eq
    have et : j m = j r := by
      by_cases h : j m = 0
      · rw [h, show a 0 = 0 by rfl] at eq
        by_contra bad
        have := (bounds (j r) (by omega)).1
        omega
      by_cases h' : j r = 0
      · rw [h', show a 0 = 0 by rfl] at eq
        have := (bounds (j m) (by omega)).1
        omega
      apply rank_unique (by omega) (by omega) eq
      have e₁ := he m hm
      have e₂ := he r hr'
      rw [← odd_rank (by omega) (by omega), ← odd_rank (by omega) (by omega),
        hv m hm, hv r hr']
    have em := hr m hm
    rw [et, hr r hr'] at em
    exact em.symm
  have hh : S.card ≤ (Finset.range (B + 1)).card :=
    Finset.card_le_card_of_injOn (fun m ↦ a (j m))
      (fun m hm ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (small m hm))) distinct
  simpa only [Finset.card_range] using hh

open Classical in
lemma left_run (P : ℕ → Prop)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k * ((Finset.Icc 1 n).filter P).card ≤ n)
    (hu : ∀ N, ∃ m, N < m ∧ P m) (k : ℕ) :
    ∃ m : ℕ, k < m ∧ P m ∧ ∀ j : ℕ, m - k ≤ j → j < m → ¬ P j := by
  by_contra hn
  let S (m : ℕ) := (Finset.Icc 1 m).filter P
  have lower (m : ℕ) (hm : P m) : m ≤ (k + 1) * (S m).card := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hzero : m = 0
      · subst m
        exact Nat.zero_le _
      have hmem : m ∈ S m :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hm⟩
      by_cases hkm : k < m
      · have prev : ∃ j : ℕ, m - k ≤ j ∧ j < m ∧ P j := by
          by_contra hprev
          exact hn ⟨m, hkm, hm, fun j hj hjm hp ↦ hprev ⟨j, hj, hjm, hp⟩⟩
        obtain ⟨j, hj, hjm, hp⟩ := prev
        have hcard : (S j).card < (S m).card := by
          apply Finset.card_lt_card
          constructor
          · intro i hi
            obtain ⟨hij, hpi⟩ := Finset.mem_filter.mp hi
            obtain ⟨hil, hiu⟩ := Finset.mem_Icc.mp hij
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hil, by omega⟩, hpi⟩
          · intro hsub
            have := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hsub hmem)).1).2
            omega
        have hjle := ih j hjm hp
        have hmul := Nat.mul_le_mul_left (k + 1) (Nat.succ_le_of_lt hcard)
        rw [Nat.mul_succ] at hmul
        omega
      · have hpos : 1 ≤ (S m).card := Finset.card_pos.mpr ⟨m, hmem⟩
        have hmul := Nat.mul_le_mul_left (k + 1) hpos
        rw [Nat.mul_one] at hmul
        omega
  obtain ⟨N, hN⟩ := h (k + 2)
  obtain ⟨m, hm, hp⟩ := hu N
  have hlow := lower m hp
  have hhigh : (k + 2) * (S m).card ≤ m := hN m hm.le
  rw [show k + 2 = (k + 1) + 1 by rfl, Nat.add_mul, Nat.one_mul] at hhigh
  have hpos : 0 < (S m).card := Finset.card_pos.mpr
    ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hp⟩⟩
  omega

open Classical in
lemma dyadic_sparse (P : ℕ → Prop)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k * ((Finset.Icc (n / 2 + 1) n).filter P).card ≤ n) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k * ((Finset.Icc 1 n).filter P).card ≤ n := by
  intro k
  obtain ⟨N, hN⟩ := h (4 * k)
  let S (n : ℕ) := (Finset.Icc 1 n).filter P
  have bound (n : ℕ) : 2 * k * (S n).card ≤ n + 2 * k * N := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      by_cases hn : n ≤ N
      · have hcard : (S n).card ≤ N := calc
          (S n).card ≤ (Finset.Icc 1 n).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          _ = n := by simp [Nat.card_Icc]
          _ ≤ N := hn
        exact (Nat.mul_le_mul_left (2 * k) hcard).trans (Nat.le_add_left _ _)
      let T := (Finset.Icc (n / 2 + 1) n).filter P
      have hsub : S n ⊆ S (n / 2) ∪ T := by
        intro i hi
        obtain ⟨hi', hp⟩ := Finset.mem_filter.mp hi
        obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hi'
        apply Finset.mem_union.mpr
        by_cases hb : i ≤ n / 2
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl, hb⟩, hp⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hu⟩, hp⟩)
      have hcard : (S n).card ≤ (S (n / 2)).card + T.card :=
        (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hmul := Nat.mul_le_mul_left (2 * k) hcard
      rw [Nat.mul_add] at hmul
      have hlo := ih (n / 2) (by omega)
      have hhi : 4 * k * T.card ≤ n := hN n (by omega)
      rw [show 4 * k = 2 * (2 * k) by omega, Nat.mul_assoc] at hhi
      omega
  refine ⟨2 * k * N, fun n hn ↦ ?_⟩
  change k * (S n).card ≤ n
  have hb := bound n
  rw [Nat.mul_assoc 2 k (S n).card] at hb
  omega

private lemma esc_zero {n x : ℕ} (h : n < x) : (pre n).count x = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hle := (bounds (n+1) (by omega)).2
    rw [rank_step, ih (by omega), if_neg (by omega)]

-- An even position and its odd successor can both equal y only when the
-- even position is the y-th occurrence of y. This happens at most once.
private lemma esc_half (n y : ℕ) : 2 * (pre n).count y ≤ n + 4 := by
  have aux (t : ℕ) : 2 * (pre t).count y ≤ t + (if t % 2 = 0 then 2 else 1) +
      (if y ≤ (pre t).count y then 2 else 0) := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      rcases t with _ | t
      · simp [pre]
      by_cases he : (t + 1) % 2 = 0
      · have hr := ih t (by omega)
        rw [if_neg (by omega : t % 2 ≠ 0)] at hr
        rw [rank_step, if_pos he]
        split_ifs at hr ⊢ <;> omega
      rcases t with _ | t
      · have hz := List.count_le_length (l := pre (0+1)) (a := y)
        rw [prefix_size] at hz
        split_ifs <;> omega
      have hr := ih t (by omega)
      rw [if_neg (by omega : t % 2 ≠ 0)] at hr
      rw [rank_step, if_neg he]
      by_cases hit : a (t + 1) = y
      · rw [odd_rank (by omega) (by omega), hit, rank_step, if_pos hit]
        split_ifs at hr ⊢ <;> omega
      · rw [rank_step, if_neg hit]
        split_ifs at hr ⊢ <;> omega
  have hr := aux n
  split_ifs at hr <;> omega

private lemma esc_step (x n t : ℕ) (ht : t < n) :
    (∑ y ∈ Finset.range (n+1),
        ((pre ((pre (t+1)).count y)).count x + if x ≤ (pre (t+1)).count y then 1 else 0)) =
      (∑ y ∈ Finset.range (n+1),
        ((pre ((pre t).count y)).count x + if x ≤ (pre t).count y then 1 else 0)) +
      ((if a ((pre (t+1)).count (a (t+1))) = x then 1 else 0) +
       (if (pre (t+1)).count (a (t+1)) = x then 1 else 0)) := by
  let r := (pre (t+1)).count (a (t+1))
  let b := (if a r = x then 1 else 0) + (if r = x then 1 else 0)
  have hm : a (t+1) ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (by have := (bounds (t+1) (by omega)).2; omega)
  have each (y : ℕ) :
      ((pre ((pre (t+1)).count y)).count x + if x ≤ (pre (t+1)).count y then 1 else 0) =
      ((pre ((pre t).count y)).count x + if x ≤ (pre t).count y then 1 else 0) +
        if a (t+1) = y then b else 0 := by
    by_cases h : a (t+1) = y
    · subst y
      simp only [b, r, rank_step t, if_true]
      rw [rank_step]
      split_ifs <;> omega
    · simp only [rank_step, if_neg h, Nat.add_zero]
  change (∑ y ∈ Finset.range (n+1),
        ((pre ((pre (t+1)).count y)).count x + if x ≤ (pre (t+1)).count y then 1 else 0)) =
      (∑ y ∈ Finset.range (n+1),
        ((pre ((pre t).count y)).count x + if x ≤ (pre t).count y then 1 else 0)) + b
  simp only [each, Finset.sum_add_distrib]
  simp [hm]

-- The rank r at an even position produces r and then a(r).
-- Each such rank is used only once per label.
private lemma esc_cover (x n : ℕ) (hx : 2 < x) :
    (pre n).count x ≤ (∑ y ∈ Finset.range (n+1),
        ((pre ((pre n).count y)).count x + if x ≤ (pre n).count y then 1 else 0)) := by
  have aux (t : ℕ) (ht : t ≤ n) : (pre t).count x ≤ (∑ y ∈ Finset.range (n+1),
        ((pre ((pre (t-1)).count y)).count x + if x ≤ (pre (t-1)).count y then 1 else 0)) := by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases small : t ≤ 2
      · rw [esc_zero (by omega)]
        exact Nat.zero_le _
      by_cases ho : t % 2 = 1
      · obtain ⟨j,rfl⟩ : ∃ j, t = j+1+1 := ⟨t-2, by omega⟩
        have hprev := ih (j+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hprev
        rw [Nat.add_sub_cancel, esc_step x n j (by omega), rank_step,
          odd_rank (by omega) ho]
        omega
      · obtain ⟨j,rfl⟩ : ∃ j, t = j+1+1+1 := ⟨t-3, by omega⟩
        have hprev := ih (j+1) (by omega) (by omega)
        rw [Nat.add_sub_cancel] at hprev
        rw [Nat.add_sub_cancel, esc_step x n (j+1) (by omega), esc_step x n j (by omega),
          rank_step (j+1+1) x, rank_step (j+1) x,
          read_even (index := j+1+1) (by omega) (by omega),
          odd_rank (index := j+1) (by omega) (by omega)]
        omega
  cases n with
  | zero => exact aux 0 le_rfl
  | succ n =>
    have hprev := aux (n+1) le_rfl
    rw [Nat.add_sub_cancel] at hprev
    rw [esc_step x (n+1) n (by omega)]
    omega

private lemma esc_sum (n : ℕ) :
    (∑ y ∈ Finset.range (n+1), (pre n).count y) = n := by
  suffices ∀ t ≤ n, (∑ y ∈ Finset.range (n+1), (pre t).count y) = t from this n le_rfl
  intro t ht
  induction t with
  | zero => simp [pre]
  | succ t ih =>
    have hm : a (t+1) ∈ Finset.range (n+1) :=
      Finset.mem_range.mpr (by have := (bounds (t+1) (by omega)).2; omega)
    simp only [rank_step, Finset.sum_add_distrib, ih (by omega)]
    simp [hm]

-- Keep three units of slack so that the extra rank in each summand can be
-- absorbed after summing over all the predecessor labels.
lemma visit_bound (q x : ℕ) (hx : 3*q + 12 ≤ x) (n : ℕ) (hn : x ≤ n) :
    q * ((pre n).count x + 3) ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have each (y : ℕ) :
        n * q * ((pre ((pre n).count y)).count x + if x ≤ (pre n).count y then 1 else 0) +
          3 * q * ((pre n).count y) ≤
          n * ((pre n).count y) := by
      let d := (pre n).count y
      have hd : 2*d ≤ n + 4 := esc_half n y
      change n * q * ((pre d).count x + if x ≤ d then 1 else 0) + 3 * q * d ≤ n * d
      by_cases he : x ≤ d
      · have hrec := ih d (by omega) he
        rw [if_pos he]
        have hsmall : 3*d ≤ 2*n := by omega
        nlinarith only [Nat.mul_le_mul_left n hrec, Nat.mul_le_mul_left q hsmall]
      · rw [if_neg he, esc_zero (by omega)]
        simpa using Nat.mul_le_mul_right d (show 3*q ≤ n by omega)
    have hsum := Finset.sum_le_sum (s := Finset.range (n+1)) (fun y _ => each y)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      esc_sum] at hsum
    have cover := Nat.mul_le_mul_left (n*q) (esc_cover x n (by omega))

    apply Nat.le_of_mul_le_mul_left _ (show 0 < n by omega)
    nlinarith only [cover, hsum]

private lemma esc_small (h : ¬ H1) (m : ℕ) :
    ∃ B, ∀ n x : ℕ, 0 < x → x ≤ m → (pre n).count x ≤ B := by
  induction m with
  | zero => exact ⟨0, by intros; omega⟩
  | succ m ih =>
    obtain ⟨B,hB⟩ := ih
    have hf : Set.Finite {i : ℕ | a i = m + 1} := by
      by_contra hinf
      exact h ⟨m+1, by omega, hinf⟩
    obtain ⟨b,hb⟩ := Finset.exists_nat_subset_range hf.toFinset
    refine ⟨max B b, ?_⟩
    intro n x hp hx
    by_cases he : x ≤ m
    · exact (hB n x hp he).trans (le_max_left _ _)
    have ex : x = m+1 := by omega
    subst x
    apply le_trans _ (le_max_right B b)
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      by_cases hit : a (n+1) = m+1
      · have hlt : n+1 < b := Finset.mem_range.mp (hb (hf.mem_toFinset.mpr hit))
        have hl := List.count_le_length (l := pre (n+1)) (a := m+1)
        rw [prefix_size] at hl
        omega
      · rw [rank_step, if_neg hit]
        exact ih

lemma escape_sublinear (h : ¬ H1) (k : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ j : ℕ, j ≤ n → k * a j ≤ n := by
  obtain ⟨B,hB⟩ := esc_small h (3*k + 12)
  refine ⟨k * (B+1), ?_⟩
  intro n hn j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases j with _ | j
    · rw [show a 0 = 0 by rfl, Nat.mul_zero]
      omega
    rcases Nat.eq_zero_or_pos j with rfl | hjp
    · rw [show a 1 = 1 by rfl]
      exact (Nat.mul_le_mul_left k (by omega : 1 ≤ B+1)).trans hn
    obtain ⟨ha,hj'⟩ := bounds j hjp
    by_cases he : (j+1) % 2 = 0
    · rw [read_even hjp he]
      exact ih (a j) (by omega) (by omega)
    rw [odd_rank hjp (by omega)]
    by_cases small : a j ≤ 3*k+12
    · exact (Nat.mul_le_mul_left k ((hB j (a j) ha small).trans (by omega : B ≤ B+1))).trans hn
    have hlarge := visit_bound k (a j) (by omega) j (by omega)
    exact (Nat.mul_le_mul_left k (Nat.le_add_right _ 3)).trans (hlarge.trans (by omega))

open Classical in
/-- Under finite fibres the ranks still unseen at the doubling cutoff
have natural density zero. On each dyadic interval we can use just one
record prefix to control all those ranks at once. -/
lemma late_sparse (h : ¬ H1) :
  let P := fun m : ℕ ↦ ∃ t : ℕ, (pre t).count (a t) = 2 * m ∧
    (∀ i < t, ∀ x : ℕ, (pre i).count x < 2 * m) ∧ ∀ j ≤ t + 1, a j ≠ m
  ∀ q : ℕ, ∃ N : ℕ, ∀ n ≥ N, q * ((Finset.Icc 1 n).filter P).card ≤ n := by
  classical
  let P := fun m : ℕ ↦ ∃ t : ℕ, (pre t).count (a t) = 2 * m ∧
    (∀ i < t, ∀ x : ℕ, (pre i).count x < 2 * m) ∧ ∀ j ≤ t + 1, a j ≠ m

  apply dyadic_sparse P
  intro q
  obtain ⟨N, hN⟩ := escape_sublinear h (2 * q)
  refine ⟨N + 2 * q + 1, ?_⟩
  intro n hn
  obtain ⟨t, _, hc, ht⟩ := first_record (by omega : 0 < n)
  let B := (Finset.range (n + 1)).sup a
  have hb (j : ℕ) (hj : j ≤ n) : a j ≤ B :=
    Finset.le_sup (f := a) (Finset.mem_range.mpr (by omega : j < n + 1))
  have small : 2 * q * B ≤ n := by
    obtain ⟨j, hj, hj'⟩ := Finset.exists_mem_eq_sup (Finset.range (n + 1))
      (show (Finset.range (n + 1)).Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩) a
    change 2 * q * (Finset.range (n + 1)).sup a ≤ n
    rw [hj']
    exact hN n (by omega) j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have sub : ((Finset.Icc (n / 2 + 1) n).filter P).card ≤ B + 1 := by
    apply missing_slots (by omega : 0 < n) hc ht hb
    intro m hm
    obtain ⟨hI, s, hs, _, hmiss⟩ := Finset.mem_filter.mp hm
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hI
    have ts : t ≤ s := by
      by_contra! hst
      have := ht s hst (a s)
      omega
    exact ⟨by omega, hu, fun i hi ↦ hmiss i (by omega)⟩
  have bound := Nat.mul_le_mul_left q sub
  rw [Nat.mul_succ] at bound
  rw [Nat.mul_assoc] at small
  change q * ((Finset.Icc (n / 2 + 1) n).filter P).card ≤ n
  omega

/-- An odd rank output after the initial term is at least two, because
the preceding even lookup repeats a value present strictly earlier. -/
lemma rank_not_one {i : ℕ} (hi : 1 < i) (ho : i % 2 = 1) : a i ≠ 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 + 1 := ⟨i - 2, by omega⟩
  have hj : 0 < j := by omega
  have hprev : 0 < (pre j).count (a (j + 1)) := by
    rw [read_even hj (by omega)]
    obtain ⟨hl, hh⟩ := bounds j hj
    exact List.count_pos_iff.mpr (prefix_member hl (by omega))
  rw [odd_rank (by omega) ho, rank_step, if_pos rfl]
  omega

lemma full_if_recurrent (h : H1) (m : ℕ) (hm : 0 < m) : ∃ i, a i = m := by
  have h1 : Set.Infinite {i : ℕ | a i = 1} := by
    obtain ⟨x, hx, hr⟩ := h
    induction x using Nat.strong_induction_on with
    | _ x ih =>
      by_cases he : x = 1
      · rwa [he] at hr
      obtain ⟨hl, hu⟩ := bounds x hx
      exact ih (a x) (by omega) hl (recurrence_descends (by omega) hr)
  by_cases hsmall : m = 1
  · exact ⟨1, hsmall.symm⟩
  obtain ⟨i, ha, hr⟩ := rank_hit h1 hm
  have hi : 1 < i := by
    have := List.count_le_length (l := pre i) (a := 1)
    rw [prefix_size] at this
    omega
  have he : i % 2 = 0 := by
    by_contra he
    exact rank_not_one hi (by omega) ha
  exact ⟨i + 1, by rw [odd_rank (by omega) (by omega), ha, hr]⟩

open Classical in
/-- Unconditional density one of the range. For every integer q, at
most n/q positive integers up to n are missing for all large n. -/
theorem range_density_one (q : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N,
      q * ((Finset.Icc 1 n).filter (fun m ↦ ∀ i, a i ≠ m)).card ≤ n := by
  by_cases h : H1
  · refine ⟨0, fun n _ ↦ ?_⟩
    have he : ((Finset.Icc 1 n).filter (fun m ↦ ∀ i, a i ≠ m)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro m hm
      obtain ⟨hi, hmiss⟩ := Finset.mem_filter.mp hm
      obtain ⟨j, hj⟩ := full_if_recurrent h m (Finset.mem_Icc.mp hi).1
      exact hmiss j hj
    simp [he]
  obtain ⟨N, hN⟩ := late_sparse h q
  refine ⟨N, fun n hn ↦ le_trans (Nat.mul_le_mul_left q (Finset.card_le_card ?_)) (hN n hn)⟩
  intro m hm
  obtain ⟨hi, miss⟩ := Finset.mem_filter.mp hm
  have hp := (Finset.mem_Icc.mp hi).1
  obtain ⟨t, _, he, hl⟩ := first_record (by omega : 0 < 2 * m)
  exact Finset.mem_filter.mpr ⟨hi, t, he, hl, fun i _ ↦ miss i⟩

/-- A rank is late if it is still unseen one step after the first count
of twice that rank. If all fibres are finite, late ranks are unbounded,
but their density is zero. In fact we can find a late rank immediately
after an arbitrarily long run of ranks already seen by their cutoffs. -/
lemma late_after_run (h : ¬ H1) (k : ℕ) :
  let P := fun m : ℕ ↦ ∃ t : ℕ, (pre t).count (a t) = 2 * m ∧
    (∀ i < t, ∀ x : ℕ, (pre i).count x < 2 * m) ∧ ∀ j ≤ t + 1, a j ≠ m
  ∃ m : ℕ, k < m ∧ P m ∧ ∀ j : ℕ, m - k ≤ j → j < m → ¬ P j := by
  classical
  let P := fun m : ℕ ↦ ∃ t : ℕ, (pre t).count (a t) = 2 * m ∧
    (∀ i < t, ∀ x : ℕ, (pre i).count x < 2 * m) ∧ ∀ j ≤ t + 1, a j ≠ m
  have large (N : ℕ) : ∃ m, N < m ∧ P m := by
    obtain ⟨m, hm, hmiss⟩ := missing_unbounded h N
    obtain ⟨t, _, he, hl⟩ := first_record (by omega : 0 < 2 * m)
    exact ⟨m, hm, t, he, hl, fun i _ ↦ hmiss i⟩
  exact left_run P (late_sparse h) large k

/-- At the first count of 2m, another label has already reached m.
It suffices to check this after a fixed length of consecutive hits. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ m t : ℕ, k < m → (pre t).count (a t) = 2 * m →
    (∀ i < t, ∀ x : ℕ, (pre i).count x < 2 * m) →
    (∀ j : ℕ, m - k ≤ j → j < m → ∃ i ≤ t + 1, a i = j) →
    ∃ x : ℕ, x ≠ a t ∧ m ≤ (pre t).count x

/-- At most one odd position has registered an m-th occurrence by the
same cutoff. The run length may be chosen independently here. -/
def H2 : Prop :=
  ∃ k : ℕ, ∀ m t : ℕ, k < m → (pre t).count (a t) = 2 * m →
    (∀ i < t, ∀ x : ℕ, (pre i).count x < 2 * m) →
    (∀ j : ℕ, m - k ≤ j → j < m → ∃ i ≤ t + 1, a i = j) →
    ∀ i j : ℕ, i ≤ t → j ≤ t → i % 2 = 1 → j % 2 = 1 →
      (pre i).count (a i) = m → (pre j).count (a j) = m → i = j

theorem main : H1 → H2 → OMA.R_oeis_a364969_R1_H2_R1.H1 := by
  rintro ⟨k₁, h₁⟩ ⟨k₂, h₂⟩
  by_contra h
  let k := max k₁ k₂
  have hk₁ : k₁ ≤ k := le_max_left _ _
  have hk₂ : k₂ ≤ k := le_max_right _ _
  obtain ⟨m, hm, ⟨t, hrec, ht, hmiss⟩, hprev⟩ := late_after_run h k
  have seen (j : ℕ) (hl : m - k ≤ j) (hu : j < m) : ∃ i ≤ t + 1, a i = j := by
    obtain ⟨s, _, hs, hs'⟩ := first_record (by omega : 0 < 2 * j)
    have hst : s ≤ t := by
      by_contra! hts
      have := hs' t hts (a t)
      omega
    by_contra hn
    apply hprev j hl hu
    exact ⟨s, hs, hs', fun i hi e ↦ hn ⟨i, by omega, e⟩⟩
  obtain ⟨x, hx, hc⟩ := h₁ m t (by omega) hrec ht
    (fun j hl hu ↦ seen j (by omega) hu)
  have unique := h₂ m t (by omega) hrec ht
    (fun j hl hu ↦ seen j (by omega) hu)
  have odd_visit (v : ℕ) (hv : m ≤ (pre t).count v) :
      ∃ i : ℕ, i ≤ t ∧ i % 2 = 1 ∧ a i = v ∧ (pre i).count (a i) = m := by
    obtain ⟨i, hi, hit, ha, hr⟩ := reach_rank (by omega) hv
    refine ⟨i, hit, ?_, ha, by rwa [ha]⟩
    by_contra he
    apply hmiss (i+1) (by omega)
    rw [odd_rank hi (by omega), ha, hr]
  obtain ⟨i, hi, io, ia, ir⟩ := odd_visit x hc
  obtain ⟨j, hj, jo, ja, jr⟩ := odd_visit (a t) (by omega)
  have hij := unique i j hi hj io jo ir jr
  exact hx (ia.symm.trans ((congrArg a hij).trans ja))

end OMA.R_oeis_a364969_R1_H2_R1_H1_R1
