import OMAStatements.S_oeis_a377027

/-!
# OEIS A377027 via counts in the interval (M, 2M]

The difference between the number of one-valued positions in this interval and the
number of its labels already represented in the prefix gives a lower bound on resets.
An unbounded difference therefore implies both conjectures.

The finite balance identity was proposed by @jeffonelson in note #1501440.
The prefix-count and recurrence lemmas below are from the first reduction by @vick33.
Credit: @teamwong111
-/

namespace OMA.R_oeis_a377027_R2
open S_oeis_a377027

theorem count_le (a : ℕ → ℕ) (N v : ℕ) : count a N v ≤ N := by
  calc
    count a N v ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp [Nat.card_Icc]

theorem count_pos {a : ℕ → ℕ} {n : ℕ} (hn : 1 ≤ n) : 0 < count a n (a n) := by
  apply Finset.card_pos.mpr
  use n
  simp [hn]

theorem count_zero (a : ℕ → ℕ) (v : ℕ) : count a 0 v = 0 := by
  simp [count]

theorem count_mono {a : ℕ → ℕ} {N M v : ℕ} (h : N ≤ M) :
    count a N v ≤ count a M v := by
  apply Finset.card_le_card
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
  exact ⟨⟨hi.1.1, hi.1.2.trans h⟩, hi.2⟩

theorem count_succ (a : ℕ → ℕ) (N v : ℕ) :
    count a (N + 1) v = count a N v + if a (N + 1) = v then 1 else 0 := by
  have hn : N + 1 ∉ (Finset.Icc 1 N : Finset ℕ) := by simp
  have hI : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  by_cases hv : a (N + 1) = v
  · have hf : N + 1 ∉ (Finset.Icc 1 N).filter (fun i => a i = v) :=
      fun h => hn (Finset.mem_filter.mp h).1
    simp [count, hI, hv, hf, Finset.filter_insert]
  · simp [count, hI, hv, Finset.filter_insert]

private theorem guarded_term_bounds {a : ℕ → ℕ} (hone : a 1 = 1)
    (step : ∀ n : ℕ, 2 ≤ n →
      let j := n - 1
      let v := a j
      let c := count a j v
      (c = 1 → v < n → a n = a v) ∧
      (2 ≤ c → c * v < n → a n = c * v) ∧
      (2 ≤ c → n ≤ c * v → a n = 1)) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h1 : n = 1
    · subst n
      simp [hone]
    have hn2 : 2 ≤ n := by omega
    let j := n - 1
    let v := a j
    let c := count a j v
    have hj : 1 ≤ j := by dsimp [j]; omega
    have hjn : j < n := by dsimp [j]; omega
    have hv := ih j hjn hj
    have hc : 0 < c := count_pos hj
    obtain ⟨hnovel, hproduct, hreset⟩ := step n hn2
    change (c = 1 → v < n → a n = a v) at hnovel
    change (2 ≤ c → c * v < n → a n = c * v) at hproduct
    change (2 ≤ c → n ≤ c * v → a n = 1) at hreset
    by_cases hcn : c = 1
    · have hvidx : v < n := hv.2.1.trans_lt hjn
      have h := ih v hvidx hv.1
      rw [hnovel hcn hvidx]
      exact ⟨h.1, h.2.1.trans hvidx.le, fun _ => h.2.1.trans_lt hvidx⟩
    have hc2 : 2 ≤ c := by omega
    by_cases hprod : c * v < n
    · rw [hproduct hc2 hprod]
      exact ⟨Nat.mul_pos hc hv.1, hprod.le, fun _ => hprod⟩
    rw [hreset hc2 (le_of_not_gt hprod)]
    omega

theorem term_bounds {a : ℕ → ℕ} (ha : IsA377027 a) (n : ℕ) :
    1 ≤ n → 0 < a n ∧ (a n ≤ n) ∧ (2 ≤ n → a n < n) :=
  guarded_term_bounds ha.1
    (fun m hm => ⟨fun hc _ => (ha.2 m hm).1 hc, (ha.2 m hm).2⟩) n

theorem count_first {a : ℕ → ℕ} {n v : ℕ}
    (hn : n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}) (hfirst : ∀ i < n, i ∉ {n : ℕ | 1 ≤ n ∧ a n = v}) : count a n v = 1 := by
  unfold count
  rw [show (Finset.Icc 1 n).filter (fun i => a i = v) = {n} by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hi, hin⟩, hiv⟩
      exact eq_of_le_of_not_lt hin (fun h => hfirst i h ⟨hi, hiv⟩)
    · rintro rfl
      exact ⟨⟨hn.1, le_rfl⟩, hn.2⟩]
  simp

/-- At the first occurrence of index j, the next term copies the value at j. -/
theorem later_copy {a : ℕ → ℕ} (ha : IsA377027 a) {j : ℕ}
    (represented : ({n : ℕ | 1 ≤ n ∧ a n = j}).Nonempty) :
    ∃ k, j < k ∧ a k = a j := by
  classical
  let i := Nat.find represented
  have hi : i ∈ {n : ℕ | 1 ≤ n ∧ a n = j} := Nat.find_spec represented
  have hfirst : ∀ t < i, t ∉ {n : ℕ | 1 ≤ n ∧ a n = j} := fun t ht => Nat.find_min represented ht
  have hji : j ≤ i := hi.2 ▸ (term_bounds ha i hi.1).2.1
  have hnovel := (ha.2 (i + 1) (by have := hi.1; omega)).1
  rw [Nat.add_sub_cancel, hi.2] at hnovel
  exact ⟨i + 1, by omega, hnovel (count_first hi hfirst)⟩

/-- Coverage of the positive integers implies recurrence of every value. -/
theorem recurrent_of_surjective {a : ℕ → ℕ} (ha : IsA377027 a)
    (hs : ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Nonempty) :
    ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Infinite := by
  intro m hm
  obtain ⟨start, hstart⟩ := hs m hm
  have later : ∀ j ∈ {n : ℕ | 1 ≤ n ∧ a n = m}, ∃ k ∈ {n : ℕ | 1 ≤ n ∧ a n = m}, j < k := by
    intro j hj
    obtain ⟨k, hjk, hcopy⟩ := later_copy ha (hs j hj.1)
    exact ⟨k, ⟨by have := hj.1; omega, hcopy.trans hj.2⟩, hjk⟩
  apply Set.infinite_of_forall_exists_gt
  intro n
  induction n with
  | zero => exact ⟨start, hstart, hstart.1⟩
  | succ n ih =>
    obtain ⟨j, hj, hnj⟩ := ih
    obtain ⟨k, hk, hjk⟩ := later j hj
    exact ⟨k, hk, by omega⟩

theorem count_unbounded {a : ℕ → ℕ} {v : ℕ} (hinf : ({n : ℕ | 1 ≤ n ∧ a n = v}).Infinite) (m : ℕ) :
    ∃ n, m ≤ count a n v := by
  induction m with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj, hij⟩ := hinf.exists_gt i
    refine ⟨j, ?_⟩
    have hmono : m ≤ count a (j - 1) v := hi.trans (count_mono (by omega))
    have hj1 : j - 1 + 1 = j := by have := hj.1; omega
    have hstep := count_succ a (j - 1) v
    rw [hj1, if_pos hj.2] at hstep
    omega

theorem count_reaches {a : ℕ → ℕ} {v m : ℕ} (hm : 1 ≤ m)
    (h : ∃ N, m ≤ count a N v) : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}, count a n v = m := by
  let n := Nat.find h
  have hcount : m ≤ count a n v := Nat.find_spec h
  have hn : 1 ≤ n := by
    by_contra! hzero
    have he : n = 0 := by omega
    rw [he, count_zero] at hcount
    omega
  have hprev : count a (n - 1) v < m :=
    Nat.lt_of_not_ge (Nat.find_min h (show n - 1 < n by omega))
  have hstep := count_succ a (n - 1) v
  rw [show n - 1 + 1 = n by omega] at hstep
  split at hstep
  · rename_i hnv
    exact ⟨n, ⟨hn, hnv⟩, by omega⟩
  · omega

/-- The m-th occurrence of one produces m, for m ≥ 2. -/
theorem nth_occurrence {a : ℕ → ℕ} {v : ℕ} (hinf : ({n : ℕ | 1 ≤ n ∧ a n = v}).Infinite)
    {m : ℕ} (hm : 1 ≤ m) : ∃ n ∈ {n : ℕ | 1 ≤ n ∧ a n = v}, count a n v = m :=
  count_reaches hm (count_unbounded hinf m)

theorem surjective_of_one_recurrent {a : ℕ → ℕ} (ha : IsA377027 a)
    (hones : ({n : ℕ | 1 ≤ n ∧ a n = 1}).Infinite) : ∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Nonempty := by
  intro m hm
  by_cases h1 : m = 1
  · subst m
    exact ⟨1, le_rfl, ha.1⟩
  obtain ⟨n, hn, hcount⟩ := nth_occurrence hones hm
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  have hprod := (ha.2 (n + 1) (by have := hn.1; omega)).2.1
  rw [Nat.add_sub_cancel, hn.2, hcount, mul_one] at hprod
  have hle : m ≤ n := hcount ▸ count_le a n 1
  exact hprod (by omega) (by omega)

theorem recurrent_iff_one_recurrent {a : ℕ → ℕ} (ha : IsA377027 a) :
    (∀ m, 1 ≤ m → ({n : ℕ | 1 ≤ n ∧ a n = m}).Infinite) ↔ ({n : ℕ | 1 ≤ n ∧ a n = 1}).Infinite :=
  ⟨fun h => h 1 le_rfl, fun h => recurrent_of_surjective ha (surjective_of_one_recurrent ha h)⟩

-- uses note #1583911
/-- An earlier equal value precludes a first visit. -/
theorem two_visits {a : ℕ → ℕ} {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (he : a i = a j) :
    2 ≤ count a j (a j) := by
  have hs : ({i, j} : Finset ℕ) ⊆
      (Finset.Icc 1 j).filter (fun t => a t = a j) := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi, hij.le⟩, he⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, rfl⟩
  simpa [count, hij.ne] using Finset.card_le_card hs

/-- An exact count of reset outputs in terms of unrepresented one-positions. -/
theorem unseen_ones_balance {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun j => a j = 1 ∧ count a N j = 0)).card +
      (if a (N + 1) = 1 then 1 else 0) =
      ((Finset.Icc 2 (N + 1)).filter (fun n => 2 ≤ count a (n - 1) (a (n - 1)) ∧
        n ≤ count a (n - 1) (a (n - 1)) * a (n - 1))).card + 1 := by
  classical
  let ones := (Finset.Icc 1 N).filter (fun j => a j = 1)
  let active := (Finset.Icc 1 (N + 1)).filter (fun j => a j = 1)
  let resets := (Finset.Icc 2 (N + 1)).filter (fun n => 2 ≤ count a (n - 1) (a (n - 1)) ∧
    n ≤ count a (n - 1) (a (n - 1)) * a (n - 1))
  let copies := active \ insert 1 resets
  let seen := ones.filter (fun j => ¬ count a N j = 0)
  have copy_info {n : ℕ} (hn : n ∈ copies) :
      2 ≤ n ∧ n ≤ N + 1 ∧ count a (n - 1) (a (n - 1)) = 1 ∧ a (a (n - 1)) = 1 := by
    obtain ⟨hon, hout⟩ := Finset.mem_sdiff.mp hn
    obtain ⟨hI, haone⟩ := Finset.mem_filter.mp hon
    obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.mp hI
    have hn' : n ≠ 1 := fun he => hout (Finset.mem_insert.mpr (Or.inl he))
    have hn2 : 2 ≤ n := by omega
    have hnr : n ∉ resets := fun h => hout (Finset.mem_insert_of_mem h)
    have hp : 1 ≤ n - 1 := by omega
    have hc := @count_pos a (n - 1) hp
    have hv := (term_bounds ha (n - 1) hp).1
    have hnov : count a (n - 1) (a (n - 1)) = 1 := by
      by_contra h
      have hc2 : 2 ≤ count a (n - 1) (a (n - 1)) := by omega
      have hlt : count a (n - 1) (a (n - 1)) * a (n - 1) < n := by
        by_contra! hge
        exact hnr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hnN⟩, hc2, hge⟩)
      have hprod := (ha.2 n hn2).2.1 hc2 hlt
      have hm := Nat.mul_le_mul_right (a (n - 1)) hc2
      omega
    exact ⟨hn2, hnN, hnov, ((ha.2 n hn2).1 hnov).symm.trans haone⟩
  have map_count : copies.card = seen.card := by
    apply Finset.card_nbij (fun n => a (n - 1))
    · intro n hn
      obtain ⟨hn2, hnN, _, hone⟩ := copy_info hn
      have hp : 1 ≤ n - 1 := by omega
      obtain ⟨hv, hvn, _⟩ := term_bounds ha (n - 1) hp
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv, hvn.trans (by omega)⟩, hone⟩, ?_⟩
      exact Nat.ne_of_gt (Finset.card_pos.mpr ⟨n - 1,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp, by omega⟩, rfl⟩⟩)
    · intro i hi j hj he
      obtain ⟨hi2, _, hci, _⟩ := copy_info hi
      obtain ⟨hj2, _, hcj, _⟩ := copy_info hj
      rcases lt_trichotomy i j with hij | h | hji
      · have htwo := two_visits (a := a) (i := i - 1) (j := j - 1) (by omega) (by omega) he
        omega
      · exact h
      · have htwo := two_visits (a := a) (i := j - 1) (j := i - 1) (by omega) (by omega) he.symm
        omega
    · intro j hj
      obtain ⟨hmem, hpositive⟩ := Finset.mem_filter.mp hj
      obtain ⟨_, hone⟩ := Finset.mem_filter.mp hmem
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hpositive)
      obtain ⟨hIt, htval⟩ := Finset.mem_filter.mp ht
      have hex : ∃ i : ℕ, 1 ≤ i ∧ a i = j := ⟨t, (Finset.mem_Icc.mp hIt).1, htval⟩
      let i := Nat.find hex
      obtain ⟨hi1, hival⟩ := Nat.find_spec hex
      change 1 ≤ i at hi1
      change a i = j at hival
      have hiN : i ≤ N := (Nat.find_min' hex ⟨(Finset.mem_Icc.mp hIt).1, htval⟩).trans
        (Finset.mem_Icc.mp hIt).2
      have hci : count a i j = 1 :=
        count_first (a := a) ⟨hi1, hival⟩ (fun k hk h => Nat.find_min hex hk h)
      have hanext := (ha.2 (i + 1) (by omega)).1
      have hnov : count a (i + 1 - 1) (a (i + 1 - 1)) = 1 := by simpa [hival] using hci
      have hnext : a (i + 1) = 1 := by simpa [hival, hone] using hanext hnov
      refine ⟨i + 1, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hnext⟩, ?_⟩, by simpa using hival⟩
      intro hin
      rcases Finset.mem_insert.mp hin with he | hr
      · omega
      · have hc2 := (Finset.mem_filter.mp hr).2.1
        omega
  have hpart := Finset.card_filter_add_card_filter_not (s := ones) (fun j => count a N j = 0)
  have hsum : ((Finset.Icc 1 N).filter (fun j => a j = 1 ∧ count a N j = 0)).card +
      seen.card = ones.card := by
    simpa only [ones, seen, Finset.filter_filter] using hpart
  have hsub : insert 1 resets ⊆ active := by
    intro n hn
    rcases Finset.mem_insert.mp hn with rfl | hr
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ha.1⟩
    · obtain ⟨hrI, hc2, hbig⟩ := Finset.mem_filter.mp hr
      obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hrI
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN⟩,
        (ha.2 n hn2).2.2 hc2 hbig⟩
  have htotal : copies.card + (insert 1 resets).card = active.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hins : (insert 1 resets).card = resets.card + 1 := by
    apply Finset.card_insert_of_notMem
    simp [resets]
  have hstep : active.card = ones.card + (if a (N + 1) = 1 then 1 else 0) :=
    count_succ a N 1
  change _ = resets.card + 1
  omega

theorem unseen_ones_bound {a : ℕ → ℕ} (ha : IsA377027 a) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun j => a j = 1 ∧ count a N j = 0)).card ≤
      ((Finset.Icc 2 N).filter (fun n => 2 ≤ count a (n - 1) (a (n - 1)) ∧
        n ≤ count a (n - 1) (a (n - 1)) * a (n - 1))).card + 1 := by
  classical
  let resets (M : ℕ) := (Finset.Icc 2 M).filter (fun n => 2 ≤ count a (n - 1) (a (n - 1)) ∧
    n ≤ count a (n - 1) (a (n - 1)) * a (n - 1))
  have hbal := unseen_ones_balance ha N
  change _ + _ = (resets (N + 1)).card + 1 at hbal
  change _ ≤ (resets N).card + 1
  have hinc {n} (hn : n ∈ resets (N + 1)) : n ∈ resets N ∨ (n = N + 1 ∧ a n = 1) := by
    obtain ⟨hI, hc, hge⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hI
    by_cases hle : n ≤ N
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2, hle⟩, hc, hge⟩)
    · exact Or.inr ⟨by omega, (ha.2 n hn2).2.2 hc hge⟩
  by_cases hv : a (N + 1) = 1
  · have hs : resets (N + 1) ⊆ insert (N + 1) (resets N) := by
      intro n hn
      rcases hinc hn with h | ⟨h, _⟩
      · exact Finset.mem_insert_of_mem h
      · exact Finset.mem_insert.mpr (Or.inl h)
    have hcard := (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)
    rw [if_pos hv] at hbal
    omega
  · have hs : resets (N + 1) ⊆ resets N := by
      intro n hn
      rcases hinc hn with h | ⟨rfl, h⟩
      · exact h
      · contradiction
    have hcard := Finset.card_le_card hs
    rw [if_neg hv] at hbal
    omega

/-- Block ones can only be charged to a label already seen, a reset, or the initial one. -/
theorem block_ones_bound {a : ℕ → ℕ} (ha : IsA377027 a) (M : ℕ) :
    ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card ≤
      ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card +
      ((Finset.Icc 2 (2 * M)).filter (fun n => 2 ≤ count a (n - 1) (a (n - 1)) ∧
        n ≤ count a (n - 1) (a (n - 1)) * a (n - 1))).card + 1 := by
  let block := (Finset.Ioc M (2 * M)).filter (fun j => a j = 1)
  have hseen : (block.filter (fun j => 0 < count a (2 * M) j)).card ≤
      ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hb, hs⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1, hs⟩
  have hmissing : (block.filter (fun j => ¬0 < count a (2 * M) j)).card ≤
      ((Finset.Icc 1 (2 * M)).filter (fun j => a j = 1 ∧ count a (2 * M) j = 0)).card := by
    apply Finset.card_le_card
    intro j hj
    obtain ⟨hb, hs⟩ := Finset.mem_filter.mp hj
    obtain ⟨hm, hval⟩ := Finset.mem_filter.mp hb
    obtain ⟨hlt, hle⟩ := Finset.mem_Ioc.mp hm
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, hval, by omega⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := block)
    (fun j => 0 < count a (2 * M) j)
  have hbound := unseen_ones_bound ha (2 * M)
  change block.card ≤ _
  omega

/-- The numbers of one-valued positions in the blocks (M, 2M] are unbounded. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → ∀ k : ℕ, ∃ M : ℕ,
    k < ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card

/-- The number of distinct labels in (M, 2M] already seen through 2M is at most
a fixed fraction below the number of one-valued positions there, up to an additive constant. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA377027 a → ∃ q C : ℕ, ∀ M : ℕ,
    (q + 1) * ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card ≤
      q * ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card + C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377027.main := by
  classical
  intro h₁ h₂ a ha
  let resets := {n : ℕ | 2 ≤ n ∧ 2 ≤ count a (n - 1) (a (n - 1)) ∧
    n ≤ count a (n - 1) (a (n - 1)) * a (n - 1)}
  have hr : resets.Infinite := by
    intro hfin
    obtain ⟨q, C, hq⟩ := h₂ a ha
    let B := hfin.toFinset.card + 1
    obtain ⟨M, hM⟩ := h₁ a ha (C + (q + 1) * B)
    let ones := ((Finset.Ioc M (2 * M)).filter (fun j => a j = 1)).card
    let labels := ((Finset.Ioc M (2 * M)).filter (fun j => 0 < count a (2 * M) j)).card
    have hp : ((Finset.Icc 2 (2 * M)).filter (fun n => 2 ≤ count a (n - 1) (a (n - 1)) ∧
        n ≤ count a (n - 1) (a (n - 1)) * a (n - 1))).card ≤ hfin.toFinset.card := by
      apply Finset.card_le_card
      intro n hn
      obtain ⟨hI, hc, hm⟩ := Finset.mem_filter.mp hn
      exact hfin.mem_toFinset.mpr ⟨(Finset.mem_Icc.mp hI).1, hc, hm⟩
    have hbr := block_ones_bound ha M
    change ones ≤ labels + _ + 1 at hbr
    have hle : ones ≤ labels + B := by dsimp [B]; omega
    have hs := Nat.mul_le_mul_left (q + 1) hle
    rw [Nat.mul_add, Nat.add_mul q 1 ones, one_mul] at hs
    have hg : (q + 1) * labels ≤ q * ones + C := hq M
    change C + (q + 1) * B < ones at hM
    omega
  have hone : {n : ℕ | 1 ≤ n ∧ a n = 1}.Infinite := by
    apply hr.mono
    intro n hn
    obtain ⟨hn, hc, hm⟩ := hn
    exact ⟨by omega, (ha.2 n hn).2.2 hc hm⟩
  exact ⟨hr, (recurrent_iff_one_recurrent ha).2 hone⟩

end OMA.R_oeis_a377027_R2
