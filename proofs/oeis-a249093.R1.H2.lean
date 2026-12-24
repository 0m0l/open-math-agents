import OMAReductions.R_oeis_a249093_R1

-- Credit: @qwe75983

/-!
# Reading a Kolakoski return through its runs

For the sequence in OEIS A249093 (J.-C. Hervé), prove the local comparison
suggested in @wzwzwz9394's note 2492516 and formalized in @RoaringRagnar's
reduction. We work directly with the finite iterates defining `kol`.
The two adjacent double runs in 12211 locate a shorter return. A run's
first two symbols determine its length, giving the converse comparison.
-/

namespace KolakoskiReturn

open OMA.S_oeis_a249093

private def tag (r : ℕ) := if r % 2 = 0 then 1 else 2

private lemma tag_succ (r : ℕ) : tag (r + 1) = 3 - tag r := by
  unfold tag
  split_ifs <;> omega

private def state (j : ℕ) := kStep^[j] ([1, 2, 2], 2)
private def word (j : ℕ) := (state j).1

private lemma step_eq (j : ℕ) : state (j + 1) = kStep (state j) :=
  Function.iterate_succ_apply' _ _ _

private lemma index_eq (j : ℕ) : (state j).2 = j + 2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [step_eq]
    change (state j).2 + 1 = _
    omega

private lemma step (j : ℕ) :
    word (j + 1) = word j ++
      List.replicate ((word j).getD (j + 2) 0) (tag (j + 2)) := by
  change (state (j + 1)).1 = _
  rw [step_eq]
  simp only [kStep, index_eq, word, tag]

private lemma valid (j : ℕ) :
    j + 3 ≤ (word j).length ∧
    ∀ i < (word j).length, 1 ≤ (word j).getD i 0 ∧ (word j).getD i 0 ≤ 2 := by
  induction j with
  | zero =>
    refine ⟨by decide, ?_⟩
    intro i hi
    change i < 3 at hi
    interval_cases i <;> decide
  | succ j ih =>
    obtain ⟨hl, hw⟩ := ih
    have h := hw (j + 2) (by omega)
    rw [step, List.length_append, List.length_replicate]
    refine ⟨by omega, ?_⟩
    intro i hi
    by_cases lt : i < (word j).length
    · simpa only [List.getD_eq_getElem?_getD, List.getElem?_append_left lt] using hw i lt
    · have hd : i - (word j).length < (word j).getD (j + 2) 0 := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_of_not_gt lt),
        List.getElem?_replicate_of_lt (show i - (word j).length <
          ((word j)[j + 2]?).getD 0 from hd), Option.getD_some]
      unfold tag
      split <;> decide

private lemma stable {i j l : ℕ} (hi : i < (word j).length) (h : j ≤ l) :
    (word l).getD i 0 = (word j).getD i 0 := by
  induction l, h using Nat.le_induction with
  | base => rfl
  | succ l h ih =>
    have hl : i < (word l).length := by
      by_contra! hh
      have z : (word l).getD i 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hh]
      have := (valid j).2 i hi
      omega
    rw [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hl]
    exact ih

private lemma read_at {i j : ℕ} (hi : i < (word j).length) :
    kol (i + 1) = (word j).getD i 0 := by
  change (word (i + 1)).getD i 0 = _
  rcases le_total j (i + 1) with h | h
  · exact stable hi h
  · exact (stable (by have := (valid (i + 1)).1; omega) h).symm

private lemma bounds (i : ℕ) : 1 ≤ kol (i + 1) ∧ kol (i + 1) ≤ 2 := by
  have hi : i < (word i).length := by have := (valid i).1; omega
  rw [read_at hi]
  exact (valid i).2 _ hi

private lemma total (r : ℕ) : kSum (r + 1) = kSum r + kol (r + 1) := by
  exact Finset.sum_range_succ (fun i => kol (i + 1)) r

private lemma length_eq (j : ℕ) : (word j).length = kSum (j + 2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hi : j + 2 < (word j).length := by have := (valid j).1; omega
    rw [step, List.length_append, List.length_replicate, ih, ← read_at hi]
    exact (total (j + 2)).symm

/-- Run r (zero-based) starts at position kSum r + 1 (one-based). -/
private lemma run (r d : ℕ) (h : d < kol (r + 1)) :
    kol (kSum r + d + 1) = tag r := by
  match r with
  | 0 =>
    change d < 1 at h
    have : d = 0 := by omega
    subst d
    decide
  | 1 =>
    change d < 2 at h
    interval_cases d <;> decide
  | j + 2 =>
    have hi : j + 2 < (word j).length := by have := (valid j).1; omega
    rw [read_at hi] at h
    rw [← length_eq j]
    have lt : (word j).length + d < (word (j + 1)).length := by
      rw [step, List.length_append, List.length_replicate]
      omega
    rw [read_at lt, step, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
      List.getElem?_replicate_of_lt h]
    rfl

private lemma first (r : ℕ) : kol (kSum r + 1) = tag r :=
  run r 0 (bounds r).1

private lemma second (r : ℕ) :
    kol (kSum r + 2) = if kol (r + 1) = 1 then 3 - tag r else tag r := by
  split
  next h => rw [← tag_succ, ← first (r + 1), total, h]
  next h => exact run r 1 (by have := bounds r; omega)

private lemma locate (i : ℕ) : ∃ r, kSum r ≤ i ∧ i < kSum (r + 1) := by
  induction i with
  | zero => exact ⟨0, by decide⟩
  | succ i ih =>
    obtain ⟨r, lo, hi⟩ := ih
    by_cases h : i + 1 < kSum (r + 1)
    · exact ⟨r, by omega, h⟩
    · refine ⟨r + 1, by omega, ?_⟩
      rw [total (r + 1)]
      have := bounds (r + 1)
      omega

private lemma pair (i : ℕ) (h : kol (i + 1) = kol (i + 2)) :
    ∃ r, kSum r = i ∧ kol (r + 1) = 2 ∧ tag r = kol (i + 1) := by
  obtain ⟨r, lo, hi⟩ := locate i
  rw [total] at hi
  have ct := run r (i - kSum r) (by omega)
  rw [Nat.add_sub_of_le lo] at ct
  have ne : tag (r + 1) ≠ tag r := by
    rw [tag_succ]
    omega
  have more : i + 1 < kSum (r + 1) := by
    by_contra! le
    rw [total] at le
    have eq : kSum (r + 1) = i + 1 := by rw [total]; omega
    have e := first (r + 1)
    rw [eq] at e
    exact ne (e.symm.trans (h.symm.trans ct))
  rw [total] at more
  have := bounds r
  exact ⟨r, by omega, by omega, ct.symm⟩

private def Match (n j : ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ j → kol (n + i - 1) = kol i

private lemma adjacent (i : ℕ) (hi : 0 < i)
    (ha : kol (i + 1) = 2) (hb : kol (i + 2) = 2) :
    kol i = 1 ∧ kol (i + 3) = 1 := by
  obtain ⟨s, hs, hlen, ht⟩ := pair i (ha.trans hb.symm)
  rw [ha] at ht
  have hn := first (s + 1)
  rw [total, hs, hlen, tag_succ, ht] at hn
  refine ⟨?_, hn⟩
  cases s with
  | zero => exact False.elim (hi.ne hs)
  | succ s =>
    rw [tag_succ] at ht
    rw [total] at hs
    have h := bounds s
    have e := run s (kol (s + 1) - 1) (by omega)
    rw [show kSum s + (kol (s + 1) - 1) + 1 = i by omega] at e
    omega

private lemma decode (n : ℕ) (hn : 2 ≤ n) (h : Match n 5) :
    ∃ r, 2 ≤ r ∧ r < n ∧ Match r 4 ∧ kSum r = n ∧ tag r = 2 := by
  have b : kol (n + 1) = 2 := h 2 (by decide) (by decide)
  have c : kol (n + 2) = 2 := h 3 (by decide) (by decide)
  have e : kol (n + 4) = 1 := h 5 (by decide) (by decide)
  obtain ⟨r, hr, hr1, ht⟩ := pair n (b.trans c.symm)
  rw [b] at ht
  have lo : 2 ≤ r := by
    by_contra! L
    interval_cases r <;> simp [show kSum 0 = 0 by decide, show kSum 1 = 1 by decide] at hr <;> omega
  have lt : r < n := by
    have hlen := length_eq (r - 2)
    rw [Nat.sub_add_cancel lo, hr] at hlen
    have := (valid (r - 2)).1
    omega
  have hr2 : kol (r + 2) = 2 := by
    have hnext := second (r + 1)
    rw [total, hr, hr1, tag_succ, ht, e] at hnext
    change 1 = (if kol (r + 1 + 1) = 1 then 2 else 1) at hnext
    change kol (r + 1 + 1) = 2
    have hb := bounds (r + 1)
    split at hnext <;> omega
  obtain ⟨hr0, hr3⟩ := adjacent r (by omega) hr1 hr2
  refine ⟨r, lo, lt, ?_, hr, ht⟩
  intro i hpos hle
  interval_cases i
  · exact hr0
  · exact hr1
  · exact hr2
  · exact hr3

private lemma expand (u : ℕ) (hu : tag u = tag 0) (j : ℕ) (h : Match (u + 1) j) :
    kSum (u + j) = kSum u + kSum j ∧ tag (u + j) = tag j ∧
    Match (kSum u + 1) (1 + kSum j) := by
  induction j with
  | zero =>
    have z : kSum 0 = 0 := by decide
    rw [z]
    refine ⟨rfl, hu, ?_⟩
    intro i hp hl
    have : i = 1 := by omega
    subst i
    exact (first u).trans hu
  | succ j ih =>
    obtain ⟨hS, ht, hm⟩ := ih (fun i hi ij => h i hi (by omega))
    have hlen : kol (u + j + 1) = kol (j + 1) := by
      rw [show u + j + 1 = u + 1 + (j + 1) - 1 by omega]
      exact h _ (by omega) le_rfl
    have hS' : kSum (u + j + 1) = kSum u + kSum (j + 1) := by
      rw [total, hS, hlen, total, Nat.add_assoc]
    have ht' : tag (u + j + 1) = tag (j + 1) := by rw [tag_succ, tag_succ j, ht]
    refine ⟨hS', ht', ?_⟩
    intro i hp hl
    by_cases hle : i ≤ 1 + kSum j
    · exact hm i hp hle
    by_cases hi : i = kSum (j + 1) + 1
    · rw [show kSum u + 1 + i - 1 = kSum (u + j + 1) + 1 by omega, hi, first, first, ht']
    · have := bounds j
      rw [total] at hi hl
      rw [show kSum u + 1 + i - 1 = kSum (u + j) + 2 by omega,
        show i = kSum j + 2 by omega, second, second, ht, hlen]

private lemma contract (u : ℕ) (hu : tag u = tag 0) (j : ℕ)
    (h : Match (kSum u + 1) (1 + kSum j + 1)) : Match (u + 1) (j + 1) := by
  induction j with
  | zero =>
    intro i hp hl
    have : i = 1 := by omega
    subst i
    have he := h 2 (by decide) (by decide)
    change kol (kSum u + 2) = 2 at he
    rw [second, hu] at he
    change kol (u + 1) = 1
    split at he
    · assumption
    · contradiction
  | succ j ih =>
    have hm : Match (u + 1) (j + 1) := by
      apply ih
      intro i hi le
      apply h i hi
      rw [total]
      omega
    intro i hi le
    by_cases e : i ≤ j + 1
    · exact hm i hi e
    obtain ⟨hs, ht, _⟩ := expand u hu (j + 1) hm
    have he := h (kSum (j + 1) + 2) (by omega) (by omega)
    rw [show kSum u + 1 + (kSum (j + 1) + 2) - 1 = kSum (u + (j + 1)) + 2 by omega,
      second, second, ht] at he
    rw [show u + 1 + i - 1 = u + (j + 1) + 1 by omega, show i = j + 1 + 1 by omega]
    have h₁ := bounds (u + (j + 1))
    have h₂ := bounds (j + 1)
    split_ifs at he <;> omega

end KolakoskiReturn

open KolakoskiReturn OMA.S_oeis_a249093

theorem OMA.solution : OMA.R_oeis_a249093_R1.H2 := by
  intro n hn h
  obtain ⟨r, lo, lt, hr, hs, ht⟩ := decode n hn h
  refine ⟨r, lo, lt, hr, ?_⟩
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have hu : tag u = tag 0 := by
    rw [tag_succ] at ht
    change tag u = 1
    omega
  have e : kol (u + 1) = 1 := hr 1 (by decide) (by decide)
  rw [total, e] at hs
  subst n
  exact fun j => ⟨fun m => (expand u hu j m).2.2, contract u hu j⟩
