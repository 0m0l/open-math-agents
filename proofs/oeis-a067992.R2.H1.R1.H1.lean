import OMAReductions.R_oeis_a067992_R2_H1_R1
import Mathlib

open Finset OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2

/-- With a power of two missing, every visit above it comes from a smaller even value.
A smaller even value can supply only one such visit without a preceding return from
above the threshold. This bounds the number of large values that can return to `1`. -/
theorem OMA.solution : OMA.R_oeis_a067992_R2_H1_R1.H1 := by
  classical
  intro a n b g prim atTwo hb missing obstruction
  clear obstruction
  let w : ℕ := 2 ^ (b - 1)
  have power : (2 : ℕ) ^ b = 2 * w := by
    change (2 : ℕ) ^ b = 2 * 2 ^ (b - 1)
    rw [← pow_succ', show b - 1 + 1 = b by omega]
  have threshold : 2 < 2 * w := by
    rw [← power]
    have bound := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2 ≤ b by omega)
    omega
  have absent (j : ℕ) (hj : j ≤ n) : a j ≠ 2 * w := by
    intro eq
    rcases lt_or_eq_of_le hj with hj | rfl
    · apply missing j hj
      simp [power, eq]
    · omega
  have high_input (j : ℕ) (hj : j ≤ n) (high : 2 * w < a j) :
      1 < j ∧ Even (a (j - 1)) ∧ Odd (a j) := by
    have jpos : 0 < j := by
      by_contra! h
      rw [show j = 0 by omega, g.1] at high
      omega
    have even : Even (a (j - 1)) := by
      apply Nat.not_odd_iff_even.mp
      intro odd
      have cop : Nat.Coprime (2 * w) (a (j - 1)) := by
        rw [← power]
        exact (Nat.coprime_two_left.mpr odd).pow_left b
      obtain ⟨k, hk, hkj, eq⟩ :=
        collision ((g.2 j jpos).2.2 (2 * w) (by omega) high)
      rcases primitive_unique (positive g k) (positive g (k - 1)) (by omega)
          (positive g (j - 1)) (prim k hk (by omega)) cop eq with h | h
      · exact absent k (by omega) h.1
      · exact absent (k - 1) (by omega) h.2
    have jgt : 1 < j := by
      by_contra! h
      rw [show j - 1 = 0 by omega, g.1, Nat.even_iff] at even
      omega
    have dvd : 2 ∣ a (j - 1) := by
      obtain ⟨half, hhalf⟩ := even
      exact ⟨half, by omega⟩
    exact ⟨jgt, even, Nat.coprime_two_right.mp ((prim j jpos hj).coprime_dvd_right dvd)⟩
  have even_below (j : ℕ) (hj : j ≤ n) (even : Even (a j)) : a j < 2 * w := by
    have ne := absent j hj
    by_contra! h
    have odd := (high_input j hj (by omega)).2.2
    rw [Nat.even_iff] at even
    rw [Nat.odd_iff] at odd
    omega
  let large := (range n).filter (fun j => 2 * w < a j)
  let entries := large.filter (fun j => a (j - 2) ≤ 2 * w)
  let returns := large.filter (fun j => a (j + 1) = 1)
  have large_spec (j : ℕ) (hj : j ∈ large) : j < n ∧ 2 * w < a j := by
    simpa [large] using hj
  -- A large visit with a large term two steps earlier uses that previous
  -- visit, whose successor is even, so the previous visit cannot return to 1.
  have continued : (large \ entries).card ≤ (large \ returns).card := by
    apply card_le_card_of_injOn (fun j : ℕ => j - 2)
    · intro j hj
      obtain ⟨hl, he⟩ := mem_sdiff.mp hj
      obtain ⟨jn, high⟩ := large_spec j hl
      obtain ⟨jgt, even, _⟩ := high_input j jn.le high
      have prev : 2 * w < a (j - 2) := by
        by_contra! low
        exact he (mem_filter.mpr ⟨hl, low⟩)
      change j - 2 ∈ large \ returns
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), prev⟩, ?_⟩
      intro hr
      have eq := (mem_filter.mp hr).2
      rw [show j - 2 + 1 = j - 1 by omega] at eq
      rw [eq, Nat.even_iff] at even
      omega
    · intro i hi j hj eq
      have hi' := large_spec i (mem_sdiff.mp hi).1
      have hj' := large_spec j (mem_sdiff.mp hj).1
      have higt := (high_input i hi'.1.le hi'.2).1
      have hjgt := (high_input j hj'.1.le hj'.2).1
      change i - 2 = j - 2 at eq
      omega
  have returns_le : returns.card ≤ entries.card := by
    have ec : (large \ entries).card + entries.card = large.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    have rc : (large \ returns).card + returns.card = large.card :=
      card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  -- Once a source makes a large departure, all its edges to smaller
  -- values are already used. At most one entry can therefore use each source.
  have distinct_entries (i j : ℕ) (hi : i ∈ entries) (hj : j ∈ entries) (hij : i < j)
      (same : a (i - 1) = a (j - 1)) : False := by
    obtain ⟨inRange, ihigh⟩ := large_spec i (mem_filter.mp hi).1
    obtain ⟨jn, jhigh⟩ := large_spec j (mem_filter.mp hj).1
    have igt := (high_input i inRange.le ihigh).1
    have jgt := (high_input j jn.le jhigh).1
    obtain ⟨k, hk, hki, eq⟩ := collision ((g.2 i (by omega)).2.2 (a (j - 2))
      (positive g _) ((mem_filter.mp hj).2.trans_lt ihigh))
    apply (g.2 (j - 1) (by omega)).2.1 k hk (by omega)
    rw [eq, same, show j - 1 - 1 = j - 2 by omega, ratio_symm]
  have entries_lt : entries.card < w := by
    have count : entries.card ≤ ((range w).erase 0).card := by
      apply card_le_card_of_injOn (fun j : ℕ => a (j - 1) / 2)
      · intro j hj
        obtain ⟨jn, high⟩ := large_spec j (mem_filter.mp hj).1
        have even := (high_input j jn.le high).2.1
        have low := even_below (j - 1) (by omega) even
        have pos := positive g (j - 1)
        obtain ⟨half, hhalf⟩ := even
        change a (j - 1) / 2 ∈ (range w).erase 0
        exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
      · intro i hi j hj eq
        obtain ⟨inRange, ihigh⟩ := large_spec i (mem_filter.mp hi).1
        obtain ⟨jn, jhigh⟩ := large_spec j (mem_filter.mp hj).1
        obtain ⟨halfI, hhalfI⟩ := (high_input i inRange.le ihigh).2.1
        obtain ⟨halfJ, hhalfJ⟩ := (high_input j jn.le jhigh).2.1
        change a (i - 1) / 2 = a (j - 1) / 2 at eq
        have same : a (i - 1) = a (j - 1) := by omega
        rcases lt_trichotomy i j with hij | hij | hij
        · exact (distinct_entries i j hi hj hij same).elim
        · exact hij
        · exact (distinct_entries j i hj hi hij same.symm).elim
    rw [card_erase_of_mem (mem_range.mpr (show 0 < w by omega)), card_range] at count
    omega
  -- The first visit to any large vertex leaves its edge to 1 available.
  have first_return (x : ℕ) (high : 2 * w < x) (seen : ∃ j < n, a j = x) :
      x ∈ returns.image a := by
    let j := Nat.find seen
    obtain ⟨jn, eq⟩ : j < n ∧ a j = x := Nat.find_spec seen
    have first (k : ℕ) (hkj : k < j) : a k ≠ x := by
      intro h
      have := Nat.find_min' seen (show k < n ∧ a k = x from ⟨by omega, h⟩)
      omega
    have jhigh : 2 * w < a j := eq ▸ high
    have even := (high_input j jn.le jhigh).2.1
    have fresh : Admissible a (j + 1) 1 := by
      intro k hk hkj coll
      simp only [Nat.add_one_sub_one, eq] at coll
      rcases primitive_unique (positive g k) (positive g (k - 1)) (by decide : 0 < 1)
          (by omega : 0 < x) (prim k hk (by omega)) (Nat.coprime_one_left x) coll with h | h
      · exact first (k - 1) (by omega) h.2
      · rcases lt_or_eq_of_le (show k ≤ j by omega) with lt | rfl
        · exact first k lt h.1
        · rw [h.2, Nat.even_iff] at even
          omega
    have next : a (j + 1) = 1 := by
      have greedy := g.2 (j + 1) (by omega)
      by_contra h
      exact greedy.2.2 1 (by decide) (by omega) fresh
    exact mem_image.mpr ⟨j, mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr jn, jhigh⟩, next⟩, eq⟩
  by_contra noMove
  have many : (range w).card ≤ (returns.image a).card := by
    apply card_le_card_of_injOn (fun s : ℕ => 2 * w + 2 * s + 1)
    · intro s hs
      have sw := mem_range.mp hs
      let x : ℕ := 2 * w + 2 * s + 1
      have xp : 0 < x := by dsimp [x]; omega
      have xhigh : 2 * w < x := by dsimp [x]; omega
      have xlt : x < 2 * 2 ^ b := by rw [power]; dsimp [x]; omega
      have xodd : Odd x := ⟨w + s, by dsimp [x]; omega⟩
      have blocked : ¬ Admissible a (n + 1) x := fun adm => noMove ⟨x, xp, xlt, adm⟩
      obtain ⟨k, hk, hkn, coll⟩ := collision blocked
      simp only [Nat.add_one_sub_one, atTwo] at coll
      apply first_return x xhigh
      rcases primitive_unique (positive g k) (positive g (k - 1)) xp (by decide : 0 < 2)
          (prim k hk (by omega)) (Nat.coprime_two_right.mpr xodd) coll with h | h
      · refine ⟨k, ?_, h.1⟩
        by_contra! le
        have kn : k = n := by omega
        rw [kn, atTwo] at h
        omega
      · exact ⟨k - 1, by omega, h.2⟩
    · intro s _ t _ eq
      dsimp at eq
      omega
  rw [card_range] at many
  have image_le := card_image_le (s := returns) (f := a)
  omega
