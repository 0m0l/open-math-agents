/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @retiredrats (upstream commit d4dd611e99cc497c41919376eb57b14adc912514).
Proof from @zebramaster (PR #193568, commit 648615d2592218763700de2f614461d0c7f8d557).
Source: https://github.com/zebramaster/open-math-agents/blob/648615d2592218763700de2f614461d0c7f8d557/proofs/oeis-a347301.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a347301

/-! Credit @zebramaster. Counterexample to the odd-maximizer conjecture in OEIS A347301. -/

namespace OMA.A347301Odd

def oddBoard : Finset ℤ :=
  ((Finset.range 121).image fun i : ℕ => (i : ℤ) - 60).filter fun x => x % 2 = 1

def powers : Finset ℤ := {1, 2, 4, 8, 16, 32, 64}

def edges (s : Finset ℤ) : Finset (ℤ × ℤ) :=
  (s ×ˢ s).filter fun p => p.1 < p.2 ∧ p.1 + p.2 ∈ powers

set_option maxRecDepth 10000 in
theorem mem_oddBoard {x : ℤ} : x ∈ oddBoard ↔ -60 ≤ x ∧ x ≤ 60 ∧ Odd x := by
  simp only [oddBoard, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨i, hi, he⟩, hm⟩
    exact ⟨by omega, by omega, x / 2, by omega⟩
  · rintro ⟨hl, hu, k, hk⟩
    exact ⟨⟨(x + 60).toNat, by omega, by omega⟩, by omega⟩

set_option maxRecDepth 10000 in
private theorem board_card : oddBoard.card = 60 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem full_edges : (edges oddBoard).card = 148 := by decide

set_option maxRecDepth 10000 in
private theorem mem_edges {s : Finset ℤ} {p : ℤ × ℤ} :
    p ∈ edges s ↔ p.1 ∈ s ∧ p.2 ∈ s ∧ p.1 < p.2 ∧ p.1 + p.2 ∈ powers := by
  simp [edges, and_assoc]

set_option maxRecDepth 10000 in
private theorem edges_mono {s t : Finset ℤ} (h : s ⊆ t) : edges s ⊆ edges t := by
  intro p hp
  obtain ⟨h₁, h₂, h₃, h₄⟩ := mem_edges.mp hp
  exact mem_edges.mpr ⟨h h₁, h h₂, h₃, h₄⟩

private def orderedPair (x y : ℤ) : ℤ × ℤ := (min x y, max x y)

set_option maxRecDepth 10000 in
private theorem missingEdge {s : Finset ℤ} {x y : ℤ}
    (hx : x ∈ oddBoard \ s) (hy : y ∈ oddBoard) (hne : x ≠ y)
    (hpow : x + y ∈ powers) : orderedPair x y ∈ edges oddBoard \ edges s := by
  obtain ⟨hxb, hxs⟩ := Finset.mem_sdiff.mp hx
  apply Finset.mem_sdiff.mpr
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [orderedPair, min_eq_left hlt.le, max_eq_right hlt.le]
    exact ⟨mem_edges.mpr ⟨hxb, hy, hlt, hpow⟩, fun hp => hxs (mem_edges.mp hp).1⟩
  · rw [orderedPair, min_eq_right hgt.le, max_eq_left hgt.le]
    exact ⟨mem_edges.mpr ⟨hy, hxb, hgt, by simpa [add_comm] using hpow⟩,
      fun hp => hxs (mem_edges.mp hp).2.1⟩

set_option maxRecDepth 10000 in
private theorem sum_orderedPair (x y : ℤ) :
    (orderedPair x y).1 + (orderedPair x y).2 = x + y := by
  unfold orderedPair
  rcases le_total x y with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, add_comm]

set_option maxRecDepth 10000 in
private theorem three_le_card {α : Type*} [DecidableEq α] {s : Finset α}
    {a b c : α} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ s.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard := Finset.card_le_card hsub
  simpa [Finset.card_insert_of_notMem, hab, hac, hbc] using hcard

set_option maxRecDepth 10000 in
private theorem three_lost_at {s : Finset ℤ} {x a b c : ℤ}
    (hx : x ∈ oddBoard \ s)
    (ha : a - x ∈ oddBoard) (hb : b - x ∈ oddBoard) (hc : c - x ∈ oddBoard)
    (ha' : a ∈ powers) (hb' : b ∈ powers) (hc' : c ∈ powers)
    (hna : x ≠ a - x) (hnb : x ≠ b - x) (hnc : x ≠ c - x)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ (edges oddBoard \ edges s).card := by
  have hmem {k : ℤ} (hk : k - x ∈ oddBoard) (hk' : k ∈ powers) (hn : x ≠ k - x) :=
    missingEdge hx hk hn (show x + (k - x) ∈ powers from by
      rwa [show x + (k - x) = k by omega])
  have hne {i j : ℤ} (hn : i ≠ j) : orderedPair x (i - x) ≠ orderedPair x (j - x) := by
    intro h
    apply hn
    have he := congrArg (fun p : ℤ × ℤ => p.1 + p.2) h
    rw [sum_orderedPair, sum_orderedPair] at he
    omega
  exact three_le_card (hmem ha ha' hna) (hmem hb hb' hnb) (hmem hc hc' hnc)
    (hne hab) (hne hac) (hne hbc)

set_option maxRecDepth 10000 in
theorem odd_upper (s : Finset ℤ) (hcard : s.card = 57) (hsub : s ⊆ oddBoard) :
    (edges s).card ≤ 145 := by
  have hmiss : (oddBoard \ s).card = 3 := by
    rw [Finset.card_sdiff_of_subset hsub, board_card, hcard]
  have lost : 3 ≤ (edges oddBoard \ edges s).card := by
    by_cases high : ∃ x ∈ oddBoard \ s, -51 ≤ x
    · obtain ⟨x, hx, hxlo⟩ := high
      obtain ⟨_, hxhi, k, hk⟩ := mem_oddBoard.mp (Finset.mem_sdiff.mp hx).1
      by_cases hxone : x = 1
      · rw [hxone] at hx
        exact three_lost_at hx (a := 4) (b := 8) (c := 16)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · have hneighbor (p : ℤ) (hp₂ : 2 ≤ p) (hp₈ : p ≤ 8) (hp : p % 2 = 0) :
            p - x ∈ oddBoard :=
          mem_oddBoard.mpr ⟨by omega, by omega, (p - x) / 2, by omega⟩
        exact three_lost_at hx (a := 2) (b := 4) (c := 8)
          (hneighbor 2 (by decide) (by decide) (by decide))
          (hneighbor 4 (by decide) (by decide) (by decide))
          (hneighbor 8 (by decide) (by decide) (by decide))
          (by decide) (by decide) (by decide)
          (by omega) (by omega) (by omega) (by decide) (by decide) (by decide)
    · have low (x : ℤ) (hx : x ∈ oddBoard \ s) : -59 ≤ x ∧ x ≤ -53 ∧ x % 2 = 1 := by
        obtain ⟨hxlo, _, k, hk⟩ := mem_oddBoard.mp (Finset.mem_sdiff.mp hx).1
        have hnot : ¬ -51 ≤ x := fun h => high ⟨x, hx, h⟩
        exact ⟨by omega, by omega, by omega⟩
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card_iff.mp (show 2 < (oddBoard \ s).card by omega)
      have hLowA := low a ha
      have hLowB := low b hb
      have hLowC := low c hc
      have two : ∃ x ∈ oddBoard \ s, ∃ y ∈ oddBoard \ s,
          x ≠ y ∧ -57 ≤ x ∧ -55 ≤ y := by
        by_cases ac : -55 ≤ a
        · by_cases bb : -57 ≤ b
          · exact ⟨b, hb, a, ha, Ne.symm hab, bb, ac⟩
          · exact ⟨c, hc, a, ha, Ne.symm hac, by omega, ac⟩
        · by_cases bc : -55 ≤ b
          · by_cases ab : -57 ≤ a
            · exact ⟨a, ha, b, hb, hab, ab, bc⟩
            · exact ⟨c, hc, b, hb, Ne.symm hbc, by omega, bc⟩
          · have cc : -55 ≤ c := by omega
            by_cases ab : -57 ≤ a
            · exact ⟨a, ha, c, hc, hac, ab, cc⟩
            · exact ⟨b, hb, c, hc, hbc, by omega, cc⟩
      obtain ⟨x, hx, y, hy, hxy, hxl, hyl⟩ := two
      have hxlow := low x hx
      have hylow := low y hy
      have p₁ := missingEdge hx (y := 2 - x)
        (mem_oddBoard.mpr ⟨by omega, by omega, (2 - x) / 2, by omega⟩)
        (by omega) (by rw [show x + (2 - x) = 2 by omega]; decide)
      have p₂ := missingEdge hy (y := 2 - y)
        (mem_oddBoard.mpr ⟨by omega, by omega, (2 - y) / 2, by omega⟩)
        (by omega) (by rw [show y + (2 - y) = 2 by omega]; decide)
      have p₃ := missingEdge hy (y := 4 - y)
        (mem_oddBoard.mpr ⟨by omega, by omega, (4 - y) / 2, by omega⟩)
        (by omega) (by rw [show y + (4 - y) = 4 by omega]; decide)
      refine three_le_card p₁ p₂ p₃ ?_ ?_ ?_
      all_goals
        unfold orderedPair
        rw [min_eq_left (by omega), max_eq_right (by omega),
          min_eq_left (by omega), max_eq_right (by omega)]
        simp only [ne_eq, Prod.mk.injEq]
        omega
  rw [Finset.card_sdiff_of_subset (edges_mono hsub), full_edges] at lost
  omega

end OMA.A347301Odd

namespace OMA.A347301Witness

open Finset S_oeis_a347301 OMA.A347301Odd

set_option maxRecDepth 10000 in
private theorem power_iff {x : ℤ} (hx : x ≤ 120) : (∃ k : ℕ, x = 2 ^ k) ↔ x ∈ powers := by
  constructor
  · rintro ⟨k, rfl⟩
    have hbound : k ≤ 6 := by
      by_contra! h
      have hge : (2 : ℤ) ^ 7 ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
      norm_num at hge
      omega
    interval_cases k <;> decide
  · intro h
    simp only [powers, mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
      | exact ⟨4, by decide⟩
      | exact ⟨5, by decide⟩
      | exact ⟨6, by decide⟩

set_option maxRecDepth 10000 in
theorem score_eq (s : Finset ℤ) (h : Admissible 57 s) : score s = (edges s).card := by
  classical
  unfold score edges
  congr 1
  ext p
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨ha, hb⟩, hlt, hp⟩
    exact ⟨⟨ha, hb⟩, hlt, (power_iff (by have := (h.2 _ ha).2; have := (h.2 _ hb).2; omega)).1 hp⟩
  · rintro ⟨⟨ha, hb⟩, hlt, hp⟩
    exact ⟨⟨ha, hb⟩, hlt, (power_iff (by have := (h.2 _ ha).2; have := (h.2 _ hb).2; omega)).2 hp⟩

/-- The explicit size-57 witness in Rob Pratt's data linked from OEIS A347301. -/
def witness : Finset ℤ :=
  ([-27, -25, -23, -21, -20, -19, -18, -17, -16, -15, -14, -13, -12,
    -11, -10, -9, -8, -7, -6, -5, -4, -3, -2, -1, 0, 1, 2, 3, 4, 5,
    6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
    24, 25, 26, 27, 28, 29, 31, 33, 35] : List ℤ).toFinset

set_option maxRecDepth 8192 in
set_option maxRecDepth 10000 in
theorem witness_admissible : Admissible 57 witness := by
  refine ⟨by decide, ?_⟩
  have h : ∀ x : witness, (-60 : ℤ) ≤ x.val ∧ x.val ≤ 60 := by decide
  exact fun x hx => h ⟨x, hx⟩

set_option maxRecDepth 8192 in
set_option maxRecDepth 10000 in
theorem witness_score : score witness = 146 := by
  rw [score_eq witness witness_admissible]
  decide

end OMA.A347301Witness

open OMA.A347301Odd OMA.A347301Witness in
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a347301.main) := by
  intro h
  obtain ⟨s, hAdm, hOdd, hMax⟩ := h 57 (by decide)
  have hSub : s ⊆ oddBoard := by
    intro x hx
    exact mem_oddBoard.mpr ⟨(hAdm.2 x hx).1, (hAdm.2 x hx).2, hOdd x hx⟩
  have hUpper := odd_upper s hAdm.1 hSub
  have hLower := hMax witness witness_admissible
  rw [witness_score, score_eq s hAdm] at hLower
  omega
