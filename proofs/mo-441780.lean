import OMAStatements.S_mo_441780
import Mathlib

namespace OMA.P_mo_441780

open OMA.S_mo_441780

/-- Cumulative firings at distance j from the origin, starting with M chips where M / 2 = k. -/
private def fires (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | r + 1, 0 => k + fires k r 1
  | r + 1, j + 1 => (fires k r j + fires k r (j + 2)) / 2

private lemma cap_drop (k j : ℕ) :
    cap k (j + 1) + (k - j) = cap k j := by
  unfold cap
  cases h : k - j with
  | zero =>
      rw [show k - (j + 1) = 0 by omega]
      simp
  | succ n =>
      rw [show k - (j + 1) = n by omega, tri]

private lemma cap_center (k : ℕ) : k + cap k 1 = cap k 0 := by
  simpa [Nat.add_comm] using cap_drop k 0

private lemma cap_neighbors (k j : ℕ) :
    cap k j + cap k (j + 2) = 2 * cap k (j + 1) + (if j < k then 1 else 0) := by
  have h₀ := cap_drop k j
  have h₁ := cap_drop k (j + 1)
  rw [show j + 1 + 1 = j + 2 by omega] at h₁
  split_ifs <;> omega

private lemma fires_bound (k r j : ℕ) : fires k r j ≤ cap k j := by
  induction r generalizing j with
  | zero => simp [fires]
  | succ r ih =>
      cases j with
      | zero =>
          rw [fires, ← cap_center k]
          exact Nat.add_le_add_left (ih 1) k
      | succ j =>
          have h := cap_neighbors k j
          have h₀ := ih j
          have h₁ := ih (j + 2)
          rw [fires]
          split_ifs at h <;> omega

private lemma fires_mono (k r j : ℕ) : fires k r j ≤ fires k (r + 1) j := by
  induction r generalizing j with
  | zero => simp [fires]
  | succ r ih =>
      cases j with
      | zero =>
          change k + fires k r 1 ≤ k + fires k (r + 1) 1
          exact Nat.add_le_add_left (ih 1) k
      | succ j =>
          change (fires k r j + fires k r (j + 2)) / 2 ≤
            (fires k (r + 1) j + fires k (r + 1) (j + 2)) / 2
          have h₀ := ih j
          have h₁ := ih (j + 2)
          omega

/-- The deficit from the triangular cap is convex until the cap reaches zero. -/
private lemma fires_fixed (k r : ℕ) (fixed : fires k r = fires k (r + 1)) :
    fires k r = cap k := by
  let d (j : ℕ) := cap k j - fires k r j
  have hd (j : ℕ) : d j + fires k r j = cap k j :=
    Nat.sub_add_cancel (fires_bound k r j)
  have cap_zero (j : ℕ) (hj : k ≤ j) : cap k j = 0 := by
    simp [cap, Nat.sub_eq_zero_of_le hj, tri]
  have center := congrFun fixed 0
  rw [fires] at center
  have d0 : d 0 ≤ d 1 := by
    have h₀ := hd 0
    have h₁ := hd 1
    have h₂ := cap_center k
    omega
  have increasing (j : ℕ) : d j ≤ d (j + 1) := by
    induction j with
    | zero => exact d0
    | succ j ih =>
        change d (j + 1) ≤ d (j + 2)
        have h := congrFun fixed (j + 1)
        rw [fires] at h
        have h₀ := hd j
        have h₁ := hd (j + 1)
        have h₂ := hd (j + 2)
        have hc := cap_neighbors k j
        split_ifs at hc with hj
        · omega
        · have hz := cap_zero (j + 1) (by omega)
          omega
  have mon : Monotone d := monotone_nat_of_le_succ increasing
  funext j
  by_cases hj : j ≤ k
  · have h₀ := mon hj
    have h₁ := hd k
    have h₂ := hd j
    have h₃ := cap_zero k le_rfl
    omega
  · have h₀ := cap_zero j (by omega)
    have h₁ := fires_bound k r j
    omega

private lemma fires_strict (k r : ℕ) (h : fires k r ≠ cap k) :
    (∑ j ∈ Finset.range (k + 1), fires k r j) <
      ∑ j ∈ Finset.range (k + 1), fires k (r + 1) j := by
  have hne : fires k r ≠ fires k (r + 1) := fun he => h (fires_fixed k r he)
  obtain ⟨j, hj⟩ : ∃ j, fires k r j ≠ fires k (r + 1) j := by
    by_contra! hn
    exact hne (funext hn)
  have hjk : j < k + 1 := by
    by_contra! hn
    have hz : cap k j = 0 := by simp [cap, Nat.sub_eq_zero_of_le (by omega : k ≤ j), tri]
    have h₀ := fires_bound k r j
    have h₁ := fires_bound k (r + 1) j
    omega
  exact Finset.sum_lt_sum (fun j _ => fires_mono k r j)
    ⟨j, Finset.mem_range.mpr hjk, lt_of_le_of_ne (fires_mono k r j) hj⟩

private lemma fires_mass (k r : ℕ) (h : fires k r ≠ cap k) :
    r ≤ ∑ j ∈ Finset.range (k + 1), fires k r j := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih =>
      have hn : fires k r ≠ cap k := by
        intro he
        apply h
        funext j
        exact le_antisymm (fires_bound k (r + 1) j)
          (he ▸ fires_mono k r j)
      exact lt_of_le_of_lt (ih hn) (fires_strict k r hn)

private lemma fires_stable (k r : ℕ) (h : cutoff k ≤ r) :
    fires k r = cap k := by
  by_contra hn
  have a := fires_mass k r hn
  have b := fires_strict k r hn
  have c : (∑ j ∈ Finset.range (k + 1), fires k (r + 1) j) ≤ cutoff k :=
    Finset.sum_le_sum (fun j _ => fires_bound k (r + 1) j)
  omega

/-- The firing table meets every constraint and dominates every feasible table. -/
private lemma cell_eq (k r j : ℕ) : cell k r j = fires k r j := by
  let T := min r (cutoff k)
  have good : valid k T (fires k) := by
    refine ⟨fun j => rfl, fun r j _ => fires_bound k r j, ?_, ?_⟩
    · intro r _
      rw [fires]
    · intro r _ j _
      rw [fires]
      omega
  have upper (F : ℕ → ℕ → ℕ) (hf : valid k T F) (r : ℕ) (hr : r ≤ T) (j : ℕ) :
      F r j ≤ fires k r j := by
    induction r generalizing j with
    | zero => simp [hf.1, fires]
    | succ r ih =>
        have hrt : r < T := by omega
        have hl := ih (by omega)
        cases j with
        | zero =>
            have hF := hf.2.2.1 r hrt
            rw [fires]
            have h₀ := hl 1
            omega
        | succ j =>
            by_cases hj : j < k
            · have hF := hf.2.2.2 r hrt j hj
              have h₀ := hl j
              have h₁ := hl (j + 2)
              rw [fires]
              omega
            · have hF := hf.2.1 (r + 1) (j + 1) hr
              have hz : cap k (j + 1) = 0 := by
                simp [cap, Nat.sub_eq_zero_of_le (by omega : k ≤ j + 1), tri]
              omega
  have sup_eq : cell k r j = fires k T j := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨fires k, good, rfl⟩, ?_⟩
    rintro a ⟨F, hf, rfl⟩
    exact upper F hf T le_rfl j
  rw [sup_eq]
  by_cases h : r ≤ cutoff k
  · simp [T, min_eq_left h]
  · have hr : cutoff k ≤ r := by omega
    simp [T, min_eq_right hr, fires_stable k (cutoff k) le_rfl, fires_stable k r hr]


private lemma neighbors (x : ℤ) (hx : x ≠ 0) :
    ∃ j : ℕ, x.natAbs = j + 1 ∧
      (((x - 1).natAbs = j ∧ (x + 1).natAbs = j + 2) ∨
        ((x + 1).natAbs = j ∧ (x - 1).natAbs = j + 2)) := by
  by_cases hp : 0 < x
  · have h₀ := Int.natAbs_of_nonneg (show 0 ≤ x by omega)
    have h₁ := Int.natAbs_of_nonneg (show 0 ≤ x - 1 by omega)
    have h₂ := Int.natAbs_of_nonneg (show 0 ≤ x + 1 by omega)
    exact ⟨x.natAbs - 1, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · have h₀ := Int.ofNat_natAbs_of_nonpos (show x ≤ 0 by omega)
    have h₁ := Int.ofNat_natAbs_of_nonpos (show x - 1 ≤ 0 by omega)
    have h₂ := Int.ofNat_natAbs_of_nonpos (show x + 1 ≤ 0 by omega)
    exact ⟨x.natAbs - 1, by omega, Or.inr ⟨by omega, by omega⟩⟩

private def F (M r : ℕ) (x : ℤ) : ℤ := (fires (M / 2) r x.natAbs : ℤ)

private def delta (M : ℕ) (x : ℤ) : ℤ := if x = 0 then M else 0

private lemma F_step (M r : ℕ) (x : ℤ) :
    F M (r + 1) x = (delta M x + F M r (x - 1) + F M r (x + 1)) / 2 := by
  by_cases hx : x = 0
  · subst x
    simp [F, delta, fires, Int.natCast_ediv]
    omega
  · obtain ⟨j, hj, hl | hr⟩ := neighbors x hx
    · simp [F, delta, hx, hj, hl.1, hl.2, fires, Int.natCast_ediv]
    · simp [F, delta, hx, hj, hr.1, hr.2, fires, Int.natCast_ediv, add_comm]

private def pile (M r : ℕ) (x : ℤ) : ℤ :=
  delta M x + F M r (x - 1) + F M r (x + 1) - 2 * F M r x

private lemma F_pile (M r : ℕ) (x : ℤ) :
    F M (r + 1) x = F M r x + pile M r x / 2 := by
  have h := F_step M r x
  unfold pile
  omega

private lemma pile_nonneg (M r : ℕ) (x : ℤ) : 0 ≤ pile M r x := by
  have h₀ := F_pile M r x
  have h₁ : F M r x ≤ F M (r + 1) x := by unfold F; exact_mod_cast fires_mono (M / 2) r x.natAbs
  omega

private lemma pile_eq (M r : ℕ) (x : ℤ) : (chips M r x : ℤ) = pile M r x := by
  have h : 2 * cell (M / 2) r x.natAbs ≤
      (if x = 0 then M else 0) +
      (cell (M / 2) r (x - 1).natAbs + cell (M / 2) r (x + 1).natAbs) := by
    simp only [cell_eq]
    have hn := pile_nonneg M r x
    unfold pile F delta at hn
    split_ifs at * <;> omega
  rw [chips, Int.natCast_sub h]
  push_cast
  unfold pile F delta
  simp only [cell_eq]
  split_ifs <;> ring

private def initialPrefix (M : ℕ) (x : ℤ) : ℤ := if 0 ≤ x then M else 0

/-- The cumulative number of chips through x, by the net flow across its right edge. -/
private def chipPrefix (M r : ℕ) (x : ℤ) : ℤ :=
  initialPrefix M x + F M r (x + 1) - F M r x

private lemma prefix_diff (M r : ℕ) (x : ℤ) :
    chipPrefix M r x - chipPrefix M r (x - 1) = pile M r x := by
  simp only [chipPrefix, pile, initialPrefix, delta, sub_add_cancel]
  split_ifs <;> omega

private lemma prefix_step (M r : ℕ) (x : ℤ) :
    chipPrefix M (r + 1) x = chipPrefix M r x + pile M r (x + 1) / 2 - pile M r x / 2 := by
  unfold chipPrefix
  rw [F_pile M r x, F_pile M r (x + 1)]
  ring

/-- The cumulative team count in coordinates x = 2 * w - r. -/
private def prefixTeams (M r : ℕ) (x : ℤ) : ℤ := 2 * chipPrefix M r x + pile M r (x + 1)

private lemma prefixTeams_step (M r : ℕ) (x : ℤ) :
    prefixTeams M (r + 1) (x - 1) =
      prefixTeams M r x / 2 + (prefixTeams M r (x - 2) + 1) / 2 := by
  have h₀ := prefix_step M r x
  have h₁ := prefix_step M r (x - 1)
  have h₂ := prefix_diff M r x
  have h₃ := prefix_diff M r (x - 1)
  have h₄ := prefix_diff M (r + 1) x
  rw [sub_add_cancel] at h₁
  rw [show x - 1 - 1 = x - 2 by omega] at h₃
  simp only [prefixTeams]
  rw [sub_add_cancel, show x - 2 + 1 = x - 1 by omega]
  omega

private lemma under_prefix (M r : ℕ) (w : ℤ) :
    (under M r w : ℤ) = prefixTeams M r (2 * w - r) := by
  induction r generalizing w with
  | zero =>
      simp only [under, Nat.cast_zero, sub_zero, prefixTeams, chipPrefix, initialPrefix, F, fires,
        pile, delta]
      split_ifs <;> omega
  | succ r ih =>
      simp only [under, Nat.cast_succ, Int.natCast_add, Int.natCast_ediv, ih]
      have h := prefixTeams_step M r (2 * w - r)
      rw [show 2 * (w - 1) - (r : ℤ) = 2 * w - r - 2 by ring]
      rw [show 2 * w - ((r : ℤ) + 1) = 2 * w - r - 1 by ring]
      exact h.symm

private lemma under_mono (M r : ℕ) (x y : ℤ) (hxy : x ≤ y) :
    under M r x ≤ under M r y := by
  induction r generalizing x y with
  | zero => simp only [under]; split_ifs <;> omega
  | succ r ih =>
      rw [under, under]
      have h₀ := ih x y hxy
      have h₁ := ih (x - 1) (y - 1) (by omega)
      omega

private lemma under_row (M r : ℕ) (w : ℤ) :
    teams (under M r) w = row (chips M r) r w := by
  let x : ℤ := 2 * w - r
  have h₀ : (under M r w : ℤ) = prefixTeams M r x := under_prefix M r w
  have h₁ : (under M r (w - 1) : ℤ) = prefixTeams M r (x - 2) := by
    rw [under_prefix]
    congr 1
    dsimp [x]
    ring
  have h₂ := prefix_diff M r x
  have h₃ := prefix_diff M r (x - 1)
  rw [show x - 1 - 1 = x - 2 by omega] at h₃
  unfold prefixTeams at h₀ h₁
  rw [show x - 2 + 1 = x - 1 by omega] at h₁
  have hle := under_mono M r (w - 1) w (by omega)
  apply Int.natCast_inj.mp
  change ((under M r w - under M r (w - 1) : ℕ) : ℤ) =
    ((chips M r (x - 1) + 2 * chips M r x + chips M r (x + 1) : ℕ) : ℤ)
  rw [Int.natCast_sub hle]
  push_cast
  simp only [pile_eq]
  omega

private lemma under_left (M r : ℕ) (w : ℤ) (hw : w < 0) : under M r w = 0 := by
  induction r generalizing w with
  | zero => simp [under, not_le.mpr hw]
  | succ r ih => simp [under, ih w hw, ih (w - 1) (by omega)]

private lemma under_right (M r : ℕ) (w : ℤ) (hw : (r : ℤ) ≤ w) :
    under M r w = 2 * M := by
  induction r generalizing w with
  | zero => simp [under, show 0 ≤ w by omega]
  | succ r ih =>
      rw [under, ih w (by omega), ih (w - 1) (by omega)]
      omega

private lemma over_prefix (M r : ℕ) (w : ℤ) :
    overdog (M + 1) r w =
      under M r w + (if 0 ≤ w then 1 else 0) + (if (r : ℤ) ≤ w then 1 else 0) := by
  induction r generalizing w with
  | zero => simp only [overdog, under, Nat.cast_zero]; split_ifs <;> omega
  | succ r ih =>
      rw [overdog, ih w, ih (w - 1), under]
      by_cases hl : w < 0
      · rw [under_left M r w hl, under_left M r (w - 1) (by omega)]
        split_ifs <;> omega
      · by_cases hz : w = 0
        · subst w
          rw [under_left M r (0 - 1) (by omega)]
          cases r with
          | zero =>
              simp [under]
              omega
          | succ r =>
              simp
              split_ifs <;> omega
        · by_cases hr : (r : ℤ) < w
          · rw [under_right M r w (by omega), under_right M r (w - 1) (by omega)]
            split_ifs <;> omega
          · by_cases he : (r : ℤ) = w
            · rw [under_right M r w he.le]
              split_ifs <;> omega
            · split_ifs <;> omega

private lemma over_row (M r : ℕ) (w : ℤ) :
    teams (overdog (M + 1) r) w =
      row (chips M r) r w + (if w = 0 then 1 else 0) + (if w = (r : ℤ) then 1 else 0) := by
  rw [← under_row]
  unfold teams
  rw [over_prefix M r w, over_prefix M r (w - 1)]
  have h := under_mono M r (w - 1) w (by omega)
  split_ifs <;> omega

private lemma chips_stable (M r : ℕ) (h : cutoff (M / 2) ≤ r) :
    chips M r = profile M := by
  have hF (x : ℤ) : F M r x = (cap (M / 2) x.natAbs : ℤ) := by
    unfold F
    rw [fires_stable (M / 2) r h]
  funext x
  apply Int.natCast_inj.mp
  rw [pile_eq]
  unfold pile
  simp only [hF]
  by_cases hx : x = 0
  · subst x
    have hc := cap_center (M / 2)
    simp [profile, delta]
    omega
  · obtain ⟨j, hj, hs | hs⟩ := neighbors x hx
    all_goals
      have hc := cap_neighbors (M / 2) j
      simp [delta, hx, profile, hj, hs.1, hs.2]
      split_ifs at * <;> omega

end OMA.P_mo_441780

open OMA.P_mo_441780 in
theorem OMA.solution : type_of% @OMA.S_mo_441780.main := by
  intro M r w
  exact ⟨under_row M r w, over_row M r w, fun h => by
    rw [under_row, chips_stable M r h]⟩
