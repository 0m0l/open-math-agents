import OMAReductions.R_oeis_a322605_R2

-- uses `next_eq`, `ulamL_12` and `mem_ulamBelow44_isUlam` by @pasta-paul (reductions/oeis-a322605.R2.lean)
namespace OMA.F1A322605
open OMA.S_oeis_a322605 OMA.R_oeis_a322605_R2

def L14 : List ℕ := [1, 2, 3, 4, 6, 8, 11, 13, 16, 18, 26, 28, 36, 38]

/-- Shape invariant: the head is largest and the second entry bounds the rest. -/
def J (l : List ℕ) : Prop := ∃ h s t, l = h :: s :: t ∧ 0 < s ∧ s < h ∧ ∀ x ∈ s :: t, x ≤ s

theorem reps_top (h s : ℕ) (t : List ℕ) (hs : s < h) (ht : ∀ x ∈ s :: t, x ≤ s) :
    reps (h :: s :: t) (h + s) = 1 := by
  unfold reps
  rw [Finset.card_eq_one]
  refine ⟨(s, h), ?_⟩
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product, List.mem_toFinset, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_, hy⟩, hxy, hsum⟩
    rcases List.mem_cons.1 hy with rfl | hy'
    · exact ⟨by omega, rfl⟩
    · have := ht y hy'
      omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨by simp, by simp⟩, hs, by omega⟩

theorem next_gt (l : List ℕ) (hJ : J l) : l.headD 0 < next l ∧ J (next l :: l) := by
  obtain ⟨h, s, t, rfl, hs0, hs, ht⟩ := hJ
  have hmem : h + s ∈ {p : ℕ | (h :: s :: t).headD 0 < p ∧ reps (h :: s :: t) p = 1} :=
    ⟨by simp only [List.headD_cons]; omega, reps_top h s t hs ht⟩
  have hn : next (h :: s :: t) ∈ {p : ℕ | (h :: s :: t).headD 0 < p ∧ reps (h :: s :: t) p = 1} :=
    Nat.sInf_mem ⟨_, hmem⟩
  have hlt : h < next (h :: s :: t) := by simpa only [List.headD_cons] using hn.1
  refine ⟨by simpa only [List.headD_cons] using hlt, next (h :: s :: t), h, s :: t, rfl, by omega, hlt, ?_⟩
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx'
  · exact le_refl _
  · have := ht x hx'
    omega

theorem next_13 : next [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] = 47 := by
  refine next_eq [38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] 47 ⟨by norm_num, ?_⟩ ?_
  · unfold reps; decide +kernel
  · unfold reps; decide +kernel

theorem late (k : ℕ) (hk : 13 ≤ k) :
    J (ulamL k) ∧ 47 ≤ (ulamL k).headD 0 ∧ ∀ x ∈ ulamL k, x < 44 → x ∈ L14 := by
  induction k, hk using Nat.le_induction with
  | base =>
    have h13 : ulamL 13 = [47, 38, 36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1] := by
      show next (ulamL 12) :: ulamL 12 = _
      rw [ulamL_12, next_13]
    rw [h13]
    exact ⟨⟨47, 38, [36, 28, 26, 18, 16, 13, 11, 8, 6, 4, 3, 2, 1], rfl, by norm_num, by norm_num,
      by decide⟩, by decide, by decide⟩
  | succ k hk ih =>
    obtain ⟨hJ, hh, hold⟩ := ih
    obtain ⟨hlt, hJ'⟩ := next_gt _ hJ
    show J (next (ulamL k) :: ulamL k) ∧ 47 ≤ (next (ulamL k) :: ulamL k).headD 0 ∧
      ∀ x ∈ next (ulamL k) :: ulamL k, x < 44 → x ∈ L14
    refine ⟨hJ', by simp only [List.headD_cons]; omega, ?_⟩
    intro x hx hx44
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · exact hold x hx' hx44

theorem early (k : ℕ) (hk : k ≤ 12) : ∀ x ∈ ulamL k, x < 44 → x ∈ L14 := by
  interval_cases k <;>
    simp only [ulamL_0, ulamL_1, ulamL_2, ulamL_3, ulamL_4, ulamL_5, ulamL_6, ulamL_7,
      ulamL_8, ulamL_9, ulamL_10, ulamL_11, ulamL_12] <;> decide

theorem ulam_lt44 (u : ℕ) (hu : u < 44) : IsUlam u ↔ u ∈ L14 := by
  constructor
  · rintro ⟨k, hk⟩
    by_cases h : k ≤ 12
    · exact early k h u hk hu
    · exact (late k (by omega)).2.2 u hk hu
  · intro h
    exact mem_ulamBelow44_isUlam u h

theorem P_iff (k : ℕ) (hk : k ≤ 44) :
    P k ↔ ((∃ u ∈ L14, k ≤ 2 * u ∧ u < k) ∧
      ∀ u ∈ L14, k ≤ 2 * u → u < k → (k - u) ∈ L14) := by
  unfold P
  constructor
  · rintro ⟨⟨u, hu, h1, h2⟩, hall⟩
    refine ⟨⟨u, (ulam_lt44 u (by omega)).1 hu, h1, h2⟩, fun v hv h1 h2 => ?_⟩
    exact (ulam_lt44 (k - v) (by omega)).1 (hall v ((ulam_lt44 v (by omega)).2 hv) h1 h2)
  · rintro ⟨⟨u, hu, h1, h2⟩, hall⟩
    refine ⟨⟨u, (ulam_lt44 u (by omega)).2 hu, h1, h2⟩, fun v hv h1 h2 => ?_⟩
    exact (ulam_lt44 (k - v) (by omega)).2 (hall v ((ulam_lt44 v (by omega)).1 hv) h1 h2)

theorem H1_holds : OMA.R_oeis_a322605_R2.H1 := by
  intro k hk
  rw [P_iff k hk]
  revert k
  decide +kernel

end OMA.F1A322605

theorem OMA.solution : OMA.R_oeis_a322605_R2.H1 := OMA.F1A322605.H1_holds
