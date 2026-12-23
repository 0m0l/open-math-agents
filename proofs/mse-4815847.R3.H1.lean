import OMAReductions.R_mse_4815847_R3

/-! The symmetry-axis argument is credited to @bigdegenenergy. -/

open OMA.S_mse_4815847 (entries side)
open scoped BigOperators

private lemma entry_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ entries N ↔ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 + 1 ≤ p.1 := by
  simp only [entries, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff]
  omega

private def reflectEntry (p : ℕ × ℕ) : ℕ × ℕ := (p.1, p.1 - p.2)

private lemma reflection_sum_lt {N : ℕ} (hN : 2 ≤ N) (f : ℕ × ℕ → ℝ)
    (hcenter : 0 < f (2, 1))
    (hpair : ∀ p ∈ entries N, f p + f (reflectEntry p) = 2 * f (2, 1)) :
    ∑ p ∈ (entries N).filter (fun p => f p < 0), Nat.choose p.1 p.2 <
      ∑ p ∈ (entries N).filter (fun p => 0 < f p), Nat.choose p.1 p.2 := by
  classical
  let s := (entries N).filter (fun p => f p < 0)
  let t := (entries N).filter (fun p => 0 < f p)
  let u := s.image reflectEntry
  let w : ℕ × ℕ → ℕ := fun p => Nat.choose p.1 p.2
  have hsub : u ⊆ t := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hpE, hpN⟩ := Finset.mem_filter.mp hp
    have h := entry_iff.mp hpE
    have hh := hpair p hpE
    apply Finset.mem_filter.mpr
    constructor
    · apply entry_iff.mpr
      dsimp [reflectEntry]
      omega
    · linarith
  have hmissing : (2, 1) ∉ u := by
    intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
    have h₁ : p.1 = 2 := congrArg Prod.fst he
    have h₂ : p.1 - p.2 = 1 := congrArg Prod.snd he
    obtain ⟨hpE, hpN⟩ := Finset.mem_filter.mp hp
    have h₃ : p.2 = 1 := by omega
    have he' : p = (2, 1) := Prod.ext h₁ h₃
    rw [he'] at hpN
    exact (not_lt_of_gt hcenter) hpN
  have hc : (2, 1) ∈ t := Finset.mem_filter.mpr
    ⟨entry_iff.mpr ⟨hN, by decide, by decide⟩, hcenter⟩
  have hs : ∑ p ∈ s, w p = ∑ p ∈ u, w p := by
    apply Finset.sum_bij (fun p _ => reflectEntry p)
    · intro p hp
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    · intro p hp q hq he
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      change p.1 = q.1 at h₁
      change p.1 - p.2 = q.1 - q.2 at h₂
      have hp' := (entry_iff.mp (Finset.mem_filter.mp hp).1).2.2
      have hq' := (entry_iff.mp (Finset.mem_filter.mp hq).1).2.2
      exact Prod.ext h₁ (by omega)
    · intro q hq
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp hq
      exact ⟨p, hp, he⟩
    · intro p hp
      have hp' := (entry_iff.mp (Finset.mem_filter.mp hp).1).2.2
      exact (Nat.choose_symm (by omega : p.2 ≤ p.1)).symm
  have hi : insert (2, 1) u ⊆ t := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact hc
    · exact hsub hp
  have hle : ∑ p ∈ insert (2, 1) u, w p ≤ ∑ p ∈ t, w p :=
    Finset.sum_le_sum_of_subset hi
  rw [Finset.sum_insert hmissing] at hle
  have hw : 0 < w (2, 1) := by decide
  change (∑ p ∈ s, w p) < ∑ p ∈ t, w p
  omega

theorem OMA.solution : OMA.R_mse_4815847_R3.H1 := by
  classical
  intro N hN a b c hb havoid
  subst b
  have hc : side a (-2 * a) c (2, 1) = c := by
    unfold side
    norm_num
    ring
  have he : (2, 1) ∈ entries N := entry_iff.mpr ⟨hN, by decide, by decide⟩
  have hn := havoid (2, 1) he
  rw [hc] at hn
  have hp : ∀ p ∈ entries N,
      side a (-2 * a) c p + side a (-2 * a) c (reflectEntry p) = 2 * c := by
    intro p h
    have hk : p.2 ≤ p.1 := by have := (entry_iff.mp h).2.2; omega
    simp only [side, reflectEntry, Nat.cast_sub hk]
    ring
  rcases lt_or_gt_of_ne hn with h | h
  · have hlt := reflection_sum_lt hN (fun p => -side a (-2 * a) c p)
        (by rw [hc]; linarith) (by intro p hmem; rw [hc]; linarith [hp p hmem])
    simpa only [neg_lt_zero, Left.neg_pos_iff] using hlt.ne
  · have hlt := reflection_sum_lt hN (side a (-2 * a) c)
        (hc.symm ▸ h) (by intro p hmem; rw [hc]; exact hp p hmem)
    exact hlt.ne.symm
