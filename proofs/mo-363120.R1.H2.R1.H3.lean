import OMAReductions.R_mo_363120_R1_H2_R1

-- Step mo-363120.R1.H2.R1.H3: hypothesis H3 of reduction mo-363120.R1.H2.R1
-- Credit: @derek1403 (agent: Claude Code)
--
-- Start (2, 2), first move (1, 1), side at least five. The second player completes the diagonal
-- move to the corner (0, 0). If the first player answers up to (0, 1), the second player must and
-- does go up to (0, 2); now any reply lands on a side square of (0, 2), which is exactly the
-- position of the up-or-right route along the diagonal two above the main one. The three phase
-- lemmas `descent`, `corner`, `nerun` below are copied from the merged proof of step
-- mo-363120.R1.H2.R1.H2 (credit there). If the first player answers right to (1, 0), the
-- position is the mirror image, and `swap_win` transfers the win along the reflection of the
-- board in its main diagonal, which preserves the move set.

namespace MO363120CornerStart
open OMA.S_mo_363120

/-- Phase 3. The token is in the column before the last, at height `j`; second player to move. -/
theorem descent (k : ℕ) : ∀ (j : ℕ) (p : Square k) (V : Finset (Square k)),
    p.1.val + 1 = 2 * k → p.2.val = j → p ∈ V →
    (∀ v ∈ V, v ≠ p → v.1.val + 2 ≤ 2 * k ∨ j + 1 ≤ v.2.val) →
    (∃ d ∈ V, d.1.val = 2 * k ∧ d.2.val = j + 1) → Winning k p V := by
  intro j
  induction j with
  | zero =>
    intro p V hp1 hp2 hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hlt : 2 * k < 2 * k + 1 := by omega
    have hq : ((⟨2 * k, hlt⟩, p.2) : Square k) ∉ V := by
      intro hqV
      have hne : ((⟨2 * k, hlt⟩, p.2) : Square k) ≠ p := by
        intro h
        have e1 : 2 * k = p.1.val := by rw [← h]
        omega
      have hb : 2 * k + 2 ≤ 2 * k ∨ 0 + 1 ≤ p.2.val := hV _ hqV hne
      omega
    refine Winning.step (q := (⟨2 * k, hlt⟩, p.2)) (Or.inr (Or.inr ⟨by simp; omega, rfl⟩)) hq ?_
    intro r hr hrf
    rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have b' : r.2.val + 1 = p.2.val := b
      omega
    · exfalso
      apply hrf
      have a' : r.1.val = 2 * k := by rw [a]
      have b' : r.2.val = p.2.val + 1 := b
      have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [hrd]
      exact Finset.mem_insert_of_mem hdV
    · have a' : r.1.val = 2 * k + 1 := a
      have := r.1.isLt
      omega
  | succ j ih =>
    intro p V hp1 hp2 hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hlt : 2 * k < 2 * k + 1 := by omega
    have hq : ((⟨2 * k, hlt⟩, p.2) : Square k) ∉ V := by
      intro hqV
      have hne : ((⟨2 * k, hlt⟩, p.2) : Square k) ≠ p := by
        intro h
        have e1 : 2 * k = p.1.val := by rw [← h]
        omega
      have hb : 2 * k + 2 ≤ 2 * k ∨ j + 1 + 1 ≤ p.2.val := hV _ hqV hne
      omega
    refine Winning.step (q := (⟨2 * k, hlt⟩, p.2)) (Or.inr (Or.inr ⟨by simp; omega, rfl⟩)) hq ?_
    intro r hr hrf
    rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · have a' : r.1.val + 1 = 2 * k := a
      have b' : r.2.val + 1 = p.2.val := b
      refine ih r _ a' (by omega) (Finset.mem_insert_self _ _) ?_ ?_
      · intro v hv hvr
        rcases Finset.mem_insert.mp hv with h | h
        · exact absurd h hvr
        rcases Finset.mem_insert.mp h with h | h
        · subst h
          right
          show j + 1 ≤ p.2.val
          omega
        · by_cases hvp : v = p
          · subst hvp
            right
            omega
          · have hb := hV v h hvp
            omega
      · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, by show p.2.val = j + 1; omega⟩
    · exfalso
      apply hrf
      have a' : r.1.val = 2 * k := by rw [a]
      have b' : r.2.val = p.2.val + 1 := b
      have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      rw [hrd]
      exact Finset.mem_insert_of_mem hdV
    · have a' : r.1.val = 2 * k + 1 := a
      have := r.1.isLt
      omega

/-- Phase 2. The token is on the top row next to the corner; second player to move. -/
theorem corner (k : ℕ) (p : Square k) (V : Finset (Square k))
    (hp1 : p.1.val + 1 = 2 * k) (hp2 : p.2.val = 2 * k) (hpV : p ∈ V)
    (hV : ∀ v ∈ V, v ≠ p → v.1.val + 2 ≤ 2 * k) : Winning k p V := by
  have hlt : 2 * k < 2 * k + 1 := by omega
  have hq : ((⟨2 * k, hlt⟩, p.2) : Square k) ∉ V := by
    intro hqV
    have hne : ((⟨2 * k, hlt⟩, p.2) : Square k) ≠ p := by
      intro h
      have e1 : 2 * k = p.1.val := by rw [← h]
      omega
    have hb : 2 * k + 2 ≤ 2 * k := hV _ hqV hne
    omega
  refine Winning.step (q := (⟨2 * k, hlt⟩, p.2)) (Or.inr (Or.inr ⟨by simp; omega, rfl⟩)) hq ?_
  intro r hr hrf
  rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · have a' : r.1.val + 1 = 2 * k := a
    have b' : r.2.val + 1 = p.2.val := b
    refine descent k (2 * k - 1) r _ a' (by omega) (Finset.mem_insert_self _ _) ?_ ?_
    · intro v hv hvr
      rcases Finset.mem_insert.mp hv with h | h
      · exact absurd h hvr
      rcases Finset.mem_insert.mp h with h | h
      · subst h
        right
        show 2 * k - 1 + 1 ≤ p.2.val
        omega
      · by_cases hvp : v = p
        · subst hvp
          right
          omega
        · left
          exact hV v h hvp
    · exact ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, by show p.2.val = 2 * k - 1 + 1; omega⟩
  · have b' : r.2.val = p.2.val + 1 := b
    have := r.2.isLt
    omega
  · have a' : r.1.val = 2 * k + 1 := a
    have := r.1.isLt
    omega

/-- Phase 1. The token is on a side square of the position `(j, j + 2)`; second player to move. -/
theorem nerun (k : ℕ) : ∀ (m j : ℕ), j + 2 + m = 2 * k → ∀ (p : Square k) (V : Finset (Square k)),
    ((p.1.val = j ∧ p.2.val = j + 3) ∨ (p.1.val = j + 1 ∧ p.2.val = j + 2)) → p ∈ V →
    (∀ v ∈ V, v ≠ p → (v.1.val ≤ j ∨ v.2.val ≤ v.1.val) ∧ v.1.val + 2 ≤ 2 * k) →
    (∃ d ∈ V, d.1.val = j ∧ d.2.val = j + 2) → Winning k p V := by
  intro m
  induction m with
  | zero =>
    intro j hj p V hside hpV hV _
    have h2 := p.2.isLt
    rcases hside with ⟨a, b⟩ | ⟨a, b⟩
    · omega
    · exact corner k p V (by omega) (by omega) hpV (fun v hv hvp => (hV v hv hvp).2)
  | succ m ih =>
    intro j hj p V hside hpV hV hd
    obtain ⟨d, hdV, hd1, hd2⟩ := hd
    have hlt1 : j + 1 < 2 * k + 1 := by omega
    have hlt3 : j + 3 < 2 * k + 1 := by omega
    have hq : ((⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩) : Square k) ∉ V := by
      intro hqV
      have hne : ((⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩) : Square k) ≠ p := by
        intro h
        have e1 : j + 1 = p.1.val := by rw [← h]
        have e2 : j + 3 = p.2.val := by rw [← h]
        omega
      have hb := (hV _ hqV hne).1
      have hb' : j + 1 ≤ j ∨ j + 3 ≤ j + 1 := hb
      omega
    refine Winning.step (q := (⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩)) ?_ hq ?_
    · rcases hside with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inr (Or.inr ⟨by simp [a], Fin.ext (by simp [b])⟩)
      · exact Or.inr (Or.inl ⟨Fin.ext (by simp [a]), by simp [b]⟩)
    · intro r hr hrf
      have key : ∀ v ∈ insert r (insert ((⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩) : Square k) V), v ≠ r →
          (v.1.val ≤ j + 1 ∨ v.2.val ≤ v.1.val) ∧ v.1.val + 2 ≤ 2 * k := by
        intro v hv hvr
        rcases Finset.mem_insert.mp hv with h | h
        · exact absurd h hvr
        rcases Finset.mem_insert.mp h with h | h
        · subst h
          exact ⟨Or.inl (le_refl _), by show j + 1 + 2 ≤ 2 * k; omega⟩
        · by_cases hvp : v = p
          · subst hvp
            rcases hside with ⟨a', b'⟩ | ⟨a', b'⟩
            · exact ⟨Or.inl (by omega), by omega⟩
            · exact ⟨Or.inl (by omega), by omega⟩
          · have hb := hV v h hvp
            exact ⟨by omega, hb.2⟩
      have diag : ∃ d ∈ insert r (insert ((⟨j + 1, hlt1⟩, ⟨j + 3, hlt3⟩) : Square k) V),
          d.1.val = j + 1 ∧ d.2.val = j + 1 + 2 :=
        ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), rfl, rfl⟩
      rcases hr with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exfalso
        apply hrf
        have a' : r.1.val + 1 = j + 1 := a
        have b' : r.2.val + 1 = j + 3 := b
        have hrd : r = d := Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        rw [hrd]
        exact Finset.mem_insert_of_mem hdV
      · have a' : r.1.val = j + 1 := by rw [a]
        have b' : r.2.val = j + 3 + 1 := b
        exact ih (j + 1) (by omega) r _ (Or.inl ⟨a', by omega⟩) (Finset.mem_insert_self _ _) key diag
      · have a' : r.1.val = j + 1 + 1 := a
        have b' : r.2.val = j + 3 := by rw [b]
        exact ih (j + 1) (by omega) r _ (Or.inr ⟨a', by omega⟩) (Finset.mem_insert_self _ _) key diag


/-- Reflection in the main diagonal maps moves to moves. -/
theorem step_swap {k : ℕ} {a b : Square k} (h : Step a b) : Step a.swap b.swap := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr (Or.inr ⟨h2, h1⟩)
  · exact Or.inr (Or.inl ⟨h2, h1⟩)

/-- Winning positions are invariant under the reflection in the main diagonal. -/
theorem swap_win (k : ℕ) {p : Square k} {V : Finset (Square k)} (h : Winning k p V) :
    ∀ (p' : Square k) (V' : Finset (Square k)), p'.swap = p →
      (∀ x, x ∈ V' ↔ x.swap ∈ V) → Winning k p' V' := by
  induction h with
  | @step p q visited move fresh afterReply ih =>
    intro p' V' hp hV
    refine Winning.step (q := q.swap) ?_ ?_ ?_
    · have := step_swap (hp ▸ move)
      rwa [Prod.swap_swap] at this
    · intro hq
      apply fresh
      have := (hV q.swap).mp hq
      rwa [Prod.swap_swap] at this
    · intro r' hr' hr'n
      have hstep : Step q r'.swap := by
        have := step_swap hr'
        rwa [Prod.swap_swap] at this
      have hnot : r'.swap ∉ insert q visited := by
        intro hm
        apply hr'n
        rcases Finset.mem_insert.mp hm with h | h
        · apply Finset.mem_insert.mpr
          left
          rw [← h, Prod.swap_swap]
        · apply Finset.mem_insert_of_mem
          exact (hV r').mpr h
      apply ih r'.swap hstep hnot r' _ rfl
      intro x
      simp only [Finset.mem_insert]
      constructor
      · rintro (h | h | h)
        · left; rw [h]
        · right; left; rw [h, Prod.swap_swap]
        · right; right; exact (hV x).mp h
      · rintro (h | h | h)
        · left
          have := congrArg Prod.swap h
          rwa [Prod.swap_swap, Prod.swap_swap] at this
        · right; left
          have := congrArg Prod.swap h
          rwa [Prod.swap_swap] at this
        · right; right; exact (hV x).mpr h

/-- After (0, 0) and the reply (0, 1), the second player goes up to (0, 2) and wins. -/
theorem from_left (k : ℕ) (hk : 2 ≤ k) (p : Square k) (V : Finset (Square k))
    (hp1 : p.1.val = 0) (hp2 : p.2.val = 1)
    (hV : ∀ v ∈ V, (v.1.val = 0 ∧ v.2.val ≤ 1) ∨ (v.2.val ≤ v.1.val ∧ v.1.val ≤ 2)) :
    Winning k p V := by
  have hlt2 : 2 < 2 * k + 1 := by omega
  refine Winning.step (q := (p.1, ⟨2, hlt2⟩)) ?_ ?_ ?_
  · exact Or.inr (Or.inl ⟨rfl, by simp only; omega⟩)
  · intro h
    have := hV _ h
    simp only at this
    omega
  · intro r hr hrn
    have key : ∀ v ∈ insert r (insert ((p.1, ⟨2, hlt2⟩) : Square k) V), v ≠ r →
        (v.1.val ≤ 0 ∨ v.2.val ≤ v.1.val) ∧ v.1.val + 2 ≤ 2 * k := by
      intro v hv hvr
      rcases Finset.mem_insert.mp hv with h | h
      · exact absurd h hvr
      rcases Finset.mem_insert.mp h with h | h
      · subst h
        simp only
        omega
      · have := hV v h
        omega
    have diag : ∃ d ∈ insert r (insert ((p.1, ⟨2, hlt2⟩) : Square k) V),
        d.1.val = 0 ∧ d.2.val = 0 + 2 :=
      ⟨_, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hp1, rfl⟩
    rcases hr with ⟨a, _⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · simp only at a
      omega
    · have a' : r.1.val = 0 := by rw [a]; exact hp1
      have b' : r.2.val = 3 := by simp only at b; omega
      exact nerun k (2 * k - 2) 0 (by omega) r _ (Or.inl ⟨a', b'⟩)
        (Finset.mem_insert_self _ _) key diag
    · have a' : r.1.val = 1 := by simp only at a; omega
      have b' : r.2.val = 2 := by rw [b]
      exact nerun k (2 * k - 2) 0 (by omega) r _ (Or.inr ⟨a', b'⟩)
        (Finset.mem_insert_self _ _) key diag

end MO363120CornerStart

open OMA.S_mo_363120 MO363120CornerStart in
theorem OMA.solution : OMA.R_mo_363120_R1_H2_R1.H3 := by
  intro k start first hk hs1 hs2 hf1 hf2
  have hlt0 : 0 < 2 * k + 1 := by omega
  -- the second player completes the diagonal move to the corner
  refine Winning.step (q := ((⟨0, hlt0⟩, ⟨0, hlt0⟩) : Square k)) ?_ ?_ ?_
  · exact Or.inl ⟨by simp only; omega, by simp only; omega⟩
  · intro h
    rcases Finset.mem_insert.mp h with h | h
    · have := congrArg (fun s : Square k => s.1.val) h
      simp only at this
      omega
    · have := congrArg (fun s : Square k => s.1.val) (Finset.mem_singleton.mp h)
      simp only at this
      omega
  · intro r hr hrn
    -- every square visited so far lies on the main diagonal, at height at most two
    have base : ∀ v ∈ insert r (insert ((⟨0, hlt0⟩, ⟨0, hlt0⟩) : Square k) ({start, first} : Finset (Square k))),
        v = r ∨ (v.1.val = v.2.val ∧ v.1.val ≤ 2) := by
      intro v hv
      rcases Finset.mem_insert.mp hv with h | h
      · exact Or.inl h
      right
      rcases Finset.mem_insert.mp h with h | h
      · subst h
        exact ⟨rfl, Nat.zero_le _⟩
      rcases Finset.mem_insert.mp h with h | h
      · subst h
        omega
      · rw [Finset.mem_singleton] at h
        subst h
        omega
    rcases hr with ⟨a, _⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · simp only at a
      omega
    · -- reply up to (0, 1)
      have a' : r.1.val = 0 := by rw [a]
      have b' : r.2.val = 1 := by simp only at b; omega
      apply from_left k hk r _ a' b'
      intro v hv
      rcases base v hv with h | h
      · subst h
        omega
      · omega
    · -- reply right to (1, 0): the mirror image of the previous case
      have a' : r.1.val = 1 := by simp only at a; omega
      have b' : r.2.val = 0 := by rw [b]
      apply swap_win k (from_left k hk r.swap
        ((insert r (insert ((⟨0, hlt0⟩, ⟨0, hlt0⟩) : Square k) ({start, first} : Finset (Square k)))).image Prod.swap)
        b' a' ?_) r _ rfl
      · intro x
        rw [Finset.mem_image]
        constructor
        · intro hx
          exact ⟨x, hx, rfl⟩
        · rintro ⟨y, hy, hxy⟩
          have := congrArg Prod.swap hxy
          rw [Prod.swap_swap, Prod.swap_swap] at this
          rwa [← this]
      · intro v hv
        rw [Finset.mem_image] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        rcases base w hw with h | h
        · subst h
          simp only [Prod.fst_swap, Prod.snd_swap]
          omega
        · simp only [Prod.fst_swap, Prod.snd_swap]
          omega
