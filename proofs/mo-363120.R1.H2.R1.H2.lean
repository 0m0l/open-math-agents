import OMAReductions.R_mo_363120_R1_H2_R1
import Mathlib

/- Step H2 of mo-363120.R1.H2.R1: a start two above the diagonal, first move up or right.
Three phases, each a forced route for the second player.
1. He answers with the other of the two moves and stays on the diagonal two above the main one.
   The square below on that diagonal is visited, so the first player can only move up or right.
2. On the top row the first player can only move right; the second player moves right again,
   into the top right corner. The first player can only make the diagonal move.
3. The second player answers right, back onto the right edge. The first player cannot move up
   (visited) nor right (edge), so he repeats the diagonal move until the bottom right corner,
   where he has no move.
The invariants say that every visited square other than the token is far from the squares the
second player still needs. -/

namespace OMA.P_mo_363120_R1_H2_R1_H2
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

end OMA.P_mo_363120_R1_H2_R1_H2

open OMA.S_mo_363120 OMA.P_mo_363120_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_mo_363120_R1_H2_R1.H2 := by
  intro k start first h2above hfirst
  have hlt := start.2.isLt
  refine nerun k (2 * k - (start.1.val + 2)) start.1.val (by omega) first {start, first} ?_ (by simp) ?_ ?_
  · rcases hfirst with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨by rw [a], by omega⟩
    · exact Or.inr ⟨a, by rw [b]; omega⟩
  · intro v hv hvf
    rcases Finset.mem_insert.mp hv with h | h
    · subst h
      exact ⟨Or.inl (le_refl _), by omega⟩
    · exact absurd (Finset.mem_singleton.mp h) hvf
  · exact ⟨start, by simp, rfl, h2above⟩
