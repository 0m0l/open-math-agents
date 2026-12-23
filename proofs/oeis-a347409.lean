import OMAStatements.S_oeis_a347409
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic

open OMA.S_oeis_a347409

theorem OMA.solution : type_of% @OMA.S_oeis_a347409.main := fun k hk => by
  classical
  have uniq {n : ℕ} {s t : List Bool} (hs : Trace n s) (ht : Trace n t) : s = t := by
    induction hs generalizing t <;> cases ht <;> simp_all <;> solve_by_elim
  have ph {u : ℕ} {s : List Bool} (hu : 0 < u) (hs : Trace u s) (r : ℕ) :
      Trace (2 ^ r * u) (List.replicate r true ++ s) := by
    induction r with
    | zero => simpa using hs
    | succ r ih => rw [List.replicate_succ, List.cons_append, pow_succ', Nat.mul_assoc]; have hpos : 0 < 2 ^ r * u := Nat.mul_pos (by positivity) hu; exact Trace.half (by omega) (by omega) (by simpa using ih)
  have lh {s : List Bool} (h : (runStats s).1 = 0) (r : ℕ) :
      runStats (List.replicate r true ++ s) = (r, max r (runStats s).2) := by
    induction r with
    | zero => simp only [List.replicate_zero, List.nil_append, Nat.zero_max]; exact Prod.ext h rfl
    | succ r ih => simp [List.replicate_succ, runStats, ih, ← Nat.max_assoc]
  have pred {u : ℕ} (hu : 5 ≤ u) (hc : u % 3 ≠ 0) :
      ∃ v r : ℕ, 5 ≤ v ∧ v % 2 = 1 ∧ v % 3 ≠ 0 ∧ r ≤ 4 ∧ 3 * v + 1 = 2 ^ r * u := by
    rcases (by omega : u % 9 = 1 ∨ u % 9 = 2 ∨ u % 9 = 4 ∨ u % 9 = 5 ∨ u % 9 = 7 ∨ u % 9 = 8) with h | h | h | h | h | h
    · refine ⟨(16 * u - 1) / 3, 4, ?_⟩; norm_num; omega
    · refine ⟨(8 * u - 1) / 3, 3, ?_⟩; norm_num; omega
    · refine ⟨(4 * u - 1) / 3, 2, ?_⟩; norm_num; omega
    · refine ⟨(8 * u - 1) / 3, 3, ?_⟩; norm_num; omega
    · refine ⟨(16 * u - 1) / 3, 4, ?_⟩; norm_num; omega
    · refine ⟨(2 * u - 1) / 3, 1, ?_⟩; norm_num; omega
  have lt (b : ℕ) : ∃ u : ℕ, ∃ s : List Bool,
      (5 ≤ u ∧ u % 3 ≠ 0 ∧ Trace u s ∧ (runStats s).1 = 0 ∧ (runStats s).2 ≤ 4) ∧ b ≤ s.length := by
    induction b with
    | zero =>
      exact ⟨5, false :: (List.replicate 4 true ++ []),
        ⟨by decide, by decide, Trace.triple (by decide) (by decide) (ph (by decide : 0 < 1) Trace.stop 4), rfl, by decide⟩, Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨u, s, ⟨hu, hc, hv, hl, hm⟩, hlen⟩ := ih
      obtain ⟨v, r, hv', hodd, hc', hr, he⟩ := pred hu hc
      have tt := ph (by omega : 0 < u) hv r; rw [← he] at tt
      refine ⟨v, false :: (List.replicate r true ++ s), ⟨hv', hc', Trace.triple (by omega) hodd tt, rfl, ?_⟩, ?_⟩
      · change (runStats (List.replicate r true ++ s)).2 ≤ 4; rw [lh hl]; exact max_le hr hm
      · simp only [List.length_cons, List.length_append, List.length_replicate]; omega
  let sc (n : ℕ) : ℕ := if h : ∃ s, Trace n s then (Classical.choose h).length else 0
  have sceq {n : ℕ} {s : List Bool} (hs : Trace n s) : sc n = s.length := by
    simp only [sc, dif_pos (⟨s, hs⟩ : ∃ t, Trace n t)]; exact congrArg List.length (uniq (Classical.choose_spec _) hs)
  intro hfin
  obtain ⟨u, s, ⟨hu, _, hv, hl, hm⟩, hlen⟩ := lt (hfin.toFinset.sup sc + 1)
  have ht := ph (by omega : 0 < u) hv k
  have hb := Finset.le_sup (f := sc) (hfin.mem_toFinset.mpr ⟨_, ht, by rw [lh hl]; exact max_eq_left (hm.trans hk)⟩)
  rw [sceq ht, List.length_append, List.length_replicate] at hb; omega
