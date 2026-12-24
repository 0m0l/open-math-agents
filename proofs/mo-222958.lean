import OMAStatements.S_mo_222958
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_222958.main := by
  intro A _ j k hj hk hsup hcont
  have hs : StrictMono (fun n => j^[n] k) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero => simpa using hk
    | succ n ih =>
      simp only [Function.iterate_succ_apply'] at ih ⊢
      exact hj ih
  constructor
  · intro h
    have hc : OMA.S_mo_222958.CofinalSeq (fun n => j^[n] k) := by
      intro b
      by_contra hb
      push Not at hb
      have hbd : BddAbove (Set.range (fun n => j^[n] k)) := by
        refine ⟨b, ?_⟩
        rintro x ⟨n, rfl⟩
        exact (hb n).le
      obtain ⟨a, ha⟩ := hsup _ hs hbd
      have h1 := hcont _ a hs ha
      have h2 : IsLUB (Set.range (j ∘ fun n => j^[n] k)) a := by
        constructor
        · rintro x ⟨n, rfl⟩
          exact ha.1 ⟨n+1, Function.iterate_succ_apply' j n k⟩
        · intro c hc
          apply ha.2
          rintro x ⟨n, rfl⟩
          refine le_trans (hs.monotone (Nat.le_succ n)) ?_
          exact hc ⟨n, (Function.iterate_succ_apply' j n k).symm⟩
      have h3 : j a = a := h1.unique h2
      have h4 : j^[1] k ≤ a := ha.1 ⟨1, rfl⟩
      exact h ⟨a, lt_of_lt_of_le (by simpa using hk) h4, h3⟩
    refine ⟨hc, ?_⟩
    intro F
    induction F using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons b F hbF ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨m, hm⟩ := hc b
      refine ⟨max n (m+1), ?_⟩
      intro a ha
      rcases Finset.mem_cons.1 ha with rfl | ha
      · exact lt_of_le_of_lt hm (hs (lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_right _ _)))
      · exact lt_of_lt_of_le (hn a ha) (hs.monotone (le_max_left _ _))
  · rintro ⟨hc, -⟩ ⟨a, hka, hfix⟩
    have : ∀ n, j^[n] k < a := by
      intro n
      induction n with
      | zero => simpa using hka
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        have := hj ih
        rwa [hfix] at this
    obtain ⟨n, hn⟩ := hc a
    exact absurd (this n) (not_lt.2 hn)
