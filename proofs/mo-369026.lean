import OMAStatements.S_mo_369026
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.Lattice

namespace FiniteLex

variable {L : Type} [LinearOrder L]

private lemma interval {u v : L ×ₗ ℤ} (h : u ≤ v) :
    (Set.Icc u v).Finite ↔ (ofLex u).1 = (ofLex v).1 := by
  obtain ⟨⟨a, i⟩, rfl⟩ := toLex.surjective u
  obtain ⟨⟨b, j⟩, rfl⟩ := toLex.surjective v
  change _ ↔ a = b
  constructor
  · intro hf
    rcases Prod.Lex.toLex_le_toLex.mp h with hab | ⟨hab, _⟩
    · obtain ⟨m, hm⟩ := (hf.image (fun w => (ofLex w).2)).bddAbove
      let k := max i m + 1
      have hk : toLex (a, k) ∈ Set.Icc (toLex (a, i)) (toLex (b, j)) :=
        ⟨Prod.Lex.toLex_le_toLex.mpr (.inr ⟨rfl, show i ≤ k by unfold k; omega⟩),
         Prod.Lex.toLex_le_toLex.mpr (.inl hab)⟩
      have : k ≤ m := hm ⟨_, hk, rfl⟩
      unfold k at this
      omega
    · exact hab
  · rintro rfl
    apply ((Set.finite_Icc i j).image (fun n => toLex (a, n))).subset
    intro w
    obtain ⟨⟨c, k⟩, rfl⟩ := toLex.surjective w
    simp only [Set.mem_Icc, Prod.Lex.toLex_le_toLex]
    rintro ⟨hl, hr⟩
    have hac : a = c := le_antisymm (hl.elim LT.lt.le (fun e => e.1.le))
      (hr.elim LT.lt.le (fun e => e.1.le))
    subst c
    exact ⟨k, ⟨(hl.resolve_left (lt_irrefl a)).2, (hr.resolve_left (lt_irrefl a)).2⟩, rfl⟩

end FiniteLex

theorem OMA.solution : type_of% @OMA.S_mo_369026.main := by
  intro L inst
  constructor
  · intro u
    obtain ⟨⟨a, i⟩, rfl⟩ := toLex.surjective u
    constructor
    · refine ⟨toLex (a, i + 1), Prod.Lex.toLex_lt_toLex.mpr
        (.inr ⟨rfl, show i < i + 1 by omega⟩), ?_⟩
      intro w hw
      obtain ⟨⟨b, j⟩, rfl⟩ := toLex.surjective w
      simp only [Prod.Lex.toLex_lt_toLex] at hw
      apply Prod.Lex.toLex_le_toLex.mpr
      exact hw.imp_right fun h => ⟨h.1, Int.add_one_le_of_lt h.2⟩
    · refine ⟨toLex (a, i - 1), Prod.Lex.toLex_lt_toLex.mpr
        (.inr ⟨rfl, show i - 1 < i by omega⟩), ?_⟩
      intro w hw
      obtain ⟨⟨b, j⟩, rfl⟩ := toLex.surjective w
      simp only [Prod.Lex.toLex_lt_toLex] at hw
      apply Prod.Lex.toLex_le_toLex.mpr
      exact hw.imp_right fun h => ⟨h.1, Int.le_sub_one_of_lt h.2⟩
  · intro u v
    rcases le_total u v with h | h
    · rw [min_eq_left h, max_eq_right h, FiniteLex.interval h]
    · rw [min_eq_right h, max_eq_left h, FiniteLex.interval h, eq_comm]
