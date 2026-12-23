import OMAStatements.S_mo_304854
import Mathlib

-- Problem: mo-304854
-- Upstream: https://mathoverflow.net/questions/304854
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_304854

open OMA.S_mo_304854

lemma chain {A B C : Set ℕ} (h : AlmostSubset A B) (k : AlmostSubset B C) :
    AlmostSubset A C := by
  unfold AlmostSubset at *
  apply (h.union k).subset
  rintro x ⟨ha, hc⟩
  by_cases hb : x ∈ B
  · exact Or.inr ⟨hb, hc⟩
  · exact Or.inl ⟨ha, hb⟩

end OMA.Aux_mo_304854

open OMA.Aux_mo_304854

theorem OMA.solution : type_of% @OMA.S_mo_304854.main := by
  constructor
  · intro I' I J' J _ _ _ _ A B f g hf hg gap
    refine ⟨⟨fun i k h => gap.1 _ _ (f.strictMono h),
      fun j l h => gap.2.1 _ _ (g.strictMono h),
      fun i j => gap.2.2 (f i) (g j)⟩, ?_⟩
    constructor
    · rintro ⟨C, ha, hb⟩
      exact ⟨C, fun i => ha (f i), fun j => hb (g j)⟩
    · rintro ⟨C, ha, hb⟩
      refine ⟨C, ?_, ?_⟩
      · intro i
        obtain ⟨k, hk⟩ := hf i
        rcases hk.eq_or_lt with e | lt
        · rw [e]
          exact ha k
        · exact chain (gap.1 _ _ lt).1 (ha k)
      · intro j
        obtain ⟨l, hl⟩ := hg j
        rcases hl.eq_or_lt with e | lt
        · rw [e]
          exact hb l
        · exact chain (hb l) (gap.2.1 _ _ lt).1
  · rintro I₀ I J _ _ _ ⟨f⟩ none
    have impossible : ¬ ∃ (A : I → Set ℕ) (B : J → Set ℕ),
        OMA.S_mo_304854.IsPreGap A B := by
      rintro ⟨A, B, gap⟩
      exact none ⟨A ∘ f, B, fun i k h => gap.1 _ _ (f.strictMono h),
        gap.2.1, fun i j => gap.2.2 (f i) j⟩
    exact ⟨impossible, fun A B gap => (impossible ⟨A, B, gap⟩).elim⟩
