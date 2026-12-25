import OMAStatements.S_mo_509185
import Mathlib

open OMA.S_mo_509185

theorem OMA.solution : type_of% @OMA.S_mo_509185.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c
    have hbin := add_pow (-1 : ℤ) 1 c
    rw [show (-1 : ℤ) + 1 = 0 by norm_num] at hbin
    have hlhs : (∑ k ∈ Finset.range (c + 1), (-1 : ℤ) ^ k * (Nat.choose c k : ℤ)) =
        ∑ k ∈ Finset.range (c + 1), (-1 : ℤ) ^ k * 1 ^ (c - k) * (Nat.choose c k : ℤ) := by
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [hlhs, ← hbin]
    by_cases hc : c = 0
    · subst hc; simp
    · simp [hc, zero_pow hc]
  · intro R _ f g
    apply LinearMap.ext; intro r
    change f * (g * r) + g * -(f * r) = 0
    ring
  · intro R _ _ f g hf hreg
    constructor
    · intro a b hab
      have h2 : -(f * a) = -(f * b) := congrArg Prod.snd hab
      exact mul_left_cancel₀ hf (neg_injective h2)
    · ext ⟨a, b⟩
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨r, hr⟩
        have h1 : g * r = a := congrArg Prod.fst hr
        have h2 : -(f * r) = b := congrArg Prod.snd hr
        change f * a + g * b = 0
        rw [← h1, ← h2]; ring
      · intro h0
        change f * a + g * b = 0 at h0
        have heq : f * (-a) = g * b := by linear_combination -h0
        obtain ⟨r, hr⟩ := hreg (-a) b heq
        refine ⟨-r, ?_⟩
        apply Prod.ext
        · change g * (-r) = a
          have hfa : f * (g * (-r)) = f * a := by
            calc f * (g * (-r)) = -(g * (f * r)) := by ring
              _ = -(g * b) := by rw [← hr]
              _ = f * a := by linear_combination -h0
          exact mul_left_cancel₀ hf hfa
        · change -(f * (-r)) = b
          rw [mul_neg, neg_neg, ← hr]
  · intro r0 r1
    exact ⟨fun h => by subst h; simp, fun _ k hk => Nat.choose_pos hk⟩
  · intro K _
    dsimp only
    have hmul : ∀ x : ThickPt K, (TrivSqZeroExt.inr (R := K) (1 : K) : ThickPt K) * x = TrivSqZeroExt.inr x.fst :=
      fun x => TrivSqZeroExt.ext (by simp) (by simp [TrivSqZeroExt.snd_mul])
    refine ⟨?_, ?_, fun x => ?_⟩
    · intro h0
      have := congrArg TrivSqZeroExt.snd h0
      simp at this
    · exact TrivSqZeroExt.inr_mul_inr (R := K) (M := K) 1 1
    · rw [hmul x]
      constructor
      · intro h0
        have hx1 : x.fst = 0 := congrArg TrivSqZeroExt.snd h0
        refine ⟨TrivSqZeroExt.inl x.snd, ?_⟩
        rw [hmul]; exact TrivSqZeroExt.ext hx1 rfl
      · rintro ⟨y, rfl⟩
        rw [hmul y]; simp
