import OMAStatements.S_arxiv_2408_06233
import Mathlib

open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_2408_06233.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r₁ r₂ m hm
    unfold OMA.S_arxiv_2408_06233.beilinsonRank OMA.S_arxiv_2408_06233.kRank
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · rw [Finset.sum_eq_zero]
      · rw [if_neg (by omega), if_neg (by omega)]
      · intro i _
        rw [if_neg (by omega)]
    · rw [Finset.sum_eq_single (k+1)]
      · rw [if_pos (by omega)]
        split_ifs <;> omega
      · intro i _ hi
        rw [if_neg (by omega)]
      · intro h
        exact absurd (Finset.mem_range.2 (by omega)) h
  · intro K _ _
    exact NumberField.InfinitePlace.card_add_two_mul_card_eq_rank K
  · intro K _ _
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul q a =>
      have hN : (Fintype.card (Additive (ClassGroup (NumberField.RingOfIntegers K))) : ℤ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      have ha : (Fintype.card (Additive (ClassGroup (NumberField.RingOfIntegers K))) : ℤ) • a = 0 := by
        rw [natCast_zsmul]
        exact card_nsmul_eq_zero
      have hq : q = (Fintype.card (Additive (ClassGroup (NumberField.RingOfIntegers K))) : ℤ) •
          (q / (Fintype.card (Additive (ClassGroup (NumberField.RingOfIntegers K))) : ℚ)) := by
        rw [zsmul_eq_mul]
        push_cast
        field_simp
      rw [hq, TensorProduct.smul_tmul, ha, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  · intro kO kK rF _ _ _ _ _ _ f d ι hr h1 h2
    have inj : ∀ n : ℕ, 1 ≤ n → Function.Injective (f n) := by
      intro n hn
      have := hr n hn
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      obtain ⟨y, hy⟩ := (h1 n x).1 hx
      rw [← hy, Subsingleton.elim y 0, map_zero]
    refine ⟨inj 1 le_rfl, fun n hn => ⟨inj n (by omega), fun x => ?_⟩⟩
    have := hr (n-1) (by omega)
    exact (h2 n (by omega) x).1 (Subsingleton.elim _ _)
