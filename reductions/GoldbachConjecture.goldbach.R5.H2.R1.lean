import OMAReductions.R_GoldbachConjecture_goldbach_R5

-- Credit: @ledester
namespace OMA.R_GoldbachConjecture_goldbach_R5_H2_R1

open Finset

/-- Both summands survive the same sieve at level N^(5/11). -/
def H1 : Prop := ∀ N : ℕ, 114 ≤ N → N % 4 = 2 →
  N^2 < N.totient * (Nat.log 2 N)^2 * (((Icc 2 (N-2)).filter fun m => N^5 ≤ m.minFac^11 ∧ N^5 ≤ (N-m).minFac^11)).card

/-- Bound the loss on just one side, using the least factor square test. -/
def H2 : Prop := ∀ N : ℕ, 114 ≤ N → N % 4 = 2 →
  N.totient * (Nat.log 2 N)^2 *
    (2 * ((((Icc 2 (N-2)).filter fun m => N^5 ≤ m.minFac^11 ∧ N^5 ≤ (N-m).minFac^11)).filter fun m => m.minFac^2 ≤ m).card) ≤ N^2

section Proof

private theorem large (lower : H1) (upper : H2) (N : ℕ) (hn : 114 ≤ N)
    (hd : N % 4 = 2) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q := by
  let S := (Icc 2 (N-2)).filter fun m => N^5 ≤ m.minFac^11 ∧ N^5 ≤ (N-m).minFac^11
  let B := (S).filter fun m => m.minFac^2 ≤ m
  by_contra noPair
  have cover : S ⊆ B ∪ B.image (fun m => N-m) := by
    intro m hm
    obtain ⟨hi, left, right⟩ := mem_filter.mp hm
    obtain ⟨lo,hu⟩ := mem_Icc.mp hi
    by_cases hp : m.Prime
    · have hq : ¬ (N-m).Prime := fun h => noPair ⟨m,N-m,hp,h,by omega⟩
      have eq : N-(N-m) = m := by omega
      refine mem_union_right _ (mem_image.mpr ⟨N-m, mem_filter.mpr ⟨?_,
        Nat.minFac_sq_le_self (by omega) hq⟩, eq⟩)
      exact mem_filter.mpr ⟨mem_Icc.mpr (by omega), right, by rwa [eq]⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,Nat.minFac_sq_le_self (by omega) hp⟩)
  have size : (S).card ≤ 2 * B.card := by
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ B.card + (B.image fun m => N-m).card := card_union_le _ _
      _ ≤ B.card + B.card := Nat.add_le_add_left card_image_le _
      _ = _ := by omega
  exact (lower N hn hd).not_ge ((Nat.mul_le_mul_left (N.totient * (Nat.log 2 N)^2)
    size).trans (upper N hn hd))

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R5.H2 := by
  intro lower upper k
  rw [OMA.R_GoldbachConjecture_goldbach_R5.nonhalt_correct (4*k+6)]
  by_cases h : k < 27
  · interval_cases k
    · exact ⟨3,3,by decide⟩
    · exact ⟨3,7,by decide⟩
    · exact ⟨3,11,by decide⟩
    · exact ⟨5,13,by decide⟩
    · exact ⟨3,19,by decide⟩
    · exact ⟨3,23,by decide⟩
    · exact ⟨7,23,by decide⟩
    · exact ⟨3,31,by decide⟩
    · exact ⟨7,31,by decide⟩
    · exact ⟨5,37,by decide⟩
    · exact ⟨3,43,by decide⟩
    · exact ⟨3,47,by decide⟩
    · exact ⟨7,47,by decide⟩
    · exact ⟨5,53,by decide⟩
    · exact ⟨3,59,by decide⟩
    · exact ⟨5,61,by decide⟩
    · exact ⟨3,67,by decide⟩
    · exact ⟨3,71,by decide⟩
    · exact ⟨5,73,by decide⟩
    · exact ⟨3,79,by decide⟩
    · exact ⟨3,83,by decide⟩
    · exact ⟨7,83,by decide⟩
    · exact ⟨5,89,by decide⟩
    · exact ⟨19,79,by decide⟩
    · exact ⟨5,97,by decide⟩
    · exact ⟨3,103,by decide⟩
    · exact ⟨3,107,by decide⟩
  exact large lower upper _ (by omega) (by omega)

end Proof
end OMA.R_GoldbachConjecture_goldbach_R5_H2_R1
