import OMAStatements.S_mo_326335
import Mathlib

namespace OMA.S_mo_326335
private lemma shift (J : ℕ) (z τ : ℂ) (h : 0 < τ.im) :
    truncated J z τ = truncated 0 z τ + correction J z τ := by
  have hs : Summable (fun n : ℕ => jacobiTheta₂_term ((n : ℤ) - J) z τ) :=
    (hasSum_jacobiTheta₂_term z h).summable.comp_injective (i := fun n : ℕ => (n : ℤ) - J) (by intro a b hab; dsimp at hab; omega)
  simpa [truncated, correction, add_comm] using (hs.sum_add_tsum_nat_add J).symm

private lemma flipTerm (n : ℤ) (z τ : ℂ) : jacobiTheta₂_term (-n) z τ = jacobiTheta₂_term n (-z) τ := by
  unfold jacobiTheta₂_term
  congr 1
  push_cast
  ring
end OMA.S_mo_326335

open OMA.S_mo_326335 in
theorem OMA.solution : type_of% @OMA.S_mo_326335.main := by
  intro J z τ h
  refine ⟨shift J z τ h, ?_⟩
  rw [shift J z τ h, shift J (-z) τ h]
  have hs (w : ℂ) : Summable (fun n : ℕ => jacobiTheta₂_term (n : ℤ) w τ) :=
    (hasSum_jacobiTheta₂_term w h).summable.comp_injective Int.ofNat_injective
  have ht := (hasSum_jacobiTheta₂_term z h).nat_add_neg_add_one.tsum_eq
  simp only [flipTerm] at ht
  have htail : Summable (fun n : ℕ => jacobiTheta₂_term ((n : ℤ) + 1) (-z) τ) :=
    (hasSum_jacobiTheta₂_term (-z) h).summable.comp_injective (i := fun n : ℕ => (n : ℤ) + 1) (by intro a b hab; dsimp at hab; omega)
  rw [Summable.tsum_add (hs z) htail] at ht
  have hz := (hs (-z)).tsum_eq_zero_add
  simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] at hz
  have hz0 : jacobiTheta₂_term 0 (-z) τ = 1 := by simp [jacobiTheta₂_term]
  simp only [hz0] at hz
  simp only [truncated, Nat.cast_zero, sub_zero]
  linear_combination ht + hz
