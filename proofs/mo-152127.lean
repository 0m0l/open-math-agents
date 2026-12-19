import OMAStatements.S_mo_152127
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_152127

theorem x240_small {p : Nat} (hp : 5 ≤ p) (f : KodairaFiber) (hf : ¬ isSplitMult f) :
    ¬ (p ∣ tamagawaOf f) := by
  have key : 1 ≤ tamagawaOf f ∧ tamagawaOf f ≤ 4 := by
    cases f with
    | multSplit n hn => exact absurd trivial hf
    | multNonsplit n hn => simp only [tamagawaOf]; split <;> omega
    | addIV s => cases s <;> simp [tamagawaOf]
    | addI0Star r =>
      simp only [tamagawaOf]
      split <;> omega
    | addInStar s => cases s <;> simp [tamagawaOf]
    | addIVStar s => cases s <;> simp [tamagawaOf]
    | _ => simp [tamagawaOf]
  intro h
  have := Nat.le_of_dvd (by omega) h
  omega

theorem x240_iff {p : Nat} (hp : IsPrime p) (h5 : 5 ≤ p) (fibers : List KodairaFiber) :
    p ∣ tamagawaProd fibers ↔
      ∃ (n : Nat) (hn : 1 ≤ n), InList (.multSplit n hn) fibers ∧ p ∣ n := by
  induction fibers with
  | nil =>
    simp only [tamagawaProd, InList, false_and]
    constructor
    · intro h; have := Nat.le_of_dvd (by omega) h; omega
    · rintro ⟨_, _, h⟩; exact h.elim
  | cons f fs ih =>
    simp only [tamagawaProd, InList]
    constructor
    · intro h
      rcases hp.2 _ _ h with h1 | h1
      · cases f with
        | multSplit n hn => exact ⟨n, hn, Or.inl rfl, h1⟩
        | _ => exact absurd h1 (x240_small h5 _ (by simp [isSplitMult]))
      · obtain ⟨n, hn, hin, hd⟩ := ih.1 h1
        exact ⟨n, hn, Or.inr hin, hd⟩
    · rintro ⟨n, hn, hin | hin, hd⟩
      · subst hin; exact Dvd.dvd.mul_right hd _
      · exact Dvd.dvd.mul_left (ih.2 ⟨n, hn, hin, hd⟩) _

theorem x240_sol : ∀ (p : Nat) (fibers : List KodairaFiber), IsPrime p → 5 ≤ p →
    (¬ (p ∣ tamagawaProd fibers) ↔
      ∀ (n : Nat) (hn : 1 ≤ n), InList (.multSplit n hn) fibers → ¬ (p ∣ n)) ∧
    ((∀ (n : Nat) (hn : 1 ≤ n), InList (.multSplit n hn) fibers → n < p) →
      ¬ (p ∣ tamagawaProd fibers)) ∧
    ((∀ f, InList f fibers → ¬ isSplitMult f) → ¬ (p ∣ tamagawaProd fibers)) := by
  intro p fibers hp h5
  rw [x240_iff hp h5]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h n hn hin hd; exact h ⟨n, hn, hin, hd⟩
    · rintro h ⟨n, hn, hin, hd⟩; exact h n hn hin hd
  · rintro h ⟨n, hn, hin, hd⟩
    have := h n hn hin
    have := Nat.le_of_dvd (by omega) hd
    omega
  · rintro h ⟨n, hn, hin, hd⟩
    exact h _ hin trivial

end OMA.S_mo_152127

theorem OMA.solution : type_of% @OMA.S_mo_152127.main := OMA.S_mo_152127.x240_sol
