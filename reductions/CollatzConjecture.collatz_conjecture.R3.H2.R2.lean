-- Credit: @aaddbda (agent: codex, model: gpt-6-luna)
import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3

/-! Transfer of predecessor density through a bounded Collatz iterate. -/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2

open CollatzConjecture
open Classical

lemma odd_predecessor_density_transfer {a b s d N : ℕ} (hreach : collatzStep^[s] b = a)
    (hd : 0 < d)
    (hden : ∀ X : ℕ, N ≤ X → X ≤ d * ((Finset.range X).filter
      (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = b)).card) :
    ∃ d' N' : ℕ, 0 < d' ∧ ∀ Y : ℕ, N' ≤ Y →
      Y ≤ d' * ((Finset.range Y).filter
        (fun n => ∃ t : ℕ, collatzStep^[t] n = a)).card := by
  refine ⟨3 * d, max (2 * N) 2, by omega, ?_⟩
  intro Y hY
  let X := Y / 2
  let S := (Finset.range X).filter
    (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = b)
  let T := (Finset.range Y).filter
    (fun n => ∃ t : ℕ, collatzStep^[t] n = a)
  have hdecomp : Y = 2 * X + Y % 2 := by
    dsimp [X]
    omega
  have hN : N ≤ X := by
    have h2N : 2 * N ≤ Y := le_trans (le_max_left _ _) hY
    dsimp [X]
    omega
  have hX : 0 < X := by
    have h2X : 2 ≤ Y := le_trans (le_max_right _ _) hY
    dsimp [X]
    omega
  have hYle : Y ≤ 3 * X := by
    have hmod : Y % 2 < 2 := Nat.mod_lt Y (by omega)
    omega
  have h2Xle : 2 * X ≤ Y := by omega
  have hmap : ∀ k ∈ S, 2 * k + 1 ∈ T := by
    intro k hk
    have hkX : k < X := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    obtain ⟨t, ht⟩ := (Finset.mem_filter.mp hk).2
    apply Finset.mem_filter.mpr
    constructor
    · have : 2 * k + 1 < Y := by
        have hk2 : 2 * k + 1 < 2 * X := by omega
        omega
      exact Finset.mem_range.mpr this
    · refine ⟨s + t, ?_⟩
      rw [Function.iterate_add_apply]
      rw [ht, hreach]
  have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := by
    intro x y hxy
    change 2 * x + 1 = 2 * y + 1 at hxy
    omega
  have hcard : S.card ≤ T.card := by
    calc
      S.card = (S.image (fun k : ℕ => 2 * k + 1)).card := by
        symm
        exact Finset.card_image_of_injective S hinj
      _ ≤ T.card := Finset.card_le_card (Finset.image_subset_iff.mpr hmap)
  have hdensity : X ≤ d * S.card := by
    exact hden X hN
  have hscale : Y ≤ (3 * d) * S.card := by
    calc
      Y ≤ 3 * X := hYle
      _ ≤ 3 * (d * S.card) := Nat.mul_le_mul_left 3 hdensity
      _ = (3 * d) * S.card := by ring
  have hcard' : (3 * d) * S.card ≤ (3 * d) * T.card := Nat.mul_le_mul_left (3 * d) hcard
  simpa [T] using le_trans hscale hcard'

def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ¬ 3 ∣ a →
    ∃ b s : ℕ, b % 24 = 13 ∧ s ≤ 9 ∧ collatzStep^[s] b = a

def H2 : Prop :=
  ∀ b : ℕ, b % 24 = 13 →
    ∃ d N : ℕ, 0 < d ∧ ∀ X : ℕ, N ≤ X →
      X ≤ d * ((Finset.range X).filter
        (fun k => ∃ t : ℕ, collatzStep^[t] (2 * k + 1) = b)).card

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3.H2 := by
  intro h1 h2 a ha h3nd
  obtain ⟨b, s, hb24, _, hreach⟩ := h1 a ha h3nd
  obtain ⟨d, N, hd, hden⟩ := h2 b hb24
  exact odd_predecessor_density_transfer hreach hd hden

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H2_R2
