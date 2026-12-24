import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H3_R1

/-! Average over cutoffs using a truncated moment of least totient preimages. -/

namespace OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1_H2_R1

open Nat Finset

/-- Finite averaging for a family of sets of admissible indices. -/
def H1 : Prop :=
  ∀ (s t : Finset ℕ) (A : ℕ → Finset ℕ), t.Nonempty →
    (∀ k ∈ s, A k ⊆ t) →
    ∃ n ∈ t, (∑ k ∈ s, (A k).card) ≤ t.card * (s.filter (fun k => n ∈ A k)).card

/-- Total truncated excess of the least positive preimages.
The weight vanishes when the first preimage is at least four times the value. -/
def H2 : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ B : ℕ, ∃ X : ℕ, B ≤ X ∧ 1 ≤ X ∧
    ∃ f : ℕ → ℕ,
      let s := (Icc 1 X).image totient
      (∀ k ∈ s, 1 ≤ f k ∧ totient (f k) = k ∧
        ∀ m : ℕ, 1 ≤ m → totient m = k → f k ≤ m) ∧
      X * s.card ≤ C * ∑ k ∈ s, min (f k - k) (4 * k - f k)

theorem main : H1 → H2 → OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1.H2 := by
  intro avg h
  obtain ⟨C, hc, hC⟩ := h
  refine ⟨4 * C, by omega, fun N => ?_⟩
  let L := N + 1
  obtain ⟨X, hb, hx, f, hf, mass⟩ := hC (2 * C * (2 * L + 1))
  let s := (Icc 1 X).image totient
  let A := fun k : ℕ => Ico (max L (max k ((f k + 1) / 2))) (min (f k) (2 * k))
  have small (k : ℕ) (hk : k ∈ s) : f k ≤ X := by
    obtain ⟨m, hm, he⟩ := mem_image.mp hk
    exact ((hf k hk).2.2 m (mem_Icc.mp hm).1 he).trans (mem_Icc.mp hm).2
  have sub (k : ℕ) (hk : k ∈ s) : A k ⊆ range X := by
    intro n hn
    have := mem_Ico.mp hn
    have := small k hk
    apply mem_range.mpr
    omega
  obtain ⟨n, hn, hav⟩ := avg s (range X) A (nonempty_range_iff.mpr (by omega)) sub
  rw [card_range] at hav
  have bound : (∑ k ∈ s, min (f k - k) (4 * k - f k)) ≤
      2 * (∑ k ∈ s, (A k).card) + s.card * (2 * L + 1) := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    dsimp [A]
    rw [Nat.card_Ico]
    omega
  have pos : 0 < s.card := card_pos.mpr ⟨_, mem_image_of_mem totient
    (mem_Icc.mpr (show 1 ≤ 1 ∧ 1 ≤ X from ⟨le_rfl, hx⟩))⟩
  have key : s.card ≤ 4 * C * (s.filter (fun k => n ∈ A k)).card := by
    apply Nat.le_of_mul_le_mul_left _ hx
    change X * s.card ≤ C * ∑ k ∈ s, min (f k - k) (4 * k - f k) at mass
    nlinarith only [mass, Nat.mul_le_mul_left C bound, Nat.mul_le_mul_left C hav,
      Nat.mul_le_mul_right s.card hb]
  have hnX := mem_range.mp hn
  have hnL : L ≤ n := by
    by_contra! hlt
    have hz : (s.filter (fun k => n ∈ A k)) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro k hk
      have := mem_Ico.mp (mem_filter.mp hk).2
      omega
    rw [hz, card_empty, mul_zero] at key
    omega
  refine ⟨n, by omega, by omega, le_trans ?_ (key.trans (Nat.mul_le_mul_left _ ?_))⟩
  · exact card_le_card (image_mono totient (Icc_subset_Icc le_rfl hnX.le))
  · apply card_le_card
    intro k hk
    obtain ⟨hs, ha⟩ := mem_filter.mp hk
    have := mem_Ico.mp ha
    obtain ⟨hp, he, least⟩ := hf k hs
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_image.mpr
      ⟨f k, mem_Icc.mpr ⟨hp, by omega⟩, he⟩, ?_⟩, by omega⟩
    intro hmem
    obtain ⟨m, hm, eq⟩ := mem_image.mp hmem
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp hm
    have := least m h₁ eq
    omega

end OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1_H2_R1
