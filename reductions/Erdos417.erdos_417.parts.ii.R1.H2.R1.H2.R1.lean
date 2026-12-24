import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1_H2_R1

namespace OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1_H2_R1

open Nat Set
open scoped Classical

/-- Powers of two supply enough distinct values to absorb any fixed initial interval. -/
def H1 : Prop :=
  ∀ k n : ℕ, 2 ^ k ≤ n → k ≤ ((Finset.Icc 1 n).image totient).card

/-- Charge late first occurrences in the upper output half to distinct new
values in the corresponding input half. Only odd inputs and multiples of
four can be first occurrences. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    r * ((Finset.Ioc (n / 2) n).filter (fun k =>
      ∃ a : ℕ, 2 * n < a ∧ (Odd a ∨ 4 ∣ a) ∧ totient a = k ∧
        ∀ b : ℕ, 1 ≤ b → b < a → totient b ≠ k)).card +
      ((Finset.Icc 1 (n / 2)).image totient).card ≤
      ((Finset.Icc 1 n).image totient).card

lemma powers : H1 := by
  intro k n hn
  let f := fun i : ℕ => 2 ^ i
  have hf : StrictMono f := pow_right_strictMono₀ (by decide : (1 : ℕ) < 2)
  have hs : (Finset.range k).image f ⊆ (Finset.Icc 1 n).image totient := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨2 ^ (i+1), Finset.mem_Icc.mpr
      ⟨by exact Nat.one_le_pow _ _ (by decide), (hf.monotone (Finset.mem_range.mp hi)).trans hn⟩, ?_⟩
    simp [totient_prime_pow_succ prime_two, f]
  simpa [Finset.card_image_of_injective _ hf.injective] using Finset.card_le_card hs

theorem main : H1 → H2 → OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1.H2 := by
  intro h₁ h₂ m hm
  obtain ⟨C, hC⟩ := h₂ (2*m) (by omega)
  let B := C + 1
  have hB (n : ℕ) (hn : B ≤ n) := hC n (by unfold B at hn; omega)
  let D := fun n : ℕ => (Finset.Icc 1 n).image totient
  let E := fun n : ℕ => ((Finset.range (n+1)).filter (fun k => k ∈ range totient)) \ D (2*n)
  let S := fun n : ℕ => (Finset.Ioc (n / 2) n).filter (fun k =>
      ∃ a : ℕ, 2 * n < a ∧ (Odd a ∨ 4 ∣ a) ∧ totient a = k ∧
        ∀ b : ℕ, 1 ≤ b → b < a → totient b ≠ k)
  have cover (n : ℕ) : E n ⊆ E (n/2) ∪ S n := by
    intro k hk
    obtain ⟨hk, hn⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hk, hr⟩ := Finset.mem_filter.mp hk
    have kn := Finset.mem_range.mp hk
    apply Finset.mem_union.mpr
    by_cases h : k ≤ n/2
    · left
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), hr⟩, ?_⟩
      intro he
      obtain ⟨a, ha, he⟩ := Finset.mem_image.mp he
      obtain ⟨ha, hu⟩ := Finset.mem_Icc.mp ha
      exact hn (Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha, by omega⟩, he⟩)
    right
    have ex : ∃ a : ℕ, totient a = k := hr
    let a := Nat.find ex
    have ha : totient a = k := Nat.find_spec ex
    have ap : 0 < a := by
      apply totient_pos.mp
      omega
    have late : 2*n < a := by
      by_contra! hu
      exact hn (Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ap, hu⟩, ha⟩)
    have first (b : ℕ) (hb : b < a) : totient b ≠ k := Nat.find_min ex hb
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩,
      a, late, ?_, ha, fun b _ hb => first b hb⟩
    by_cases ho : Odd a
    · exact Or.inl ho
    right
    rw [Nat.odd_iff] at ho
    by_contra hd
    have oddhalf : Odd (a/2) := by rw [Nat.odd_iff]; omega
    apply first (a/2) (by omega)
    rw [← totient_two_mul_of_odd oddhalf, show 2*(a/2) = a by omega, ha]
  -- The initial error stays additive through every halving.
  have bound (n : ℕ) : 2*m*(E n).card ≤ (D n).card + 2*m*B := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases small : n < B ∨ n = 0
      · have bp : 0 < B := Nat.succ_pos _
        have hc : (E n).card ≤ B := by
          have hh : E n ⊆ Finset.range (n+1) :=
            fun _ he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).1
          exact (Finset.card_le_card hh).trans (by rw [Finset.card_range]; omega)
        exact (Nat.mul_le_mul_left _ hc).trans (Nat.le_add_left _ _)
      have prev := ih (n/2) (by omega)
      have step : 2*m*(S n).card + (D (n/2)).card ≤ (D n).card := hB n (by omega)
      have hc := Nat.mul_le_mul_left (2*m)
        ((Finset.card_le_card (cover n)).trans (Finset.card_union_le _ _))
      rw [Nat.mul_add] at hc
      omega
  refine ⟨2 ^ (2*m*B), Nat.one_le_pow _ _ (by decide), ?_⟩
  intro n hn
  have hd : 2*m*B ≤ (D n).card := h₁ _ _ hn
  change m*(E n).card ≤ (D n).card
  have hh := bound n
  rw [Nat.mul_assoc] at hh
  omega

end OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1_H2_R1
