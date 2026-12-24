import OMAStatements.S_ouyang_one_sided_restricted_sumsets_all_primes
import Mathlib

namespace OMA.R_ouyang_one_sided_restricted_sumsets_all_primes_R1

open OMA.S_ouyang_one_sided_restricted_sumsets_all_primes
open scoped Pointwise

/-- The case where the forbidden function `f` takes exactly three distinct values. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A B : Finset (ZMod p), A.Nonempty → B.Nonempty →
    B.card ≤ A.card → A.card + 2 * B.card ≤ p →
    ∀ f : B → A, (Finset.univ.image fun b : B => ((f b : A) : ZMod p)).card = 3 →
      (A.card : ℤ) + B.card - 3 ≤ ((restrictedSumset A B f).card : ℤ)

/-- The case where the forbidden function `f` takes at least four distinct values. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → ∀ A B : Finset (ZMod p), A.Nonempty → B.Nonempty →
    B.card ≤ A.card → A.card + 2 * B.card ≤ p →
    ∀ f : B → A, 4 ≤ (Finset.univ.image fun b : B => ((f b : A) : ZMod p)).card →
      (A.card : ℤ) + B.card - 3 ≤ ((restrictedSumset A B f).card : ℤ)

theorem sub_mem {p : ℕ} (A B : Finset (ZMod p)) (f : B → A) (a b : ZMod p) (ha : a ∈ A)
    (hb : b ∈ B) (hne : a ≠ ((f ⟨b, hb⟩ : A) : ZMod p)) : a + b ∈ restrictedSumset A B f := by
  unfold restrictedSumset
  rw [Finset.mem_image]
  refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨by simp, ?_⟩
  intro h
  apply hne
  rw [← h]

theorem rest_subset {p : ℕ} (A B : Finset (ZMod p)) (f : B → A) :
    (A \ Finset.univ.image fun b : B => ((f b : A) : ZMod p)) + B ⊆ restrictedSumset A B f := by
  intro x hx
  rw [Finset.mem_add] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := hx
  rw [Finset.mem_sdiff] at ha
  apply sub_mem A B f a b ha.1 hb
  intro h
  apply ha.2
  rw [Finset.mem_image]
  exact ⟨⟨b, hb⟩, Finset.mem_univ _, h.symm⟩

theorem row_bound {p : ℕ} (A B : Finset (ZMod p)) (f : B → A) (b : ZMod p) (hb : b ∈ B) :
    A.card - 1 ≤ (restrictedSumset A B f).card := by
  have hsub : (A.erase ((f ⟨b, hb⟩ : A) : ZMod p)).image (· + b) ⊆ restrictedSumset A B f := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact sub_mem A B f a b (Finset.mem_of_mem_erase ha) hb (Finset.ne_of_mem_erase ha)
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (add_left_injective b)] at h1
  have h2 := Finset.pred_card_le_card_erase (s := A) (a := ((f ⟨b, hb⟩ : A) : ZMod p))
  omega

theorem main : H1 → H2 → type_of% @OMA.S_ouyang_one_sided_restricted_sumsets_all_primes.main := by
  intro h1 h2 p hp A B hA hB hBA hp2 f
  set I := Finset.univ.image fun b : B => ((f b : A) : ZMod p) with hI
  rcases Nat.lt_or_ge I.card 3 with hc | hc
  · obtain ⟨b, hb⟩ := hB
    have hrow := row_bound A B f b hb
    by_cases hB2 : B.card ≤ 2
    · have : (A.card : ℤ) - 1 ≤ ((restrictedSumset A B f).card : ℤ) := by
        have : 1 ≤ A.card := Finset.card_pos.2 hA
        omega
      omega
    · have hIA : I ⊆ A := by
        intro x hx
        rw [hI, Finset.mem_image] at hx
        obtain ⟨c, _, rfl⟩ := hx
        exact (f c).2
      have hd : (A \ I).card = A.card - I.card := Finset.card_sdiff_of_subset hIA
      have hB3 : 3 ≤ B.card := by
        omega
      have hA3 : 3 ≤ A.card := le_trans hB3 hBA
      have hne : (A \ I).Nonempty := by
        rw [← Finset.card_pos, hd]
        omega
      have cd := ZMod.cauchy_davenport hp hne ⟨b, hb⟩
      have hs := Finset.card_le_card (rest_subset A B f)
      rw [← hI] at hs
      have : A.card + B.card - 3 ≤ (restrictedSumset A B f).card := by
        rw [hd] at cd
        omega
      omega
  · rcases Nat.lt_or_ge I.card 4 with hc4 | hc4
    · exact h1 p hp A B hA hB hBA hp2 f (by rw [← hI]; omega)
    · exact h2 p hp A B hA hB hBA hp2 f hc4

end OMA.R_ouyang_one_sided_restricted_sumsets_all_primes_R1
