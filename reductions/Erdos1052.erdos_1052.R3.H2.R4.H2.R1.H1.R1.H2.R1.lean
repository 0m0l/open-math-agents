import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1_H2_R1

open Finset

/-- A single first-power odd component supplies boundedly many outside primes. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ((1 + q).primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors).card ≤ D

/-- Bound the size of a matching between outside primes and first-power suppliers. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ (s : Finset ℕ) (f : ℕ → ℕ), Set.InjOn f s →
      (∀ p ∈ s, f p ∈ n.primeFactors ∧ f p ≠ 2 ∧ n.factorization (f p) = 1 ∧
        p ∈ (1 + f p).primeFactors \ (1 + 2 ^ padicValNat 2 n).primeFactors) →
      s.card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1.H2 := by
  classical
  rintro ⟨D, hD⟩ ⟨M, hM⟩
  refine ⟨D * M, fun n hn => ?_⟩
  let Q := n.primeFactors.filter fun q => q ≠ 2 ∧ n.factorization q = 1
  let F := (1 + 2 ^ padicValNat 2 n).primeFactors
  let S := (Q.biUnion fun q => (1 + q).primeFactors) \ F
  change S.card ≤ D * M
  have supply (p) (hp : p ∈ S) : ∃ q ∈ Q, p ∈ (1 + q).primeFactors \ F := by
    obtain ⟨hin, hout⟩ := mem_sdiff.mp hp
    obtain ⟨q, hq, hd⟩ := mem_biUnion.mp hin
    exact ⟨q, hq, mem_sdiff.mpr ⟨hd, hout⟩⟩
  let f (p : ℕ) := if hp : p ∈ S then (supply p hp).choose else 0
  have hf (p) (hp : p ∈ S) : f p ∈ Q ∧ p ∈ (1 + f p).primeFactors \ F := by
    simpa only [f, dif_pos hp] using (supply p hp).choose_spec
  apply (card_le_mul_card_image (f := f) S D ?_).trans
  · apply Nat.mul_le_mul_left
    have hs : (S : Set ℕ).SurjOn f (S.image f) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
      exact ⟨p, hp, rfl⟩
    obtain ⟨u, hu, hi, he⟩ := exists_subset_injOn_image_eq_of_surjOn _ _ hs
    rw [← he, card_image_of_injOn hi]
    apply hM n hn u f hi
    intro p hp
    obtain ⟨hq, hd⟩ := hf p (hu hp)
    obtain ⟨hm, hodd, hone⟩ := mem_filter.mp hq
    exact ⟨hm, hodd, hone, hd⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hq
    obtain ⟨hm, hodd, hone⟩ := mem_filter.mp (hf p hp).1
    apply le_trans _ (hD n hn (f p) hm hodd hone)
    apply card_le_card
    intro r hr
    obtain ⟨hr, he⟩ := mem_filter.mp hr
    exact he ▸ (hf r hr).2

end OMA.R_Erdos1052_erdos_1052_R3_H2_R4_H2_R1_H1_R1_H2_R1
