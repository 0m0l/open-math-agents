import OMAReductions.R_Erdos273_erdos_273_R2

namespace OMA.R_Erdos273_erdos_273_R2_H2_R1

open Finset

-- Residues in increasing prime order: 1,1,4,0,6,8,5,14,12,26,38,2.
def H1 : Prop :=
  ∃ r : ℕ → ℕ, ∀ i : Fin 360, ∃ p ∈ ({5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 181, 241} : Finset ℕ),
    i.val % ((p - 1) / 2) = r p % ((p - 1) / 2)

-- Color a cyclic interval by unused primes. Each color forbids collisions
-- between vertices whose difference is not divisible by its half-period.
def H2 : Prop :=
  ∃ (N : ℕ) (_ : 0 < N) (c : Fin N → ℕ),
    (∀ i : Fin N, (c i).Prime ∧ 5 ≤ c i ∧ c i ∉ ({5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 181, 241} : Finset ℕ) ∧ (c i - 1) / 2 ∣ N) ∧
    ∀ i j : Fin N, c i = c j → i.val ≤ j.val → (c i - 1) / 2 ∣ j.val - i.val

theorem main : H1 → H2 → OMA.R_Erdos273_erdos_273_R2.H2 := by
  classical
  let base : Finset ℕ := {5, 7, 11, 13, 17, 19, 31, 37, 41, 61, 181, 241}
  rintro ⟨residue, h₁⟩ ⟨N, hN, c, hc, hdiff⟩
  let S := univ.image c
  have hs : ∀ p ∈ S, ∃ i : Fin N, c i = p := by
    intro p hp
    obtain ⟨i, _, hi⟩ := mem_image.mp hp
    exact ⟨i, hi⟩
  have hex := hs
  choose f hf using hex
  let r := fun p : ℕ => if hp : p ∈ S then (f p hp).val else 0
  have hb : ∀ p ∈ base, p.Prime ∧ 5 ≤ p ∧ (p - 1) / 2 ∣ 360 := by
    intro p hp
    simp only [base, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨base, S, residue, r, ⟨5, by decide⟩,
    ⟨c ⟨0, hN⟩, mem_image_of_mem c (mem_univ _)⟩, ?_, ?_, ?_, ?_⟩
  · refine disjoint_left.mpr ?_
    intro p hp hp'
    obtain ⟨i, rfl⟩ := hs p hp'
    exact (hc i).2.2.1 hp
  · intro p hp
    rcases mem_union.mp hp with h | h
    · exact ⟨(hb p h).1, (hb p h).2.1⟩
    · obtain ⟨i, rfl⟩ := hs p h
      exact ⟨(hc i).1, (hc i).2.1⟩
  · intro m _
    obtain ⟨p, hp, he⟩ := h₁ ⟨m % 360, Nat.mod_lt _ (by decide)⟩
    refine ⟨p, hp, ?_⟩
    rw [← he]
    exact (Nat.mod_mod_of_dvd m (hb p hp).2.2).symm
  · intro m _
    let i : Fin N := ⟨m % N, Nat.mod_lt _ hN⟩
    have hi : c i ∈ S := mem_image_of_mem c (mem_univ i)
    let j := f (c i) hi
    have hj : c j = c i := hf _ hi
    refine ⟨c i, hi, ?_⟩
    have hr : r (c i) = j.val := dif_pos hi
    rw [hr, ← Nat.mod_mod_of_dvd m (hc i).2.2.2]
    change i.val ≡ j.val [MOD (c i - 1) / 2]
    rcases le_total i.val j.val with h | h
    · exact (Nat.modEq_iff_dvd' h).2 (hdiff i j hj.symm h)
    · apply Nat.ModEq.symm
      apply (Nat.modEq_iff_dvd' h).2
      rw [← hj]
      exact hdiff j i hj h

end OMA.R_Erdos273_erdos_273_R2_H2_R1
