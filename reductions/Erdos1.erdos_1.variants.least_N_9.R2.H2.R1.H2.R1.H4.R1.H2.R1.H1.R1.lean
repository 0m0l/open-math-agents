import OMAReductions.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H2_R1

/-! Partition by the largest among the seven elements other than 152 and 160. -/

namespace OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ C : Finset ℕ, C.card = 7 → C ⊆ Ico 1 152 →
    (∃ x ∈ C, 0 ≤ x) → (∀ x ∈ C, x ≤ 131) →
    ∃ S ⊆ insert 160 (insert 152 C), ∃ T ⊆ insert 160 (insert 152 C),
      S ≠ T ∧ S.sum id = T.sum id

def H2 : Prop :=
  ∀ C : Finset ℕ, C.card = 7 → C ⊆ Ico 1 152 →
    (∃ x ∈ C, 132 ≤ x) → (∀ x ∈ C, x ≤ 135) →
    ∃ S ⊆ insert 160 (insert 152 C), ∃ T ⊆ insert 160 (insert 152 C),
      S ≠ T ∧ S.sum id = T.sum id

def H3 : Prop :=
  ∀ C : Finset ℕ, C.card = 7 → C ⊆ Ico 1 152 →
    (∃ x ∈ C, 136 ≤ x) → (∀ x ∈ C, x ≤ 139) →
    ∃ S ⊆ insert 160 (insert 152 C), ∃ T ⊆ insert 160 (insert 152 C),
      S ≠ T ∧ S.sum id = T.sum id

def H4 : Prop :=
  ∀ C : Finset ℕ, C.card = 7 → C ⊆ Ico 1 152 →
    (∃ x ∈ C, 140 ≤ x) → (∀ x ∈ C, x ≤ 143) →
    ∃ S ⊆ insert 160 (insert 152 C), ∃ T ⊆ insert 160 (insert 152 C),
      S ≠ T ∧ S.sum id = T.sum id

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 A hA h160 h152 hle hsmall hcard _ _ _
  let C := (A.erase 160).erase 152
  have h152' : 152 ∈ A.erase 160 := mem_erase.mpr ⟨by decide, h152⟩
  have hc : C.card = 7 := by
    dsimp [C]
    rw [card_erase_of_mem h152', card_erase_of_mem h160, hcard]
  have sub : C ⊆ Ico 1 152 := by
    intro x hx
    obtain ⟨hne, hx'⟩ := mem_erase.mp hx
    exact mem_Ico.mpr ⟨(mem_Icc.mp (hA (mem_of_mem_erase hx'))).1,
      lt_of_le_of_ne (hle x hx') hne⟩
  have ne : C.Nonempty := card_pos.mp (by omega)
  let m := C.max' ne
  have hm : m ∈ C := max'_mem C ne
  have bound : ∀ x ∈ C, x ≤ m := fun x hx => le_max' C x hx
  have cap : m ≤ 143 := by
    obtain ⟨hn152, h'⟩ := mem_erase.mp hm
    obtain ⟨hn160, hmA⟩ := mem_erase.mp h'
    by_contra! h
    exact (hsmall m hmA h).elim hn160 hn152
  have get : ∃ S ⊆ insert 160 (insert 152 C), ∃ T ⊆ insert 160 (insert 152 C),
      S ≠ T ∧ S.sum id = T.sum id := by
    by_cases q1 : m ≤ 131
    · exact h1 C hc sub ⟨m, hm, Nat.zero_le _⟩ (fun x hx => (bound x hx).trans q1)
    by_cases q2 : m ≤ 135
    · exact h2 C hc sub ⟨m, hm, by omega⟩ (fun x hx => (bound x hx).trans q2)
    by_cases q3 : m ≤ 139
    · exact h3 C hc sub ⟨m, hm, by omega⟩ (fun x hx => (bound x hx).trans q3)
    exact h4 C hc sub ⟨m, hm, by omega⟩ (fun x hx => (bound x hx).trans cap)
  dsimp [C] at get
  rwa [insert_erase h152', insert_erase h160] at get

end OMA.R_Erdos1_erdos_1_variants_least_N_9_R2_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
