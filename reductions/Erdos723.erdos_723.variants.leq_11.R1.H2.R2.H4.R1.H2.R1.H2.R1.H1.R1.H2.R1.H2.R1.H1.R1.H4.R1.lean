import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Tactic

/-! Split representatives fourteen through twenty-seven according to two prescribed
pairs of medium lines on heavy line zero. When both exterior joins exist,
an unpaired medium line has no available mate. The other branch searches
only configurations in which at least one of the joins is absent. -/
namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
open private Rows Points HasLayout layout markedMiddle representativeRow isolatedRows from OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (M : Rows → Points → Bool) (i : Fin 14), HasLayout M →
  ∀ (move : Equiv.Perm (Fin 19)) (rows : Equiv.Perm (Fin 6)) (middle : Equiv.Perm (Fin 37)),
    (∀ p a, a ∈ layout p ↔ M (.inl (rows a)) (.inl (move p)) = true) →
    (∀ b, markedMiddle M b = (representativeRow ⟨14 + i.val,by omega⟩ (middle b)).map move.toEmbedding) →
    let J (b c : Fin 37) := ∃ q : Fin 92, M (.inl (rows 0)) (.inr q) = true ∧
      M (.inr (.inl (middle.symm b))) (.inr q) = true ∧
      M (.inr (.inl (middle.symm c))) (.inr q) = true
    let d : Fin 37 × Fin 37 × Fin 37 × Fin 37 :=
      if i.val = 1 then (13,20,14,24) else
      if i.val ∈ ([4,5,12,13] : List Nat) then (13,26,24,32) else
      if i.val ∈ ([7,11] : List Nat) then (14,30,22,24) else
      if i.val ∈ ([8,9] : List Nat) then (13,22,20,30) else (14,32,20,26)
    J d.1 d.2.1 ∧ J d.2.2.1 d.2.2.2 → False

def H2 : Prop :=
  ∀ (M : Rows → Points → Bool) (i : Fin 14), HasLayout M →
  ∀ (move : Equiv.Perm (Fin 19)) (rows : Equiv.Perm (Fin 6)) (middle : Equiv.Perm (Fin 37)),
    (∀ p a, a ∈ layout p ↔ M (.inl (rows a)) (.inl (move p)) = true) →
    (∀ b, markedMiddle M b = (representativeRow ⟨14 + i.val,by omega⟩ (middle b)).map move.toEmbedding) →
    let J (b c : Fin 37) := ∃ q : Fin 92, M (.inl (rows 0)) (.inr q) = true ∧
      M (.inr (.inl (middle.symm b))) (.inr q) = true ∧
      M (.inr (.inl (middle.symm c))) (.inr q) = true
    let d : Fin 37 × Fin 37 × Fin 37 × Fin 37 :=
      if i.val = 1 then (13,20,14,24) else
      if i.val ∈ ([4,5,12,13] : List Nat) then (13,26,24,32) else
      if i.val ∈ ([7,11] : List Nat) then (14,30,22,24) else
      if i.val ∈ ([8,9] : List Nat) then (13,22,20,30) else (14,32,20,26)
    ¬ J d.1 d.2.1 ∨ ¬ J d.2.2.1 d.2.2.2 → False

private theorem split_join_cases {A B : Prop} (yes : A ∧ B → False)
    (no : ¬A ∨ ¬B → False) : False := by
  by_cases a : A
  · by_cases b : B
    · exact yes ⟨a,b⟩
    · exact no (.inr b)
  · exact no (.inl a)

private theorem nonisolated_lt28 :
    ∀ i : Fin 50, i ∉ isolatedRows.map Prod.fst → i.val < 28 := by decide +kernel

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro both oneMissing M i layoutM recorded nonisolated high
  obtain ⟨move,rows,middle,hm,ht⟩ := recorded
  have small := nonisolated_lt28 i nonisolated
  let j : Fin 14 := ⟨i.val - 14,by omega⟩
  have eq : (⟨14 + j.val,by omega⟩ : Fin 50) = i := Fin.ext (by dsimp [j]; omega)
  have ht' : ∀ b, markedMiddle M b =
      (representativeRow ⟨14 + j.val,by omega⟩ (middle b)).map move.toEmbedding := by
    rw [eq]
    exact ht
  exact split_join_cases (both M j layoutM move rows middle hm ht')
    (oneMissing M j layoutM move rows middle hm ht')

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
