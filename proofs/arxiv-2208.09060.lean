import OMAStatements.S_arxiv_2208_09060
import Mathlib

namespace W289B
open OMA.S_arxiv_2208_09060

abbrev anti2 : PartialOrder (Fin 2) where
  le a b := a = b
  lt a b := a = b ∧ ¬ b = a
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h
  lt_iff_le_not_ge _ _ := Iff.rfl

theorem leRel_anti2 (a b : Fin 2) : leRel anti2 a b ↔ a = b := Iff.rfl

theorem toral_ge : ∀ n (P : Order n), Toral n P → 2 ≤ n := by
  intro n P h
  induction h with
  | @start n P h =>
    have h2 : 2 ≤ (extreme P).ncard := by
      rcases h with h | h
      · rcases h.1 with h | h <;> omega
      · rcases h.1 with h | h <;> omega
    have : (extreme P).ncard ≤ n := by
      have := Set.ncard_le_ncard (Set.subset_univ (extreme P))
      simpa [Set.ncard_univ] using this
    omega
  | @extend n m k Q S P _ _ hg ih =>
    obtain ⟨f, _⟩ := hg
    have := Fintype.card_le_of_embedding f
    simp at this
    omega

def phi : Form 2 where
  toFun X := X 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem phi_apply (X : Mat 2) : phi X = X 0 0 := rfl

def B0 : Mat 2 := Matrix.diagonal ![1, -1]

theorem contact_anti2 : contact anti2 := by
  refine ⟨phi, B0, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro i j hij
      rw [leRel_anti2] at hij
      simp [B0, Matrix.diagonal_apply_ne _ hij]
    · simp [B0, Matrix.trace, Fin.sum_univ_two]
  · simp [phi_apply, B0]
  · intro X
    constructor
    · rintro ⟨⟨hinc, htr⟩, _⟩
      refine ⟨X 0 0, ?_⟩
      have h01 : X 0 1 = 0 := hinc 0 1 (by rw [leRel_anti2]; decide)
      have h10 : X 1 0 = 0 := hinc 1 0 (by rw [leRel_anti2]; decide)
      have htr' : X 0 0 + X 1 1 = 0 := by
        simpa [Matrix.trace, Fin.sum_univ_two] using htr
      ext i j
      fin_cases i <;> fin_cases j <;> simp [B0, h01, h10] <;> linear_combination htr'
    · rintro ⟨c, rfl⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i j hij
        rw [leRel_anti2] at hij
        simp [B0, Matrix.diagonal_apply_ne _ hij]
      · simp [B0, Matrix.trace, Fin.sum_univ_two]
      · intro Y _
        simp only [bracket, map_sub, phi_apply, B0]
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
        ring

theorem not_conn : ¬ (comparabilityGraph anti2).Connected := by
  intro h
  have hb : comparabilityGraph anti2 = ⊥ := by
    ext a b
    simp only [comparabilityGraph, comparable, leRel_anti2]
    simp only [SimpleGraph.bot_adj, iff_false]
    rintro ⟨h1, h2 | h2⟩
    · exact h1 h2
    · exact h1 h2.symm
  have := h.preconnected (0 : Fin 2) 1
  rw [hb, SimpleGraph.reachable_bot] at this
  exact absurd this (by decide)

end W289B

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2208_09060.main) := by
  intro h
  have h2 := (h.2 2 W289B.anti2 (by norm_num) (fun a b hab => le_of_eq ((W289B.leRel_anti2 a b).1 hab))
    W289B.not_conn).1 W289B.contact_anti2
  obtain ⟨a, b, A, B, _, hA, _, hB, e, _⟩ := h2
  have := Fintype.card_congr e
  simp at this
  have := W289B.toral_ge a A hA
  have := W289B.toral_ge b B hB
  omega
