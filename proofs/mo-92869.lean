import OMAStatements.S_mo_92869
import Mathlib

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_92869.main := by
  intro V _ _ G _ ht hc
  classical
  obtain ⟨f⟩ := hc
  have reg (v w : V) : G.degree v = G.degree w := by
    obtain ⟨e, he⟩ := ht v w
    rw [← he, e.degree_eq]
  have hd (v : V) : 2 * G.degree v + 1 = Fintype.card V := by
    have h := f.degree_eq v
    have h' := G.degree_compl (f v)
    have hlt := G.degree_lt_card_verts (f v)
    have hr := reg v (f v)
    omega
  refine ⟨?_, hd⟩
  cases isEmpty_or_nonempty V with
  | inl h => exact Or.inl (Fintype.card_eq_zero)
  | inr h =>
    right
    obtain ⟨v⟩ := h
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [fun w => reg w v, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hs
    have hh := hd v
    have hm := congrArg (fun n : ℕ => n % 2) hs
    rw [Nat.mul_mod] at hm
    have hn : Fintype.card V % 2 = 1 := by omega
    rw [hn] at hm
    simp at hm
    omega
