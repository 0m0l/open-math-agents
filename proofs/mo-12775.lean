import OMAStatements.S_mo_12775

open OMA.S_mo_12775

namespace OMA.P_mo_12775

lemma card_pair_le_two {V : Type} [DecidableEq V] (a b : V) :
    ({a, b} : Finset V).card ≤ 2 := by
  simpa using Finset.card_insert_le a ({b} : Finset V)

lemma ne_of_card_eq_three {V : Type} [DecidableEq V] {x y z : V}
    (h : ({x, y, z} : Finset V).card = 3) : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have heq : ({x, x, z} : Finset V) = {x, z} := by ext u; simp
    rw [heq] at h
    have hle := card_pair_le_two x z
    omega
  · rintro rfl
    have heq : ({x, y, x} : Finset V) = {x, y} := by ext u; simp; tauto
    rw [heq] at h
    have hle := card_pair_le_two x y
    omega
  · rintro rfl
    have heq : ({x, y, y} : Finset V) = {x, y} := by ext u; simp
    rw [heq] at h
    have hle := card_pair_le_two x y
    omega

lemma adj_perm {V : Type} [DecidableEq V] {H : Set (Finset V)} {a b c a' b' c' : V}
    (heq : ({a, b, c} : Finset V) = {a', b', c'}) (h : Adj H a b c) : Adj H a' b' c' := by
  rw [Adj] at h ⊢
  rwa [← heq]

end OMA.P_mo_12775

theorem OMA.solution : type_of% @OMA.S_mo_12775.main := by
  intro V _ H hH
  constructor
  · rintro ⟨i, j, k, ⟨l, hijl, hjlk, hlki⟩, hijk⟩
    obtain ⟨hij, hik, hjk⟩ := OMA.P_mo_12775.ne_of_card_eq_three (hH _ hijk)
    obtain ⟨_, hil, hjl⟩ := OMA.P_mo_12775.ne_of_card_eq_three (hH _ hijl)
    obtain ⟨_, _, hlk⟩ := OMA.P_mo_12775.ne_of_card_eq_three (hH _ hjlk)
    refine ⟨i, j, k, l, hij, hik, hil, hjk, hjl, hlk.symm, hijk, hijl, ?_, ?_⟩
    · exact OMA.P_mo_12775.adj_perm (by ext u; simp; tauto) hlki
    · exact OMA.P_mo_12775.adj_perm (by ext u; simp; tauto) hjlk
  · rintro ⟨a, b, c, d, _, _, _, _, _, _, habc, habd, hacd, hbcd⟩
    refine ⟨a, b, c, ⟨d, habd, ?_, ?_⟩, habc⟩
    · exact OMA.P_mo_12775.adj_perm (by ext u; simp; tauto) hbcd
    · exact OMA.P_mo_12775.adj_perm (by ext u; simp; tauto) hacd
