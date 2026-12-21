import OMAReductions.R_oeis_a164014_R2

namespace OMA.R_oeis_a164014_R2_H1_R1

open OMA.S_oeis_a164014

/-- For `k ≡ 36 (mod 48)`, `x = (2, 2, 2, 2, 1, ..., 1)` satisfies
`∑ i, x i ^ 2 = k + 12 = z * 16 = z * ∏ i, x i` with `z = (k + 12) / 16 ≠ k`. -/
private theorem not_isTerm_of_mod_48_eq_36 (k : ℕ) (hk : k % 48 = 36) : ¬ IsTerm k := by
  intro ⟨_, huniq⟩
  have hk4 : 4 ≤ k := by omega
  let x : Fin k → ℕ := fun i => if i.val < 4 then 2 else 1
  let S : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => i.val < 4)
  have hS_eq :
      S = ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin k)) := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  have hS_card : S.card = 4 := by
    rw [hS_eq]
    simp [Fin.ext_iff]
  have hpos : ∀ i : Fin k, 0 < x i := by
    intro i
    dsimp [x]
    split_ifs <;> omega
  have hsum : ∑ i : Fin k, x i ^ 2 = k + 12 := by
    have hsq : ∀ i : Fin k, x i ^ 2 = 1 + if i.val < 4 then 3 else 0 := by
      intro i
      dsimp [x]
      split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_add_distrib]
    rw [show (∑ i : Fin k, if i.val < 4 then 3 else 0) = ∑ _i ∈ S, 3 from by
      symm
      exact Finset.sum_filter (s := Finset.univ) (p := fun i : Fin k => i.val < 4) (f := fun _ => 3)]
    simp [Finset.sum_const, hS_card]
  have hprod : ∏ i : Fin k, x i = 16 := by
    have hx : ∀ i : Fin k, x i = if i.val < 4 then 2 else 1 := fun _ => rfl
    simp_rw [hx]
    rw [show (∏ i : Fin k, if i.val < 4 then 2 else 1) = ∏ _i ∈ S, 2 from by
      symm
      exact Finset.prod_filter (s := Finset.univ) (p := fun i : Fin k => i.val < 4) (f := fun _ => 2)]
    simp [Finset.prod_const, hS_card]
  have hsol : HasSolution k ((k + 12) / 16) := by
    refine ⟨x, hpos, ?_⟩
    rw [hsum, hprod]
    omega
  have heq : (k + 12) / 16 = k := huniq ((k + 12) / 16) hsol
  omega

/-- Multiples of 48. -/
def H1 : Prop := {k : ℕ | IsTerm k ∧ k % 48 = 0}.Finite

/-- Residue class `k ≡ 12 (mod 48)`. -/
def H2 : Prop := {k : ℕ | IsTerm k ∧ k % 48 = 12}.Finite

/-- Residue class `k ≡ 24 (mod 48)`. -/
def H3 : Prop := {k : ℕ | IsTerm k ∧ k % 48 = 24}.Finite

theorem main : H1 → H2 → H3 → OMA.R_oeis_a164014_R2.H1 := by
  intro h1 h2 h3
  exact ((h1.union h2).union h3).subset fun k hk => by
    rcases hk with ⟨hterm, hmod⟩
    have hcases : k % 48 = 0 ∨ k % 48 = 12 ∨ k % 48 = 24 ∨ k % 48 = 36 := by omega
    rcases hcases with h0 | h12 | h24 | h36
    · exact Or.inl (Or.inl ⟨hterm, h0⟩)
    · exact Or.inl (Or.inr ⟨hterm, h12⟩)
    · exact Or.inr ⟨hterm, h24⟩
    · exact (not_isTerm_of_mod_48_eq_36 k h36 hterm).elim

end OMA.R_oeis_a164014_R2_H1_R1
