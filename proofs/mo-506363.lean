import OMAStatements.S_mo_506363

open OMA.S_mo_506363

namespace MO506363

abbrev m := Matrix (Fin 3) (Fin 3) ℚ

def M : m := !![1, 0, 0; 1, 1, 0; 0, 0, 1]
def N : m := !![1, 0, 0; 0, 1, 0; 0, 1, 1]

def s : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def t : Equiv.Perm (Fin 3) := Equiv.swap 1 2
-- Its permutation matrix sends the basis vectors in the order 0 → 1 → 2 → 0.
def p : Equiv.Perm (Fin 3) := s.trans t

lemma a : (p.permMatrix ℚ)⁻¹ = (p⁻¹).permMatrix ℚ := by
  apply Matrix.inv_eq_right_inv
  decide +kernel

lemma b : conj p M = N := by
  rw [conj, a]
  decide +kernel

lemma c : AuslanderRegular M := by
  let B : m := !![1, 0, 0; -1, 1, 0; 0, 0, 1]
  have h : M⁻¹ = B := Matrix.inv_eq_right_inv (by dsimp only [B]; decide +kernel)
  refine ⟨s, !![1, -1, 0; 0, -1, 0; 0, 0, -1], ?_, ?_⟩
  · simp [IsUpper, Fin.forall_fin_succ]
  · rw [h]
    dsimp only [B]
    decide +kernel

lemma d : IsBruhat M (s.permMatrix ℚ) ∧ IsBruhat N (t.permMatrix ℚ) := by
  refine ⟨⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], !![1, 1, 0; 0, -1, 0; 0, 0, 1], ?_, ?_, ?_, ?_, ?_⟩,
   ⟨!![1, 0, 0; 0, 1, 1; 0, 0, 1], !![1, 0, 0; 0, 1, 1; 0, 0, -1], ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals first
    | (rw [isUnit_iff_ne_zero, Matrix.det_fin_three]; decide +kernel)
    | decide +kernel
    | simp [IsUpper, Fin.forall_fin_succ]

end MO506363

open MO506363

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506363.main) := by
  intro h
  have i : Independent M := h 3 M
    (by simp [Fin.forall_fin_succ, M]) (by simp [IsLowerUni, Fin.forall_fin_succ, M]) c
  have l : IsLowerUni (conj p M) := by
    rw [b]
    simp [IsLowerUni, Fin.forall_fin_succ, N]
  obtain ⟨u, v⟩ := d
  have he := i p l s t u (b ▸ v)
  rw [conj, a] at he
  -- The two permutations send the first basis vector to different rows.
  have e := congrArg (fun A : m => A 1 0) he
  exact (by decide +kernel :
    s.permMatrix ℚ 1 0 ≠
      (p.permMatrix ℚ * t.permMatrix ℚ * (p⁻¹).permMatrix ℚ) 1 0) e

