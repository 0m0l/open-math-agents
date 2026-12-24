import OMAStatements.S_mo_152726
import Mathlib

-- MathOverflow 152726, Jay Taylor's comment. For p = 3, n = 2, m = 1, Γ contains
-- g = [[1,1],[0,1]] and h = [[1,0],[0,2]] with gh = [[1,2],[0,2]] ≠ [[1,1],[0,2]] = hg, while
-- Multiplicative (ZMod 3) × GL_1(F_3) is commutative; a group isomorphism would make Γ abelian.

namespace OMA.Proof_mo_152726

open OMA.S_mo_152726

def g : GL (Fin 2) (ZMod 3) := ⟨!![1, 1; 0, 1], !![1, 2; 0, 1], by decide, by decide⟩
def h : GL (Fin 2) (ZMod 3) := ⟨!![1, 0; 0, 2], !![1, 0; 0, 2], by decide, by decide⟩

lemma g_mem : g ∈ Gamma 2 1 3 := by
  intro i hi
  have : i = 0 := Fin.ext (by omega)
  subst this
  decide

lemma h_mem : h ∈ Gamma 2 1 3 := by
  intro i hi
  have : i = 0 := Fin.ext (by omega)
  subst this
  decide

lemma gh_ne : g * h ≠ h * g := by
  intro e
  have := congrArg (fun u : GL (Fin 2) (ZMod 3) => (u : Matrix (Fin 2) (Fin 2) (ZMod 3)) 0 1) e
  revert this
  decide

lemma comm_target (x y : Multiplicative (Fin 1 → ZMod 3) × GL (Fin (2 - 1)) (ZMod 3)) :
    x * y = y * x := by
  refine Prod.ext (mul_comm _ _) ?_
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

theorem not_main : ¬ (∀ p n m : ℕ, p.Prime → 1 ≤ m → m ≤ n →
    Nonempty (Gamma n m p ≃* Multiplicative (Fin m → ZMod p) × GL (Fin (n - m)) (ZMod p))) := by
  intro hall
  obtain ⟨e⟩ := hall 3 2 1 (by norm_num) le_rfl (by norm_num)
  apply gh_ne
  have h1 : (⟨g, g_mem⟩ : Gamma 2 1 3) * ⟨h, h_mem⟩ = ⟨h, h_mem⟩ * ⟨g, g_mem⟩ := by
    apply e.injective
    rw [map_mul, map_mul, comm_target]
  exact congrArg Subtype.val h1

end OMA.Proof_mo_152726

open OMA.Proof_mo_152726 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_152726.main) := not_main
