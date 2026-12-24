import OMAStatements.S_mo_392878

-- Problem: Hurwitz–Radon problem for ℚ^n
-- Upstream: formal-conjectures statements/mo-392878.lean:0 (declaration OMA.S_mo_392878.main)
-- Credit: @tugayabdulla (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
For `n = 6` the answer over `ℚ` is `1`, as over `ℝ`.

* One operator: a block rotation by a right angle.
* Two anticommuting `A₁, A₂` with `A₁² = A₂² = -I` would give an algebra map from the rational
  quaternions `ℍ[ℚ]` (a division ring of dimension `4`) to `End(ℚ⁶)`. Then `ℚ⁶` is a vector space
  over `ℍ[ℚ]`, and the tower law gives `4 * dim_ℍ = 6`, impossible.
-/

namespace OMA.S392878Proof

open OMA.S_mo_392878 Quaternion

/-- The block rotation `J ⊕ J ⊕ J`. -/
def J : Matrix (Fin 6) (Fin 6) ℚ :=
  !![0, -1, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0;
     0, 0, 0, -1, 0, 0;
     0, 0, 1, 0, 0, 0;
     0, 0, 0, 0, 0, -1;
     0, 0, 0, 0, 1, 0]

lemma J_transpose_mul : J.transpose * J = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_succ]

lemma J_mul : J * J = -1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [J, Matrix.mul_apply, Fin.sum_univ_succ]

lemma one_mem : 1 ∈ HRSet :=
  ⟨fun _ => J, fun _ => J_transpose_mul, fun _ => J_mul, fun i j h => (h (Subsingleton.elim i j)).elim⟩

abbrev V := Fin 6 → ℚ

/-- No two anticommuting square roots of `-1` in `M₆(ℚ)`. -/
lemma no_pair (A B : Matrix (Fin 6) (Fin 6) ℚ) (hA : A * A = -1) (hB : B * B = -1)
    (hAB : A * B + B * A = 0) : False := by
  let qb : QuaternionAlgebra.Basis (Matrix (Fin 6) (Fin 6) ℚ) (-1 : ℚ) 0 (-1) :=
    { i := A, j := B, k := A * B
      i_mul_i := by rw [hA]; simp
      j_mul_j := by rw [hB]; simp
      i_mul_j := rfl
      j_mul_i := by
        rw [zero_smul, zero_sub]
        exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hAB) }
  let φ : ℍ[ℚ] →ₐ[ℚ] Module.End ℚ V :=
    (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin 6)).toAlgHom.comp
      (QuaternionAlgebra.lift qb)
  letI : Module ℍ[ℚ] V := Module.compHom V φ.toRingHom
  haveI : IsScalarTower ℚ ℍ[ℚ] V := by
    constructor
    intro q h v
    change φ (q • h) v = q • φ h v
    rw [map_smul]; rfl
  have htower := Module.finrank_mul_finrank ℚ ℍ[ℚ] V
  rw [Quaternion.finrank_eq_four, Module.finrank_fin_fun] at htower
  omega

lemma le_one : ∀ m ∈ HRSet, m ≤ 1 := by
  rintro m ⟨A, -, hsq, hanti⟩
  by_contra hm
  push Not at hm
  exact no_pair (A ⟨0, by omega⟩) (A ⟨1, hm⟩) (hsq _) (hsq _)
    (hanti _ _ (by simp [Fin.ext_iff]))

end OMA.S392878Proof

theorem OMA.solution : type_of% @OMA.S_mo_392878.main :=
  ⟨OMA.S392878Proof.one_mem, OMA.S392878Proof.le_one⟩
