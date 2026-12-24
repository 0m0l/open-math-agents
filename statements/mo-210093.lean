import Mathlib
/-! # Deformations of Ext rings
https://mathoverflow.net/questions/210093

Take A = M = ℚ[X]. Present N by generators e and v_i (i natural), with relations
X v_i = 0. Tensoring a presentation evaluates its relation matrix, so the fiber
is the cokernel below. Since M specializes to the free rank-one module over the
fiber field, Hom below is Ext in degree zero (all higher groups vanish).
-/
namespace OMA.S_mo_210093
abbrev V := ℕ →₀ ℚ
noncomputable def rel (q : ℚ) : V →ₗ[ℚ] ℚ × V :=
  (0 : V →ₗ[ℚ] ℚ).prod (Polynomial.X.eval q • LinearMap.id)
abbrev Fiber (q : ℚ) := (ℚ × V) ⧸ (rel q).range
theorem main : (∀ q : ℚ, q ≠ 0 → Module.Finite ℚ (ℚ →ₗ[ℚ] Fiber q)) ∧
    ¬ Module.Finite ℚ (ℚ →ₗ[ℚ] Fiber 0) := by sorry
end OMA.S_mo_210093
