import Mathlib

/-! # Correct notion of "connected" for dga of bundle-valued forms
https://mathoverflow.net/questions/448808 -/

namespace OMA.S_mo_448808

/-- Parallel transport on the underlying real fibers of a flat bundle on a simply
connected base. Transport is independent of the path, so is indexed by endpoints.
In degree zero a parallel endomorphism is one that intertwines all transports. -/
def parallelEnd (M : Type*) (F : M → Type*) [∀ x, AddCommGroup (F x)]
    [∀ x, Module ℝ (F x)] (P : ∀ x y, F x ≃ₗ[ℝ] F y) : Subalgebra ℝ (∀ x, Module.End ℝ (F x)) where
  carrier := {s | ∀ x y v, P x y (s x v) = s y (P x y v)}
  mul_mem' := by
    intro a b ha hb x y v
    change P x y (a x (b x v)) = a y (b y (P x y v))
    rw [ha x y, hb x y]
  add_mem' := by
    intro a b ha hb x y v
    change P x y (a x v + b x v) = a y (P x y v) + b y (P x y v)
    rw [map_add, ha x y, hb x y]
  algebraMap_mem' := by
    intro r x y v
    change P x y (r • v) = r • P x y v
    exact map_smul _ _ _

theorem main :
    (∀ (M : Type*) (F : M → Type*) [∀ x, AddCommGroup (F x)]
      [∀ x, Module ℝ (F x)] (P : ∀ x y, F x ≃ₗ[ℝ] F y),
      (∀ x y z v, P y z (P x y v) = P x z v) →
      ∀ b : M, ∃ e : parallelEnd M F P ≃ₐ[ℝ] Module.End ℝ (F b),
        ∀ s, e s = s.val b) ∧
    (∃ a b : Module.End ℝ (ℝ × ℝ), a * b ≠ b * a) := by sorry

end OMA.S_mo_448808
