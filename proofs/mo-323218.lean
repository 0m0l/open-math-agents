import OMAStatements.S_mo_323218
import Mathlib
open OMA.S_mo_323218
private theorem shift {K : Type*} [CommMonoid K] (D : Skein K) (k : K) (n) (s : D.S n) : MonoidAlgebra.single k 1 * value D n s = value D n (D.attach k s) := by
  induction n with
  | zero => simp [value, D.base, MonoidAlgebra.single_mul_single]
  | succ n ih => simp [value, mul_sub, ih, D.plus, D.minus]
theorem OMA.solution : type_of% @OMA.S_mo_323218.main := by
  intro K _ D n
  have ideal (a : MonoidAlgebra ℤ K) x (hx : x ∈ layer D n) : a*x ∈ layer D n := by
    induction a using MonoidAlgebra.induction_on with
    | of k => exact (Submodule.span_le (p := (layer D n).comap (LinearMap.mulLeft ℤ (MonoidAlgebra.single k 1)))).2 (by rintro _ ⟨s,rfl⟩; exact Submodule.subset_span ⟨_, (shift D k n s).symm⟩) hx
    | add a b ha hb => rw [add_mul]; exact add_mem ha hb
    | smul z a ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ z ha
  exact ⟨fun x _ y hy => ideal x y hy, ideal⟩
