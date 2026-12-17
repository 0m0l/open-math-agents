import Mathlib

/-!
# Convolution kernels of a discrete group von Neumann algebra

Source: https://mathoverflow.net/questions/23984

The question asks for an explicit description of elements of group von Neumann algebras and
crossed products, and asks about universal properties. We formalize the explicit-description
question for arbitrary discrete groups, the case raised in Yemon Choi's comment.

Let `G` be a discrete group. A bounded operator `T` on ℓ²(G) belongs to VN(G) exactly when
its matrix entries satisfy `Tₓᵧ = a(xy⁻¹)`, where its kernel `a` is the column `Tδ₁`. Given a
function `a : G → ℂ` and a nonnegative real `C`, the kernel comes from a unique element of
VN(G) of norm at most `C` exactly when every finite submatrix with entries `a(xy⁻¹)` has
Euclidean operator norm at most `C`. The finite test uses only the values of `a` and does
not assume that `a` is square summable.
-/

namespace OMA.S_mo_23984

open scoped ENNReal

noncomputable abbrev H (G : Type) := lp (fun _ : G => ℂ) 2
noncomputable abbrev Operator (G : Type) := H G →L[ℂ] H G

/-- The unit vector at a group element. -/
noncomputable def delta {G : Type} (y : G) : H G := by
  classical
  exact lp.single 2 y 1

/-- Reindex a square-summable function by a bijection of its indices. -/
noncomputable def reindex {G : Type} (e : Equiv.Perm G) : Operator G :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun x => f (e x), by
        apply memℓp_gen
        exact e.summable_iff.mpr ((lp.memℓp f).summable (by norm_num))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (by
      intro f
      have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
      change ‖(⟨fun x => f (e x), _⟩ : H G)‖ ≤ 1 * ‖f‖
      rw [one_mul, lp.norm_eq_tsum_rpow hp, lp.norm_eq_tsum_rpow hp f]
      exact le_of_eq (congrArg (fun r : ℝ => r ^ (1 / (2 : ℝ≥0∞).toReal))
        (e.tsum_eq (fun x => ‖f x‖ ^ (2 : ℝ≥0∞).toReal))))

/-- The left regular representation. -/
noncomputable def leftRegular {G : Type} [Group G] (g : G) : Operator G :=
  reindex (Equiv.mulLeft g⁻¹)

/-- The group von Neumann algebra in its bicommutant realization. -/
def groupVN (G : Type) [Group G] : Set (Operator G) :=
  Set.centralizer (Set.centralizer (Set.range (leftRegular (G := G))))

/-- A uniform Euclidean bound on the finite sections of the convolution matrix. -/
def finiteBound {G : Type} [Group G] (a : G → ℂ) (C : ℝ) : Prop :=
  ∀ (R S : Finset G) (c : G → ℂ),
    (∑ x ∈ R, ‖∑ y ∈ S, c y * a (x * y⁻¹)‖ ^ 2) ≤
      C ^ 2 * ∑ y ∈ S, ‖c y‖ ^ 2

theorem main :
    ∀ (G : Type) [Group G],
      (∀ T : Operator G,
        T ∈ groupVN G ↔ ∀ x y : G, T (delta y) x = T (delta 1) (x * y⁻¹)) ∧
      (∀ (a : G → ℂ) (C : ℝ), 0 ≤ C →
        (finiteBound a C ↔
          ∃! T : Operator G,
            T ∈ groupVN G ∧ ‖T‖ ≤ C ∧ ∀ x y : G, T (delta y) x = a (x * y⁻¹))) := by
  sorry

end OMA.S_mo_23984
