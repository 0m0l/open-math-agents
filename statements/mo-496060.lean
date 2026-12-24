import Mathlib

/-!
# Critical points of linear functions on Brieskorn varieties

Source: https://mathoverflow.net/questions/496060
Where the claims appear:
- Question body: the Brieskorn manifold `Σ_{2,2,2,3,5} = {z ∈ ℂ^5 : z_1^2 + z_2^2 + z_3^2 + z_4^3 + z_5^5 = 0} ∩ S^9`,
  together with the general Brieskorn intersection `Σ(e) = {z ∈ ℂ^n : ∑ z_j^{e_j} = 0, ∑ |z_j|^2 = 1}`.
- Question comment [2] (Will Sawin): for any `w ∈ ℂ^n`, the real linear functional
  `f_w(z) = Re(∑ z_j w_j)` has a critical point at `z ∈ Σ(e)` if and only if `w` is an `ℝ`-linear
  combination of `(e_j z_j^{e_j - 1})`, `(i e_j z_j^{e_j - 1})`, and `(conj z_j)`.

This formalization establishes:
1. The exact Fréchet derivatives (`HasFDerivAt`) of `Re (∑ z_j^{e_j})`, `Im (∑ z_j^{e_j})`,
   `∑ |z_j|^2`, and `f_w(z) = Re (∑ z_j w_j)` over `ℝ`.
2. Regularity / transversality: whenever `∀ j, 1 ≤ e j`, at every `z ∈ Σ(e)` the three constraint
   vectors `grad1 e z = (e_j z_j^{e_j - 1})`, `grad2 e z = (i e_j z_j^{e_j - 1})`, and
   `grad3 z = (conj z_j)` are `ℝ`-linearly independent, so the Zariski/differential tangent space
   `brieskornTangent e z` has real dimension `2n - 3` (in particular, `7` for `Σ_{2,2,2,3,5}`).
3. Exact critical-point characterization (Comment [2]): for every `z ∈ Σ(e)` and `w : Fin n → ℂ`,
   `d(f_w)_z` vanishes on `brieskornTangent e z` if and only if `w` is an `ℝ`-linear combination of
   `grad1 e z`, `grad2 e z`, and `grad3 z`.
4. Compactness of `Σ(e)`, existence of global maximum and minimum of `f_w` on every nonempty `Σ(e)`,
   and explicit nonemptiness / critical vs non-critical verification on `Σ_{2,2,2,3,5}`.

Not formalized here: Reeb's theorem, the converse of Reeb's theorem, or the existence of a specific
`w ∈ ℂ^5` for which `f_w` has exactly two critical points on `Σ_{2,2,2,3,5}` (which the question
asks about).

Credit: @yhay81
-/

namespace OMA.S_mo_496060

/-- The Brieskorn polynomial `F_e(z) = ∑ z_j^{e_j}`. -/
def brieskornPoly (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, z j ^ e j

/-- Squared Euclidean norm `∑ |z_j|^2` on `ℂ^n`. -/
def unitSphereEq (n : ℕ) (z : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, Complex.normSq (z j)

/-- The Brieskorn link `Σ(e) = {z ∈ ℂ^n : ∑ z_j^{e_j} = 0, ∑ |z_j|^2 = 1}`. -/
def brieskornSet (n : ℕ) (e : Fin n → ℕ) : Set (Fin n → ℂ) :=
  {z | brieskornPoly n e z = 0 ∧ unitSphereEq n z = 1}

/-- The real linear function `f_w(z) = Re (∑ z_j w_j)`. -/
def heightFn (n : ℕ) (w z : Fin n → ℂ) : ℝ :=
  (∑ j : Fin n, z j * w j).re

/-- The real Euclidean inner product on `ℂ^n`. -/
def realInnerC (n : ℕ) (u v : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, ((u j).re * (v j).re + (u j).im * (v j).im)

/-- First constraint vector `(e_j z_j^{e_j - 1})`. -/
def grad1 (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => (e j : ℂ) * z j ^ (e j - 1)

/-- Second constraint vector `(i e_j z_j^{e_j - 1})`. -/
def grad2 (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => Complex.I * ((e j : ℂ) * z j ^ (e j - 1))

/-- Third constraint vector `(conj z_j)`. -/
def grad3 (n : ℕ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun j => star (z j)

/-- Continuous `ℝ`-linear differential of `Re F_e` at `z`. -/
def dReF (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℝ :=
  { toFun := fun v => (∑ j : Fin n, grad1 n e z j * v j).re
    map_add' := fun u v => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_re]
    map_smul' := fun r u => by
      simp only [Pi.smul_apply, Complex.real_smul, mul_left_comm, ← Finset.mul_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        RingHom.id_apply, smul_eq_mul]
    cont := by
      refine Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun j _ => ?_)
      exact continuous_const.mul (continuous_apply j) }

/-- Continuous `ℝ`-linear differential of `Im F_e` at `z`. -/
def dImF (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℝ :=
  { toFun := fun v => (∑ j : Fin n, grad1 n e z j * v j).im
    map_add' := fun u v => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.add_im]
    map_smul' := fun r u => by
      simp only [Pi.smul_apply, Complex.real_smul, mul_left_comm, ← Finset.mul_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        RingHom.id_apply, smul_eq_mul]
    cont := by
      refine Complex.continuous_im.comp (continuous_finsetSum Finset.univ fun j _ => ?_)
      exact continuous_const.mul (continuous_apply j) }

/-- Continuous `ℝ`-linear differential of `∑ |z_j|^2` at `z`. -/
def dSphere (n : ℕ) (z : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℝ :=
  { toFun := fun v => 2 * realInnerC n z v
    map_add' := fun u v => by
      simp only [realInnerC, Pi.add_apply, Complex.add_re, Complex.add_im]
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      apply Finset.sum_congr rfl; intro j _; ring
    map_smul' := fun r u => by
      simp only [realInnerC, Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
        RingHom.id_apply, smul_eq_mul]
      rw [show (∑ j : Fin n, ((z j).re * (r * (u j).re) + (z j).im * (r * (u j).im))) =
            r * ∑ j : Fin n, ((z j).re * (u j).re + (z j).im * (u j).im) by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring]
      ring
    cont := by
      refine continuous_const.mul (continuous_finsetSum Finset.univ fun j _ => ?_)
      exact (continuous_const.mul (Complex.continuous_re.comp (continuous_apply j))).add
        (continuous_const.mul (Complex.continuous_im.comp (continuous_apply j))) }

/-- Continuous `ℝ`-linear differential of `f_w`. -/
def dHeight (n : ℕ) (w : Fin n → ℂ) : (Fin n → ℂ) →L[ℝ] ℝ :=
  { toFun := fun v => heightFn n w v
    map_add' := fun u v => by
      simp only [heightFn, Pi.add_apply, add_mul, Finset.sum_add_distrib, Complex.add_re]
    map_smul' := fun r u => by
      simp only [heightFn, Pi.smul_apply, Complex.real_smul, mul_assoc, ← Finset.mul_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        RingHom.id_apply, smul_eq_mul]
    cont := by
      refine Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun j _ => ?_)
      exact (continuous_apply j).mul continuous_const }

/-- Tangent space to `Σ(e)` at `z` as the common kernel of the three constraint differentials. -/
noncomputable def brieskornTangent (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ) : Submodule ℝ (Fin n → ℂ) :=
  LinearMap.ker (dReF n e z).toLinearMap ⊓
    LinearMap.ker (dImF n e z).toLinearMap ⊓
    LinearMap.ker (dSphere n z).toLinearMap

theorem main : (∀ (n : ℕ) (e : Fin n → ℕ) (z w : Fin n → ℂ), (∀ j, 1 ≤ e j) → HasFDerivAt (fun x => (brieskornPoly n e x).re) (dReF n e z) z ∧ HasFDerivAt (fun x => (brieskornPoly n e x).im) (dImF n e z) z ∧ HasFDerivAt (unitSphereEq n) (dSphere n z) z ∧ HasFDerivAt (heightFn n w) (dHeight n w) z) ∧ (∀ (n : ℕ) (e : Fin n → ℕ) (z : Fin n → ℂ), (∀ j, 1 ≤ e j) → z ∈ brieskornSet n e → LinearIndependent ℝ ![grad1 n e z, grad2 n e z, grad3 n z] ∧ Module.finrank ℝ (brieskornTangent n e z) + 3 = 2 * n) ∧ (∀ (n : ℕ) (e : Fin n → ℕ) (z w : Fin n → ℂ), (∀ j, 1 ≤ e j) → z ∈ brieskornSet n e → ((∀ v ∈ brieskornTangent n e z, dHeight n w v = 0) ↔ ∃ α β γ : ℝ, w = α • grad1 n e z + β • grad2 n e z + γ • grad3 n z)) ∧ (∀ (n : ℕ) (e : Fin n → ℕ) (w : Fin n → ℂ), IsCompact (brieskornSet n e) ∧ ((brieskornSet n e).Nonempty → (∃ zmax ∈ brieskornSet n e, IsMaxOn (heightFn n w) (brieskornSet n e) zmax) ∧ (∃ zmin ∈ brieskornSet n e, IsMinOn (heightFn n w) (brieskornSet n e) zmin))) ∧ (let e0 : Fin 5 → ℕ := ![2, 2, 2, 3, 5]; ∃ z0 ∈ brieskornSet 5 e0, Module.finrank ℝ (brieskornTangent 5 e0 z0) = 7 ∧ (∃ w1 : Fin 5 → ℂ, ¬ ∀ v ∈ brieskornTangent 5 e0 z0, dHeight 5 w1 v = 0) ∧ (∃ w2 : Fin 5 → ℂ, w2 ≠ 0 ∧ ∀ v ∈ brieskornTangent 5 e0 z0, dHeight 5 w2 v = 0)) := by sorry

end OMA.S_mo_496060
