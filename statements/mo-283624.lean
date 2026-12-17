import Mathlib.Algebra.CharP.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Cohomologies of `[V/GLₙ]` in characteristic `p` for a representation `V` of `GLₙ`

Formalization of MathOverflow problem `mo-283624`.

For a group `G` acting `k`-linearly on a `k`-vector space `M`, we model group cohomology
`H^q(G, M)` via the standard homogeneous bar cochain complex on `G`-equivariant functions
`(Fin (q + 1) → G) → M` with simplicial coboundary `barDiff`.

1. **Center-action vanishing**: If a central element `z ∈ Z(G)` acts on `M` by a scalar `λ ≠ 1`,
   then `H^q(G, M) = 0` in all degrees `q ≥ 0` (via the simplicial prism contracting homotopy).
2. **Tautological direct sum `V = (k^n)^⊕m` in arbitrary characteristic**: Over any infinite field
   `k` (in particular, any algebraically closed field of any characteristic `p`), `GL_n(k)` acts
   trivially on the degree-`0` constants of `Γ(V) = k[X_{j,i}]`, and every positive-degree
   homogeneous piece `Γ(V)_d` (`d > 0`) has `H^q(GL_n(k), Γ(V)_d) = 0` for all `q ≥ 0`,
   independently of `p`.
3. **Characteristic-`2` higher cohomology when the center acts trivially**: Over any field `k`
   of characteristic `2` with `|k| > 2`, the Frobenius-twisted determinant-shifted representation
   `V₂ = (k²)^{(1)} ⊗ det⁻¹` of `GL₂(k)` has trivial center action yet non-vanishing first
   cohomology `H¹(GL₂(k), V₂) ≠ 0`.
-/

namespace OMA.S_mo_283624

open scoped BigOperators
open Matrix

/-- A homogeneous `q`-cochain `f : (Fin (q + 1) → G) → M` is `G`-equivariant for `ρ`. -/
def IsEquivariantCochain {G : Type*} [Group G] {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : G →* (M →ₗ[k] M)) {q : ℕ} (f : (Fin (q + 1) → G) → M) : Prop :=
  ∀ (g : G) (x : Fin (q + 1) → G), f (fun i => g * x i) = ρ g (f x)

/-- The homogeneous bar coboundary map `d : C^q(G, M) → C^{q+1}(G, M)`. -/
def barDiff {G : Type*} {k : Type*} [Ring k]
    {M : Type*} [AddCommGroup M] [Module k M] {q : ℕ}
    (f : (Fin (q + 1) → G) → M) : (Fin (q + 2) → G) → M :=
  fun x => ∑ i : Fin (q + 2), ((-1 : k) ^ (i : ℕ)) • f (x ∘ Fin.succAbove i)

/-- Vanishing of group cohomology `H^q(G, M) = 0` in the homogeneous bar complex. -/
def VanishingCohomology {G : Type*} [Group G] {k : Type*} [Field k]
    {M : Type*} [AddCommGroup M] [Module k M]
    (ρ : G →* (M →ₗ[k] M)) : ℕ → Prop
  | 0 => ∀ f : (Fin 1 → G) → M,
      IsEquivariantCochain ρ f → barDiff (k := k) f = 0 → f = 0
  | q + 1 => ∀ f : (Fin (q + 2) → G) → M,
      IsEquivariantCochain ρ f → barDiff (k := k) f = 0 →
        ∃ b : (Fin (q + 1) → G) → M,
          IsEquivariantCochain ρ b ∧ barDiff (k := k) b = f

/-- The central scalar matrix `t · I_n` in `GL_n(k)`. -/
def scalarGL {k : Type*} [CommRing k] (n : ℕ) (t : kˣ) : GL (Fin n) k where
  val := (t : k) • (1 : Matrix (Fin n) (Fin n) k)
  inv := ((t⁻¹ : kˣ) : k) • (1 : Matrix (Fin n) (Fin n) k)
  val_inv := by
    simp [smul_smul]
  inv_val := by
    simp [smul_smul]

/-- The linear action of `GL_n(k)` on the coordinate ring `Γ((k^n)^⊕m) = k[X_{j,i}]`. -/
noncomputable def tautPolyAction {k : Type*} [CommRing k] {n m : ℕ}
    (g : GL (Fin n) k) :
    MvPolynomial (Fin m × Fin n) k →ₐ[k] MvPolynomial (Fin m × Fin n) k :=
  MvPolynomial.aeval fun p : Fin m × Fin n =>
    ∑ l : Fin n, (g : Matrix (Fin n) (Fin n) k) l p.2 • MvPolynomial.X (p.1, l)

/-- The `GL_n(k)`-representation on the degree-`d` homogeneous piece `Γ((k^n)^⊕m)_d`. -/
noncomputable def tautHomRep {k : Type*} [Field k] (n m d : ℕ) :
    GL (Fin n) k →*
      (MvPolynomial.homogeneousSubmodule (Fin m × Fin n) k d →ₗ[k]
        MvPolynomial.homogeneousSubmodule (Fin m × Fin n) k d) where
  toFun g :=
    (tautPolyAction g).toLinearMap.restrict fun p hp => by
      have h1 : ∀ s : Fin m × Fin n,
          (∑ l : Fin n, (g : Matrix (Fin n) (Fin n) k) l s.2 •
            (MvPolynomial.X (s.1, l) : MvPolynomial (Fin m × Fin n) k)).IsHomogeneous 1 := by
        intro s
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun l _ => ?_
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        simpa using (MvPolynomial.isHomogeneous_C (σ := Fin m × Fin n)
          ((g : Matrix (Fin n) (Fin n) k) l s.2)).mul (MvPolynomial.isHomogeneous_X k (s.1, l))
      change (tautPolyAction g p).IsHomogeneous d
      rw [p.as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
      have hdeg : s.degree = d := by
        by_contra hne
        exact (MvPolynomial.mem_support_iff.mp hs) (hp.coeff_eq_zero hne)
      rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod, map_prod]
      have hC : tautPolyAction (n := n) (m := m) g (MvPolynomial.C (p.coeff s)) =
          MvPolynomial.C (p.coeff s) := by
        simp [tautPolyAction]
      rw [hC]
      have hprod : (∏ i ∈ s.support, (tautPolyAction (n := n) (m := m) g (MvPolynomial.X i)) ^ s i).IsHomogeneous
          (∑ i ∈ s.support, s i) := by
        clear hdeg hp hs p d hC
        induction s.support using Finset.induction_on with
        | empty =>
          simpa using MvPolynomial.isHomogeneous_one (σ := Fin m × Fin n) k
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.sum_insert ha]
          have ha1 : (tautPolyAction (n := n) (m := m) g (MvPolynomial.X a)).IsHomogeneous 1 := by
            simpa [tautPolyAction] using h1 a
          have hapow : ((tautPolyAction (n := n) (m := m) g (MvPolynomial.X a)) ^ s a).IsHomogeneous (s a) := by
            simpa using ha1.pow (s a)
          exact hapow.mul ih
      have hsum_deg : ∑ i ∈ s.support, s i = d := hdeg
      rw [hsum_deg] at hprod
      have hprod' :
          (∏ i ∈ s.support, tautPolyAction (n := n) (m := m) g ((MvPolynomial.X i) ^ s i)).IsHomogeneous d := by
        simpa [map_pow] using hprod
      simpa using (MvPolynomial.isHomogeneous_C (σ := Fin m × Fin n) (p.coeff s)).mul hprod'
  map_one' := by
    ext ⟨p, hp⟩
    have h1 : tautPolyAction (k := k) (n := n) (m := m) 1 = AlgHom.id k _ := by
      apply MvPolynomial.algHom_ext
      rintro ⟨j, i⟩
      simp [tautPolyAction, Matrix.one_apply]
    simp [h1]
  map_mul' g h := by
    ext ⟨p, hp⟩
    have hmul : tautPolyAction (k := k) (n := n) (m := m) (g * h) =
        (tautPolyAction g).comp (tautPolyAction h) := by
      apply MvPolynomial.algHom_ext
      rintro ⟨j, i⟩
      simp only [tautPolyAction, AlgHom.comp_apply, MvPolynomial.aeval_X, map_sum, map_smul,
        Units.val_mul, Matrix.mul_apply, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [smul_smul, mul_comm]
    simp [hmul]

/-- The Frobenius-twisted determinant-shifted representation `V₂ = (k²)^{(1)} ⊗ det⁻¹`
of `GL₂(k)` over a field `k` of characteristic `2`. -/
def frobTwistRep (k : Type*) [Field k] [CharP k 2] :
    GL (Fin 2) k →* ((k × k) →ₗ[k] (k × k)) where
  toFun g :=
    { toFun := fun v =>
        ((((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
            (((g : Matrix (Fin 2) (Fin 2) k) 0 0) ^ 2 * v.1 +
              ((g : Matrix (Fin 2) (Fin 2) k) 0 1) ^ 2 * v.2),
          (((Matrix.GeneralLinearGroup.det g)⁻¹ : kˣ) : k) *
            (((g : Matrix (Fin 2) (Fin 2) k) 1 0) ^ 2 * v.1 +
              ((g : Matrix (Fin 2) (Fin 2) k) 1 1) ^ 2 * v.2))
      map_add' := fun u v => by
        ext <;> simp <;> ring
      map_smul' := fun r v => by
        ext <;> simp <;> ring }
  map_one' := by
    apply LinearMap.ext
    rintro ⟨a, c⟩
    apply Prod.ext <;> simp
  map_mul' g h := by
    apply LinearMap.ext
    rintro ⟨a, c⟩
    have h2 : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have hsq : ∀ x y : k, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      calc (x + y) ^ 2 = x ^ 2 + (2 : k) * (x * y) + y ^ 2 := by ring
        _ = x ^ 2 + y ^ 2 := by rw [h2]; ring
    apply Prod.ext
    · simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_inv,
        Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hsq, hsq]
      ring
    · simp only [Module.End.mul_apply, LinearMap.coe_mk, AddHom.coe_mk, map_mul, mul_inv,
        Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hsq, hsq]
      ring

theorem main :
    (∀ {G : Type*} [Group G] {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
      (ρ : G →* (M →ₗ[k] M)) (z : G) (lam : k),
      (∀ g : G, z * g = g * z) →
      (∀ m : M, ρ z m = lam • m) →
      lam ≠ 1 →
      ∀ q : ℕ, VanishingCohomology ρ q) ∧
    (∀ {k : Type*} [Field k] [Infinite k] (n m : ℕ),
      (∀ (g : GL (Fin n) k) (c : k),
        tautPolyAction (n := n) (m := m) g (MvPolynomial.C c) = MvPolynomial.C c) ∧
      (∀ (d : ℕ), 0 < d → ∀ q : ℕ, VanishingCohomology (tautHomRep (k := k) n m d) q)) ∧
    (∀ {k : Type*} [Field k] [CharP k 2],
      (∃ t : k, t ≠ 0 ∧ t ≠ 1) →
      (∀ t : kˣ, frobTwistRep k (scalarGL 2 t) = LinearMap.id) ∧
      ¬ VanishingCohomology (frobTwistRep k) 1) := by
  sorry

end OMA.S_mo_283624
