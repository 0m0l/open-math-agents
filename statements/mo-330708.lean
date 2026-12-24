import Mathlib

/-!
# Galois group for triply tangent planes of generic algebraic surface in projective 3-space

Source: https://mathoverflow.net/questions/330708
Credit: @chenyangsu

MathOverflow 330708 asks, by analogy with Joe Harris's 1979 theorem that the Galois group of
the bitangents of a generic plane curve of degree d >= 5 is the full symmetric group, what the
Galois group is for the triply tangent (tritangent) planes of a generic algebraic surface of
degree d >= 4 in projective 3-space P^3 (whose count over C is given by Salmon's formula
t(d) = d (d - 2) (d^7 - 4 d^6 + 7 d^5 - 45 d^4 + 114 d^3 - 111 d^2 + 548 d - 960) / 6).

For every base field k of characteristic zero (covering both the geometric monodromy group
over C and the arithmetic Galois group over Q) and every degree d >= 4, the generic
homogeneous degree-d polynomial F_gen in four variables over K_d = Frac(k[a_alpha]) has
finitely many tritangent planes over the algebraic closure of K_d (at least d of them, hence
at least 4), and the Galois group Aut_{K_d}(algClosure K_d) acting on the set of tritangent
planes equals the full symmetric group.
-/

namespace OMA.S_mo_330708

/-- Index type of all homogeneous degree-`d` monomials in four variables. -/
abbrev Monom4 (d : ℕ) : Type :=
  {α : Fin 4 → Fin (d + 1) // (α 0 : ℕ) + α 1 + α 2 + α 3 = d}

/-- Exponent vector in `Fin 4 →₀ ℕ` associated with `α : Monom4 d`. -/
noncomputable def monom4Exp {d : ℕ} (α : Monom4 d) : Fin 4 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (α.1 i : ℕ))

/-- Function field of the space of homogeneous degree-`d` forms in four variables over `k`. -/
abbrev GenericSurfaceField (k : Type) [Field k] (d : ℕ) : Type :=
  FractionRing (MvPolynomial (Monom4 d) k)

/-- The generic homogeneous degree-`d` polynomial in four variables over `GenericSurfaceField k d`. -/
noncomputable def genericSurface (k : Type) [Field k] (d : ℕ) :
    MvPolynomial (Fin 4) (GenericSurfaceField k d) :=
  ∑ α : Monom4 d,
    MvPolynomial.monomial (monom4Exp α)
      (algebraMap (MvPolynomial (Monom4 d) k) (GenericSurfaceField k d) (MvPolynomial.X α))

/-- Base-change of `genericSurface k d` to the algebraic closure of `GenericSurfaceField k d`. -/
noncomputable def genericSurfaceBar (k : Type) [Field k] (d : ℕ) :
    MvPolynomial (Fin 4) (AlgebraicClosure (GenericSurfaceField k d)) :=
  MvPolynomial.map (algebraMap (GenericSurfaceField k d) _) (genericSurface k d)

/-- Points of projective 3-space `P^3(K)`. -/
abbrev ProjPoint (K : Type*) [Field K] : Type _ :=
  Projectivization K (Fin 4 → K)

/-- Planes in `P^3(K)`, parametrized by the dual projective 3-space `(P^3(K))^*`. -/
abbrev ProjPlane (K : Type*) [Field K] : Type _ :=
  Projectivization K (Fin 4 → K)

/-- A plane `H = [u]` is tangent to the surface `V(F)` at a point `p = [v]` if `p` lies on
`H ∩ V(F)` and the gradient `∇F(v)` is proportional to `u` (equivalently, `p` is a singular
point of the plane section `V(F) ∩ H`). -/
def IsTangentAt {K : Type*} [Field K] (F : MvPolynomial (Fin 4) K)
    (H : ProjPlane K) (p : ProjPoint K) : Prop :=
  ∃ (u v : Fin 4 → K) (hu : u ≠ 0) (hv : v ≠ 0),
    Projectivization.mk K u hu = H ∧
    Projectivization.mk K v hv = p ∧
    (∑ i : Fin 4, u i * v i) = 0 ∧
    MvPolynomial.eval v F = 0 ∧
    ∃ lam : K, ∀ i : Fin 4, MvPolynomial.eval v (MvPolynomial.pderiv i F) = lam * u i

/-- A plane `H` is triply tangent (tritangent) to `V(F)` if it is tangent to `V(F)` at at least
three distinct points of `P^3(K)`. -/
def IsTritangentPlane {K : Type*} [Field K] (F : MvPolynomial (Fin 4) K)
    (H : ProjPlane K) : Prop :=
  ∃ p₁ p₂ p₃ : ProjPoint K,
    p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧
    IsTangentAt F H p₁ ∧ IsTangentAt F H p₂ ∧ IsTangentAt F H p₃

/-- The type of tritangent planes of the generic degree-`d` surface over `k`. -/
abbrev TritangentPlanes (k : Type) [Field k] (d : ℕ) : Type :=
  {H : ProjPlane (AlgebraicClosure (GenericSurfaceField k d)) //
    IsTritangentPlane (genericSurfaceBar k d) H}

/-- Coordinatewise `σ`-semilinear map on `Fin 4 → K`. -/
def vecSemilinear {F K : Type*} [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) : (Fin 4 → K) →ₛₗ[σ.toRingHom] (Fin 4 → K) where
  toFun v i := σ (v i)
  map_add' _ _ := by ext i; exact map_add σ _ _
  map_smul' c v := by ext i; exact map_mul σ c (v i)

/-- Induced action of `σ : K ≃ₐ[F] K` on `P^3(K)` and `(P^3(K))^*`. -/
noncomputable def projMap {F K : Type*} [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) :
    Projectivization K (Fin 4 → K) → Projectivization K (Fin 4 → K) :=
  Projectivization.map (vecSemilinear σ)
    (show Function.Injective (vecSemilinear σ) from fun _ _ h => by
      ext i
      exact σ.injective (congrFun h i))

/-- Canonical action of `Aut_{K_d}(algClosure K_d)` on the tritangent planes of the generic
degree-`d` surface in `P^3`. -/
noncomputable def tritangentAction (k : Type) [Field k] (d : ℕ) :
    ((AlgebraicClosure (GenericSurfaceField k d)) ≃ₐ[GenericSurfaceField k d]
      (AlgebraicClosure (GenericSurfaceField k d))) →*
      Equiv.Perm (TritangentPlanes k d) :=
  let map_pres : ∀ (σ : (AlgebraicClosure (GenericSurfaceField k d)) ≃ₐ[GenericSurfaceField k d]
      (AlgebraicClosure (GenericSurfaceField k d)))
      (H : ProjPlane (AlgebraicClosure (GenericSurfaceField k d))),
      IsTritangentPlane (genericSurfaceBar k d) H →
      IsTritangentPlane (genericSurfaceBar k d) (projMap σ H) := by
    intro σ H ⟨p₁, p₂, p₃, h12, h13, h23, ht1, ht2, ht3⟩
    have hcomp : σ.toRingHom.comp
        (algebraMap (GenericSurfaceField k d) (AlgebraicClosure (GenericSurfaceField k d))) =
        algebraMap (GenericSurfaceField k d) (AlgebraicClosure (GenericSurfaceField k d)) := by
      ext x; exact σ.commutes x
    have hFmap : MvPolynomial.map σ.toRingHom (genericSurfaceBar k d) = genericSurfaceBar k d := by
      rw [genericSurfaceBar, MvPolynomial.map_map, hcomp]
    have hinj : Function.Injective (projMap σ) := by
      have : RingHomInvPair σ.toRingHom σ.symm.toRingHom :=
        ⟨by ext x; exact σ.symm_apply_apply x, by ext x; exact σ.apply_symm_apply x⟩
      exact Projectivization.map_injective (vecSemilinear σ) (fun _ _ h => by
        ext i; exact σ.injective (congrFun h i))
    have heval_map : ∀ (v : Fin 4 → AlgebraicClosure (GenericSurfaceField k d))
        (q : MvPolynomial (Fin 4) (AlgebraicClosure (GenericSurfaceField k d))),
        MvPolynomial.eval (vecSemilinear σ v) (MvPolynomial.map σ.toRingHom q) =
          σ (MvPolynomial.eval v q) := by
      intro v q
      rw [MvPolynomial.eval_map]
      exact (MvPolynomial.hom_eval₂ q (RingHom.id _) σ.toRingHom v).symm
    have htan : ∀ p, IsTangentAt (genericSurfaceBar k d) H p →
        IsTangentAt (genericSurfaceBar k d) (projMap σ H) (projMap σ p) := by
      intro p ⟨u, v, hu, hv, hH, hp, huv, hFv, lam, hgrad⟩
      have hu' : vecSemilinear σ u ≠ 0 := by
        intro h0
        apply hu
        ext i
        exact σ.injective (by change σ (u i) = σ 0; rw [map_zero]; exact congrFun h0 i)
      have hv' : vecSemilinear σ v ≠ 0 := by
        intro h0
        apply hv
        ext i
        exact σ.injective (by change σ (v i) = σ 0; rw [map_zero]; exact congrFun h0 i)
      refine ⟨vecSemilinear σ u, vecSemilinear σ v, hu', hv', ?_, ?_, ?_, ?_, σ lam, ?_⟩
      · rw [← hH, projMap, Projectivization.map_mk]
      · rw [← hp, projMap, Projectivization.map_mk]
      · calc
          ∑ i : Fin 4, vecSemilinear σ u i * vecSemilinear σ v i
              = ∑ i : Fin 4, σ (u i * v i) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                exact (map_mul σ (u i) (v i)).symm
          _ = σ (∑ i : Fin 4, u i * v i) := (map_sum σ _ _).symm
          _ = 0 := by rw [huv, map_zero]
      · have hev : MvPolynomial.eval (vecSemilinear σ v) (genericSurfaceBar k d) =
            σ (MvPolynomial.eval v (genericSurfaceBar k d)) := by
          conv_lhs => rw [← hFmap]
          exact heval_map v (genericSurfaceBar k d)
        rw [hev, hFv, map_zero]
      · intro i
        have hpderiv : MvPolynomial.map σ.toRingHom
            (MvPolynomial.pderiv i (genericSurfaceBar k d)) =
            MvPolynomial.pderiv i (genericSurfaceBar k d) := by
          rw [← MvPolynomial.pderiv_map, hFmap]
        have hev : MvPolynomial.eval (vecSemilinear σ v)
            (MvPolynomial.pderiv i (genericSurfaceBar k d)) =
            σ (MvPolynomial.eval v (MvPolynomial.pderiv i (genericSurfaceBar k d))) := by
          conv_lhs => rw [← hpderiv]
          exact heval_map v (MvPolynomial.pderiv i (genericSurfaceBar k d))
        rw [hev, hgrad i, map_mul]
        rfl
    exact ⟨projMap σ p₁, projMap σ p₂, projMap σ p₃,
      fun h => h12 (hinj h), fun h => h13 (hinj h), fun h => h23 (hinj h),
      htan p₁ ht1, htan p₂ ht2, htan p₃ ht3⟩
  have hproj_comp : ∀ (σ τ : (AlgebraicClosure (GenericSurfaceField k d)) ≃ₐ[GenericSurfaceField k d]
      (AlgebraicClosure (GenericSurfaceField k d)))
      (H : ProjPlane (AlgebraicClosure (GenericSurfaceField k d))),
      projMap (σ * τ) H = projMap σ (projMap τ H) := by
    intro σ τ H
    induction H using Projectivization.ind with
    | h u hu =>
      rw [projMap, projMap, projMap,
        Projectivization.map_mk, Projectivization.map_mk, Projectivization.map_mk]
      rfl
  have hproj_one : ∀ (H : ProjPlane (AlgebraicClosure (GenericSurfaceField k d))),
      projMap (1 : (AlgebraicClosure (GenericSurfaceField k d)) ≃ₐ[GenericSurfaceField k d]
        (AlgebraicClosure (GenericSurfaceField k d))) H = H := by
    intro H
    induction H using Projectivization.ind with
    | h u hu =>
      rw [projMap, Projectivization.map_mk]
      rfl
  { toFun := fun σ =>
      { toFun := fun H => ⟨projMap σ H.1, map_pres σ H.1 H.2⟩
        invFun := fun H => ⟨projMap σ.symm H.1, map_pres σ.symm H.1 H.2⟩
        left_inv := fun H => by
          apply Subtype.ext
          change projMap σ.symm (projMap σ H.1) = H.1
          rw [← hproj_comp, show σ.symm * σ = 1 by ext x; exact σ.symm_apply_apply x, hproj_one]
        right_inv := fun H => by
          apply Subtype.ext
          change projMap σ (projMap σ.symm H.1) = H.1
          rw [← hproj_comp, show σ * σ.symm = 1 by ext x; exact σ.apply_symm_apply x, hproj_one] }
    map_one' := by
      ext H
      exact hproj_one H.1
    map_mul' := fun σ τ => by
      ext H
      exact hproj_comp σ τ H.1 }

/-- The Galois group acting on the tritangent planes of the generic degree-`d` surface in `P^3`. -/
noncomputable def tritangentGaloisGroup (k : Type) [Field k] (d : ℕ) :
    Subgroup (Equiv.Perm (TritangentPlanes k d)) :=
  (tritangentAction k d).range

theorem main :
    ∀ (k : Type) [Field k] [CharZero k] (d : ℕ), 4 ≤ d →
      Finite (TritangentPlanes k d) ∧
      d ≤ Nat.card (TritangentPlanes k d) ∧
      tritangentGaloisGroup k d = ⊤ := by
  sorry

end OMA.S_mo_330708
