import Mathlib

open CategoryTheory

/-!
# Coh(P^1) is not equivalent to finite-dimensional representations of the Kronecker quiver

Source: https://mathoverflow.net/questions/466660 (ninth comment on the question).

While the bounded derived categories D^b(Coh(P^1_k)) and D^b(Rep_k(K_2)) are equivalent, the
comment observes that the underlying abelian categories Coh(P^1_k) and Rep_k(K_2) (finite-
dimensional representations of the Kronecker quiver 0 => 1) are not equivalent.

This formalizes that over any field k:
1. Rep_k(K_2) has no infinite strictly descending chain of monomorphisms (every object has
   finite total dimension dim V_0 + dim V_1, which strictly drops along any non-isomorphic
   monomorphism), and contains a nonzero simple projective object (0, k, 0, 0).
2. Coh(P^1_k), represented via gluing of finitely generated modules over the standard affine
   charts k[t] and k[s] along k[t, t^-1] with s = t^-1, contains the infinite strictly descending
   chain of line bundles ... -> O(-2) -> O(-1) -> O(0) (each a monomorphism that is not an
   isomorphism).
3. Consequently, there is no equivalence of categories Coh(P^1_k) ≌ Rep_k(K_2).

The derived equivalence and the main question on Gromov-Witten invariants are not formalized.

Credit: @yhay81
-/

namespace OMA.S_mo_466660

universe u

/-- Finite-dimensional representations of the Kronecker quiver `0 ⇉ 1` over `k`. -/
structure KroneckerRep (k : Type u) [Field k] where
  V0 : Type u
  V1 : Type u
  add0 : AddCommGroup V0
  mod0 : @Module k V0 _ add0.toAddCommMonoid
  fin0 : @Module.Finite k V0 _ add0.toAddCommMonoid mod0
  add1 : AddCommGroup V1
  mod1 : @Module k V1 _ add1.toAddCommMonoid
  fin1 : @Module.Finite k V1 _ add1.toAddCommMonoid mod1
  a : @LinearMap k k _ _ (RingHom.id k) V0 V1 add0.toAddCommMonoid add1.toAddCommMonoid mod0 mod1
  b : @LinearMap k k _ _ (RingHom.id k) V0 V1 add0.toAddCommMonoid add1.toAddCommMonoid mod0 mod1

instance (k : Type u) [Field k] (X : KroneckerRep k) : AddCommGroup X.V0 := X.add0
instance (k : Type u) [Field k] (X : KroneckerRep k) : Module k X.V0 := X.mod0
instance (k : Type u) [Field k] (X : KroneckerRep k) : Module.Finite k X.V0 := X.fin0
instance (k : Type u) [Field k] (X : KroneckerRep k) : AddCommGroup X.V1 := X.add1
instance (k : Type u) [Field k] (X : KroneckerRep k) : Module k X.V1 := X.mod1
instance (k : Type u) [Field k] (X : KroneckerRep k) : Module.Finite k X.V1 := X.fin1

/-- Morphisms in `KroneckerRep k`. -/
structure KroneckerHom {k : Type u} [Field k] (X Y : KroneckerRep k) where
  f0 : X.V0 →ₗ[k] Y.V0
  f1 : X.V1 →ₗ[k] Y.V1
  comm_a : f1.comp X.a = Y.a.comp f0
  comm_b : f1.comp X.b = Y.b.comp f0

instance (k : Type u) [Field k] : Category (KroneckerRep k) where
  Hom := KroneckerHom
  id X := ⟨LinearMap.id, LinearMap.id, rfl, rfl⟩
  comp f g :=
    ⟨g.f0.comp f.f0, g.f1.comp f.f1,
     by rw [LinearMap.comp_assoc, f.comm_a, ← LinearMap.comp_assoc, g.comm_a, LinearMap.comp_assoc],
     by rw [LinearMap.comp_assoc, f.comm_b, ← LinearMap.comp_assoc, g.comm_b, LinearMap.comp_assoc]⟩
  id_comp _ := by cases ‹KroneckerHom _ _›; rfl
  comp_id _ := by cases ‹KroneckerHom _ _›; rfl
  assoc _ _ _ := rfl

/-- Standard chart map `k[t] →ₐ[k] k[t, t⁻¹]` sending `X ↦ T 1`. -/
noncomputable def chart0 (k : Type u) [Field k] : Polynomial k →ₐ[k] LaurentPolynomial k :=
  Polynomial.aeval (LaurentPolynomial.T 1)

/-- Standard chart map `k[s] →ₐ[k] k[t, t⁻¹]` sending `X ↦ T (-1)`. -/
noncomputable def chart1 (k : Type u) [Field k] : Polynomial k →ₐ[k] LaurentPolynomial k :=
  Polynomial.aeval (LaurentPolynomial.T (-1))

/-- Coherent sheaves on `ℙ¹_k`, glued from finitely generated `k[t]`- and `k[s]`-modules
along their common localization over `k[t, t⁻¹]` (with `s = t⁻¹`). -/
structure CohP1 (k : Type u) [Field k] where
  M0 : Type u
  M1 : Type u
  M01 : Type u
  add0 : AddCommGroup M0
  mod0 : @Module (Polynomial k) M0 _ add0.toAddCommMonoid
  fin0 : @Module.Finite (Polynomial k) M0 _ add0.toAddCommMonoid mod0
  add1 : AddCommGroup M1
  mod1 : @Module (Polynomial k) M1 _ add1.toAddCommMonoid
  fin1 : @Module.Finite (Polynomial k) M1 _ add1.toAddCommMonoid mod1
  add01 : AddCommGroup M01
  mod01 : @Module (LaurentPolynomial k) M01 _ add01.toAddCommMonoid
  r0 : @AddMonoidHom M0 M01 add0.toAddZero add01.toAddZero
  r1 : @AddMonoidHom M1 M01 add1.toAddZero add01.toAddZero
  r0_smul : ∀ (p : Polynomial k) (m : M0),
    r0 (@SMul.smul _ _ mod0.toSMul p m) = @SMul.smul _ _ mod01.toSMul (chart0 k p) (r0 m)
  r1_smul : ∀ (q : Polynomial k) (m : M1),
    r1 (@SMul.smul _ _ mod1.toSMul q m) = @SMul.smul _ _ mod01.toSMul (chart1 k q) (r1 m)
  r0_surj : ∀ z : M01, ∃ (m : M0) (n : ℕ),
    @SMul.smul _ _ mod01.toSMul (LaurentPolynomial.T (n : ℤ)) z = r0 m
  r1_surj : ∀ z : M01, ∃ (m : M1) (n : ℕ),
    @SMul.smul _ _ mod01.toSMul (LaurentPolynomial.T (-(n : ℤ))) z = r1 m
  r0_ker : ∀ m : M0, r0 m = 0 ↔
    ∃ n : ℕ, @SMul.smul _ _ mod0.toSMul (Polynomial.X ^ n) m = 0
  r1_ker : ∀ m : M1, r1 m = 0 ↔
    ∃ n : ℕ, @SMul.smul _ _ mod1.toSMul (Polynomial.X ^ n) m = 0

instance (k : Type u) [Field k] (F : CohP1 k) : AddCommGroup F.M0 := F.add0
instance (k : Type u) [Field k] (F : CohP1 k) : Module (Polynomial k) F.M0 := F.mod0
instance (k : Type u) [Field k] (F : CohP1 k) : Module.Finite (Polynomial k) F.M0 := F.fin0
instance (k : Type u) [Field k] (F : CohP1 k) : AddCommGroup F.M1 := F.add1
instance (k : Type u) [Field k] (F : CohP1 k) : Module (Polynomial k) F.M1 := F.mod1
instance (k : Type u) [Field k] (F : CohP1 k) : Module.Finite (Polynomial k) F.M1 := F.fin1
instance (k : Type u) [Field k] (F : CohP1 k) : AddCommGroup F.M01 := F.add01
instance (k : Type u) [Field k] (F : CohP1 k) : Module (LaurentPolynomial k) F.M01 := F.mod01

/-- Morphisms in `CohP1 k`. -/
structure CohP1Hom {k : Type u} [Field k] (F G : CohP1 k) where
  f0 : F.M0 →ₗ[Polynomial k] G.M0
  f1 : F.M1 →ₗ[Polynomial k] G.M1
  f01 : F.M01 →ₗ[LaurentPolynomial k] G.M01
  comm0 : ∀ m : F.M0, G.r0 (f0 m) = f01 (F.r0 m)
  comm1 : ∀ m : F.M1, G.r1 (f1 m) = f01 (F.r1 m)

noncomputable instance (k : Type u) [Field k] : Category (CohP1 k) where
  Hom := CohP1Hom
  id F := ⟨LinearMap.id, LinearMap.id, LinearMap.id, fun _ => rfl, fun _ => rfl⟩
  comp f g :=
    ⟨g.f0.comp f.f0, g.f1.comp f.f1, g.f01.comp f.f01,
     fun m => (g.comm0 (f.f0 m)).trans (congrArg g.f01 (f.comm0 m)),
     fun m => (g.comm1 (f.f1 m)).trans (congrArg g.f01 (f.comm1 m))⟩
  id_comp _ := by cases ‹CohP1Hom _ _›; rfl
  comp_id _ := by cases ‹CohP1Hom _ _›; rfl
  assoc _ _ _ := rfl

theorem main :
    ∀ (k : Type u) [Field k],
      (¬ ∃ (X : ℕ → KroneckerRep k) (f : ∀ n, X (n + 1) ⟶ X n),
        ∀ n, Mono (f n) ∧ ¬ IsIso (f n)) ∧
      (∃ S : KroneckerRep k,
        ¬ (Subsingleton S.V0 ∧ Subsingleton S.V1) ∧
        (∀ (Y : KroneckerRep k) (g : Y ⟶ S), Mono g → (g.f0 = 0 ∧ g.f1 = 0) ∨ IsIso g) ∧
        (∀ (X : KroneckerRep k) (p : X ⟶ S), Epi p → ∃ s : S ⟶ X, s ≫ p = 𝟙 S)) ∧
      (∃ (F : ℕ → CohP1 k) (ι : ∀ n, F (n + 1) ⟶ F n),
        ∀ n, Mono (ι n) ∧ ¬ IsIso (ι n)) ∧
      IsEmpty (CohP1 k ≌ KroneckerRep k) := by
  sorry

end OMA.S_mo_466660
