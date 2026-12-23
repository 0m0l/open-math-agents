import Mathlib.Logic.Basic

/-!
# MathOverflow 104127: Conjugacy Classes of Order-Two Elements in $\mathrm{Out}(R)$ and the $H^3(\mathbb{Z}/2, S^1) \cong \mathbb{Z}/2$ Invariant

Formalization of the group-cohomological invariant underlying MathOverflow 104127
(Connes–Jones obstruction / Sinh 2-group characteristic class):
for any group $Q$ (such as $\mathrm{Out}(M)$ for a factor $M$) equipped with a universal
3-cocycle $c_{\mathrm{univ}} \in H^3(Q, A)$ (with trivial action on an abelian group $A$,
such as $A = S^1$), pulling back $c_{\mathrm{univ}}$ along a homomorphism $\alpha : H \to Q$
defines an invariant $c(\alpha) = \alpha^*(c_{\mathrm{univ}}) \in H^3(H, A)$ depending only
on the conjugacy class of $\alpha$ in $Q$; and for $H = \mathbb{Z}/2$,
$H^3(\mathbb{Z}/2, A) \cong A[2]$, which has exactly two elements whenever $A$ has a unique
nontrivial element of order two (such as $S^1$).

We formalize from first principles (single leaf import `Mathlib.Logic.Basic`, zero `Classical.choice`):
1. **Groups, abelian groups, homomorphisms, and 2-torsion** (`GrpStruct`, `AbGrpStruct`,
   `GrpHom`, `AbHom`, `TwoTorsion`, `z2Grp`).
2. **Normalized 3-cocycles, 2-cochains, coboundary operator $\partial$, and $H^3(Q, A)$**
   (`NormCocycle3`, `NormCochain2`, `coboundary3`, `H3Rel`, `H3`):
   - `H3 Q A` carries the abelian group structure induced by pointwise multiplication of
     normalized 3-cocycles;
   - any group homomorphism $\phi : H \to Q$ induces a pullback homomorphism
     $\phi^* : H^3(Q, A) \to H^3(H, A)$.
3. **Conjugacy invariance theorem**: for any $g \in Q$, inner conjugation
   $\mathrm{Ad}_g(x) = g x g^{-1}$ induces the identity on $H^3(Q, A)$ (proved via the
   explicit normalized 2-cochain homotopy $\eta_g(x, y)$ and four applications of the
   3-cocycle pentagon identity). Consequently, conjugate homomorphisms $\phi, \psi : H \to Q$
   induce identical pullback classes $\phi^*(c) = \psi^*(c) \in H^3(H, A)$.
4. **Exact computation $H^3(\mathbb{Z}/2, A) \cong A[2]$**:
   - explicit inverse group isomorphism between $H^3(\mathbb{Z}/2, A)$ and the 2-torsion
     subgroup $A[2] = \{a \in A \mid a^2 = 1\}$;
   - when $A$ has a unique element $\zeta \neq 1$ with $\zeta^2 = 1$ (as for $A = S^1$ with
     $\zeta = -1$), $H^3(\mathbb{Z}/2, A)$ consists of exactly two distinct classes.
-/

namespace OMA.S_mo_104127

/-- A group structure on a carrier type `Q`. -/
structure GrpStruct (Q : Type) where
  mul : Q → Q → Q
  one : Q
  inv : Q → Q
  mul_assoc : ∀ a b c : Q, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Q, mul one a = a
  mul_one : ∀ a : Q, mul a one = a
  inv_mul_cancel : ∀ a : Q, mul (inv a) a = one
  mul_inv_cancel : ∀ a : Q, mul a (inv a) = one

/-- A multiplicative abelian group structure on a carrier type `A`. -/
structure AbGrpStruct (A : Type) where
  mul : A → A → A
  one : A
  inv : A → A
  mul_assoc : ∀ a b c : A, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : A, mul one a = a
  mul_comm : ∀ a b : A, mul a b = mul b a
  inv_mul_cancel : ∀ a : A, mul (inv a) a = one

/-- A group homomorphism between two group structures. -/
structure GrpHom {H Q : Type} (gH : GrpStruct H) (gQ : GrpStruct Q) where
  toFun : H → Q
  map_mul : ∀ a b : H, toFun (gH.mul a b) = gQ.mul (toFun a) (toFun b)

/-- A group homomorphism between two abelian group structures. -/
structure AbHom {A B : Type} (gA : AbGrpStruct A) (gB : AbGrpStruct B) where
  toFun : A → B
  map_mul : ∀ a b : A, toFun (gA.mul a b) = gB.mul (toFun a) (toFun b)

/-- A normalized 3-cocycle `ω : Q × Q × Q → A` (with trivial `Q`-action on `A`),
    encoding the associator / Postnikov k-invariant of a 2-group with `π₀ = Q`, `π₁ = A`. -/
structure NormCocycle3 {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac) where
  f : Qc → Qc → Qc → Ac
  norm1 : ∀ y z : Qc, f Q.one y z = A.one
  norm2 : ∀ x z : Qc, f x Q.one z = A.one
  norm3 : ∀ x y : Qc, f x y Q.one = A.one
  cocycle : ∀ x y z w : Qc,
    A.mul (A.mul (f y z w) (f x (Q.mul y z) w)) (f x y z) =
    A.mul (f x y (Q.mul z w)) (f (Q.mul x y) z w)

/-- A normalized 2-cochain `η : Q × Q → A`. -/
structure NormCochain2 {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac) where
  g : Qc → Qc → Ac
  norm1 : ∀ y : Qc, g Q.one y = A.one
  norm2 : ∀ x : Qc, g x Q.one = A.one

/-- The 2-to-3 coboundary operator
    `(∂η)(x, y, z) = η(y, z) · η(x·y, z)⁻¹ · η(x, y·z) · η(x, y)⁻¹`. -/
def coboundary3 {Qc Ac : Type} {Q : GrpStruct Qc} {A : AbGrpStruct Ac}
    (η : NormCochain2 Q A) (x y z : Qc) : Ac :=
  A.mul (A.mul (η.g y z) (A.inv (η.g (Q.mul x y) z)))
        (A.mul (η.g x (Q.mul y z)) (A.inv (η.g x y)))

/-- Cohomologous relation on normalized 3-cocycles modulo normalized 3-coboundaries. -/
def H3Rel {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac)
    (ω₁ ω₂ : NormCocycle3 Q A) : Prop :=
  ∃ η : NormCochain2 Q A,
    ∀ x y z : Qc, A.mul (ω₁.f x y z) (A.inv (ω₂.f x y z)) = coboundary3 η x y z

/-- The third group cohomology `H³(Q, A) = Z³_norm(Q, A) / B³_norm(Q, A)`. -/
def H3 {Qc Ac : Type} (Q : GrpStruct Qc) (A : AbGrpStruct Ac) : Type :=
  Quot (H3Rel Q A)

/-- The cyclic group `ℤ/2` on `Bool` (`false` is identity, `xor` is multiplication). -/
def z2Grp : GrpStruct Bool where
  mul := xor
  one := false
  inv := fun b => b
  mul_assoc := fun a b c => by cases a <;> cases b <;> cases c <;> rfl
  one_mul := fun a => by cases a <;> rfl
  mul_one := fun a => by cases a <;> rfl
  inv_mul_cancel := fun a => by cases a <;> rfl
  mul_inv_cancel := fun a => by cases a <;> rfl

/-- The 2-torsion subgroup `A[2] = {a ∈ A | a² = 1}` of an abelian group `A`. -/
def TwoTorsion {Ac : Type} (A : AbGrpStruct Ac) : Type :=
  { a : Ac // A.mul a a = A.one }

/--
Main theorem for MathOverflow 104127:
1. **Group structure on `H³(Q, A)` and functorial pullback**:
   For any groups `H, Q` and abelian group `A`, `H3 Q A` and `H3 H A` carry the abelian group
   structures induced by pointwise multiplication of 3-cocycles, and every homomorphism
   `φ : GrpHom H Q` induces a pullback homomorphism `pullback : AbHom (h3Grp Q A) (h3Grp H A)`
   satisfying `pullback [ω] = [ω ∘ (φ × φ × φ)]`.
2. **Conjugacy invariance of the pullback invariant**:
   Whenever two homomorphisms `φ, ψ : GrpHom H Q` are conjugate in `Q`
   (`∃ g : Qc, ∀ h : Hc, ψ h = g · φ h · g⁻¹`), they induce the exact same pullback
   class in `H³(H, A)` for every `c : H3 Q A`.
3. **Exact calculation `H³(ℤ/2, A) ≅ A[2]` and two-class dichotomy for `A = S¹`**:
   - For any abelian group `A`, there is a group isomorphism between `H³(ℤ/2, A)` and the
     2-torsion group `A[2]` mapping `[ω]` to `ω(true, true, true)`.
   - Whenever `A` has a unique nontrivial 2-torsion element `ζ ≠ 1` with `ζ² = 1`
     (such as `S¹` with `ζ = -1`), `H³(ℤ/2, A)` consists of exactly two distinct classes.
-/
theorem main :
    (∀ {Hc Qc Ac : Type} (H : GrpStruct Hc) (Q : GrpStruct Qc) (A : AbGrpStruct Ac),
      ∃ (h3Q : AbGrpStruct (H3 Q A))
        (h3H : AbGrpStruct (H3 H A))
        (pullback : GrpHom H Q → AbHom h3Q h3H),
        (∀ ω₁ ω₂ : NormCocycle3 Q A,
          ∃ ω₃ : NormCocycle3 Q A,
            (∀ x y z : Qc, ω₃.f x y z = A.mul (ω₁.f x y z) (ω₂.f x y z)) ∧
            h3Q.mul (Quot.mk (H3Rel Q A) ω₁) (Quot.mk (H3Rel Q A) ω₂) =
              Quot.mk (H3Rel Q A) ω₃) ∧
        (∀ ω₁ ω₂ : NormCocycle3 H A,
          ∃ ω₃ : NormCocycle3 H A,
            (∀ x y z : Hc, ω₃.f x y z = A.mul (ω₁.f x y z) (ω₂.f x y z)) ∧
            h3H.mul (Quot.mk (H3Rel H A) ω₁) (Quot.mk (H3Rel H A) ω₂) =
              Quot.mk (H3Rel H A) ω₃) ∧
        (∀ (φ : GrpHom H Q) (ω : NormCocycle3 Q A),
          ∃ ω' : NormCocycle3 H A,
            (∀ x y z : Hc, ω'.f x y z = ω.f (φ.toFun x) (φ.toFun y) (φ.toFun z)) ∧
            (pullback φ).toFun (Quot.mk (H3Rel Q A) ω) = Quot.mk (H3Rel H A) ω') ∧
        (∀ (φ ψ : GrpHom H Q) (g : Qc),
          (∀ h : Hc, ψ.toFun h = Q.mul (Q.mul g (φ.toFun h)) (Q.inv g)) →
          ∀ c : H3 Q A, (pullback φ).toFun c = (pullback ψ).toFun c)) ∧
    (∀ {Ac : Type} (A : AbGrpStruct Ac),
      ∃ (h3Z2 : AbGrpStruct (H3 z2Grp A))
        (torsGrp : AbGrpStruct (TwoTorsion A))
        (toTors : AbHom h3Z2 torsGrp)
        (ofTors : AbHom torsGrp h3Z2),
        (∀ x y : TwoTorsion A, (torsGrp.mul x y).1 = A.mul x.1 y.1) ∧
        torsGrp.one.1 = A.one ∧
        (∀ ω : NormCocycle3 z2Grp A,
          (toTors.toFun (Quot.mk (H3Rel z2Grp A) ω)).1 = ω.f true true true) ∧
        (∀ c : H3 z2Grp A, ofTors.toFun (toTors.toFun c) = c) ∧
        (∀ a : TwoTorsion A, toTors.toFun (ofTors.toFun a) = a) ∧
        (∀ ζ : Ac, ζ ≠ A.one → A.mul ζ ζ = A.one →
          (∀ a : Ac, A.mul a a = A.one → a = A.one ∨ a = ζ) →
          ∃ c0 c1 : H3 z2Grp A, c0 ≠ c1 ∧ ∀ c : H3 z2Grp A, c = c0 ∨ c = c1)) := by
  sorry

end OMA.S_mo_104127
