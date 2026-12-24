import Mathlib

open scoped BigOperators TensorProduct

/-!
# MathOverflow 465878: Resolutions of semi-free commutative dg algebras with f.g. cohomology

Source: https://mathoverflow.net/questions/465878

Let `k` be an algebraically closed field of characteristic `0`, and let
`A^• = (⋯ → A^i → A^{i+1} → ⋯ → A^{-1} → A^0 → 0 → ⋯)` be a non-positively graded commutative
differential graded `k`-algebra such that `H^j(A^•)` is a finitely generated `H^0(A)`-module for
every `j` (with `A^0` assumed to be a finitely generated `k`-algebra). Call `A` *semi-free* if
`A ≃ A^0 ⊗_k k[{X_l}_l]` as a `ℤ_{≤ 0}`-graded `A^0`-algebra, where `{X_l}_l` is a family of
homogeneous variables with `deg(X_l) < 0` and `k[{X_l}_l]` is the freely generated graded
commutative `k`-algebra on `{X_l}_l`.

Question (semi-free case): If `A` is semi-free (with `A^0` a finitely generated `k`-algebra and
each `H^j(A)` finitely generated over `H^0(A)`), does there always exist a dg `k`-subalgebra `B`
of `A` such that `B` is quasi-isomorphic to `A`, each `B^j` is a finitely generated `B^0`-module,
and `B` is semi-free?
-/

namespace OMA.S_mo_465878

/-- A non-positively graded commutative (in the Koszul sign sense) differential graded `k`-algebra
`A^•` with cohomological differential `d : A^i → A^{i+1}` satisfying `d^2 = 0` and the graded
Leibniz rule `d(a b) = d(a) b + (-1)^i a d(b)` for `a ∈ A^i`. -/
structure NonPosCDGA (k : Type) [Field k] where
  carrier : Type
  instRing : Ring carrier
  instAlgebra : Algebra k carrier
  grade : ℤ → Submodule k carrier
  decomp : DirectSum.Decomposition grade
  grade_pos_eq_bot : ∀ {i : ℤ}, 0 < i → grade i = ⊥
  one_mem : (1 : carrier) ∈ grade 0
  mul_mem : ∀ {i j : ℤ} {a b : carrier}, a ∈ grade i → b ∈ grade j → a * b ∈ grade (i + j)
  mul_comm_graded : ∀ {i j : ℤ} {a b : carrier},
    a ∈ grade i → b ∈ grade j → a * b = ((-1 : ℤ) ^ (i * j).natAbs) • (b * a)
  diff : carrier →ₗ[k] carrier
  diff_mem : ∀ {i : ℤ} {a : carrier}, a ∈ grade i → diff a ∈ grade (i + 1)
  diff_sq : ∀ a : carrier, diff (diff a) = 0
  leibniz : ∀ {i : ℤ} {a : carrier} (b : carrier),
    a ∈ grade i → diff (a * b) = diff a * b + ((-1 : ℤ) ^ i.natAbs) • (a * diff b)

namespace NonPosCDGA

instance instRingCarrier {k : Type} [Field k] (A : NonPosCDGA k) : Ring A.carrier :=
  A.instRing

instance instAlgebraCarrier {k : Type} [Field k] (A : NonPosCDGA k) : Algebra k A.carrier :=
  A.instAlgebra

/-- The degree-`0` `k`-subalgebra `A^0` of a non-positively graded commutative dg `k`-algebra. -/
def degZeroSubalgebra {k : Type} [Field k] (A : NonPosCDGA k) : Subalgebra k A.carrier where
  carrier := A.grade 0
  add_mem' ha hb := (A.grade 0).add_mem ha hb
  mul_mem' ha hb := (zero_add (0 : ℤ)) ▸ A.mul_mem ha hb
  one_mem' := A.one_mem
  algebraMap_mem' c :=
    (Algebra.algebraMap_eq_smul_one (R := k) (A := A.carrier) c).symm ▸
      (A.grade 0).smul_mem c A.one_mem

/-- The degree-`0` algebra `A^0` is commutative. -/
instance instCommRingDegZero {k : Type} [Field k] (A : NonPosCDGA k) :
    CommRing A.degZeroSubalgebra where
  toRing := (A.degZeroSubalgebra).toRing
  mul_comm a b := Subtype.ext
    ((A.mul_comm_graded a.2 b.2).trans (one_zsmul (b.1 * a.1)))

/-- The `i`-th differential `d^i : A^i →ₗ[k] A^{i+1}`. -/
def diffComp {k : Type} [Field k] (A : NonPosCDGA k) (i : ℤ) :
    A.grade i →ₗ[k] A.grade (i + 1) where
  toFun x := ⟨A.diff x.1, A.diff_mem x.2⟩
  map_add' x y := Subtype.ext (map_add A.diff x.1 y.1)
  map_smul' c x := Subtype.ext (map_smul A.diff c x.1)

/-- Degree-`j` cocycles `Z^j(A) = ker(d^j : A^j → A^{j+1})`. -/
def cocycles {k : Type} [Field k] (A : NonPosCDGA k) (j : ℤ) : Submodule k (A.grade j) :=
  LinearMap.ker (A.diffComp j)

instance instAddCommGroupGrade {k : Type} [Field k] (A : NonPosCDGA k) (j : ℤ) :
    AddCommGroup (A.grade j) :=
  Submodule.addCommGroup (A.grade j)

instance instAddCommGroupCocycles {k : Type} [Field k] (A : NonPosCDGA k) (j : ℤ) :
    AddCommGroup (A.cocycles j) :=
  Submodule.addCommGroup (A.cocycles j)

/-- Degree-`j` coboundaries `B^j(A) = im(d^{j-1} : A^{j-1} → A^j)`. -/
def coboundaries {k : Type} [Field k] (A : NonPosCDGA k) (j : ℤ) : Submodule k (A.grade j) where
  carrier := {x | ∃ y : A.grade (j - 1), A.diff y.1 = x.1}
  add_mem' := fun ⟨y₁, h₁⟩ ⟨y₂, h₂⟩ =>
    ⟨y₁ + y₂, (map_add A.diff y₁.1 y₂.1).trans (congr_arg₂ (· + ·) h₁ h₂)⟩
  zero_mem' := ⟨0, map_zero A.diff⟩
  smul_mem' := fun c _ ⟨y, h⟩ => ⟨c • y, (map_smul A.diff c y.1).trans (congr_arg (c • ·) h)⟩

/-- The `j`-th cohomology `k`-module `H^j(A^•) = Z^j(A) / B^j(A)`. -/
abbrev cohomology {k : Type} [Field k] (A : NonPosCDGA k) (j : ℤ) : Type :=
  ↥(A.cocycles j) ⧸ (A.coboundaries j).comap (A.cocycles j).subtype

/-- Left multiplication by a fixed `0`-cocycle on `H^j(A)`. -/
noncomputable def cohomMulLeft {k : Type} [Field k] (A : NonPosCDGA k) (j : ℤ)
    (a : A.cocycles 0) : A.cohomology j →ₗ[k] A.cohomology j :=
  Submodule.mapQ
    ((A.coboundaries j).comap (A.cocycles j).subtype)
    ((A.coboundaries j).comap (A.cocycles j).subtype)
    { toFun := fun z => ⟨⟨a.1.1 * z.1.1,
          Eq.mp (congr_arg (a.1.1 * z.1.1 ∈ A.grade ·) (zero_add j)) (A.mul_mem a.1.2 z.1.2)⟩,
        Subtype.ext (((A.leibniz z.1.1 a.1.2).trans
          (congr_arg₂ (· + ·)
            ((congr_arg (· * z.1.1) (congr_arg Subtype.val a.2)).trans (zero_mul z.1.1))
            ((one_zsmul (a.1.1 * A.diff z.1.1)).trans
              ((congr_arg (a.1.1 * ·) (congr_arg Subtype.val z.2)).trans (mul_zero a.1.1))))).trans
          (add_zero 0))⟩
      map_add' := fun z₁ z₂ => Subtype.ext (Subtype.ext (mul_add a.1.1 z₁.1.1 z₂.1.1))
      map_smul' := fun c z => Subtype.ext (Subtype.ext (mul_smul_comm c a.1.1 z.1.1)) }
    (fun _ ⟨y, hy⟩ =>
      ⟨⟨a.1.1 * y.1,
          Eq.mp (congr_arg (a.1.1 * y.1 ∈ A.grade ·) (zero_add (j - 1))) (A.mul_mem a.1.2 y.2)⟩,
        ((A.leibniz y.1 a.1.2).trans
          (congr_arg₂ (· + ·)
            ((congr_arg (· * y.1) (congr_arg Subtype.val a.2)).trans (zero_mul y.1))
            ((one_zsmul (a.1.1 * A.diff y.1)).trans (congr_arg (a.1.1 * ·) hy)))).trans
          (zero_add _)⟩)

/-- The canonical bilinear `H^0(A)`-module action on `H^j(A)`. -/
noncomputable def cohomAction {k : Type} [Field k] (A : NonPosCDGA k) (j : ℤ) :
    A.cohomology 0 →ₗ[k] A.cohomology j →ₗ[k] A.cohomology j :=
  Submodule.liftQ
    ((A.coboundaries 0).comap (A.cocycles 0).subtype)
    { toFun := A.cohomMulLeft j
      map_add' := fun a₁ a₂ => LinearMap.ext fun q =>
        Quotient.inductionOn' q fun z =>
          (congr_arg Submodule.Quotient.mk
            (Subtype.ext (Subtype.ext (add_mul a₁.1.1 a₂.1.1 z.1.1)))).trans
            (Submodule.Quotient.mk_add (R := k)
              (p := (A.coboundaries j).comap (A.cocycles j).subtype))
      map_smul' := fun c a => LinearMap.ext fun q =>
        Quotient.inductionOn' q fun z =>
          (congr_arg Submodule.Quotient.mk
            (Subtype.ext (Subtype.ext (smul_mul_assoc c a.1.1 z.1.1)))).trans
            (Submodule.Quotient.mk_smul (R := k)
              ((A.coboundaries j).comap (A.cocycles j).subtype) c _) }
    (fun _ ⟨u, hu⟩ => LinearMap.ext fun q =>
      Quotient.inductionOn' q fun z =>
      (Submodule.Quotient.mk_eq_zero _).mpr
        ⟨⟨u.1 * z.1.1,
          (show (0 - 1 : ℤ) + j = j - 1 from
            (congr_arg (· + j) (zero_sub (1 : ℤ))).trans
              ((add_comm (-1 : ℤ) j).trans (sub_eq_add_neg j 1).symm)) ▸
            A.mul_mem u.2 z.1.2⟩,
          ((A.leibniz z.1.1 u.2).trans
            (congr_arg₂ (· + ·) (congr_arg (· * z.1.1) hu)
              ((congr_arg ((-1 : ℤ) ^ (0 - 1 : ℤ).natAbs • ·)
                ((congr_arg (u.1 * ·) (congr_arg Subtype.val z.2)).trans (mul_zero u.1))).trans
                (smul_zero _)))).trans
            (add_zero _)⟩)

/-- `H^j(A^•)` is a finitely generated `H^0(A)`-module for every `j ∈ ℤ`. -/
def HasFGCohomology {k : Type} [Field k] (A : NonPosCDGA k) : Prop :=
  ∀ j : ℤ, ∃ S : Finset (A.cohomology j),
    ∀ c : A.cohomology j, ∃ coeff : A.cohomology j → A.cohomology 0,
      c = ∑ s ∈ S, A.cohomAction j (coeff s) s

/-- Each graded component `B^j` is a finitely generated `B^0`-module. -/
def HasFGComponents {k : Type} [Field k] (B : NonPosCDGA k) : Prop :=
  ∀ j : ℤ, ∃ S : Finset (B.grade j),
    ∀ x : B.grade j, ∃ coeff : B.grade j → B.grade 0,
      x.1 = ∑ s ∈ S, (coeff s).1 * s.1

end NonPosCDGA

/-- A morphism of non-positively graded commutative dg `k`-algebras. -/
structure DGHom {k : Type} [Field k] (A B : NonPosCDGA k) where
  toAlgHom : A.carrier →ₐ[k] B.carrier
  map_grade : ∀ {i : ℤ} {a : A.carrier}, a ∈ A.grade i → toAlgHom a ∈ B.grade i
  map_diff : ∀ a : A.carrier, toAlgHom (A.diff a) = B.diff (toAlgHom a)

/-- The `k`-linear map `H^j(f) : H^j(A) →ₗ[k] H^j(B)` induced by a dg `k`-algebra morphism. -/
noncomputable def onCohom {k : Type} [Field k] {A B : NonPosCDGA k} (f : DGHom A B) (j : ℤ) :
    A.cohomology j →ₗ[k] B.cohomology j :=
  Submodule.mapQ
    ((A.coboundaries j).comap (A.cocycles j).subtype)
    ((B.coboundaries j).comap (B.cocycles j).subtype)
    { toFun := fun z => ⟨⟨f.toAlgHom z.1.1, f.map_grade z.1.2⟩,
        Subtype.ext ((f.map_diff z.1.1).symm.trans
          ((congr_arg f.toAlgHom (congr_arg Subtype.val z.2)).trans (map_zero f.toAlgHom)))⟩
      map_add' := fun z₁ z₂ => Subtype.ext (Subtype.ext (map_add f.toAlgHom z₁.1.1 z₂.1.1))
      map_smul' := fun c z => Subtype.ext (Subtype.ext (map_smul f.toAlgHom c z.1.1)) }
    (fun _ ⟨y, hy⟩ =>
      ⟨⟨f.toAlgHom y.1, f.map_grade y.2⟩,
        (f.map_diff y.1).symm.trans (congr_arg f.toAlgHom hy)⟩)

/-- A dg `k`-algebra morphism `f : A → B` is a quasi-isomorphism if `H^j(f)` is bijective for
every `j ∈ ℤ`. -/
def IsQuasiIso {k : Type} [Field k] {A B : NonPosCDGA k} (f : DGHom A B) : Prop :=
  ∀ j : ℤ, Function.Bijective (onCohom f j)

/-- Two non-positively graded commutative dg `k`-algebras are quasi-isomorphic if they are linked
by a finite zig-zag of quasi-isomorphisms of non-positively graded commutative dg `k`-algebras. -/
def AreQuasiIsomorphic {k : Type} [Field k] (A B : NonPosCDGA k) : Prop :=
  Relation.EqvGen (fun X Y : NonPosCDGA k => ∃ f : DGHom X Y, IsQuasiIso f) A B

/-- The underlying `k`-algebra of the freely generated graded commutative `k`-algebra `k[{X_l}_l]`
on a family of variables indexed by `I` with degrees `deg : I → ℤ` (in characteristic `0`, the
tensor product of the polynomial algebra on the even-degree variables and the exterior algebra on
the odd-degree variables). -/
abbrev FreeGradedCommAlg (k : Type) [Field k] {I : Type} (deg : I → ℤ) : Type :=
  MvPolynomial {l : I // Even (deg l)} k ⊗[k]
    ExteriorAlgebra k ({l : I // Odd (deg l)} →₀ k)

/-- The degree-`j` homogeneous `k`-submodule of `k[{X_l}_l]`. -/
noncomputable def freeGrade (k : Type) [Field k] {I : Type} (deg : I → ℤ) (j : ℤ) :
    Submodule k (FreeGradedCommAlg k deg) :=
  Submodule.span k
    {w | ∃ (p : {l : I // Even (deg l)} →₀ ℕ) (L : List {l : I // Odd (deg l)}),
      p.sum (fun l e => (e : ℤ) * deg l.1) + (L.map (fun l => deg l.1)).sum = j ∧
      w = MvPolynomial.monomial p (1 : k) ⊗ₜ[k]
        (L.map (fun l => ExteriorAlgebra.ι k (Finsupp.single l (1 : k)))).prod}

/-- A non-positively graded commutative dg `k`-algebra `A` is *semi-free* if there exist a family
of variables indexed by `I` with strictly negative degrees `deg l < 0` and a `ℤ_{≤ 0}`-graded
`A^0`-algebra isomorphism `A^0 ⊗_k k[{X_l}_l] ≃ A`. -/
def IsSemiFree {k : Type} [Field k] (A : NonPosCDGA k) : Prop :=
  ∃ (I : Type) (deg : I → ℤ),
    (∀ l : I, deg l < 0) ∧
    ∃ φ : (A.degZeroSubalgebra ⊗[k] FreeGradedCommAlg k deg) ≃ₐ[k] A.carrier,
      (∀ a₀ : A.degZeroSubalgebra, φ (a₀ ⊗ₜ[k] 1) = a₀.1) ∧
      (∀ j : ℤ,
        Submodule.map φ.toLinearMap
          (Submodule.map₂ (TensorProduct.mk k A.degZeroSubalgebra (FreeGradedCommAlg k deg))
            ⊤ (freeGrade k deg j)) = A.grade j)

/-- For every algebraically closed field `k` of characteristic `0` and every semi-free
non-positively graded commutative dg `k`-algebra `A` whose degree-`0` algebra `A^0` is a finitely
generated `k`-algebra and whose cohomology `H^j(A)` is a finitely generated `H^0(A)`-module for
every `j`, there exists a semi-free dg `k`-subalgebra `B` of `A` such that `B` is quasi-isomorphic
to `A` and each `B^j` is a finitely generated `B^0`-module. -/
theorem main :
    ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (A : NonPosCDGA k),
      Algebra.FiniteType k A.degZeroSubalgebra →
      A.HasFGCohomology →
      IsSemiFree A →
      ∃ (B : NonPosCDGA k) (ι : DGHom B A),
        Function.Injective ι.toAlgHom ∧
        AreQuasiIsomorphic B A ∧
        B.HasFGComponents ∧
        IsSemiFree B := by sorry

end OMA.S_mo_465878
