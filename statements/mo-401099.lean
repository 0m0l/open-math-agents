import Mathlib

/-!
Source: https://mathoverflow.net/questions/401099

For a field k, let F be an abelian-group-valued presheaf on the smooth separated
finite-type k-schemes. Let CF(X) be the filtered colimit of F(U) over open
neighborhoods U of both endpoint sections in X × A¹. Suppose that a morphism
F → CF restricts to zero at 0 and the identity at 1. Must F embed in an injective
presheaf with this property, and must F have an injective resolution whose terms
all have this property?

We express the map into the filtered colimit by representatives. Equations
between representatives are imposed after restriction to a common open
neighborhood. Open immersions with lifts of the two sections present the same
neighborhoods as open subsets. We express the resolution by successive
monomorphisms into injectives, with each cokernel the source of the next
monomorphism.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace OMA.S_mo_401099

universe u

variable {k : Type u} [Field k]

noncomputable abbrev Base (k : Type u) [Field k] := Spec (CommRingCat.of k)

def smProperty (k : Type u) [Field k] : ObjectProperty (Over (Base k)) :=
  fun X => Smooth X.hom ∧ IsSeparated X.hom ∧ LocallyOfFiniteType X.hom ∧ QuasiCompact X.hom

abbrev Sm (k : Type u) [Field k] := (smProperty k).FullSubcategory

abbrev Presheaf (k : Type u) [Field k] := (Sm k)ᵒᵖ ⥤ AddCommGrpCat.{u + 1}

noncomputable abbrev Line (k : Type u) [Field k] := Spec (CommRingCat.of (MvPolynomial (ULift.{u} Unit) k))

noncomputable def lineMap (k : Type u) [Field k] : Line k ⟶ Base k :=
  Spec.map (CommRingCat.ofHom MvPolynomial.C)

noncomputable def point (a : k) : Base k ⟶ Line k :=
  Spec.map (CommRingCat.ofHom (MvPolynomial.eval (fun _ => a)))

noncomputable abbrev Cyl (X : Sm k) : Scheme.{u} := pullback X.obj.hom (lineMap k)

noncomputable abbrev pr (X : Sm k) : Cyl X ⟶ X.obj.left := pullback.fst _ _

noncomputable abbrev time (X : Sm k) : Cyl X ⟶ Line k := pullback.snd _ _

noncomputable def endpoint (X : Sm k) (a : k) : X.obj.left ⟶ Cyl X :=
  pullback.lift (𝟙 _) (X.obj.hom ≫ point a) (by
    have h : point a ≫ lineMap k = 𝟙 (Base k) := by
      rw [point, lineMap, ← Spec.map_comp]
      have h : CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (ULift.{u} Unit) k) ≫
          CommRingCat.ofHom (MvPolynomial.eval (fun _ => a)) = 𝟙 (CommRingCat.of k) := by
        ext x
        exact MvPolynomial.eval_C _
      rw [h]
      simp
    simp [h])

noncomputable def cylMap {X Y : Sm k} (f : X ⟶ Y) : Cyl X ⟶ Cyl Y :=
  pullback.lift (pr X ≫ f.hom.left) (time X) (by
    rw [Category.assoc, Over.w, pullback.condition])

structure Neighborhood (X : Sm k) where
  obj : Sm k
  incl : obj.obj.left ⟶ Cyl X
  isOpen : IsOpenImmersion incl
  over_eq : incl ≫ pr X ≫ X.obj.hom = obj.obj.hom
  zeroSection : X ⟶ obj
  oneSection : X ⟶ obj
  zero_eq : zeroSection.hom.left ≫ incl = endpoint X 0
  one_eq : oneSection.hom.left ≫ incl = endpoint X 1

structure Restriction {X Y : Sm k} (f : Y ⟶ X)
    (V : Neighborhood Y) (U : Neighborhood X) where
  hom : V.obj ⟶ U.obj
  comm : hom.hom.left ≫ U.incl = V.incl ≫ cylMap f

def RationallyContractible (F : Presheaf k) : Prop :=
  ∃ (U : ∀ (X : Sm k), F.obj (op X) → Neighborhood X)
    (s : ∀ (X : Sm k) (x : F.obj (op X)), F.obj (op (U X x).obj)),
    (∀ X x, F.map (U X x).zeroSection.op (s X x) = 0) ∧
    (∀ X x, F.map (U X x).oneSection.op (s X x) = x) ∧
    (∀ X (x y : F.obj (op X)), ∃ (V : Neighborhood X)
      (gx : Restriction (𝟙 X) V (U X x)) (gy : Restriction (𝟙 X) V (U X y))
      (gz : Restriction (𝟙 X) V (U X (x + y))),
      F.map gz.hom.op (s X (x + y)) =
        F.map gx.hom.op (s X x) + F.map gy.hom.op (s X y)) ∧
    (∀ (X Y : Sm k) (f : Y ⟶ X) (x : F.obj (op X)), ∃ (V : Neighborhood Y)
      (g : Restriction f V (U X x))
      (h : Restriction (𝟙 Y) V (U Y (F.map f.op x))),
      F.map g.hom.op (s X x) = F.map h.hom.op (s Y (F.map f.op x)))

theorem main : ∀ (k : Type u) [Field k] (F : Presheaf k), RationallyContractible F →
    (∃ (I : Presheaf k) (i : F ⟶ I), Mono i ∧ Injective I ∧ RationallyContractible I) ∧
    (∃ (K I : ℕ → Presheaf k), K 0 = F ∧
      ∀ n, ∃ i : K n ⟶ I n, Mono i ∧ Injective (I n) ∧ RationallyContractible (I n) ∧
        Nonempty (cokernel i ≅ K (n + 1))) := by
  sorry

end OMA.S_mo_401099
