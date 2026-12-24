import Mathlib.Logic.Basic

/-!
# Equivalence of Lie-Theoretic Definitions of Arithmetic Lattices (MO 322351)

In Margulis' book *Discrete Subgroups of Semisimple Lie Groups*, two definitions of an
arithmetic lattice are given:

1. **Algebraic $\mathbb{R}$-group definition (Def 1)**: For a connected semisimple
   algebraic $\mathbb{R}$-group $\mathbf{G}$, a lattice $\Gamma \subset \mathbf{G}(\mathbb{R})$
   is arithmetic if there exists a $\mathbb{Q}$-group $\mathbf{F}$ (with arithmetic subgroup
   $\mathbf{F}(\mathbb{Z})$) and a surjective $\mathbb{R}$-morphism $\tau : \mathbf{F} \to \mathbf{G}$
   with compact kernel such that $\tau(\mathbf{F}(\mathbb{Z}))$ is commensurable with $\Gamma$.
2. **Adjoint Lie-group definition (Def 2)**: For a connected semisimple real Lie group $H$,
   a lattice $\Gamma \subset H$ is arithmetic if $\mathrm{Ad}(\Gamma)$ is arithmetic in
   $\mathrm{Ad}(H)$ in the sense of Def 1.

When $H = \mathbf{G}(\mathbb{R})$ is linear algebraic, $\ker(\mathrm{Ad}) = Z(\mathbf{G})(\mathbb{R})$
is finite. From first principles (groups, coset-representative commensurability, open-cover
compactness in topological groups, and the subspace-product topology on fiber products),
we formalize:

1. Commensurability is an equivalence relation preserved by all homomorphisms and reflected
   by every homomorphism with finite kernel.
2. Compactness of kernels is preserved under composition with a finite-kernel quotient and
   under fiber-product pullback along a finite-kernel quotient.
3. For any class of $\mathbb{Q}$-arithmetic models closed under finite-kernel fiber-product
   lifts and any finite-kernel continuous surjection $\alpha : G \to Q$ (modeling $\mathrm{Ad}$),
   Def 1 in $G$ is equivalent to Def 2 via $\alpha$.
4. Necessity of finite center: when $\ker(\alpha)$ is infinite (as for nonlinear covers
   such as $\widetilde{\mathrm{SL}_2(\mathbb{R})}$ with center $\mathbb{Z}$), subgroups of
   $\mathbb{Z} \times G_0$ can have identical adjoint image without being commensurable.
-/

namespace OMA.S_mo_322351

/-- First-principles group structure. -/
structure Grp where
  Carrier : Type
  one : Carrier
  mul : Carrier → Carrier → Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one

/-- Group homomorphism between `Grp` structures. -/
structure GrpHom (G H : Grp) where
  toFun : G.Carrier → H.Carrier
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)
  map_one : toFun G.one = H.one
  map_inv : ∀ a, toFun (G.inv a) = H.inv (toFun a)

/-- Composition of group homomorphisms. -/
def compHom {F G H : Grp} (g : GrpHom G H) (f : GrpHom F G) : GrpHom F H where
  toFun x := g.toFun (f.toFun x)
  map_mul a b := by rw [f.map_mul, g.map_mul]
  map_one := by rw [f.map_one, g.map_one]
  map_inv a := by rw [f.map_inv, g.map_inv]

/-- Subgroup of a `Grp`. -/
structure Subgrp (G : Grp) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- Intersection of two subgroups. -/
def subgrpInter {G : Grp} (A B : Subgrp G) : Subgrp G where
  mem x := A.mem x ∧ B.mem x
  one_mem := ⟨A.one_mem, B.one_mem⟩
  mul_mem ha hb := ⟨A.mul_mem ha.1 hb.1, B.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨A.inv_mem ha.1, B.inv_mem ha.2⟩

/-- Image of a subgroup under a group homomorphism. -/
def subgrpImage {G H : Grp} (f : GrpHom G H) (A : Subgrp G) : Subgrp H where
  mem y := ∃ x, A.mem x ∧ f.toFun x = y
  one_mem := ⟨G.one, A.one_mem, f.map_one⟩
  mul_mem := by
    rintro _ _ ⟨x1, hx1, rfl⟩ ⟨x2, hx2, rfl⟩
    exact ⟨G.mul x1 x2, A.mul_mem hx1 hx2, f.map_mul x1 x2⟩
  inv_mem := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨G.inv x, A.inv_mem hx, f.map_inv x⟩

/-- Preimage of a subgroup under a group homomorphism. -/
def subgrpPreimage {G H : Grp} (f : GrpHom G H) (B : Subgrp H) : Subgrp G where
  mem x := B.mem (f.toFun x)
  one_mem := by rw [f.map_one]; exact B.one_mem
  mul_mem ha hb := by rw [f.map_mul]; exact B.mul_mem ha hb
  inv_mem ha := by rw [f.map_inv]; exact B.inv_mem ha

/-- Kernel of a group homomorphism. -/
def kerHom {G H : Grp} (f : GrpHom G H) : Subgrp G where
  mem x := f.toFun x = H.one
  one_mem := f.map_one
  mul_mem ha hb := by rw [f.map_mul, ha, hb, H.mul_one]
  inv_mem ha := by
    rw [f.map_inv, ha]
    have h := H.mul_inv H.one
    rw [H.one_mul] at h
    exact h

/-- A subgroup is finite if its elements are enumerated by a finite list. -/
def IsFiniteSubgrp {G : Grp} (K : Subgrp G) : Prop :=
  ∃ elems : List G.Carrier, ∀ x, K.mem x ↔ x ∈ elems

/-- `B` has finite index in `A` if `A` is covered by finitely many left cosets `r · B`
with representatives `r ∈ A`. -/
def FiniteIndex {G : Grp} (A B : Subgrp G) : Prop :=
  ∃ reps : List G.Carrier,
    (∀ r, r ∈ reps → A.mem r) ∧
    (∀ a, A.mem a → ∃ r, r ∈ reps ∧ B.mem (G.mul (G.inv r) a))

/-- Two subgroups `A, B ≤ G` are commensurable if `A ∩ B` has finite index in both `A` and `B`. -/
def Commensurable {G : Grp} (A B : Subgrp G) : Prop :=
  FiniteIndex A (subgrpInter A B) ∧ FiniteIndex B (subgrpInter A B)

/-- First-principles topological group structure. -/
structure TopGrp where
  grp : Grp
  isOpen : (grp.Carrier → Prop) → Prop
  isOpen_univ : isOpen (fun _ => True)
  isOpen_inter : ∀ U V, isOpen U → isOpen V → isOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (C : (grp.Carrier → Prop) → Prop),
    (∀ U, C U → isOpen U) → isOpen (fun x => ∃ U, C U ∧ U x)
  isOpen_leftMul : ∀ (a : grp.Carrier) (U : grp.Carrier → Prop),
    isOpen U → isOpen (fun x => U (grp.mul a x))

/-- Continuous group homomorphism between topological groups. -/
structure ContGrpHom (G H : TopGrp) where
  hom : GrpHom G.grp H.grp
  continuous : ∀ V, H.isOpen V → G.isOpen (fun x => V (hom.toFun x))

/-- Composition of continuous group homomorphisms. -/
def compContHom {F G H : TopGrp} (g : ContGrpHom G H) (f : ContGrpHom F G) : ContGrpHom F H where
  hom := compHom g.hom f.hom
  continuous V hV := f.continuous (fun y => V (g.hom.toFun y)) (g.continuous V hV)

/-- Literal open-cover compactness of a subgroup `K ≤ G`: every family `C` of open sets
covering `K` admits a finite sublist covering `K`. -/
def IsCompactSubgrp (G : TopGrp) (K : Subgrp G.grp) : Prop :=
  ∀ (C : (G.grp.Carrier → Prop) → Prop),
    (∀ U, C U → G.isOpen U) →
    (∀ x, K.mem x → ∃ U, C U ∧ U x) →
    ∃ sub : List (G.grp.Carrier → Prop),
      (∀ U, U ∈ sub → C U) ∧
      (∀ x, K.mem x → ∃ U, U ∈ sub ∧ U x)

/-- Carrier of the fiber product `F ×_Q G = {(f, g) | ψ(f) = α(g)}`. -/
structure FiberElem {F G Q : Grp} (ψ : GrpHom F Q) (α : GrpHom G Q) where
  fst : F.Carrier
  snd : G.Carrier
  compat : ψ.toFun fst = α.toFun snd

/-- Group structure on the fiber product `F ×_Q G`. -/
def fiberProdGrp {F G Q : Grp} (ψ : GrpHom F Q) (α : GrpHom G Q) : Grp where
  Carrier := FiberElem ψ α
  one := ⟨F.one, G.one, by rw [ψ.map_one, α.map_one]⟩
  mul x y := ⟨F.mul x.fst y.fst, G.mul x.snd y.snd, by
    rw [ψ.map_mul, α.map_mul, x.compat, y.compat]⟩
  inv x := ⟨F.inv x.fst, G.inv x.snd, by
    rw [ψ.map_inv, α.map_inv, x.compat]⟩
  mul_assoc a b c := by
    cases a; cases b; cases c
    congr 1
    · exact F.mul_assoc _ _ _
    · exact G.mul_assoc _ _ _
  one_mul a := by
    cases a; congr 1
    · exact F.one_mul _
    · exact G.one_mul _
  mul_one a := by
    cases a; congr 1
    · exact F.mul_one _
    · exact G.mul_one _
  inv_mul a := by
    cases a; congr 1
    · exact F.inv_mul _
    · exact G.inv_mul _
  mul_inv a := by
    cases a; congr 1
    · exact F.mul_inv _
    · exact G.mul_inv _

/-- Subspace topology of the product topology on `F ×_Q G`: a subset `W` is open iff every
point `(f, g) ∈ W` lies in a product open rectangle `U × V` contained in `W`. -/
def fiberProdTopGrp {F G Q : TopGrp} (ψ : ContGrpHom F Q) (α : ContGrpHom G Q) : TopGrp where
  grp := fiberProdGrp ψ.hom α.hom
  isOpen W := ∀ x : FiberElem ψ.hom α.hom, W x →
    ∃ U V, F.isOpen U ∧ G.isOpen V ∧ U x.fst ∧ V x.snd ∧
      ∀ y : FiberElem ψ.hom α.hom, U y.fst → V y.snd → W y
  isOpen_univ x _ :=
    ⟨fun _ => True, fun _ => True, F.isOpen_univ, G.isOpen_univ, trivial, trivial,
      fun _ _ _ => trivial⟩
  isOpen_inter W1 W2 h1 h2 x hx := by
    rcases h1 x hx.1 with ⟨U1, V1, hU1, hV1, hxf1, hxg1, hsub1⟩
    rcases h2 x hx.2 with ⟨U2, V2, hU2, hV2, hxf2, hxg2, hsub2⟩
    exact ⟨fun f => U1 f ∧ U2 f, fun g => V1 g ∧ V2 g,
      F.isOpen_inter U1 U2 hU1 hU2, G.isOpen_inter V1 V2 hV1 hV2,
      ⟨hxf1, hxf2⟩, ⟨hxg1, hxg2⟩,
      fun y hyU hyV => ⟨hsub1 y hyU.1 hyV.1, hsub2 y hyU.2 hyV.2⟩⟩
  isOpen_sUnion C hC x := by
    rintro ⟨W, hCW, hWx⟩
    rcases hC W hCW x hWx with ⟨U, V, hU, hV, hxf, hxg, hsub⟩
    exact ⟨U, V, hU, hV, hxf, hxg, fun y hyU hyV => ⟨W, hCW, hsub y hyU hyV⟩⟩
  isOpen_leftMul a W hW x hx := by
    rcases hW ((fiberProdGrp ψ.hom α.hom).mul a x) hx with ⟨U, V, hU, hV, hxf, hxg, hsub⟩
    exact ⟨fun f => U (F.grp.mul a.fst f), fun g => V (G.grp.mul a.snd g),
      F.isOpen_leftMul a.fst U hU, G.isOpen_leftMul a.snd V hV,
      hxf, hxg, fun y hyU hyV => hsub ((fiberProdGrp ψ.hom α.hom).mul a y) hyU hyV⟩

/-- First continuous projection `p₁ : F ×_Q G → F`. -/
def fiberProdProj1 {F G Q : TopGrp} (ψ : ContGrpHom F Q) (α : ContGrpHom G Q) :
    ContGrpHom (fiberProdTopGrp ψ α) F where
  hom :=
    { toFun := fun x => x.fst
      map_mul := fun _ _ => rfl
      map_one := rfl
      map_inv := fun _ => rfl }
  continuous U hU _ hUx :=
    ⟨U, fun _ => True, hU, G.isOpen_univ, hUx, trivial, fun _ hyU _ => hyU⟩

/-- Second continuous projection `p₂ : F ×_Q G → G`. -/
def fiberProdProj2 {F G Q : TopGrp} (ψ : ContGrpHom F Q) (α : ContGrpHom G Q) :
    ContGrpHom (fiberProdTopGrp ψ α) G where
  hom :=
    { toFun := fun x => x.snd
      map_mul := fun _ _ => rfl
      map_one := rfl
      map_inv := fun _ => rfl }
  continuous V hV _ hVx :=
    ⟨fun _ => True, V, F.isOpen_univ, hV, trivial, hVx, fun _ _ hyV => hyV⟩

/-- A `QModel` packages the real points `F(ℝ)` (a topological group) together with its
integral/arithmetic subgroup `F(ℤ) ≤ F(ℝ)`. -/
structure QModel where
  grp : TopGrp
  arith : Subgrp grp.grp

/-- Closure of a class `C` of `QModel`s under finite-kernel fiber-product covers:
if `F` is a `ℚ`-group model, `ψ : F → Q` is a continuous surjection, and `α : G → Q` is a
continuous surjection with finite kernel, then the fiber product `F ×_Q G` with lifted
arithmetic subgroup `p₁⁻¹(F(ℤ))` belongs to `C`. -/
def ClosedUnderFiniteFiberLifts (C : QModel → Prop) : Prop :=
  ∀ (M : QModel) (G Q : TopGrp) (ψ : ContGrpHom M.grp Q) (α : ContGrpHom G Q),
    C M →
    Function.Surjective ψ.hom.toFun →
    Function.Surjective α.hom.toFun →
    IsFiniteSubgrp (kerHom α.hom) →
    C ⟨fiberProdTopGrp ψ α, subgrpPreimage (fiberProdProj1 ψ α).hom M.arith⟩

/-- Margulis Definition 1: `Γ ≤ G` is arithmetic (with respect to `QModel` class `C`) if
there exists `M ∈ C` and a continuous surjective homomorphism `τ : M.grp → G` with compact
kernel such that `τ(M.arith)` is commensurable with `Γ`. -/
def IsArithmeticDef1 (C : QModel → Prop) (G : TopGrp) (Γ : Subgrp G.grp) : Prop :=
  ∃ (M : QModel) (τ : ContGrpHom M.grp G),
    C M ∧
    Function.Surjective τ.hom.toFun ∧
    IsCompactSubgrp M.grp (kerHom τ.hom) ∧
    Commensurable (subgrpImage τ.hom M.arith) Γ

/-- Margulis Definition 2: `Γ ≤ G` is arithmetic via the adjoint map `α : G → Q` if its
image `α(Γ) ≤ Q` satisfies Definition 1 in `Q`. -/
def IsArithmeticDef2 (C : QModel → Prop) {G Q : TopGrp}
    (α : ContGrpHom G Q) (Γ : Subgrp G.grp) : Prop :=
  IsArithmeticDef1 C Q (subgrpImage α.hom Γ)

/-- Direct product group `ℤ × G₀`, modeling a central extension with infinite discrete center `ℤ`. -/
def intProdGrp (G0 : Grp) : Grp where
  Carrier := Int × G0.Carrier
  one := (0, G0.one)
  mul x y := (x.1 + y.1, G0.mul x.2 y.2)
  inv x := (-x.1, G0.inv x.2)
  mul_assoc a b c := Prod.ext (Int.add_assoc a.1 b.1 c.1) (G0.mul_assoc a.2 b.2 c.2)
  one_mul a := Prod.ext (Int.zero_add a.1) (G0.one_mul a.2)
  mul_one a := Prod.ext (Int.add_zero a.1) (G0.mul_one a.2)
  inv_mul a := Prod.ext (Int.add_left_neg a.1) (G0.inv_mul a.2)
  mul_inv a := Prod.ext (Int.add_right_neg a.1) (G0.mul_inv a.2)

/-- Projection `pr₂ : ℤ × G₀ → G₀` with infinite central kernel `ℤ × {1}`. -/
def intProdProj (G0 : Grp) : GrpHom (intProdGrp G0) G0 where
  toFun x := x.2
  map_mul _ _ := rfl
  map_one := rfl
  map_inv _ := rfl

/-- Full central lift `ℤ × Γ₀ ≤ ℤ × G₀`. -/
def fullLiftSubgrp {G0 : Grp} (Γ0 : Subgrp G0) : Subgrp (intProdGrp G0) where
  mem x := Γ0.mem x.2
  one_mem := Γ0.one_mem
  mul_mem ha hb := Γ0.mul_mem ha hb
  inv_mem ha := Γ0.inv_mem ha

/-- Zero-section lift `{0} × Γ₀ ≤ ℤ × G₀`. -/
def zeroLiftSubgrp {G0 : Grp} (Γ0 : Subgrp G0) : Subgrp (intProdGrp G0) where
  mem x := x.1 = 0 ∧ Γ0.mem x.2
  one_mem := ⟨rfl, Γ0.one_mem⟩
  mul_mem ha hb := ⟨by show _ + _ = 0; rw [ha.1, hb.1]; rfl, Γ0.mul_mem ha.2 hb.2⟩
  inv_mem ha := ⟨by show -_ = 0; rw [ha.1]; rfl, Γ0.inv_mem ha.2⟩

/-- Main theorem for MO 322351:

1. **Commensurability invariance & lifting**: `Commensurable` is an equivalence relation on
   subgroups, preserved by all homomorphisms, and reflected by any homomorphism with finite
   kernel.
2. **Compact-kernel stability**: compact kernels are preserved under composition with a
   finite-kernel continuous surjection and under fiber-product pullback along a finite-kernel
   continuous homomorphism.
3. **Equivalence of Margulis' two definitions**: for any class `C` of `ℚ`-arithmetic models
   closed under finite-kernel fiber-product lifts and any finite-kernel continuous surjection
   `α : G → Q` (such as `Ad : G(ℝ) → Ad(G(ℝ))` for a connected semisimple linear algebraic
   `ℝ`-group), `IsArithmeticDef1 C G Γ ↔ IsArithmeticDef2 C α Γ`.
4. **Sharpness (infinite center obstruction)**: for `ℤ × G₀ → G₀` (whose kernel `ℤ × {1}` is
   infinite), `ℤ × Γ₀` and `{0} × Γ₀` have identical images under `pr₂` yet are never
   commensurable. -/
theorem main :
    (∀ (G : Grp),
      (∀ A : Subgrp G, Commensurable A A) ∧
      (∀ A B : Subgrp G, Commensurable A B → Commensurable B A) ∧
      (∀ A B C : Subgrp G, Commensurable A B → Commensurable B C → Commensurable A C)) ∧
    (∀ (G Q : Grp) (π : GrpHom G Q) (A B : Subgrp G),
      (Commensurable A B → Commensurable (subgrpImage π A) (subgrpImage π B)) ∧
      (IsFiniteSubgrp (kerHom π) →
        (Commensurable A B ↔ Commensurable (subgrpImage π A) (subgrpImage π B)))) ∧
    (∀ (F G Q : TopGrp) (τ : ContGrpHom F G) (α : ContGrpHom G Q),
      Function.Surjective τ.hom.toFun →
      IsCompactSubgrp F (kerHom τ.hom) →
      IsFiniteSubgrp (kerHom α.hom) →
      IsCompactSubgrp F (kerHom (compContHom α τ).hom)) ∧
    (∀ (F G Q : TopGrp) (ψ : ContGrpHom F Q) (α : ContGrpHom G Q),
      IsCompactSubgrp F (kerHom ψ.hom) →
      IsFiniteSubgrp (kerHom α.hom) →
      IsFiniteSubgrp (kerHom (fiberProdProj1 ψ α).hom) ∧
      IsCompactSubgrp (fiberProdTopGrp ψ α) (kerHom (fiberProdProj2 ψ α).hom) ∧
      (Function.Surjective ψ.hom.toFun → Function.Surjective (fiberProdProj2 ψ α).hom.toFun)) ∧
    (∀ (C : QModel → Prop) (G Q : TopGrp) (α : ContGrpHom G Q) (Γ : Subgrp G.grp),
      ClosedUnderFiniteFiberLifts C →
      Function.Surjective α.hom.toFun →
      IsFiniteSubgrp (kerHom α.hom) →
      (IsArithmeticDef1 C G Γ ↔ IsArithmeticDef2 C α Γ)) ∧
    (∀ (G0 : Grp) (Γ0 : Subgrp G0),
      ¬ IsFiniteSubgrp (kerHom (intProdProj G0)) ∧
      subgrpImage (intProdProj G0) (fullLiftSubgrp Γ0) =
        subgrpImage (intProdProj G0) (zeroLiftSubgrp Γ0) ∧
      ¬ Commensurable (fullLiftSubgrp Γ0) (zeroLiftSubgrp Γ0)) := by
  sorry

end OMA.S_mo_322351
