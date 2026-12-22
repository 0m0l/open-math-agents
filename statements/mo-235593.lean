import Mathlib.Init

/-!
# MathOverflow 235593: The homotopy type of the mapping space `Map_{Bρ}(BS¹, BG)`

This file formalizes three interlocking components of MathOverflow 235593:
1. **Universal Classifying-Groupoid Adjoint Equivalence (`e_ρ : BC_G(ρ) ≃ Map_{Bρ}(BH, BG)`)**:
   For arbitrary groups `H, G` and any group homomorphism `ρ : H → G`:
   - The centralizer `C_G(ρ) ⊆ G` is a group, and the canonical multiplication map
     `μ_ρ : C_G(ρ) × H → G`, `(c, h) ↦ c · ρ(h)`, is a group homomorphism.
   - Its adjoint at the level of classifying groupoids `e_ρ : B C_G(ρ) → Map_{Bρ}(BH, BG)`
     is fully faithful and essentially surjective onto the connected component of `Bρ`,
     inducing an explicit group isomorphism `C_G(ρ) ≅ Aut(Bρ) = π₁(Map_{Bρ}(BH, BG), Bρ)`.
   - Two homomorphisms `φ, ψ : H → G` lie in the same connected component of `Map(BH, BG)`
     if and only if they are conjugate in `G`.
2. **Concrete Canonical Inclusion `K× ↪ GL₂(K)` (Algebraic Model of `U(1) ↪ U(2)`)**:
   Over any field `K` with an element `u ∉ {0, 1}` (instantiated concretely by `𝔽₃`):
   - The centralizer of the canonical inclusion `ρ(z) = diag(z, 1)` in `GL₂(K)` is isomorphic
     as a group to the maximal torus `T = K× × K×` (which is abelian).
   - The centralizer of the trivial homomorphism `ρ₀(z) = I₂` is isomorphic to `GL₂(K)`
     (which is non-abelian), so `C_{GL₂(K)}(ρ) ≇ C_{GL₂(K)}(ρ₀)`.
3. **Thom's Theorem for `Map_*(BS¹, ∏ᵢ K(ℚ, 2nᵢ))` and Rationalization Non-Commutativity**:
   Using `dim H^{2k}(BS¹; ℚ) = 1` (`k ≥ 0`) and `0` in odd degrees, Thom's splitting
   `Map(BS¹, K(ℚ, 2n)) ≃ ∏_{k=0}^n K(ℚ, 2n - 2k)` gives the graded rational homotopy
   dimensions `thomDim ns d`:
   - `thomDim ns d = 0` for all odd `d`;
   - `thomDim ns (2 * m) = count (m ≤ ·) ns` for all `m ≥ 1`;
   - Total positive-degree rational homotopy rank `∑_{d=1}^{2 · maxList ns} thomDim ns d = sumList ns`.
   - For `BU(2)_ℚ ≃ K(ℚ, 2) × K(ℚ, 4)` (`ns = [1, 2]`) versus `BT_ℚ ≃ K(ℚ, 2) × K(ℚ, 2)`
     (`ns_T = [1, 1]`), `thomDim [1, 2] 4 = 1 ≠ 0 = emDim [1, 1] 4` and total ranks `3 ≠ 2`,
     exhibiting why `Map_{Bρ}(BS¹, BU(2)_ℚ)` is not rationally equivalent to `BT_ℚ`.
-/

namespace OMA.S_mo_235593

universe u v

/-! ## 1. Groups, Homomorphisms, Centralizers, and Classifying Groupoids -/

/-- A group. -/
structure Grp where
  Car : Type u
  one : Car
  mul : Car → Car → Car
  inv : Car → Car
  mul_assoc : ∀ a b c : Car, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : Car, mul one a = a
  mul_one : ∀ a : Car, mul a one = a
  inv_mul : ∀ a : Car, mul (inv a) a = one
  mul_inv : ∀ a : Car, mul a (inv a) = one

/-- A group homomorphism. -/
structure GrpHom (H : Grp.{u}) (G : Grp.{v}) where
  fn : H.Car → G.Car
  map_mul : ∀ a b : H.Car, fn (H.mul a b) = G.mul (fn a) (fn b)

/-- A group isomorphism. -/
structure GrpIso (H : Grp.{u}) (G : Grp.{v}) where
  toHom : GrpHom H G
  invHom : GrpHom G H
  left_inv : ∀ x : H.Car, invHom.fn (toHom.fn x) = x
  right_inv : ∀ y : G.Car, toHom.fn (invHom.fn y) = y

/-- Direct product of two groups. -/
def prodGrp (G₁ : Grp.{u}) (G₂ : Grp.{v}) : Grp.{max u v} where
  Car := G₁.Car × G₂.Car
  one := (G₁.one, G₂.one)
  mul := fun x y => (G₁.mul x.1 y.1, G₂.mul x.2 y.2)
  inv := fun x => (G₁.inv x.1, G₂.inv x.2)
  mul_assoc := fun a b c => Prod.ext (G₁.mul_assoc a.1 b.1 c.1) (G₂.mul_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (G₁.one_mul a.1) (G₂.one_mul a.2)
  mul_one := fun a => Prod.ext (G₁.mul_one a.1) (G₂.mul_one a.2)
  inv_mul := fun a => Prod.ext (G₁.inv_mul a.1) (G₂.inv_mul a.2)
  mul_inv := fun a => Prod.ext (G₁.mul_inv a.1) (G₂.mul_inv a.2)

/-- Commutativity predicate on a group. -/
def IsAbelian (G : Grp.{u}) : Prop :=
  ∀ a b : G.Car, G.mul a b = G.mul b a

/-- The centralizer subgroup `C_G(ρ) = {c ∈ G | ∀ h ∈ H, c · ρ(h) = ρ(h) · c}`. -/
def centralizerGrp {H : Grp.{u}} {G : Grp.{v}} (ρ : GrpHom H G) : Grp.{v} where
  Car := { c : G.Car // ∀ h : H.Car, G.mul c (ρ.fn h) = G.mul (ρ.fn h) c }
  one := ⟨G.one, fun h => (G.one_mul (ρ.fn h)).trans (G.mul_one (ρ.fn h)).symm⟩
  mul := fun x y =>
    ⟨G.mul x.1 y.1, fun h => by
      have h1 := G.mul_assoc x.1 y.1 (ρ.fn h)
      have h2 := congrArg (G.mul x.1) (y.2 h)
      have h3 := (G.mul_assoc x.1 (ρ.fn h) y.1).symm
      have h4 := congrArg (fun z => G.mul z y.1) (x.2 h)
      have h5 := G.mul_assoc (ρ.fn h) x.1 y.1
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))⟩
  inv := fun x =>
    ⟨G.inv x.1, fun h => by
      have h1 : G.mul (G.inv x.1) (G.mul (ρ.fn h) x.1) = G.mul (G.inv x.1) (G.mul x.1 (ρ.fn h)) :=
        congrArg (G.mul (G.inv x.1)) (x.2 h).symm
      have h2 : G.mul (G.inv x.1) (G.mul x.1 (ρ.fn h)) = ρ.fn h := by
        rw [← G.mul_assoc, G.inv_mul, G.one_mul]
      have h3 : G.mul (G.mul (G.inv x.1) (ρ.fn h)) x.1 = ρ.fn h :=
        (G.mul_assoc (G.inv x.1) (ρ.fn h) x.1).trans (h1.trans h2)
      have h4 := congrArg (fun z => G.mul z (G.inv x.1)) h3
      rw [G.mul_assoc, G.mul_inv, G.mul_one] at h4
      exact h4⟩
  mul_assoc := fun a b c => Subtype.ext (G.mul_assoc a.1 b.1 c.1)
  one_mul := fun a => Subtype.ext (G.one_mul a.1)
  mul_one := fun a => Subtype.ext (G.mul_one a.1)
  inv_mul := fun a => Subtype.ext (G.inv_mul a.1)
  mul_inv := fun a => Subtype.ext (G.mul_inv a.1)

/-- The canonical centralizer multiplication homomorphism `μ_ρ : C_G(ρ) × H → G`,
    `(c, h) ↦ c · ρ(h)`. -/
def centMulHom {H : Grp.{u}} {G : Grp.{v}} (ρ : GrpHom H G) :
    GrpHom (prodGrp (centralizerGrp ρ) H) G where
  fn := fun p => G.mul p.1.1 (ρ.fn p.2)
  map_mul := fun (a b : (centralizerGrp ρ).Car × H.Car) => by
    change G.mul (G.mul a.1.1 b.1.1) (ρ.fn (H.mul a.2 b.2)) =
      G.mul (G.mul a.1.1 (ρ.fn a.2)) (G.mul b.1.1 (ρ.fn b.2))
    rw [ρ.map_mul, G.mul_assoc a.1.1 b.1.1, ← G.mul_assoc b.1.1 (ρ.fn a.2),
        b.1.2 a.2, G.mul_assoc (ρ.fn a.2) b.1.1, ← G.mul_assoc a.1.1 (ρ.fn a.2)]

/-- A small groupoid. -/
structure Groupoid where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  inv : {X Y : Obj} → Hom X Y → Hom Y X
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id X) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id Y) = f
  assoc : {W X Y Z : Obj} → (f : Hom W X) → (g : Hom X Y) → (h : Hom Y Z) →
    comp (comp f g) h = comp f (comp g h)
  inv_comp : {X Y : Obj} → (f : Hom X Y) → comp (inv f) f = id Y
  comp_inv : {X Y : Obj} → (f : Hom X Y) → comp f (inv f) = id X

/-- A functor between groupoids. -/
structure GpdFunctor (C : Groupoid.{u}) (D : Groupoid.{u}) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : (X : C.Obj) → map (C.id X) = D.id (obj X)
  map_comp : {X Y Z : C.Obj} → (f : C.Hom X Y) → (g : C.Hom Y Z) →
    map (C.comp f g) = D.comp (map f) (map g)

/-- A functor of groupoids is an equivalence if it is fully faithful and essentially surjective. -/
def IsGpdEquiv {C D : Groupoid.{u}} (F : GpdFunctor C D) : Prop :=
  (∀ {X Y : C.Obj} (f g : C.Hom X Y), F.map f = F.map g → f = g) ∧
  (∀ {X Y : C.Obj} (k : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = k) ∧
  (∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (D.Hom (F.obj X) Y))

/-- The automorphism group `Aut_C(X) = π₁(C, X)` of an object `X` in a groupoid `C`. -/
def autGrp (C : Groupoid.{u}) (X : C.Obj) : Grp.{u} where
  Car := C.Hom X X
  one := C.id X
  mul := fun f g => C.comp f g
  inv := C.inv
  mul_assoc := C.assoc
  one_mul := C.id_comp
  mul_one := C.comp_id
  inv_mul := C.inv_comp
  mul_inv := C.comp_inv

/-- The classifying groupoid `BG` (delooping) of a group `G`. -/
def deloop (G : Grp.{u}) : Groupoid.{u} where
  Obj := PUnit.{u + 1}
  Hom := fun _ _ => G.Car
  id := fun _ => G.one
  comp := G.mul
  inv := G.inv
  id_comp := G.one_mul
  comp_id := G.mul_one
  assoc := G.mul_assoc
  inv_comp := G.inv_mul
  comp_inv := G.mul_inv

/-- The functor `Bρ : BH → BG` induced by a group homomorphism `ρ : H → G`. -/
def deloopFun {H G : Grp.{u}} (ρ : GrpHom H G) : GpdFunctor (deloop H) (deloop G) where
  obj := fun _ => PUnit.unit
  map := fun h => ρ.fn h
  map_id := fun _ => by
    have h1 : G.mul (ρ.fn H.one) (ρ.fn H.one) = G.mul (ρ.fn H.one) G.one := by
      rw [← ρ.map_mul, H.one_mul, G.mul_one]
    have h2 := congrArg (G.mul (G.inv (ρ.fn H.one))) h1
    rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h2
    exact h2
  map_comp := fun a b => ρ.map_mul a b

/-- The mapping groupoid `Map(BH, BG) = Fun(BH, BG)` whose objects are homomorphisms
    (represented as functors `BH → BG`) and whose morphisms are conjugators (natural isomorphisms). -/
def mapGpd (H G : Grp.{u}) : Groupoid.{u} where
  Obj := GrpHom H G
  Hom := fun φ ψ => { g : G.Car // ∀ h : H.Car, G.mul (φ.fn h) g = G.mul g (ψ.fn h) }
  id := fun φ => ⟨G.one, fun h => (G.mul_one (φ.fn h)).trans (G.one_mul (φ.fn h)).symm⟩
  comp := fun {φ ψ χ} α β =>
    ⟨G.mul α.1 β.1, fun h => by
      have h1 := (G.mul_assoc (φ.fn h) α.1 β.1).symm
      have h2 := congrArg (fun z => G.mul z β.1) (α.2 h)
      have h3 := G.mul_assoc α.1 (ψ.fn h) β.1
      have h4 := congrArg (G.mul α.1) (β.2 h)
      have h5 := (G.mul_assoc α.1 β.1 (χ.fn h)).symm
      exact h1.trans (h2.trans (h3.trans (h4.trans h5)))⟩
  inv := fun {φ ψ} α =>
    ⟨G.inv α.1, fun h => by
      have h1 := congrArg (G.mul (G.inv α.1)) (α.2 h).symm
      have h2 : G.mul (G.inv α.1) (G.mul α.1 (ψ.fn h)) = ψ.fn h := by
        rw [← G.mul_assoc, G.inv_mul, G.one_mul]
      have h3 : G.mul (G.mul (G.inv α.1) (φ.fn h)) α.1 = ψ.fn h :=
        (G.mul_assoc (G.inv α.1) (φ.fn h) α.1).trans (h1.symm.trans h2)
      have h4 := congrArg (fun z => G.mul z (G.inv α.1)) h3
      rw [G.mul_assoc, G.mul_inv, G.mul_one] at h4
      exact h4.symm⟩
  id_comp := fun α => Subtype.ext (G.one_mul α.1)
  comp_id := fun α => Subtype.ext (G.mul_one α.1)
  assoc := fun α β γ => Subtype.ext (G.mul_assoc α.1 β.1 γ.1)
  inv_comp := fun α => Subtype.ext (G.inv_mul α.1)
  comp_inv := fun α => Subtype.ext (G.mul_inv α.1)

/-- The connected component `Map_{Bρ}(BH, BG)` of `ρ` inside `Map(BH, BG)`. -/
def mapCompGpd {H G : Grp.{u}} (ρ : GrpHom H G) : Groupoid.{u} where
  Obj := { φ : GrpHom H G // Nonempty ((mapGpd H G).Hom ρ φ) }
  Hom := fun φ ψ => (mapGpd H G).Hom φ.1 ψ.1
  id := fun φ => (mapGpd H G).id φ.1
  comp := fun α β => (mapGpd H G).comp α β
  inv := fun α => (mapGpd H G).inv α
  id_comp := fun α => (mapGpd H G).id_comp α
  comp_id := fun α => (mapGpd H G).comp_id α
  assoc := fun α β γ => (mapGpd H G).assoc α β γ
  inv_comp := fun α => (mapGpd H G).inv_comp α
  comp_inv := fun α => (mapGpd H G).comp_inv α

/-- The adjoint evaluation functor `e_ρ : B C_G(ρ) → Map_{Bρ}(BH, BG)` associated to
    `μ_ρ : C_G(ρ) × H → G`. -/
def adjEvalFun {H G : Grp.{u}} (ρ : GrpHom H G) :
    GpdFunctor (deloop (centralizerGrp ρ)) (mapCompGpd ρ) where
  obj := fun _ => ⟨ρ, ⟨(mapGpd H G).id ρ⟩⟩
  map := fun c => ⟨c.1, fun h => (c.2 h).symm⟩
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Natural isomorphism witness in `Fun(BH, BG)` between `Bφ` and `Bψ`. -/
def AreConjugateHoms {H G : Grp.{u}} (φ ψ : GrpHom H G) : Prop :=
  ∃ g : G.Car, ∀ h : H.Car, G.mul (φ.fn h) g = G.mul g (ψ.fn h)

/-! ## 2. Fields, `GL₂(K)`, Maximal Torus `K× × K×`, and Canonical Inclusion -/

/-- A field. -/
structure KField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  zero_add : ∀ a : K, add zero a = a
  add_comm : ∀ a b : K, add a b = add b a
  add_neg : ∀ a : K, add a (neg a) = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : K, mul one a = a
  mul_comm : ∀ a b : K, mul a b = mul b a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a : K, a ≠ zero → mul a (inv a) = one

/-- Multiplicative unit group `K×` of a field `K`. -/
def unitGrp {K : Type} (F : KField K) : Grp.{0} where
  Car := { x : K // x ≠ F.zero }
  one := ⟨F.one, F.zero_ne_one.symm⟩
  mul := fun x y =>
    ⟨F.mul x.1 y.1, fun h => by
      have h1 : y.1 = F.zero := by
        have h0 : F.mul (F.inv x.1) F.zero = F.zero := by
          have ha : F.add (F.mul (F.inv x.1) F.zero) (F.mul (F.inv x.1) F.zero) =
              F.add (F.mul (F.inv x.1) F.zero) F.zero := by
            rw [← F.left_distrib, F.zero_add, F.add_comm _ F.zero, F.zero_add]
          have hb := congrArg (F.add (F.neg (F.mul (F.inv x.1) F.zero))) ha
          rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg _), F.add_neg, F.zero_add, F.zero_add] at hb
          exact hb
        calc y.1 = F.mul F.one y.1 := (F.one_mul y.1).symm
          _ = F.mul (F.mul (F.inv x.1) x.1) y.1 := by rw [F.mul_comm (F.inv x.1) x.1, F.mul_inv x.1 x.2]
          _ = F.mul (F.inv x.1) (F.mul x.1 y.1) := F.mul_assoc _ _ _
          _ = F.mul (F.inv x.1) F.zero := by rw [h]
          _ = F.zero := h0
      exact y.2 h1⟩
  inv := fun x =>
    ⟨F.inv x.1, fun h => by
      have h0 : F.mul x.1 F.zero = F.zero := by
        have ha : F.add (F.mul x.1 F.zero) (F.mul x.1 F.zero) = F.add (F.mul x.1 F.zero) F.zero := by
          rw [← F.left_distrib, F.zero_add, F.add_comm _ F.zero, F.zero_add]
        have hb := congrArg (F.add (F.neg (F.mul x.1 F.zero))) ha
        rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg _), F.add_neg, F.zero_add, F.zero_add] at hb
        exact hb
      have h1 : F.one = F.zero := by
        calc F.one = F.mul x.1 (F.inv x.1) := (F.mul_inv x.1 x.2).symm
          _ = F.mul x.1 F.zero := by rw [h]
          _ = F.zero := h0
      exact F.zero_ne_one h1.symm⟩
  mul_assoc := fun a b c => Subtype.ext (F.mul_assoc a.1 b.1 c.1)
  one_mul := fun a => Subtype.ext (F.one_mul a.1)
  mul_one := fun a => Subtype.ext ((F.mul_comm a.1 F.one).trans (F.one_mul a.1))
  inv_mul := fun a => Subtype.ext ((F.mul_comm (F.inv a.1) a.1).trans (F.mul_inv a.1 a.2))
  mul_inv := fun a => Subtype.ext (F.mul_inv a.1 a.2)

/-- A `2 × 2` matrix over `K`. -/
structure Mat2 (K : Type) where
  a : K
  b : K
  c : K
  d : K

/-- Multiplication of `2 × 2` matrices. -/
def mat2Mul {K : Type} (F : KField K) (M N : Mat2 K) : Mat2 K where
  a := F.add (F.mul M.a N.a) (F.mul M.b N.c)
  b := F.add (F.mul M.a N.b) (F.mul M.b N.d)
  c := F.add (F.mul M.c N.a) (F.mul M.d N.c)
  d := F.add (F.mul M.c N.b) (F.mul M.d N.d)

/-- Identity `2 × 2` matrix. -/
def mat2One {K : Type} (F : KField K) : Mat2 K :=
  ⟨F.one, F.zero, F.zero, F.one⟩

/-- An invertible `2 × 2` matrix in `GL₂(K)` (packaged with its explicit two-sided inverse). -/
structure GL2Elem {K : Type} (F : KField K) where
  mat : Mat2 K
  invMat : Mat2 K
  mul_inv_eq : mat2Mul F mat invMat = mat2One F
  inv_mul_eq : mat2Mul F invMat mat = mat2One F

/-- The general linear group `GL₂(K)`. -/
def gl2Grp {K : Type} (F : KField K) : Grp.{0} :=
  have hzero_mul : ∀ x : K, F.mul F.zero x = F.zero := fun x => by
    have h1 : F.mul F.zero x = F.mul x F.zero := F.mul_comm F.zero x
    have h2 : F.add (F.mul x F.zero) (F.mul x F.zero) = F.add (F.mul x F.zero) F.zero := by
      rw [← F.left_distrib, F.zero_add, F.add_comm _ F.zero, F.zero_add]
    have h3 := congrArg (F.add (F.neg (F.mul x F.zero))) h2
    rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg _), F.add_neg, F.zero_add, F.zero_add] at h3
    exact h1.trans h3
  have hmul_zero : ∀ x : K, F.mul x F.zero = F.zero := fun x => (F.mul_comm x F.zero).trans (hzero_mul x)
  have hadd_zero : ∀ x : K, F.add x F.zero = x := fun x => (F.add_comm x F.zero).trans (F.zero_add x)
  have hmul_one : ∀ x : K, F.mul x F.one = x := fun x => (F.mul_comm x F.one).trans (F.one_mul x)
  have hright_distrib : ∀ x y z : K, F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := fun x y z => by
    rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]
  have hmat_assoc : ∀ A B C : Mat2 K, mat2Mul F (mat2Mul F A B) C = mat2Mul F A (mat2Mul F B C) := fun A B C => by
    have entry : ∀ p q r s t u v w : K,
        F.add (F.mul (F.add (F.mul p q) (F.mul r s)) t) (F.mul (F.add (F.mul p u) (F.mul r v)) w) =
        F.add (F.mul p (F.add (F.mul q t) (F.mul u w))) (F.mul r (F.add (F.mul s t) (F.mul v w))) := by
      intro p q r s t u v w
      rw [hright_distrib, hright_distrib, F.left_distrib, F.left_distrib,
          F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc,
          F.add_assoc, F.add_assoc]
      congr 1
      rw [← F.add_assoc (F.mul r (F.mul s t)), F.add_comm (F.mul r (F.mul s t)),
          F.add_assoc]
    cases A; cases B; cases C
    dsimp only [mat2Mul]
    exact congr (congr (congr (congrArg Mat2.mk (entry _ _ _ _ _ _ _ _)) (entry _ _ _ _ _ _ _ _))
      (entry _ _ _ _ _ _ _ _)) (entry _ _ _ _ _ _ _ _)
  have hmat_one_mul : ∀ A : Mat2 K, mat2Mul F (mat2One F) A = A := fun A => by
    cases A
    dsimp only [mat2Mul, mat2One]
    rw [F.one_mul, F.one_mul, F.one_mul, F.one_mul,
        hzero_mul, hzero_mul, hzero_mul, hzero_mul,
        hadd_zero, hadd_zero, F.zero_add, F.zero_add]
  have hmat_mul_one : ∀ A : Mat2 K, mat2Mul F A (mat2One F) = A := fun A => by
    cases A
    dsimp only [mat2Mul, mat2One]
    rw [hmul_one, hmul_one, hmul_one, hmul_one,
        hmul_zero, hmul_zero, hmul_zero, hmul_zero,
        hadd_zero, hadd_zero, F.zero_add, F.zero_add]
  have hgl2_ext : ∀ {x y : GL2Elem F}, x.mat = y.mat → x = y := fun {x y} hm => by
    have hi : x.invMat = y.invMat := by
      calc x.invMat = mat2Mul F x.invMat (mat2One F) := (hmat_mul_one x.invMat).symm
        _ = mat2Mul F x.invMat (mat2Mul F y.mat y.invMat) := by rw [y.mul_inv_eq]
        _ = mat2Mul F (mat2Mul F x.invMat x.mat) y.invMat := by rw [← hmat_assoc, ← hm]
        _ = mat2Mul F (mat2One F) y.invMat := by rw [x.inv_mul_eq]
        _ = y.invMat := hmat_one_mul y.invMat
    cases x; cases y; dsimp only at hm hi; subst hm; subst hi; rfl
  { Car := GL2Elem F
    one := ⟨mat2One F, mat2One F, hmat_one_mul _, hmat_one_mul _⟩
    mul := fun x y =>
      ⟨mat2Mul F x.mat y.mat, mat2Mul F y.invMat x.invMat,
       by rw [hmat_assoc, ← hmat_assoc y.mat, y.mul_inv_eq, hmat_one_mul, x.mul_inv_eq],
       by rw [hmat_assoc, ← hmat_assoc x.invMat, x.inv_mul_eq, hmat_one_mul, y.inv_mul_eq]⟩
    inv := fun x => ⟨x.invMat, x.mat, x.inv_mul_eq, x.mul_inv_eq⟩
    mul_assoc := fun a b c => hgl2_ext (hmat_assoc a.mat b.mat c.mat)
    one_mul := fun a => hgl2_ext (hmat_one_mul a.mat)
    mul_one := fun a => hgl2_ext (hmat_mul_one a.mat)
    inv_mul := fun a => hgl2_ext a.inv_mul_eq
    mul_inv := fun a => hgl2_ext a.mul_inv_eq }

/-- The canonical inclusion `ρ : K× → GL₂(K)`, `z ↦ diag(z, 1)` (algebraic model of `U(1) ↪ U(2)`). -/
def diagIncl {K : Type} (F : KField K) : GrpHom (unitGrp F) (gl2Grp F) :=
  have hzero_mul : ∀ x : K, F.mul F.zero x = F.zero := fun x => by
    have h1 : F.mul F.zero x = F.mul x F.zero := F.mul_comm F.zero x
    have h2 : F.add (F.mul x F.zero) (F.mul x F.zero) = F.add (F.mul x F.zero) F.zero := by
      rw [← F.left_distrib, F.zero_add, F.add_comm _ F.zero, F.zero_add]
    have h3 := congrArg (F.add (F.neg (F.mul x F.zero))) h2
    rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg _), F.add_neg, F.zero_add, F.zero_add] at h3
    exact h1.trans h3
  have hmul_zero : ∀ x : K, F.mul x F.zero = F.zero := fun x => (F.mul_comm x F.zero).trans (hzero_mul x)
  have hadd_zero : ∀ x : K, F.add x F.zero = x := fun x => (F.add_comm x F.zero).trans (F.zero_add x)
  { fn := fun z =>
      { mat := ⟨z.1, F.zero, F.zero, F.one⟩
        invMat := ⟨F.inv z.1, F.zero, F.zero, F.one⟩
        mul_inv_eq := by
          simp only [mat2Mul, mat2One, F.mul_inv z.1 z.2, hzero_mul, hmul_zero, F.one_mul, hadd_zero, F.zero_add]
        inv_mul_eq := by
          simp only [mat2Mul, mat2One, F.mul_comm (F.inv z.1) z.1, F.mul_inv z.1 z.2, hzero_mul, hmul_zero, F.one_mul, hadd_zero, F.zero_add] }
    map_mul := fun x y => by
      have hmat : (mat2Mul F ⟨x.1, F.zero, F.zero, F.one⟩ ⟨y.1, F.zero, F.zero, F.one⟩) =
          ⟨F.mul x.1 y.1, F.zero, F.zero, F.one⟩ := by
        simp only [mat2Mul, hzero_mul, hmul_zero, F.one_mul, hadd_zero, F.zero_add]
      have hinv : (mat2Mul F ⟨F.inv y.1, F.zero, F.zero, F.one⟩ ⟨F.inv x.1, F.zero, F.zero, F.one⟩) =
          ⟨F.inv (F.mul x.1 y.1), F.zero, F.zero, F.one⟩ := by
        simp only [mat2Mul, hzero_mul, hmul_zero, F.one_mul, hadd_zero, F.zero_add]
        have hxy : F.mul x.1 y.1 ≠ F.zero := ((unitGrp F).mul x y).2
        have heq : F.mul (F.inv y.1) (F.inv x.1) = F.inv (F.mul x.1 y.1) := by
          calc F.mul (F.inv y.1) (F.inv x.1)
            _ = F.mul (F.mul (F.inv y.1) (F.inv x.1)) F.one := ((F.mul_comm _ F.one).trans (F.one_mul _)).symm
            _ = F.mul (F.mul (F.inv y.1) (F.inv x.1)) (F.mul (F.mul x.1 y.1) (F.inv (F.mul x.1 y.1))) := by
                  rw [F.mul_inv _ hxy]
            _ = F.mul (F.mul (F.mul (F.inv y.1) (F.inv x.1)) (F.mul x.1 y.1)) (F.inv (F.mul x.1 y.1)) :=
                  (F.mul_assoc _ _ _).symm
            _ = F.mul F.one (F.inv (F.mul x.1 y.1)) := by
                  have hc : F.mul (F.mul (F.inv y.1) (F.inv x.1)) (F.mul x.1 y.1) = F.one := by
                    rw [F.mul_assoc, ← F.mul_assoc (F.inv x.1) x.1, F.mul_comm (F.inv x.1) x.1,
                        F.mul_inv x.1 x.2, F.one_mul, F.mul_comm (F.inv y.1) y.1, F.mul_inv y.1 y.2]
                  rw [hc]
            _ = F.inv (F.mul x.1 y.1) := F.one_mul _
        rw [heq]
      change GL2Elem.mk ⟨F.mul x.1 y.1, F.zero, F.zero, F.one⟩
        ⟨F.inv (F.mul x.1 y.1), F.zero, F.zero, F.one⟩ _ _ =
        GL2Elem.mk (mat2Mul F ⟨x.1, F.zero, F.zero, F.one⟩ ⟨y.1, F.zero, F.zero, F.one⟩)
        (mat2Mul F ⟨F.inv y.1, F.zero, F.zero, F.one⟩ ⟨F.inv x.1, F.zero, F.zero, F.one⟩) _ _
      congr 1
      · exact hmat.symm
      · exact hinv.symm }

/-- The trivial homomorphism `ρ₀ : K× → GL₂(K)`, `z ↦ I₂`. -/
def trivIncl {K : Type} (F : KField K) : GrpHom (unitGrp F) (gl2Grp F) where
  fn := fun _ => (gl2Grp F).one
  map_mul := fun _ _ => ((gl2Grp F).one_mul (gl2Grp F).one).symm

/-- The concrete prime field `𝔽₃` (witnessing a field with an element `u ∉ {0, 1}`). -/
def f3Field : KField (Fin 3) where
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := fun a b => ⟨(a.1 + b.1) % 3, Nat.mod_lt _ (by decide)⟩
  neg := fun a => ⟨(3 - a.1) % 3, Nat.mod_lt _ (by decide)⟩
  mul := fun a b => ⟨(a.1 * b.1) % 3, Nat.mod_lt _ (by decide)⟩
  inv := fun a => a
  add_assoc := by decide
  zero_add := by decide
  add_comm := by decide
  add_neg := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_comm := by decide
  left_distrib := by decide
  zero_ne_one := by decide
  mul_inv := by decide

/-! ## 3. Thom's Theorem for `Map(BS¹, ∏ᵢ K(ℚ, 2nᵢ))` and Rationalization Separation -/

/-- Betti number `dim_ℚ H^j(BS¹; ℚ)`: `1` in every even degree `2k` and `0` in odd degrees. -/
def bs1CohDim (j : Nat) : Nat :=
  if j % 2 = 0 then 1 else 0

/-- Thom's formula for `dim_ℚ π_d(Map_*(BS¹, K(ℚ, 2n))) = dim_ℚ H^{2n - d}(BS¹; ℚ)`
    for `1 ≤ d ≤ 2n` (and `0` for `d = 0` or `d > 2n`). -/
def thomSingleDim (n d : Nat) : Nat :=
  if 1 ≤ d ∧ d ≤ 2 * n then bs1CohDim (2 * n - d) else 0

/-- Sum of `thomSingleDim n d` across a finite product `∏_{n ∈ ns} K(ℚ, 2n)`. -/
def thomDim : List Nat → Nat → Nat
  | [], _ => 0
  | n :: ns, d => thomSingleDim n d + thomDim ns d

/-- Rational homotopy dimension `dim_ℚ π_d(∏_{n ∈ ns} K(ℚ, 2n))` directly (without `Map(BS¹, -)`). -/
def emDim : List Nat → Nat → Nat
  | [], _ => 0
  | n :: ns, d => (if d = 2 * n ∧ 1 ≤ d then 1 else 0) + emDim ns d

/-- Count of entries `n ∈ ns` satisfying `m ≤ n`. -/
def countGe (m : Nat) : List Nat → Nat
  | [] => 0
  | n :: ns => (if m ≤ n then 1 else 0) + countGe m ns

/-- Sum of entries in a list of natural numbers. -/
def sumList : List Nat → Nat
  | [] => 0
  | n :: ns => n + sumList ns

/-- Maximum entry in a list of natural numbers. -/
def maxList : List Nat → Nat
  | [] => 0
  | n :: ns => max n (maxList ns)

/-- Sum of `f d` over `1 ≤ d ≤ N`. -/
def sumPos (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => sumPos f N + f (N + 1)

/-! ## 4. Main Theorem (MathOverflow 235593) -/

/-- Complete formalization of MathOverflow 235593:
1. **Universal Classifying-Groupoid Adjoint Equivalence**:
   For any groups `H, G` and homomorphism `ρ : H → G`:
   - `adjEvalFun ρ : B C_G(ρ) → Map_{Bρ}(BH, BG)` is an equivalence of groupoids
     (fully faithful and essentially surjective), and its underlying group map is compatible
     with `centMulHom ρ : C_G(ρ) × H → G`;
   - `C_G(ρ) ≅ Aut_{Map(BH, BG)}(ρ)` as groups;
   - Two homomorphisms `φ, ψ : H → G` are connected in `Map(BH, BG)` iff `AreConjugateHoms φ ψ`.
2. **Concrete Canonical Inclusion `K× ↪ GL₂(K)` (`U(1) ↪ U(2)` Model)**:
   For any field `K` having an element `u ≠ 0, 1` (witnessed concretely by `f3Field`):
   - `C_{GL₂(K)}(diagIncl) ≅ K× × K×` (abelian maximal torus);
   - `C_{GL₂(K)}(trivIncl) ≅ GL₂(K)` (non-abelian);
   - `C_{GL₂(K)}(diagIncl)` and `C_{GL₂(K)}(trivIncl)` are not isomorphic as groups.
3. **Thom's Theorem for `Map(BS¹, ∏ᵢ K(ℚ, 2nᵢ))` and Rationalization Non-Commutativity**:
   - For every `ns : List Nat` and odd `d`, `thomDim ns d = 0`;
   - For every `ns : List Nat` and `m ≥ 1`, `thomDim ns (2 * m) = countGe m ns`;
   - Total rational homotopy rank `sumPos (thomDim ns) (2 * maxList ns) = sumList ns`;
   - For `BU(2)_ℚ ≃ K(ℚ, 2) × K(ℚ, 4)` (`[1, 2]`) vs. `BT_ℚ ≃ K(ℚ, 2) × K(ℚ, 2)` (`[1, 1]`):
     `thomDim [1, 2] 4 = 1`, `emDim [1, 1] 4 = 0`, `sumPos (thomDim [1, 2]) 4 = 3`,
     `sumPos (emDim [1, 1]) 4 = 2`, hence `thomDim [1, 2] ≠ emDim [1, 1]`. -/
theorem main :
    -- (1) Universal classifying-groupoid equivalence e_ρ : BC_G(ρ) ≃ Map_{Bρ}(BH, BG)
    (∀ (H G : Grp.{u}) (ρ : GrpHom H G),
      IsGpdEquiv (adjEvalFun ρ) ∧
      (∀ (c : (centralizerGrp ρ).Car) (h : H.Car),
        (centMulHom ρ).fn (c, h) = G.mul (@GpdFunctor.map _ _ (adjEvalFun ρ) PUnit.unit PUnit.unit c).1 (@GpdFunctor.map _ _ (deloopFun ρ) PUnit.unit PUnit.unit h)) ∧
      Nonempty (GrpIso (centralizerGrp ρ) (autGrp (mapGpd H G) ρ)) ∧
      (∀ φ ψ : GrpHom H G, Nonempty ((mapGpd H G).Hom φ ψ) ↔ AreConjugateHoms φ ψ)) ∧
    -- (2) Canonical inclusion K× ↪ GL₂(K) (algebraic model of U(1) ↪ U(2))
    ((∀ {K : Type} (F : KField K),
        (∃ u : K, u ≠ F.zero ∧ u ≠ F.one) →
        Nonempty (GrpIso (centralizerGrp (diagIncl F)) (prodGrp (unitGrp F) (unitGrp F))) ∧
        IsAbelian (centralizerGrp (diagIncl F)) ∧
        Nonempty (GrpIso (centralizerGrp (trivIncl F)) (gl2Grp F)) ∧
        ¬ IsAbelian (centralizerGrp (trivIncl F)) ∧
        ¬ Nonempty (GrpIso (centralizerGrp (diagIncl F)) (centralizerGrp (trivIncl F)))) ∧
     (∃ u : Fin 3, u ≠ f3Field.zero ∧ u ≠ f3Field.one)) ∧
    -- (3) Thom's mapping-space homotopy-dimension theorem & BU(2)_ℚ vs BT_ℚ separation
    ((∀ (ns : List Nat) (d : Nat), d % 2 = 1 → thomDim ns d = 0) ∧
     (∀ (ns : List Nat) (m : Nat), 1 ≤ m → thomDim ns (2 * m) = countGe m ns) ∧
     (∀ (ns : List Nat), sumPos (thomDim ns) (2 * maxList ns) = sumList ns) ∧
     (thomDim [1, 2] 4 = 1 ∧ emDim [1, 1] 4 = 0 ∧
      sumPos (thomDim [1, 2]) 4 = 3 ∧ sumPos (emDim [1, 1]) 4 = 2 ∧
      thomDim [1, 2] ≠ emDim [1, 1])) := by
  sorry

end OMA.S_mo_235593
