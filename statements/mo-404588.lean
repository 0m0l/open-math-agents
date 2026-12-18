import Mathlib.Init

/-!
# Drinfeld Center of a Tensor Category (MathOverflow 404588)

MathOverflow 404588 asks:
1. Whether the Drinfeld center $\mathcal{Z}(\operatorname{Rep}(\mathbb{Z}_2))$ (equivalently
   $\mathcal{Z}(\operatorname{Vec}_{\mathbb{Z}_2})$) yields the $\mathbb{Z}_2 \times \mathbb{Z}_2$
   Toric Code modular tensor category with simple anyons $\{1, e, m, \psi\}$;
2. Whether the Drinfeld center construction alone uniquely determines the possible anyonic
   excitations from the fusion rules, and whether it uniquely determines the input tensor
   category (or microscopic lattice $C^*$-algebra).

Working from first principles in Lean 4 (importing only `Mathlib.Init`, with zero
`Classical.choice`), we formalize:
1. **General Drinfeld Center Construction**: For every strict monoidal category `C`, its
   Drinfeld center `Z(C)` (objects = `ZObj C`, morphisms = `ZHom C`) carries a canonical
   **braided monoidal structure** `DrinfeldCenterBraiding C` whose braiding on `(X, γ), (Y, δ)`
   is `γ_Y`, satisfying invertibility, naturality, and both hexagon axioms.
2. **Toric Code UMTC $\mathcal{Z}(\operatorname{Vec}_{\mathbb{Z}_2})$**: Computing the
   half-braidings on $\mathbb{Z}_2$ yields the 4 simple objects $\{1, e, m, \psi\} \cong
   \mathbb{Z}_2 \times \mathbb{Z}_2$, topological twists $\theta_{\mathrm{TC}} = (1, 1, 1, -1)$
   (3 bosons and 1 fermion), and modular matrices $(S_{\mathrm{TC}}, T_{\mathrm{TC}})$ over
   $\mathbb{Z}[i]$ satisfying $S_{\mathrm{TC}}^2 = 4 I$ (non-degeneracy) and
   $(S_{\mathrm{TC}} T_{\mathrm{TC}})^3 = 8 I$ (modular $\mathrm{SL}_2(\mathbb{Z})$ relation).
3. **3-Cocycle Dependence & Double Semion $\mathcal{Z}(\operatorname{Vec}_{\mathbb{Z}_2}^\omega)$**:
   The nontrivial 3-cocycle $\omega \in Z^3(\mathbb{Z}_2, \mathbb{Z}[i]^\times)$ with
   $\omega(1, 1, 1) = -1$ satisfies the pentagon 3-cocycle identity, is **not** a 3-coboundary,
   and yields the Double Semion UMTC with the same $\mathbb{Z}_2 \times \mathbb{Z}_2$ fusion
   rules, twists $\theta_{\mathrm{DS}} = (1, i, -i, 1)$, $S_{\mathrm{DS}}^2 = 4 I$, and
   $(S_{\mathrm{DS}} T_{\mathrm{DS}})^3 = 8 I$, which is **not** braided-equivalent to Toric Code
   (no bijection on `Fin 4` preserves twists).
4. **Morita Non-Uniqueness ($\operatorname{Vec}_{S_3}$ vs. $\operatorname{Rep}(S_3)$)**:
   The fusion rings of $\operatorname{Vec}_{S_3}$ (rank 6, FP-dims $1,1,1,1,1,1$) and
   $\operatorname{Rep}(S_3)$ (rank 3, FP-dims $1,1,2$) are both valid associative fusion rings
   of global FP-dimension $6$ matching $\mathrm{FPdim}(\mathcal{Z}) = \mathrm{FPdim}(D(S_3)) = 36$
   (with 8 simple objects of dimensions $1,1,2,3,3,2,2,2$), yet are **not** isomorphic as fusion
   rings — showing that $\mathcal{Z}(\mathcal{C})$ does not uniquely determine $\mathcal{C}$.
-/

namespace OMA.S_mo_404588

/-! ### Part 1: Strict Monoidal Categories and the Drinfeld Center -/

/-- A strict monoidal category (Mac Lane). -/
structure StrictMonCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)
  unit : Obj
  tensorObj : Obj → Obj → Obj
  tensorHom : ∀ {X₁ Y₁ X₂ Y₂ : Obj},
    Hom X₁ Y₁ → Hom X₂ Y₂ → Hom (tensorObj X₁ X₂) (tensorObj Y₁ Y₂)
  tensor_id : ∀ X Y : Obj, tensorHom (id X) (id Y) = id (tensorObj X Y)
  tensor_comp : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : Obj}
    (g₁ : Hom Y₁ Z₁) (f₁ : Hom X₁ Y₁) (g₂ : Hom Y₂ Z₂) (f₂ : Hom X₂ Y₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  tensor_unit_left : ∀ X : Obj, tensorObj unit X = X
  tensor_unit_right : ∀ X : Obj, tensorObj X unit = X
  tensor_assoc : ∀ X Y Z : Obj, tensorObj (tensorObj X Y) Z = tensorObj X (tensorObj Y Z)
  tensorHom_unit_left : ∀ {X Y : Obj} (f : Hom X Y), HEq (tensorHom (id unit) f) f
  tensorHom_unit_right : ∀ {X Y : Obj} (f : Hom X Y), HEq (tensorHom f (id unit)) f
  tensorHom_assoc : ∀ {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Obj}
    (f₁ : Hom X₁ Y₁) (f₂ : Hom X₂ Y₂) (f₃ : Hom X₃ Y₃),
    HEq (tensorHom (tensorHom f₁ f₂) f₃) (tensorHom f₁ (tensorHom f₂ f₃))

/-- Transport a morphism in a strict monoidal category along object equalities. -/
def castHom (C : StrictMonCat) {X X' Y Y' : C.Obj}
    (hX : X = X') (hY : Y = Y') (f : C.Hom X Y) : C.Hom X' Y' :=
  hX ▸ hY ▸ f

/-- A half-braiding on an object `X` of a strict monoidal category `C`:
    a natural isomorphism `γ_Y : X ⊗ Y ≃ Y ⊗ X` satisfying the tensor hexagon. -/
structure HalfBraiding (C : StrictMonCat) (X : C.Obj) where
  braid : ∀ Y : C.Obj, C.Hom (C.tensorObj X Y) (C.tensorObj Y X)
  inv : ∀ Y : C.Obj, C.Hom (C.tensorObj Y X) (C.tensorObj X Y)
  left_inv : ∀ Y : C.Obj, C.comp (inv Y) (braid Y) = C.id (C.tensorObj X Y)
  right_inv : ∀ Y : C.Obj, C.comp (braid Y) (inv Y) = C.id (C.tensorObj Y X)
  natural : ∀ {Y Z : C.Obj} (g : C.Hom Y Z),
    C.comp (C.tensorHom g (C.id X)) (braid Y) =
    C.comp (braid Z) (C.tensorHom (C.id X) g)
  tensor_axiom : ∀ Y Z : C.Obj,
    braid (C.tensorObj Y Z) =
      C.comp
        (castHom C rfl (C.tensor_assoc Y Z X).symm
          (C.tensorHom (C.id Y) (braid Z)))
        (castHom C (C.tensor_assoc X Y Z) (C.tensor_assoc Y X Z)
          (C.tensorHom (braid Y) (C.id Z)))

/-- Objects of the Drinfeld center `Z(C)`: pairs `(X, γ)` of an object and a half-braiding. -/
structure ZObj (C : StrictMonCat) where
  obj : C.Obj
  hb : HalfBraiding C obj

/-- Morphisms in the Drinfeld center `Z(C)`: morphisms in `C` commuting with half-braidings. -/
structure ZHom (C : StrictMonCat) (A B : ZObj C) where
  hom : C.Hom A.obj B.obj
  comm : ∀ Y : C.Obj,
    C.comp (B.hb.braid Y) (C.tensorHom hom (C.id Y)) =
    C.comp (C.tensorHom (C.id Y) hom) (A.hb.braid Y)

/-- A braided monoidal category structure on the Drinfeld center `(ZObj C, ZHom C)`
    induced by `C` with canonical braiding `c_{(X,γ),(Y,δ)} = γ_Y`. -/
structure DrinfeldCenterBraiding (C : StrictMonCat) where
  id : ∀ A : ZObj C, ZHom C A A
  id_hom : ∀ A : ZObj C, (id A).hom = C.id A.obj
  comp : ∀ {A B D : ZObj C}, ZHom C B D → ZHom C A B → ZHom C A D
  comp_hom : ∀ {A B D : ZObj C} (g : ZHom C B D) (f : ZHom C A B),
    (comp g f).hom = C.comp g.hom f.hom
  id_comp : ∀ {A B : ZObj C} (f : ZHom C A B), comp (id B) f = f
  comp_id : ∀ {A B : ZObj C} (f : ZHom C A B), comp f (id A) = f
  comp_assoc : ∀ {W A B D : ZObj C} (h : ZHom C B D) (g : ZHom C A B) (f : ZHom C W A),
    comp (comp h g) f = comp h (comp g f)
  unit : ZObj C
  unit_obj : unit.obj = C.unit
  tensorObj : ZObj C → ZObj C → ZObj C
  tensorObj_obj : ∀ A B : ZObj C, (tensorObj A B).obj = C.tensorObj A.obj B.obj
  tensorHom : ∀ {A₁ B₁ A₂ B₂ : ZObj C},
    ZHom C A₁ B₁ → ZHom C A₂ B₂ → ZHom C (tensorObj A₁ A₂) (tensorObj B₁ B₂)
  tensorHom_hom : ∀ {A₁ B₁ A₂ B₂ : ZObj C} (f₁ : ZHom C A₁ B₁) (f₂ : ZHom C A₂ B₂),
    HEq (tensorHom f₁ f₂).hom (C.tensorHom f₁.hom f₂.hom)
  tensor_id : ∀ A B : ZObj C, tensorHom (id A) (id B) = id (tensorObj A B)
  tensor_comp : ∀ {A₁ B₁ D₁ A₂ B₂ D₂ : ZObj C}
    (g₁ : ZHom C B₁ D₁) (f₁ : ZHom C A₁ B₁) (g₂ : ZHom C B₂ D₂) (f₂ : ZHom C A₂ B₂),
    tensorHom (comp g₁ f₁) (comp g₂ f₂) = comp (tensorHom g₁ g₂) (tensorHom f₁ f₂)
  braid : ∀ A B : ZObj C, ZHom C (tensorObj A B) (tensorObj B A)
  braid_hom : ∀ A B : ZObj C, HEq (braid A B).hom (A.hb.braid B.obj)
  braidInv : ∀ A B : ZObj C, ZHom C (tensorObj B A) (tensorObj A B)
  left_inv : ∀ A B : ZObj C, comp (braidInv A B) (braid A B) = id (tensorObj A B)
  right_inv : ∀ A B : ZObj C, comp (braid A B) (braidInv A B) = id (tensorObj B A)
  natural : ∀ {A₁ B₁ A₂ B₂ : ZObj C} (f : ZHom C A₁ B₁) (g : ZHom C A₂ B₂),
    comp (tensorHom g f) (braid A₁ A₂) = comp (braid B₁ B₂) (tensorHom f g)
  hexagon_right : ∀ A B D : ZObj C,
    HEq (braid A (tensorObj B D)).hom
      (C.comp
        (castHom C rfl (C.tensor_assoc B.obj D.obj A.obj).symm
          (C.tensorHom (C.id B.obj) (A.hb.braid D.obj)))
        (castHom C (C.tensor_assoc A.obj B.obj D.obj) (C.tensor_assoc B.obj A.obj D.obj)
          (C.tensorHom (A.hb.braid B.obj) (C.id D.obj))))
  hexagon_left : ∀ A B D : ZObj C,
    HEq (braid (tensorObj A B) D).hom
      (C.comp
        (castHom C (C.tensor_assoc A.obj D.obj B.obj) (C.tensor_assoc D.obj A.obj B.obj)
          (C.tensorHom (A.hb.braid D.obj) (C.id B.obj)))
        (castHom C (C.tensor_assoc A.obj B.obj D.obj).symm rfl
          (C.tensorHom (C.id A.obj) (B.hb.braid D.obj))))

/-! ### Part 2 & 3: Gaussian Integers, Toric Code `Z(Vec_{Z/2})`, and Double Semion `Z(Vec_{Z/2}^ω)` -/

/-- Gaussian integers `Z[i] = { re + im * i | re, im ∈ Z }`. -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq

def gZero : GaussInt := ⟨0, 0⟩
def gOne : GaussInt := ⟨1, 0⟩
def gNegOne : GaussInt := ⟨-1, 0⟩
def gI : GaussInt := ⟨0, 1⟩
def gNegI : GaussInt := ⟨0, -1⟩

def gAdd (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def gMul (a b : GaussInt) : GaussInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

/-- Matrix multiplication for `4 × 4` matrices over `GaussInt`. -/
def mat4Mul (A B : Fin 4 → Fin 4 → GaussInt) (i j : Fin 4) : GaussInt :=
  gAdd (gAdd (gMul (A i ⟨0, by decide⟩) (B ⟨0, by decide⟩ j))
             (gMul (A i ⟨1, by decide⟩) (B ⟨1, by decide⟩ j)))
       (gAdd (gMul (A i ⟨2, by decide⟩) (B ⟨2, by decide⟩ j))
             (gMul (A i ⟨3, by decide⟩) (B ⟨3, by decide⟩ j)))

/-- Scalar multiple of the `4 × 4` identity matrix over `GaussInt`. -/
def mat4Scalar (c : GaussInt) (i j : Fin 4) : GaussInt :=
  if i = j then c else gZero

/-- Diagonal `4 × 4` matrix from a 4-tuple of twists `θ : Fin 4 → GaussInt`. -/
def mat4Diag (θ : Fin 4 → GaussInt) (i j : Fin 4) : GaussInt :=
  if i = j then θ i else gZero

/-- Character pairing `χ_b(a) = (-1)^(a ∧ b)` on `Z/2 = Bool`. -/
def z2Char (b a : Bool) : GaussInt :=
  if b && a then gNegOne else gOne

/-- Encoding of `Z/2 × Z/2 = {1, e, m, ψ}` as `Fin 4`:
    `0 ↦ (false, false) = 1`, `1 ↦ (false, true) = e`,
    `2 ↦ (true, false) = m`, `3 ↦ (true, true) = ψ`. -/
def decodeZ2Pair (idx : Fin 4) : Bool × Bool :=
  match idx.val with
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | _ => (true, true)

/-- Toric Code `Z(Vec_{Z/2})` topological twists `θ(g, χ) = χ(g)`: `(1, 1, 1, -1)`. -/
def toricTwist (idx : Fin 4) : GaussInt :=
  let p := decodeZ2Pair idx
  z2Char p.2 p.1

/-- Toric Code unnormalized modular `S`-matrix `S_{(g,χ),(h,ρ)} = χ(h) * ρ(g)`. -/
def toricS (i j : Fin 4) : GaussInt :=
  let p := decodeZ2Pair i
  let q := decodeZ2Pair j
  gMul (z2Char p.2 q.1) (z2Char q.2 p.1)

/-- The nontrivial 3-cocycle `ω : (Z/2)^3 → Z[i]×` with `ω(true, true, true) = -1` and `1` elsewhere. -/
def dsCocycle (a b c : Bool) : GaussInt :=
  if a && b && c then gNegOne else gOne

/-- 3-cocycle pentagon condition for `ω : Bool^3 → GaussInt` (using `xor` for `Z/2` addition). -/
def IsZ2ThreeCocycle (ω : Bool → Bool → Bool → GaussInt) : Prop :=
  ∀ a b c d : Bool,
    gMul (gMul (ω b c d) (ω a (xor b c) d)) (ω a b c) =
    gMul (ω (xor a b) c d) (ω a b (xor c d))

/-- `ω` is a 3-coboundary of a 2-cochain `β : Bool^2 → GaussInt` (with values in `Z[i]×`). -/
def IsZ2ThreeCoboundary (ω : Bool → Bool → Bool → GaussInt) : Prop :=
  ∃ β : Bool → Bool → GaussInt,
    (∀ x y : Bool, ∃ inv : GaussInt, gMul (β x y) inv = gOne) ∧
    ∀ a b c : Bool,
      gMul (gMul (ω a b c) (β (xor a b) c)) (β a b) =
      gMul (β b c) (β a (xor b c))

/-- Double Semion `Z(Vec_{Z/2}^ω)` topological twists `(1, i, -i, 1)`. -/
def dsTwist (idx : Fin 4) : GaussInt :=
  match idx.val with
  | 0 => gOne
  | 1 => gI
  | 2 => gNegI
  | _ => gOne

/-- Double Semion unnormalized modular `S`-matrix:
    `[[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]]`. -/
def dsS (i j : Fin 4) : GaussInt :=
  match i.val, j.val with
  | 0, _ => gOne
  | _, 0 => gOne
  | 1, 1 => gNegOne
  | 1, 2 => gOne
  | 1, 3 => gNegOne
  | 2, 1 => gOne
  | 2, 2 => gNegOne
  | 2, 3 => gNegOne
  | 3, 1 => gNegOne
  | 3, 2 => gNegOne
  | _, _ => gOne

/-! ### Part 4: Finite Fusion Rings & Morita Non-Uniqueness (`Vec_{S_3}` vs. `Rep(S_3)`) -/

/-- Sum of `f : Fin r → Nat`. -/
def finSum : ∀ {r : Nat}, (Fin r → Nat) → Nat
  | 0, _ => 0
  | r + 1, f => f ⟨0, Nat.zero_lt_succ r⟩ + finSum (fun i : Fin r => f i.succ)

/-- A finite fusion ring of rank `r` with unit `0`, associative multiplication constants
    `N a b c`, and integer Frobenius-Perron dimensions `fpDim`. -/
structure FusionRing (r : Nat) where
  unit : Fin r
  mult : Fin r → Fin r → Fin r → Nat
  unit_left : ∀ a c : Fin r, mult unit a c = if a = c then 1 else 0
  unit_right : ∀ a c : Fin r, mult a unit c = if a = c then 1 else 0
  assoc : ∀ a b c d : Fin r,
    finSum (fun x => mult a b x * mult x c d) =
    finSum (fun y => mult a y d * mult b c y)
  fpDim : Fin r → Nat
  fpDim_pos : ∀ a : Fin r, 1 ≤ fpDim a
  fpDim_mult : ∀ a b : Fin r, fpDim a * fpDim b = finSum (fun c => mult a b c * fpDim c)

/-- Global Frobenius-Perron dimension `∑_a fpDim(a)^2` of a fusion ring. -/
def globalFPDim {r : Nat} (R : FusionRing r) : Nat :=
  finSum (fun a => R.fpDim a * R.fpDim a)

/-- Simple-object dimensions of the Drinfeld center `Z(Vec_{S_3}) ≃ Z(Rep(S_3)) ≃ Rep(D(S_3))`:
    8 simple objects of dimensions `(1, 1, 2, 3, 3, 2, 2, 2)`, with `∑ d_i^2 = 36 = 6^2`. -/
def doubleS3Dim (i : Fin 8) : Nat :=
  match i.val with
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 3
  | 5 => 2
  | 6 => 2
  | _ => 2

/--
Main Theorem on the Drinfeld Center of a Tensor Category (MO 404588):

1. **General Braided Monoidal Structure of the Drinfeld Center**:
   For every strict monoidal category `C`, its Drinfeld center `(ZObj C, ZHom C)` carries a
   `DrinfeldCenterBraiding C` whose braiding on `(X, γ), (Y, δ)` is the half-braiding `γ_Y`
   and satisfies invertibility, naturality, and both hexagon axioms.
2. **Toric Code UMTC `Z(Vec_{Z/2})`**:
   `toricTwist` has values `(1, 1, 1, -1)` (3 bosons, 1 fermion), and the modular matrices
   `S = toricS`, `T = mat4Diag toricTwist` satisfy `S^2 = 4 I` (non-degeneracy) and
   `(S T)^3 = 8 I` (modular `SL_2(Z)` relation).
3. **3-Cocycle Dependence & Double Semion `Z(Vec_{Z/2}^ω)`**:
   `dsCocycle` is a valid `Z/2` 3-cocycle that is **not** a 3-coboundary; the Double Semion
   modular matrices `S = dsS`, `T = mat4Diag dsTwist` satisfy `S^2 = 4 I` and `(S T)^3 = 8 I`;
   yet Toric Code and Double Semion are **not** braided-equivalent (no bijection
   `π : Fin 4 → Fin 4` satisfies `∀ a, dsTwist (π a) = toricTwist a`).
4. **Morita Non-Uniqueness (`Vec_{S_3}` vs. `Rep(S_3)`)**:
   There exist fusion rings `R_vec : FusionRing 6` (modeling `Vec_{S_3}`) and
   `R_rep : FusionRing 3` (modeling `Rep(S_3)`) both of global Frobenius-Perron dimension `6`,
   matching `finSum (fun i : Fin 8 => doubleS3Dim i * doubleS3Dim i) = 36 = 6 * 6`,
   while there is **no** bijection `Fin 6 → Fin 3` (so `Vec_{S_3}` and `Rep(S_3)` cannot be
   monoidally equivalent despite sharing the Drinfeld center `Rep(D(S_3))`).
-/
theorem main :
    (∀ C : StrictMonCat, Nonempty (DrinfeldCenterBraiding C)) ∧
    ((toricTwist ⟨0, by decide⟩ = gOne ∧ toricTwist ⟨1, by decide⟩ = gOne ∧
      toricTwist ⟨2, by decide⟩ = gOne ∧ toricTwist ⟨3, by decide⟩ = gNegOne) ∧
      (∀ i j : Fin 4, mat4Mul toricS toricS i j = mat4Scalar ⟨4, 0⟩ i j) ∧
      (∀ i j : Fin 4,
        let ST := mat4Mul toricS (mat4Diag toricTwist)
        mat4Mul (mat4Mul ST ST) ST i j = mat4Scalar ⟨8, 0⟩ i j)) ∧
    (IsZ2ThreeCocycle dsCocycle ∧
      ¬ IsZ2ThreeCoboundary dsCocycle ∧
      (∀ i j : Fin 4, mat4Mul dsS dsS i j = mat4Scalar ⟨4, 0⟩ i j) ∧
      (∀ i j : Fin 4,
        let ST := mat4Mul dsS (mat4Diag dsTwist)
        mat4Mul (mat4Mul ST ST) ST i j = mat4Scalar ⟨8, 0⟩ i j) ∧
      (¬ ∃ (π : Fin 4 → Fin 4) (πinv : Fin 4 → Fin 4),
        (∀ a, πinv (π a) = a) ∧ (∀ a, π (πinv a) = a) ∧
        ∀ a : Fin 4, dsTwist (π a) = toricTwist a)) ∧
    (∃ (R_vec : FusionRing 6) (R_rep : FusionRing 3),
      globalFPDim R_vec = 6 ∧
      globalFPDim R_rep = 6 ∧
      finSum (fun i : Fin 8 => doubleS3Dim i * doubleS3Dim i) = globalFPDim R_vec * globalFPDim R_rep ∧
      ¬ ∃ (f : Fin 6 → Fin 3) (g : Fin 3 → Fin 6),
        (∀ x, g (f x) = x) ∧ (∀ y, f (g y) = y)) := by
  sorry

end OMA.S_mo_404588
