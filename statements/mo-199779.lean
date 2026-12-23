import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Algebra.Group.Int.Defs

/-!
# Formalization of `mo-199779` (Dimension Leaking in Homology as Opposed to Homotopy)

MathOverflow 199779 asks why homology tools such as Mayer-Vietoris "leak dimension" (requiring
knowledge of homology in lower degrees to compute a pushout, with no Seifert-van Kampen pushout
theorem for homology groups), whereas homotopy tools such as Seifert-van Kampen for the
fundamental groupoid `Π₁` preserve pushouts without leaking dimension, and why there is no
Mayer-Vietoris sequence for homotopy groups despite homotopy having long exact sequences of pairs.

We formalize the four structural theorems answering this question from first principles:
1. **General Mayer-Vietoris Long Exact Sequence and Exact Non-Leaking Criterion**:
   For any chain complex of abelian groups `X` and subcomplexes `U, V ≤ X` with `U + V = X`,
   there is a connecting homomorphism `δ_n : H_{n+1}(X) →+ H_n(U ∩ V)` making the Mayer-Vietoris
   sequence exact at all three positions. Moreover, the homology pushout map
   `H_{n+1}(U) × H_{n+1}(V) → H_{n+1}(X)` is surjective (no dimension leak into degree `n + 1`)
   if and only if `H_n(U ∩ V) → H_n(U) × H_n(V)` is injective.
2. **Explicit Dimension Leaking in Homology (`S¹ = I₊ ∪_{S⁰} I₋`)**:
   For the cellular chain complex of the circle `S¹` covered by two contractible arcs `I₊, I₋`
   meeting at `S⁰ = {0, 1}`, we have `H₁(I₊) = H₁(I₋) = H₁(S⁰) = 0` yet `H₁(S¹) ≃+ ℤ`, because
   `H₀(S⁰) → H₀(I₊) × H₀(I₋)` fails to be injective (its kernel is isomorphic to `ℤ`).
3. **Why the Fundamental Groupoid `Π₁` Does Not Leak Dimension (Groupoid Seifert-van Kampen)**:
   In the category of small groupoids, the fundamental groupoid `Π₁(S¹)` on `{0, 1}` is the exact
   pushout of `Π₁(I₊) ← Π₁(S⁰) → Π₁(I₋)` (it satisfies the universal property for every target
   groupoid `G`), because `Π₁` stores `π₀` in its object set.
4. **Why There Is No Mayer-Vietoris Sequence for Homotopy Groups (Failure of Homotopy Excision)**:
   On the triad with `π₁(W) = C₂ ↪ S₃ = π₁(V)` and `π₁(U) = 1`, the Seifert-van Kampen pushout
   `1 *_{C₂} S₃` is trivial (`⟨⟨C₂⟩⟩_{S₃} = S₃`), forcing `δ₂ : π₂(X, V) ↠ S₃` to be surjective.
   Consequently, any natural excision map `e : π₂(U, W) → π₂(X, V)` compatible with the pair
   connecting homomorphisms `δ₁ : π₂(U, W) → C₂` and `δ₂ : π₂(X, V) → S₃` cannot be surjective,
   whereas on abelianizations (`H₁`), `C₂ ↪ S₃` induces an isomorphism `Ab(C₂) ≃ Ab(S₃)`.
-/

namespace OMA.S_mo_199779

/-! ## Part 1 Definitions: Chain Complexes, Subcomplexes, and Homology -/

/-- An `ℕ`-graded chain complex of abelian groups with `d_n ∘ d_{n+1} = 0`. -/
structure ChainComplexAb where
  obj : Nat → Type
  grp : ∀ n, AddCommGroup (obj n)
  d : ∀ n, obj (n + 1) →+ obj n
  d_comp_d : ∀ n (x : obj (n + 2)), d n (d (n + 1) x) = 0

instance (C : ChainComplexAb) (n : Nat) : AddCommGroup (C.obj n) := C.grp n

/-- A chain map between chain complexes of abelian groups. -/
structure ChainMap (A B : ChainComplexAb) where
  f : ∀ n, A.obj n →+ B.obj n
  comm : ∀ n (x : A.obj (n + 1)), f n (A.d n x) = B.d n (f (n + 1) x)

/-- `n`-cycles of a chain complex (`Z_0(C) = C_0`, `Z_{n+1}(C) = ker d_n`). -/
def cycles (C : ChainComplexAb) : ∀ n, AddSubgroup (C.obj n)
  | 0 => ⊤
  | n + 1 => (C.d n).ker

/-- `n`-boundaries of a chain complex (`B_n(C) = im d_n`). -/
def boundaries (C : ChainComplexAb) (n : Nat) : AddSubgroup (C.obj n) :=
  (C.d n).range

/-- `n`-th homology group `H_n(C) = Z_n(C) / B_n(C)`. -/
def Homology (C : ChainComplexAb) (n : Nat) : Type :=
  cycles C n ⧸ (boundaries C n).addSubgroupOf (cycles C n)

instance (C : ChainComplexAb) (n : Nat) : AddCommGroup (Homology C n) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The homomorphism `H_n(φ) : H_n(A) →+ H_n(B)` induced by a chain map `φ : A → B`. -/
def inducedHomologyMap {A B : ChainComplexAb} (φ : ChainMap A B) (n : Nat) :
    Homology A n →+ Homology B n :=
  QuotientAddGroup.lift ((boundaries A n).addSubgroupOf (cycles A n))
    ((QuotientAddGroup.mk' ((boundaries B n).addSubgroupOf (cycles B n))).comp
      { toFun := fun z => ⟨φ.f n z.1, by
          cases n with
          | zero => trivial
          | succ k =>
            show B.d k (φ.f (k + 1) z.1) = 0
            rw [← φ.comm k z.1, z.2, map_zero]⟩
        map_zero' := by ext; exact map_zero (φ.f n)
        map_add' := fun x y => by ext; exact map_add (φ.f n) x.1 y.1 })
    (by
      intro z hz
      rcases hz with ⟨w, hw⟩
      show (QuotientAddGroup.mk ⟨φ.f n z.1, _⟩ : Homology B n) = 0
      rw [QuotientAddGroup.eq_zero_iff]
      refine ⟨φ.f (n + 1) w, ?_⟩
      show B.d n (φ.f (n + 1) w) = φ.f n z.1
      rw [← φ.comm n w, hw]; rfl)

/-- A chain subcomplex `U ≤ X`: a family of subgroups closed under the differential. -/
structure ChainSubcomplex (X : ChainComplexAb) where
  sub : ∀ n, AddSubgroup (X.obj n)
  d_mem : ∀ n {x : X.obj (n + 1)}, x ∈ sub (n + 1) → X.d n x ∈ sub n

/-- Intersection `U ∩ V` of two chain subcomplexes. -/
def subcomplexInter {X : ChainComplexAb} (U V : ChainSubcomplex X) : ChainSubcomplex X where
  sub n := U.sub n ⊓ V.sub n
  d_mem n {_} hx := ⟨U.d_mem n hx.1, V.d_mem n hx.2⟩

/-- The chain complex underlying a subcomplex `U ≤ X`. -/
def subcomplexToChain {X : ChainComplexAb} (U : ChainSubcomplex X) : ChainComplexAb where
  obj n := U.sub n
  grp n := inferInstance
  d n :=
    { toFun := fun x => ⟨X.d n x.1, U.d_mem n x.2⟩
      map_zero' := by ext; exact map_zero (X.d n)
      map_add' := fun x y => by ext; exact map_add (X.d n) x.1 y.1 }
  d_comp_d n x := by ext; exact X.d_comp_d n x.1

/-- Canonical inclusion chain map `U ↪ X`. -/
def subcomplexIncl {X : ChainComplexAb} (U : ChainSubcomplex X) :
    ChainMap (subcomplexToChain U) X where
  f n := (U.sub n).subtype
  comm _ _ := rfl

/-- Canonical inclusion chain map `U ∩ V ↪ U`. -/
def interInclLeft {X : ChainComplexAb} (U V : ChainSubcomplex X) :
    ChainMap (subcomplexToChain (subcomplexInter U V)) (subcomplexToChain U) where
  f _ :=
    { toFun := fun x => ⟨x.1, x.2.1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm _ _ := rfl

/-- Canonical inclusion chain map `U ∩ V ↪ V`. -/
def interInclRight {X : ChainComplexAb} (U V : ChainSubcomplex X) :
    ChainMap (subcomplexToChain (subcomplexInter U V)) (subcomplexToChain V) where
  f _ :=
    { toFun := fun x => ⟨x.1, x.2.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  comm _ _ := rfl

/-- Mayer-Vietoris map `α_n : H_n(U ∩ V) →+ H_n(U) × H_n(V)`, `z ↦ (i_*(z), -j_*(z))`. -/
def mvAlpha {X : ChainComplexAb} (U V : ChainSubcomplex X) (n : Nat) :
    Homology (subcomplexToChain (subcomplexInter U V)) n →+
      Homology (subcomplexToChain U) n × Homology (subcomplexToChain V) n :=
  AddMonoidHom.prod (inducedHomologyMap (interInclLeft U V) n)
    (-(inducedHomologyMap (interInclRight U V) n))

/-- Mayer-Vietoris map `β_n : H_n(U) × H_n(V) →+ H_n(X)`, `(u, v) ↦ k_*(u) + l_*(v)`. -/
def mvBeta {X : ChainComplexAb} (U V : ChainSubcomplex X) (n : Nat) :
    Homology (subcomplexToChain U) n × Homology (subcomplexToChain V) n →+ Homology X n :=
  (inducedHomologyMap (subcomplexIncl U) n).coprod (inducedHomologyMap (subcomplexIncl V) n)

/-! ## Part 2 Definitions: Cellular Chain Complex of `S¹ = I₊ ∪_{S⁰} I₋` -/

/-- Underlying graded abelian groups of the cellular chain complex of `S¹`. -/
abbrev circleObj : Nat → Type
  | 0 => Int × Int
  | 1 => Int × Int
  | _ + 2 => PUnit

instance circleGrp : ∀ n, AddCommGroup (circleObj n)
  | 0 => inferInstanceAs (AddCommGroup (Int × Int))
  | 1 => inferInstanceAs (AddCommGroup (Int × Int))
  | _ + 2 =>
    { add := fun _ _ => PUnit.unit
      zero := PUnit.unit
      neg := fun _ => PUnit.unit
      add_assoc := fun _ _ _ => rfl
      zero_add := fun _ => rfl
      add_zero := fun _ => rfl
      add_comm := fun _ _ => rfl
      neg_add_cancel := fun _ => rfl
      nsmul := fun _ _ => PUnit.unit
      zsmul := fun _ _ => PUnit.unit }


/-- Cellular chain complex of the circle `S¹` with two 0-cells `{v₀, v₁}` and two 1-cells `{e₊, e₋}`
    satisfying `d(e₊) = v₁ - v₀` and `d(e₋) = v₁ - v₀`. -/
abbrev circleChainComplex : ChainComplexAb where
  obj := circleObj
  grp := circleGrp
  d
    | 0 =>
      { toFun := fun e => (-(e.1 + e.2), e.1 + e.2)
        map_zero' := rfl
        map_add' := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ => Prod.ext (by change -((a₁ + a₂) + (b₁ + b₂)) = -(a₁ + b₁) + -(a₂ + b₂); omega) (by change (a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂); omega) }
    | _ + 1 => 0
  d_comp_d
    | 0, _ => rfl
    | _ + 1, _ => rfl

/-- Upper arc subcomplex `I₊ ⊆ S¹` (both vertices, edge `e₊` only: second coordinate `= 0`). -/
def upperArcSub : ChainSubcomplex circleChainComplex where
  sub
    | 0 => ⊤
    | 1 =>
      { carrier := { e : Int × Int | e.2 = 0 }
        zero_mem' := rfl
        add_mem' := fun ha hb => by show _ + _ = 0; rw [ha, hb]; rfl
        neg_mem' := fun ha => by show -_ = 0; rw [ha]; rfl }
    | _ + 2 => ⊤
  d_mem := by
    intro n x _
    cases n with
    | zero => trivial
    | succ k =>
      cases k with
      | zero => rfl
      | succ _ => trivial

/-- Lower arc subcomplex `I₋ ⊆ S¹` (both vertices, edge `e₋` only: first coordinate `= 0`). -/
def lowerArcSub : ChainSubcomplex circleChainComplex where
  sub
    | 0 => ⊤
    | 1 =>
      { carrier := { e : Int × Int | e.1 = 0 }
        zero_mem' := rfl
        add_mem' := fun ha hb => by show _ + _ = 0; rw [ha, hb]; rfl
        neg_mem' := fun ha => by show -_ = 0; rw [ha]; rfl }
    | _ + 2 => ⊤
  d_mem := by
    intro n x _
    cases n with
    | zero => trivial
    | succ k =>
      cases k with
      | zero => rfl
      | succ _ => trivial

/-! ## Part 3 Definitions: Small Groupoids and Fundamental Groupoids of `S¹ = I₊ ∪_{S⁰} I₋` -/

/-- A small groupoid defined from first principles. -/
structure SmallGroupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom y z → Hom x y → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x
  id_comp : ∀ {x y} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y} (f : Hom x y), comp f (id x) = f
  comp_assoc : ∀ {w x y z} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)
  inv_comp : ∀ {x y} (f : Hom x y), comp (inv f) f = id x
  comp_inv : ∀ {x y} (f : Hom x y), comp f (inv f) = id y

/-- A functor between small groupoids. -/
structure GroupoidFunctor (G H : SmallGroupoid) where
  mapObj : G.Obj → H.Obj
  mapHom : ∀ {x y}, G.Hom x y → H.Hom (mapObj x) (mapObj y)
  map_id : ∀ x, mapHom (G.id x) = H.id (mapObj x)
  map_comp : ∀ {x y z} (g : G.Hom y z) (f : G.Hom x y),
    mapHom (G.comp g f) = H.comp (mapHom g) (mapHom f)

/-- Composition of groupoid functors. -/
def GroupoidFunctor.comp {G H K : SmallGroupoid}
    (F₂ : GroupoidFunctor H K) (F₁ : GroupoidFunctor G H) : GroupoidFunctor G K where
  mapObj x := F₂.mapObj (F₁.mapObj x)
  mapHom f := F₂.mapHom (F₁.mapHom f)
  map_id x := by rw [F₁.map_id, F₂.map_id]
  map_comp g f := by rw [F₁.map_comp, F₂.map_comp]

/-- Discrete fundamental groupoid `Π₁(S⁰)` on two vertices `Bool`. -/
def discreteTwoGpd : SmallGroupoid where
  Obj := Bool
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  inv f := ⟨f.down.symm⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Indiscrete fundamental groupoid `Π₁(I)` of a contractible arc on two vertices `Bool`. -/
def indiscreteTwoGpd : SmallGroupoid where
  Obj := Bool
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  inv _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- Fundamental groupoid `Π₁(S¹)` on two vertices `Bool`, with `Hom x y = ℤ` and additive
    composition (vertex groups `≃ ℤ`). -/
def circleGpd : SmallGroupoid where
  Obj := Bool
  Hom _ _ := Int
  id _ := 0
  comp g f := f + g
  inv f := -f
  id_comp f := Int.add_zero f
  comp_id f := Int.zero_add f
  comp_assoc h g f := (Int.add_assoc f g h).symm
  inv_comp f := Int.add_right_neg f
  comp_inv f := Int.add_left_neg f

/-- Inclusion functor `Π₁(S⁰) → Π₁(I)`. -/
def inclS0ToArc : GroupoidFunctor discreteTwoGpd indiscreteTwoGpd where
  mapObj x := x
  mapHom _ := PUnit.unit
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Inclusion functor `Π₁(I₊) → Π₁(S¹)` sending the upper arc `false → true` to `0`. -/
def inclUpperArc : GroupoidFunctor indiscreteTwoGpd circleGpd where
  mapObj x := x
  mapHom _ := (0 : Int)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Vertex potential for the lower arc inclusion `Π₁(I₋) → Π₁(S¹)`. -/
def arcPotential : Bool → Int
  | false => 0
  | true => 1

/-- Inclusion functor `Π₁(I₋) → Π₁(S¹)` sending the lower arc `false → true` to `1`. -/
def inclLowerArc : GroupoidFunctor indiscreteTwoGpd circleGpd where
  mapObj x := x
  mapHom {x y} _ := arcPotential y - arcPotential x
  map_id x := Int.sub_self (arcPotential x)
  map_comp {x y z} _ _ := by
    show arcPotential z - arcPotential x =
      (arcPotential y - arcPotential x) + (arcPotential z - arcPotential y)
    omega

/-! ## Part 4 Definitions: Symmetric Group `S₃` and Transposition Subgroup `C₂ ↪ S₃` -/

/-- Three rotations `ℤ/3ℤ` for the semidirect product presentation `S₃ ≅ ℤ/3ℤ ⋊ ℤ/2ℤ`. -/
inductive Rot3
  | r0
  | r1
  | r2
  deriving DecidableEq

/-- Addition in `ℤ/3ℤ`. -/
def rot3Add : Rot3 → Rot3 → Rot3
  | .r0, b => b
  | a, .r0 => a
  | .r1, .r1 => .r2
  | .r1, .r2 => .r0
  | .r2, .r1 => .r0
  | .r2, .r2 => .r1

/-- Negation in `ℤ/3ℤ`. -/
def rot3Neg : Rot3 → Rot3
  | .r0 => .r0
  | .r1 => .r2
  | .r2 => .r1

/-- The 6-element symmetric group `S₃ ≅ ℤ/3ℤ ⋊ ℤ/2ℤ`, represented as `(r, s) : Rot3 × Bool`. -/
structure S3 where
  rot : Rot3
  refl : Bool
  deriving DecidableEq

/-- Group multiplication in `S₃`: `(r₁, s₁) * (r₂, s₂) = (r₁ ± r₂, s₁ xor s₂)`. -/
def s3Mul (a b : S3) : S3 :=
  ⟨if a.refl then rot3Add a.rot (rot3Neg b.rot) else rot3Add a.rot b.rot, xor a.refl b.refl⟩

/-- Group inverse in `S₃`. -/
def s3Inv (a : S3) : S3 :=
  ⟨if a.refl then a.rot else rot3Neg a.rot, a.refl⟩

instance : Group S3 where
  mul := s3Mul
  one := ⟨.r0, false⟩
  inv := s3Inv
  mul_assoc := by
    rintro ⟨r₁, s₁⟩ ⟨r₂, s₂⟩ ⟨r₃, s₃⟩
    cases r₁ <;> cases r₂ <;> cases r₃ <;> cases s₁ <;> cases s₂ <;> cases s₃ <;> rfl
  one_mul := by
    rintro ⟨r, s⟩
    cases r <;> cases s <;> rfl
  mul_one := by
    rintro ⟨r, s⟩
    cases r <;> cases s <;> rfl
  inv_mul_cancel := by
    rintro ⟨r, s⟩
    cases r <;> cases s <;> rfl

/-- The 2-element cyclic group `C₂` on `Bool` (`false` = identity, `true` = generator). -/
structure C2 where
  val : Bool
  deriving DecidableEq

instance : Group C2 where
  mul a b := ⟨xor a.val b.val⟩
  one := ⟨false⟩
  inv a := a
  mul_assoc := by rintro ⟨a⟩ ⟨b⟩ ⟨c⟩; cases a <;> cases b <;> cases c <;> rfl
  one_mul := by rintro ⟨a⟩; cases a <;> rfl
  mul_one := by rintro ⟨a⟩; cases a <;> rfl
  inv_mul_cancel := by rintro ⟨a⟩; cases a <;> rfl

/-- Inclusion of the non-normal transposition subgroup `C₂ ↪ S₃`, sending `true` to `(0, true)`. -/
def c2ToS3 : C2 →* S3 where
  toFun b := ⟨.r0, b.val⟩
  map_one' := rfl
  map_mul' := by rintro ⟨a⟩ ⟨b⟩; cases a <;> cases b <;> rfl

/-! ## Main Theorem -/

/-- Main theorem for `mo-199779`:
    1. General Mayer-Vietoris long exact sequence for any covering `U + V = X` of a chain complex
       of abelian groups, together with the exact criterion that homology does not leak dimension
       into degree `n + 1` iff `H_n(U ∩ V) → H_n(U) × H_n(V)` is injective.
    2. Explicit dimension leak on `S¹ = I₊ ∪_{S⁰} I₋`: `H₁(I₊) = H₁(I₋) = H₁(S⁰) = 0`, yet
       `H₁(S¹) ≃+ ℤ` and `ker(H₀(S⁰) → H₀(I₊) × H₀(I₋)) ≃+ ℤ`.
    3. Groupoid Seifert-van Kampen without dimension leak: `Π₁(S¹)` is the exact pushout of
       `Π₁(I₊) ← Π₁(S⁰) → Π₁(I₋)` in `SmallGroupoid`.
    4. Failure of homotopy excision (why no Mayer-Vietoris sequence exists for homotopy groups):
       `1 *_{C₂} S₃ = 1`, any natural excision map `e : π₂(U, W) → π₂(X, V)` compatible with
       `δ₁ : π₂(U, W) → C₂` and surjective `δ₂ : π₂(X, V) ↠ S₃` cannot be surjective, whereas
       `C₂ ↪ S₃` induces a bijection on homomorphisms into every abelian group (`Ab(C₂) ≃ Ab(S₃)`). -/
theorem main :
    -- Part 1: General Mayer-Vietoris LES & exact non-leaking criterion
    (∀ (X : ChainComplexAb) (U V : ChainSubcomplex X),
      (∀ n (x : X.obj n), ∃ u ∈ U.sub n, ∃ v ∈ V.sub n, u + v = x) →
      ∀ n, ∃ (δ : Homology X (n + 1) →+ Homology (subcomplexToChain (subcomplexInter U V)) n),
        (∀ y, mvBeta U V (n + 1) y = 0 ↔ ∃ z, mvAlpha U V (n + 1) z = y) ∧
        (∀ x, δ x = 0 ↔ ∃ y, mvBeta U V (n + 1) y = x) ∧
        (∀ z, mvAlpha U V n z = 0 ↔ ∃ x, δ x = z) ∧
        (Function.Surjective (mvBeta U V (n + 1)) ↔ Function.Injective (mvAlpha U V n))) ∧
    -- Part 2: Explicit dimension leaking in homology on S¹ = I₊ ∪_{S⁰} I₋
    ((∀ n (x : circleChainComplex.obj n),
        ∃ u ∈ upperArcSub.sub n, ∃ v ∈ lowerArcSub.sub n, u + v = x) ∧
      (∀ x : Homology (subcomplexToChain upperArcSub) 1, x = 0) ∧
      (∀ x : Homology (subcomplexToChain lowerArcSub) 1, x = 0) ∧
      (∀ x : Homology (subcomplexToChain (subcomplexInter upperArcSub lowerArcSub)) 1, x = 0) ∧
      Nonempty (Homology circleChainComplex 1 ≃+ Int) ∧
      Nonempty ((mvAlpha upperArcSub lowerArcSub 0).ker ≃+ Int)) ∧
    -- Part 3: Groupoid Seifert-van Kampen on S¹ = I₊ ∪_{S⁰} I₋ (no dimension leak)
    (inclUpperArc.comp inclS0ToArc = inclLowerArc.comp inclS0ToArc ∧
      ∀ (G : SmallGroupoid)
        (F₁ F₂ : GroupoidFunctor indiscreteTwoGpd G),
        F₁.comp inclS0ToArc = F₂.comp inclS0ToArc →
        ∃! F : GroupoidFunctor circleGpd G,
          F.comp inclUpperArc = F₁ ∧ F.comp inclLowerArc = F₂) ∧
    -- Part 4: Failure of homotopy excision on (C₂ ↪ S₃, 1) vs. abelianization isomorphism
    ((∀ (Q : Type) [Group Q] (φ : S3 →* Q),
        (∀ b : C2, φ (c2ToS3 b) = 1) → ∀ g : S3, φ g = 1) ∧
      (∀ (Pi2UW Pi2XV : Type) [Group Pi2UW] [Group Pi2XV]
        (δ₁ : Pi2UW →* C2) (δ₂ : Pi2XV →* S3) (e : Pi2UW →* Pi2XV),
        Function.Surjective δ₂ →
        (∀ x, δ₂ (e x) = c2ToS3 (δ₁ x)) →
        ¬ Function.Surjective e) ∧
      (∀ (A : Type) [CommGroup A],
        Function.Bijective (fun φ : S3 →* A => φ.comp c2ToS3))) := by
  sorry

end OMA.S_mo_199779
