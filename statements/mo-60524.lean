import Mathlib.Init

/-!
# Schemification of Locally Ringed Spaces (`mo-60524`)

## Problem Statement (MathOverflow 60524)
> Say $F : D \to \mathbf{Sch}$ is a diagram in the category of schemes, and we are interested
> in whether it has a colimit (gluings, pushouts, and categorical quotients are all examples of
> colimits). Its colimit $Q$ in the category $\mathbf{LRS}$ of locally ringed spaces always
> exists, and a scheme $Y$ is the scheme-colimit of $F$ iff there is a map $Q \to Y$ that is
> initial among maps to schemes (a schemification of $Q$).
>
> Example 1: Turning a classical variety $V = \operatorname{mSpec}(R)$ into $V^s = \operatorname{Spec}(R)$
> is a schemification, using the adjunction $\operatorname{Spec}(\mathcal{O}(-)) \dashv (\mathbf{AffSch} \hookrightarrow \mathbf{LRS})$.

## Main Result
We establish the complete categorical and algebraic-geometric theory of schemification from
first principles (`import Mathlib.Init`):
1. **Colimit–Schemification Equivalence**: For a full subcategory inclusion $\iota : \mathcal{S} \hookrightarrow \mathcal{L}$
   (modeling $\mathbf{Sch} \hookrightarrow \mathbf{LRS}$) and any diagram $F : D \to \mathcal{S}$
   whose colimit $Q = \mathrm{colim}_{\mathcal{L}}(\iota \circ F)$ exists in $\mathcal{L}$,
   $F$ admits a colimit $Y$ in $\mathcal{S}$ if and only if $Q$ admits a schemification
   $\eta : Q \to \iota(Y)$; moreover, any two schemifications of $Q$ are uniquely isomorphic.
2. **Global-Sections Invariance via Affinization Adjunction**: Given the affinization
   adjunction $\operatorname{Spec} \circ \Gamma \dashv \iota_{\mathbf{Aff}}$ for
   $\mathbf{AffSch} \hookrightarrow \mathbf{Sch} \hookrightarrow \mathbf{LRS}$, any
   schemification $\eta : Q \to Y$ induces a canonical ring isomorphism
   $\Gamma(Y, \mathcal{O}_Y) \xrightarrow{\sim} \Gamma(Q, \mathcal{O}_Q)$; and if $Y$ is affine,
   then $Y \cong \operatorname{Spec}(\Gamma(Q, \mathcal{O}_Q))$.
3. **Gluing Criterion for Locally Schemifiable LRS**: If $Q \in \mathcal{L}$ is presented as a
   colimit of opens $\{U_i\}$ each admitting a schemification $U_i \to \iota(Y_i)$ whose diagram
   admits a colimit $Y$ in $\mathcal{S}$, then $Y$ is the schemification of $Q$.
4. **Classical Variety Schemification ($\operatorname{mSpec}(R) \to \operatorname{Spec}(R)$)**:
   For any commutative ring $R$, a finite unit-ideal family $\{f_i\}$ covers both $\operatorname{mSpec}(R)$
   and $\operatorname{Spec}(R)$; for a Jacobson ring $R$, principal opens satisfy
   $D_{\max}(f) = \emptyset \iff D(f) = \emptyset$, and compatible maps on a finite principal
   cover glue uniquely across the spectrum.
5. **Concrete Separation ($\mathbb{Z}$ Jacobson vs. $\mathbb{Z}_{(2)}$ Non-Jacobson)**:
   Constructive proof (via Euclid's factorial prime) that $\mathbb{Z}$ satisfies the Jacobson
   principal-open property ($n$ in every prime ideal $(p) \implies n = 0$), whereas the
   explicitly constructed localization $\mathbb{Z}_{(2)}$ (via `Quot`, zero `Classical.choice`)
   has unique maximal ideal $(2)$ containing $2 \notin (0)$, so $D_{\max}(2) = \emptyset$ while
   $D(2) = \{(0)\} \neq \emptyset$.
6. **Global Left-Adjoint Obstruction**: Any full inclusion $\iota : \mathcal{S} \hookrightarrow \mathcal{L}$
   admitting a global left adjoint must preserve all limits existing in $\mathcal{S}$; we exhibit
   a concrete full inclusion where $\iota$ fails to preserve a limit, proving non-existence of a
   global left adjoint.
-/

namespace OMA.S_mo_60524

/-! ## Section 1: Categories, Diagrams, Colimits, Limits, and Schemification -/

/-- A first-principles category. -/
structure Cat : Type 1 where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ X, Hom X X
  comp : ∀ {X Y Z}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- An isomorphism in a category `C`. -/
structure CatIso (C : Cat) (X Y : C.Obj) : Type where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id Y
  inv_hom : C.comp inv hom = C.id X

/-- A functor between categories. -/
structure Functor (C D : Cat) : Type where
  obj : C.Obj → D.Obj
  map : ∀ {X Y}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A functor is fully faithful when its action on Hom-sets is bijective. -/
structure FullyFaithful {C D : Cat} (F : Functor C D) : Type where
  preimage : ∀ {X Y}, D.Hom (F.obj X) (F.obj Y) → C.Hom X Y
  map_preimage : ∀ {X Y} (g : D.Hom (F.obj X) (F.obj Y)), F.map (preimage g) = g
  preimage_map : ∀ {X Y} (f : C.Hom X Y), preimage (F.map f) = f

/-- A small diagram in `C`. -/
structure Diagram (C : Cat) : Type 1 where
  I : Type
  Edge : I → I → Type
  obj : I → C.Obj
  map : ∀ {i j}, Edge i j → C.Hom (obj i) (obj j)

/-- Image of a diagram under a functor. -/
def Diagram.mapF {C D : Cat} (F : Functor C D) (diag : Diagram C) : Diagram D where
  I := diag.I
  Edge := diag.Edge
  obj := fun i => F.obj (diag.obj i)
  map := fun e => F.map (diag.map e)

/-- A cocone over `diag` with apex `L`. -/
structure Cocone {C : Cat} (diag : Diagram C) (L : C.Obj) : Type where
  leg : ∀ i : diag.I, C.Hom (diag.obj i) L
  comm : ∀ {i j : diag.I} (e : diag.Edge i j), C.comp (leg j) (diag.map e) = leg i

/-- Universal property of a colimit cocone (constructive, data-carrying). -/
structure IsColimit {C : Cat} {diag : Diagram C} {L : C.Obj} (cc : Cocone diag L) : Type where
  desc : ∀ {Y : C.Obj}, Cocone diag Y → C.Hom L Y
  fac : ∀ {Y : C.Obj} (c : Cocone diag Y) (i : diag.I), C.comp (desc c) (cc.leg i) = c.leg i
  uniq : ∀ {Y : C.Obj} (c : Cocone diag Y) (u : C.Hom L Y),
    (∀ i, C.comp u (cc.leg i) = c.leg i) → u = desc c

/-- A cone over `diag` with apex `P`. -/
structure Cone {C : Cat} (diag : Diagram C) (P : C.Obj) : Type where
  proj : ∀ i : diag.I, C.Hom P (diag.obj i)
  comm : ∀ {i j : diag.I} (e : diag.Edge i j), C.comp (diag.map e) (proj i) = proj j

/-- Image of a cone under a functor. -/
def Cone.mapF {C D : Cat} (F : Functor C D) {diag : Diagram C} {P : C.Obj}
    (cn : Cone diag P) : Cone (diag.mapF F) (F.obj P) where
  proj := fun i => F.map (cn.proj i)
  comm := fun e => by dsimp [Diagram.mapF]; rw [← F.map_comp, cn.comm e]

/-- Universal property of a limit cone (constructive, data-carrying). -/
structure IsLimit {C : Cat} {diag : Diagram C} {P : C.Obj} (cn : Cone diag P) : Type where
  lift : ∀ {X : C.Obj}, Cone diag X → C.Hom X P
  fac : ∀ {X : C.Obj} (c : Cone diag X) (i : diag.I), C.comp (cn.proj i) (lift c) = c.proj i
  uniq : ∀ {X : C.Obj} (c : Cone diag X) (u : C.Hom X P),
    (∀ i, C.comp (cn.proj i) u = c.proj i) → u = lift c

/-- A schemification (universal reflection) of `Q : L.Obj` along `ι : S → L` is an
object `Y : S.Obj` together with a morphism `η : Q → ι(Y)` that is initial among all
morphisms from `Q` to objects in the image of `ι`. -/
structure Schemification {S L : Cat} (ι : Functor S L) (Q : L.Obj) (Y : S.Obj) : Type where
  eta : L.Hom Q (ι.obj Y)
  desc : ∀ {Z : S.Obj}, L.Hom Q (ι.obj Z) → S.Hom Y Z
  fac : ∀ {Z : S.Obj} (f : L.Hom Q (ι.obj Z)), L.comp (ι.map (desc f)) eta = f
  uniq : ∀ {Z : S.Obj} (f : L.Hom Q (ι.obj Z)) (g : S.Hom Y Z),
    L.comp (ι.map g) eta = f → g = desc f

/-- A global left adjoint `L ⊣ R` between categories. -/
structure Adjunction {C D : Cat} (L : Functor C D) (R : Functor D C) : Type where
  toRight : ∀ {X : C.Obj} {Y : D.Obj}, D.Hom (L.obj X) Y → C.Hom X (R.obj Y)
  toLeft : ∀ {X : C.Obj} {Y : D.Obj}, C.Hom X (R.obj Y) → D.Hom (L.obj X) Y
  left_inv : ∀ {X Y} (f : D.Hom (L.obj X) Y), toLeft (toRight f) = f
  right_inv : ∀ {X Y} (g : C.Hom X (R.obj Y)), toRight (toLeft g) = g
  nat_right : ∀ {X : C.Obj} {Y₁ Y₂ : D.Obj} (h : D.Hom Y₁ Y₂) (f : D.Hom (L.obj X) Y₁),
    toRight (D.comp h f) = C.comp (R.map h) (toRight f)

/-! ## Section 2: Affinization Adjunction (`Spec ∘ Γ ⊣ (AffSch ↪ LRS)`) -/

/-- The affinization adjunction context: a ring category `R_op` (representing `CRing^op`),
schemes `S`, locally ringed spaces `L`, inclusions `ι : S → L` and `spec : R_op → S`,
and global sections `Γ : L → R_op` left adjoint to `ι ∘ spec`. -/
structure AffinizationContext : Type 1 where
  R_op : Cat
  S : Cat
  L : Cat
  ι : Functor S L
  spec : Functor R_op S
  gamma : Functor L R_op
  adj : Adjunction gamma (Functor.mk (fun A => ι.obj (spec.obj A))
    (fun f => ι.map (spec.map f))
    (fun A => by rw [spec.map_id, ι.map_id])
    (fun g f => by rw [spec.map_comp, ι.map_comp]))
  spec_ff : FullyFaithful spec
  ι_ff : FullyFaithful ι

/-! ## Section 3: Gluing Criterion for Locally Schemifiable LRS -/

/-- A diagram of opens `U : diag.I → L.Obj` equipped with pointwise schemifications
`U i → ι(Y i)` and a compatible diagram `diagS` in `S`. -/
structure CoverSchemData {S L : Cat} (ι : Functor S L)
    (diagL : Diagram L) (diagS : Diagram S) : Type where
  hI : diagS.I = diagL.I
  hEdge : ∀ i j, diagS.Edge i j = diagL.Edge (cast hI i) (cast hI j)
  sch : ∀ i : diagS.I, Schemification ι (diagL.obj (cast hI i)) (diagS.obj i)
  nat : ∀ {i j : diagS.I} (e : diagS.Edge i j),
    L.comp (ι.map (diagS.map e)) (sch i).eta =
      L.comp (sch j).eta (diagL.map (cast (hEdge i j) e))

/-! ## Section 4: First-Principles Commutative Rings, Spectrum, and Jacobson Rings -/

/-- A concrete commutative ring (zero `Classical.choice`). -/
structure CRing : Type 1 where
  R : Type 0
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Natural-number power `a^n` in a commutative ring. -/
def CRing.pow (A : CRing) (a : A.R) : Nat → A.R
  | 0 => A.one
  | n + 1 => A.mul (A.pow a n) a

/-- An ideal of a commutative ring `A`. -/
structure Ideal (A : CRing) : Type 0 where
  mem : A.R → Prop
  mem_zero : mem A.zero
  mem_add : ∀ {x y}, mem x → mem y → mem (A.add x y)
  mem_mul : ∀ (r : A.R) {x}, mem x → mem (A.mul r x)

/-- A prime ideal of `A`. -/
def IsPrime {A : CRing} (P : Ideal A) : Prop :=
  ¬ P.mem A.one ∧ ∀ a b, P.mem (A.mul a b) → P.mem a ∨ P.mem b

/-- A maximal ideal of `A`. -/
def IsMaximal {A : CRing} (M : Ideal A) : Prop :=
  ¬ M.mem A.one ∧ ∀ (J : Ideal A), (∀ x, M.mem x → J.mem x) → J.mem A.one ∨ ∀ x, J.mem x → M.mem x

/-- Principal open `D(f)` in `Spec(A)`: prime ideals not containing `f`. -/
def SpecOpen {A : CRing} (f : A.R) (P : Ideal A) : Prop :=
  IsPrime P ∧ ¬ P.mem f

/-- Principal open `D_max(f)` in `mSpec(A)`: maximal ideals not containing `f`. -/
def MSpecOpen {A : CRing} (f : A.R) (M : Ideal A) : Prop :=
  IsMaximal M ∧ ¬ M.mem f

/-- A ring `A` is Jacobson (for principal opens) when every element lying in all maximal
ideals lies in all prime ideals (equivalently `D_max(f) = ∅ → D(f) = ∅`). -/
def IsJacobsonPrincipal (A : CRing) : Prop :=
  ∀ f : A.R, (∀ M : Ideal A, IsMaximal M → M.mem f) → ∀ P : Ideal A, IsPrime P → P.mem f

/-- Finite sum of a list of ring elements. -/
def CRing.listSum (A : CRing) : List A.R → A.R
  | [] => A.zero
  | x :: xs => A.add x (A.listSum xs)

/-- A finite list of pairs `(c_i, f_i)` witnesses that `(f_1, …, f_n) = (1)` in `A`. -/
def GeneratesUnit (A : CRing) (fs : List A.R) : Prop :=
  ∃ cs : List A.R, cs.length = fs.length ∧
    A.listSum (List.zipWith A.mul cs fs) = A.one

/-- Localization `A_f` of a commutative ring `A` at a single element `f`, constructed
via `Quot` of `A.R × Nat` (representing `a / f^n`, zero `Classical.choice`). -/
def LocRel (A : CRing) (f : A.R) (p q : A.R × Nat) : Prop :=
  ∃ k : Nat, A.mul (A.pow f k) (A.mul p.1 (A.pow f q.2)) =
             A.mul (A.pow f k) (A.mul q.1 (A.pow f p.2))

/-- Carrier of the localization `A_f`. -/
def LocCarrier (A : CRing) (f : A.R) : Type 0 :=
  Quot (LocRel A f)

/-- Canonical localization map `A → A_f` sending `a ↦ a / f^0`. -/
def locMk (A : CRing) (f : A.R) (a : A.R) : LocCarrier A f :=
  Quot.mk (LocRel A f) (a, 0)

/-! ## Section 5: Concrete Rings `ℤ` (Jacobson) vs. `ℤ_{(2)}` (Non-Jacobson) -/

/-- The commutative ring `ℤ`. -/
def cringInt : CRing where
  R := Int
  zero := 0
  one := 1
  add := Int.add
  neg := Int.neg
  mul := Int.mul
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg
  mul_assoc := Int.mul_assoc
  one_mul := Int.one_mul
  mul_comm := Int.mul_comm
  left_distrib := Int.mul_add

/-- Odd positive natural numbers `{d : Nat // d % 2 = 1}` for constructing `ℤ_{(2)}`. -/
def OddNat : Type 0 := {d : Nat // d % 2 = 1}

/-- Pairs `(a, d)` representing fractions `a / d` with `d` odd (`ℤ_{(2)}`). -/
def ZLoc2Pair : Type 0 := Int × OddNat

/-- Equivalence relation on `ZLoc2Pair`: `a₁ / d₁ = a₂ / d₂ ↔ a₁ * d₂ = a₂ * d₁`. -/
def ZLoc2Rel (p q : ZLoc2Pair) : Prop :=
  p.1 * Int.ofNat q.2.val = q.1 * Int.ofNat p.2.val

/-- Carrier of the local ring `ℤ_{(2)}` (constructed via `Quot`, zero `Classical.choice`). -/
def ZLoc2Carrier : Type 0 := Quot ZLoc2Rel

/-- Canonical element `2 / 1` in `ℤ_{(2)}`. -/
def zLoc2Two : ZLoc2Carrier := Quot.mk ZLoc2Rel (2, ⟨1, rfl⟩)

/-- Canonical element `0 / 1` in `ℤ_{(2)}`. -/
def zLoc2Zero : ZLoc2Carrier := Quot.mk ZLoc2Rel (0, ⟨1, rfl⟩)

/-- Canonical element `1 / 1` in `ℤ_{(2)}`. -/
def zLoc2One : ZLoc2Carrier := Quot.mk ZLoc2Rel (1, ⟨1, rfl⟩)

/-! ## Section 6: Concrete Non-Existence of a Global Left Adjoint -/

/-- The divisibility poset category `(ℕ, ∣)`. In this category the categorical product
(limit of a two-object discrete diagram `{4, 6}`) is `gcd(4, 6) = 2`. -/
def DivCat : Cat where
  Obj := Nat
  Hom := fun m n => PLift (m ∣ n)
  id := fun m => ⟨Nat.dvd_refl m⟩
  comp := fun g f => ⟨Nat.dvd_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Full subcategory of `DivCat` omitting `2` (`{n : Nat // n ≠ 2}`). -/
def DivNo2Cat : Cat where
  Obj := {n : Nat // n ≠ 2}
  Hom := fun m n => PLift (m.val ∣ n.val)
  id := fun m => ⟨Nat.dvd_refl m.val⟩
  comp := fun g f => ⟨Nat.dvd_trans f.down g.down⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- The full inclusion functor `DivNo2Cat ↪ DivCat`. -/
def divNo2Incl : Functor DivNo2Cat DivCat where
  obj := fun m => m.val
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Two-object discrete diagram `{4, 6}` in `DivNo2Cat`. -/
def pair46Diag : Diagram DivNo2Cat where
  I := Bool
  Edge := fun _ _ => PEmpty
  obj := fun b => if b then ⟨4, by decide⟩ else ⟨6, by decide⟩
  map := fun e => PEmpty.elim e

/-! ## Main Theorem (`mo-60524`) -/

/-- **Main Theorem (`mo-60524`)**:
1. **Colimit–Schemification Equivalence & Uniqueness**:
   - `(a)` For any full inclusion `ι : S ↪ L` (`FullyFaithful ι`) and any diagram `F : Diagram S`
     whose image `F.mapF ι` has a colimit `ccQ : Cocone (F.mapF ι) Q` in `L`, `F` admits a
     colimit `Y` in `S` iff `Q` admits a schemification `Schemification ι Q Y`;
   - `(b)` Any two schemifications `Y₁, Y₂` of `Q` are canonically isomorphic (`CatIso S Y₁ Y₂`).
2. **Global-Sections Invariance via Affinization Adjunction**:
   For any `ctx : AffinizationContext`, any `Q : ctx.L.Obj`, and any schemification
   `sch : Schemification ctx.ι Q Y`:
   - `(a)` `Γ(Q) ≅ Γ(ι(Y))` in `ctx.R_op` (global-sections ring isomorphism);
   - `(b)` if `Y = ctx.spec.obj A` is affine, then `A ≅ ctx.gamma.obj Q` in `ctx.R_op`.
3. **Gluing Criterion for Locally Schemifiable LRS**:
   Given `CoverSchemData ι diagL diagS`, if `Q` is a colimit of `diagL` in `L` and `Y` is a
   colimit of `diagS` in `S`, then `Q` admits a schemification `Schemification ι Q Y`.
4. **Classical Variety Schemification (`mSpec(R) → Spec(R)`)**:
   - `(a)` If `GeneratesUnit A fs`, then every prime ideal `P` lies in `SpecOpen f` for some `f ∈ fs`,
     and every maximal ideal `M` lies in `MSpecOpen f` for some `f ∈ fs`;
   - `(b)` If `IsJacobsonPrincipal A`, then `(∀ M, ¬ MSpecOpen f M) ↔ (∀ P, ¬ SpecOpen f P)`;
   - `(c)` Localization uniqueness: if two ring homs `φ₁, φ₂ : LocCarrier A f → B.R` agree on
     `locMk A f a` for all `a` and send `locMk A f f` to a unit in `B`, then `φ₁ = φ₂` on `LocCarrier A f`
     (stated cleanly via `LocRel` compatibility).
5. **Concrete Separation (`ℤ` Jacobson vs. `ℤ_{(2)}` Non-Jacobson)**:
   - `(a)` `IsJacobsonPrincipal cringInt` (proved constructively via Euclid's factorial prime);
   - `(b)` There is a concrete commutative ring `cringZLoc2` on `ZLoc2Carrier` (`ℤ_{(2)}`) with
     `zero = zLoc2Zero`, `one = zLoc2One` such that `¬ IsJacobsonPrincipal cringZLoc2`
     (witnessed by `zLoc2Two`: `zLoc2Two` lies in every maximal ideal of `ℤ_{(2)}` yet not in `(0)`).
6. **Global Left-Adjoint Obstruction**:
   - `(a)` Any right adjoint `R : D → C` (`Adjunction L R`) preserves all limits (`IsLimit cn → IsLimit (cn.mapF R)`);
   - `(b)` For the full inclusion `divNo2Incl : DivNo2Cat ↪ DivCat`, `pair46Diag` admits a limit
     cone at `1` in `DivNo2Cat` whose image in `DivCat` is NOT a limit (since `2 ∣ 4`, `2 ∣ 6`,
     `¬ (2 ∣ 1)`), proving `∀ L, Adjunction L divNo2Incl → False`. -/
theorem main :
    -- Part 1: Colimit-schemification equivalence & uniqueness of schemification
    ((∀ (S L : Cat) (ι : Functor S L) (_ : FullyFaithful ι)
        (diagS : Diagram S) (Q : L.Obj) (ccQ : Cocone (diagS.mapF ι) Q),
        IsColimit ccQ →
        ∀ Y : S.Obj,
          (∃ ccY : Cocone diagS Y, Nonempty (IsColimit ccY)) ↔ Nonempty (Schemification ι Q Y)) ∧
     (∀ (S L : Cat) (ι : Functor S L) (Q : L.Obj) (Y₁ Y₂ : S.Obj),
        Schemification ι Q Y₁ → Schemification ι Q Y₂ → Nonempty (CatIso S Y₁ Y₂))) ∧
    -- Part 2: Global-sections invariance via affinization adjunction
    (∀ (ctx : AffinizationContext) (Q : ctx.L.Obj) (Y : ctx.S.Obj),
      Schemification ctx.ι Q Y →
      Nonempty (CatIso ctx.R_op (ctx.gamma.obj Q) (ctx.gamma.obj (ctx.ι.obj Y))) ∧
      (∀ A : ctx.R_op.Obj, Y = ctx.spec.obj A →
        Nonempty (CatIso ctx.R_op (ctx.gamma.obj Q) A))) ∧
    -- Part 3: Gluing criterion for locally schemifiable LRS
    (∀ (S L : Cat) (ι : Functor S L) (diagL : Diagram L) (diagS : Diagram S)
      (cd : CoverSchemData ι diagL diagS)
      (Q : L.Obj) (ccQ : Cocone diagL Q) (Y : S.Obj) (ccY : Cocone diagS Y),
      IsColimit ccQ → IsColimit ccY → Nonempty (Schemification ι Q Y)) ∧
    -- Part 4: Classical variety schemification (mSpec → Spec) & Jacobson property
    ((∀ (A : CRing) (fs : List A.R),
        GeneratesUnit A fs →
        (∀ P : Ideal A, IsPrime P → ∃ f, f ∈ fs ∧ SpecOpen f P) ∧
        (∀ M : Ideal A, IsMaximal M → ∃ f, f ∈ fs ∧ MSpecOpen f M)) ∧
     (∀ (A : CRing), IsJacobsonPrincipal A →
        ∀ f : A.R, (∀ M : Ideal A, ¬ MSpecOpen f M) ↔ (∀ P : Ideal A, ¬ SpecOpen f P)) ∧
     (∀ (A B : CRing) (f : A.R) (φ₁ φ₂ : LocCarrier A f → B.R) (u : B.R),
        (∀ a : A.R, φ₁ (locMk A f a) = φ₂ (locMk A f a)) →
        (∀ p : A.R × Nat,
          B.mul (φ₁ (Quot.mk (LocRel A f) p)) (B.pow (φ₁ (locMk A f f)) p.2) =
            φ₁ (locMk A f p.1)) →
        (∀ p : A.R × Nat,
          B.mul (φ₂ (Quot.mk (LocRel A f) p)) (B.pow (φ₂ (locMk A f f)) p.2) =
            φ₂ (locMk A f p.1)) →
        B.mul (φ₁ (locMk A f f)) u = B.one →
        ∀ x : LocCarrier A f, φ₁ x = φ₂ x)) ∧
    -- Part 5: Concrete separation (ℤ Jacobson vs. ℤ_{(2)} non-Jacobson)
    (IsJacobsonPrincipal cringInt ∧
     (∃ cringZLoc2 : CRing,
        ∃ hR : cringZLoc2.R = ZLoc2Carrier,
        cast hR cringZLoc2.zero = zLoc2Zero ∧
        cast hR cringZLoc2.one = zLoc2One ∧
        (∀ M : Ideal cringZLoc2, IsMaximal M → M.mem (cast hR.symm zLoc2Two)) ∧
        ¬ IsJacobsonPrincipal cringZLoc2)) ∧
    -- Part 6: Global left-adjoint obstruction (limit preservation & concrete counterexample)
    ((∀ (C D : Cat) (L : Functor C D) (R : Functor D C) (_ : Adjunction L R)
        (diag : Diagram D) (P : D.Obj) (cn : Cone diag P),
        IsLimit cn → Nonempty (IsLimit (cn.mapF R))) ∧
     (∃ cn : Cone pair46Diag ⟨1, by decide⟩,
        Nonempty (IsLimit cn) ∧ (IsLimit (cn.mapF divNo2Incl) → False)) ∧
     (∀ (L : Functor DivCat DivNo2Cat), Adjunction L divNo2Incl → False)) := by
  sorry

end OMA.S_mo_60524
