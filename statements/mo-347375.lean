import Mathlib.Init

/-!
# Compactly Supported Cohomology of Topological Deligne-Mumford Stacks (mo-347375)

First-principles formalization of rational compactly supported cohomology for
separated locally compact Hausdorff topological Deligne-Mumford stacks presented
by proper etale groupoids and global quotients `[X / G]`:

1. **Global Quotient Invariance (`H^i_c([X/G], Q) ≃ H^i_c(X, Q)^G`)**:
   For any finite group `G` of order `m > 0` acting on a `Q`-cochain complex `C`,
   the Reynolds averaging operator `R(x) = (1/m) ∑_{g ∈ G} g · x` is an
   idempotent `G`-invariant cochain projection onto `C^G`, and the canonical map
   `inclCohom : H^i(C^G) → H^i(C)^G` induced by `C^G ↪ C` is a bijection in
   every degree `i`.
2. **Coarse Moduli & Morita Invariance for Groupoids**:
   For any groupoid `G` and coefficient type `V`, pullback from the coarse moduli
   space `CoarseModuli G` gives a bijection `(CoarseModuli G → V) ≃ InvSection G V`,
   and any Morita equivalence `F : H → G` induces a bijection
   `InvSection G V ≃ InvSection H V`.
3. **Equivariant Thom Isomorphism & Orientation Sharpness**:
   For any oriented rank-`r` `G`-equivariant Thom pushforward datum `(π_!, τ_*)`
   between `G`-equivariant `Q`-cochain complexes `CX` and `CE`, the restricted
   pushforward `pushInvCohom : H^{r+i}(CE^G) → H^i(CX^G)` is a bijection for all
   `i`. Conversely, there exists a non-trivial `Q`-vector space (e.g. `Q`), and
   for every non-trivial `Q`-vector space `V`, the non-orientable `Z/2Z`-line
   bundle `[R / (Z/2Z)] → [* / (Z/2Z)]` satisfies `H^1_c([R / (Z/2Z)], V) = 0`
   while `H^0_c([* / (Z/2Z)], V) ≃ V ≠ 0`, so no bijection exists.
4. **Sharpness of Rational Coefficients**:
   Over `Z`, for the augmentation complex `intSwapComplex` (`Z[Z/2Z] → Z`),
   `H^1(C)^{Z/2Z} = 0` while `H^1(C^{Z/2Z}) ≃ Z/2Z ≠ 0`, so `inclCohom` fails to
   be injective and no bijection exists without inverting `|G|`.
-/

namespace OMA.S_mo_347375

/-- First-principles injectivity predicate. -/
def IsInjective {α β : Type} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

/-- First-principles bijectivity predicate. -/
def IsBijective {α β : Type} (f : α → β) : Prop :=
  IsInjective f ∧ ∀ y, ∃ x, f x = y

/-- Iterated addition `m • x` in a type with zero and addition. -/
def nsmul {A : Type} (z : A) (add : A → A → A) : Nat → A → A
  | 0, _ => z
  | n + 1, x => add (nsmul z add n x) x

/-- First-principles abelian group structure. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- First-principles `Q`-vector space (uniquely divisible abelian group). -/
structure QVec extends AbGrp where
  divPos : (m : Nat) → 0 < m → carrier → carrier
  nsmul_divPos : ∀ m hm x, nsmul zero add m (divPos m hm x) = x
  divPos_nsmul : ∀ m hm x, divPos m hm (nsmul zero add m x) = x

/-- Finite sum over `Fin n` in an abelian group. -/
def finSum (A : AbGrp) : {n : Nat} → (Fin n → A.carrier) → A.carrier
  | 0, _ => A.zero
  | n + 1, f => A.add (finSum A (fun i => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

/-- Finite group of order `m > 0` on `Fin m`. -/
structure FinGroup (m : Nat) where
  pos : 0 < m
  one : Fin m
  mul : Fin m → Fin m → Fin m
  inv : Fin m → Fin m
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one
  mul_right_inv : ∀ a, mul a (inv a) = one

/-- Additive action of a finite group `G` on an abelian group `A`. -/
structure GroupAction {m : Nat} (G : FinGroup m) (A : AbGrp) where
  act : Fin m → A.carrier → A.carrier
  act_add : ∀ g x y, act g (A.add x y) = A.add (act g x) (act g y)
  act_one : ∀ x, act G.one x = x
  act_mul : ∀ g h x, act (G.mul g h) x = act g (act h x)

/-- Predicate for `G`-invariance of an element. -/
def IsInvariant {m : Nat} (G : FinGroup m) (A : AbGrp)
    (α : GroupAction G A) (x : A.carrier) : Prop :=
  ∀ g, α.act g x = x

/-- Subgroup of `G`-invariant elements `A^G`. -/
def invAbGrp {m : Nat} (G : FinGroup m) (A : AbGrp)
    (α : GroupAction G A) : AbGrp where
  carrier := { x : A.carrier // IsInvariant G A α x }
  zero := ⟨A.zero, fun g => by
    have h0 : α.act g (A.add A.zero A.zero) = A.add (α.act g A.zero) (α.act g A.zero) :=
      α.act_add g A.zero A.zero
    rw [A.zero_add] at h0
    have h1 := congrArg (A.add (A.neg (α.act g A.zero))) h0
    rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at h1
    exact h1.symm⟩
  add x y := ⟨A.add x.1 y.1, fun g => by
    rw [α.act_add, x.2 g, y.2 g]⟩
  neg x := ⟨A.neg x.1, fun g => by
    have h0 : α.act g (A.add (A.neg x.1) x.1) = A.add (α.act g (A.neg x.1)) (α.act g x.1) :=
      α.act_add g (A.neg x.1) x.1
    rw [A.add_left_neg, x.2 g] at h0
    have hz : α.act g A.zero = A.zero := by
      have ha := α.act_add g A.zero A.zero
      rw [A.zero_add] at ha
      have hb := congrArg (A.add (A.neg (α.act g A.zero))) ha
      rw [A.add_left_neg, ← A.add_assoc, A.add_left_neg, A.zero_add] at hb
      exact hb.symm
    rw [hz] at h0
    have h1 := congrArg (fun t => A.add t (A.neg x.1)) h0
    rw [A.zero_add, A.add_assoc, A.add_comm x.1 (A.neg x.1), A.add_left_neg,
        A.add_comm _ A.zero, A.zero_add] at h1
    exact h1.symm⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.1 y.1 z.1)
  zero_add x := Subtype.ext (A.zero_add x.1)
  add_comm x y := Subtype.ext (A.add_comm x.1 y.1)
  add_left_neg x := Subtype.ext (A.add_left_neg x.1)

/-- Reynolds averaging operator `R(x) = (1/|G|) ∑_{g ∈ G} g · x`. -/
def reynolds {m : Nat} (G : FinGroup m) (V : QVec)
    (α : GroupAction G V.toAbGrp) (x : V.carrier) : V.carrier :=
  V.divPos m G.pos (finSum V.toAbGrp (fun g => α.act g x))

/-- Non-negatively graded abelian cochain complex. -/
structure AbCochain where
  obj : Nat → AbGrp
  d : ∀ i, (obj i).carrier → (obj (i + 1)).carrier
  d_add : ∀ i x y, d i ((obj i).add x y) = (obj (i + 1)).add (d i x) (d i y)
  d_comp : ∀ i x, d (i + 1) (d i x) = (obj (i + 2)).zero

/-- Cocycle predicate in degree `i`. -/
def IsCocycle (C : AbCochain) (i : Nat) (x : (C.obj i).carrier) : Prop :=
  C.d i x = (C.obj (i + 1)).zero

/-- Coboundary predicate in degree `i`. -/
def IsCoboundary (C : AbCochain) : (i : Nat) → (C.obj i).carrier → Prop
  | 0, x => x = (C.obj 0).zero
  | i + 1, x => ∃ b : (C.obj i).carrier, C.d i b = x

/-- Subtype of degree-`i` cocycles. -/
def Cocycle (C : AbCochain) (i : Nat) : Type :=
  { x : (C.obj i).carrier // IsCocycle C i x }

/-- Cohomologous relation on degree-`i` cocycles. -/
def CohomRel (C : AbCochain) (i : Nat) (x y : Cocycle C i) : Prop :=
  IsCoboundary C i ((C.obj i).add x.1 ((C.obj i).neg y.1))

/-- Degree-`i` cohomology group `H^i(C)` as a quotient of cocycles by coboundaries. -/
def Cohom (C : AbCochain) (i : Nat) : Type :=
  Quot (CohomRel C i)

/-- Canonical projection from a cocycle to its cohomology class. -/
def cohomMk (C : AbCochain) (i : Nat) (x : Cocycle C i) : Cohom C i :=
  Quot.mk (CohomRel C i) x

/-- `G`-equivariant abelian cochain complex. -/
structure GAbCochain {m : Nat} (G : FinGroup m) extends AbCochain where
  action : ∀ i, GroupAction G (obj i)
  d_equiv : ∀ i g x, d i ((action i).act g x) = (action (i + 1)).act g (d i x)

/-- `G`-equivariant `Q`-cochain complex. -/
structure GQCochain {m : Nat} (G : FinGroup m) where
  obj : Nat → QVec
  d : ∀ i, (obj i).carrier → (obj (i + 1)).carrier
  d_add : ∀ i x y, d i ((obj i).add x y) = (obj (i + 1)).add (d i x) (d i y)
  d_comp : ∀ i x, d (i + 1) (d i x) = (obj (i + 2)).zero
  action : ∀ i, GroupAction G (obj i).toAbGrp
  d_equiv : ∀ i g x, d i ((action i).act g x) = (action (i + 1)).act g (d i x)

/-- Underlying `G`-equivariant abelian cochain complex of a `GQCochain`. -/
def GQCochain.toGAbCochain {m : Nat} {G : FinGroup m} (C : GQCochain G) : GAbCochain G where
  obj i := (C.obj i).toAbGrp
  d := C.d
  d_add := C.d_add
  d_comp := C.d_comp
  action := C.action
  d_equiv := C.d_equiv

/-- Subcomplex of `G`-invariant cochains `C^G` (modeling `C^*_c([X/G])`). -/
def invCochain {m : Nat} {G : FinGroup m} (C : GAbCochain G) : AbCochain where
  obj i := invAbGrp G (C.obj i) (C.action i)
  d i x := ⟨C.d i x.1, fun g => by
    rw [← C.d_equiv i g x.1, x.2 g]⟩
  d_add i x y := Subtype.ext (C.d_add i x.1 y.1)
  d_comp i x := Subtype.ext (C.d_comp i x.1)

/-- Induced `G`-action on cohomology `H^i(C)`. -/
def actCohom {m : Nat} {G : FinGroup m} (C : GAbCochain G) (i : Nat)
    (g : Fin m) : Cohom C.toAbCochain i → Cohom C.toAbCochain i :=
  Quot.lift
    (fun x => cohomMk C.toAbCochain i ⟨(C.action i).act g x.1, by
      change C.d i ((C.action i).act g x.1) = (C.obj (i + 1)).zero
      rw [C.d_equiv i g x.1, x.2]
      have ha := (C.action (i + 1)).act_add g (C.obj (i + 1)).zero (C.obj (i + 1)).zero
      rw [(C.obj (i + 1)).zero_add] at ha
      have hb := congrArg ((C.obj (i + 1)).add ((C.obj (i + 1)).neg
        ((C.action (i + 1)).act g (C.obj (i + 1)).zero))) ha
      rw [(C.obj (i + 1)).add_left_neg, ← (C.obj (i + 1)).add_assoc,
          (C.obj (i + 1)).add_left_neg, (C.obj (i + 1)).zero_add] at hb
      exact hb.symm⟩)
    (fun x y hxy => Quot.sound (by
      have hneg : ∀ z, (C.action i).act g ((C.obj i).neg z) =
          (C.obj i).neg ((C.action i).act g z) := fun z => by
        have h0 := (C.action i).act_add g ((C.obj i).neg z) z
        rw [(C.obj i).add_left_neg] at h0
        have hz : (C.action i).act g (C.obj i).zero = (C.obj i).zero := by
          have ha := (C.action i).act_add g (C.obj i).zero (C.obj i).zero
          rw [(C.obj i).zero_add] at ha
          have hb := congrArg ((C.obj i).add ((C.obj i).neg
            ((C.action i).act g (C.obj i).zero))) ha
          rw [(C.obj i).add_left_neg, ← (C.obj i).add_assoc,
              (C.obj i).add_left_neg, (C.obj i).zero_add] at hb
          exact hb.symm
        rw [hz] at h0
        have h1 := congrArg (fun t => (C.obj i).add t ((C.obj i).neg ((C.action i).act g z))) h0
        rw [(C.obj i).zero_add, (C.obj i).add_assoc,
            (C.obj i).add_comm ((C.action i).act g z), (C.obj i).add_left_neg,
            (C.obj i).add_comm _ (C.obj i).zero, (C.obj i).zero_add] at h1
        exact h1.symm
      have hsub : (C.obj i).add ((C.action i).act g x.1)
          ((C.obj i).neg ((C.action i).act g y.1)) =
          (C.action i).act g ((C.obj i).add x.1 ((C.obj i).neg y.1)) := by
        rw [(C.action i).act_add, hneg]
      cases i with
      | zero =>
        change (C.obj 0).add ((C.action 0).act g x.1)
          ((C.obj 0).neg ((C.action 0).act g y.1)) = (C.obj 0).zero
        rw [hsub, hxy]
        have ha := (C.action 0).act_add g (C.obj 0).zero (C.obj 0).zero
        rw [(C.obj 0).zero_add] at ha
        have hb := congrArg ((C.obj 0).add ((C.obj 0).neg
          ((C.action 0).act g (C.obj 0).zero))) ha
        rw [(C.obj 0).add_left_neg, ← (C.obj 0).add_assoc,
            (C.obj 0).add_left_neg, (C.obj 0).zero_add] at hb
        exact hb.symm
      | succ k =>
        rcases hxy with ⟨b, hb⟩
        exact ⟨(C.action k).act g b, by
          rw [C.d_equiv k g b, hb, ← hsub]⟩))

/-- `G`-invariant cohomology `H^i(C)^G`. -/
def CohomInv {m : Nat} {G : FinGroup m} (C : GAbCochain G) (i : Nat) : Type :=
  { c : Cohom C.toAbCochain i // ∀ g, actCohom C i g c = c }

/-- Canonical map `H^i(C^G) → H^i(C)^G` induced by the inclusion `C^G ↪ C`. -/
def inclCohom {m : Nat} {G : FinGroup m} (C : GAbCochain G) (i : Nat) :
    Cohom (invCochain C) i → CohomInv C i :=
  Quot.lift
    (fun x => ⟨cohomMk C.toAbCochain i ⟨x.1.1, congrArg Subtype.val x.2⟩, fun g => by
      change cohomMk C.toAbCochain i ⟨(C.action i).act g x.1.1, _⟩ =
        cohomMk C.toAbCochain i ⟨x.1.1, _⟩
      exact congrArg (cohomMk C.toAbCochain i) (Subtype.ext (x.1.2 g))⟩)
    (fun x y hxy => Subtype.ext (Quot.sound (by
      cases i with
      | zero =>
        exact congrArg Subtype.val hxy
      | succ k =>
        rcases hxy with ⟨b, hb⟩
        exact ⟨b.1, congrArg Subtype.val hb⟩)))

/-- First-principles groupoid presenting a topological DM stack. -/
structure Groupoid where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x, Hom x x
  comp : ∀ {x y z}, Hom x y → Hom y z → Hom x z
  inv : ∀ {x y}, Hom x y → Hom y x

/-- Orbit equivalence relation on objects of a groupoid. -/
def SameOrbit (G : Groupoid) (x y : G.Obj) : Prop :=
  Nonempty (G.Hom x y)

/-- Coarse moduli space `|G| = G.Obj / ~` of a groupoid. -/
def CoarseModuli (G : Groupoid) : Type :=
  Quot (SameOrbit G)

/-- `G`-invariant sections on `G.Obj` with values in `V`. -/
def InvSection (G : Groupoid) (V : Type) : Type :=
  { f : G.Obj → V // ∀ {x y}, G.Hom x y → f x = f y }

/-- Pullback of functions from the coarse moduli space `|G|` to `G`-invariant sections. -/
def coarsePullback (G : Groupoid) (V : Type) (φ : CoarseModuli G → V) : InvSection G V :=
  ⟨fun x => φ (Quot.mk (SameOrbit G) x), fun h => congrArg φ (Quot.sound ⟨h⟩)⟩

/-- Groupoid functor `F : H → G`. -/
structure GroupoidFunctor (H G : Groupoid) where
  onObj : H.Obj → G.Obj
  onHom : ∀ {x y}, H.Hom x y → G.Hom (onObj x) (onObj y)

/-- Morita (weak) equivalence of groupoids with local chart lifts. -/
structure MoritaEquiv (H G : Groupoid) extends GroupoidFunctor H G where
  essSurj : (x : G.Obj) → Σ y : H.Obj, G.Hom (onObj y) x
  full : ∀ {x y}, G.Hom (onObj x) (onObj y) → H.Hom x y

/-- Pullback of invariant sections along a groupoid functor. -/
def pullbackInvSection {H G : Groupoid} (F : GroupoidFunctor H G) (V : Type)
    (f : InvSection G V) : InvSection H V :=
  ⟨fun y => f.1 (F.onObj y), fun h => f.2 (F.onHom h)⟩

/-- Oriented rank-`r` `G`-equivariant Thom pushforward datum `(π_!, τ_*)`,
including fiber Stokes vanishing `π_!(d_{r-1} b) = 0` for `r > 0`. -/
structure ThomData {m : Nat} (G : FinGroup m) (r : Nat) (CX CE : GQCochain G) where
  push : ∀ i, (CE.obj (r + i)).carrier → (CX.obj i).carrier
  push_add : ∀ i x y,
    push i ((CE.obj (r + i)).add x y) = (CX.obj i).add (push i x) (push i y)
  push_d : ∀ i x, push (i + 1) (CE.d (r + i) x) = CX.d i (push i x)
  push_equiv : ∀ i g x,
    push i ((CE.action (r + i)).act g x) = (CX.action i).act g (push i x)
  push_prev_d : ∀ r' (h : r = r' + 1) (b : (CE.obj r').carrier),
    push 0 (h ▸ CE.d r' b) = (CX.obj 0).zero
  thom : ∀ i, (CX.obj i).carrier → (CE.obj (r + i)).carrier
  thom_add : ∀ i x y,
    thom i ((CX.obj i).add x y) = (CE.obj (r + i)).add (thom i x) (thom i y)
  thom_d : ∀ i x, thom (i + 1) (CX.d i x) = CE.d (r + i) (thom i x)
  thom_equiv : ∀ i g x,
    thom i ((CX.action i).act g x) = (CE.action (r + i)).act g (thom i x)
  push_thom_cohom : ∀ i (x : Cocycle CX.toGAbCochain.toAbCochain i),
    IsCoboundary CX.toGAbCochain.toAbCochain i
      ((CX.obj i).add (push i (thom i x.1)) ((CX.obj i).neg x.1))
  thom_push_cohom : ∀ i (x : Cocycle CE.toGAbCochain.toAbCochain (r + i)),
    IsCoboundary CE.toGAbCochain.toAbCochain (r + i)
      ((CE.obj (r + i)).add (thom i (push i x.1)) ((CE.obj (r + i)).neg x.1))

/-- Stacky pushforward map `π_! : H^{r+i}(CE^G) → H^i(CX^G)` induced by `ThomData`. -/
def pushInvCohom {m : Nat} {G : FinGroup m} {r : Nat} {CX CE : GQCochain G}
    (T : ThomData G r CX CE) (i : Nat) :
    Cohom (invCochain CE.toGAbCochain) (r + i) →
    Cohom (invCochain CX.toGAbCochain) i :=
  Quot.lift
    (fun x => cohomMk (invCochain CX.toGAbCochain) i
      ⟨⟨T.push i x.1.1, fun g => by
         let x0 : (CE.obj (r + i)).carrier := x.1.1
         change (CX.action i).act g (T.push i x0) = T.push i x0
         have hxg : (CE.action (r + i)).act g x0 = x0 := x.1.2 g
         rw [← T.push_equiv i g x0, hxg]⟩,
       Subtype.ext (by
         let x0 : (CE.obj (r + i)).carrier := x.1.1
         change CX.d i (T.push i x0) = (CX.obj (i + 1)).zero
         rw [← T.push_d i x0]
         have hx : CE.d (r + i) x0 = (CE.obj (r + (i + 1))).zero := congrArg Subtype.val x.2
         rw [hx]
         have h0 := T.push_add (i + 1) (CE.obj (r + (i + 1))).zero (CE.obj (r + (i + 1))).zero
         rw [(CE.obj (r + (i + 1))).zero_add] at h0
         have h1 := congrArg ((CX.obj (i + 1)).add
           ((CX.obj (i + 1)).neg (T.push (i + 1) (CE.obj (r + (i + 1))).zero))) h0
         rw [(CX.obj (i + 1)).add_left_neg, ← (CX.obj (i + 1)).add_assoc,
             (CX.obj (i + 1)).add_left_neg, (CX.obj (i + 1)).zero_add] at h1
         exact h1.symm)⟩)
    (fun x y hxy => Quot.sound (by
      let x0 : (CE.obj (r + i)).carrier := x.1.1
      let y0 : (CE.obj (r + i)).carrier := y.1.1
      have hneg : ∀ z, T.push i ((CE.obj (r + i)).neg z) =
          (CX.obj i).neg (T.push i z) := fun z => by
        have h0 := T.push_add i ((CE.obj (r + i)).neg z) z
        rw [(CE.obj (r + i)).add_left_neg] at h0
        have hz : T.push i (CE.obj (r + i)).zero = (CX.obj i).zero := by
          have ha := T.push_add i (CE.obj (r + i)).zero (CE.obj (r + i)).zero
          rw [(CE.obj (r + i)).zero_add] at ha
          have hb := congrArg ((CX.obj i).add ((CX.obj i).neg
            (T.push i (CE.obj (r + i)).zero))) ha
          rw [(CX.obj i).add_left_neg, ← (CX.obj i).add_assoc,
              (CX.obj i).add_left_neg, (CX.obj i).zero_add] at hb
          exact hb.symm
        rw [hz] at h0
        have h1 := congrArg (fun t => (CX.obj i).add t ((CX.obj i).neg (T.push i z))) h0
        rw [(CX.obj i).zero_add, (CX.obj i).add_assoc,
            (CX.obj i).add_comm (T.push i z), (CX.obj i).add_left_neg,
            (CX.obj i).add_comm _ (CX.obj i).zero, (CX.obj i).zero_add] at h1
        exact h1.symm
      cases i with
      | zero =>
        cases r with
        | zero =>
          have hxy0 : x0 = y0 := by
            have h0 : (CE.obj 0).add x0 ((CE.obj 0).neg y0) = (CE.obj 0).zero :=
              congrArg Subtype.val hxy
            have h1 := congrArg (fun t => (CE.obj 0).add t y0) h0
            rw [(CE.obj 0).add_assoc, (CE.obj 0).add_left_neg,
                (CE.obj 0).add_comm x0 (CE.obj 0).zero, (CE.obj 0).zero_add,
                (CE.obj 0).zero_add] at h1
            exact h1
          exact Subtype.ext (by
            change (CX.obj 0).add (T.push 0 x0) ((CX.obj 0).neg (T.push 0 y0)) = (CX.obj 0).zero
            rw [hxy0, (CX.obj 0).add_comm, (CX.obj 0).add_left_neg])
        | succ r' =>
          exact Subtype.ext (by
            change (CX.obj 0).add (T.push 0 x0) ((CX.obj 0).neg (T.push 0 y0)) = (CX.obj 0).zero
            have hsub : (CX.obj 0).add (T.push 0 x0) ((CX.obj 0).neg (T.push 0 y0)) =
                T.push 0 ((CE.obj (r' + 1)).add x0 ((CE.obj (r' + 1)).neg y0)) := by
              rw [T.push_add 0 x0 ((CE.obj (r' + 1)).neg y0), hneg y0]
            rw [hsub]
            rcases hxy with ⟨b, hb⟩
            let b0 : (CE.obj r').carrier := b.1
            have hb' : CE.d r' b0 = (CE.obj (r' + 1)).add x0 ((CE.obj (r' + 1)).neg y0) :=
              congrArg Subtype.val hb
            rw [← hb']
            exact T.push_prev_d r' rfl b0)
      | succ k =>
        rcases hxy with ⟨b, hb⟩
        let b0 : (CE.obj (r + k)).carrier := b.1
        exact ⟨⟨T.push k b0, fun g => by
          change (CX.action k).act g (T.push k b0) = T.push k b0
          have hbg : (CE.action (r + k)).act g b0 = b0 := b.2 g
          rw [← T.push_equiv k g b0, hbg]⟩, Subtype.ext (by
          change CX.d k (T.push k b0) =
            (CX.obj (k + 1)).add (T.push (k + 1) x0) ((CX.obj (k + 1)).neg (T.push (k + 1) y0))
          rw [← T.push_d k b0]
          have hb' : CE.d (r + k) b0 =
              (CE.obj (r + (k + 1))).add x0 ((CE.obj (r + (k + 1))).neg y0) :=
            congrArg Subtype.val hb
          rw [hb', T.push_add (k + 1) x0 ((CE.obj (r + (k + 1))).neg y0), hneg y0])⟩))

/-- The cyclic group `Z/2Z` on `Fin 2`. -/
def z2Group : FinGroup 2 where
  pos := by omega
  one := ⟨0, by omega⟩
  mul a b := ⟨(a.1 + b.1) % 2, Nat.mod_lt _ (by omega)⟩
  inv a := a
  mul_assoc a b c := by
    apply Fin.ext
    change ((a.1 + b.1) % 2 + c.1) % 2 = (a.1 + (b.1 + c.1) % 2) % 2
    omega
  one_mul a := by
    apply Fin.ext
    change (0 + a.1) % 2 = a.1
    omega
  mul_one a := by
    apply Fin.ext
    change (a.1 + 0) % 2 = a.1
    omega
  mul_left_inv a := by
    apply Fin.ext
    change (a.1 + a.1) % 2 = 0
    omega
  mul_right_inv a := by
    apply Fin.ext
    change (a.1 + a.1) % 2 = 0
    omega

/-- The trivial zero `Q`-vector space on `Unit`. -/
def zeroQVec : QVec where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  add_left_neg _ := rfl
  divPos _ _ _ := ()
  nsmul_divPos _ _ _ := rfl
  divPos_nsmul _ _ _ := rfl

/-- Trivial `Z/2Z`-action on any abelian group. -/
def trivialZ2Action (A : AbGrp) : GroupAction z2Group A where
  act _ x := x
  act_add _ _ _ := rfl
  act_one _ := rfl
  act_mul _ _ _ := rfl

/-- Sign `Z/2Z`-action (`0 ↦ +x`, `1 ↦ -x`) on any abelian group. -/
def signZ2Action (A : AbGrp) : GroupAction z2Group A where
  act g x := if g.1 = 0 then x else A.neg x
  act_add g x y := by
    cases Decidable.em (g.1 = 0) with
    | inl h => simp [h]
    | inr h =>
      simp [h]
      have h1 : A.add (A.add (A.neg x) (A.neg y)) (A.add x y) = A.zero := by
        rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
            A.add_assoc x (A.neg y) y, A.add_left_neg, A.add_comm x A.zero,
            A.zero_add, A.add_left_neg]
      have h2 := congrArg (fun t => A.add t (A.neg (A.add x y))) h1
      rw [A.zero_add, A.add_assoc, A.add_comm (A.add x y), A.add_left_neg,
          A.add_comm _ A.zero, A.zero_add] at h2
      exact h2.symm
  act_one x := rfl
  act_mul g h x := by
    rcases g with ⟨gv, hgv⟩
    rcases h with ⟨hv, hhv⟩
    have hnn : A.neg (A.neg x) = x := by
      have h0 := A.add_left_neg (A.neg x)
      have h1 := congrArg (fun t => A.add t x) h0
      rw [A.zero_add, A.add_assoc, A.add_left_neg, A.add_comm _ A.zero, A.zero_add] at h1
      exact h1
    cases gv with
    | zero =>
      cases hv with
      | zero => rfl
      | succ hv' =>
        have hv1 : hv' = 0 := by omega
        subst hv1
        rfl
    | succ gv' =>
      have gv1 : gv' = 0 := by omega
      subst gv1
      cases hv with
      | zero => rfl
      | succ hv' =>
        have hv1 : hv' = 0 := by omega
        subst hv1
        simp [z2Group]
        exact hnn.symm

/-- Compactly supported cochain model of `[* / (Z/2Z)]` with coefficients in `V`. -/
def pointComplex (V : QVec) : GQCochain z2Group where
  obj
    | 0 => V
    | _ + 1 => zeroQVec
  d _ _ := ()
  d_add _ _ _ := rfl
  d_comp _ _ := rfl
  action
    | 0 => trivialZ2Action V.toAbGrp
    | _ + 1 => trivialZ2Action zeroQVec.toAbGrp
  d_equiv _ _ _ := rfl

/-- Compactly supported cochain model of the non-orientable line bundle
`[R / (Z/2Z)]` with `Z/2Z` acting by orientation reversal (`-1`) on `H^1_c(R; V)`. -/
def unorientedLineComplex (V : QVec) : GQCochain z2Group where
  obj
    | 0 => zeroQVec
    | 1 => V
    | _ + 2 => zeroQVec
  d
    | 0, _ => V.zero
    | _ + 1, _ => ()
  d_add
    | 0, _, _ => (V.zero_add V.zero).symm
    | _ + 1, _, _ => rfl
  d_comp _ _ := rfl
  action
    | 0 => trivialZ2Action zeroQVec.toAbGrp
    | 1 => signZ2Action V.toAbGrp
    | _ + 2 => trivialZ2Action zeroQVec.toAbGrp
  d_equiv
    | 0, g, _ => by
      change V.zero = if g.1 = 0 then V.zero else V.neg V.zero
      cases Decidable.em (g.1 = 0) with
      | inl h => simp [h]
      | inr h =>
        simp [h]
        have h0 := V.add_left_neg V.zero
        rw [V.add_comm, V.zero_add] at h0
        exact h0.symm
    | _ + 1, _, _ => rfl

/-- Abelian group `(Z, +, 0)`. -/
def intAbGrp : AbGrp where
  carrier := Int
  zero := 0
  add := (· + ·)
  neg := (- ·)
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- Abelian group `(Z × Z, +, 0)`. -/
def int2AbGrp : AbGrp where
  carrier := Int × Int
  zero := (0, 0)
  add a b := (a.1 + b.1, a.2 + b.2)
  neg a := (-a.1, -a.2)
  add_assoc a b c := Prod.ext (Int.add_assoc a.1 b.1 c.1) (Int.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (Int.zero_add a.1) (Int.zero_add a.2)
  add_comm a b := Prod.ext (Int.add_comm a.1 b.1) (Int.add_comm a.2 b.2)
  add_left_neg a := Prod.ext (Int.add_left_neg a.1) (Int.add_left_neg a.2)

/-- Swap action of `Z/2Z` on `Z × Z`. -/
def swapZ2Action : GroupAction z2Group int2AbGrp where
  act g a := if g.1 = 0 then a else (a.2, a.1)
  act_add g a b := by
    cases Decidable.em (g.1 = 0) with
    | inl h => simp [h]
    | inr h => simp [h]; rfl
  act_one _ := rfl
  act_mul g h a := by
    rcases g with ⟨gv, hgv⟩
    rcases h with ⟨hv, hhv⟩
    cases gv with
    | zero =>
      cases hv with
      | zero => rfl
      | succ hv' =>
        have hv1 : hv' = 0 := by omega
        subst hv1
        rfl
    | succ gv' =>
      have gv1 : gv' = 0 := by omega
      subst gv1
      cases hv with
      | zero => rfl
      | succ hv' =>
        have hv1 : hv' = 0 := by omega
        subst hv1
        rcases a with ⟨a1, a2⟩
        simp [z2Group]
        rfl

/-- Integral `Z/2Z`-cochain complex `Z[Z/2Z] → Z` with `d(a, b) = a + b`,
demonstrating failure of `H^1(C^G) ≃ H^1(C)^G` over `Z`. -/
def intSwapComplex : GAbCochain z2Group where
  obj
    | 0 => int2AbGrp
    | 1 => intAbGrp
    | _ + 2 => zeroQVec.toAbGrp
  d
    | 0, a => a.1 + a.2
    | _ + 1, _ => ()
  d_add
    | 0, a, b => by
      change (a.1 + b.1) + (a.2 + b.2) = (a.1 + a.2) + (b.1 + b.2)
      omega
    | _ + 1, _, _ => rfl
  d_comp _ _ := rfl
  action
    | 0 => swapZ2Action
    | 1 => trivialZ2Action intAbGrp
    | _ + 2 => trivialZ2Action zeroQVec.toAbGrp
  d_equiv
    | 0, g, a => by
      rcases g with ⟨gv, hgv⟩
      cases gv with
      | zero => rfl
      | succ gv' =>
        have h0 : gv' = 0 := by omega
        subst h0
        exact Int.add_comm a.2 a.1
    | _ + 1, _, _ => rfl

/--
Main theorem for mo-347375 (Compactly supported cohomology of topological DM stacks):
1. **Global Quotient Invariance over `Q`**: For every finite group `G` and
   `G`-equivariant `Q`-cochain complex `C`, the Reynolds operator `reynolds` is
   an idempotent `G`-invariant cochain projection onto `C^G`, and `inclCohom`
   is a bijection `H^i(C^G) ≃ H^i(C)^G` in every degree `i`.
2. **Coarse Moduli & Morita Invariance**: For every groupoid `G` and target `V`,
   `coarsePullback G V : (CoarseModuli G → V) → InvSection G V` is a bijection,
   and for every Morita equivalence `F : H → G`, `pullbackInvSection F V` is a
   bijection `InvSection G V → InvSection H V`.
3. **Equivariant Thom Isomorphism & Orientation Sharpness**: For every oriented
   rank-`r` Thom pushforward datum `T : ThomData G r CX CE`, `pushInvCohom T i`
   is a bijection `H^{r+i}(CE^G) → H^i(CX^G)` for all `i`. Moreover, there exists
   a non-trivial `Q`-vector space, and for every non-trivial `Q`-vector space `V`,
   there is no bijection between `H^1(unorientedLineComplex V)^G` and
   `H^0(pointComplex V)^G`.
4. **Sharpness of Rational Coefficients**: Over `Z`, `inclCohom intSwapComplex 1`
   is not injective, and no bijection exists between
   `H^1(intSwapComplex^{Z/2Z})` and `H^1(intSwapComplex)^{Z/2Z}`.
-/
theorem main :
    (∀ {m : Nat} (G : FinGroup m) (C : GQCochain G),
      (∀ i x, IsInvariant G (C.obj i).toAbGrp (C.action i)
        (reynolds G (C.obj i) (C.action i) x)) ∧
      (∀ i x, IsInvariant G (C.obj i).toAbGrp (C.action i) x →
        reynolds G (C.obj i) (C.action i) x = x) ∧
      (∀ i x, reynolds G (C.obj i) (C.action i) (reynolds G (C.obj i) (C.action i) x) =
        reynolds G (C.obj i) (C.action i) x) ∧
      (∀ i x, C.d i (reynolds G (C.obj i) (C.action i) x) =
        reynolds G (C.obj (i + 1)) (C.action (i + 1)) (C.d i x)) ∧
      (∀ i, IsBijective (inclCohom C.toGAbCochain i))) ∧
    (∀ (G : Groupoid) (V : Type), IsBijective (coarsePullback G V)) ∧
    (∀ {H G : Groupoid} (F : MoritaEquiv H G) (V : Type),
      IsBijective (pullbackInvSection F.toGroupoidFunctor V)) ∧
    (∀ {m : Nat} (G : FinGroup m) (r : Nat) (CX CE : GQCochain G)
      (T : ThomData G r CX CE) (i : Nat),
      IsBijective (pushInvCohom T i)) ∧
    (∃ V : QVec, ∃ x : V.carrier, x ≠ V.zero) ∧
    (∀ V : QVec, (∃ x : V.carrier, x ≠ V.zero) →
      ¬ ∃ f : Cohom (invCochain (unorientedLineComplex V).toGAbCochain) 1 →
              Cohom (invCochain (pointComplex V).toGAbCochain) 0,
        IsBijective f) ∧
    (¬ IsInjective (inclCohom intSwapComplex 1)) ∧
    (¬ ∃ f : Cohom (invCochain intSwapComplex) 1 → CohomInv intSwapComplex 1,
      IsBijective f) := by
  sorry

end OMA.S_mo_347375
