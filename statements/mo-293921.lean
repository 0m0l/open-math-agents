import Mathlib.Init

/-!
# Picard Group of Quasi-Projective Varieties over a Finite Field (`mo-293921`)

## Problem Statement (MathOverflow 293921)
Let $X$ be a smooth open subvariety of a projective, not necessarily smooth, variety $X'$
defined over a finite field $k = \mathbb{F}_q$. The question asks:
1. Is the localization sequence for Chow groups of codimension 1 (Weil divisor class groups)
   still available when some of the varieties involved are not smooth?
2. For a projective, not necessarily smooth variety $P$ over a finite field, is $\mathrm{CH}^1(P)$
   (the Weil divisor class group $\mathrm{Cl}(P) = \mathrm{CH}_{\dim P - 1}(P)$) finitely generated?
3. Consequently, is $\mathrm{Pic}(X)$ finitely generated for every smooth quasi-projective
   variety $X$ over a finite field?

## Answer & First-Principles Formalization
The answer to all three questions is **YES** (when Chow groups are indexed by dimension, i.e.,
Weil divisor class groups $\mathrm{Cl}(X') = \mathrm{CH}_{d-1}(X')$, which agree with
$\mathrm{Pic}(X)$ on the smooth locus $X$). We formalize from first principles (using only
`import Mathlib.Init`):
1. **Exact Localization Sequence for Arbitrary (Possibly Singular) Varieties**:
   For any integral divisor system `D` (prime divisors `D.Prime`, rational function group
   `D.RatFun`, and principal divisor homomorphism `D.divRat`) and any open subvariety
   `inOpen : D.Prime → Bool`, the Weil divisor class group localization sequence
   `FreeAb(P_Z) → Cl(X') → Cl(X) → 0` is exact without any smoothness hypothesis, and finite
   generation of `Cl(X')` descends to `Cl(X)`.
2. **Noetherianity, Extension, Quotient & Alteration Descent for Finite Generation**:
   - Quotients of finitely generated abelian groups are finitely generated;
   - Subgroups of finitely generated abelian groups are finitely generated (Noetherianity);
   - Extensions `0 → K → E → Q → 0` of finitely generated abelian groups are finitely generated;
   - **Alteration Descent**: If `fPull : A → B` and `fPush : B → A` satisfy
     `fPush (fPull a) = d · a` (`d ≥ 1`), `B` is finitely generated, and the `d`-torsion subgroup
     `A[d]` is finitely generated, then `A` is finitely generated.
   - **Master Quasi-Projective Theorem**: Combining the smooth projective extension
     `0 → Pic^0(X~) → Pic(X~) → NS(X~) → 0`, alteration descent `X~ → X'`, and open localization
     `Cl(X') ↠ Cl(X) = Pic(X)`, both `Cl(X')` and `Pic(X)` are finitely generated.
3. **Concrete Singular Projective Curves over `F_p` (Cuspidal & Nodal Cubics)**:
   - For any prime `p ≥ 2`, the cuspidal cubic `y^2 z = x^3 ⊂ P^2(F_p)` is singular at
     `[0 : 0 : 1]`, admits the explicit normalization `[s : t] ↦ [s^2 t : s^3 : t^3]`, and its
     Picard group `Z × (F_p, +)` is finitely generated.
   - For any odd prime `p ≥ 3`, the split nodal cubic `y^2 z = x^3 + x^2 z ⊂ P^2(F_p)` is
     singular at `[0 : 0 : 1]`, admits the explicit normalization
     `[s : t] ↦ [s^2 t - t^3 : s^3 - s t^2 : t^3]` identifying `[1 : 1]` and `[-1 : 1]` to the
     node, and its Picard group `Z × F_p^×` is finitely generated.
4. **Necessity of the Finite Field Hypothesis**:
   Over `Q`, `(Q, +)` (which occurs as `Pic^0` of the cuspidal cubic over `Q`) is NOT finitely
   generated, showing that finiteness of the ground field is genuinely essential.
-/

namespace OMA.S_mo_293921

/-! ## Section 1: Abelian Groups, Homomorphisms, and Finite Generation -/

/-- A first-principles abelian group. -/
structure AbGrp : Type 1 where
  Carrier : Type 0
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_left_neg : ∀ x, add (neg x) x = zero

/-- A homomorphism between abelian groups. -/
structure AbHom (A B : AbGrp) : Type 0 where
  toFun : A.Carrier → B.Carrier
  map_add : ∀ x y, toFun (A.add x y) = B.add (toFun x) (toFun y)

/-- A subgroup of an abelian group. -/
structure AbSubgroup (A : AbGrp) : Type 0 where
  mem : A.Carrier → Prop
  zero_mem : mem A.zero
  add_mem : ∀ {x y}, mem x → mem y → mem (A.add x y)
  neg_mem : ∀ {x}, mem x → mem (A.neg x)

/-- Natural-number scalar multiplication in an abelian group. -/
def nsmul (A : AbGrp) : Nat → A.Carrier → A.Carrier
  | 0, _ => A.zero
  | n + 1, x => A.add (nsmul A n x) x

/-- Integer scalar multiplication in an abelian group. -/
def zsmul (A : AbGrp) : Int → A.Carrier → A.Carrier
  | Int.ofNat n, x => nsmul A n x
  | Int.negSucc n, x => A.neg (nsmul A (n + 1) x)

/-- `Z`-linear combination of a list of generators in an abelian group. -/
def linComb (A : AbGrp) : List A.Carrier → List Int → A.Carrier
  | [], _ => A.zero
  | _, [] => A.zero
  | g :: gs, c :: cs => A.add (zsmul A c g) (linComb A gs cs)

/-- An abelian group is finitely generated iff every element is a `Z`-linear combination
of some fixed finite list of generators. -/
def IsFinitelyGenerated (A : AbGrp) : Prop :=
  ∃ gens : List A.Carrier, ∀ x : A.Carrier, ∃ coeffs : List Int, x = linComb A gens coeffs

/-- A short exact sequence `0 → K → E → Q → 0` of abelian groups. -/
def IsShortExact {K E Q : AbGrp} (i : AbHom K E) (p : AbHom E Q) : Prop :=
  (∀ x y, i.toFun x = i.toFun y → x = y) ∧
  (∀ q, ∃ e, p.toFun e = q) ∧
  (∀ e, p.toFun e = Q.zero ↔ ∃ k, i.toFun k = e)

/-- The underlying abelian group of a subgroup. -/
def AbSubgroup.toAbGrp {A : AbGrp} (S : AbSubgroup A) : AbGrp where
  Carrier := { x : A.Carrier // S.mem x }
  zero := ⟨A.zero, S.zero_mem⟩
  add x y := ⟨A.add x.val y.val, S.add_mem x.property y.property⟩
  neg x := ⟨A.neg x.val, S.neg_mem x.property⟩
  add_assoc x y z := Subtype.ext (A.add_assoc x.val y.val z.val)
  zero_add x := Subtype.ext (A.zero_add x.val)
  add_comm x y := Subtype.ext (A.add_comm x.val y.val)
  add_left_neg x := Subtype.ext (A.add_left_neg x.val)

/-- Direct product of two abelian groups. -/
def prodAbGrp (A B : AbGrp) : AbGrp where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)
  add_left_neg x := Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)

/-- The additive group `(Z, +)`. -/
def intAbGrp : AbGrp where
  Carrier := Int
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  add_left_neg := Int.add_left_neg

/-- The additive group `(Q, +)`. -/
def ratAddGrp : AbGrp where
  Carrier := Rat
  zero := 0
  add := Rat.add
  neg := Rat.neg
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_comm := Rat.add_comm
  add_left_neg := Rat.neg_add_cancel

/-! ## Section 2: Weil Divisor Systems & Class Groups of Arbitrary Varieties -/

/-- Finitely supported formal `Z`-linear combinations of prime divisors `P`. -/
structure FreeAb (P : Type 0) : Type 0 where
  coeff : P → Int
  supp : List P
  vanish : ∀ p : P, p ∉ supp → coeff p = 0

/-- A first-principles Weil divisor system on an integral (possibly singular) variety:
codimension-1 prime divisors `Prime`, nonzero rational functions `RatFun`, and the principal
divisor homomorphism `divRat : RatFun → FreeAb Prime`. -/
structure DivisorSystem : Type 1 where
  Prime : Type 0
  RatFun : Type 0
  funOne : RatFun
  funMul : RatFun → RatFun → RatFun
  funInv : RatFun → RatFun
  divRat : RatFun → FreeAb Prime
  divRat_one : ∀ p, (divRat funOne).coeff p = 0
  divRat_mul : ∀ f g p, (divRat (funMul f g)).coeff p = (divRat f).coeff p + (divRat g).coeff p
  divRat_inv : ∀ f p, (divRat (funInv f)).coeff p = -(divRat f).coeff p

/-- Linear equivalence of Weil divisors: `d1 ~ d2` iff `d1 - d2 = div(f)` for some rational
function `f`. -/
def LinearlyEquiv (D : DivisorSystem) (d1 d2 : FreeAb D.Prime) : Prop :=
  ∃ f : D.RatFun, ∀ p : D.Prime, d1.coeff p - d2.coeff p = (D.divRat f).coeff p

/-- The Weil divisor class group `Cl(X') = Div(X') / Prin(X')`. -/
def ClassGrp (D : DivisorSystem) : Type 0 :=
  Quot (LinearlyEquiv D)

/-- Restriction of a divisor system `D` on `X'` to an open subvariety `X = X' \ Z` specified
by the predicate `inOpen : D.Prime → Bool` of prime divisors meeting `X`. -/
def restrictOpen (D : DivisorSystem) (inOpen : D.Prime → Bool) : DivisorSystem where
  Prime := { p : D.Prime // inOpen p = true }
  RatFun := D.RatFun
  funOne := D.funOne
  funMul := D.funMul
  funInv := D.funInv
  divRat f :=
    { coeff := fun p => (D.divRat f).coeff p.val
      supp := (D.divRat f).supp.filterMap (fun p => if h : inOpen p = true then some ⟨p, h⟩ else none)
      vanish := fun p hp => by
        apply (D.divRat f).vanish p.val
        intro hmem
        apply hp
        exact List.mem_filterMap.mpr ⟨p.val, hmem, by simp [p.property]⟩ }
  divRat_one p := D.divRat_one p.val
  divRat_mul f g p := D.divRat_mul f g p.val
  divRat_inv f p := D.divRat_inv f p.val

/-- Pushforward of a divisor supported on the closed complement `Z` (`inOpen p = false`) into
`Div(X')`. -/
def pushClosed (D : DivisorSystem) (inOpen : D.Prime → Bool)
    (z : FreeAb { p : D.Prime // inOpen p = false }) : FreeAb D.Prime where
  coeff p := if h : inOpen p = false then z.coeff ⟨p, h⟩ else 0
  supp := z.supp.map Subtype.val
  vanish p hp := by
    by_cases h : inOpen p = false
    · rw [dif_pos h]
      apply z.vanish ⟨p, h⟩
      intro hmem
      exact hp (List.mem_map.mpr ⟨⟨p, h⟩, hmem, rfl⟩)
    · rw [dif_neg h]

/-- Restriction of a divisor on `X'` to the open subvariety `X`. -/
def pullOpen (D : DivisorSystem) (inOpen : D.Prime → Bool)
    (d : FreeAb D.Prime) : FreeAb { p : D.Prime // inOpen p = true } where
  coeff p := d.coeff p.val
  supp := d.supp.filterMap (fun p => if h : inOpen p = true then some ⟨p, h⟩ else none)
  vanish p hp := by
    apply d.vanish p.val
    intro hmem
    apply hp
    exact List.mem_filterMap.mpr ⟨p.val, hmem, by simp [p.property]⟩

/-! ## Section 3: Concrete Singular Projective Curves over `F_p` -/

/-- Primality of a natural number `p`. -/
def IsPrimeNat (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-- Additive group `(F_p, +)` on `Fin p`. -/
def fpAddGrp (p : Nat) (hp : 0 < p) : AbGrp where
  Carrier := Fin p
  zero := ⟨0, hp⟩
  add a b := ⟨(a.val + b.val) % p, Nat.mod_lt _ hp⟩
  neg a := ⟨(p - a.val) % p, Nat.mod_lt _ hp⟩
  add_assoc a b c := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add a := by
    apply Fin.ext
    dsimp only
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_comm a b := by
    apply Fin.ext
    dsimp only
    rw [Nat.add_comm]
  add_left_neg a := by
    apply Fin.ext
    dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- Homogeneous equation of the cuspidal cubic `y^2 z = x^3` in `P^2(F_p)`. -/
def onCuspidal (p : Nat) (x y z : Fin p) : Prop :=
  (y.val * y.val * z.val) % p = (x.val * x.val * x.val) % p

/-- Exact Jacobian gradient `(-3 x^2, 2 y z, y^2)` of `y^2 z - x^3` modulo `p`. -/
def cuspidalGradZero (p : Nat) (x y z : Fin p) : Prop :=
  (3 * x.val * x.val) % p = 0 ∧ (2 * y.val * z.val) % p = 0 ∧ (y.val * y.val) % p = 0

/-- Normalization morphism `P^1(F_p) → C_cusp`, `[s : t] ↦ [s^2 t : s^3 : t^3]`. -/
def normCusp (p : Nat) (hp : 0 < p) (s t : Fin p) : Fin p × Fin p × Fin p :=
  (⟨(s.val * s.val * t.val) % p, Nat.mod_lt _ hp⟩,
   ⟨(s.val * s.val * s.val) % p, Nat.mod_lt _ hp⟩,
   ⟨(t.val * t.val * t.val) % p, Nat.mod_lt _ hp⟩)

/-- Homogeneous equation of the split nodal cubic `y^2 z = x^3 + x^2 z` in `P^2(F_p)`. -/
def onNodal (p : Nat) (x y z : Fin p) : Prop :=
  (y.val * y.val * z.val) % p = (x.val * x.val * x.val + x.val * x.val * z.val) % p

/-- Exact Jacobian gradient `(-3 x^2 - 2 x z, 2 y z, y^2 - x^2)` of `y^2 z - x^3 - x^2 z`
modulo `p`. -/
def nodalGradZero (p : Nat) (x y z : Fin p) : Prop :=
  (3 * x.val * x.val + 2 * x.val * z.val) % p = 0 ∧
  (2 * y.val * z.val) % p = 0 ∧
  (y.val * y.val) % p = (x.val * x.val) % p

/-- Normalization morphism `P^1(F_p) → C_node`,
`[s : t] ↦ [(s^2 - t^2) t : s (s^2 - t^2) : t^3]` (represented modulo `p` via `Int`). -/
def normNode (p : Nat) (hp : 0 < p) (s t : Fin p) : Fin p × Fin p × Fin p :=
  let s2 := (s.val * s.val) % p
  let t2 := (t.val * t.val) % p
  let diff := (s2 + p - t2) % p
  (⟨(diff * t.val) % p, Nat.mod_lt _ hp⟩,
   ⟨(s.val * diff) % p, Nat.mod_lt _ hp⟩,
   ⟨(t.val * t.val * t.val) % p, Nat.mod_lt _ hp⟩)

/-! ## Section 4: Main Theorem (`mo-293921`) -/

/--
**Main Theorem (`mo-293921`, Picard Group of Quasi-Projective Varieties over a Finite Field)**:
1. **Exact Localization Sequence (Singular Varieties Included)**: For every `DivisorSystem` `D`
   and every open subvariety `inOpen : D.Prime → Bool`, the Weil divisor class groups `Cl(X')`
   and `Cl(X)` carry canonical `AbGrp` structures, the open restriction `j* : Cl(X') → Cl(X)`
   is a surjective group homomorphism whose kernel equals the image of `pushClosed`, and finite
   generation of `Cl(X')` implies finite generation of `Cl(X)`.
2. **Algebraic Finite-Generation Engine (Quotients, Noetherianity, Extensions, Alteration Descent)**:
   - `(2a)` Quotients of finitely generated abelian groups are finitely generated;
   - `(2b)` Subgroups of finitely generated abelian groups are finitely generated;
   - `(2c)` Extensions `0 → K → E → Q → 0` of finitely generated abelian groups are finitely generated;
   - `(2d)` Alteration descent: if `fPull : A → B`, `fPush : B → A` satisfy `fPush (fPull a) = d · a`
     (`d ≥ 1`), `B` is finitely generated, and the `d`-torsion subgroup `A[d]` is finitely
     generated, then `A` is finitely generated;
   - `(2e)` Master quasi-projective theorem: if a smooth projective alteration `X~` has an exact
     sequence `0 → Pic^0 → Pic(X~) → NS → 0` with `Pic^0` and `NS` finitely generated, a degree-`d`
     alteration relation with `Cl(X')` having finitely generated `d`-torsion, and `X ⊂ X'` is any
     open subvariety, then both `Cl(X')` and `Cl(X)` are finitely generated.
3. **Concrete Singular Projective Curves over `F_p`**:
   - `(3a)` For every prime `p ≥ 2`, the cuspidal cubic `C_cusp ⊂ P^2(F_p)` is singular at
     `[0 : 0 : 1]`, `normCusp` lands in `C_cusp`, and `Pic(C_cusp) = Z × (F_p, +)` fits into
     `0 → (F_p, +) → Pic(C_cusp) → Z → 0` and is finitely generated.
   - `(3b)` For every odd prime `p ≥ 3`, the split nodal cubic `C_node ⊂ P^2(F_p)` is singular at
     `[0 : 0 : 1]`, `normNode` lands in `C_node` and maps both `[1 : 1]` and `[p - 1 : 1]` to
     the node `[0 : 0 : 1]`, and there is a multiplicative unit group `U` on
     `{ x : Fin p // x.val ≠ 0 }` such that `Pic(C_node) = Z × U` fits into
     `0 → U → Pic(C_node) → Z → 0` and is finitely generated.
4. **Necessity of the Finite Field Hypothesis**:
   `(Q, +)` is NOT finitely generated.
-/
theorem main :
    -- Part 1: Exact localization sequence for arbitrary (possibly singular) divisor systems
    (∀ (D : DivisorSystem) (inOpen : D.Prime → Bool),
      ∃ (clX' clX : AbGrp) (jPull : AbHom clX' clX)
        (hX' : clX'.Carrier = ClassGrp D)
        (hX : clX.Carrier = ClassGrp (restrictOpen D inOpen)),
        (∀ d : FreeAb D.Prime,
          jPull.toFun (cast hX'.symm (Quot.mk _ d)) =
            cast hX.symm (Quot.mk _ (pullOpen D inOpen d))) ∧
        (∀ c : clX.Carrier, ∃ c' : clX'.Carrier, jPull.toFun c' = c) ∧
        (∀ c' : clX'.Carrier,
          jPull.toFun c' = clX.zero ↔
            ∃ z : FreeAb { p : D.Prime // inOpen p = false },
              cast hX'.symm (Quot.mk _ (pushClosed D inOpen z)) = c') ∧
        (IsFinitelyGenerated clX' → IsFinitelyGenerated clX)) ∧
    -- Part 2: Finite-generation propagation & alteration descent
    ((∀ (A B : AbGrp) (f : AbHom A B),
        (∀ b, ∃ a, f.toFun a = b) → IsFinitelyGenerated A → IsFinitelyGenerated B) ∧
     (∀ (A : AbGrp) (S : AbSubgroup A),
        IsFinitelyGenerated A → IsFinitelyGenerated S.toAbGrp) ∧
     (∀ (K E Q : AbGrp) (i : AbHom K E) (p : AbHom E Q),
        IsShortExact i p → IsFinitelyGenerated K → IsFinitelyGenerated Q →
        IsFinitelyGenerated E) ∧
     (∀ (A B : AbGrp) (fPull : AbHom A B) (fPush : AbHom B A) (d : Nat),
        0 < d →
        (∀ a : A.Carrier, fPush.toFun (fPull.toFun a) = zsmul A (Int.ofNat d) a) →
        IsFinitelyGenerated B →
        (∀ (T : AbSubgroup A), (∀ a, T.mem a ↔ zsmul A (Int.ofNat d) a = A.zero) →
          IsFinitelyGenerated T.toAbGrp) →
        IsFinitelyGenerated A) ∧
     (∀ (Pic0 PicTilde NS ClX' ClX : AbGrp)
        (i0 : AbHom Pic0 PicTilde) (pNS : AbHom PicTilde NS)
        (fPull : AbHom ClX' PicTilde) (fPush : AbHom PicTilde ClX')
        (jPull : AbHom ClX' ClX) (d : Nat),
        IsShortExact i0 pNS →
        IsFinitelyGenerated Pic0 →
        IsFinitelyGenerated NS →
        0 < d →
        (∀ a : ClX'.Carrier, fPush.toFun (fPull.toFun a) = zsmul ClX' (Int.ofNat d) a) →
        (∀ (T : AbSubgroup ClX'), (∀ a, T.mem a ↔ zsmul ClX' (Int.ofNat d) a = ClX'.zero) →
          IsFinitelyGenerated T.toAbGrp) →
        (∀ c, ∃ c', jPull.toFun c' = c) →
        IsFinitelyGenerated ClX' ∧ IsFinitelyGenerated ClX)) ∧
    -- Part 3: Concrete singular projective curves over F_p
    ((∀ (p : Nat) (hp : IsPrimeNat p),
        let hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
        let pt0 : Fin p := ⟨0, hpos⟩
        let pt1 : Fin p := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 2) hp.1⟩
        onCuspidal p pt0 pt0 pt1 ∧
        cuspidalGradZero p pt0 pt0 pt1 ∧
        (∀ s t : Fin p,
          let q := normCusp p hpos s t
          onCuspidal p q.1 q.2.1 q.2.2) ∧
        (∃ (i : AbHom (fpAddGrp p hpos) (prodAbGrp intAbGrp (fpAddGrp p hpos)))
           (pr : AbHom (prodAbGrp intAbGrp (fpAddGrp p hpos)) intAbGrp),
          IsShortExact i pr ∧
          IsFinitelyGenerated (prodAbGrp intAbGrp (fpAddGrp p hpos)))) ∧
     (∀ (p : Nat) (hp : IsPrimeNat p) (h3 : 3 ≤ p),
        let hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 3) h3
        let pt0 : Fin p := ⟨0, hpos⟩
        let pt1 : Fin p := ⟨1, Nat.lt_of_lt_of_le (by decide : 1 < 3) h3⟩
        let ptM1 : Fin p := ⟨p - 1, Nat.sub_lt hpos (by decide)⟩
        onNodal p pt0 pt0 pt1 ∧
        nodalGradZero p pt0 pt0 pt1 ∧
        (∀ s t : Fin p,
          let q := normNode p hpos s t
          onNodal p q.1 q.2.1 q.2.2) ∧
        normNode p hpos pt1 pt1 = (pt0, pt0, pt1) ∧
        normNode p hpos ptM1 pt1 = (pt0, pt0, pt1) ∧
        (∃ (U : AbGrp) (hU : U.Carrier = { x : Fin p // x.val ≠ 0 }),
          (∀ a b : { x : Fin p // x.val ≠ 0 },
            (cast hU (U.add (cast hU.symm a) (cast hU.symm b))).val.val =
              (a.val.val * b.val.val) % p) ∧
          ∃ (i : AbHom U (prodAbGrp intAbGrp U))
            (pr : AbHom (prodAbGrp intAbGrp U) intAbGrp),
            IsShortExact i pr ∧
            IsFinitelyGenerated (prodAbGrp intAbGrp U)))) ∧
    -- Part 4: Necessity of finite ground field
    (¬ IsFinitelyGenerated ratAddGrp) := by
  sorry

end OMA.S_mo_293921
