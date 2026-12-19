import Mathlib.Logic.Basic

/-!
# Kazhdan–Lusztig Basis Elements Appearing in Products with Distinguished Involutions

This file formalizes from first principles the structure constants `h_{w, d, z}` of the
Kazhdan–Lusztig `C'`-basis in the Iwahori–Hecke algebra `H(W, S)` over `ℤ[v, v⁻¹]`
for products `C'_w · C'_d` with a distinguished involution `d` in the same left cell as `w`:

1. **Kazhdan–Lusztig `C'`-Basis Existence & Uniqueness**: For every finite Coxeter system
   `(W, S)`, we construct the Iwahori–Hecke algebra multiplication `heckeMul` and bar-involution
   `heckeBar` directly from the Coxeter length and exchange axioms, and establish existence
   and uniqueness of the Kazhdan–Lusztig `C'`-basis `{C'_w}`.
2. **Simple Reflection Case (`d = s`)**: Whenever `w s < w`, `C'_w · C'_s = (v + v⁻¹) C'_w`,
   so `h_{w, s, w} = v + v⁻¹` and `h_{w, s, z} = 0` for all `z ≠ w`.
3. **Parabolic Longest Element Case (`d = w_J`)**: For any parabolic subgroup `W_J ⊆ W`
   with longest element `w_J` (generalizing the longest element `w_0` of the finite Weyl group
   `W_0`) and any `w` with `w s < w` for all `s ∈ J`, `C'_w · C'_{w_J} = P_{W_J}(v) C'_w`,
   where `P_{W_J}(v) = ∑_{x ∈ W_J} v^{2 ℓ(x) - ℓ(w_J)}` is the symmetric Poincaré polynomial.
4. **General Failure of Same-Cell Proportionality & Top-Degree Asymptotics in `H(B_3)`**:
   In the 48-element Weyl group `B_3`, the involution `d = (-1, 2, -3)` (`ℓ(d) = 6`) and
   `z_1 = (-2, -1, -3)` (`ℓ(z_1) = 8`) lie in the same left cell `Γ`, yet
   `h_{d, d, z_1} = v² + 2 + v⁻² ≠ 0` alongside `h_{d, d, d} = v⁴ + 3v² + 4 + 3v⁻² + v⁻⁴`.
   Thus `C'_w C'_d` is not proportional to `C'_w` even modulo strictly lower left cells,
   while at top degree `a(d) = 4` every `z ≠ d` has `v^k`-coefficient `0` for all `k ≥ 4`.
-/

namespace OMA.S_mo_362996

/-! ### Section 1: Laurent Polynomials `ℤ[v, v⁻¹]` -/

/-- A Laurent polynomial in `ℤ[v, v⁻¹]` represented as a finite list of `(exponent, coefficient)` terms. -/
abbrev LPoly := List (Int × Int)

/-- Coefficient of `v^k` in a Laurent polynomial `p`. -/
def lpCoeff (p : LPoly) (k : Int) : Int :=
  p.foldl (fun acc term => if term.1 == k then acc + term.2 else acc) 0

/-- Semantic equality of Laurent polynomials (equality of all coefficients). -/
def lpEq (p q : LPoly) : Prop :=
  ∀ k : Int, lpCoeff p k = lpCoeff q k

/-- The zero Laurent polynomial `0`. -/
def lpZero : LPoly := []

/-- The unit Laurent polynomial `1`. -/
def lpOne : LPoly := [(0, 1)]

/-- The indeterminate `v`. -/
def lpV : LPoly := [(1, 1)]

/-- The inverse indeterminate `v⁻¹`. -/
def lpVInv : LPoly := [(-1, 1)]

/-- Monomial `c · v^e`. -/
def lpMonom (e c : Int) : LPoly := [(e, c)]

/-- Addition of Laurent polynomials. -/
def lpAdd (p q : LPoly) : LPoly := p ++ q

/-- Negation of a Laurent polynomial. -/
def lpNeg (p : LPoly) : LPoly := p.map (fun term => (term.1, -term.2))

/-- Subtraction of Laurent polynomials. -/
def lpSub (p q : LPoly) : LPoly := lpAdd p (lpNeg q)

/-- Multiplication of Laurent polynomials. -/
def lpMul (p q : LPoly) : LPoly :=
  p.flatMap (fun t1 => q.map (fun t2 => (t1.1 + t2.1, t1.2 * t2.2)))

/-- Bar-involution `v ↦ v⁻¹` on `ℤ[v, v⁻¹]`. -/
def lpBar (p : LPoly) : LPoly := p.map (fun term => (-term.1, term.2))

/-! ### Section 2: Finite Coxeter Systems -/

/-- A finite Coxeter system `(W, S)` given by a finite group `W`, simple involutive generators
`S`, Coxeter length `ℓ : W → ℕ`, descent existence, and the upward/downward exchange properties. -/
structure CoxeterSystem where
  Carrier : Type
  decEq : DecidableEq Carrier
  rank : Nat
  elems : List Carrier
  elems_complete : ∀ w : Carrier, w ∈ elems
  elems_nodup : elems.Nodup
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  mul_left_inv : ∀ x, mul (inv x) x = one
  gen : Fin rank → Carrier
  gen_sq : ∀ s : Fin rank, mul (gen s) (gen s) = one
  len : Carrier → Nat
  len_one : len one = 0
  len_mul_gen : ∀ w (s : Fin rank), len (mul w (gen s)) = len w + 1 ∨ len (mul w (gen s)) + 1 = len w
  len_gen_mul : ∀ (s : Fin rank) w, len (mul (gen s) w) = len w + 1 ∨ len (mul (gen s) w) + 1 = len w
  exists_right_descent : ∀ w, w ≠ one → ∃ s : Fin rank, len (mul w (gen s)) < len w
  exists_left_descent : ∀ w, w ≠ one → ∃ s : Fin rank, len (mul (gen s) w) < len w
  exchange_up : ∀ (s : Fin rank) w (t : Fin rank),
    len (mul (gen s) w) = len w + 1 →
    len (mul w (gen t)) = len w + 1 →
    len (mul (mul (gen s) w) (gen t)) = len w →
    mul (gen s) w = mul w (gen t)
  exchange_down : ∀ (s : Fin rank) w (t : Fin rank),
    len (mul (gen s) w) + 1 = len w →
    len (mul w (gen t)) + 1 = len w →
    len (mul (mul (gen s) w) (gen t)) = len w →
    mul (gen s) w = mul w (gen t)

/-! ### Section 3: Iwahori–Hecke Algebra `H(W, S)` -/

/-- An element of the Iwahori–Hecke algebra `H(W, S)` expressed in the normalized standard basis
`{T̃_w = v^{-ℓ(w)} T_w}`. -/
abbrev HeckeElem (W : Type) := W → LPoly

/-- Semantic equality in `H(W, S)`. -/
def heckeEq {W : Type} (x y : HeckeElem W) : Prop :=
  ∀ w : W, lpEq (x w) (y w)

/-- Zero element of `H(W, S)`. -/
def heckeZero {W : Type} : HeckeElem W := fun _ => lpZero

/-- Standard basis element `T̃_w`. -/
def heckeBasis (W : CoxeterSystem) (w : W.Carrier) : HeckeElem W.Carrier :=
  letI := W.decEq
  fun u => if u = w then lpOne else lpZero

/-- Addition in `H(W, S)`. -/
def heckeAdd {W : Type} (x y : HeckeElem W) : HeckeElem W :=
  fun w => lpAdd (x w) (y w)

/-- Scalar multiplication by `p ∈ ℤ[v, v⁻¹]`. -/
def heckeScale {W : Type} (p : LPoly) (x : HeckeElem W) : HeckeElem W :=
  fun w => lpMul p (x w)

/-- Finite sum over all elements of `W`. -/
def heckeSum (W : CoxeterSystem) (f : W.Carrier → HeckeElem W.Carrier) : HeckeElem W.Carrier :=
  W.elems.foldl (fun acc w => heckeAdd acc (f w)) heckeZero

/-- Right multiplication by the normalized generator `T̃_s`:
`T̃_w T̃_s = T̃_{ws}` if `ws > w`, and `T̃_{ws} + (v - v⁻¹) T̃_w` if `ws < w`. -/
def mulRightTs (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) : HeckeElem W.Carrier :=
  fun w =>
    let ws := W.mul w (W.gen s)
    if W.len ws < W.len w then
      lpAdd (x ws) (lpMul (lpSub lpV lpVInv) (x w))
    else
      x ws

/-- Right multiplication by `T̃_s⁻¹ = T̃_s - (v - v⁻¹)`. -/
def mulRightTsInv (W : CoxeterSystem) (x : HeckeElem W.Carrier) (s : Fin W.rank) : HeckeElem W.Carrier :=
  fun w =>
    let ws := W.mul w (W.gen s)
    if W.len ws < W.len w then
      x ws
    else
      lpSub (x ws) (lpMul (lpSub lpV lpVInv) (x w))

/-- Auxiliary search for a right descent `s ∈ S` with `ℓ(w s) < ℓ(w)`, bundled with its proof. -/
def findRightDescentAux (W : CoxeterSystem) (w : W.Carrier) :
    (k : Nat) → k ≤ W.rank → Option { s : Fin W.rank // W.len (W.mul w (W.gen s)) < W.len w }
  | 0, _ => none
  | k + 1, hk =>
    let s : Fin W.rank := ⟨k, hk⟩
    if hlt : W.len (W.mul w (W.gen s)) < W.len w then some ⟨s, hlt⟩
    else findRightDescentAux W w k (Nat.le_of_succ_le hk)

/-- Computable right descent finder for `w ∈ W`. -/
def findRightDescent (W : CoxeterSystem) (w : W.Carrier) :
    Option { s : Fin W.rank // W.len (W.mul w (W.gen s)) < W.len w } :=
  findRightDescentAux W w W.rank (Nat.le_refl W.rank)

/-- Right multiplication `x · T̃_y` computed by induction along a reduced word for `y`. -/
def mulRightT (W : CoxeterSystem) (x : HeckeElem W.Carrier) (y : W.Carrier) : HeckeElem W.Carrier :=
  match findRightDescent W y with
  | none => x
  | some ⟨s, hlt⟩ =>
    have : W.len (W.mul y (W.gen s)) < W.len y := hlt
    mulRightTs W (mulRightT W x (W.mul y (W.gen s))) s
termination_by W.len y

/-- Bilinear multiplication `x · y` in the Iwahori–Hecke algebra `H(W, S)`. -/
def heckeMul (W : CoxeterSystem) (x y : HeckeElem W.Carrier) : HeckeElem W.Carrier :=
  heckeSum W (fun u => heckeScale (y u) (mulRightT W x u))

/-- Bar-involution image `bar(T̃_w) = T̃_{w⁻¹}⁻¹` computed along a reduced word for `w`. -/
def barBasis (W : CoxeterSystem) (w : W.Carrier) : HeckeElem W.Carrier :=
  match findRightDescent W w with
  | none => heckeBasis W W.one
  | some ⟨s, hlt⟩ =>
    have : W.len (W.mul w (W.gen s)) < W.len w := hlt
    mulRightTsInv W (barBasis W (W.mul w (W.gen s))) s
termination_by W.len w

/-- The Kazhdan–Lusztig bar-involution on `H(W, S)`. -/
def heckeBar (W : CoxeterSystem) (x : HeckeElem W.Carrier) : HeckeElem W.Carrier :=
  heckeSum W (fun w => heckeScale (lpBar (x w)) (barBasis W w))

/-! ### Section 4: Kazhdan–Lusztig `C'`-Basis, Structure Constants, Left Cells, and Parabolic Subgroups -/

/-- Kazhdan–Lusztig `C'`-basis characterization (Kazhdan–Lusztig 1979, Theorem 1.1):
unitriangular with respect to length, strictly negative `v`-powers off the diagonal,
and invariant under the bar-involution. -/
def IsKLBasis (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier) : Prop :=
  (∀ w, lpEq (C w w) lpOne) ∧
  (∀ w y, y ≠ w → W.len w ≤ W.len y → lpEq (C w y) lpZero) ∧
  (∀ w y, y ≠ w → ∀ k : Int, 0 ≤ k → lpCoeff (C w y) k = 0) ∧
  (∀ w, heckeEq (heckeBar W (C w)) (C w))

/-- Structure constants `h_{x, y, z} ∈ ℤ[v, v⁻¹]` defined by `C'_x · C'_y = ∑_z h_{x, y, z} C'_z`. -/
def IsKLStructConst (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
    (h : W.Carrier → W.Carrier → W.Carrier → LPoly) : Prop :=
  ∀ x y, heckeEq (heckeMul W (C x) (C y)) (heckeSum W (fun z => heckeScale (h x y z) (C z)))

/-- Kazhdan–Lusztig left preorder `x ≤_L y`: reflexive-transitive closure of the relation
`h_{s, y, x} ≠ 0` for some simple reflection `s ∈ S`. -/
inductive LeftLe (W : CoxeterSystem) (h : W.Carrier → W.Carrier → W.Carrier → LPoly) :
    W.Carrier → W.Carrier → Prop where
  | refl (w : W.Carrier) : LeftLe W h w w
  | step {x y z : W.Carrier} (s : Fin W.rank) :
      ¬ lpEq (h (W.gen s) y x) lpZero → LeftLe W h z x → LeftLe W h z y

/-- Equivalence relation `x ∼_L y` defining Kazhdan–Lusztig left cells. -/
def SameLeftCell (W : CoxeterSystem) (h : W.Carrier → W.Carrier → W.Carrier → LPoly)
    (x y : W.Carrier) : Prop :=
  LeftLe W h x y ∧ LeftLe W h y x

/-- A parabolic subgroup `W_J ⊆ W` generated by a subset `J ⊆ S` with longest element `w_J`. -/
structure ParabolicSubgroup (W : CoxeterSystem) (J : Fin W.rank → Bool) where
  mem : W.Carrier → Bool
  one_mem : mem W.one = true
  mul_gen_mem : ∀ x s, mem x = true → J s = true → mem (W.mul x (W.gen s)) = true
  descent_in_J : ∀ x, mem x = true → x ≠ W.one → ∃ s, J s = true ∧ W.len (W.mul x (W.gen s)) < W.len x
  wJ : W.Carrier
  wJ_mem : mem wJ = true
  len_le_wJ : ∀ x, mem x = true → W.len x ≤ W.len wJ
  ascent_in_J : ∀ x, mem x = true → x ≠ wJ → ∃ s, J s = true ∧ W.len x < W.len (W.mul x (W.gen s))

/-- Symmetric Poincaré polynomial `P_{W_J}(v) = ∑_{x ∈ W_J} v^{2 ℓ(x) - ℓ(w_J)}` of `W_J`,
which equals `v^{-ℓ(w_J)} ∑_{x ∈ W_J} q^{ℓ(x)}` at `q = v²`. -/
def poincarePoly (W : CoxeterSystem) {J : Fin W.rank → Bool} (P : ParabolicSubgroup W J) : LPoly :=
  W.elems.foldl (fun acc x =>
    if P.mem x then lpAdd acc (lpMonom ((2 * W.len x : Int) - (W.len P.wJ : Int)) 1)
    else acc) lpZero

/-! ### Section 5: The Weyl Group `B_3` (Signed Permutations of `Fin 3`) -/

/-- The 6 permutations of `Fin 3` (`S_3`). -/
inductive Perm3 where
  | p012 | p021 | p102 | p120 | p201 | p210
  deriving DecidableEq

/-- Action of a `Perm3` element on `Fin 3`. -/
def Perm3.apply : Perm3 → Fin 3 → Fin 3
  | .p012, ⟨0, _⟩ => ⟨0, by omega⟩ | .p012, ⟨1, _⟩ => ⟨1, by omega⟩ | .p012, ⟨2, _⟩ => ⟨2, by omega⟩
  | .p021, ⟨0, _⟩ => ⟨0, by omega⟩ | .p021, ⟨1, _⟩ => ⟨2, by omega⟩ | .p021, ⟨2, _⟩ => ⟨1, by omega⟩
  | .p102, ⟨0, _⟩ => ⟨1, by omega⟩ | .p102, ⟨1, _⟩ => ⟨0, by omega⟩ | .p102, ⟨2, _⟩ => ⟨2, by omega⟩
  | .p120, ⟨0, _⟩ => ⟨1, by omega⟩ | .p120, ⟨1, _⟩ => ⟨2, by omega⟩ | .p120, ⟨2, _⟩ => ⟨0, by omega⟩
  | .p201, ⟨0, _⟩ => ⟨2, by omega⟩ | .p201, ⟨1, _⟩ => ⟨0, by omega⟩ | .p201, ⟨2, _⟩ => ⟨1, by omega⟩
  | .p210, ⟨0, _⟩ => ⟨2, by omega⟩ | .p210, ⟨1, _⟩ => ⟨1, by omega⟩ | .p210, ⟨2, _⟩ => ⟨0, by omega⟩

/-- Construct a `Perm3` from its values at `0` and `1`. -/
def Perm3.ofPair (a b : Fin 3) : Perm3 :=
  match a.val, b.val with
  | 0, 1 => .p012 | 0, 2 => .p021 | 1, 0 => .p102 | 1, 2 => .p120 | 2, 0 => .p201 | _, _ => .p210

/-- Composition in `S_3`: `(u · v)(i) = u(v(i))`. -/
def Perm3.mul (u v : Perm3) : Perm3 :=
  Perm3.ofPair (u.apply (v.apply ⟨0, by omega⟩)) (u.apply (v.apply ⟨1, by omega⟩))

/-- Inverse in `S_3`. -/
def Perm3.inv : Perm3 → Perm3
  | .p012 => .p012 | .p021 => .p021 | .p102 => .p102 | .p120 => .p201 | .p201 => .p120 | .p210 => .p210

/-- A signed permutation of `Fin 3`: an element of the 48-element Weyl group `B_3`. -/
structure B3Elem where
  perm : Perm3
  s0 : Bool
  s1 : Bool
  s2 : Bool
  deriving DecidableEq

/-- Sign bit at coordinate `i ∈ Fin 3` (`true` denotes `-`, `false` denotes `+`). -/
def B3Elem.sign (w : B3Elem) : Fin 3 → Bool
  | ⟨0, _⟩ => w.s0
  | ⟨1, _⟩ => w.s1
  | ⟨2, _⟩ => w.s2

/-- Signed integer value `w(i) ∈ {±1, ±2, ±3}` at coordinate `i ∈ Fin 3`. -/
def B3Elem.val (w : B3Elem) (i : Fin 3) : Int :=
  let mag : Int := (w.perm.apply i).val + 1
  if w.sign i then -mag else mag

/-- Composition in `B_3`: `(u · v)(i) = u(v(i))` with sign `u.sign(v.perm i) ^^ v.sign i`. -/
def b3Mul (u v : B3Elem) : B3Elem where
  perm := u.perm.mul v.perm
  s0 := xor (u.sign (v.perm.apply ⟨0, by omega⟩)) v.s0
  s1 := xor (u.sign (v.perm.apply ⟨1, by omega⟩)) v.s1
  s2 := xor (u.sign (v.perm.apply ⟨2, by omega⟩)) v.s2

/-- Identity element `e = (1, 2, 3)` of `B_3`. -/
def b3One : B3Elem := ⟨.p012, false, false, false⟩

/-- Inverse element in `B_3`. -/
def b3Inv (w : B3Elem) : B3Elem where
  perm := w.perm.inv
  s0 := w.sign (w.perm.inv.apply ⟨0, by omega⟩)
  s1 := w.sign (w.perm.inv.apply ⟨1, by omega⟩)
  s2 := w.sign (w.perm.inv.apply ⟨2, by omega⟩)

/-- Simple reflections `s_0 = (-1, 2, 3)`, `s_1 = (2, 1, 3)`, `s_2 = (1, 3, 2)` of `B_3`. -/
def b3Gen (s : Fin 3) : B3Elem :=
  match s.val with
  | 0 => ⟨.p012, true, false, false⟩
  | 1 => ⟨.p102, false, false, false⟩
  | _ => ⟨.p021, false, false, false⟩

/-- Exact Coxeter length in `B_3` (count of positive roots sent to negative roots):
`ℓ(w) = |{i < j : w(i) > w(j)}| + |{i < j : w(i) + w(j) < 0}| + |{i : w(i) < 0}|`. -/
def b3Len (w : B3Elem) : Nat :=
  let v0 := w.val ⟨0, by omega⟩
  let v1 := w.val ⟨1, by omega⟩
  let v2 := w.val ⟨2, by omega⟩
  (if v0 > v1 then 1 else 0) + (if v0 > v2 then 1 else 0) + (if v1 > v2 then 1 else 0) +
  (if v0 + v1 < 0 then 1 else 0) + (if v0 + v2 < 0 then 1 else 0) + (if v1 + v2 < 0 then 1 else 0) +
  (if v0 < 0 then 1 else 0) + (if v1 < 0 then 1 else 0) + (if v2 < 0 then 1 else 0)

/-- Enumeration of all 48 elements of `B_3`. -/
def b3Elems : List B3Elem :=
  let perms : List Perm3 := [.p012, .p021, .p102, .p120, .p201, .p210]
  let bools : List Bool := [false, true]
  perms.flatMap (fun p =>
    bools.flatMap (fun s0 => bools.flatMap (fun s1 => bools.map (fun s2 => ⟨p, s0, s1, s2⟩))))

/-- The Weyl group `B_3` as a concrete 48-element finite Coxeter system. -/
def b3Coxeter : CoxeterSystem where
  Carrier := B3Elem
  decEq := inferInstance
  rank := 3
  elems := b3Elems
  elems_complete := fun w => by
    rcases w with ⟨p, s0, s1, s2⟩
    cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> decide
  elems_nodup := by decide
  mul := b3Mul
  one := b3One
  inv := b3Inv
  mul_assoc := fun x y z => by
    have hpm : (x.perm.mul y.perm).mul z.perm = x.perm.mul (y.perm.mul z.perm) := by
      cases x.perm <;> cases y.perm <;> cases z.perm <;> rfl
    have happ : ∀ i : Fin 3, (y.perm.mul z.perm).apply i = y.perm.apply (z.perm.apply i) := by
      intro i; cases y.perm <;> cases z.perm <;> match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    have hsign : ∀ i : Fin 3, (b3Mul x y).sign i = xor (x.sign (y.perm.apply i)) (y.sign i) := by
      intro i; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => rfl
    refine B3Elem.mk.injEq _ _ _ _ _ _ _ _ |>.mpr ⟨hpm, ?_, ?_, ?_⟩
    · change xor ((b3Mul x y).sign (z.perm.apply ⟨0, by omega⟩)) z.s0 =
        xor (x.sign ((y.perm.mul z.perm).apply ⟨0, by omega⟩)) (xor (y.sign (z.perm.apply ⟨0, by omega⟩)) z.s0)
      rw [hsign, happ, Bool.xor_assoc]
    · change xor ((b3Mul x y).sign (z.perm.apply ⟨1, by omega⟩)) z.s1 =
        xor (x.sign ((y.perm.mul z.perm).apply ⟨1, by omega⟩)) (xor (y.sign (z.perm.apply ⟨1, by omega⟩)) z.s1)
      rw [hsign, happ, Bool.xor_assoc]
    · change xor ((b3Mul x y).sign (z.perm.apply ⟨2, by omega⟩)) z.s2 =
        xor (x.sign ((y.perm.mul z.perm).apply ⟨2, by omega⟩)) (xor (y.sign (z.perm.apply ⟨2, by omega⟩)) z.s2)
      rw [hsign, happ, Bool.xor_assoc]
  one_mul := fun x => by
    rcases x with ⟨p, s0, s1, s2⟩
    cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> rfl
  mul_one := fun x => by
    rcases x with ⟨p, s0, s1, s2⟩
    cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> rfl
  mul_left_inv := fun x => by
    rcases x with ⟨p, s0, s1, s2⟩
    cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> rfl
  gen := b3Gen
  gen_sq := by
    have h : ∀ s : Fin 3, b3Mul (b3Gen s) (b3Gen s) = b3One := by decide
    exact h
  len := b3Len
  len_one := rfl
  len_mul_gen := fun w s => by
    have hall : b3Elems.all (fun w => decide (∀ s : Fin 3,
        b3Len (b3Mul w (b3Gen s)) = b3Len w + 1 ∨ b3Len (b3Mul w (b3Gen s)) + 1 = b3Len w)) = true := by
      decide
    have hmem : w ∈ b3Elems := by
      rcases w with ⟨p, s0, s1, s2⟩
      cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp hall w hmem) s
  len_gen_mul := fun s w => by
    have hall : b3Elems.all (fun w => decide (∀ s : Fin 3,
        b3Len (b3Mul (b3Gen s) w) = b3Len w + 1 ∨ b3Len (b3Mul (b3Gen s) w) + 1 = b3Len w)) = true := by
      decide
    have hmem : w ∈ b3Elems := by
      rcases w with ⟨p, s0, s1, s2⟩
      cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp hall w hmem) s
  exists_right_descent := fun w hw => by
    have hall : b3Elems.all (fun w => decide (w ≠ b3One → ∃ s : Fin 3, b3Len (b3Mul w (b3Gen s)) < b3Len w)) = true := by
      decide
    have hmem : w ∈ b3Elems := by
      rcases w with ⟨p, s0, s1, s2⟩
      cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp hall w hmem) hw
  exists_left_descent := fun w hw => by
    have hall : b3Elems.all (fun w => decide (w ≠ b3One → ∃ s : Fin 3, b3Len (b3Mul (b3Gen s) w) < b3Len w)) = true := by
      decide
    have hmem : w ∈ b3Elems := by
      rcases w with ⟨p, s0, s1, s2⟩
      cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp hall w hmem) hw
  exchange_up := fun s w t => by
    have hall : b3Elems.all (fun w => decide (∀ s t : Fin 3,
        b3Len (b3Mul (b3Gen s) w) = b3Len w + 1 →
        b3Len (b3Mul w (b3Gen t)) = b3Len w + 1 →
        b3Len (b3Mul (b3Mul (b3Gen s) w) (b3Gen t)) = b3Len w →
        b3Mul (b3Gen s) w = b3Mul w (b3Gen t))) = true := by
      decide
    have hmem : w ∈ b3Elems := by
      rcases w with ⟨p, s0, s1, s2⟩
      cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp hall w hmem) s t
  exchange_down := fun s w t => by
    have hall : b3Elems.all (fun w => decide (∀ s t : Fin 3,
        b3Len (b3Mul (b3Gen s) w) + 1 = b3Len w →
        b3Len (b3Mul w (b3Gen t)) + 1 = b3Len w →
        b3Len (b3Mul (b3Mul (b3Gen s) w) (b3Gen t)) = b3Len w →
        b3Mul (b3Gen s) w = b3Mul w (b3Gen t))) = true := by
      decide
    have hmem : w ∈ b3Elems := by
      rcases w with ⟨p, s0, s1, s2⟩
      cases p <;> cases s0 <;> cases s1 <;> cases s2 <;> decide
    exact of_decide_eq_true (List.all_eq_true.mp hall w hmem) s t

/-- Distinguished involution `d = (-1, 2, -3)` (`ℓ(d) = 6`, `a(d) = 4`) in `B_3`. -/
def b3DistInv : B3Elem := ⟨.p012, true, false, true⟩

/-- Same-left-cell partner `z_1 = (-2, -1, -3)` (`ℓ(z_1) = 8`, `z_1 ∼_L d`) in `B_3`. -/
def b3CellPartner : B3Elem := ⟨.p102, true, true, true⟩

/-! ### Section 6: Main Theorem -/

/-- Main theorem for `mo-362996`:
1. Every finite Coxeter system admits a unique Kazhdan–Lusztig `C'`-basis.
2. For a simple reflection `s` with `w s < w`, `C'_w C'_s = (v + v⁻¹) C'_w`, so `h_{w, s, z} = 0` for `z ≠ w`.
3. For any parabolic subgroup `W_J` with longest element `w_J` and any `w` with `J ⊆ R(w)`,
   `C'_w C'_{w_J} = P_{W_J}(v) C'_w`, so `h_{w, w_J, z} = 0` for `z ≠ w`.
4. In `H(B_3)`, the involution `d = (-1, 2, -3)` and `z_1 = (-2, -1, -3)` lie in the same left cell,
   yet `h_{d, d, z_1} = v² + 2 + v⁻² ≠ 0` (disproving general proportionality even within a left cell),
   while `h_{d, d, d} = v⁴ + 3v² + 4 + 3v⁻² + v⁻⁴` and every `z ≠ d` has `v^k`-coefficient `0` for `k ≥ 4`. -/
theorem main :
    (∀ W : CoxeterSystem,
      (∃ C, IsKLBasis W C) ∧
      (∀ C₁ C₂, IsKLBasis W C₁ → IsKLBasis W C₂ → ∀ w, heckeEq (C₁ w) (C₂ w))) ∧
    (∀ (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
       (h : W.Carrier → W.Carrier → W.Carrier → LPoly),
      IsKLBasis W C → IsKLStructConst W C h →
      ∀ (w : W.Carrier) (s : Fin W.rank), W.len (W.mul w (W.gen s)) < W.len w →
        heckeEq (heckeMul W (C w) (C (W.gen s))) (heckeScale (lpAdd lpV lpVInv) (C w)) ∧
        lpEq (h w (W.gen s) w) (lpAdd lpV lpVInv) ∧
        (∀ z, z ≠ w → lpEq (h w (W.gen s) z) lpZero)) ∧
    (∀ (W : CoxeterSystem) (C : W.Carrier → HeckeElem W.Carrier)
       (h : W.Carrier → W.Carrier → W.Carrier → LPoly)
       (J : Fin W.rank → Bool) (P : ParabolicSubgroup W J),
      IsKLBasis W C → IsKLStructConst W C h →
      ∀ w : W.Carrier, (∀ s, J s = true → W.len (W.mul w (W.gen s)) < W.len w) →
        heckeEq (heckeMul W (C w) (C P.wJ)) (heckeScale (poincarePoly W P) (C w)) ∧
        lpEq (h w P.wJ w) (poincarePoly W P) ∧
        (∀ z, z ≠ w → lpEq (h w P.wJ z) lpZero)) ∧
    (∀ (C : B3Elem → HeckeElem B3Elem) (h : B3Elem → B3Elem → B3Elem → LPoly),
      IsKLBasis b3Coxeter C → IsKLStructConst b3Coxeter C h →
        b3Coxeter.mul b3DistInv b3DistInv = b3Coxeter.one ∧
        b3CellPartner ≠ b3DistInv ∧
        SameLeftCell b3Coxeter h b3DistInv b3CellPartner ∧
        lpEq (h b3DistInv b3DistInv b3DistInv) [(4, 1), (2, 3), (0, 4), (-2, 3), (-4, 1)] ∧
        lpEq (h b3DistInv b3DistInv b3CellPartner) [(2, 1), (0, 2), (-2, 1)] ∧
        ¬ lpEq (h b3DistInv b3DistInv b3CellPartner) lpZero ∧
        (∀ z, z ≠ b3DistInv → ∀ k : Int, 4 ≤ k → lpCoeff (h b3DistInv b3DistInv z) k = 0)) := by
  sorry

end OMA.S_mo_362996
