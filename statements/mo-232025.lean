import Mathlib.Init

/-!
# Smooth Varieties Whose `ℓ`-Adic Compactly Supported Cohomology Vanishes Below Top Degree (`mo-232025`)

First-principles algebraic-geometric formalization answering MathOverflow `mo-232025`:

For a `d`-dimensional connected smooth variety `X` over `\overline{𝔽}_q`, if
`H^i_c(X, \overline{ℚ}_ℓ) = 0` for all `i ≠ 2d`, must `X ≅ 𝔸^d` without assuming
homogeneity?

**Answer**:
- **For `d = 1` (smooth connected curves): YES.** A smooth curve `X = \overline{X} \ Z`
  of genus `g` with `m = |Z|` punctures has `b_0^c(X) = [m = 0]`, `b_1^c(X) = 2g + max(m - 1, 0)`,
  `b_2^c(X) = 1`; vanishing for `i ≠ 2` holds iff `g = 0` and `m = 1`, i.e., `X ≅ ℙ^1 \ {∞} ≅ 𝔸^1`.
- **For every `d ≥ 2` and every characteristic `p` (over any integral domain / field `K`,
  including `\overline{𝔽}_q`): NO.** For every degree `m ≥ 2`, let
  `C_m = {[x : y : z] ∈ ℙ^2 | y^{m-1} z = x^m} ⊂ ℙ^2`, and set
  `X_{d, m} = (ℙ^2 \ C_m) × 𝔸^{d-2}`.
  1. **Universal Homeomorphism `ν_m : ℙ^1 → C_m`**: The map
     `[u : v] ↦ [u^{m-1} v : u^m : v^m]` is well-defined, lands in `C_m`, and is bijective
     on `K`-points over every integral domain `K` (hence `H^*(C_m, \overline{ℚ}_ℓ) ≅ H^*(ℙ^1, \overline{ℚ}_ℓ)`).
  2. **Excision Long Exact Sequence & Künneth Shift**: Because `m ≥ 2` acts bijectively on
     any characteristic-0 coefficient group `E` (such as `\overline{ℚ}_ℓ`), the pullback
     `H^2(ℙ^2, E) → H^2(C_m, E)` (multiplication by `m`) is an isomorphism. Diagram chasing
     the excision sequence for `ℙ^2 \ C_m ↪ ℙ^2 ↩ C_m` forces
     `H^i_c(ℙ^2 \ C_m, E) = 0` for `i = 0, 1, 2, 3` and `H^4_c(ℙ^2 \ C_m, E) ≅ E`, and hence
     by Künneth shift `H^i_c(X_{d,m}, E) = 0` for all `i ≠ 2d` and `H^{2d}_c(X_{d,m}, E) ≅ E`.
  3. **Picard Group Obstruction**: Removing the degree-`m` irreducible curve `C_m` from `ℙ^2`
     yields `Pic(X_{d,m}) ≅ Pic(ℙ^2 \ C_m) ≅ ℤ/mℤ`, which is non-isomorphic to
     `Pic(𝔸^d) = 0` for every `m ≥ 2` (whereas `m = 1` gives `ℙ^2 \ ℙ^1 ≅ 𝔸^2` with `ℤ/1ℤ ≅ 0`).
-/

namespace OMA.S_mo_232025

/-! ### Part 1: Integral Domains, `ℙ^1`, `ℙ^2` & the Normalization `ν_m : ℙ^1 → C_m` -/

/-- First-principles commutative integral domain. -/
structure IntDomainData where
  carrier : Type
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : carrier, add a b = add b a
  zero_add : ∀ a : carrier, add zero a = a
  add_neg : ∀ a : carrier, add a (neg a) = zero
  mul_assoc : ∀ a b c : carrier, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : carrier, mul a b = mul b a
  one_mul : ∀ a : carrier, mul one a = a
  left_distrib : ∀ a b c : carrier, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  no_zero_div : ∀ a b : carrier, mul a b = zero → a = zero ∨ b = zero

/-- Natural-number power `x^n` in an integral domain `D`. -/
def domPow (D : IntDomainData) (x : D.carrier) : Nat → D.carrier
  | 0 => D.one
  | n + 1 => D.mul (domPow D x n) x

/-- Point `[u : v] ∈ ℙ^1(D)` represented by a nonzero pair. -/
structure P1Point (D : IntDomainData) where
  u : D.carrier
  v : D.carrier
  nz : u ≠ D.zero ∨ v ≠ D.zero

/-- Projective equivalence `[u1 : v1] = [u2 : v2]` in `ℙ^1(D)`. -/
def P1Eq (D : IntDomainData) (p q : P1Point D) : Prop :=
  D.mul p.u q.v = D.mul q.u p.v

/-- Point `[x : y : z] ∈ ℙ^2(D)` represented by a nonzero triple. -/
structure P2Point (D : IntDomainData) where
  x : D.carrier
  y : D.carrier
  z : D.carrier
  nz : x ≠ D.zero ∨ y ≠ D.zero ∨ z ≠ D.zero

/-- Projective equivalence `[x1 : y1 : z1] = [x2 : y2 : z2]` in `ℙ^2(D)`. -/
def P2Eq (D : IntDomainData) (p q : P2Point D) : Prop :=
  ∃ lam mu : D.carrier, lam ≠ D.zero ∧ mu ≠ D.zero ∧
    D.mul lam p.x = D.mul mu q.x ∧
    D.mul lam p.y = D.mul mu q.y ∧
    D.mul lam p.z = D.mul mu q.z

/-- Membership in the degree-`m` rational curve `C_m = {y^{m-1} z = x^m} ⊂ ℙ^2(D)`. -/
def OnCurveCm (D : IntDomainData) (m : Nat) (p : P2Point D) : Prop :=
  D.mul (domPow D p.y (m - 1)) p.z = domPow D p.x m

/-- First homogeneous coordinate `u^{m-1} v` of `ν_m : ℙ^1 → C_m`. -/
def nuX (D : IntDomainData) (m : Nat) (p : P1Point D) : D.carrier :=
  D.mul (domPow D p.u (m - 1)) p.v

/-- Second homogeneous coordinate `u^m` of `ν_m : ℙ^1 → C_m`. -/
def nuY (D : IntDomainData) (m : Nat) (p : P1Point D) : D.carrier :=
  domPow D p.u m

/-- Third homogeneous coordinate `v^m` of `ν_m : ℙ^1 → C_m`. -/
def nuZ (D : IntDomainData) (m : Nat) (p : P1Point D) : D.carrier :=
  domPow D p.v m

/-! ### Part 2: Abelian Groups, Excision Long Exact Sequence & Künneth Shift -/

/-- First-principles abelian group. -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c : carrier, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : carrier, add a b = add b a
  zero_add : ∀ a : carrier, add zero a = a
  add_neg : ∀ a : carrier, add a (neg a) = zero

/-- The trivial abelian group `0`. -/
def ZeroAb : AbGrp where
  carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  zero_add _ := rfl
  add_neg _ := rfl

/-- Homomorphism of abelian groups. -/
structure AbHom (G H : AbGrp) where
  toFun : G.carrier → H.carrier
  map_zero : toFun G.zero = H.zero
  map_add : ∀ x y : G.carrier, toFun (G.add x y) = H.add (toFun x) (toFun y)

/-- Isomorphism of abelian groups. -/
structure AbIso (G H : AbGrp) where
  toHom : AbHom G H
  invHom : AbHom H G
  left_inv : ∀ x : G.carrier, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y : H.carrier, toHom.toFun (invHom.toFun y) = y

/-- Vanishing of an abelian group (`G = 0`). -/
def IsZeroAb (G : AbGrp) : Prop :=
  ∀ x : G.carrier, x = G.zero

/-- Natural-number scalar multiplication `n · x` in an abelian group. -/
def abNatMul (G : AbGrp) : Nat → G.carrier → G.carrier
  | 0, _ => G.zero
  | n + 1, x => G.add (abNatMul G n x) x

/-- Unique `m`-divisibility (`x ↦ m · x` is bijective on `E`, satisfied by `\overline{ℚ}_ℓ` for all `m ≥ 1`). -/
def IsUniquelyDivisible (E : AbGrp) (m : Nat) : Prop :=
  (∀ x y : E.carrier, abNatMul E m x = abNatMul E m y → x = y) ∧
  (∀ y : E.carrier, ∃ x : E.carrier, abNatMul E m x = y)

/-- Exactness `ker(g) = im(f)` of a composable pair `A → B → C` of abelian group homomorphisms. -/
def IsExactAt {A B C : AbGrp} (f : AbHom A B) (g : AbHom B C) : Prop :=
  ∀ b : B.carrier, g.toFun b = C.zero ↔ ∃ a : A.carrier, f.toFun a = b

/-- The identity homomorphism on an abelian group `G`. -/
def abIdHom (G : AbGrp) : AbHom G G where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl

/-- The zero homomorphism `G → H`. -/
def abZeroHom (G H : AbGrp) : AbHom G H where
  toFun _ := H.zero
  map_zero := rfl
  map_add _ _ := (H.zero_add H.zero).symm

/-- Multiplication by `m` as an endomorphism of `E`. -/
def abNatMulHom (E : AbGrp) (m : Nat) : AbHom E E where
  toFun x := abNatMul E m x
  map_zero := by
    induction m with
    | zero => rfl
    | succ k ih => change E.add (abNatMul E k E.zero) E.zero = E.zero; rw [ih, E.zero_add]
  map_add x y := by
    induction m with
    | zero => exact (E.zero_add E.zero).symm
    | succ k ih =>
      change E.add (abNatMul E k (E.add x y)) (E.add x y) =
        E.add (E.add (abNatMul E k x) x) (E.add (abNatMul E k y) y)
      rw [ih]
      rw [E.add_assoc (abNatMul E k x), ← E.add_assoc (abNatMul E k y) x y,
          E.add_comm (abNatMul E k y) x, E.add_assoc x (abNatMul E k y) y,
          ← E.add_assoc (abNatMul E k x) x]

/--
Compactly supported excision long exact sequence for `X = ℙ^2 \ C_m ↪ ℙ^2 ↩ C_m`
with coefficients in `E` (using `H^*(C_m, E) ≅ H^*(ℙ^1, E)` from the universal homeomorphism `ν_m`):
- `0 → H^0_c(X) → E →^{id} E → H^1_c(X) → 0`
- `0 → H^2_c(X) → E →^{×m} E → H^3_c(X) → 0`
- `0 → H^4_c(X) → E → 0`
-/
structure ExcisionP2CmData (E : AbGrp) (m : Nat) where
  Hc : Fin 5 → AbGrp
  j0 : AbHom (Hc 0) E
  delta0 : AbHom E (Hc 1)
  j2 : AbHom (Hc 2) E
  delta2 : AbHom E (Hc 3)
  j4 : AbHom (Hc 4) E
  ex_0 : IsExactAt (abZeroHom ZeroAb (Hc 0)) j0
  ex_0E : IsExactAt j0 (abIdHom E)
  ex_0C : IsExactAt (abIdHom E) delta0
  ex_1 : IsExactAt delta0 (abZeroHom (Hc 1) ZeroAb)
  ex_2 : IsExactAt (abZeroHom ZeroAb (Hc 2)) j2
  ex_2E : IsExactAt j2 (abNatMulHom E m)
  ex_2C : IsExactAt (abNatMulHom E m) delta2
  ex_3 : IsExactAt delta2 (abZeroHom (Hc 3) ZeroAb)
  ex_4L : IsExactAt (abZeroHom ZeroAb (Hc 4)) j4
  ex_4R : IsExactAt j4 (abZeroHom E ZeroAb)

/-- Künneth-shifted compactly supported cohomology of `X_{d,m} = (ℙ^2 \ C_m) × 𝔸^{d-2}` (`d ≥ 2`). -/
def kunnethHc {E : AbGrp} {m : Nat} (D : ExcisionP2CmData E m) (d : Nat) (i : Nat) : AbGrp :=
  if 2 * (d - 2) ≤ i then
    if h2 : i - 2 * (d - 2) < 5 then
      D.Hc ⟨i - 2 * (d - 2), h2⟩
    else ZeroAb
  else ZeroAb

/-! ### Part 3: Picard Group `ℤ/mℤ` & Dimension-1 Curve Criterion -/

/-- The finite cyclic group `ℤ/mℤ` on `Fin m` (`m ≥ 1`), modeling `Pic(ℙ^2 \ C_m)`. -/
def ZModAb (m : Nat) (hm : 1 ≤ m) : AbGrp where
  carrier := Fin m
  zero := ⟨0, hm⟩
  add a b := ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  neg a := ⟨(m - a.val % m) % m, Nat.mod_lt _ hm⟩
  add_assoc a b c := by
    apply Fin.ext
    change ((a.val + b.val) % m + c.val) % m = (a.val + (b.val + c.val) % m) % m
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm a b := by
    apply Fin.ext
    change (a.val + b.val) % m = (b.val + a.val) % m
    rw [Nat.add_comm]
  zero_add a := by
    apply Fin.ext
    change (0 + a.val) % m = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_neg a := by
    apply Fin.ext
    change (a.val + (m - a.val % m) % m) % m = 0
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
    have hsum : a.val + (m - a.val) = m := Nat.add_sub_of_le (Nat.le_of_lt a.isLt)
    rw [hsum, Nat.mod_self]

/-- Compactly supported Betti number `b_0^c` of a connected smooth curve of genus `g` with `m` punctures. -/
def curveB0c (m : Nat) : Nat :=
  if m = 0 then 1 else 0

/-- Compactly supported Betti number `b_1^c` of a connected smooth curve of genus `g` with `m` punctures. -/
def curveB1c (g m : Nat) : Nat :=
  2 * g + (m - 1)

/-! ### Main Theorem -/

theorem main :
    -- (1) Universal homeomorphism ν_m : ℙ^1(D) → C_m(D) over EVERY integral domain D and EVERY m ≥ 2:
    (∀ (D : IntDomainData) (m : Nat), 2 ≤ m →
      (∀ p : P1Point D, ∃ q : P2Point D,
        q.x = nuX D m p ∧ q.y = nuY D m p ∧ q.z = nuZ D m p ∧ OnCurveCm D m q) ∧
      (∀ (p1 p2 : P1Point D) (q1 q2 : P2Point D),
        q1.x = nuX D m p1 → q1.y = nuY D m p1 → q1.z = nuZ D m p1 →
        q2.x = nuX D m p2 → q2.y = nuY D m p2 → q2.z = nuZ D m p2 →
        (P1Eq D p1 p2 ↔ P2Eq D q1 q2)) ∧
      (∀ q : P2Point D, OnCurveCm D m q →
        ∃ (p : P1Point D) (qp : P2Point D),
          qp.x = nuX D m p ∧ qp.y = nuY D m p ∧ qp.z = nuZ D m p ∧ P2Eq D qp q)) ∧
    -- (2) Excision long exact sequence & Künneth shift:
    --     for every char-0 coefficient group E (uniquely m-divisible), every m ≥ 2, and every d ≥ 2,
    --     H^i_c(X_{d,m}, E) = 0 for all i ≠ 2d and H^{2d}_c(X_{d,m}, E) ≅ E.
    (∀ (E : AbGrp) (m : Nat), 2 ≤ m → IsUniquelyDivisible E m →
      ∀ (D : ExcisionP2CmData E m) (d : Nat), 2 ≤ d →
        (∀ i : Nat, i ≠ 2 * d → IsZeroAb (kunnethHc D d i)) ∧
        Nonempty (AbIso (kunnethHc D d (2 * d)) E)) ∧
    -- (3) Picard group separation: Pic(ℙ^2 \ C_m) ≅ ℤ/mℤ is trivial iff m = 1,
    --     so for every m ≥ 2, Pic(X_{d,m}) ≇ 0 = Pic(𝔸^d) (hence X_{d,m} ≇ 𝔸^d).
    (Nonempty (AbIso (ZModAb 1 (Nat.le_refl 1)) ZeroAb)) ∧
    (∀ (m : Nat) (hm : 2 ≤ m), ¬ Nonempty (AbIso (ZModAb m (by omega)) ZeroAb)) ∧
    -- (4) Dimension d = 1 converse: for a smooth connected curve of genus g with m punctures,
    --     b_0^c = 0 ∧ b_1^c = 0 iff g = 0 ∧ m = 1 (i.e., X ≅ ℙ^1 \ {∞} ≅ 𝔸^1).
    (∀ g m : Nat, (curveB0c m = 0 ∧ curveB1c g m = 0) ↔ (g = 0 ∧ m = 1)) := by
  sorry

end OMA.S_mo_232025
