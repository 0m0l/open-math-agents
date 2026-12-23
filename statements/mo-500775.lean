import Mathlib.Init

/-!
# The Precise Structure of the Centralizer Subgroup of an sl_2 in a Complex Simple Lie Algebra

Reference: MathOverflow #500775 (Springer-Steinberg, Collingwood-McGovern Ch. 6).

Let `g` be a complex simple Lie algebra, `G` the connected simply connected complex Lie group
with Lie algebra `g`, and `phi : sl_2 -> g` a Jacobson-Morozov homomorphism with `phi(E) = X`.
The centralizer `G^X` has Levi decomposition `G^X = G^phi ⋉ U^X` with reductive part `G^phi`
and connected unipotent radical `U^X`.

This formalization captures the complete structural theory of `G^phi` from first principles:
1. **Levi Decomposition & Central-Isogeny Exact Sequence**: The inclusion `G^phi -> G^X`
   induces an isomorphism `pi_0(G^phi) ≅ pi_0(G^X)`, and any central isogeny
   `1 -> Z -> G -> G_ad -> 1` induces an exact sequence
   `1 -> Z / (Z ∩ (G^phi)^0) -> pi_0(G^phi) -> pi_0(G_ad^phi) -> 1`.
2. **Type A_{N-1} (SL_N)**: For a partition `d = [(i_j, r_j)]` of `N` with `d_0 = gcd(i_j)`,
   the torsion subgroup of the character-lattice quotient `Z^k / Z * (i_1,...,i_k)`
   (Pontryagin dual to `pi_0(SL_N^phi)`) is constructively isomorphic to `Z / d_0 Z`, and
   the center `Z(SL_N) = mu_N` surjects onto `pi_0(SL_N^phi)` (so `pi_0(PGL_N^phi) = 1`).
3. **Type C_n (Sp_{2n})**: `Sp_{2n}^phi ≅ prod_{i odd} Sp_{r_i} × prod_{i even} O_{r_i}` has
   split component group `(Z/2Z)^a` (`a = #{even i : r_i > 0}`); the central involution `-I`
   lies in `(Sp_{2n}^phi)^0` iff all even parts have even multiplicity, and otherwise the
   adjoint component group `pi_0(PSp_{2n}^phi)` is constructively isomorphic to `(Z/2Z)^(a-1)`.
4. **Types B_n, D_n (SO_N and Spin_N)**:
   - `pi_0(SO_N^phi)` is the even-parity hyperplane `IsEvenVec` in `(Z/2Z)^b`, isomorphic to `(Z/2Z)^(b-1)`;
   - the spinor double-cover `pi_1`-criterion: `z_0 ∈ (Spin_N^phi)^0` iff some odd part has `r_i ≥ 2`;
   - when all odd parts have `r_i ≤ 1`, the concrete Clifford even 2-group `IsCliffEven` (order `2^b`)
     is a central `Z/2Z`-extension of the even-parity hyperplane with exact commutator
     `[x, y] = z_0^(|v ∩ w| mod 2)`, abelian iff `b ≤ 2`, non-split for all `b ≥ 2`,
     and contains a `Q_8` witness at `b = 3`.
5. **Reductive Centralizer Dimensions & Distinguished Orbits**: Exact dimension formulas for
   `g^phi` in types A, C, B/D and exact characterization of distinguished nilpotent orbits
   (`dim g^phi = 0`), linking B/D distinguished orbits directly to the finite Clifford regime.
-/

namespace OMA.S_mo_500775

/-! ### Part 1: Groups, Levi Decomposition, and Central-Isogeny Exact Sequence -/

/-- First-principles group structure. -/
structure Grp where
  G : Type
  mul : G → G → G
  one : G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-- Subgroup of `G`. -/
structure Subgrp (G : Grp) where
  mem : G.G → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- Normality of a subgroup `H` inside an ambient subgroup `K`. -/
def IsNormalIn {G : Grp} (K H : Subgrp G) : Prop :=
  (∀ {h}, H.mem h → K.mem h) ∧
  ∀ {k h}, K.mem k → H.mem h → H.mem (G.mul (G.mul k h) (G.inv k))

/-- Group homomorphism. -/
structure GrpHom (G H : Grp) where
  toFun : G.G → H.G
  map_mul : ∀ a b, toFun (G.mul a b) = H.mul (toFun a) (toFun b)

/-- Left coset equivalence `x⁻¹ y ∈ H`. -/
def SameCoset {G : Grp} (H : Subgrp G) (x y : G.G) : Prop :=
  H.mem (G.mul (G.inv x) y)

/-- Levi decomposition of a nilpotent centralizer `G = G^X = G^phi ⋉ U^X` with
    identity components `GX0 = (G^X)^0 = Gphi0 ⋉ U^X`. -/
structure LeviDecomp (G : Grp) where
  Gphi : Subgrp G
  UX : Subgrp G
  GX0 : Subgrp G
  Gphi0 : Subgrp G
  ux_normal : ∀ g u, UX.mem u → UX.mem (G.mul (G.mul g u) (G.inv g))
  disjoint : ∀ x, Gphi.mem x → UX.mem x → x = G.one
  factor : ∀ g, ∃ r u, Gphi.mem r ∧ UX.mem u ∧ g = G.mul r u
  gphi0_normal : IsNormalIn Gphi Gphi0
  gx0_char : ∀ g, GX0.mem g ↔ ∃ r u, Gphi0.mem r ∧ UX.mem u ∧ g = G.mul r u

/-- Central isogeny `1 -> Z -> G -> Gad -> 1`. -/
structure CentralIsogeny (G Gad : Grp) where
  pi : GrpHom G Gad
  surj : ∀ y, ∃ x, pi.toFun x = y
  Z : Subgrp G
  ker_eq : ∀ g, pi.toFun g = Gad.one ↔ Z.mem g
  central : ∀ z g, Z.mem z → G.mul z g = G.mul g z

/-! ### Part 2: Type A_{N-1} Determinant-Lattice Torsion -/

/-- Iterated gcd of a list of natural numbers. -/
def listGcd : List Nat → Nat
  | [] => 0
  | a :: as => Nat.gcd a (listGcd as)

/-- Partition sum `N = sum i_j * r_j`. -/
def partSum (parts : List (Nat × Nat)) : Nat :=
  (parts.map (fun p => p.1 * p.2)).foldr (· + ·) 0

/-- Part sizes `[i_1, ..., i_k]`. -/
def partSizes (parts : List (Nat × Nat)) : List Nat :=
  parts.map Prod.fst

/-- Valid nonempty partition for Type A: each part size `i ≥ 1` and multiplicity `r ≥ 1`. -/
def IsTypeAPart (parts : List (Nat × Nat)) : Prop :=
  parts ≠ [] ∧ ∀ p ∈ parts, 1 ≤ p.1 ∧ 1 ≤ p.2

/-- Congruence modulo `Z * vec` in `Z^k`. -/
def ModVec {k : Nat} (vec : Fin k → Nat) (a b : Fin k → Int) : Prop :=
  ∃ q : Int, ∀ j : Fin k, a j - b j = q * (vec j : Int)

/-- Torsion elements of `Z^k / (Z * vec)` (Pontryagin dual to `pi_0(SL_N^phi)`). -/
def IsTorsMod {k : Nat} (vec : Fin k → Nat) (a : Fin k → Int) : Prop :=
  ∃ m : Nat, 1 ≤ m ∧ ModVec vec (fun j => (m : Int) * a j) (fun _ => 0)

/-! ### Part 3: Type C_n Symplectic Partitions & Center Image -/

/-- Valid symplectic partition (Type C): odd parts have even multiplicity. -/
def IsSympPart (parts : List (Nat × Nat)) : Prop :=
  ∀ p ∈ parts, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 % 2 = 1 → p.2 % 2 = 0)

/-- Even-sized parts of a partition. -/
def evenParts (parts : List (Nat × Nat)) : List (Nat × Nat) :=
  parts.filter (fun p => p.1 % 2 == 0)

/-- Image of the central involution `-I ∈ Z(Sp_{2n})` in `pi_0(Sp_{2n}^phi) ≅ (Z/2Z)^a`. -/
def centerImgC (parts : List (Nat × Nat)) : Fin (evenParts parts).length → Bool :=
  fun j => ((evenParts parts).get j).2 % 2 == 1

/-- Componentwise XOR on `Fin n -> Bool`. -/
def vecXor {n : Nat} (u v : Fin n → Bool) : Fin n → Bool :=
  fun j => xor (u j) (v j)

/-! ### Part 4: Types B_n, D_n Orthogonal Partitions & Concrete Clifford 2-Group -/

/-- Valid orthogonal partition (Types B/D): even parts have even multiplicity. -/
def IsOrthPart (parts : List (Nat × Nat)) : Prop :=
  ∀ p ∈ parts, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ (p.1 % 2 = 0 → p.2 % 2 = 0)

/-- Odd-sized parts of a partition. -/
def oddParts (parts : List (Nat × Nat)) : List (Nat × Nat) :=
  parts.filter (fun p => p.1 % 2 == 1)

/-- Whether `pi_1((SO_N^phi)^0) -> pi_1(SO_N) = Z/2Z` is nontrivial (some odd part has `r_i ≥ 2`). -/
def spinPi1Nontrivial (parts : List (Nat × Nat)) : Bool :=
  (oddParts parts).any (fun p => decide (2 ≤ p.2))

/-- Auxiliary XOR over `0 .. n-1` of a Boolean function. -/
def xorFinAux : (n : Nat) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorFinAux n (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩))
                    (f ⟨n, Nat.lt_succ_self n⟩)

/-- Parity of Hamming weight of `v : Fin b -> Bool`. -/
def parityOf {b : Nat} (v : Fin b → Bool) : Bool :=
  xorFinAux b v

/-- Even-parity hyperplane predicate `parityOf v = false` (realizing `pi_0(SO_N^phi)`). -/
def IsEvenVec {b : Nat} (v : Fin b → Bool) : Prop :=
  parityOf v = false

/-- Bilinear Clifford 2-cocycle `beta(v, w) = #{(j, k) | k ≤ j ∧ v j ∧ w k} mod 2`. -/
def cliffBeta {b : Nat} (v w : Fin b → Bool) : Bool :=
  xorFinAux b (fun j => xorFinAux b (fun k => decide (k.val ≤ j.val) && v j && w k))

/-- Intersection-weight parity `|v ∩ w| mod 2`. -/
def interParity {b : Nat} (v w : Fin b → Bool) : Bool :=
  xorFinAux b (fun j => v j && w j)

/-- Underlying carrier `Bool × (Fin b -> Bool)` for the Clifford 2-group `Cl_{0,b}`. -/
def CliffElem (b : Nat) : Type :=
  Bool × (Fin b → Bool)

/-- Even Clifford subgroup predicate `IsCliffEven x ↔ IsEvenVec x.2`. -/
def IsCliffEven {b : Nat} (x : CliffElem b) : Prop :=
  IsEvenVec x.2

/-- Identity element of `CliffElem b`. -/
def cliffOne (b : Nat) : CliffElem b :=
  (false, fun _ => false)

/-- Central involution `z_0 = -1 ∈ ker(Spin_N -> SO_N)` in `CliffElem b`. -/
def cliffZ0 (b : Nat) : CliffElem b :=
  (true, fun _ => false)

/-- Multiplication in `CliffElem b`. -/
def cliffMul {b : Nat} (x y : CliffElem b) : CliffElem b :=
  (xor (xor x.1 y.1) (cliffBeta x.2 y.2), vecXor x.2 y.2)

/-- Inverse in `CliffElem b`. -/
def cliffInv {b : Nat} (x : CliffElem b) : CliffElem b :=
  (xor x.1 (cliffBeta x.2 x.2), x.2)

/-! ### Part 5: Exact Dimensions of `g^phi` and Distinguished Orbits -/

/-- Dimension of `sl_N^phi` for a Type A partition. -/
def dimA (parts : List (Nat × Nat)) : Nat :=
  ((parts.map (fun p => p.2 * p.2)).foldr (· + ·) 0) - 1

/-- Dimension of `sp_{2n}^phi` for a Type C partition. -/
def dimC (parts : List (Nat × Nat)) : Nat :=
  (parts.map (fun p =>
    if p.1 % 2 == 1 then p.2 * (p.2 + 1) / 2
    else p.2 * (p.2 - 1) / 2)).foldr (· + ·) 0

/-- Dimension of `so_N^phi` for a Type B/D partition. -/
def dimBD (parts : List (Nat × Nat)) : Nat :=
  (parts.map (fun p =>
    if p.1 % 2 == 1 then p.2 * (p.2 - 1) / 2
    else p.2 * (p.2 + 1) / 2)).foldr (· + ·) 0

/-! ### Main Theorem -/

/-- Complete structural characterization of the reductive centralizer `G^phi` of an `sl_2`-triple
    in a complex simple Lie group `G`:
    (1) Levi component-group isomorphism `pi_0(G^phi) ≅ pi_0(G^X)` and central-isogeny exact sequence;
    (2) Type A_{N-1}: `Tors(Z^k / Z * vec) ≅ Fin d` (`d = gcd(i_j)`) and surjectivity of `Z(SL_N)`;
    (3) Type C_n: center-inclusion criterion for `-I ∈ (Sp_{2n}^phi)^0` and exact quotient
        `pi_0(PSp_{2n}^phi) ≅ (Z/2Z)^(a-1)` when `-I ∉ (Sp_{2n}^phi)^0`;
    (4) Types B_n, D_n: `IsEvenVec ≅ (Z/2Z)^(b-1)`, spinor `pi_1`-lifting criterion, and full
        group/commutator/non-split/Q_8 structure of the even Clifford 2-group `IsCliffEven`;
    (5) Exact characterization of distinguished nilpotent orbits (`dim g^phi = 0`) in Types A, C, B/D
        and implication that every B/D distinguished orbit lies in the finite Clifford regime. -/
theorem main :
    -- Part 1: Levi decomposition & central-isogeny exact sequence
    (∀ (G : Grp) (L : LeviDecomp G),
      (∀ r, L.Gphi.mem r → (L.Gphi0.mem r ↔ L.GX0.mem r)) ∧
      (∀ r₁ r₂, L.Gphi.mem r₁ → L.Gphi.mem r₂ →
        (SameCoset L.Gphi0 r₁ r₂ ↔ SameCoset L.GX0 r₁ r₂)) ∧
      (∀ g, ∃ r, L.Gphi.mem r ∧ SameCoset L.GX0 g r)) ∧
    (∀ (G Gad : Grp) (I : CentralIsogeny G Gad)
       (Gphi Gphi0 : Subgrp G) (GadPhi0 : Subgrp Gad),
      IsNormalIn Gphi Gphi0 →
      (∀ z, I.Z.mem z → Gphi.mem z) →
      (∀ y, GadPhi0.mem y ↔ ∃ r, Gphi0.mem r ∧ I.pi.toFun r = y) →
      (∀ r, Gphi.mem r →
        (GadPhi0.mem (I.pi.toFun r) ↔ ∃ z, I.Z.mem z ∧ SameCoset Gphi0 r z)) ∧
      (∀ z, I.Z.mem z → (SameCoset Gphi0 z G.one ↔ Gphi0.mem z))) ∧
    -- Part 2: Type A_{N-1} determinant-lattice torsion ≅ Fin d & center surjectivity
    (∀ (parts : List (Nat × Nat)),
      IsTypeAPart parts →
      let k := parts.length
      let vec : Fin k → Nat := fun j => (parts.get j).1
      let d := listGcd (partSizes parts)
      1 ≤ d ∧
      (∃ (toFin : (Fin k → Int) → Fin d) (fromFin : Fin d → (Fin k → Int)),
        (∀ c, IsTorsMod vec (fromFin c)) ∧
        (∀ c, toFin (fromFin c) = c) ∧
        (∀ a b, ModVec vec a b → toFin a = toFin b) ∧
        (∀ a, IsTorsMod vec a → ModVec vec a (fromFin (toFin a))) ∧
        (∀ a b, (toFin (fun j => a j + b j)).val = ((toFin a).val + (toFin b).val) % d)) ∧
      (d ∣ partSum parts)) ∧
    -- Part 3: Type C_n center image & adjoint component group
    (∀ (parts : List (Nat × Nat)),
      IsSympPart parts →
      (centerImgC parts = (fun _ => false) ↔ ∀ p ∈ evenParts parts, p.2 % 2 = 0) ∧
      ((∃ p ∈ evenParts parts, p.2 % 2 = 1) →
        let a := (evenParts parts).length
        ∃ (q : (Fin a → Bool) → (Fin (a - 1) → Bool))
          (s : (Fin (a - 1) → Bool) → (Fin a → Bool)),
          (∀ u v, q (vecXor u v) = vecXor (q u) (q v)) ∧
          (∀ w, q (s w) = w) ∧
          (∀ v, q v = (fun _ => false) ↔ v = (fun _ => false) ∨ v = centerImgC parts))) ∧
    -- Part 4: Types B_n, D_n (SO_N^phi, spinor pi_1-criterion, and even Clifford 2-group)
    (∀ (b : Nat),
      (∃ (toH : (Fin b → Bool) → (Fin (b - 1) → Bool))
         (fromH : (Fin (b - 1) → Bool) → (Fin b → Bool)),
        (∀ u v, toH (vecXor u v) = vecXor (toH u) (toH v)) ∧
        (∀ w, IsEvenVec (fromH w)) ∧
        (∀ v, IsEvenVec v → fromH (toH v) = v) ∧
        (∀ w, toH (fromH w) = w)) ∧
      (IsCliffEven (cliffOne b) ∧ IsCliffEven (cliffZ0 b) ∧
       (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → IsCliffEven (cliffMul x y)) ∧
       (∀ x : CliffElem b, IsCliffEven x → IsCliffEven (cliffInv x))) ∧
      (∀ x y z : CliffElem b, cliffMul (cliffMul x y) z = cliffMul x (cliffMul y z)) ∧
      (∀ x : CliffElem b, cliffMul (cliffOne b) x = x ∧ cliffMul x (cliffOne b) = x) ∧
      (∀ x : CliffElem b, cliffMul (cliffInv x) x = cliffOne b ∧ cliffMul x (cliffInv x) = cliffOne b) ∧
      (cliffZ0 b ≠ cliffOne b ∧ cliffMul (cliffZ0 b) (cliffZ0 b) = cliffOne b ∧
       ∀ x : CliffElem b, cliffMul (cliffZ0 b) x = cliffMul x (cliffZ0 b)) ∧
      (∀ x y : CliffElem b, (cliffMul x y).2 = vecXor x.2 y.2) ∧
      (∀ v : Fin b → Bool, IsEvenVec v → ∃ x : CliffElem b, IsCliffEven x ∧ x.2 = v) ∧
      (∀ x : CliffElem b, x.2 = (fun _ => false) ↔ x = cliffOne b ∨ x = cliffZ0 b) ∧
      (∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y →
        cliffMul x y =
          if interParity x.2 y.2 then cliffMul (cliffZ0 b) (cliffMul y x)
          else cliffMul y x) ∧
      ((∀ x y : CliffElem b, IsCliffEven x → IsCliffEven y → cliffMul x y = cliffMul y x) ↔ b ≤ 2) ∧
      (2 ≤ b → ¬ ∃ s : (Fin b → Bool) → CliffElem b,
        (∀ v, IsEvenVec v → (s v).2 = v) ∧
        (∀ u v, IsEvenVec u → IsEvenVec v → s (vecXor u v) = cliffMul (s u) (s v)))) ∧
    (∃ x y : CliffElem 3,
      IsCliffEven x ∧ IsCliffEven y ∧
      cliffMul x x = cliffZ0 3 ∧
      cliffMul y y = cliffZ0 3 ∧
      cliffMul (cliffMul x y) (cliffMul x y) = cliffZ0 3 ∧
      cliffMul x y = cliffMul (cliffZ0 3) (cliffMul y x)) ∧
    (∀ (parts : List (Nat × Nat)),
      spinPi1Nontrivial parts = true ↔ ∃ p ∈ oddParts parts, 2 ≤ p.2) ∧
    -- Part 5: Exact distinguished orbit criteria (dim g^phi = 0) in Types A, C, B/D
    (∀ (parts : List (Nat × Nat)),
      (IsTypeAPart parts → (dimA parts = 0 ↔ ∃ n, parts = [(n, 1)] ∧ 1 ≤ n)) ∧
      (IsSympPart parts → (dimC parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 0 ∧ p.2 = 1)) ∧
      (IsOrthPart parts → (dimBD parts = 0 ↔ ∀ p ∈ parts, p.1 % 2 = 1 ∧ p.2 = 1)) ∧
      (IsOrthPart parts → dimBD parts = 0 → spinPi1Nontrivial parts = false)) := by
  sorry

end OMA.S_mo_500775
