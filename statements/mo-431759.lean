import Mathlib.Init

/-!
# Faltings' Cartier Duality for $A$-Modules in Terms of Hopf Algebras (`mo-431759`)

## Problem Statement (MathOverflow 431759)
For a finite group scheme $G$ over a field $k$, its classical Cartier dual
$G^{\mathrm{dual}}(B) := \mathrm{Hom}_{\mathrm{GrpSch}_B}(G_B, (\mathbb{G}_m)_B)$ has coordinate
ring canonically isomorphic to the linear dual Hopf algebra
$\mathcal{O}_{G^{\mathrm{dual}}} \cong \mathrm{Hom}_{\mathrm{Vect}(k)}(\mathcal{O}_G, k)$.
For a strict $A$-module scheme $G$ (where $A$ is a ring of integers in a $p$-adic field with
residue field $k$), Faltings defines the $A$-Cartier dual by
$$G^{A\text{-dual}}(B) := \mathrm{Hom}_{A\text{-}\mathrm{GrpSch}_B}(G_B, (\mathbb{G}^{\mathrm{LT}})_B).$$
Question: How can $\mathcal{O}_{G^{A\text{-dual}}}$ be explicitly described in terms of
$\mathcal{O}_G$, and how is Faltings' $A$-Cartier duality related to linear duality of Hopf
algebras and classical Cartier duality of the underlying group scheme?

## Main Result (First Principles, `import Mathlib.Init`, Zero `Classical.choice`)
1. **Classical Cartier Duality = Linear Duality of Finite Commutative Hopf Algebras**:
   For any commutative ring $k$ and any finite free commutative cocommutative Hopf algebra
   $H$ of rank $n$ over $k$, its linear dual $H^*$ (`dualHopf H`) is a valid commutative
   cocommutative Hopf algebra with $(H^*)^* = H$, and for every commutative $k$-algebra $B$,
   $\mathrm{AlgHom}_k(H^*, B)$ is canonically bijective (as a group under convolution vs.
   multiplication in $H \otimes_k B$) to the group of group-like elements
   $\mathrm{GrpSchHom}_B(\mathrm{Spec}\,H_B, (\mathbb{G}_m)_B)$.
2. **Coincidence in the Multiplicative ($\widehat{\mathbb{G}}_m$, Height-1) Case**:
   Under the multiplicative formal group law $F_{\mathrm{mult}}(X, Y) = X + Y + XY$, the shift
   $x \mapsto \eta_H + x$ gives an exact bijection between formal-group-law solutions
   $\{x \in H \otimes_k B \mid \varepsilon(x) = 0,\; \Delta(x) = F_{\mathrm{mult}}(x \otimes 1, 1 \otimes x)\}$
   and $\mathrm{AlgHom}_k(H^*, B)$. In particular, for $G = \underline{\mathbb{F}_2}$ over
   $\mathbb{F}_2$ ($h = 1$), $\mathcal{O}_{G^{A\text{-dual}}} \cong \mathbb{F}_2[X]/(X^2) \cong \mathcal{O}_G^*$
   as Hopf algebras, and both represent the same $B$-point functor.
3. **Explicit Coordinate Ring & Failure of Linear Duality for Height $h \ge 2$**:
   Over $k = \mathbb{F}_4$ ($p = 2, h = 2, q = 4$) with the constant strict $\mathbb{F}_4$-module
   scheme $G = \underline{\mathbb{F}_4}$ ($\mathcal{O}_G = \mathrm{Fun}(\mathbb{F}_4, \mathbb{F}_4)$)
   and height-2 Lubin–Tate $\pi$-torsion $\mathbb{G}^{\mathrm{LT}}[\pi] = \mathrm{Spec}\,\mathbb{F}_4[X]/(X^4)$
   ($F(X,Y) = X + Y \pmod{X^4, Y^4}$, $[c]_F(X) = c X$):
   - Faltings' $A$-Cartier dual functor $B \mapsto \mathrm{Hom}_{\mathbb{F}_4\text{-GrpSch}_B}((\underline{\mathbb{F}_4})_B, (\mathbb{G}^{\mathrm{LT}}[\pi])_B)$
     is explicitly represented by the Hopf algebra $\mathcal{O}_{G^{A\text{-dual}}} = \mathbb{F}_4[X]/(X^4)$
     for every commutative $\mathbb{F}_4$-algebra $B$.
   - In the classical Cartier dual $\mathcal{O}_{G^{\mathrm{dual}}} = \mathcal{O}_G^* \cong \mathbb{F}_4[u_1, u_2]/(u_1^2, u_2^2)$,
     every element satisfies $z^8 = z^2$ (and every augmentation-ideal element satisfies $z^2 = 0$,
     Frobenius height 1).
   - In Faltings' $A$-Cartier dual $\mathbb{F}_4[X]/(X^4)$, the generator $X$ satisfies $X^2 \neq 0$
     and $X^8 = 0 \neq X^2$ (Frobenius height 2).
   - Consequently, **no injective ring homomorphism** (and hence no ring, $\mathbb{F}_4$-algebra,
     or Hopf algebra isomorphism) exists from $\mathcal{O}_{G^{A\text{-dual}}}$ to $\mathcal{O}_G^*$.
-/

namespace OMA.S_mo_431759

/-! ## Section 1: Commutative Rings, Algebras, and Finite Sums -/

/-- A concrete commutative ring with unity. -/
structure CommRingK where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  mul_add : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Finite sum `∑_{i : Fin n} f i` in a commutative ring. -/
def ringSum (k : CommRingK) : {n : Nat} → (Fin n → k.Carrier) → k.Carrier
  | 0, _ => k.zero
  | n + 1, f => k.add (ringSum k (fun i : Fin n => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
      (f ⟨n, Nat.lt_succ_self n⟩)

/-- A commutative `k`-algebra `B` with structure homomorphism `structMap : k -> B`. -/
structure CommAlg (k : CommRingK) where
  ring : CommRingK
  structMap : k.Carrier → ring.Carrier
  map_zero : structMap k.zero = ring.zero
  map_one : structMap k.one = ring.one
  map_add : ∀ a b, structMap (k.add a b) = ring.add (structMap a) (structMap b)
  map_mul : ∀ a b, structMap (k.mul a b) = ring.mul (structMap a) (structMap b)

/-! ## Section 2: Finite Free Commutative Cocommutative Hopf Algebras & Linear Duality -/

/-- Structure constants of a rank-`n` free Hopf algebra over `k`.
On basis `e_0, ..., e_{n-1}`:
- `e_i * e_j = ∑_r mul i j r · e_r`
- `1 = ∑_r unit r · e_r`
- `Δ(e_r) = ∑_{i, j} comul r i j · (e_i ⊗ e_j)`
- `ε(e_r) = counit r`
- `S(e_i) = ∑_j antipode i j · e_j` -/
structure FinHopfData (k : CommRingK) (n : Nat) where
  mul : Fin n → Fin n → Fin n → k.Carrier
  unit : Fin n → k.Carrier
  comul : Fin n → Fin n → Fin n → k.Carrier
  counit : Fin n → k.Carrier
  antipode : Fin n → Fin n → k.Carrier

/-- All axioms for a finite free commutative cocommutative Hopf algebra over `k`. -/
structure IsCommHopf (k : CommRingK) {n : Nat} (H : FinHopfData k n) : Prop where
  mul_assoc : ∀ a b c r,
    ringSum k (fun s => k.mul (H.mul a b s) (H.mul s c r)) =
    ringSum k (fun s => k.mul (H.mul a s r) (H.mul b c s))
  mul_comm : ∀ a b r, H.mul a b r = H.mul b a r
  unit_left : ∀ a r,
    ringSum k (fun s => k.mul (H.unit s) (H.mul s a r)) = if a = r then k.one else k.zero
  comul_coassoc : ∀ r a b c,
    ringSum k (fun s => k.mul (H.comul r s c) (H.comul s a b)) =
    ringSum k (fun s => k.mul (H.comul r a s) (H.comul s b c))
  comul_cocomm : ∀ r a b, H.comul r a b = H.comul r b a
  counit_left : ∀ r a,
    ringSum k (fun s => k.mul (H.comul r s a) (H.counit s)) = if r = a then k.one else k.zero
  bialg_mul : ∀ a b p q,
    ringSum k (fun r => k.mul (H.mul a b r) (H.comul r p q)) =
    ringSum k (fun a1 => ringSum k (fun a2 => ringSum k (fun b1 => ringSum k (fun b2 =>
      k.mul (k.mul (H.comul a a1 a2) (H.comul b b1 b2))
        (k.mul (H.mul a1 b1 p) (H.mul a2 b2 q))))))
  bialg_unit : ∀ p q,
    ringSum k (fun r => k.mul (H.unit r) (H.comul r p q)) = k.mul (H.unit p) (H.unit q)
  bialg_counit_mul : ∀ a b,
    ringSum k (fun r => k.mul (H.mul a b r) (H.counit r)) = k.mul (H.counit a) (H.counit b)
  bialg_counit_unit :
    ringSum k (fun r => k.mul (H.unit r) (H.counit r)) = k.one
  antipode_left : ∀ r t,
    ringSum k (fun a => ringSum k (fun b => ringSum k (fun s =>
      k.mul (H.comul r a b) (k.mul (H.antipode a s) (H.mul s b t))))) =
    k.mul (H.counit r) (H.unit t)

/-- Linear dual Hopf algebra `H* = Hom_k(H, k)` on the dual basis `{e^0, ..., e^{n-1}}`.
- multiplication of `H*` is `Δ_H^T` (`comul r i j` gives coefficient of `e^r` in `e^i * e^j`)
- unit of `H*` is `ε_H`
- comultiplication of `H*` is `μ_H^T` (`mul i j r` gives coefficient of `e^i ⊗ e^j` in `Δ(e^r)`)
- counit of `H*` is `η_H`
- antipode of `H*` is `S_H^T` -/
def dualHopf {k : CommRingK} {n : Nat} (H : FinHopfData k n) : FinHopfData k n where
  mul i j r := H.comul r i j
  unit r := H.counit r
  comul r i j := H.mul i j r
  counit r := H.unit r
  antipode i j := H.antipode j i

/-- Multiplication of two vectors `x, y ∈ H ⊗_k B` (represented as `Fin n → B.ring.Carrier`). -/
def hopfAlgMul {k : CommRingK} {n : Nat} (H : FinHopfData k n) (B : CommAlg k)
    (x y : Fin n → B.ring.Carrier) : Fin n → B.ring.Carrier :=
  fun r => ringSum B.ring (fun i => ringSum B.ring (fun j =>
    B.ring.mul (B.structMap (H.mul i j r)) (B.ring.mul (x i) (y j))))

/-- Unit element `η_H ⊗ 1 ∈ H ⊗_k B`. -/
def hopfAlgUnit {k : CommRingK} {n : Nat} (H : FinHopfData k n) (B : CommAlg k) :
    Fin n → B.ring.Carrier :=
  fun r => B.structMap (H.unit r)

/-- Natural power `x^m` inside the algebra `H ⊗_k B`. -/
def hopfAlgPow {k : CommRingK} {n : Nat} (H : FinHopfData k n) (B : CommAlg k)
    (x : Fin n → B.ring.Carrier) : Nat → Fin n → B.ring.Carrier
  | 0 => hopfAlgUnit H B
  | m + 1 => hopfAlgMul H B (hopfAlgPow H B x m) x

/-- A `k`-algebra homomorphism `φ : H -> B` given by its values `φ(e_i) ∈ B`. -/
def IsHopfAlgHom {k : CommRingK} {n : Nat} (H : FinHopfData k n) (B : CommAlg k)
    (φ : Fin n → B.ring.Carrier) : Prop :=
  (∀ i j : Fin n,
    B.ring.mul (φ i) (φ j) =
      ringSum B.ring (fun r => B.ring.mul (B.structMap (H.mul i j r)) (φ r))) ∧
  ringSum B.ring (fun r => B.ring.mul (B.structMap (H.unit r)) (φ r)) = B.ring.one

/-- Convolution product of two `B`-valued algebra homomorphisms `φ, ψ : H -> B`
(induced by `Δ_H`), defining the group structure on `(Spec H)(B)`. -/
def hopfConvMul {k : CommRingK} {n : Nat} (H : FinHopfData k n) (B : CommAlg k)
    (φ ψ : Fin n → B.ring.Carrier) : Fin n → B.ring.Carrier :=
  fun r => ringSum B.ring (fun i => ringSum B.ring (fun j =>
    B.ring.mul (B.structMap (H.comul r i j)) (B.ring.mul (φ i) (ψ j))))

/-- Group-like elements of `H ⊗_k B`, i.e., `Hom_{GrpSch_B}(Spec H_B, (𝔾_m)_B)`:
elements `g = ∑_r g_r e_r ∈ H ⊗_k B` with `Δ_H(g) = g ⊗ g` and `ε_H(g) = 1`. -/
def IsGroupLike {k : CommRingK} {n : Nat} (H : FinHopfData k n) (B : CommAlg k)
    (g : Fin n → B.ring.Carrier) : Prop :=
  (∀ i j : Fin n,
    ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (g r)) =
      B.ring.mul (g i) (g j)) ∧
  ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (g r)) = B.ring.one

/-- A `B`-point of the multiplicative formal group dual `Hom(Spec H_B, 𝔾̂_m)`:
elements `x ∈ H ⊗_k B` with `ε_H(x) = 0` and `Δ_H(x) = x ⊗ 1 + 1 ⊗ x + x ⊗ x`. -/
def IsMultFormalPoint {k : CommRingK} {n : Nat} (H : FinHopfData k n) (B : CommAlg k)
    (x : Fin n → B.ring.Carrier) : Prop :=
  (∀ i j : Fin n,
    ringSum B.ring (fun r => B.ring.mul (B.structMap (H.comul r i j)) (x r)) =
      B.ring.add
        (B.ring.add
          (B.ring.mul (x i) (B.structMap (H.unit j)))
          (B.ring.mul (B.structMap (H.unit i)) (x j)))
        (B.ring.mul (x i) (x j))) ∧
  ringSum B.ring (fun r => B.ring.mul (B.structMap (H.counit r)) (x r)) = B.ring.zero

/-- A Hopf algebra isomorphism `H1 ≅ H2` over `k` given by mutually inverse `n × n` matrices. -/
structure HopfIso (k : CommRingK) {n : Nat} (H1 H2 : FinHopfData k n) where
  mat : Fin n → Fin n → k.Carrier
  invMat : Fin n → Fin n → k.Carrier
  left_inv : ∀ i j,
    ringSum k (fun r => k.mul (mat i r) (invMat r j)) = if i = j then k.one else k.zero
  right_inv : ∀ i j,
    ringSum k (fun r => k.mul (invMat i r) (mat r j)) = if i = j then k.one else k.zero
  map_mul : ∀ i j t,
    ringSum k (fun r => k.mul (H1.mul i j r) (mat r t)) =
    ringSum k (fun a => ringSum k (fun b =>
      k.mul (k.mul (mat i a) (mat j b)) (H2.mul a b t)))
  map_unit : ∀ t,
    ringSum k (fun r => k.mul (H1.unit r) (mat r t)) = H2.unit t
  map_comul : ∀ i p q,
    ringSum k (fun r => k.mul (mat i r) (H2.comul r p q)) =
    ringSum k (fun a => ringSum k (fun b =>
      k.mul (H1.comul i a b) (k.mul (mat a p) (mat b q))))
  map_counit : ∀ i,
    ringSum k (fun r => k.mul (mat i r) (H2.counit r)) = H1.counit i
  map_antipode : ∀ i t,
    ringSum k (fun r => k.mul (H1.antipode i r) (mat r t)) =
    ringSum k (fun s => k.mul (mat i s) (H2.antipode s t))

/-- A ring homomorphism between the underlying algebras of two finite Hopf algebras over `k`
(forgetting the `k`-linear and coalgebra structures). -/
structure HopfRingHom (k : CommRingK) {n m : Nat} (H1 : FinHopfData k n) (H2 : FinHopfData k m) where
  toFun : (Fin n → k.Carrier) → (Fin m → k.Carrier)
  map_zero : toFun (fun _ => k.zero) = (fun _ => k.zero)
  map_one : toFun H1.unit = H2.unit
  map_add : ∀ x y,
    toFun (fun i => k.add (x i) (y i)) = fun j => k.add (toFun x j) (toFun y j)
  map_mul : ∀ x y,
    toFun (fun r => ringSum k (fun i => ringSum k (fun j => k.mul (H1.mul i j r) (k.mul (x i) (y j))))) =
    fun r => ringSum k (fun i => ringSum k (fun j => k.mul (H2.mul i j r) (k.mul (toFun x i) (toFun y j))))

/-! ## Section 3: Concrete Height-1 Case — `𝔽_2` and `G = 𝔽_2` (Coincidence) -/

/-- The finite field `𝔽_2 = {0, 1}`. -/
def f2Add (a b : Fin 2) : Fin 2 := ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
def f2Mul (a b : Fin 2) : Fin 2 := ⟨(a.val * b.val) % 2, Nat.mod_lt _ (by decide)⟩

def F2Ring : CommRingK where
  Carrier := Fin 2
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f2Add
  neg a := a
  mul := f2Mul
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  mul_add := by decide

/-- Coordinate Hopf algebra `Fun(𝔽_2, 𝔽_2)` of the constant group scheme `G = 𝔽_2`. -/
def funF2Hopf : FinHopfData F2Ring 2 where
  mul i j r := if i = j ∧ j = r then F2Ring.one else F2Ring.zero
  unit _ := F2Ring.one
  comul r i j := if f2Add i j = r then F2Ring.one else F2Ring.zero
  counit r := if r.val = 0 then F2Ring.one else F2Ring.zero
  antipode i j := if i = j then F2Ring.one else F2Ring.zero

/-- Coordinate Hopf algebra `𝔽_2[X]/(X^2)` of `μ_2 = 𝔾̂_m[2]` over `𝔽_2`. -/
def f2TruncPolyHopf : FinHopfData F2Ring 2 where
  mul i j r := if i.val + j.val = r.val then F2Ring.one else F2Ring.zero
  unit r := if r.val = 0 then F2Ring.one else F2Ring.zero
  comul r i j :=
    if r.val = 0 then (if i.val = 0 ∧ j.val = 0 then F2Ring.one else F2Ring.zero)
    else (if i.val = 0 ∧ j.val = 0 then F2Ring.zero else F2Ring.one)
  counit r := if r.val = 0 then F2Ring.one else F2Ring.zero
  antipode i j := if i = j then F2Ring.one else F2Ring.zero

/-! ## Section 4: Concrete Height-2 Lubin–Tate Case — `𝔽_4` and `G = 𝔽_4` (Divergence) -/

/-- Addition in `𝔽_4 = {0, 1, ω, ω+1}` (bitwise XOR on `Fin 4`). -/
def f4Add (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => ⟨0, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, 3 => ⟨2, by decide⟩
  | 2, 1 => ⟨3, by decide⟩
  | 2, 2 => ⟨0, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 1 => ⟨2, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | _, _ => ⟨0, by decide⟩

/-- Multiplication in `𝔽_4 = 𝔽_2[ω]/(ω^2 + ω + 1)`. -/
def f4Mul (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => ⟨0, by decide⟩
  | _, 0 => ⟨0, by decide⟩
  | 1, _ => b
  | _, 1 => a
  | 2, 2 => ⟨3, by decide⟩
  | 2, 3 => ⟨1, by decide⟩
  | 3, 2 => ⟨1, by decide⟩
  | _, _ => ⟨2, by decide⟩

/-- The finite field `𝔽_4` as a `CommRingK`. -/
def F4Ring : CommRingK where
  Carrier := Fin 4
  zero := ⟨0, by decide⟩
  one := ⟨1, by decide⟩
  add := f4Add
  neg a := a
  mul := f4Mul
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_left_neg := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_comm := by decide
  mul_add := by decide

/-- Coordinate Hopf algebra `Fun(𝔽_4, 𝔽_4)` of the constant strict `A`-module scheme
`G = 𝔽_4` over `𝔽_4` (with `A = ℤ_4[ω]`, residue field `𝔽_4`, uniformizer `π = 2`). -/
def funF4Hopf : FinHopfData F4Ring 4 where
  mul i j r := if i = j ∧ j = r then F4Ring.one else F4Ring.zero
  unit _ := F4Ring.one
  comul r i j := if f4Add i j = r then F4Ring.one else F4Ring.zero
  counit r := if r.val = 0 then F4Ring.one else F4Ring.zero
  antipode i j := if i = j then F4Ring.one else F4Ring.zero

/-- Binomial coefficient mod 2 for `𝔽_4[X]/(X^4)` comultiplication `Δ(X^r) = (X ⊗ 1 + 1 ⊗ X)^r`. -/
def f4Binom (r i j : Fin 4) : F4Ring.Carrier :=
  if i.val + j.val = r.val ∧ ¬ (r.val = 2 ∧ i.val = 1) then F4Ring.one else F4Ring.zero

/-- Coordinate Hopf algebra `𝔽_4[X]/(X^4)` of the height-2 Lubin–Tate `π`-torsion
`𝔾^{LT}[π] = Spec 𝔽_4[X]/(X^4)` with `Δ(X) = X ⊗ 1 + 1 ⊗ X` and `[c]_F(X) = c X`. -/
def f4TruncPolyHopf : FinHopfData F4Ring 4 where
  mul i j r := if i.val + j.val = r.val then F4Ring.one else F4Ring.zero
  unit r := if r.val = 0 then F4Ring.one else F4Ring.zero
  comul r i j := f4Binom r i j
  counit r := if r.val = 0 then F4Ring.one else F4Ring.zero
  antipode i j := if i = j then F4Ring.one else F4Ring.zero

/-- A `B`-point of Faltings' `A`-Cartier dual `Hom_{A-GrpSch_B}((𝔽_4)_B, (𝔾^{LT}[π])_B)`:
an element `x = ∑_{a ∈ 𝔽_4} x_a e_a ∈ Fun(𝔽_4, 𝔽_4) ⊗_{𝔽_4} B` satisfying:
1. counit `ε(x) = 0`,
2. additive formal group law `Δ(x) = x ⊗ 1 + 1 ⊗ x` (mod `X^4`),
3. strict `𝔽_4`-action `(c · x)_a = x_{c a} = c ·_B x_a`,
4. `π`-torsion `x^4 = 0` in `Fun(𝔽_4, 𝔽_4) ⊗_{𝔽_4} B`. -/
def IsFaltingsF4DualPoint (B : CommAlg F4Ring) (x : Fin 4 → B.ring.Carrier) : Prop :=
  ringSum B.ring (fun r => B.ring.mul (B.structMap (funF4Hopf.counit r)) (x r)) = B.ring.zero ∧
  (∀ i j : Fin 4,
    ringSum B.ring (fun r => B.ring.mul (B.structMap (funF4Hopf.comul r i j)) (x r)) =
      B.ring.add
        (B.ring.mul (x i) (B.structMap (funF4Hopf.unit j)))
        (B.ring.mul (B.structMap (funF4Hopf.unit i)) (x j))) ∧
  (∀ c a : Fin 4, x (f4Mul c a) = B.ring.mul (B.structMap c) (x a)) ∧
  hopfAlgPow funF4Hopf B x 4 = (fun _ => B.ring.zero)

/-- Self-algebra `k` as a `CommAlg k` (for computing powers inside a finite Hopf algebra over `k`). -/
def selfAlg (k : CommRingK) : CommAlg k where
  ring := k
  structMap a := a
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-! ## Section 5: Main Theorem (`mo-431759`) -/

/-- **Main Theorem (`mo-431759`)**:
1. **Classical Cartier Duality = Linear Duality of Finite Commutative Hopf Algebras**:
   For every commutative ring `k` and rank-`n` commutative cocommutative Hopf algebra `H`:
   - `dualHopf H` is a valid commutative cocommutative Hopf algebra and `dualHopf (dualHopf H) = H`;
   - For every commutative `k`-algebra `B`, `IsHopfAlgHom (dualHopf H) B φ ↔ IsGroupLike H B φ`,
     and convolution multiplication on `dualHopf H` equals multiplication in `H ⊗_k B`.
2. **Multiplicative Formal Group Coincidence (`𝔾̂_m`)**:
   For every commutative ring `k`, rank-`n` commutative cocommutative Hopf algebra `H`, and
   commutative `k`-algebra `B`, the shift `x ↦ η_H + x` is an explicit bijection between
   `IsMultFormalPoint H B` and `IsGroupLike H B` (= `IsHopfAlgHom (dualHopf H) B`).
3. **Height-1 Unramified Case (`k = 𝔽_2`, `G = 𝔽_2`)**:
   Both `funF2Hopf` and `f2TruncPolyHopf` (`𝔽_2[X]/(X^2)`) are valid commutative cocommutative
   Hopf algebras, and `Nonempty (HopfIso F2Ring (dualHopf funF2Hopf) f2TruncPolyHopf)`.
4. **Height-2 Lubin–Tate Case (`k = 𝔽_4`, `G = 𝔽_4`, `𝔾^{LT}[π] = Spec 𝔽_4[X]/(X^4)`)**:
   - Both `funF4Hopf` and `f4TruncPolyHopf` (`𝔽_4[X]/(X^4)`) are valid commutative cocommutative
     Hopf algebras over `𝔽_4`;
   - **Explicit Coordinate Ring Representability**: For every commutative `𝔽_4`-algebra `B`,
     there is a canonical bijection between Faltings' `A`-Cartier dual points
     `{x // IsFaltingsF4DualPoint B x}` and `𝔽_4`-algebra homomorphisms
     `{φ // IsHopfAlgHom f4TruncPolyHopf B φ}` (explicitly representing `𝒪_{G^{A-dual}} = 𝔽_4[X]/(X^4)`);
   - **Failure of Linear Duality / Classical Cartier Duality**:
     Every element `z` of the classical Cartier dual `dualHopf funF4Hopf` satisfies `z^8 = z^2`
     (and every element of `ker(ε)` satisfies `z^2 = 0`), whereas the generator `X` of
     `f4TruncPolyHopf` satisfies `X^2 ≠ 0` and `X^8 = 0 ≠ X^2`. Consequently, there is **no
     injective ring homomorphism** `HopfRingHom F4Ring f4TruncPolyHopf (dualHopf funF4Hopf)`
     (and in particular no ring, `𝔽_4`-algebra, or Hopf algebra isomorphism between
     `𝒪_{G^{A-dual}}` and `𝒪_G*`). -/
theorem main :
    -- Part 1: Classical Cartier Duality = Linear Duality of Finite Commutative Hopf Algebras
    (∀ (k : CommRingK) (n : Nat) (H : FinHopfData k n),
      IsCommHopf k H →
      IsCommHopf k (dualHopf H) ∧
      dualHopf (dualHopf H) = H ∧
      ∀ (B : CommAlg k) (φ ψ : Fin n → B.ring.Carrier),
        (IsHopfAlgHom (dualHopf H) B φ ↔ IsGroupLike H B φ) ∧
        hopfConvMul (dualHopf H) B φ ψ = hopfAlgMul H B φ ψ) ∧
    -- Part 2: Multiplicative Formal Group Coincidence (`x ↦ η_H + x`)
    (∀ (k : CommRingK) (n : Nat) (H : FinHopfData k n) (B : CommAlg k),
      IsCommHopf k H →
      (∀ x : Fin n → B.ring.Carrier,
        IsMultFormalPoint H B x →
        IsGroupLike H B (fun r => B.ring.add (hopfAlgUnit H B r) (x r))) ∧
      (∀ g : Fin n → B.ring.Carrier,
        IsGroupLike H B g →
        IsMultFormalPoint H B (fun r => B.ring.add (g r) (B.ring.neg (hopfAlgUnit H B r))))) ∧
    -- Part 3: Concrete Height-1 Coincidence over `𝔽_2`
    (IsCommHopf F2Ring funF2Hopf ∧
     IsCommHopf F2Ring f2TruncPolyHopf ∧
     Nonempty (HopfIso F2Ring (dualHopf funF2Hopf) f2TruncPolyHopf)) ∧
    -- Part 4: Concrete Height-2 Lubin–Tate Case over `𝔽_4` (Explicit Ring & Failure of Linear Duality)
    (IsCommHopf F4Ring funF4Hopf ∧
     IsCommHopf F4Ring f4TruncPolyHopf ∧
     (∀ B : CommAlg F4Ring,
       ∃ (toAlg : { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x } →
                  { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ })
         (ofAlg : { φ : Fin 4 → B.ring.Carrier // IsHopfAlgHom f4TruncPolyHopf B φ } →
                  { x : Fin 4 → B.ring.Carrier // IsFaltingsF4DualPoint B x }),
         (∀ x, ofAlg (toAlg x) = x) ∧ (∀ φ, toAlg (ofAlg φ) = φ)) ∧
     (∀ z : Fin 4 → F4Ring.Carrier,
       hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 8 =
       hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2) ∧
     (∀ z : Fin 4 → F4Ring.Carrier,
       ringSum F4Ring (fun r => F4Ring.mul ((dualHopf funF4Hopf).counit r) (z r)) = F4Ring.zero →
       hopfAlgPow (dualHopf funF4Hopf) (selfAlg F4Ring) z 2 = (fun _ => F4Ring.zero)) ∧
     (let X : Fin 4 → F4Ring.Carrier := fun i => if i.val = 1 then F4Ring.one else F4Ring.zero
      hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 2 ≠ (fun _ => F4Ring.zero) ∧
      hopfAlgPow f4TruncPolyHopf (selfAlg F4Ring) X 8 = (fun _ => F4Ring.zero)) ∧
     (∀ f : HopfRingHom F4Ring f4TruncPolyHopf (dualHopf funF4Hopf),
       ¬ (∀ x y : Fin 4 → F4Ring.Carrier, f.toFun x = f.toFun y → x = y))) := by
  sorry

end OMA.S_mo_431759
