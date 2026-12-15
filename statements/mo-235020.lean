import Mathlib.Algebra.Field.Defs

namespace OMA.S_mo_235020

/-!
# Self-Dual Conformal Vertex Algebras and the Formula for `Y(u, z) u*` (mo-235020)

This file formalizes both the general Frenkel-Huang-Lepowsky (FHL) adjoint formula
for `Y(u, z) u*` in an arbitrary self-dual conformal vertex algebra `(V, Y, 1, omega)`
over a field `K` of characteristic zero, and the explicit closed-form Frenkel-Kac /
Schur polynomial expansion for `Y(e^alpha, z) e^{-alpha}` in the lattice vertex
algebra `V_L` associated to any positive definite even unimodular lattice `L`
(witnessed concretely by the rank-8 `E_8` lattice).
-/

/-- A field `K` has characteristic zero if every positive natural number is nonzero in `K`. -/
def CharZeroK (K : Type) [Field K] : Prop :=
  ∀ n : Nat, ((n + 1 : Nat) : K) ≠ 0

/-- Factorial of a natural number. -/
def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

/-- Alternating sign `(-1)^n` in a field `K`. -/
def signPow (K : Type) [Field K] : Nat → K
  | 0 => 1
  | n + 1 => -signPow K n

/-- Finite sum over `Fin n` in a field `K`. -/
def sumFin {K : Type} [Field K] : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

/-- Finite sum over `Fin n` in `Int`. -/
def sumFinInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f i.castSucc) + f (Fin.last n)

/-- Parity sign `(-1)^e` in `Int`. -/
def intSignPow (e : Int) : Int :=
  if e % 2 = 0 then 1 else -1

/-! ## Part 1: Self-Dual Conformal Vertex Algebras -/

/-- An `Nat`-graded `K`-vector space `V = ⨁_{n ≥ 0} V_n`. -/
structure GradedVecSpace (K : Type) [Field K] where
  piece : Nat → Type
  zero : ∀ n, piece n
  add : ∀ {n}, piece n → piece n → piece n
  smul : ∀ {n}, K → piece n → piece n

/-- A `K`-linear functional on the weight-`n` homogeneous piece `V_n`. -/
structure LinFunctional {K : Type} [Field K] (V : GradedVecSpace K) (n : Nat) where
  toFun : V.piece n → K
  map_zero : toFun (V.zero n) = 0
  map_add : ∀ x y, toFun (V.add x y) = toFun x + toFun y
  map_smul : ∀ c x, toFun (V.smul c x) = c * toFun x

/-- Iterated `L_{-1}` operator `L_{-1}^k : V_a → V_{a+k}` built from a mode map and conformal vector. -/
def iterLm1 {K : Type} [Field K] (V : GradedVecSpace K)
    (mode : ∀ (a b c : Nat), V.piece a → V.piece b → V.piece c)
    (omega : V.piece 2) (a : Nat) : (k : Nat) → V.piece a → V.piece (a + k)
  | 0, u => u
  | k + 1, u => mode 2 (a + k) (a + k + 1) omega (iterLm1 V mode omega a k u)

/-- A conformal vertex algebra `(V, Y, 1, omega)` graded by `L_0`-conformal weight `n ∈ Nat`.
Here `mode a b c u v` denotes the homogeneous weight-`c` component `u_{(a + b - c - 1)} v`
of `Y(u, z) v` for `u ∈ V_a` and `v ∈ V_b`. -/
structure ConformalVA (K : Type) [Field K] where
  V : GradedVecSpace K
  vac : V.piece 0
  omega : V.piece 2
  mode : ∀ (a b c : Nat), V.piece a → V.piece b → V.piece c
  mode_zero_left : ∀ a b c v, mode a b c (V.zero a) v = V.zero c
  mode_zero_right : ∀ a b c u, mode a b c u (V.zero b) = V.zero c
  mode_add_right : ∀ a b c u v₁ v₂,
    mode a b c u (V.add v₁ v₂) = V.add (mode a b c u v₁) (mode a b c u v₂)
  mode_smul_right : ∀ a b c u k v,
    mode a b c u (V.smul k v) = V.smul k (mode a b c u v)
  L1_omega : mode 2 2 1 omega omega = V.zero 1
  vac_translation : ∀ a k (u : V.piece a),
    mode a 0 (a + k) u vac = V.smul ((factNat k : K)⁻¹) (iterLm1 V mode omega a k u)

/-- The Virasoro lowering operator `L_1 = omega_{(2)} : V_{b+1} → V_b`. -/
def virL1 {K : Type} [Field K] (A : ConformalVA K) (b : Nat) (v : A.V.piece (b + 1)) :
    A.V.piece b :=
  A.mode 2 (b + 1) b A.omega v

/-- Iterated Virasoro lowering operator `L_1^j : V_a → V_{a - j}` for `j ≤ a`. -/
def iterL1 {K : Type} [Field K] (A : ConformalVA K) (a : Nat) :
    (j : Nat) → j ≤ a → A.V.piece a → A.V.piece (a - j)
  | 0, _, u => u
  | j + 1, hj, u =>
    have hstep : a - j = (a - (j + 1)) + 1 := by omega
    virL1 A (a - (j + 1)) (hstep ▸ iterL1 A a j (Nat.le_of_succ_le hj) u)

/-- The Frenkel-Huang-Lepowsky contragredient module action `Y'(u, z) f` on the restricted dual `V'`:
for `u ∈ V_a`, `f ∈ V_b*`, `w ∈ V_c`, the coefficient `⟨u_{(a+b-c-1)}' f, w⟩` equals
`∑_{j=0}^{a} ((-1)^a / j!) f((L_1^j u)_{((a-j)+c-b-1)} w)`. -/
def contragredientModeFun {K : Type} [Field K] (A : ConformalVA K)
    (a b c : Nat) (u : A.V.piece a) (f : LinFunctional A.V b) (w : A.V.piece c) : K :=
  sumFin (a + 1) (fun j =>
    signPow K a * ((factNat j.1 : K)⁻¹) *
      f.toFun (A.mode (a - j.1) c b (iterL1 A a j.1 (Nat.le_of_lt_succ j.2) u) w))

/-- A self-dual conformal vertex algebra: a conformal vertex algebra `A` equipped with a
`V`-module isomorphism `dualMap : V ≃ V'` sending `u ∈ V_n` to `u* ∈ V_n*`. -/
structure SelfDualConformalVA (K : Type) [Field K] where
  toConformalVA : ConformalVA K
  dualMap : ∀ n, toConformalVA.V.piece n → LinFunctional toConformalVA.V n
  dualMap_inv : ∀ n, LinFunctional toConformalVA.V n → toConformalVA.V.piece n
  dualMap_left_inv : ∀ n u, dualMap_inv n (dualMap n u) = u
  dualMap_right_inv : ∀ n f, dualMap n (dualMap_inv n f) = f
  dualMap_module_hom : ∀ a b c u v w,
    contragredientModeFun toConformalVA a b c u (dualMap b v) w =
      (dualMap c (toConformalVA.mode a b c u v)).toFun w

/-- A homogeneous vector `u ∈ V_a` is quasi-primary if `L_1 u = 0` (when `a ≥ 1`). -/
def IsQuasiPrimary {K : Type} [Field K] (A : ConformalVA K) :
    (a : Nat) → A.V.piece a → Prop
  | 0, _ => True
  | a + 1, u => virL1 A a u = A.V.zero a

/-! ## Part 2: Positive Definite Even Unimodular Lattices and Lattice Vertex Operators -/

/-- Symmetric bilinear form associated to an `r × r` integer Gram matrix. -/
def bilinearForm {r : Nat} (G : Fin r → Fin r → Int) (α β : Fin r → Int) : Int :=
  sumFinInt r (fun i => sumFinInt r (fun j => α i * G i j * β j))

/-- A positive definite, even, unimodular lattice of rank `r`. -/
structure EvenUnimodularLattice (r : Nat) where
  gram : Fin r → Fin r → Int
  gramInv : Fin r → Fin r → Int
  symm : ∀ i j, gram i j = gram j i
  even_diag : ∀ i, gram i i % 2 = 0
  unimodular : ∀ i j, sumFinInt r (fun k => gram i k * gramInv k j) = if i = j then 1 else 0
  pos_def : ∀ α : Fin r → Int, (∃ i, α i ≠ 0) → bilinearForm gram α α > 0

/-- Bilinear exponent `c(α, β) = ∑_{i < j} α_i G_{ij} β_j + ∑_i (G_{ii}/2) α_i β_i`
defining the canonical bimultiplicative 2-cocycle on an even lattice. -/
def cocycleExp {r : Nat} (L : EvenUnimodularLattice r) (α β : Fin r → Int) : Int :=
  sumFinInt r (fun i =>
    sumFinInt r (fun j =>
      if i.1 < j.1 then α i * L.gram i j * β j
      else if i.1 = j.1 then (L.gram i i / 2) * α i * β i
      else 0))

/-- Canonical 2-cocycle `ε(α, β) = (-1)^{c(α, β)} ∈ {±1}` for an even lattice `L`. -/
def canonicalCocycle {r : Nat} (L : EvenUnimodularLattice r) (α β : Fin r → Int) : Int :=
  intSignPow (cocycleExp L α β)

/-! ### Heisenberg Creation Algebra `K[x_1, x_2, ...]` and Frenkel-Kac Exponential -/

/-- Strip trailing zeros from an exponent list so every monomial has a unique canonical key. -/
def trimZeros : List Nat → List Nat
  | [] => []
  | a :: rest =>
    let t := trimZeros rest
    if a = 0 ∧ t = [] then [] else a :: t

/-- All complementary exponent pairs `(m₁, m₂)` summing entrywise to `m`. -/
def subExps : List Nat → List (List Nat × List Nat)
  | [] => [([], [])]
  | a :: rest =>
    let sub := subExps rest
    (List.range (a + 1)).flatMap (fun i =>
      sub.map (fun p => (i :: p.1, (a - i) :: p.2)))

/-- Elements of the commutative Heisenberg creation algebra `K[α_{(-1)}, α_{(-2)}, ...]`,
represented as coefficient functions on canonical exponent lists. -/
def HeisPoly (K : Type) : Type := List Nat → K

/-- Zero polynomial in `HeisPoly K`. -/
def hZero {K : Type} [Field K] : HeisPoly K := fun _ => 0

/-- Constant polynomial `1` in `HeisPoly K`. -/
def hOne {K : Type} [Field K] : HeisPoly K := fun m => if m = [] then 1 else 0

/-- Exponent list for the `(n + 1)`-th creation generator `α_{(-(n+1))}`. -/
def genExp : Nat → List Nat
  | 0 => [1]
  | n + 1 => 0 :: genExp n

/-- Creation generator `α_{(-(n+1))}` in `HeisPoly K`. -/
def hGen {K : Type} [Field K] (n : Nat) : HeisPoly K :=
  fun m => if m = genExp n then 1 else 0

/-- Addition in `HeisPoly K`. -/
def hAdd {K : Type} [Field K] (p q : HeisPoly K) : HeisPoly K :=
  fun m => p m + q m

/-- Scalar multiplication in `HeisPoly K`. -/
def hSmul {K : Type} [Field K] (c : K) (p : HeisPoly K) : HeisPoly K :=
  fun m => c * p m

/-- Multiplication in `HeisPoly K` by convolution over complementary exponent splits. -/
def hMul {K : Type} [Field K] (p q : HeisPoly K) : HeisPoly K :=
  fun m =>
    if trimZeros m = m then
      (subExps m).foldl (fun acc pair => acc + p (trimZeros pair.1) * q (trimZeros pair.2)) 0
    else 0

/-- Finite sum of `HeisPoly K` elements over `Fin n`. -/
def sumFinPoly {K : Type} [Field K] : (n : Nat) → (Fin n → HeisPoly K) → HeisPoly K
  | 0, _ => hZero
  | n + 1, f => hAdd (sumFinPoly n (fun i => f i.castSucc)) (f (Fin.last n))

/-- Cauchy product of formal power series `Nat → HeisPoly K`. -/
def fpsMul {K : Type} [Field K] (f g : Nat → HeisPoly K) : Nat → HeisPoly K :=
  fun k => sumFinPoly (k + 1) (fun j => hMul (f j.1) (g (k - j.1)))

/-- Unit formal power series `1`. -/
def fpsOne {K : Type} [Field K] : Nat → HeisPoly K
  | 0 => hOne
  | _ + 1 => hZero

/-- `m`-th power of a formal power series. -/
def fpsPow {K : Type} [Field K] (f : Nat → HeisPoly K) : Nat → Nat → HeisPoly K
  | 0 => fpsOne
  | m + 1 => fpsMul f (fpsPow f m)

/-- Coefficients of the creation exponent series `∑_{n ≥ 1} (α_{(-n)} / n) z^n`. -/
def creationCoeff (K : Type) [Field K] : Nat → HeisPoly K
  | 0 => hZero
  | n + 1 => hSmul (((n + 1 : Nat) : K)⁻¹) (hGen n)

/-- The `z^k`-coefficient of the Frenkel-Kac exponential `exp(∑_{n ≥ 1} (α_{(-n)} / n) z^n)`. -/
def fkExpCoeff (K : Type) [Field K] (k : Nat) : HeisPoly K :=
  sumFinPoly (k + 1) (fun m => hSmul ((factNat m.1 : K)⁻¹) (fpsPow (creationCoeff K) m.1 k))

/-- Elementary Schur polynomials `p_k(α)` defined recursively by
`p_0 = 1` and `(k + 1) p_{k+1} = ∑_{j=0}^{k} α_{(-(j+1))} p_{k-j}`. -/
def schurPoly (K : Type) [Field K] : Nat → HeisPoly K
  | 0 => hOne
  | k + 1 =>
    hSmul (((k + 1 : Nat) : K)⁻¹)
      (sumFinPoly (k + 1) (fun j => hMul (hGen j.1) (schurPoly K (k - j.1))))

/-- A pure state `f ⊗ e^γ` in the lattice vertex algebra `V_L = M(1) ⊗ K_ε[L]`. -/
structure LatticeState (K : Type) (r : Nat) where
  fock : HeisPoly K
  momentum : Fin r → Int

/-- The `z^{k + B(α, β)}`-coefficient of the Frenkel-Kac lattice vertex operator
`Y(e^α, z) e^β = ε(α, β) z^{B(α, β)} exp(∑_{n ≥ 1} (α_{(-n)} / n) z^n) e^{α + β}`. -/
def latticeVertexOpCoeff (K : Type) [Field K] {r : Nat}
    (L : EvenUnimodularLattice r) (α β : Fin r → Int) (k : Nat) : LatticeState K r where
  fock := hSmul (canonicalCocycle L α β : K) (fkExpCoeff K k)
  momentum := fun i => α i + β i

/-- Main theorem (mo-235020):
1. For any self-dual conformal vertex algebra `(V, Y, 1, omega, dualMap)` over a field `K`
   of characteristic zero, and any homogeneous `u ∈ V_a` with dual `u* = dualMap a u ∈ V_a*`:
   - (1a) General mode formula: for every target weight `c` and `w ∈ V_c`,
     `⟨u_{(2a-c-1)}' u*, w⟩ = ⟨(u_{(2a-c-1)} u)*, w⟩ = ∑_{j=0}^a ((-1)^a / j!) ⟨u*, (L_1^j u)_{((a-j)+c-a-1)} w⟩`.
   - (1b) Leading vacuum pole (`c = 0, w = 1`):
     `⟨u_{(2a-1)}' u*, 1⟩ = (-1)^a ∑_{j=0}^a (1 / (j!)^2) ⟨(L_1^j u)*, L_1^j u⟩`.
   - (1c) Quasi-primary simplification (`L_1 u = 0`):
     `⟨u_{(2a-c-1)}' u*, w⟩ = (-1)^a ⟨u*, u_{(c-1)} w⟩` and `⟨u_{(2a-1)}' u*, 1⟩ = (-1)^a ⟨u*, u⟩`.
2. For any positive definite even unimodular lattice `L` of rank `r`:
   - (2a) `canonicalCocycle L` is a normalized bimultiplicative 2-cocycle satisfying
     `ε(α, β) ε(β, α) = (-1)^{B(α, β)}` and `ε(α, -α) = (-1)^{B(α, α)/2}`.
   - (2b) For `u = e^α` and its dual `u* = e^{-α}`, `Y(e^α, z) e^{-α}` has pole order
     `B(α, -α) = -2 Δ(α)` (where `Δ(α) = B(α, α) / 2 ≥ 0`), zero lattice momentum,
     and exact Schur polynomial expansion
     `[z^{k - 2 Δ(α)}] (Y(e^α, z) e^{-α}) = (-1)^{Δ(α)} p_k(α) ⊗ 1` for all `k ∈ Nat`,
     with explicit closed forms for `p_0, p_1, p_2, p_3`.
   - (2c) Existence witness: the rank-8 `E_8` lattice is a positive definite even unimodular
     lattice with a root `α` of norm `B(α, α) = 2` (`Δ(α) = 1`, `ε(α, -α) = -1`). -/
theorem main :
    (∀ (K : Type) [Field K], CharZeroK K →
      ∀ (S : SelfDualConformalVA K) (a : Nat) (u : S.toConformalVA.V.piece a),
        (∀ (c : Nat) (w : S.toConformalVA.V.piece c),
          contragredientModeFun S.toConformalVA a a c u (S.dualMap a u) w =
            (S.dualMap c (S.toConformalVA.mode a a c u u)).toFun w ∧
          (S.dualMap c (S.toConformalVA.mode a a c u u)).toFun w =
            sumFin (a + 1) (fun j =>
              signPow K a * ((factNat j.1 : K)⁻¹) *
                (S.dualMap a u).toFun
                  (S.toConformalVA.mode (a - j.1) c a
                    (iterL1 S.toConformalVA a j.1 (Nat.le_of_lt_succ j.2) u) w))) ∧
        (contragredientModeFun S.toConformalVA a a 0 u (S.dualMap a u) S.toConformalVA.vac =
          signPow K a * sumFin (a + 1) (fun j =>
            ((factNat j.1 : K)⁻¹) * ((factNat j.1 : K)⁻¹) *
              (S.dualMap (a - j.1)
                (iterL1 S.toConformalVA a j.1 (Nat.le_of_lt_succ j.2) u)).toFun
                (iterL1 S.toConformalVA a j.1 (Nat.le_of_lt_succ j.2) u))) ∧
        (IsQuasiPrimary S.toConformalVA a u →
          (∀ (c : Nat) (w : S.toConformalVA.V.piece c),
            contragredientModeFun S.toConformalVA a a c u (S.dualMap a u) w =
              signPow K a * (S.dualMap a u).toFun (S.toConformalVA.mode a c a u w)) ∧
          contragredientModeFun S.toConformalVA a a 0 u (S.dualMap a u) S.toConformalVA.vac =
            signPow K a * (S.dualMap a u).toFun u)) ∧
    (∀ (K : Type) [Field K], CharZeroK K →
      ∀ (r : Nat) (L : EvenUnimodularLattice r),
        (∀ α β γ : Fin r → Int,
          (canonicalCocycle L α β = 1 ∨ canonicalCocycle L α β = -1) ∧
          canonicalCocycle L α (fun _ => 0) = 1 ∧
          canonicalCocycle L (fun _ => 0) α = 1 ∧
          canonicalCocycle L α β * canonicalCocycle L (fun i => α i + β i) γ =
            canonicalCocycle L α (fun i => β i + γ i) * canonicalCocycle L β γ ∧
          canonicalCocycle L α β * canonicalCocycle L β α =
            intSignPow (bilinearForm L.gram α β)) ∧
        (∀ (α : Fin r → Int) (k : Nat),
          bilinearForm L.gram α α % 2 = 0 ∧
          bilinearForm L.gram α α ≥ 0 ∧
          bilinearForm L.gram α (fun i => -α i) = -(2 * (bilinearForm L.gram α α / 2)) ∧
          canonicalCocycle L α (fun i => -α i) = intSignPow (bilinearForm L.gram α α / 2) ∧
          (latticeVertexOpCoeff K L α (fun i => -α i) k).momentum = (fun _ => 0) ∧
          (latticeVertexOpCoeff K L α (fun i => -α i) k).fock =
            hSmul (signPow K (bilinearForm L.gram α α / 2).toNat) (schurPoly K k)) ∧
        (schurPoly K 0 = hOne ∧
          schurPoly K 1 = hGen 0 ∧
          schurPoly K 2 = hSmul ((2 : Nat) : K)⁻¹ (hAdd (hMul (hGen 0) (hGen 0)) (hGen 1)) ∧
          schurPoly K 3 = hSmul ((6 : Nat) : K)⁻¹
            (hAdd
              (hAdd (hMul (hGen 0) (hMul (hGen 0) (hGen 0)))
                    (hSmul ((3 : Nat) : K) (hMul (hGen 0) (hGen 1))))
              (hSmul ((2 : Nat) : K) (hGen 2))))) ∧
    (∃ (L : EvenUnimodularLattice 8) (α : Fin 8 → Int),
      bilinearForm L.gram α α = 2 ∧
      canonicalCocycle L α (fun i => -α i) = -1) := by
  sorry

end OMA.S_mo_235020
