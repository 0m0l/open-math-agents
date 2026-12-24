import Mathlib.Logic.Equiv.Defs

namespace OMA.S_mo_480592

/-- Lightweight commutative ring structure. -/
structure CommRingData where
  R : Type
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  right_distrib : ∀ a b c, mul (add a b) c = add (mul a c) (mul b c)
  mul_zero : ∀ a, mul a zero = zero
  zero_mul : ∀ a, mul zero a = zero
  neg_neg : ∀ a, neg (neg a) = a
  neg_zero : neg zero = zero
  neg_add : ∀ a b, neg (add a b) = add (neg a) (neg b)
  mul_neg : ∀ a b, mul a (neg b) = neg (mul a b)
  neg_mul : ∀ a b, mul (neg a) b = neg (mul a b)

/-- Signed scalar according to a `Bool` parity (`false` = `+`, `true` = `-`). -/
def signOf (K : CommRingData) (b : Bool) (r : K.R) : K.R :=
  if b then K.neg r else r

/-- Sparse linear operator from free module on `A` to free module on `B`,
giving for each target basis element `b : B` a finite linear combination of source elements. -/
abbrev SparseOp (K : CommRingData) (A B : Type) : Type :=
  B → List (A × K.R)

/-- Evaluate a finite linear combination on a vector `v : A → K.R`. -/
def evalList {K : CommRingData} {A : Type} : List (A × K.R) → (A → K.R) → K.R
  | [], _ => K.zero
  | (a, c) :: xs, v => K.add (K.mul c (v a)) (evalList xs v)

/-- Evaluate a sparse linear operator on a vector `v : A → K.R`. -/
def evalOp {K : CommRingData} {A B : Type} (f : SparseOp K A B) (v : A → K.R) : B → K.R :=
  fun b => evalList (f b) v

/-- Extensional equality of sparse linear operators. -/
def OpEq {K : CommRingData} {A B : Type} (f g : SparseOp K A B) : Prop :=
  ∀ v b, evalOp f v b = evalOp g v b

/-- Zero sparse operator. -/
def zeroOp {K : CommRingData} {A B : Type} : SparseOp K A B :=
  fun _ => []

/-- Identity sparse operator. -/
def idOp {K : CommRingData} {A : Type} : SparseOp K A A :=
  fun a => [(a, K.one)]

/-- Sum of two sparse operators. -/
def addOp {K : CommRingData} {A B : Type} (f g : SparseOp K A B) : SparseOp K A B :=
  fun b => f b ++ g b

/-- Negation of a sparse operator. -/
def negOp {K : CommRingData} {A B : Type} (f : SparseOp K A B) : SparseOp K A B :=
  fun b => (f b).map (fun p => (p.1, K.neg p.2))

/-- Composition `f ∘ g` of sparse operators. -/
def compOp {K : CommRingData} {A B C : Type}
    (f : SparseOp K B C) (g : SparseOp K A B) : SparseOp K A C :=
  fun c => (f c).flatMap (fun p => (g p.1).map (fun q => (q.1, K.mul p.2 q.2)))

/-- Left whiskering `f ⊗ id_B`. -/
def whiskerLeftOp {K : CommRingData} {A₁ A₂ B : Type}
    (f : SparseOp K A₁ A₂) : SparseOp K (A₁ × B) (A₂ × B) :=
  fun p => (f p.1).map (fun q => ((q.1, p.2), q.2))

/-- Even right whiskering `id_A ⊗ g`. -/
def whiskerRightEven {K : CommRingData} {A B₁ B₂ : Type}
    (g : SparseOp K B₁ B₂) : SparseOp K (A × B₁) (A × B₂) :=
  fun p => (g p.2).map (fun q => ((p.1, q.1), q.2))

/-- Odd (Koszul-signed) right whiskering `id_A ⊗ g` where `g` has odd degree. -/
def whiskerRightOdd {K : CommRingData} {A B₁ B₂ : Type}
    (degA : A → Bool) (g : SparseOp K B₁ B₂) : SparseOp K (A × B₁) (A × B₂) :=
  fun p => (g p.2).map (fun q => ((p.1, q.1), signOf K (degA p.1) q.2))

/-- Tensor product of two even operators `f ⊗ g = (f ⊗ id) ∘ (id ⊗ g)`. -/
def tensorEvenOp {K : CommRingData} {A₁ A₂ B₁ B₂ : Type}
    (f : SparseOp K A₁ A₂) (g : SparseOp K B₁ B₂) : SparseOp K (A₁ × B₁) (A₂ × B₂) :=
  compOp (whiskerLeftOp f) (whiskerRightEven g)

/-- Tensor product `f ⊗ g` where `f` is odd and `g` is even. -/
def tensorOddEvenOp {K : CommRingData} {A₁ A₂ B₁ B₂ : Type}
    (f : SparseOp K A₁ A₂) (g : SparseOp K B₁ B₂) : SparseOp K (A₁ × B₁) (A₂ × B₂) :=
  compOp (whiskerLeftOp f) (whiskerRightEven g)

/-- Naive diagonal tensor product `h ⊗ h` of two odd operators (used in the counter-witness). -/
def naiveDiagOp {K : CommRingData} {A : Type}
    (degA : A → Bool) (h : SparseOp K A A) : SparseOp K (A × A) (A × A) :=
  compOp (whiskerLeftOp h) (whiskerRightOdd degA h)

/-- An operator is parity-preserving (even) if every non-zero entry preserves `deg`. -/
def IsEvenOp {K : CommRingData} {A B : Type}
    (degA : A → Bool) (degB : B → Bool) (f : SparseOp K A B) : Prop :=
  ∀ b a c, (a, c) ∈ f b → degA a = degB b

/-- An operator is parity-reversing (odd) if every entry flips `deg`. -/
def IsOddOp {K : CommRingData} {A B : Type}
    (degA : A → Bool) (degB : B → Bool) (f : SparseOp K A B) : Prop :=
  ∀ b a c, (a, c) ∈ f b → degA a = !(degB b)

/-- A `ℤ/2ℤ`-graded chain complex over `K` on basis `B`. -/
structure GradedComplex (K : CommRingData) where
  B : Type
  deg : B → Bool
  d : SparseOp K B B
  d_odd : IsOddOp deg deg d
  d_sq : OpEq (compOp d d) zeroOp

/-- A strong deformation retract (homotopy retract with side conditions) of chain complexes
`(A, d_A)` onto `(H, d_H)` as in Loday–Vallette §10.3. -/
structure DeformationRetract (K : CommRingData) where
  A : GradedComplex K
  H : GradedComplex K
  i : SparseOp K H.B A.B
  p : SparseOp K A.B H.B
  h : SparseOp K A.B A.B
  i_even : IsEvenOp H.deg A.deg i
  p_even : IsEvenOp A.deg H.deg p
  h_odd : IsOddOp A.deg A.deg h
  i_chain : OpEq (compOp A.d i) (compOp i H.d)
  p_chain : OpEq (compOp H.d p) (compOp p A.d)
  p_i : OpEq (compOp p i) idOp
  homotopy : OpEq (addOp (compOp A.d h) (compOp h A.d)) (addOp idOp (negOp (compOp i p)))
  side_h_sq : OpEq (compOp h h) zeroOp
  side_p_h : OpEq (compOp p h) zeroOp
  side_h_i : OpEq (compOp h i) zeroOp

/-- Iterated tensor basis `B^{⊗ k}`: `Unit` for `k = 0`, `B × B^{⊗ k}` for `k + 1`. -/
def PowB (B : Type) : Nat → Type
  | 0 => Unit
  | k + 1 => B × PowB B k

/-- Iterated tensor degree on `PowB B k`. -/
def powDeg {B : Type} (deg : B → Bool) : ∀ k : Nat, PowB B k → Bool
  | 0, _ => false
  | k + 1, (a, rest) => xor (deg a) (powDeg deg k rest)

/-- Iterated tensor differential `d_{A^{⊗ k}}` with Koszul signs. -/
def powDiff {K : CommRingData} (C : GradedComplex K) : ∀ k : Nat, SparseOp K (PowB C.B k) (PowB C.B k)
  | 0 => zeroOp
  | k + 1 => addOp (whiskerLeftOp C.d) (whiskerRightOdd C.deg (powDiff C k))

/-- Iterated tensor map `f^{⊗ k}` for an even operator `f`. -/
def powEvenOp {K : CommRingData} {A B : Type} (f : SparseOp K A B) :
    ∀ k : Nat, SparseOp K (PowB A k) (PowB B k)
  | 0 => idOp
  | k + 1 => tensorEvenOp f (powEvenOp f k)

/-- The `k`-edge level homotopy `h_k : A^{⊗ k} → A^{⊗ k}` from Loday–Vallette §10.3.2 & §10.3.12:
`h_0 = 0`, `h_{k+1} = h ⊗ (i ∘ p)^{⊗ k} + id_A ⊗ h_k`. -/
def levelHomotopy {K : CommRingData} (R : DeformationRetract K) :
    ∀ k : Nat, SparseOp K (PowB R.A.B k) (PowB R.A.B k)
  | 0 => zeroOp
  | k + 1 =>
    addOp
      (tensorOddEvenOp R.h (powEvenOp (compOp R.i R.p) k))
      (whiskerRightOdd R.A.deg (levelHomotopy R k))

/-- A levelled tree with input arity `k₀` and output arity `k₁`, represented as a nonempty
sequence of horizontal level operations `α_r : A^{⊗ k_{r-1}} → A^{⊗ k_r}`. -/
inductive LevelledTree (K : CommRingData) (A : GradedComplex K) : Nat → Nat → Type where
  | single {k₀ k₁ : Nat} (α : SparseOp K (PowB A.B k₀) (PowB A.B k₁)) :
      LevelledTree K A k₀ k₁
  | step {k₀ k₁ k₂ : Nat} (prev : LevelledTree K A k₀ k₁)
      (α : SparseOp K (PowB A.B k₁) (PowB A.B k₂)) :
      LevelledTree K A k₀ k₂

/-- Explicit definition of `T^c_lev(α, H)` (Loday–Vallette §10.3.12):
label each vertex level by `α` and each internal `k`-edge level by `h_k = levelHomotopy R k`,
then compose in `End(T(A))`. -/
def evalLevelledTree {K : CommRingData} (R : DeformationRetract K) :
    ∀ {k₀ k₁ : Nat}, LevelledTree K R.A k₀ k₁ → SparseOp K (PowB R.A.B k₀) (PowB R.A.B k₁)
  | _, _, LevelledTree.single α => α
  | _, _, @LevelledTree.step _ _ _ k₁ _ prev α =>
    compOp α (compOp (levelHomotopy R k₁) (evalLevelledTree R prev))

/-- The corresponding `p_∞` contribution `p_* ∘ T^c_lev(α, H)` for a levelled tree. -/
def pInftyTree {K : CommRingData} (R : DeformationRetract K) {k₀ k₁ : Nat}
    (τ : LevelledTree K R.A k₀ k₁) : SparseOp K (PowB R.A.B k₀) (PowB R.H.B k₁) :=
  compOp (powEvenOp R.p k₁) (evalLevelledTree R τ)

/-- Main theorem for `mo-480592` (*Levelled trees and the homotopy transfer theorem*,
Loday–Vallette §10.3.12):
1. For every deformation retract `R` with side conditions and every level width `k : Nat`,
   the `k`-edge level homotopy `h_k = levelHomotopy R k` makes `(A^{⊗ k}, H^{⊗ k}, i^{⊗ k}, p^{⊗ k}, h_k)`
   a deformation retract satisfying the contracting homotopy identity
   `d_{A^{⊗ k}} ∘ h_k + h_k ∘ d_{A^{⊗ k}} = id - (i ∘ p)^{⊗ k}`
   together with all three side conditions `h_k² = 0`, `p^{⊗ k} ∘ h_k = 0`, `h_k ∘ i^{⊗ k} = 0`.
2. Consequences for `T^c_lev(α, H)` (`evalLevelledTree`) and `p_* ∘ T^c_lev(α, H)` (`pInftyTree`):
   - An idle identity level inserted between two consecutive level homotopies annihilates the tree
     (`evalLevelledTree R (step (step τ idOp) α) = 0`).
   - Any tree whose output factors through `i^{⊗ k}` is annihilated by any subsequent level
     (`evalLevelledTree R (step (single (compOp (powEvenOp R.i k) β)) α) = 0`).
   - Post-composing a level homotopy with `p^{⊗ k}` vanishes (`pInftyTree R (step τ idOp) = 0`).
3. Non-degenerate positive witness: there exists a deformation retract `R` over `ℤ` and a
   2-level tree `τ` with a 2-edge internal level (`k₀ = 1 → k₁ = 2 → k₂ = 1`) such that
   `pInftyTree R τ ≠ 0`.
4. Separating counter-witness: on the 2-edge level `A^{⊗ 2}` of that retract, the naive
   diagonal homotopy `h ⊗ h` fails the contracting homotopy identity
   `d_{A^{⊗ 2}} ∘ (h ⊗ h) + (h ⊗ h) ∘ d_{A^{⊗ 2}} ≠ id - (i ∘ p)^{⊗ 2}`,
   whereas `levelHomotopy R 2` succeeds. -/
theorem main :
    -- (1) Tensor-trick deformation retract & side conditions on every `k`-edge level
    (∀ (K : CommRingData) (R : DeformationRetract K) (k : Nat),
      OpEq (compOp (powDiff R.A k) (powDiff R.A k)) zeroOp ∧
      OpEq (compOp (powEvenOp R.p k) (powEvenOp R.i k)) idOp ∧
      OpEq (addOp (compOp (powDiff R.A k) (levelHomotopy R k))
                  (compOp (levelHomotopy R k) (powDiff R.A k)))
           (addOp idOp (negOp (powEvenOp (compOp R.i R.p) k))) ∧
      OpEq (compOp (levelHomotopy R k) (levelHomotopy R k)) zeroOp ∧
      OpEq (compOp (powEvenOp R.p k) (levelHomotopy R k)) zeroOp ∧
      OpEq (compOp (levelHomotopy R k) (powEvenOp R.i k)) zeroOp) ∧
    -- (2) Structural vanishing laws for `T^c_lev(α, H)` and `p_∞` from the side conditions
    (∀ (K : CommRingData) (R : DeformationRetract K),
      (∀ {k₀ k₁ k₂ : Nat} (τ : LevelledTree K R.A k₀ k₁)
          (α : SparseOp K (PowB R.A.B k₁) (PowB R.A.B k₂)),
        OpEq (evalLevelledTree R (LevelledTree.step (LevelledTree.step τ idOp) α)) zeroOp) ∧
      (∀ {k₀ k₁ k₂ : Nat} (β : SparseOp K (PowB R.A.B k₀) (PowB R.H.B k₁))
          (α : SparseOp K (PowB R.A.B k₁) (PowB R.A.B k₂)),
        OpEq (evalLevelledTree R
          (LevelledTree.step (LevelledTree.single (compOp (powEvenOp R.i k₁) β)) α)) zeroOp) ∧
      (∀ {k₀ k₁ : Nat} (τ : LevelledTree K R.A k₀ k₁),
        OpEq (pInftyTree R (LevelledTree.step τ idOp)) zeroOp)) ∧
    -- (3) & (4) Non-degenerate 2-level tree positive witness + separating counter-witness for `h ⊗ h`
    (∃ (K : CommRingData) (R : DeformationRetract K) (τ : LevelledTree K R.A 1 1),
      ¬ OpEq (pInftyTree R τ) zeroOp ∧
      ¬ OpEq
        (addOp
          (compOp (addOp (whiskerLeftOp R.A.d) (whiskerRightOdd R.A.deg R.A.d))
                  (naiveDiagOp R.A.deg R.h))
          (compOp (naiveDiagOp R.A.deg R.h)
                  (addOp (whiskerLeftOp R.A.d) (whiskerRightOdd R.A.deg R.A.d))))
        (addOp idOp (negOp (tensorEvenOp (compOp R.i R.p) (compOp R.i R.p))))) := by
  sorry

end OMA.S_mo_480592
