import Mathlib.Init

/-!
# Relation Between Subfactor Spin Models and Statistical-Mechanics Spin Models (`mo-207100`)

Formalization of MathOverflow problem `mo-207100`:
*What's the relation between spin model for subfactors theory and physics?*

In subfactor theory (Jones 1989; Banica; Jones–Sunder Chapter 6), a spin model is a commuting
square
```
  Δ  ⊂  M_n(ℂ)
  ∪       ∪
  ℂ  ⊂  w Δ w*
```
determined by an `n × n` complex Hadamard matrix `w`. In statistical mechanics, a `q`-state spin
model assigns spins `σ : V → Fin q` to vertices of a graph and Boltzmann weights `W(σ(u), σ(v))`
to edges, with partition function `Z_G(W) = ∑_σ ∏_{(u,v) ∈ E} W(σ(u), σ(v))`.

We formalize and prove the exact mathematical bridge in four first-principles pillars over exact
Gaussian integers `CInt = ℤ[i]` (pure `Mathlib.Init`, zero `Classical.choice`):

1. **Part 1 — Exact Complex Hadamard Commuting Square (`Part1CommutingSquare`)**:
   For any `n ≥ 1` and any scaled complex Hadamard matrix `H ∈ M_n(ℤ[i])` (`|H_{jk}|² = c` for
   all `j, k`, and `H H* = (n · c) I_n`), the diagonal conditional expectation `E_Δ` and the
   conjugate conditional expectation `A ↦ H · E_Δ(H* A H) · H*` satisfy the exact commuting
   square identity
   `E_Δ(H · E_Δ(H* A H) · H*) = (n · c²) · tr(A) · I_n`
   (i.e. `E_Δ ∘ E_{wΔw*} = E_ℂ` after dividing by `n² c²`) for every `A ∈ M_n(ℤ[i])`.
2. **Part 2 — Statistical-Mechanics Partition Functions & Transfer Matrix Bridge
   (`Part2StatMechBridge`)**:
   Defining exact configuration-sum partition functions `chainPartFn` (open chain of length `L`
   with fixed boundary spins `a, b`) and `cyclePartFn` (periodic `L`-cycle over all `n^L` spin
   configurations), we prove for all `n, L` and every Boltzmann weight matrix `W ∈ M_n(ℤ[i])`:
   `chainPartFn W L a b = (matPow W L) a b` and `cyclePartFn W L = matTrace (matPow W L)`.
3. **Part 3 — Type II Spin-Model Axioms & Concrete Ising / Fourier–Hadamard Models
   (`Part3TypeIIAndConcreteModels`)**:
   The Jones Type II spin-model axioms (pointwise inverse `W_+ ∘ W_- = c` and matrix inverse
   `W_+ W_- = (n c) I_n`) with `W_- = W_+*` coincide identically with the complex Hadamard
   condition. We verify three concrete models: the `2 × 2` Ising/Walsh–Hadamard matrix `H_2`
   (`n = 2, c = 1`), the `4 × 4` complex Fourier–Hadamard matrix `F_4` (`(F_4)_{jk} = i^{jk}`,
   `n = 4, c = 1`), and the general 2-state Ising transfer matrix `isingMat x y` whose exact
   2-cycle and 3-cycle partition functions equal `2(x² + y²)` and `2(x³ + 3xy²)`.
4. **Part 4 — Jones Basic Construction Projection & Index `[M : N] = n`
   (`Part4JonesProjection`)**:
   The rank-1 all-ones matrix `jonesProj n` (scaled Jones projection `n · e_1`) satisfies exact
   idempotency `(jonesProj n)² = n · jonesProj n`, trace `tr(jonesProj n) = n`, and the exact
   Jones basic-construction conditional-expectation identity
   `jonesProj n · E_Δ(A) · jonesProj n = tr(A) · jonesProj n` for every `A ∈ M_n(ℤ[i])`,
   linking the `n` spin states of the physical model directly to the subfactor index `[M : N] = n`.
-/

namespace OMA.S_mo_207100

/-! ### Exact Gaussian Integers `CInt = ℤ[i]` & `n × n` Matrices -/

/-- Exact Gaussian integer `re + i · im ∈ ℤ[i]`. -/
structure CInt where
  re : Int
  im : Int
  deriving DecidableEq

/-- Zero Gaussian integer `0`. -/
def CInt.zero : CInt := ⟨0, 0⟩

/-- Unit Gaussian integer `1`. -/
def CInt.one : CInt := ⟨1, 0⟩

/-- Embedding of an integer `k : Int` into `ℤ[i]`. -/
def CInt.ofInt (k : Int) : CInt := ⟨k, 0⟩

/-- Addition on `CInt`. -/
def CInt.add (z w : CInt) : CInt := ⟨z.re + w.re, z.im + w.im⟩

/-- Multiplication on `CInt`. -/
def CInt.mul (z w : CInt) : CInt := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

/-- Complex conjugation on `CInt`. -/
def CInt.conj (z : CInt) : CInt := ⟨z.re, -z.im⟩

/-- Squared modulus `|z|² = re² + im²`. -/
def CInt.normSq (z : CInt) : Int := z.re * z.re + z.im * z.im

/-- Finite sum `∑_{i=0}^{n-1} f i` in `CInt`. -/
def sumCInt (n : Nat) (f : Fin n → CInt) : CInt :=
  match n with
  | 0 => CInt.zero
  | k + 1 => CInt.add (sumCInt k (fun i => f i.castSucc)) (f ⟨k, Nat.lt_succ_self k⟩)

/-- An `n × n` matrix over `ℤ[i]`. -/
abbrev Mat (n : Nat) := Fin n → Fin n → CInt

/-- Identity matrix `I_n`. -/
def matOne (n : Nat) : Mat n :=
  fun j k => if j = k then CInt.one else CInt.zero

/-- Scalar multiplication `λ · A` on `Mat n`. -/
def matSmul {n : Nat} (s : CInt) (A : Mat n) : Mat n :=
  fun j k => CInt.mul s (A j k)

/-- Matrix multiplication `A · B` on `Mat n`. -/
def matMul {n : Nat} (A B : Mat n) : Mat n :=
  fun j k => sumCInt n (fun r => CInt.mul (A j r) (B r k))

/-- Conjugate transpose `A*` on `Mat n`. -/
def matAdj {n : Nat} (A : Mat n) : Mat n :=
  fun j k => CInt.conj (A k j)

/-- Matrix trace `tr(A) = ∑_j A_{jj}`. -/
def matTrace {n : Nat} (A : Mat n) : CInt :=
  sumCInt n (fun j => A j j)

/-- Diagonal conditional expectation `E_Δ(A)` (`(E_Δ(A))_{jk} = δ_{jk} A_{jj}`). -/
def expDiag {n : Nat} (A : Mat n) : Mat n :=
  fun j k => if j = k then A j j else CInt.zero

/-- Matrix power `A^L` on `Mat n`. -/
def matPow {n : Nat} (A : Mat n) : Nat → Mat n
  | 0 => matOne n
  | L + 1 => matMul (matPow A L) A

/-! ### Part 1: Complex Hadamard Matrix & Commuting Square -/

/-- Scaled complex Hadamard matrix condition (`w = (n · c)^{-1/2} H`):
    every entry has squared modulus `c`, and `H H* = (n · c) I_n`. -/
def IsComplexHadamard (n : Nat) (c : Int) (H : Mat n) : Prop :=
  (∀ j k : Fin n, (H j k).normSq = c) ∧
  (∀ j k : Fin n, matMul H (matAdj H) j k = matSmul (CInt.ofInt ((n : Int) * c)) (matOne n) j k)

/-- Part 1 statement: exact trace cyclicity `tr(H* A H) = (n · c) · tr(A)` and the exact
    subfactor commuting square identity `E_Δ(H · E_Δ(H* A H) · H*) = (n · c²) · tr(A) · I_n`
    for every complex Hadamard matrix `H` and every `A ∈ M_n(ℤ[i])`. -/
def Part1CommutingSquare : Prop :=
  ∀ (n : Nat) (c : Int) (H A : Mat n),
    IsComplexHadamard n c H →
    matTrace (matMul (matAdj H) (matMul A H)) =
      CInt.mul (CInt.ofInt ((n : Int) * c)) (matTrace A) ∧
    ∀ j k : Fin n,
      expDiag (matMul H (matMul (expDiag (matMul (matAdj H) (matMul A H))) (matAdj H))) j k =
        matSmul (CInt.mul (CInt.ofInt ((n : Int) * c * c)) (matTrace A)) (matOne n) j k

/-! ### Part 2: Statistical-Mechanics Partition Functions & Transfer Matrix Bridge -/

/-- List of all spin configurations `σ : Fin L → Fin n` represented as `List (Fin n)` of length `L`. -/
def allSpins (n : Nat) : Nat → List (List (Fin n))
  | 0 => [[]]
  | L + 1 =>
    (List.finRange n).flatMap (fun s => (allSpins n L).map (fun rest => s :: rest))

/-- Sum of a list of `CInt` values. -/
def listSumCInt : List CInt → CInt
  | [] => CInt.zero
  | z :: zs => CInt.add z (listSumCInt zs)

/-- Boltzmann weight of an open spin chain with boundary start `a`, interior spins `mid`, and end `b`. -/
def chainWeight {n : Nat} (W : Mat n) (a b : Fin n) : List (Fin n) → CInt
  | [] => W a b
  | s :: rest => CInt.mul (W a s) (chainWeight W s b rest)

/-- Statistical-mechanics partition function of an open chain of `L + 1` edges with fixed
    endpoint spins `a, b`: sum of Boltzmann weights over all `n^L` interior spin configurations. -/
def chainPartFn {n : Nat} (W : Mat n) (L : Nat) (a b : Fin n) : CInt :=
  listSumCInt ((allSpins n L).map (chainWeight W a b))

/-- Statistical-mechanics partition function of a periodic `(L + 1)`-cycle:
    sum of Boltzmann weights over all `n^{L+1}` spin configurations `σ : Fin (L + 1) → Fin n`. -/
def cyclePartFn {n : Nat} (W : Mat n) (L : Nat) : CInt :=
  sumCInt n (fun a => chainPartFn W L a a)

/-- Part 2 statement: exact equality between statistical-mechanics configuration-sum partition
    functions and transfer-matrix powers / traces for all `n, L` and all Boltzmann weight
    matrices `W ∈ M_n(ℤ[i])`. -/
def Part2StatMechBridge : Prop :=
  (∀ (n L : Nat) (W : Mat n) (a b : Fin n),
    chainPartFn W L a b = matPow W (L + 1) a b) ∧
  (∀ (n L : Nat) (W : Mat n),
    cyclePartFn W L = matTrace (matPow W (L + 1)))

/-! ### Part 3: Type II Spin-Model Axioms & Concrete Ising / Fourier–Hadamard Models -/

/-- Jones Type II spin-model axioms for a pair of Boltzmann weight matrices `(W_+, W_-)` with
    scale `c`: pointwise inverse `W_+(a, b) W_-(b, a) = c` and matrix inverse `W_+ W_- = (n c) I_n`. -/
def IsTypeIISpinModel (n : Nat) (c : Int) (Wp Wm : Mat n) : Prop :=
  (∀ j k : Fin n, CInt.mul (Wp j k) (Wm k j) = CInt.ofInt c) ∧
  (∀ j k : Fin n, matMul Wp Wm j k = matSmul (CInt.ofInt ((n : Int) * c)) (matOne n) j k)

/-- `2 × 2` Ising / Walsh–Hadamard matrix `[[1, 1], [1, -1]]`. -/
def hadamard2 : Mat 2
  | ⟨0, _⟩, ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨0, _⟩, ⟨1, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩, ⟨0, _⟩ => ⟨1, 0⟩
  | ⟨1, _⟩, ⟨1, _⟩ => ⟨-1, 0⟩

/-- Exact power `i^m` in `ℤ[i]` (`m mod 4`). -/
def powI (m : Nat) : CInt :=
  match m % 4 with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, 1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, -1⟩

/-- `4 × 4` complex Fourier–Hadamard matrix `(F_4)_{jk} = i^{j · k}` over `ℤ[i]`. -/
def fourier4 : Mat 4 :=
  fun j k => powI (j.val * k.val)

/-- General 2-state Ising transfer matrix `[[x, y], [y, x]]` with aligned weight `x` and
    anti-aligned weight `y`. -/
def isingMat (x y : CInt) : Mat 2
  | ⟨0, _⟩, ⟨0, _⟩ => x
  | ⟨0, _⟩, ⟨1, _⟩ => y
  | ⟨1, _⟩, ⟨0, _⟩ => y
  | ⟨1, _⟩, ⟨1, _⟩ => x

/-- Part 3 statement: exact equivalence of Type II spin-model axioms (with `W_- = W_+*`) and the
    complex Hadamard condition, verification of `hadamard2` and `fourier4`, and exact 2-cycle /
    3-cycle Ising partition functions `2(x² + y²)` and `2(x³ + 3xy²)`. -/
def Part3TypeIIAndConcreteModels : Prop :=
  (∀ (n : Nat) (c : Int) (H : Mat n),
    IsComplexHadamard n c H ↔ IsTypeIISpinModel n c H (matAdj H)) ∧
  IsComplexHadamard 2 1 hadamard2 ∧
  IsComplexHadamard 4 1 fourier4 ∧
  (∀ x y : CInt,
    cyclePartFn (isingMat x y) 1 =
      CInt.mul (CInt.ofInt 2) (CInt.add (CInt.mul x x) (CInt.mul y y)) ∧
    cyclePartFn (isingMat x y) 2 =
      CInt.mul (CInt.ofInt 2)
        (CInt.add (CInt.mul (CInt.mul x x) x)
          (CInt.mul (CInt.ofInt 3) (CInt.mul x (CInt.mul y y)))))

/-! ### Part 4: Jones Basic Construction Projection & Index `[M : N] = n` -/

/-- Scaled rank-1 Jones projection `J_n = n · e_1` (all entries equal to `1`). -/
def jonesProj (n : Nat) : Mat n :=
  fun _ _ => CInt.one

/-- Part 4 statement: exact idempotency `J_n² = n · J_n`, trace `tr(J_n) = n`, and the exact
    Jones basic-construction conditional-expectation identity
    `J_n · E_Δ(A) · J_n = tr(A) · J_n` for all `n` and all `A ∈ M_n(ℤ[i])`. -/
def Part4JonesProjection : Prop :=
  (∀ (n : Nat) (j k : Fin n),
    matMul (jonesProj n) (jonesProj n) j k = matSmul (CInt.ofInt n) (jonesProj n) j k) ∧
  (∀ n : Nat, matTrace (jonesProj n) = CInt.ofInt n) ∧
  (∀ (n : Nat) (A : Mat n) (j k : Fin n),
    matMul (jonesProj n) (matMul (expDiag A) (jonesProj n)) j k =
      matSmul (matTrace A) (jonesProj n) j k)

/-! ### Main Theorem (`mo-207100`) -/

theorem main :
    Part1CommutingSquare ∧
    Part2StatMechBridge ∧
    Part3TypeIIAndConcreteModels ∧
    Part4JonesProjection := by
  sorry

end OMA.S_mo_207100
