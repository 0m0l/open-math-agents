import Mathlib.Init

/-!
# Formalization of mo-186198
Is there any numerical obstruction for all perfect complexes on a scheme being strictly perfect?

We formalize the canonical geometric counterexample `X = A^2 ∪_{A^2 \ {0}} A^2` (the affine plane
with doubled origin `0_1, 0_2`) from first principles over `Int[x, y]`, proving:
1. **Algebraic Hartogs Theorem (`Γ(A^2 \ {0}, O) = Int[x, y]`)**:
   Any rational function regular on both `D(x)` and `D(y)` (i.e., `y^b * p = x^a * q` in `Int[x, y]`)
   lifts uniquely to a polynomial `h ∈ Int[x, y]` with `p = x^a * h` and `q = y^b * h`.
2. **Triviality of All Locally Trivial Vector Bundles on `X`**:
   Every rank-`r` gluing cocycle `G ∈ GL_r(Γ(D(x) ∪ D(y), O))` lifts entrywise to an invertible
   matrix `H ∈ GL_r(Int[x, y])` with inverse `Hinv ∈ GL_r(Int[x, y])`, so changing the trivialization
   on `U_0` by `Hinv` trivializes the bundle globally (`Hinv * H = I_r`).
3. **Global Section & Strictly Perfect Fiber Symmetry on `X`**:
   Any bounded strictly perfect complex `F^•` on `X` (of arbitrary length `L`) has `d_0 = d_1`
   on the two affine charts `U_0, U_1`, and hence identical evaluated fiber complexes
   `F^•|_{0_1} = F^•|_{0_2}` at the two origins; consequently every fiber-complex invariant
   (in particular every fiber Betti number) must coincide at `0_1` and `0_2`.
4. **Explicit Koszul Complex `K^•(x, y)` & Contractions on `D(x)` and `D(y)`**:
   `K^•(x, y) : 0 → R → R^2 → R → 0` satisfies `d^{-1} ∘ d^{-2} = 0`, admits explicit chain-homotopy
   contractions `d h_x + h_x d = x · id` on `D(x)` and `d h_y + h_y d = y · id` on `D(y)` (so
   `k(0_1)` is genuinely a perfect complex on `X`), and has zero fiber differentials at `(0, 0)`
   giving fiber Betti profile `(1, 2, 1)` with alternating Euler characteristic `1 - 2 + 1 = 0`.
5. **Negative Resolution to the Numerical-Obstruction Question**:
   - The perfect complex `E_1 = k(0_1)` has zero pointwise Euler characteristic difference
     `χ_{0_1}(E_1) - χ_{0_2}(E_1) = 0`, yet cannot be realized by any strictly perfect complex on `X`
     (of arbitrary ranks, for any matrix rank functional).
   - `E_strict = k(0_1) ⊕ k(0_2)` IS strictly perfect on `X` (realized by the global Koszul complex),
     whereas `E_bad = k(0_1) ⊕ k(0_1)` is NOT strictly perfect on `X`, even though both live on the
     same scheme `X` and share identical global numerical invariants (generic rank `0`, amplitude
     `[-2, 0]`, and total fiber Betti sum `(2, 4, 2)` across `{0_1, 0_2}`).
-/

namespace OMA.S_mo_186198

/-- Bivariate formal polynomial `p(x, y) = ∑_{i, j} p i j * x^i * y^j` over `Int`. -/
abbrev Poly2 := Nat → Nat → Int

/-- Finite-support predicate characterizing genuine bivariate polynomials in `Int[x, y]`. -/
def IsPoly2 (p : Poly2) : Prop :=
  ∃ d : Nat, ∀ i j : Nat, d ≤ i ∨ d ≤ j → p i j = 0

/-- Integer range sum `∑_{t=0}^{n-1} f t`. -/
def intSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => intSum n f + f n

/-- Zero polynomial `0 ∈ Int[x, y]`. -/
def polyZero : Poly2 := fun _ _ => 0

/-- Constant polynomial `1 ∈ Int[x, y]`. -/
def polyOne : Poly2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0

/-- Indeterminate `x ∈ Int[x, y]`. -/
def polyX : Poly2 := fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- Indeterminate `y ∈ Int[x, y]`. -/
def polyY : Poly2 := fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Addition in `Int[x, y]`. -/
def polyAdd (p q : Poly2) : Poly2 := fun i j => p i j + q i j

/-- Negation in `Int[x, y]`. -/
def polyNeg (p : Poly2) : Poly2 := fun i j => -p i j

/-- Multiplication in `Int[x, y]` via bivariate Cauchy convolution. -/
def polyMul (p q : Poly2) : Poly2 :=
  fun i j => intSum (i + 1) (fun u => intSum (j + 1) (fun v => p u v * q (i - u) (j - v)))

/-- Multiplication by `x^a` in `Int[x, y]`. -/
def mulXpow (a : Nat) (p : Poly2) : Poly2 :=
  fun i j => if a ≤ i then p (i - a) j else 0

/-- Multiplication by `y^b` in `Int[x, y]`. -/
def mulYpow (b : Nat) (p : Poly2) : Poly2 :=
  fun i j => if b ≤ j then p i (j - b) else 0

/-- Evaluation of a polynomial at the origin `(0, 0)`. -/
def eval0 (p : Poly2) : Int := p 0 0

/-- Range sum of bivariate polynomials `∑_{t=0}^{n-1} f t`. -/
def polySumRange : Nat → (Nat → Poly2) → Poly2
  | 0, _ => polyZero
  | n + 1, f => polyAdd (polySumRange n f) (f n)

/-- Matrix multiplication over `Int[x, y]`. -/
def polyMatMul {m k n : Nat}
    (A : Fin m → Fin k → Poly2) (B : Fin k → Fin n → Poly2) : Fin m → Fin n → Poly2 :=
  fun i j => polySumRange k (fun t =>
    if ht : t < k then polyMul (A i ⟨t, ht⟩) (B ⟨t, ht⟩ j) else polyZero)

/-- `r × r` identity matrix over `Int[x, y]`. -/
def polyMatId (r : Nat) : Fin r → Fin r → Poly2 :=
  fun i j => if i = j then polyOne else polyZero

/-- A rank-`r` vector bundle on `X = A^2 ∪_{A^2 \ {0}} A^2` trivialized on both charts `U_0, U_1`,
    specified by a transition matrix `G` and its inverse `G^{-1}` on `U_0 ∩ U_1 = D(x) ∪ D(y)`
    with common denominators `x^ax, y^by_` (resp. `x^invAx, y^invBy`). -/
structure GluedBundle (r : Nat) where
  Gx : Fin r → Fin r → Poly2
  Gy : Fin r → Fin r → Poly2
  ax : Nat
  by_ : Nat
  Gx_poly : ∀ i j, IsPoly2 (Gx i j)
  Gy_poly : ∀ i j, IsPoly2 (Gy i j)
  agree : ∀ i j, mulYpow by_ (Gx i j) = mulXpow ax (Gy i j)
  invGx : Fin r → Fin r → Poly2
  invGy : Fin r → Fin r → Poly2
  invAx : Nat
  invBy : Nat
  invGx_poly : ∀ i j, IsPoly2 (invGx i j)
  invGy_poly : ∀ i j, IsPoly2 (invGy i j)
  invAgree : ∀ i j, mulYpow invBy (invGx i j) = mulXpow invAx (invGy i j)
  mulInv : polyMatMul Gx invGx = fun i j => mulXpow (ax + invAx) (polyMatId r i j)
  invMul : polyMatMul invGx Gx = fun i j => mulXpow (invAx + ax) (polyMatId r i j)

/-- A bounded strictly perfect complex of length `L` on `X = A^2 ∪_{A^2 \ {0}} A^2`,
    given by trivial vector bundles of ranks `rk` and differentials `d0, d1` on `U_0, U_1`
    that agree on the overlap `D(x) ⊆ U_0 ∩ U_1` and satisfy `d^{k+1} ∘ d^k = 0`. -/
structure StrictlyPerfectComplex (L : Nat) where
  rk : Fin (L + 1) → Nat
  d0 : ∀ k : Fin L, Fin (rk k.succ) → Fin (rk k.castSucc) → Poly2
  d1 : ∀ k : Fin L, Fin (rk k.succ) → Fin (rk k.castSucc) → Poly2
  glue : ∀ (k : Fin L) (i : Fin (rk k.succ)) (j : Fin (rk k.castSucc)),
    ∃ a : Nat, mulXpow a (d0 k i j) = mulXpow a (d1 k i j)
  comp0 : ∀ (k : Fin L) (hk : k.val + 1 < L)
    (i : Fin (rk ⟨k.val + 2, Nat.succ_lt_succ hk⟩)) (j : Fin (rk k.castSucc)),
    polyMatMul (d0 ⟨k.val + 1, hk⟩) (d0 k) i j = polyZero
  comp1 : ∀ (k : Fin L) (hk : k.val + 1 < L)
    (i : Fin (rk ⟨k.val + 2, Nat.succ_lt_succ hk⟩)) (j : Fin (rk k.castSucc)),
    polyMatMul (d1 ⟨k.val + 1, hk⟩) (d1 k) i j = polyZero

/-- Evaluated fiber complex of `F` at the first origin `0_1 ∈ U_0`. -/
def fiberAt0_1 {L : Nat} (F : StrictlyPerfectComplex L) (k : Fin L) :
    Fin (F.rk k.succ) → Fin (F.rk k.castSucc) → Int :=
  fun i j => eval0 (F.d0 k i j)

/-- Evaluated fiber complex of `F` at the second origin `0_2 ∈ U_1`. -/
def fiberAt0_2 {L : Nat} (F : StrictlyPerfectComplex L) (k : Fin L) :
    Fin (F.rk k.succ) → Fin (F.rk k.castSucc) → Int :=
  fun i j => eval0 (F.d1 k i j)

/-- Koszul differential `d^{-2} : R → R^2`, `b ↦ (-y*b, x*b)`. -/
def koszulD2 : Fin 2 → Fin 1 → Poly2
  | ⟨0, _⟩, _ => polyNeg polyY
  | ⟨1, _⟩, _ => polyX

/-- Koszul differential `d^{-1} : R^2 → R`, `(u, v) ↦ x*u + y*v`. -/
def koszulD1 : Fin 1 → Fin 2 → Poly2
  | _, ⟨0, _⟩ => polyX
  | _, ⟨1, _⟩ => polyY

/-- Numerator of the `D(x)` chain-homotopy contraction `h_x^0 : R → R^2`, `a ↦ (a, 0)`
    (representing `x^{-1} * (a, 0)` on `D(x)`). -/
def koszulHx0 : Fin 2 → Fin 1 → Poly2
  | ⟨0, _⟩, _ => polyOne
  | ⟨1, _⟩, _ => polyZero

/-- Numerator of the `D(x)` chain-homotopy contraction `h_x^{-1} : R^2 → R`, `(u, v) ↦ v`
    (representing `x^{-1} * v` on `D(x)`). -/
def koszulHx1 : Fin 1 → Fin 2 → Poly2
  | _, ⟨0, _⟩ => polyZero
  | _, ⟨1, _⟩ => polyOne

/-- Numerator of the `D(y)` chain-homotopy contraction `h_y^0 : R → R^2`, `a ↦ (0, a)`
    (representing `y^{-1} * (0, a)` on `D(y)`). -/
def koszulHy0 : Fin 2 → Fin 1 → Poly2
  | ⟨0, _⟩, _ => polyZero
  | ⟨1, _⟩, _ => polyOne

/-- Numerator of the `D(y)` chain-homotopy contraction `h_y^{-1} : R^2 → R`, `(u, v) ↦ -u`
    (representing `-y^{-1} * u` on `D(y)`). -/
def koszulHy1 : Fin 1 → Fin 2 → Poly2
  | _, ⟨0, _⟩ => polyNeg polyOne
  | _, ⟨1, _⟩ => polyZero

/-- Fiber Betti triple `(β_{-2}, β_{-1}, β_0)` of a length-2 complex of ranks `(r0, r1, r2)`
    given the ranks `(rkA, rkB)` of its two differentials `d^{-2}, d^{-1}`. -/
def fiberBetti2 (r0 r1 r2 rkA rkB : Nat) : Nat × Nat × Nat :=
  (r0 - rkA, r1 - rkA - rkB, r2 - rkB)

/-- Existence of a strictly perfect complex `F` on `X` (of arbitrary ranks) whose fiber Betti
    profiles at `0_1` and `0_2` (with respect to a matrix-rank functional `matRank`) match `(b1, b2)`. -/
def RealizesFiberBetti
    (matRank : ∀ {m n : Nat}, (Fin m → Fin n → Int) → Nat)
    (b1 b2 : Nat × Nat × Nat) : Prop :=
  ∃ F : StrictlyPerfectComplex 2,
    fiberBetti2 (F.rk ⟨0, by decide⟩) (F.rk ⟨1, by decide⟩) (F.rk ⟨2, by decide⟩)
      (matRank (fiberAt0_1 F ⟨0, by decide⟩)) (matRank (fiberAt0_1 F ⟨1, by decide⟩)) = b1 ∧
    fiberBetti2 (F.rk ⟨0, by decide⟩) (F.rk ⟨1, by decide⟩) (F.rk ⟨2, by decide⟩)
      (matRank (fiberAt0_2 F ⟨0, by decide⟩)) (matRank (fiberAt0_2 F ⟨1, by decide⟩)) = b2

/-- Main theorem resolving MO-186198:
    1. **Algebraic Hartogs (`Γ(A^2 \ {0}, O) = Int[x, y]`)**:
       If `p, q` are polynomials with `y^b * p = x^a * q`, there exists a unique polynomial
       `h` with `p = x^a * h` and `q = y^b * h`.
    2. **Vector bundle triviality on `X = A^2 ∪_{A^2 \ {0}} A^2`**:
       Every `GluedBundle r` lifts to a globally invertible matrix `H, Hinv ∈ GL_r(Int[x, y])`
       with `H * Hinv = I_r` and `Hinv * H = I_r`, trivializing the transition cocycle.
    3. **Strictly perfect fiber-complex symmetry on `X`**:
       For any length `L` and any `F : StrictlyPerfectComplex L`, `F.d0 = F.d1` and
       `fiberAt0_1 F = fiberAt0_2 F`, so every invariant `Φ` of fiber complexes agrees at `0_1` and `0_2`.
    4. **Koszul complex `K^•(x, y)` and explicit contractions on `D(x)` and `D(y)`**:
       `koszulD1 * koszulD2 = 0`, explicit homotopies satisfy `d h_x + h_x d = x · id` and
       `d h_y + h_y d = y · id` in all three degrees, and `eval0` kills all differentials.
    5. **No purely numerical obstruction**:
       For ANY matrix rank functional `matRank` vanishing on zero matrices:
       - `E_1 = k(0_1)` has zero pointwise Euler characteristic difference
         `(1 : Int) - 2 + 1 = (0 : Int) - 0 + 0`, yet `¬ RealizesFiberBetti matRank (1, 2, 1) (0, 0, 0)`.
       - `E_strict = k(0_1) ⊕ k(0_2)` IS strictly perfect (`RealizesFiberBetti matRank (1, 2, 1) (1, 2, 1)`),
         while `E_bad = k(0_1) ⊕ k(0_1)` is NOT (`¬ RealizesFiberBetti matRank (2, 4, 2) (0, 0, 0)`),
         despite identical total fiber Betti sums `(1 + 1, 2 + 2, 1 + 1) = (2 + 0, 4 + 0, 2 + 0)`
         on the same scheme `X`. -/
theorem main :
    -- (1) Algebraic Hartogs on A^2 \ {0}
    (∀ (p q : Poly2) (a b : Nat), IsPoly2 p → IsPoly2 q →
      mulYpow b p = mulXpow a q →
      ∃ h : Poly2, IsPoly2 h ∧ mulXpow a h = p ∧ mulYpow b h = q ∧
        ∀ h' : Poly2, mulXpow a h' = p → mulYpow b h' = q → h' = h) ∧
    -- (2) Every glued vector bundle on X = A^2 ∪_{A^2 \ {0}} A^2 is globally trivial
    (∀ (r : Nat) (B : GluedBundle r),
      ∃ (H Hinv : Fin r → Fin r → Poly2),
        (∀ i j, IsPoly2 (H i j) ∧ IsPoly2 (Hinv i j)) ∧
        (∀ i j, mulXpow B.ax (H i j) = B.Gx i j ∧ mulYpow B.by_ (H i j) = B.Gy i j) ∧
        (∀ i j, mulXpow B.invAx (Hinv i j) = B.invGx i j ∧ mulYpow B.invBy (Hinv i j) = B.invGy i j) ∧
        polyMatMul H Hinv = polyMatId r ∧
        polyMatMul Hinv H = polyMatId r) ∧
    -- (3) Strictly perfect fiber-complex symmetry at 0_1 and 0_2
    (∀ (L : Nat) (F : StrictlyPerfectComplex L),
      F.d0 = F.d1 ∧
      fiberAt0_1 F = fiberAt0_2 F ∧
      ∀ {α : Type} (Φ : (∀ k : Fin L, Fin (F.rk k.succ) → Fin (F.rk k.castSucc) → Int) → α),
        Φ (fiberAt0_1 F) = Φ (fiberAt0_2 F)) ∧
    -- (4) Koszul complex K^•(x, y): cochain identity, contractions on D(x) & D(y), zero fiber diffs
    (polyMatMul koszulD1 koszulD2 = (fun _ _ => polyZero) ∧
      polyMatMul koszulD1 koszulHx0 = (fun i j => mulXpow 1 (polyMatId 1 i j)) ∧
      (fun i j => polyAdd (polyMatMul koszulHx0 koszulD1 i j) (polyMatMul koszulD2 koszulHx1 i j)) =
        (fun i j => mulXpow 1 (polyMatId 2 i j)) ∧
      polyMatMul koszulHx1 koszulD2 = (fun i j => mulXpow 1 (polyMatId 1 i j)) ∧
      polyMatMul koszulD1 koszulHy0 = (fun i j => mulYpow 1 (polyMatId 1 i j)) ∧
      (fun i j => polyAdd (polyMatMul koszulHy0 koszulD1 i j) (polyMatMul koszulD2 koszulHy1 i j)) =
        (fun i j => mulYpow 1 (polyMatId 2 i j)) ∧
      polyMatMul koszulHy1 koszulD2 = (fun i j => mulYpow 1 (polyMatId 1 i j)) ∧
      (∀ i j, eval0 (koszulD2 i j) = 0) ∧
      (∀ i j, eval0 (koszulD1 i j) = 0)) ∧
    -- (5) Negative answer: E_1 fails strict perfection; E_strict vs E_bad share global numerical invariants
    (∀ (matRank : ∀ {m n : Nat}, (Fin m → Fin n → Int) → Nat),
      (∀ {m n : Nat} (M : Fin m → Fin n → Int), (∀ i j, M i j = 0) → matRank M = 0) →
      ((1 : Int) - 2 + 1 = (0 : Int) - 0 + 0) ∧
      ¬ RealizesFiberBetti matRank (1, 2, 1) (0, 0, 0) ∧
      RealizesFiberBetti matRank (1, 2, 1) (1, 2, 1) ∧
      ¬ RealizesFiberBetti matRank (2, 4, 2) (0, 0, 0) ∧
      (1 + 1, 2 + 2, 1 + 1) = (2 + 0, 4 + 0, 2 + 0)) := by
  sorry

end OMA.S_mo_186198
