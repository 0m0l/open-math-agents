import Mathlib.Data.Complex.Basic

/-!
# Formalization of MathOverflow 385252:
# Irreducible Representations of `U(n)` as Subgroups of `U(d)`

MathOverflow 385252 asks: given an irreducible unitary representation `R_{n,d} ⊂ U(d)`
of the `n`-dimensional complex unitary group `U(n)` with `d > n`, what is known about
how `R_{n,d}` sits inside `U(d)` and about the homogeneous space `U(d) / R_{n,d}`?

We formalize concrete complex unitary groups `UnitaryGrp n` (`U(n)` over `ℂ`), unitary
representations `UnitaryRep n d`, invariant subspaces, irreducibility, Schur scalar
commutants, centralizers, left-coset homogeneous spaces `U(d) / R_{n,d}`, and the
concrete exterior-square irreducible representations `Λ²(ℂⁿ) ⊂ U(n(n-1)/2)` (`d > n`
for all `n ≥ 4`), including the exceptional symmetric-space embedding
`SU(4)/{±I} ≅ SO(6) ⊂ U(6)` with `U(6) / R_{4,6} ≅ SU(6) / SO(6)`:

- **Part 1 (Center of `U(d)`, Schur Centralizer & Homogeneous Space `U(d)/R_{n,d}`)**:
  For every `d ≥ 1`, the center of `U(d)` is exactly `{z · I_d | |z|² = 1}`. For any
  unitary representation `ρ : U(n) → U(d)` with scalar commutant, the centralizer of
  `R_{n,d} = im(ρ)` in `U(d)` equals `Z(U(d))`, `ρ` sends `Z(U(n))` into `Z(U(d))`, and
  `U(d)` acts transitively on the left-coset space `U(d) / R_{n,d}` with stabilizer of
  the basepoint equal to `R_{n,d}`.
- **Part 2 (Universal Exterior-Square Irreps `R_{n, C(n,2)} ⊂ U(C(n,2))` for all `n ≥ 4`)**:
  For every `n ≥ 4`, `d = n(n-1)/2 > n`, and the exterior square `ρ_{Λ²,n} : U(n) → U(d)`
  is a genuine unitary representation with exact kernel `{±I_n}`, genuine irreducibility
  (`IsIrrep`), scalar commutant (`Z_{U(d)}(im ρ) = Z(U(d))`), strict properness
  (`im ρ ⊊ U(d)`), and non-normality in `U(d)` (so `U(d)/R_{n,d}` is a genuine non-group
  homogeneous space).
- **Part 3 (Exceptional Symmetric-Space Structure for `R_{4,6} = Λ²(ℂ⁴) ⊂ U(6)`)**:
  For `n = 4, d = 6`, `ρ_{Λ²,4}(U)` preserves the non-degenerate symmetric Pfaffian form
  `J₆` up to `det₄(U)` (`ρ(U)ᵀ J₆ ρ(U) = det₄(U) · J₆`), so the Cartan map
  `Ψ(g) = g J₆ gᵀ` descends projectively to the homogeneous space `U(6) / R_{4,6}`
  (realizing `SU(6) / SO(6)`) and separates distinct cosets.
-/

namespace OMA.S_mo_385252

/-! ### 1. Concrete Complex Matrices & Unitary Group `U(n)` -/

/-- Finite sum of complex numbers over `Fin n`. -/
def csum : (n : Nat) → (Fin n → ℂ) → ℂ
  | 0, _ => 0
  | n + 1, f => csum n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Concrete `n × n` complex matrices. -/
abbrev CMat (n : Nat) := Fin n → Fin n → ℂ

/-- Identity `n × n` complex matrix. -/
def cmatOne (n : Nat) : CMat n :=
  fun i j => if i = j then 1 else 0

/-- Scalar multiple `z · I_n`. -/
def cmatScalar (n : Nat) (z : ℂ) : CMat n :=
  fun i j => if i = j then z else 0

/-- Matrix multiplication on `CMat n`. -/
def cmatMul {n : Nat} (A B : CMat n) : CMat n :=
  fun i j => csum n (fun k => A i k * B k j)

/-- Matrix transpose on `CMat n`. -/
def cmatTranspose {n : Nat} (A : CMat n) : CMat n :=
  fun i j => A j i

/-- Conjugate transpose (Hermitian adjoint) on `CMat n`. -/
def cmatAdjoint {n : Nat} (A : CMat n) : CMat n :=
  fun i j => starRingEnd ℂ (A j i)

/-- Matrix-vector multiplication on `ℂⁿ`. -/
def cmatVec {n : Nat} (A : CMat n) (v : Fin n → ℂ) : Fin n → ℂ :=
  fun i => csum n (fun j => A i j * v j)

/-- Concrete `n`-dimensional complex unitary group `U(n)`. -/
structure UnitaryGrp (n : Nat) where
  mat : CMat n
  adj_mul : cmatMul (cmatAdjoint mat) mat = cmatOne n
  mul_adj : cmatMul mat (cmatAdjoint mat) = cmatOne n

/-- Scalar unitary matrix `z · I_n` for `|z|² = 1`. -/
def IsScalarUnitary {n : Nat} (A : UnitaryGrp n) : Prop :=
  ∃ z : ℂ, Complex.normSq z = 1 ∧ A.mat = cmatScalar n z

/-- Center of `U(n)`: elements commuting with all of `U(n)`. -/
def InCenter {n : Nat} (A : UnitaryGrp n) : Prop :=
  ∀ B : UnitaryGrp n, cmatMul A.mat B.mat = cmatMul B.mat A.mat

/-! ### 2. Unitary Representations, Irreducibility, Centralizer & Coset Space -/

/-- A unitary representation `ρ : U(n) → U(d)`. -/
structure UnitaryRep (n d : Nat) where
  toFun : UnitaryGrp n → UnitaryGrp d
  map_mul : ∀ A B C : UnitaryGrp n,
    cmatMul A.mat B.mat = C.mat →
    cmatMul (toFun A).mat (toFun B).mat = (toFun C).mat

/-- Image subgroup `R_{n,d} = im(ρ) ⊆ U(d)`. -/
def InImage {n d : Nat} (ρ : UnitaryRep n d) (g : UnitaryGrp d) : Prop :=
  ∃ U : UnitaryGrp n, (ρ.toFun U).mat = g.mat

/-- Centralizer of `im(ρ)` inside `U(d)`. -/
def InCentralizer {n d : Nat} (ρ : UnitaryRep n d) (g : UnitaryGrp d) : Prop :=
  ∀ U : UnitaryGrp n, cmatMul g.mat (ρ.toFun U).mat = cmatMul (ρ.toFun U).mat g.mat

/-- A `ℂ`-linear subspace `W ⊆ ℂᵈ` invariant under `ρ(U(n))`. -/
def IsInvariantSubspace {n d : Nat} (ρ : UnitaryRep n d) (W : (Fin d → ℂ) → Prop) : Prop :=
  W (fun _ => 0) ∧
  (∀ u v : Fin d → ℂ, W u → W v → W (fun i => u i + v i)) ∧
  (∀ (c : ℂ) (v : Fin d → ℂ), W v → W (fun i => c * v i)) ∧
  (∀ (U : UnitaryGrp n) (v : Fin d → ℂ), W v → W (cmatVec (ρ.toFun U).mat v))

/-- Irreducibility of `ρ : U(n) → U(d)`: `d ≥ 1` and only `{0}` and `ℂᵈ` are invariant. -/
def IsIrrep {n d : Nat} (ρ : UnitaryRep n d) : Prop :=
  1 ≤ d ∧ ∀ W : (Fin d → ℂ) → Prop, IsInvariantSubspace ρ W →
    (∀ v : Fin d → ℂ, W v → v = fun _ => 0) ∨ (∀ v : Fin d → ℂ, W v)

/-- Scalar commutant property (Schur's lemma): every `M ∈ M_d(ℂ)` commuting with `im(ρ)` is scalar. -/
def HasScalarCommutant {n d : Nat} (ρ : UnitaryRep n d) : Prop :=
  ∀ M : CMat d,
    (∀ U : UnitaryGrp n, cmatMul M (ρ.toFun U).mat = cmatMul (ρ.toFun U).mat M) →
    ∃ z : ℂ, M = cmatScalar d z

/-- Left-coset equivalence `g₁⁻¹ g₂ ∈ im(ρ)` defining the homogeneous space `U(d) / R_{n,d}`. -/
def SameCoset {n d : Nat} (ρ : UnitaryRep n d) (g₁ g₂ : UnitaryGrp d) : Prop :=
  ∃ U : UnitaryGrp n, cmatMul (cmatAdjoint g₁.mat) g₂.mat = (ρ.toFun U).mat

/-! ### 3. Exterior-Square Dimension `C(n, 2)` and Pfaffian Form `J₆` & `det₄` -/

/-- Dimension `n(n - 1)/2` of the exterior square `Λ²(ℂⁿ)`. -/
def choose2 (n : Nat) : Nat :=
  n * (n - 1) / 2

/--
Canonical symmetric Pfaffian bilinear form `J₆` on `Λ²(ℂ⁴) ≅ ℂ⁶` in the ordered pair
basis `{(0,1), (0,2), (1,2), (0,3), (1,3), (2,3)}`:
`(e_a ∧ e_b) ∧ (e_c ∧ e_d) = J₆(p, q) · (e₀ ∧ e₁ ∧ e₂ ∧ e₃)`.
-/
def pfaffianJ6 : CMat 6 :=
  fun i j =>
    match i.val, j.val with
    | 0, 5 | 5, 0 => 1
    | 1, 4 | 4, 1 => -1
    | 2, 3 | 3, 2 => 1
    | _, _ => 0

/-- Concrete `4 × 4` determinant via Laplace expansion along row 0. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : ℂ) : ℂ :=
  a00 * (a11 * a22 - a12 * a21) -
  a01 * (a10 * a22 - a12 * a20) +
  a02 * (a10 * a21 - a11 * a20)

/-- Concrete `4 × 4` determinant on `CMat 4`. -/
def det4 (A : CMat 4) : ℂ :=
  let f0 : Fin 4 := ⟨0, by decide⟩
  let f1 : Fin 4 := ⟨1, by decide⟩
  let f2 : Fin 4 := ⟨2, by decide⟩
  let f3 : Fin 4 := ⟨3, by decide⟩
  A f0 f0 * det3 (A f1 f1) (A f1 f2) (A f1 f3) (A f2 f1) (A f2 f2) (A f2 f3) (A f3 f1) (A f3 f2) (A f3 f3) -
  A f0 f1 * det3 (A f1 f0) (A f1 f2) (A f1 f3) (A f2 f0) (A f2 f2) (A f2 f3) (A f3 f0) (A f3 f2) (A f3 f3) +
  A f0 f2 * det3 (A f1 f0) (A f1 f1) (A f1 f3) (A f2 f0) (A f2 f1) (A f2 f3) (A f3 f0) (A f3 f1) (A f3 f3) -
  A f0 f3 * det3 (A f1 f0) (A f1 f1) (A f1 f2) (A f2 f0) (A f2 f1) (A f2 f2) (A f3 f0) (A f3 f1) (A f3 f2)

/-- Cartan symmetric-space map `Ψ(g) = g · J₆ · gᵀ` on `U(6)`. -/
def cartanMap6 (g : UnitaryGrp 6) : CMat 6 :=
  cmatMul (cmatMul g.mat pfaffianJ6) (cmatTranspose g.mat)

/-! ### 4. Main Theorem -/

/--
Structural characterization of irreducible unitary representations `R_{n,d} ⊂ U(d)`
(`d > n`) and their homogeneous spaces `U(d) / R_{n,d}` (MathOverflow 385252):

1. **Center, Schur Centralizer & Coset Space**:
   - For all `d ≥ 1`, `InCenter A ↔ IsScalarUnitary A`.
   - For any unitary rep `ρ : U(n) → U(d)` with `d ≥ 1` and `HasScalarCommutant ρ`:
     `InCentralizer ρ g ↔ IsScalarUnitary g`; `ρ` sends `Z(U(n))` into `Z(U(d))`; and
     `SameCoset ρ` is an equivalence relation on `U(d)` whose basepoint stabilizer is
     exactly `InImage ρ`.
2. **Universal Exterior-Square Irreps `R_{n, C(n,2)} ⊂ U(C(n,2))` (`n ≥ 4`, `d > n`)**:
   For every `n ≥ 4`, `n < choose2 n` and there exists a unitary representation
   `ρ : UnitaryRep n (choose2 n)` that is genuinely irreducible (`IsIrrep ρ`), has scalar
   commutant (`HasScalarCommutant ρ`), has exact kernel `{±I_n}`, is a strict proper
   subgroup of `U(choose2 n)`, and is NOT normal in `U(choose2 n)`.
3. **Exceptional Symmetric-Space Structure at `(n, d) = (4, 6)` (`Λ²(ℂ⁴) ⊂ U(6)`)**:
   There exists a unitary representation `ρ : UnitaryRep 4 6` that is irreducible, has
   scalar commutant, has exact kernel `{±I_4}`, preserves the symmetric Pfaffian form `J₆`
   up to `det₄(U)` (`ρ(U)ᵀ J₆ ρ(U) = det₄(U) · J₆`), and whose Cartan map `Ψ(g) = g J₆ gᵀ`
   descends projectively to `U(6) / im(ρ)` (`SameCoset ρ g₁ g₂ → ∃ z, |z|² = 1 ∧ Ψ(g₂) = z · Ψ(g₁)`)
   while separating distinct cosets in `U(6) / im(ρ)`.
-/
theorem main :
    -- Part 1a: Exact center of U(d) for all d ≥ 1
    (∀ (d : Nat), 1 ≤ d → ∀ A : UnitaryGrp d, InCenter A ↔ IsScalarUnitary A) ∧
    -- Part 1b: Exact centralizer, center image & coset-space stabilizer for Schur-irrep ρ
    (∀ (n d : Nat) (ρ : UnitaryRep n d), 1 ≤ d → HasScalarCommutant ρ →
      (∀ g : UnitaryGrp d, InCentralizer ρ g ↔ IsScalarUnitary g) ∧
      (∀ A : UnitaryGrp n, InCenter A → IsScalarUnitary (ρ.toFun A)) ∧
      (∀ g : UnitaryGrp d, SameCoset ρ g g) ∧
      (∀ g₁ g₂ : UnitaryGrp d, SameCoset ρ g₁ g₂ → SameCoset ρ g₂ g₁) ∧
      (∀ g₁ g₂ g₃ : UnitaryGrp d, SameCoset ρ g₁ g₂ → SameCoset ρ g₂ g₃ → SameCoset ρ g₁ g₃) ∧
      (∀ g : UnitaryGrp d,
        (∃ I : UnitaryGrp d, I.mat = cmatOne d ∧ SameCoset ρ I g) ↔ InImage ρ g)) ∧
    -- Part 2: Universal exterior-square irreps R_{n, C(n,2)} ⊂ U(C(n,2)) for all n ≥ 4
    (∀ n : Nat, 4 ≤ n →
      n < choose2 n ∧
      ∃ ρ : UnitaryRep n (choose2 n),
        IsIrrep ρ ∧
        HasScalarCommutant ρ ∧
        (∀ U : UnitaryGrp n,
          (ρ.toFun U).mat = cmatOne (choose2 n) ↔
            U.mat = cmatOne n ∨ U.mat = cmatScalar n (-1)) ∧
        (∃ g : UnitaryGrp (choose2 n), ¬ InImage ρ g) ∧
        (∃ (g : UnitaryGrp (choose2 n)) (U : UnitaryGrp n),
          ¬ ∃ V : UnitaryGrp n,
            cmatMul (cmatMul g.mat (ρ.toFun U).mat) (cmatAdjoint g.mat) = (ρ.toFun V).mat)) ∧
    -- Part 3: Exceptional Pfaffian / Cartan symmetric-space structure for R_{4,6} = Λ²(ℂ⁴) ⊂ U(6)
    (∃ ρ : UnitaryRep 4 6,
      IsIrrep ρ ∧
      HasScalarCommutant ρ ∧
      (∀ U : UnitaryGrp 4,
        (ρ.toFun U).mat = cmatOne 6 ↔ U.mat = cmatOne 4 ∨ U.mat = cmatScalar 4 (-1)) ∧
      (∀ U : UnitaryGrp 4,
        cmatMul (cmatMul (cmatTranspose (ρ.toFun U).mat) pfaffianJ6) (ρ.toFun U).mat =
          fun i j => det4 U.mat * pfaffianJ6 i j) ∧
      (∀ g₁ g₂ : UnitaryGrp 6, SameCoset ρ g₁ g₂ →
        ∃ z : ℂ, Complex.normSq z = 1 ∧
          cartanMap6 g₂ = fun i j => z * cartanMap6 g₁ i j) ∧
      (∃ g₁ g₂ : UnitaryGrp 6,
        ∀ z : ℂ, cartanMap6 g₂ ≠ fun i j => z * cartanMap6 g₁ i j)) := by
  sorry

end OMA.S_mo_385252
