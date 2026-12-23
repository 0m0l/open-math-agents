import Mathlib.Logic.Basic

/-!
# Problem mo-265689: Endomorphism of a Jacobian

Formalizes the torsion-action criterion determining when an algebraic integer
`h(π) = f(π) / m ∈ 𝒪_K` in the center `K = ℚ(π)` of `End_k(J(C)) ⊗ ℚ` actually
lies in the endomorphism order `𝒪 = End_k(J(C)) ∩ K`:

1. **Exact Torsion-Annihilation Criterion on `ℤ^n` (Tate-Module / Lattice Model)**:
   For any `n × n` integer endomorphism matrix `F` (modeling `f(π)` on the
   `2g`-dimensional Tate/homology lattice) and any `m ≥ 1`, `F` is divisible by
   `m` in `M_n(ℤ)` (`∃ Ψ, m · Ψ = F`, i.e. `f(π)/m ∈ End`) if and only if `F`
   annihilates the `m`-torsion `(ℤ/mℤ)^n` (`∀ v i, (m : Int) ∣ (F v)_i`),
   equivalently `(m : Int) ∣ F_{i,j}` for all `i, j`.
2. **Coprime Prime-Power Decomposition**: For coprime `m₁, m₂ ≥ 1`, `F` is
   divisible by `m₁ * m₂` in `M_n(ℤ)` if and only if `F` is divisible by `m₁`
   and by `m₂` separately (reducing the criterion to prime powers `ℓ^e ∥ m`).
3. **Frobenius-Verschiebung Order & Quadratic Integrality (`g = 1`)**:
   For any `2 × 2` integer Frobenius matrix `Π` satisfying `Π² - t Π + q I = 0`,
   the Verschiebung `V = t I - Π` lies in `M_2(ℤ)` and satisfies
   `Π V = V Π = q I` (so `q / π ∈ 𝒪` unconditionally). Moreover, for
   `h(X) = (X - a) / m`, whenever `m ∣ (t - 2a)` and `m² ∣ (a² - t a + q)`,
   if `m · Ψ = Π - a I`, then `Ψ` satisfies the monic integral quadratic
   equation `Ψ² - ((t - 2a)/m) Ψ + ((a² - ta + q)/m²) I = 0`.
4. **Explicit Isogenous Pair over `𝔽_5` (`q = 5, t = 2, h(X) = (X - 1)/2`)**:
   Exhibits two explicit `2 × 2` integer Frobenius matrices `Π₁, Π₂` with the
   same Weil polynomial `X² - 2X + 5` (same isogeny class over `𝔽_5`, `#E(𝔽_5)=4`)
   such that `h(Π₁) ∈ M_2(ℤ)` (with `h(Π₁)² = -I`, `2`-torsion rational) while
   `h(Π₂) ∉ M_2(ℤ)` (failing `2`-torsion annihilation).
-/

namespace OMA.S_mo_265689

/-- Finite sum `∑_{i : Fin n} f i` over `Int`. -/
def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f (Fin.last n)

/-- Matrix-vector product `(A v)_i = ∑_j A_{i,j} v_j` on `ℤ^n`. -/
def matVec {n : Nat} (A : Fin n → Fin n → Int) (v : Fin n → Int) (i : Fin n) : Int :=
  sumFin n (fun j => A i j * v j)

/-- Scalar multiplication `(m · A)_{i,j} = m * A_{i,j}` on `M_n(ℤ)`. -/
def matScale {n : Nat} (m : Int) (A : Fin n → Fin n → Int) : Fin n → Fin n → Int :=
  fun i j => m * A i j

/-- Concrete `2 × 2` integer matrix (modeling `End` on the `2`-dimensional
    Tate/homology lattice of a genus-1 curve). -/
structure Mat2 where
  a11 : Int
  a12 : Int
  a21 : Int
  a22 : Int

/-- Addition of `2 × 2` integer matrices. -/
def Mat2.add (A B : Mat2) : Mat2 :=
  ⟨A.a11 + B.a11, A.a12 + B.a12, A.a21 + B.a21, A.a22 + B.a22⟩

/-- Subtraction of `2 × 2` integer matrices. -/
def Mat2.sub (A B : Mat2) : Mat2 :=
  ⟨A.a11 - B.a11, A.a12 - B.a12, A.a21 - B.a21, A.a22 - B.a22⟩

/-- Scalar multiplication on `2 × 2` integer matrices. -/
def Mat2.smul (c : Int) (A : Mat2) : Mat2 :=
  ⟨c * A.a11, c * A.a12, c * A.a21, c * A.a22⟩

/-- Matrix multiplication on `2 × 2` integer matrices. -/
def Mat2.mul (A B : Mat2) : Mat2 :=
  ⟨A.a11 * B.a11 + A.a12 * B.a21,
   A.a11 * B.a12 + A.a12 * B.a22,
   A.a21 * B.a11 + A.a22 * B.a21,
   A.a21 * B.a12 + A.a22 * B.a22⟩

/-- The `2 × 2` identity matrix `I`. -/
def Mat2.one : Mat2 := ⟨1, 0, 0, 1⟩

/-- The `2 × 2` zero matrix `0`. -/
def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩

/-- Explicit Frobenius matrix `Π₁ = [[1, -2], [2, 1]]` over `𝔽_5` (`End = ℤ[i]`). -/
def frobE1 : Mat2 := ⟨1, -2, 2, 1⟩

/-- Explicit Frobenius matrix `Π₂ = [[0, -5], [1, 2]]` over `𝔽_5` (`End = ℤ[2i]`). -/
def frobE2 : Mat2 := ⟨0, -5, 1, 2⟩

/-- Main theorem for `mo-265689`: exact torsion-annihilation criterion,
    coprime decomposition, Frobenius-Verschiebung integrality, and explicit
    isogenous elliptic-curve separation over `𝔽_5`. -/
theorem main :
    -- (1) Exact torsion-annihilation criterion on M_n(ℤ)
    (∀ (n m : Nat) (F : Fin n → Fin n → Int), m ≥ 1 →
      ((∃ Ψ : Fin n → Fin n → Int, matScale (m : Int) Ψ = F) ↔
       (∀ (v : Fin n → Int) (i : Fin n), (m : Int) ∣ matVec F v i)) ∧
      ((∃ Ψ : Fin n → Fin n → Int, matScale (m : Int) Ψ = F) ↔
       (∀ i j : Fin n, (m : Int) ∣ F i j))) ∧
    -- (2) Coprime prime-power decomposition
    (∀ (n m1 m2 : Nat) (F : Fin n → Fin n → Int),
      m1 ≥ 1 → m2 ≥ 1 → Nat.gcd m1 m2 = 1 →
      ((∃ Ψ, matScale ((m1 * m2 : Nat) : Int) Ψ = F) ↔
       (∃ Ψ1, matScale (m1 : Int) Ψ1 = F) ∧
       (∃ Ψ2, matScale (m2 : Int) Ψ2 = F))) ∧
    -- (3) Frobenius-Verschiebung order & quadratic integrality
    (∀ (P : Mat2) (t q : Int),
      Mat2.add (Mat2.sub (Mat2.mul P P) (Mat2.smul t P)) (Mat2.smul q Mat2.one) = Mat2.zero →
      let V := Mat2.sub (Mat2.smul t Mat2.one) P
      Mat2.mul P V = Mat2.smul q Mat2.one ∧
      Mat2.mul V P = Mat2.smul q Mat2.one ∧
      (∀ (a m t' q' : Int) (Ψ : Mat2), m ≥ 1 →
        t - 2 * a = m * t' →
        a * a - t * a + q = m * m * q' →
        Mat2.smul m Ψ = Mat2.sub P (Mat2.smul a Mat2.one) →
        Mat2.add (Mat2.sub (Mat2.mul Ψ Ψ) (Mat2.smul t' Ψ)) (Mat2.smul q' Mat2.one) = Mat2.zero)) ∧
    -- (4) Concrete isogenous pair over 𝔽_5 (X² - 2X + 5, h(X) = (X - 1)/2)
    (Mat2.add (Mat2.sub (Mat2.mul frobE1 frobE1) (Mat2.smul 2 frobE1)) (Mat2.smul 5 Mat2.one) = Mat2.zero ∧
     Mat2.add (Mat2.sub (Mat2.mul frobE2 frobE2) (Mat2.smul 2 frobE2)) (Mat2.smul 5 Mat2.one) = Mat2.zero ∧
     (∃ Ψ : Mat2, Mat2.smul 2 Ψ = Mat2.sub frobE1 Mat2.one ∧
       Mat2.mul Ψ Ψ = Mat2.smul (-1) Mat2.one) ∧
     (¬ ∃ Ψ : Mat2, Mat2.smul 2 Ψ = Mat2.sub frobE2 Mat2.one)) := by
  sorry

end OMA.S_mo_265689
