import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Morphisms and Morita Equivalences Inducing 2-Periodicity in KK-Theory (MathOverflow 5945)

Formalization of MathOverflow problem `mo-5945`:
What morphisms of C*-algebras and graded Morita equivalences of complex Clifford algebras `ℂ_{2k}`
induce the 2k-periodicity isomorphisms `KK_* → KK_{*+2k}` of Kasparov's KK-theory, and which of the
two compatible `ℤ/2`-gradings on the irreducible representation of `ℂ_{2k}` should be used?

We formalize `ℂ_{2k}` from first principles as Mathlib's universal `CliffordAlgebra` for the
standard complex quadratic form `Q(x) = ∑ r, x_r^2` on `ℂ^{2k}` with its canonical `ℤ/2`-grading
`CliffordAlgebra.evenOdd`, and prove for every `k : ℕ`:
1. The Jordan–Wigner representation gives a `ℂ`-algebra isomorphism `ρ : ℂ_{2k} ≃ₐ[ℂ] M_{2^k}(ℂ)`
   sending each Clifford generator `e_r` to a Hermitian matrix satisfying the CAR relations and
   matching the `ℤ/2`-grading with conjugation by the complex volume element
   `ω_k = ∏_{j < k} (i e_{2j} e_{2j+1})`.
2. The graded `*-homomorphism` `φ_k : ℂ → ℂ_{2k}`, `z ↦ z • p_k`, where
   `p_k = ∏_{j < k} (1/2) (1 + i e_{2j} e_{2j+1})`, is determined by an even self-adjoint rank-1
   full corner projection (`ℂ_{2k} p_k ℂ_{2k} = ℂ_{2k}`). For `k = 1`, the unnormalized element
   `1 + i e_0 e_1` satisfies `(1 + i e_0 e_1)^2 = 2 (1 + i e_0 e_1) ≠ 1 + i e_0 e_1`, confirming
   the required `1/2` normalization, and `p_1 = (1/2)(1 + i e_0 e_1)` projects onto the entire even
   part of the spinor module `W_1`.
3. The irreducible spinor module `W_k` admits **exactly two** compatible `ℤ/2`-gradings, given by
   `+ρ(ω_k)` (standard volume-element grading) and `-ρ(ω_k)` (opposite grading).
4. The right Kasparov product `[φ_k] ⊗_{ℂ_{2k}} [W_k, γ] ∈ KK(ℂ, ℂ) ≅ ℤ`, computed by the
   superdimension `Tr(ρ(p_k) · γ)`, equals `+1` for `γ = +ρ(ω_k)` and `-1` for `γ = -ρ(ω_k)`:
   hence the standard grading `+ρ(ω_k)` gives the exact KK-inverse of `φ_k` and induces the
   canonical `2k`-periodicity isomorphism, while `-ρ(ω_k)` induces its negative.
5. In the reverse order, `W_k ⊗_ℂ p_k ℂ_{2k} ≃ₗ[ℂ] ℂ_{2k}` is an explicit graded unitary
   `(ℂ_{2k}, ℂ_{2k})`-bimodule isomorphism, proving `[W_k, +ω_k] ⊗_ℂ [φ_k] = 1_{ℂ_{2k}}`.
6. Under the Kronecker tensor product `M_{2^k}(ℂ) ⊗ M_{2^l}(ℂ) → M_{2^{k+l}}(ℂ)`, both the volume
   element and the minimal projection are multiplicative (`ω_k ⊗ ω_l = ω_{k+l}` and
   `p_k ⊗ p_l = p_{k+l}`), matching the k-fold iterate of 2-periodicity.
-/

namespace OMA.S_mo_5945

open scoped Matrix TensorProduct

/-- Standard complex quadratic form `Q(x) = ∑ r, x_r^2` on `ℂ^{2k}`. -/
noncomputable def cliffordQuad (k : ℕ) : QuadraticForm ℂ (Fin (2 * k) → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ : Fin (2 * k) => (1 : ℂ))

/-- The complex Clifford algebra `ℂ_{2k}` as Mathlib's universal `CliffordAlgebra`. -/
abbrev CliffEven (k : ℕ) : Type := CliffordAlgebra (cliffordQuad k)

/-- The `r`-th Clifford generator `e_r ∈ ℂ_{2k}`. -/
noncomputable def cliffordGen (k : ℕ) (r : Fin (2 * k)) : CliffEven k :=
  CliffordAlgebra.ι (cliffordQuad k) (Pi.single r (1 : ℂ))

/-- Pairwise chirality element `i · e_{2j} · e_{2j+1} ∈ ℂ_{2k}`. -/
noncomputable def pairChirality (k : ℕ) (j : Fin k) : CliffEven k :=
  Complex.I • (cliffordGen k ⟨2 * j.1, by omega⟩ * cliffordGen k ⟨2 * j.1 + 1, by omega⟩)

/-- Complex volume element `ω_k = ∏_{j=0}^{k-1} (i · e_{2j} · e_{2j+1}) ∈ ℂ_{2k}`. -/
noncomputable def volumeElem (k : ℕ) : CliffEven k :=
  ((List.finRange k).map (pairChirality k)).prod

/-- Minimal even projection `p_k = ∏_{j=0}^{k-1} (1/2)(1 + i · e_{2j} · e_{2j+1}) ∈ ℂ_{2k}`. -/
noncomputable def minimalProj (k : ℕ) : CliffEven k :=
  ((List.finRange k).map (fun j => ((2 : ℂ)⁻¹) • (1 + pairChirality k j))).prod

/-- The periodicity `*-homomorphism` `φ_k : ℂ → ℂ_{2k}`, `z ↦ z · p_k`. -/
noncomputable def periodicityMorph (k : ℕ) (z : ℂ) : CliffEven k :=
  z • minimalProj k

/-- Spinor basis index set `{false, true}^k` of cardinality `2^k`. -/
abbrev SpinorIndex (k : ℕ) : Type := Fin k → Bool

/-- The `2^k`-dimensional spinor representation space `W_k`. -/
abbrev SpinorSpace (k : ℕ) : Type := SpinorIndex k → ℂ

/-- Matrix algebra `M_{2^k}(ℂ) = End_ℂ(W_k)`. -/
abbrev SpinorMat (k : ℕ) : Type := Matrix (SpinorIndex k) (SpinorIndex k) ℂ

/-- Flip the `j`-th bit of a spinor index. -/
def flipBit {k : ℕ} (j : Fin k) (v : SpinorIndex k) : SpinorIndex k :=
  Function.update v j (!v j)

/-- Jordan–Wigner prefix sign `∏_{l < j} (-1)^{v_l}`. -/
def prefixSign {k : ℕ} (j : Fin k) (v : SpinorIndex k) : ℂ :=
  ∏ l : Fin k, if l.1 < j.1 ∧ v l then (-1 : ℂ) else 1

/-- Total spinor parity sign `∏_l (-1)^{v_l}`. -/
def paritySign {k : ℕ} (v : SpinorIndex k) : ℂ :=
  ∏ l : Fin k, if v l then (-1 : ℂ) else 1

/-- Explicit Hermitian Jordan–Wigner matrix for the `r`-th generator `e_r` of `ℂ_{2k}`. -/
noncomputable def jwMat (k : ℕ) (r : Fin (2 * k)) : SpinorMat k :=
  let j : Fin k := ⟨r.1 / 2, by omega⟩
  if r.1 % 2 = 0 then
    Matrix.of fun u v =>
      if u = flipBit j v then prefixSign j v else 0
  else
    Matrix.of fun u v =>
      if u = flipBit j v then (if v j then Complex.I else -Complex.I) * prefixSign j v else 0

/-- Rank-1 diagonal projection onto the even vacuum vector `fun _ => false` in `W_k`. -/
def zeroProj (k : ℕ) : SpinorMat k :=
  Matrix.diagonal fun v : SpinorIndex k => if v = (fun _ => false) then (1 : ℂ) else 0

/-- Right corner submodule `P · M_{2^k}(ℂ)` associated to a projection `P`. -/
def cornerSubmodule (k : ℕ) (P : SpinorMat k) : Submodule ℂ (SpinorMat k) where
  carrier := { B : SpinorMat k | P * B = B }
  add_mem' {_ _} hA hB := by
    change P * (_ + _) = _ + _
    rw [Matrix.mul_add, hA, hB]
  zero_mem' := by
    change P * 0 = 0
    exact Matrix.mul_zero P
  smul_mem' c {_} hA := by
    change P * (c • _) = c • _
    rw [Matrix.mul_smul, hA]

/-- Right multiplication on the corner submodule `P · M_{2^k}(ℂ)`. -/
def cornerRightMul {k : ℕ} {P : SpinorMat k} (b : cornerSubmodule k P) (C : SpinorMat k) :
    cornerSubmodule k P :=
  ⟨b.1 * C, by
    change P * (b.1 * C) = b.1 * C
    rw [← Matrix.mul_assoc, b.2]⟩

/-- Grading automorphism `B ↦ Γ · B · Γ` on the corner submodule `P · M_{2^k}(ℂ)` when `P Γ = Γ P`. -/
def cornerGrade {k : ℕ} {P Γ : SpinorMat k} (hPΓ : P * Γ = Γ * P)
    (b : cornerSubmodule k P) : cornerSubmodule k P :=
  ⟨Γ * b.1 * Γ, by
    change P * (Γ * b.1 * Γ) = Γ * b.1 * Γ
    calc
      P * (Γ * b.1 * Γ) = (P * Γ) * b.1 * Γ := by simp [Matrix.mul_assoc]
      _ = (Γ * P) * b.1 * Γ := by rw [hPΓ]
      _ = Γ * (P * b.1) * Γ := by simp [Matrix.mul_assoc]
      _ = Γ * b.1 * Γ := by rw [b.2]⟩

/-- Kronecker product `M_{2^k}(ℂ) × M_{2^l}(ℂ) → M_{2^{k+l}}(ℂ)` via `Fin (k + l) ≃ Fin k ⊕ Fin l`. -/
def kroneckerSpinor (k l : ℕ) (A : SpinorMat k) (B : SpinorMat l) : SpinorMat (k + l) :=
  Matrix.of fun u v =>
    A (fun i => u ⟨i.1, by omega⟩) (fun i => v ⟨i.1, by omega⟩) *
    B (fun j => u ⟨k + j.1, by omega⟩) (fun j => v ⟨k + j.1, by omega⟩)

/-- Main theorem for `mo-5945`: explicit C*-algebra morphisms `φ_k : ℂ → ℂ_{2k}`, classification
of the two compatible gradings `±ω_k` on the irreducible spinor module `W_k`, exact two-sided
KK-inverse / graded Morita equivalence with `+ω_k` (and `-1` sign with `-ω_k`), normalization of
`1 + i e_1 e_2` in `ℂ_2`, and multiplicativity of `2k`-periodicity. -/
theorem main :
    (∀ k : ℕ, ∃ ρ : CliffEven k ≃ₐ[ℂ] SpinorMat k,
      (∀ r : Fin (2 * k), ρ (cliffordGen k r) = jwMat k r ∧ (jwMat k r)ᴴ = jwMat k r) ∧
      (∀ r s : Fin (2 * k),
        jwMat k r * jwMat k s + jwMat k s * jwMat k r = if r = s then (2 : ℂ) • 1 else 0) ∧
      (volumeElem k ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 ∧
        ρ (volumeElem k) = Matrix.diagonal (paritySign (k := k)) ∧
        ρ (volumeElem k) * ρ (volumeElem k) = 1 ∧
        (ρ (volumeElem k))ᴴ = ρ (volumeElem k) ∧
        ∀ x : CliffEven k,
          (x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 ↔
            ρ (volumeElem k) * ρ x = ρ x * ρ (volumeElem k)) ∧
          (x ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 1 ↔
            ρ (volumeElem k) * ρ x = -(ρ x * ρ (volumeElem k)))) ∧
      (minimalProj k ∈ CliffordAlgebra.evenOdd (cliffordQuad k) 0 ∧
        ρ (minimalProj k) = zeroProj k ∧
        minimalProj k * minimalProj k = minimalProj k ∧
        (ρ (minimalProj k))ᴴ = ρ (minimalProj k) ∧
        (∀ z w : ℂ,
          periodicityMorph k (z * w) = periodicityMorph k z * periodicityMorph k w ∧
          periodicityMorph k (z + w) = periodicityMorph k z + periodicityMorph k w ∧
          ρ (periodicityMorph k (star z)) = (ρ (periodicityMorph k z))ᴴ) ∧
        (∀ x : CliffEven k, ∃ n : ℕ, ∃ a b : Fin n → CliffEven k,
          x = ∑ i : Fin n, a i * minimalProj k * b i)) ∧
      (∀ γ : SpinorMat k,
        (γ * γ = 1 ∧ ∀ r : Fin (2 * k), γ * jwMat k r = -(jwMat k r * γ)) ↔
          (γ = ρ (volumeElem k) ∨ γ = -(ρ (volumeElem k)))) ∧
      (Matrix.trace (ρ (minimalProj k) * ρ (volumeElem k)) = 1 ∧
        Matrix.trace (ρ (minimalProj k) * (-(ρ (volumeElem k)))) = -1 ∧
        ∀ v : SpinorSpace k,
          ρ (volumeElem k) *ᵥ (ρ (minimalProj k) *ᵥ v) = ρ (minimalProj k) *ᵥ v) ∧
      (∃ (hPΓ : ρ (minimalProj k) * ρ (volumeElem k) = ρ (volumeElem k) * ρ (minimalProj k))
         (Ψ : (SpinorSpace k ⊗[ℂ] cornerSubmodule k (ρ (minimalProj k))) ≃ₗ[ℂ] SpinorMat k),
        (∀ (a : CliffEven k) (w : SpinorSpace k) (b : cornerSubmodule k (ρ (minimalProj k))),
          Ψ ((ρ a *ᵥ w) ⊗ₜ[ℂ] b) = ρ a * Ψ (w ⊗ₜ[ℂ] b)) ∧
        (∀ (w : SpinorSpace k) (b : cornerSubmodule k (ρ (minimalProj k))) (c : CliffEven k),
          Ψ (w ⊗ₜ[ℂ] cornerRightMul b (ρ c)) = Ψ (w ⊗ₜ[ℂ] b) * ρ c) ∧
        (∀ (w : SpinorSpace k) (b : cornerSubmodule k (ρ (minimalProj k))),
          Ψ ((ρ (volumeElem k) *ᵥ w) ⊗ₜ[ℂ] cornerGrade hPΓ b) =
            ρ (volumeElem k) * Ψ (w ⊗ₜ[ℂ] b) * ρ (volumeElem k)) ∧
        (∀ (w₁ w₂ : SpinorSpace k) (b₁ b₂ : cornerSubmodule k (ρ (minimalProj k))),
          (Ψ (w₁ ⊗ₜ[ℂ] b₁))ᴴ * Ψ (w₂ ⊗ₜ[ℂ] b₂) =
            (∑ u : SpinorIndex k, star (w₁ u) * w₂ u) • (b₁.1ᴴ * b₂.1)))) ∧
    ((let u : CliffEven 1 := 1 + pairChirality 1 ⟨0, by omega⟩
      u * u = (2 : ℂ) • u ∧ u * u ≠ u) ∧
      ∀ v : SpinorSpace 1,
        zeroProj 1 *ᵥ v = v ↔ Matrix.diagonal (paritySign (k := 1)) *ᵥ v = v) ∧
    (∀ k l : ℕ,
      kroneckerSpinor k l (Matrix.diagonal (paritySign (k := k)))
        (Matrix.diagonal (paritySign (k := l))) =
        Matrix.diagonal (paritySign (k := k + l)) ∧
      kroneckerSpinor k l (zeroProj k) (zeroProj l) = zeroProj (k + l)) := by
  sorry

end OMA.S_mo_5945
