import Mathlib

namespace OMA.S_mo_222859

/-! Dijkhuizen–Noumi §4. We use the coordinate algebra interpretation of SU_q.
Only relations valid already for U_q are needed, so determinant one is unnecessary.
The mixed RTT identity is (4.7), writing the inverse matrix as the adjoint. -/
namespace LiftQ
variable {R : Type} [Ring R] [StarRing R] [Algebra ℝ R] {n : ℕ}

noncomputable def rhs (q : ℝ) (U V : Fin n → R) (i j : Fin n) : R :=
  (if i = j then q else 1) • (U i * star (V j)) +
    if i = j then (q - q⁻¹) • (∑ k ∈ Finset.Ioi i, U k * star (V k)) else 0

structure QuantumMatrix (q : ℝ) (t : Fin n → Fin n → R) : Prop where
  row : ∀ r i j, i < j → t r i * t r j = q • (t r j * t r i)
  cross : ∀ r s, r < s → ∀ i j, i < j →
    t r i * t s j - t s j * t r i = (q - q⁻¹) • (t r j * t s i)
  commute : ∀ r s, r < s → ∀ i j, i < j → t s i * t r j = t r j * t s i
  unitRow : ∀ r s, (∑ k, t r k * star (t s k)) = if r = s then 1 else 0
  unitCol : ∀ j i, (∑ k, star (t k j) * t k i) = if j = i then 1 else 0
  mixed : ∀ r s i j, (if r = s then q else 1) • (star (t r j) * t s i) +
    (if r = s then (q - q⁻¹) • (∑ k ∈ Finset.Iio s, star (t k j) * t k i) else 0)
      = rhs q (t s) (t r) i j

/-- Relations (4.1) with involution on the algebraic direct sum indexed by ℤ.
On input grade k, Z moves to k-1, W to k+1, C and D preserve grade.
Testing homogeneous inputs suffices by finite support. Constant coefficients
also express exactly the ordinary relations on H by forgetting grades. -/
structure Sphere (q : ℝ) (Z W : ℤ → Fin n → R) (C D : ℤ → R) : Prop where
  adj : ∀ k i, W k i = star (Z (k+1) i)
  sc : ∀ k, star (C k) = C k
  sd : ∀ k, star (D k) = D k
  zz : ∀ k i j, i < j → Z (k-1) i * Z k j = q • (Z (k-1) j * Z k i)
  ww : ∀ k i j, i < j → q • (W (k+1) i * W k j) = W (k+1) j * W k i
  wz : ∀ k i j, i ≠ j → W (k-1) j * Z k i = q • (Z (k+1) i * W k j)
  diag : ∀ k j, W (k-1) j * Z k j = Z (k+1) j * W k j +
    (1 - q^2) • (∑ i ∈ Finset.Iio j, Z (k+1) i * W k i) -
    ((1 - q^2) * (q⁻¹)^2) • D k
  radius : ∀ k, (∑ i, Z (k+1) i * W k i) = C k + (q⁻¹)^2 • D k

def X (A B : Fin n → R) (a : ℝ) (i : Fin n) := a • A i + B i

/-- (4.6) with α=δ=1, γ=-β acting by a(k), θ the forward shift. -/
def Lift (q : ℝ) (A B : Fin n → R) (a : ℤ → ℝ) : Prop :=
  Sphere q (fun k => X A B (a k)) (fun k i => star (X A B (a (k+1)) i))
    (fun _ => 1) (fun k => (a k)^2 • (1 : R))

end LiftQ
open LiftQ

/-- The last-row representation on H and the q-shift lift on finite sequences.
No boundedness of the latter on the completion is asserted. -/
theorem main : ∀ (m : ℕ) (q : ℝ), 0 < q → q < 1 →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (t : Fin (m+2) → Fin (m+2) → (H →L[ℂ] H)), QuantumMatrix q t →
      Lift q (t 0) (t (Fin.last (m+1))) (fun _ => 0) ∧
      ∀ r : ℝ, Lift q (t 0) (t (Fin.last (m+1))) (fun k => r * q ^ (-k)) := by sorry

end OMA.S_mo_222859
