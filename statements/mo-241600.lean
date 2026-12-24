import Mathlib

/-!
# Fourier solution of the two-component Jacobi integral eigenproblem

Source: https://mathoverflow.net/questions/241600
Credit: @Cameron-Lyons

We solve the original two-by-two equation in the question for real 0 < k < 1
on its stated contour. Use the angle θ as the parameter on the shifted
Jacobi segment, traversed from K+iK'/2 to −K+iK'/2. In this parametrization

  √k sn(u;k) = exp(iθ),   du = −dθ / |1 − k exp(2iθ)|,   0 ≤ θ ≤ π.

These are the elliptic-integral coordinates of that arc. Indeed the usual
Jacobi addition formula with u=F(φ;k)+iK'/2 gives the real and imaginary
parts of √k sn u as (1+k)sin φ and cos φ √(1−k²sin²φ), both divided by
1+k sin²φ. Differentiating the angle gives the stated differential. See
DLMF §22.8 and Betzios, Gürsoy and Papadoulaki, arXiv:1612.04792, §4.2.2
for the substitution. We take the signs and normalization of the matrix
in the posted question. In particular there is no factor 1/(2πi).
The integral below uses this parametrization directly, with the minus in
du canceling the leading minus in the equation. There are no added sides
of a rectangle and no analytic assumptions away from the contour.

The answer is a constructive spectral test. At zero we give all solutions
by their vanishing moments and an explicit family. At every other spectral
parameter one can choose a finite N. A matrix of size N+1 then determines
all eigenfunctions. The columns are explicit geometric iterations with a
certified bound at each step, so they can be computed to arbitrary precision.
The determinant condition is exact and holds for every sufficiently large N.
-/

namespace OMA.S_mo_241600

open Set MeasureTheory
open scoped Real

noncomputable section

abbrev Wave := ℝ → ℂ × ℂ
abbrev SeqC := ℕ → ℂ
abbrev arc := Icc (0:ℝ) π

def Z (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)
def snArc (k θ : ℝ) : ℂ := Z θ / (Real.sqrt k : ℂ)
def weight (k θ : ℝ) : ℝ := ‖1 - (k:ℂ) * Z θ ^ 2‖⁻¹

def row1 (k : ℝ) (S T x y : ℂ) : ℂ :=
  (1 - k*S*T)/(S-k*T) * x + (S-T)/(1-S*T) * y

def row2 (k : ℝ) (S T x y : ℂ) : ℂ :=
  (-(k:ℂ)*(S-T))/(1-(k:ℂ)^2*S*T) * x - (1-k*S*T)/(k*S-T) * y

def action (k : ℝ) (X : Wave) (θ : ℝ) : ℂ × ℂ :=
  ((k:ℂ) * ∫ s in arc, (weight k s : ℂ) *
    row1 k (snArc k θ) (snArc k s) (X s).1 (X s).2,
   (k:ℂ) * ∫ s in arc, (weight k s : ℂ) *
    row2 k (snArc k θ) (snArc k s) (X s).1 (X s).2)

def eigen (k : ℝ) (L : ℂ) (X : Wave) : Prop :=
  ContinuousOn X arc ∧ (∃ s ∈ arc, X s ≠ 0) ∧ ∀ s ∈ arc, action k X s = L • X s

def moment (k : ℝ) (X : Wave) (r : ℕ) :=
  ∫ s in arc, (weight k s : ℂ) * (Z s ^ r * (X s).1 + Z (-s) ^ r * (X s).2)

def zeroWave (k : ℝ) (m : ℕ) : Wave := fun s =>
  (Z s ^ (m+1) / (weight k s : ℂ), Z (-s) ^ (m+1) / (weight k s : ℂ))

def J (k : ℝ) (r j : ℕ) :=
  ∫ s in arc, (weight k s : ℂ) * (Z s ^ r * Z (-s) ^ j - Z (-s) ^ r * Z s ^ j)

def C (k : ℝ) : ℂ := (k:ℂ) * (Real.sqrt k : ℂ)

def series (k : ℝ) (m : SeqC) (z : ℂ) :=
  C k * ∑' j : ℕ, (k:ℂ)^j * (z^(j+1) * m j - z^j * m (j+1))

def build (k : ℝ) (L : ℂ) (m : SeqC) : Wave := fun s =>
  (series k m (Z (-s)) / L, -series k m (Z s) / L)

def step (k : ℝ) (L : ℂ) (m : SeqC) : SeqC := fun r =>
  C k / L * ∑' j : ℕ, (k:ℂ)^j * (J k r (j+1) * m j - J k r j * m (j+1))

def tailStep (k : ℝ) (L : ℂ) (N : ℕ) (m : SeqC) : SeqC :=
  step k L (fun j => if N < j then m j else 0)

def inc {N : ℕ} (i : Fin (N+1)) : SeqC := fun j => if j = i.val then 1 else 0

def term (k : ℝ) (L : ℂ) {N : ℕ} (i : Fin (N+1)) (b : ℕ) : SeqC :=
  (tailStep k L N)^[b] (step k L (inc i))

def column (k : ℝ) (L : ℂ) {N : ℕ} (i : Fin (N+1)) : SeqC :=
  fun r => ∑' b, term k L i b r

def secular (k : ℝ) (L : ℂ) (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℂ :=
  1 - Matrix.of (fun r i => column k L i r.val)

def lift (k : ℝ) (L : ℂ) {N : ℕ} (y : Fin (N+1) → ℂ) : SeqC :=
  fun r => ∑ i, y i * column k L i r

def bound (k : ℝ) (L : ℂ) := 4 * π * ‖C k / L‖ / (1-k)^2

def rate (k : ℝ) (L : ℂ) (N : ℕ) := bound k L * k^N

theorem main :
    ∀ k : ℝ, 0 < k → k < 1 →
      (∀ X : Wave, ContinuousOn X arc →
        ((∀ s ∈ arc, action k X s = 0) ↔ ∀ r, moment k X r = 0)) ∧
      (∀ m, eigen k 0 (zeroWave k m)) ∧
      ∀ L : ℂ, L ≠ 0 →
        (∃ N : ℕ, rate k L N < 1) ∧
        ∀ N : ℕ, rate k L N < 1 →
          (∀ (i : Fin (N+1)) (r : ℕ), HasSum (fun b => term k L i b r) (column k L i r) ∧
            ∀ b, ‖term k L i b r‖ ≤ bound k L * rate k L N ^ b) ∧
          ((∃ X, eigen k L X) ↔ (secular k L N).det = 0) ∧
          (∀ X : Wave, eigen k L X ↔ ∃ y : Fin (N+1) → ℂ, y ≠ 0 ∧
            (secular k L N).mulVec y = 0 ∧ EqOn X (build k L (lift k L y)) arc) := by
  sorry

end

end OMA.S_mo_241600
