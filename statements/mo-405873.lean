import Mathlib

/-!
Source: https://mathoverflow.net/questions/405873
Title: Stabilizer of the Bryant-Harvey associative calibration
Credit: @kent234535
-/

namespace OMA.S_mo_405873

noncomputable section

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin (4 * n + 3))

def coord {n : ℕ} (i : Fin (4 * n + 3)) (u : Space n) : ℝ := u i

def blkIdx (n : ℕ) (k : Fin n) (j : Fin 4) : Fin (4 * n + 3) :=
  ⟨3 + 4 * k.1 + j.1, by omega⟩

def omegaI (n : ℕ) (u v : Space n) : ℝ :=
  ∑ k : Fin n,
    (-u (blkIdx n k 1) * v (blkIdx n k 0) + u (blkIdx n k 0) * v (blkIdx n k 1) +
      u (blkIdx n k 3) * v (blkIdx n k 2) - u (blkIdx n k 2) * v (blkIdx n k 3))

def omegaJ (n : ℕ) (u v : Space n) : ℝ :=
  ∑ k : Fin n,
    (-u (blkIdx n k 2) * v (blkIdx n k 0) - u (blkIdx n k 3) * v (blkIdx n k 1) +
      u (blkIdx n k 0) * v (blkIdx n k 2) + u (blkIdx n k 1) * v (blkIdx n k 3))

def omegaK (n : ℕ) (u v : Space n) : ℝ :=
  ∑ k : Fin n,
    (-u (blkIdx n k 3) * v (blkIdx n k 0) + u (blkIdx n k 2) * v (blkIdx n k 1) -
      u (blkIdx n k 1) * v (blkIdx n k 2) + u (blkIdx n k 0) * v (blkIdx n k 3))

def wedge3 {E : Type*} (a b c : E → ℝ) (u v w : E) : ℝ :=
  a u * b v * c w + b u * c v * a w + c u * a v * b w -
    a u * c v * b w - b u * a v * c w - c u * b v * a w

def wedge12 {E : Type*} (a : E → ℝ) (ω : E → E → ℝ) (u v w : E) : ℝ :=
  a u * ω v w + a v * ω w u + a w * ω u v

def phiK (n : ℕ) (u v w : Space n) : ℝ :=
  wedge3 (coord 0) (coord 1) (coord 2) u v w -
    wedge12 (coord 0) (omegaI n) u v w -
    wedge12 (coord 1) (omegaJ n) u v w +
    wedge12 (coord 2) (omegaK n) u v w

def isCalibratedPlane (n : ℕ) (P : Submodule ℝ (Space n)) : Prop :=
  Module.finrank ℝ P = 3 ∧
    ∃ b : Fin 3 → Space n,
      Orthonormal ℝ b ∧
      Submodule.span ℝ (Set.range b) = P ∧
      phiK n (b 0) (b 1) (b 2) = 1

def matAct (n : ℕ) (g : Matrix (Fin (4 * n + 3)) (Fin (4 * n + 3)) ℝ)
    (v : Space n) : Space n :=
  WithLp.toLp 2 (Matrix.mulVec g v.ofLp)

def isStabilizer (n : ℕ) (g : Matrix (Fin (4 * n + 3)) (Fin (4 * n + 3)) ℝ) : Prop :=
  g ∈ Matrix.specialOrthogonalGroup (Fin (4 * n + 3)) ℝ ∧
    ∀ u v w : Space n, phiK n (matAct n g u) (matAct n g v) (matAct n g w) = phiK n u v w

theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∀ P₁ P₂ : Submodule ℝ (Space n),
        isCalibratedPlane n P₁ →
        isCalibratedPlane n P₂ →
        ∃ g : Matrix (Fin (4 * n + 3)) (Fin (4 * n + 3)) ℝ,
          isStabilizer n g ∧
          matAct n g '' (P₁ : Set (Space n)) = (P₂ : Set (Space n)) := by
  sorry

end

end OMA.S_mo_405873
