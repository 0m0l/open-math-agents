import Mathlib

namespace OMA.S_mo_357892

open Polynomial
open scoped Classical

noncomputable section

def curve {K : Type} [Field K] (a b : K) : WeierstrassCurve.Affine K :=
  ⟨0, 0, 0, a, b⟩

-- Evaluate a section of O(n) on the projective line, with none denoting infinity.
def value (n : ℕ) (p : ℂ[X]) : Option ℂ → ℂ
  | some t => p.eval t
  | none => p.coeff n

def generic (p : ℂ[X]) : RatFunc ℂ := algebraMap ℂ[X] (RatFunc ℂ) p

-- Use a minimal Weierstrass model on both charts of the projective line.
-- S records smooth fibres of its resolution lost to further point blowups.
-- The section has weighted coordinates (u,v,w), giving (u/w²,v/w³) off w = 0.
theorem main :
    ∀ (d m : ℕ) (A B u v w : ℂ[X]) (S : Finset (Option ℂ)),
      A.natDegree ≤ 4 * d → B.natDegree ≤ 6 * d →
      (∀ t : ℂ, ¬ ((X - C t) ^ 4 ∣ A ∧ (X - C t) ^ 6 ∣ B)) →
      (¬ ((X : ℂ[X]) ^ 4 ∣ reflect (4 * d) A ∧ (X : ℂ[X]) ^ 6 ∣ reflect (6 * d) B)) →
      u.natDegree ≤ 2 * (d + m) → v.natDegree ≤ 3 * (d + m) → w.natDegree ≤ m →
      w ≠ 0 →
      (∀ t, value m w t = 0 → value (2 * (d + m)) u t ≠ 0) →
      let E := curve (generic A) (generic B)
      ∀ [E.IsElliptic], (∀ c : ℂ, E.j ≠ algebraMap ℂ (RatFunc ℂ) c) →
      ∀ h : E.Nonsingular (generic u / generic w ^ 2) (generic v / generic w ^ 3),
      addOrderOf (WeierstrassCurve.Affine.Point.some _ _ h) = 0 →
      ∃ t : Option ℂ, t ∉ S ∧
        let F := curve (value (4 * d) A t) (value (6 * d) B t)
        let z := value m w t
        -- When z vanishes the section specializes to the identity.
        F.Δ ≠ 0 ∧ (z = 0 ∨
          ∃ ht : F.Nonsingular (value (2 * (d + m)) u t / z ^ 2) (value (3 * (d + m)) v t / z ^ 3),
            addOrderOf (WeierstrassCurve.Affine.Point.some _ _ ht) ≠ 0) := by sorry

end

end OMA.S_mo_357892
