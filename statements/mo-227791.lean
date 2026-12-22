import Mathlib

/-!
# Are singular critical points isolated for control systems on compact semisimple Lie groups?
Source: https://mathoverflow.net/questions/227791

The question asks whether the singular controls of a surjective, controllable
SU(n) endpoint map are all isolated for generic generating pairs. For the
continuous controls with the uniform norm, the answer is no. In every
dimension n at least three, all constant controls are singular for every
pair satisfying the premises.

The family U represents the solutions of the stated differential equation
with initial state the identity. The endpoint differential is taken in
the ambient matrix space and tested for surjectivity onto the translated
skew-Hermitian traceless tangent space. The generation hypothesis says that
any real matrix Lie subalgebra containing both generators contains all of
su(n). The surjectivity hypothesis is onto the full special unitary group.
Before taking the derivative we keep the usual matrix operator norm.
The assertion about every n at least three refutes the isolation claim in
the SU(n) setting. The case SU(2) and the other compact semisimple groups
mentioned in passing in the post are not treated. There are no answers or
comments on the source page.
-/

namespace OMA.S_mo_227791

open scoped Matrix.Norms.L2Operator

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Controls (T : ℝ) := C(Set.Icc (0 : ℝ) T, ℝ)

def IsSu {n : ℕ} (X : M n) : Prop :=
  star X = -X ∧ Matrix.trace X = 0

def Generates {n : ℕ} (A B : M n) : Prop :=
  letI : LieRing (M n) := LieRing.ofAssociativeRing
  ∀ L : LieSubalgebra ℝ (M n), A ∈ L → B ∈ L → ∀ X, IsSu X → X ∈ L

def Singular {n : ℕ} {T : ℝ} (V : Controls T → M n) (w : Controls T) : Prop :=
  ∃ X : M n, IsSu X ∧
    ∀ v : Controls T, fderiv ℝ V w v ≠ V w * X

theorem main :
    ∀ (n : ℕ) (_ : 3 ≤ n) (T : ℝ) (_ : 0 < T) (A B : M n),
      IsSu A → IsSu B →
      Generates A B →
      ∀ U : Controls T → ℝ → M n,
        (∀ w, U w 0 = 1) →
        (∀ w t, t ∈ Set.Icc 0 T → U w t ∈ Matrix.specialUnitaryGroup (Fin n) ℂ) →
        (∀ w t (ht : t ∈ Set.Icc 0 T),
          HasDerivWithinAt (U w) ((A + w ⟨t, ht⟩ • B) * U w t) (Set.Icc 0 T) t) →
        (∀ G ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, ∃ w, U w T = G) →
        ∀ c : ℝ,
          DifferentiableAt ℝ (fun w => U w T) (ContinuousMap.const _ c) ∧
          Singular (fun w => U w T) (ContinuousMap.const _ c) ∧
          ∀ ε : ℝ, 0 < ε → ∃ w : Controls T,
            0 < dist w (ContinuousMap.const _ c) ∧
            dist w (ContinuousMap.const _ c) < ε ∧ Singular (fun v => U v T) w := by
  sorry

end OMA.S_mo_227791
