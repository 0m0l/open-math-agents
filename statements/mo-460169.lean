import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace OMA.S_mo_460169

/-- The negative identity matrix `-I_n` as an element of `GL(n, ℝ)`. -/
def negId (n : ℕ) : Matrix.GeneralLinearGroup (Fin n) ℝ :=
  ⟨-1, -1, by simp, by simp⟩

/-- The discriminant `(tr M)^2 - 4 det M` of a `2 × 2` real matrix `M`,
which is nonzero precisely on the regular semisimple locus of `GL(2, ℝ)`. -/
def gl2Disc (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Matrix.trace M) ^ 2 - 4 * Matrix.det M

/-- The regular semisimple locus `G^reg ⊆ GL(2, ℝ)` of matrices with distinct
complex eigenvalues. -/
def gl2Reg : Set (Matrix.GeneralLinearGroup (Fin 2) ℝ) :=
  {g | gl2Disc g.val ≠ 0}

/-- The Harish-Chandra distribution character of the unitary principal series
representation `Ind_B^{GL(2, ℝ)}(1)`, given on hyperbolic regular elements by
`2 √|det M| / √((tr M)^2 - 4 det M)` and `0` on elliptic regular elements. -/
noncomputable def gl2PrincipalChar (M : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  if 0 < gl2Disc M then
    2 * Real.sqrt |Matrix.det M| / Real.sqrt (gl2Disc M)
  else
    0

/-- Structure and singularities of Harish-Chandra characters on `GL(n, ℝ)` (MO-460169):
1. For every `n`, `-I_n` lies in the center of `GL(n, ℝ)`, and any function `Θ : GL(n, ℝ) → ℝ`
   transforming by a nonzero scalar under multiplication by `-I_n` (as every irreducible
   admissible character does via its central character) is continuous at `-I_n` if and only if
   it is continuous at `I_n`.
2. The regular semisimple locus `G^reg ⊆ GL(2, ℝ)` is open, dense, `Ad(GL(2, ℝ))`-invariant,
   and does not contain `-I_2`.
3. The unitary principal series character `Θ` on `GL(2, ℝ)` is `Ad(GL(2, ℝ))`-invariant,
   invariant under `-I_2`, and `C^∞`-smooth (hence continuous) at every point of `G^reg`.
4. Negative answer at `-I_2`: `Θ` blows up on `G^reg` inside every neighborhood of `-I_2`;
   consequently `Θ` is discontinuous at `-I_2`, and no function continuous at `-I_2` can agree
   with `Θ` on `G^reg` in any neighborhood of `-I_2`. -/
theorem main :
    (∀ (n : ℕ),
      negId n ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin n) ℝ) ∧
      ∀ (Θ : Matrix.GeneralLinearGroup (Fin n) ℝ → ℝ) (c : ℝ),
        c ≠ 0 →
        (∀ g, Θ (negId n * g) = c * Θ g) →
        (ContinuousAt Θ (negId n) ↔ ContinuousAt Θ 1)) ∧
    (IsOpen gl2Reg ∧
      Dense gl2Reg ∧
      (∀ g h : Matrix.GeneralLinearGroup (Fin 2) ℝ, g ∈ gl2Reg → h * g * h⁻¹ ∈ gl2Reg) ∧
      negId 2 ∉ gl2Reg) ∧
    ((∀ g h : Matrix.GeneralLinearGroup (Fin 2) ℝ,
        gl2PrincipalChar (h * g * h⁻¹).val = gl2PrincipalChar g.val) ∧
      (∀ g : Matrix.GeneralLinearGroup (Fin 2) ℝ,
        gl2PrincipalChar (negId 2 * g).val = gl2PrincipalChar g.val) ∧
      (∀ g ∈ gl2Reg,
        ContDiffAt ℝ (⊤ : WithTop ℕ∞) (fun M : Fin 2 → Fin 2 → ℝ => gl2PrincipalChar (Matrix.of M)) g.val ∧
        ContinuousAt (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ => gl2PrincipalChar x.val) g)) ∧
    ((∀ U ∈ nhds (negId 2), ∀ M : ℝ, ∃ g ∈ U ∩ gl2Reg, M < gl2PrincipalChar g.val) ∧
      ¬ ContinuousAt (fun x : Matrix.GeneralLinearGroup (Fin 2) ℝ => gl2PrincipalChar x.val) (negId 2) ∧
      ∀ (f : Matrix.GeneralLinearGroup (Fin 2) ℝ → ℝ),
        ContinuousAt f (negId 2) →
        ∀ U ∈ nhds (negId 2), ∃ g ∈ U ∩ gl2Reg, f g ≠ gl2PrincipalChar g.val) := by
  sorry

end OMA.S_mo_460169
