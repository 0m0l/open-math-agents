import Mathlib

/-!
Source: https://mathoverflow.net/questions/500549

The proposed Helffer–Sjöstrand pairing is
`λ(f(A)φ) = f(α) λ(φ)` for a generalized eigenfunctional
`λ ∘ AΦ = α • λ`. The question asks whether it holds, including outside the spectrum.

We state the proposed identity in the special case of a bounded self-adjoint operator
on complex ℓ², a real generalized eigenvalue outside its spectrum, and a real-valued
smooth compactly supported symbol. For bounded self-adjoint operators, the operator
defined by the Helffer–Sjöstrand formula is the continuous spectral calculus `cfc f A`.
The existential test vector expresses that the pairing is defined as well as giving
the claimed value. A counterexample in this special case refutes the general proposal.

For the test space we use a countable Hilbert presentation of a nuclear Fréchet space.
The topology is induced by the joint map to the product of Hilbert spaces with closed
image. The defining Hilbert seminorms come from the coordinate maps. Each next
seminorm dominates the preceding one through a nuclear map given by a summable
series of rank-one maps. This certifies nuclearity via the defining seminorms.
-/

namespace OMA.S_mo_500549

noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2

instance : Nontrivial H := by
  refine ⟨⟨lp.single 2 (0 : ℤ) (1 : ℂ), 0, ?_⟩⟩
  intro e
  have h := congrArg (fun x : H => x 0) e
  simp at h

noncomputable instance : ContinuousFunctionalCalculus ℂ (H →L[ℂ] H) IsStarNormal :=
  IsStarNormal.instContinuousFunctionalCalculus

noncomputable instance : ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint :=
  IsSelfAdjoint.instContinuousFunctionalCalculus

def Nuclear (B : H →L[ℂ] H) : Prop :=
  ∃ (u : ℤ → H →L[ℂ] ℂ) (v : ℤ → H),
    Summable (fun n => ‖u n‖ * ‖v n‖) ∧
    ∀ x, HasSum (fun n => u n x • v n) (B x)

def HasNuclearPresentation (Φ : Type) [AddCommGroup Φ] [Module ℂ Φ]
    [TopologicalSpace Φ] : Prop :=
  ∃ p : ℕ → (Φ →L[ℂ] H),
    Topology.IsEmbedding (fun x n => p n x) ∧
    IsClosed (Set.range (fun x n => p n x)) ∧
    ∀ n, ∃ B : H →L[ℂ] H, Nuclear B ∧ p n = B.comp (p (n + 1))

theorem main :
    ∀ (Φ : Type) [AddCommGroup Φ] [Module ℂ Φ] [TopologicalSpace Φ],
      HasNuclearPresentation Φ →
      ∀ (j : Φ →L[ℂ] H), Function.Injective j → DenseRange j →
      ∀ (A : H →L[ℂ] H) (AΦ : Φ →L[ℂ] Φ), IsSelfAdjoint A →
      (∀ x, j (AΦ x) = A (j x)) →
      ∀ (ell : Φ →L[ℂ] ℂ), ell ≠ 0 →
      ∀ α : ℝ, α ∉ spectrum ℝ A →
      (∀ x, ell (AΦ x) = (α : ℂ) * ell x) →
      ∀ (f : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
      ∀ φ : Φ, ∃ ψ : Φ, j ψ = cfc f A (j φ) ∧ ell ψ = (f α : ℂ) * ell φ := by
  sorry

end OMA.S_mo_500549
