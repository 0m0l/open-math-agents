import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# A finite-sample criterion for harmonic pushforward under an arbitrary map

Source: user82836, https://mathoverflow.net/questions/223753 (CC BY-SA 3.0).
Credit: @NotAnonymous33

For a general smooth f, df X is only a field along f. Ask for a harmonic
Y on N with Y(f p) = df_p(X p) for every p. If f is not onto, this is
an extension question. We also give the exact uniqueness test. Neither
harmonicity of f nor even harmonicity of the input is needed.

Use Hodge harmonicity on metrically dual one-forms. The criterion also
works with the rough Laplacian. For each positive smooth weight w on N
use the Hilbert space H of harmonic fields in L²(w dvol). This standard
Hilbert model uses two local elliptic facts. A limit in weighted L² is
locally L² and solves the same equation distributionally, hence is
smooth by elliptic regularity. Interior estimates bound point evaluation
by a local L² norm, controlled by the weighted norm on compact balls.
Thus H is closed and its evaluations ev are continuous linear maps.
On closed N just take w=1. In general test whether *some* weight and
bound C work. Every smooth field belongs to such a space: choose a
positive smooth integrable density by summing a locally finite compactly
supported partition of unity with positive coefficients making the
integrals summable, and divide its density by 1 plus the squared norm
of the field. Two fields can similarly be included in a common space.

The theorem works for every Hilbert realization. E p and V q are the
tangent fibers, D is df. Each test uses only finitely many p and tangent
vectors v at f p, the measured pairings with D X and the fixed target
evaluation kernels. Squaring the norm on the right gives a finite Gram
matrix test. The test contains no unknown extension. For uniqueness
without a norm restriction, use the last equivalence in all weights.
-/

namespace OMA.S_mo_223753
open InnerProductSpace
open scoped RealInnerProductSpace
noncomputable section

variable {M N H : Type} {E : M → Type} {V : N → Type}
  [∀ p, NormedAddCommGroup (E p)] [∀ p, NormedSpace ℝ (E p)]
  [∀ q, NormedAddCommGroup (V q)] [∀ q, InnerProductSpace ℝ (V q)]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def kernels (f : M → N) (ev : ∀ z, H →L[ℝ] V z) (i : Σ p, V (f p)) : H :=
  (toDual ℝ H).symm ((innerSL ℝ i.2).comp (ev (f i.1)))

def data (f : M → N) (D : ∀ p, E p →ₗ[ℝ] V (f p)) (X : ∀ p, E p)
    (i : Σ p, V (f p)) : ℝ := ⟪i.2, D i.1 (X i.1)⟫

def pushes (f : M → N) (D : ∀ p, E p →ₗ[ℝ] V (f p)) (X : ∀ p, E p)
    (ev : ∀ z, H →L[ℝ] V z) (Y : H) : Prop :=
  ∀ p, ev (f p) Y = D p (X p)

theorem main : ∀ (f : M → N) (D : ∀ p, E p →ₗ[ℝ] V (f p)) (X : ∀ p, E p)
    (ev : ∀ z, H →L[ℝ] V z),
    (∀ C : ℝ, 0 ≤ C →
      ((∃ Y : H, ‖Y‖ ≤ C ∧ pushes f D X ev Y) ↔
        ∀ c : (Σ p, V (f p)) →₀ ℝ,
          |Finsupp.linearCombination ℝ (data f D X) c| ≤
            C * ‖Finsupp.linearCombination ℝ (kernels f ev) c‖)) ∧
    (∀ Y : H, pushes f D X ev Y →
      ((∀ Z : H, pushes f D X ev Z → Z = Y) ↔
        ∀ W : H, (∀ p, ev (f p) W = 0) → W = 0)) := by
  sorry

end
end OMA.S_mo_223753
