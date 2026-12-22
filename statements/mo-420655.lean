import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.Basic

/-! # Homogeneity and Fréchet derivative of continuous symmetric multilinear polynomials
Source: https://mathoverflow.net/questions/420655 (question body)

Let `H` be a complex normed vector space (such as a complex Hilbert space) and
`A : ContinuousMultilinearMap ℂ (fun _ : Fin d => H) ℂ` a continuous symmetric
`d`-linear functional (`∀ σ m, A (m ∘ σ) = A m`). Define `p_A v := A (fun _ => v)`.
Then:
1. `p_A` is homogeneous of degree `d`: `p_A (c • v) = c ^ d * p_A v`, so its zero
   locus is invariant under nonzero scaling (`c ≠ 0 → (p_A (c • v) = 0 ↔ p_A v = 0)`).
2. For `0 < d`, the Fréchet derivative satisfies
   `fderiv ℂ p_A v w = (d : ℂ) * A (Function.update (fun _ => v) ⟨0, hd⟩ w)`.
3. Euler's identity holds: `fderiv ℂ p_A v v = (d : ℂ) * p_A v`.

Credit: @yhay81

This formalizes the basic homogeneity and Fréchet derivative properties of `p_A` used
in the question body to define projective varieties in `P(H)`; it does not address the
question's main problem on the homotopy groups of transverse intersections of such
varieties.
-/

namespace OMA.S_mo_420655

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] (d : ℕ)
      (A : ContinuousMultilinearMap ℂ (fun _ : Fin d => H) ℂ),
      (∀ (σ : Equiv.Perm (Fin d)) (m : Fin d → H), A (m ∘ σ) = A m) →
      (∀ (c : ℂ) (v : H), A (fun _ => c • v) = c ^ d * A (fun _ => v)) ∧
      (∀ (c : ℂ) (v : H), c ≠ 0 → (A (fun _ => c • v) = 0 ↔ A (fun _ => v) = 0)) ∧
      (∀ (hd : 0 < d) (v w : H),
        fderiv ℂ (fun x : H => A (fun _ => x)) v w =
          (d : ℂ) * A (Function.update (fun _ => v) ⟨0, hd⟩ w)) ∧
      (∀ v : H,
        fderiv ℂ (fun x : H => A (fun _ => x)) v v = (d : ℂ) * A (fun _ => v)) := by
  sorry

end OMA.S_mo_420655
