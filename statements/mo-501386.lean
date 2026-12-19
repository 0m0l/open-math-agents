import Mathlib

/-!
https://mathoverflow.net/questions/501386

The question has two parts. (a) "For which k can F_k be embedded in the Sobolev space
W^{beta,2}_loc(X) (for given beta > 0)?", an open-ended request for a characterization.
(b) "Gemini claims that, for all beta > 0, F_k is contained in W^{beta,2}_loc(X) if and
only if k is in W^{beta,2}_loc(X x X). Is this correct, and if so, how can it be proven?"
This statement formalizes and settles only (b): `main` is the claimed equivalence (for every
domain, kernel and beta), and it is proved false. Part (a), a general characterization of
the kernels with the embedding, is NOT addressed; the counterexample only shows that the
same-order Sobolev regularity of the kernel is not sufficient for the embedding.

The proposed equivalence compares inclusion of a scalar reproducing kernel
Hilbert space in a local Sobolev space with the same regularity of its kernel
on the product. We use the Hilbert feature representation: the functions are
the inner products with feature vectors and the kernel is their Gram matrix.
The orthogonal complement of the closed feature span contributes only the
zero function. The open Euclidean domain is represented in a finite
dimensional real normed space with Lebesgue measure; its norm and normalization
of Lebesgue measure do not affect local membership. Functions are extended
arbitrarily off the open domain. We use the standard modulus of smoothness
characterization of the Hilbert Sobolev space, equivalently the Besov space
with both indices two. For each compact subset take the L² moduli of finite
differences of order strictly above the smoothness at all sufficiently small
dyadic scales. Their scale-normalized bounds must be square summable.
The answer to (b) is no, and main is disproved on the real line with smoothness
3/4. Lacunary features with frequencies 256^n give a globally Lipschitz
kernel, which therefore has local Sobolev order 3/4 on the plane. Yet the
space contains the real or imaginary part of the lacunary series
sum (3/128)^n e^(i 256^n x), whose smoothness is only log(128/3)/log 256,
about 0.68.
The question had no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_501386

open MeasureTheory
open scoped ENNReal InnerProductSpace

def diff {E V : Type*} [Add E] [Sub V] (h : E) : ℕ → (E → V) → E → V
  | 0, f => f
  | k+1, f => fun x => diff h k f (x+h) - diff h k f x

def localSob {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) (U : Set E) (s : ℝ) (f : E → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → K ⊆ U →
    MemLp f 2 (μ.restrict K) ∧ ∃ (N : ℕ) (b : ℕ → ℝ), Summable (fun j => (b j)^2) ∧
      ∀ j ≥ N, ∀ h : E, ‖h‖ ≤ (1/2:ℝ)^j →
        eLpNorm (diff h (⌊s⌋₊+1) f) 2 (μ.restrict K) ≤
          ENNReal.ofReal (b j * ((2:ℝ)^(-s))^j)

theorem main : ∀ (E H : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (U : Set E), IsOpen U → ∀ (Φ : E → H) (s : ℝ), 0 < s →
    ((∀ v : H, localSob μ U s (fun x => ⟪v, Φ x⟫_ℝ)) ↔
     localSob (μ.prod μ) (U ×ˢ U) s (fun xy => ⟪Φ xy.2, Φ xy.1⟫_ℝ)) := by sorry

end OMA.S_mo_501386
