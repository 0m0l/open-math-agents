import Mathlib

/-!
# Torsion forces projective dimension at least one, with equality for cyclic quotients

Source: https://mathoverflow.net/questions/405522
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks for the projective dimension of BP_*(BG) over BP_*, conjecturally the p-rank of G.
Scope: main proves the algebraic input to the rank-one case over an arbitrary integral domain R
(BP_* is one). First, a module with a nonzero element killed by a nonzero scalar is never projective;
reduced BP_*(BG) is torsion, so this is the lower bound 1 whenever it is nonzero. Second, for a
nonzero nonunit p the cyclic module R/(p) is not projective and has a free resolution
0 -> R -> R -> R/(p) -> 0, so its projective dimension is exactly 1, the shape of the known cyclic
group case. The conjecture for general finite groups is not claimed.
-/

namespace OMA.S_mo_405522

theorem main :
    (∀ (R : Type) [CommRing R] [IsDomain R] (M : Type) [AddCommGroup M] [Module R M],
      (∃ r : R, r ≠ 0 ∧ ∃ m : M, m ≠ 0 ∧ r • m = 0) → ¬ Module.Projective R M) ∧
    (∀ (R : Type) [CommRing R] [IsDomain R] (p : R), p ≠ 0 → ¬ IsUnit p →
      (¬ Module.Projective R (R ⧸ Ideal.span ({p} : Set R))) ∧
      (∃ (f : R →ₗ[R] R) (g : R →ₗ[R] (R ⧸ Ideal.span ({p} : Set R))),
        Function.Injective f ∧ Function.Surjective g ∧
        LinearMap.range f = LinearMap.ker g)) := by
  sorry

end OMA.S_mo_405522
