-- Credit: @MBimrose
import OMAReductions.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1
import Mathlib

/-!
# Reduction of `LatinSquare.latinSquareNearTransversal.R2.H1.R1.H2` (even order)

`H2` asks: every Latin square `T : LatinSquare n` with `n` even that is isotopic to the Cayley
table of a group `G` (`h (T.mat i j) = f i * g j`, `f g h : Fin n ≃ G`) has a partial transversal
of size `n - 1`.

The statement is true — Goddyn & Halász, *All group-based Latin squares possess near
transversals*, arXiv:1905.07071, J. Combin. Des. 28 (2020), Theorem 2 — and the literature's
proof, via Hall–Paige, splits on the single dichotomy a group offers here: it either carries a
**complete mapping** (a permutation `σ` with `x ↦ x * σ x` injective, equivalently a transversal
of its Cayley table) or it does not.  That is the split below.

* `H1` (complete-mapping case) is elementary: the cells `(f⁻¹ x, g⁻¹ (σ x))`, `x ≠ 1`, are a
  partial transversal of size `n - 1` — rows injective because `f` is, columns because `g` and
  `σ` are, symbols because `x ↦ x * σ x` is.  This is the same argument as the merged odd-order
  sibling step `...R2.H1.R1.H1`, where `σ = id` works since squaring is a bijection on a group of
  odd order.  A kernel-checked, sorry-free proof of the group-level content of `H1`
  (`near_of_complete_mapping`, `near_of_odd_order`) is banked in
  `proofs/LatinSquare.latinSquareNearTransversal.R2.H1.R1.H2.lemmas.lean`; `H1` follows by
  transporting along the isotopy `f, g, h`.
* `H2` (no complete-mapping case) is the genuine residual: an even-order group with no complete
  mapping still has a near transversal.  By Hall–Paige those are exactly the groups with a
  non-trivial *cyclic* Sylow 2-subgroup, and Goddyn–Halász Lemma 3 builds the near transversal
  there from an independent set of a prism/Möbius-ladder graph over the Burnside decomposition
  `G = ⟨b⟩ ⋉ K` (`K` odd, normal).  The Lean library available here has neither Hall–Paige
  (Wilcox 2009, which uses CFSG) nor Burnside's normal 2-complement theorem, so the case is
  stated honestly as the open input it is; it is strictly weaker than `H2`.

`main` is the exhaustive classical split on `∃ σ, Function.Injective (fun x => x * σ x)`.
-/

open Finset

namespace OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1

/-- The complete-mapping case of the even-order near-transversal step: the group behind `T` has a
permutation `σ` with `x ↦ x * σ x` injective. -/
def H1 : Prop :=
  ∀ (n : ℕ) (T : LatinSquare n), Even n → 2 ≤ n →
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      (∀ i j, h (T.mat i j) = f i * g j) ∧
      (∃ σ : G ≃ G, Function.Injective (fun x : G => x * σ x))) →
    ∃ S : Finset (Fin n × Fin n),
      S.card = n - 1 ∧
      Function.Injective (fun x : S => x.val.1) ∧
      Function.Injective (fun x : S => x.val.2) ∧
      Function.Injective (fun x : S => T.mat x.val.1 x.val.2)

/-- The no-complete-mapping case of the even-order near-transversal step (Goddyn–Halász Lemma 3;
its proof needs Hall–Paige and Burnside's normal 2-complement theorem). -/
def H2 : Prop :=
  ∀ (n : ℕ) (T : LatinSquare n), Even n → 2 ≤ n →
    (∃ (G : Type) (_ : Group G) (f g h : Fin n ≃ G),
      (∀ i j, h (T.mat i j) = f i * g j) ∧
      (¬ ∃ σ : G ≃ G, Function.Injective (fun x : G => x * σ x))) →
    ∃ S : Finset (Fin n × Fin n),
      S.card = n - 1 ∧
      Function.Injective (fun x : S => x.val.1) ∧
      Function.Injective (fun x : S => x.val.2) ∧
      Function.Injective (fun x : S => T.mat x.val.1 x.val.2)

/-- The exhaustive case split: an even-order group-based square either admits a complete mapping
of its group or it does not, so `H1` and `H2` together give the step. -/
theorem main : H1 → H2 → OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1.H2 := by
  intro h1 h2 n T hn hn2 hgrp
  classical
  obtain ⟨G, instG, f, g, h, hmat⟩ := hgrp
  letI := instG
  by_cases hcm : ∃ σ : G ≃ G, Function.Injective (fun x : G => x * σ x)
  · exact h1 n T hn hn2 ⟨G, instG, f, g, h, hmat, hcm⟩
  · exact h2 n T hn hn2 ⟨G, instG, f, g, h, hmat, hcm⟩

end OMA.R_LatinSquare_latinSquareNearTransversal_R2_H1_R1_H2_R1
