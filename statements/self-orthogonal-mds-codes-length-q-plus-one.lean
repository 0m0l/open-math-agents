import Mathlib

/-!
# Self-orthogonal MDS codes of length `q + 1` and dimension `(q - 1)/2` over non-prime fields

Source: https://arxiv.org/html/2611.30048v2#Thmconjecture1
Credit: @SkylerIreland

Let `q = p^m` where `p` is an odd prime, `m ≥ 2` and `q ≥ 25`. A linear code `C ⊆ 𝔽_q^n` of
dimension `k` is MDS if its minimum Hamming distance is `n - k + 1`. It is (Euclidean)
self-orthogonal if `∑_{i=1}^n u_i v_i = 0` for all `u, v ∈ C`. Conjecture 1 of Shu Liu
(arXiv:2611.30048v2): no self-orthogonal MDS code over `𝔽_q` has length `q + 1` and dimension
`(q - 1)/2`. (Version 2 proves this for prime `q` and for `q = 9`; the remaining case is
`q = p^m ≥ 25` with `m ≥ 2`.)

`𝔽_q` is `GaloisField p m`; a linear code of length `n` is a subspace of `Fin n → 𝔽_q`; the
weight of a word is its number of nonzero coordinates, and the minimum distance of a code is the
least weight of a nonzero codeword.
-/

namespace OMA.S_self_orthogonal_mds_codes_length_q_plus_one

variable {F : Type} [Field F] {n : ℕ}

/-- Hamming weight: the number of nonzero coordinates of a word. -/
noncomputable def weight (v : Fin n → F) : ℕ := {i : Fin n | v i ≠ 0}.ncard

/-- Minimum Hamming distance of a linear code: the least weight of a nonzero codeword. -/
noncomputable def minDist (C : Submodule F (Fin n → F)) : ℕ :=
  sInf {w : ℕ | ∃ v ∈ C, v ≠ 0 ∧ weight v = w}

/-- `C` is MDS: its minimum distance is `n - k + 1`, where `k` is its dimension. -/
def IsMDS (C : Submodule F (Fin n → F)) : Prop :=
  minDist C = n - Module.finrank F C + 1

/-- `C` is (Euclidean) self-orthogonal: `∑ i, u i * v i = 0` for all `u v ∈ C`. -/
def IsSelfOrthogonal (C : Submodule F (Fin n → F)) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∑ i, u i * v i = 0

theorem main : ∀ (p m : ℕ) [Fact p.Prime], p ≠ 2 → 2 ≤ m → 25 ≤ p ^ m →
    ¬ ∃ C : Submodule (GaloisField p m) (Fin (p ^ m + 1) → GaloisField p m),
      Module.finrank (GaloisField p m) C = (p ^ m - 1) / 2 ∧ IsMDS C ∧ IsSelfOrthogonal C := by
  sorry

end OMA.S_self_orthogonal_mds_codes_length_q_plus_one
