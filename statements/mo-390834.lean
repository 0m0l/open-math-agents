import Mathlib

/-!
# The archimedean factor of a maximal compact subgroup of a unitary group
Source: https://mathoverflow.net/questions/390834

The asker studies a good maximal compact subgroup `K = ∏ K_v` of the adelic unitary group
`U(V')(𝔸)` of a hermitian space `V'` (dimension `n`) for a quadratic extension `E/F`, and asks
what `K` looks like; they guess `K_v = U(V')(𝔬_v)` at finite places and `K_v = U(p,q)` with
`p + q = n` at the archimedean places, and ask whether this is right.

At a real place `v` of `F` that does not split in `E` (so `E_v = ℂ`), `U(V')(F_v)` is the
indefinite unitary group `U(p,q)` of the hermitian form of signature `(p,q)` (for `p, q ≥ 1`
this is the archimedean group the guess refers to). The guess `K_v = U(p,q)` is not right:
`U(p,q)` is not compact when `p, q ≥ 1`, so it is not a compact subgroup at all. The archimedean
factor is (a conjugate of) `U(p) × U(q)`. We prove, with `J = diag(1_p, -1_q)`,
`U(p,q) = {g | gᴴ J g = J}` (`UPQ`) and `U(p) × U(q)` the block-diagonal matrices with unitary
blocks (`KPQ`):
* `U(p) × U(q)` is a compact subset of `U(p,q)`;
* it is a MAXIMAL compact subgroup: every subgroup `H` of `GL_{p+q}(ℂ)` with
  `U(p) × U(q) ⊆ H ⊆ U(p,q)` whose underlying set of matrices is compact equals `U(p) × U(q)`;
* for `p, q ≥ 1`, `U(p,q)` is not compact.
-/

namespace OMA.S_mo_390834

open Matrix

/-- The hermitian form `diag(1_p, -1_q)` of signature `(p,q)`. -/
def J (p q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ :=
  fromBlocks 1 0 0 (-1)

/-- The indefinite unitary group `U(p,q) = {g | gᴴ J g = J}`. -/
def UPQ (p q : ℕ) : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :=
  {g | gᴴ * J p q * g = J p q}

/-- `U(p) × U(q)`: block-diagonal matrices with unitary diagonal blocks. -/
def KPQ (p q : ℕ) : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) :=
  {g | ∃ A ∈ unitaryGroup (Fin p) ℂ, ∃ D ∈ unitaryGroup (Fin q) ℂ, g = fromBlocks A 0 0 D}

theorem main : ∀ p q : ℕ,
    KPQ p q ⊆ UPQ p q ∧ IsCompact (KPQ p q) ∧
    (∀ H : Subgroup (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ,
      KPQ p q ⊆ Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) →
      Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) ⊆ UPQ p q →
      IsCompact (Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ)) →
      Units.val '' (H : Set (Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)ˣ) = KPQ p q) ∧
    (1 ≤ p → 1 ≤ q → ¬ IsCompact (UPQ p q)) := by
  sorry

end OMA.S_mo_390834
