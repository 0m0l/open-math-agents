import Mathlib

/-!
# Zero multiplicities in the permutation representation on uniform set partitions
Source: https://mathoverflow.net/questions/177746

Let M = 1 induced from S_k wr S_n up to S_{kn}: the permutation representation of S_{kn} on the set of
uniform set partitions of {1,...,kn} into n blocks of size k.  The asker notes that for k = 2 an irreducible
Specht module S^lambda (lambda a partition of 2n) can occur only if lambda has at most n parts, and conjectures
that this holds for every k: if lambda is a partition of kn with MORE than n parts, then m_lambda = 0.

Formalization.  The multiplicity m_lambda of the irreducible S^lambda in a complex representation M of S_N
is the complex dimension of c_t M, where c_t = a_t b_t is the Young symmetrizer of a tableau t of shape lambda
(a_t = sum of the row group, b_t = signed sum of the column group; C S_N c_t is a copy of S^lambda and
c_t is a multiple of an idempotent, so dim c_t M = dim Hom(S^lambda, M)).  Here a partition lambda of kn
is given by its positive weakly decreasing row lengths `l : Fin r → ℕ`, a tableau is a bijection
`t` from the cells onto {0,...,kn-1}, M is the span of the uniform set partitions inside the free module on all
equivalence relations (S_{kn} acts by transport of structure), and we prove
m_lambda = dim c_t M = 0 whenever the number r of parts exceeds n.
-/

namespace OMA.S_mo_177746

/-- The cells of the Young diagram with row lengths `l`. -/
abbrev Cell {r : ℕ} (l : Fin r → ℕ) := Σ i : Fin r, Fin (l i)

/-- A set partition of `Fin (k * n)` into `n` blocks, each of size `k`
(an equivalence relation with `n` classes, all classes of cardinality `k`). -/
def IsUniform (k n : ℕ) (s : Setoid (Fin (k * n))) : Prop :=
  Nat.card (Quotient s) = n ∧ ∀ x, Nat.card {y // s x y} = k

/-- The action of a permutation on the free module on equivalence relations (transport of structure). -/
noncomputable def act {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (Setoid (Fin N) →₀ ℂ) →ₗ[ℂ] (Setoid (Fin N) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (fun s => Setoid.comap (⇑σ⁻¹) s)

open scoped Classical in
/-- `a_t`: the sum of the row group of the tableau `t` (permutations preserving every row). -/
noncomputable def rowSum {r N : ℕ} {l : Fin r → ℕ} (t : Cell l ≃ Fin N) :
    (Setoid (Fin N) →₀ ℂ) →ₗ[ℂ] (Setoid (Fin N) →₀ ℂ) :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin N) => ∀ x, (t.symm (σ x)).1 = (t.symm x).1),
    act σ

open scoped Classical in
/-- `b_t`: the signed sum of the column group of `t` (permutations preserving every column). -/
noncomputable def colSum {r N : ℕ} {l : Fin r → ℕ} (t : Cell l ≃ Fin N) :
    (Setoid (Fin N) →₀ ℂ) →ₗ[ℂ] (Setoid (Fin N) →₀ ℂ) :=
  ∑ σ ∈ Finset.univ.filter
      (fun σ : Equiv.Perm (Fin N) => ∀ x, ((t.symm (σ x)).2 : ℕ) = (t.symm x).2),
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) • act σ

/-- If the partition `l` of `k * n` has more than `n` parts, the Young symmetrizer `a_t b_t` kills the
permutation module on uniform set partitions: the multiplicity of the Specht module is zero. -/
theorem main : ∀ (k n r : ℕ) (l : Fin r → ℕ), (∀ i, 0 < l i) → Antitone l →
    ∑ i, l i = k * n → n < r → ∀ t : Cell l ≃ Fin (k * n),
    Module.finrank ℂ (Submodule.map (rowSum t ∘ₗ colSum t)
      (Finsupp.supported ℂ ℂ {s : Setoid (Fin (k * n)) | IsUniform k n s})) = 0 := by
  sorry

end OMA.S_mo_177746
