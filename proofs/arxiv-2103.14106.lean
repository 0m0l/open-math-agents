import OMAStatements.S_arxiv_2103_14106
import Mathlib

/-! Adapted from the merged proof `proofs/mo-220581.lean` (lemma `finrank_hom`), generalised
from `ℂ` to an arbitrary field. -/

open MvPolynomial in
theorem OMA.P_arxiv_2103_14106.finrank_hom (K : Type) [Field K] (n k : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin n) K k) = (n + k - 1).choose k := by
  have e : homogeneousSubmodule (Fin n) K k =
      restrictSupport K {m : Fin n →₀ ℕ | m.degree = k} :=
    homogeneousSubmodule_eq_finsupp_supported _ _ _
  rw [e, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _), Nat.card_coe_set_eq]
  have hs : {m : Fin n →₀ ℕ | m.degree = k} =
      ↑((Finset.univ : Finset (Fin n)).finsuppAntidiag k) := by
    ext f
    simp [Finsupp.degree_eq_sum]
  rw [hs, Set.ncard_coe_finset, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14106.main := by
  intro K _ n d hn hd
  unfold OMA.S_arxiv_2103_14106.hilbert
  refine ⟨OMA.P_arxiv_2103_14106.finrank_hom K n d, ?_⟩
  rw [OMA.P_arxiv_2103_14106.finrank_hom K n (d + 1)]
  congr 1
  omega
