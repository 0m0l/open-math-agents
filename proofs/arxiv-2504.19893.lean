import OMAStatements.S_arxiv_2504_19893
import Mathlib

open MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_2504_19893.main := by
  intro K _ ℓ G T C hsep hcomp
  obtain ⟨c, hc, hC⟩ := hcomp
  unfold OMA.S_arxiv_2504_19893.InDerivationModule
  intro i j hij
  unfold OMA.S_arxiv_2504_19893.sepDer
  rw [map_sub, MvPolynomial.mkDerivation_X, MvPolynomial.mkDerivation_X]
  have hsw : ∀ (a b : Fin ℓ) (q : MvPolynomial (Fin ℓ) K),
      (X a - X b : MvPolynomial (Fin ℓ) K) ∣ q → (X b - X a : MvPolynomial (Fin ℓ) K) ∣ q := by
    intro a b q h
    have h2 := neg_dvd.mpr h
    rwa [neg_sub] at h2
  have hdvd_of_mem : ∀ a b : Fin ℓ, b ∈ T →
      (X a - X b : MvPolynomial (Fin ℓ) K) ∣ ∏ t ∈ T, (X a - X t) := by
    intro a b hb
    exact Finset.dvd_prod_of_mem (fun t => (X a - X t : MvPolynomial (Fin ℓ) K)) hb
  have hfi : ∀ a : Fin ℓ, a ∈ T →
      (if a ∈ C then ∏ t ∈ T, (X a - X t : MvPolynomial (Fin ℓ) K) else 0) = 0 := by
    intro a ha
    split_ifs
    · exact Finset.prod_eq_zero ha (sub_self _)
    · rfl
  by_cases hiT : i ∈ T
  · rw [hfi i hiT, zero_sub, dvd_neg]
    split_ifs
    · exact hsw j i _ (hdvd_of_mem j i hiT)
    · exact dvd_zero _
  · by_cases hjT : j ∈ T
    · rw [hfi j hjT, sub_zero]
      split_ifs
      · exact hdvd_of_mem i j hjT
      · exact dvd_zero _
    · have hadj : (OMA.S_arxiv_2504_19893.removeVerts G T).Adj i j := ⟨hij, hiT, hjT⟩
      have hiff : i ∈ C ↔ j ∈ C := by
        rw [hC, hC]
        constructor
        · intro h
          exact h.trans hadj.reachable
        · intro h
          exact h.trans hadj.symm.reachable
      by_cases hiC : i ∈ C
      · rw [if_pos hiC, if_pos (hiff.mp hiC)]
        have hP := Polynomial.sub_dvd_eval_sub (X i : MvPolynomial (Fin ℓ) K) (X j)
          (∏ t ∈ T, (Polynomial.X - Polynomial.C (X t : MvPolynomial (Fin ℓ) K)))
        simpa [Polynomial.eval_prod] using hP
      · rw [if_neg hiC, if_neg (fun h => hiC (hiff.mpr h)), sub_zero]
        exact dvd_zero _
