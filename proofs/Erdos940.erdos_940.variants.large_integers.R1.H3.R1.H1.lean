import OMAReductions.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1
import Mathlib

/-!
# Erdos940.erdos_940.variants.large_integers.R1.H3.R1.H1: multisets to padded vectors

A multiset of at most `r` many `r`-full numbers summing to `n` gives a vector `Fin r → ℕ` (pad
with zeros, and `0` is `r`-full) with the same sum, so unbounded exceptions for vectors rule out
eventual representability by multisets.
-/

namespace OMA.E940H1

lemma sumD : ∀ (L : List ℕ) (r : ℕ), L.length ≤ r → ∑ i ∈ Finset.range r, L.getD i 0 = L.sum := by
  intro L
  induction L with
  | nil => intro r _; simp
  | cons a L ih =>
    intro r hr
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by simp at hr; omega⟩
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    rw [ih r' (by simp at hr; omega)]
    ring

end OMA.E940H1

open OMA.E940H1 in
theorem OMA.solution : OMA.R_Erdos940_erdos_940_variants_large_integers_R1_H3_R1.H1 := by
  intro hA r hr hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn, hv⟩ := hA r hr N
  obtain ⟨S, hcard, hfull, hsum⟩ := hN n hn
  refine hv (fun i => S.toList.getD i 0) (fun i => ?_) ?_
  · by_cases h : (i : ℕ) < S.toList.length
    · rw [List.getD_eq_getElem _ _ h]
      exact hfull _ (Multiset.mem_toList.mp (List.getElem_mem h))
    · rw [List.getD_eq_default _ _ (not_lt.mp h)]
      intro p hp
      simp at hp
  · rw [Fin.sum_univ_eq_sum_range (fun i => S.toList.getD i 0) r,
      sumD _ _ (by rw [Multiset.length_toList]; exact hcard), Multiset.sum_toList]
    exact hsum.symm
