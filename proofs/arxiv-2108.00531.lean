import OMAStatements.S_arxiv_2108_00531
import Mathlib

open MvPolynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_00531.main := by
  intro n K _ I _
  refine ⟨fun h u v hu hv hd hnd i hi => ?_, fun h d u v hum hvm hu hv i hi => h v u hv hu (by omega) (fun hle => (Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hi⟩).ne (hvm.trans hum.symm)) i hi⟩
  obtain ⟨k, hk⟩ : ∃ k, v k < u k := by simpa [Finsupp.le_def] using hnd
  have hik : i ≠ k := by rintro rfl; omega
  have hw := I.mul_mem_right (monomial (Finsupp.single k (∑ i, v i - ∑ i, u i)) (1 : K)) hu
  rw [monomial_mul, mul_one] at hw
  obtain ⟨j, hj, hmem⟩ := h _ _ _ rfl (by simp [Finset.sum_add_distrib, -Finsupp.single_tsub]; omega) hv hw i (by simp [hik, hi])
  refine ⟨j, ?_, hmem⟩
  rcases eq_or_ne j k with rfl | hjk
  · exact hk
  simpa [hjk] using hj
