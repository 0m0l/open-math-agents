import OMAReductions.R_arxiv_2511_19744_R2_H1_R1
import Mathlib

/-! Each new prime either witnesses the Toda condition or enlarges the product
known to divide the putative counterexample. -/
open OMA.S_arxiv_2511_19744 OMA.R_arxiv_2511_19744_R2

theorem OMA.solution : OMA.R_arxiv_2511_19744_R2_H1_R1.H1 := by
  intro n d q hd hp hq ha hb
  by_cases h : q ∣ n
  · exact .inl ((hp.coprime_iff_not_dvd.2 ha).symm.mul_dvd_of_dvd_of_dvd hd h)
  · exact .inr ⟨q, by omega,
      isTodaPrime_of hp (hp.odd_of_ne_two (by omega)) (hb.trans (mul_dvd_mul_left 4 hd)) h⟩
