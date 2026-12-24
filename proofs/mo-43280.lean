import OMAStatements.S_mo_43280
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_43280.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R S M _ _ _ _ ρ ι _ s e hid hort hsum
    have h : ∑ i ∈ s, ρ (e i) = 1 := by
      rw [← map_sum, hsum, map_one]
    refine ⟨?_, ?_, h, ?_⟩
    · intro i hi
      rw [← map_mul, hid i hi]
    · intro i hi j hj hij
      rw [← map_mul, hort i hi j hj hij, map_zero]
    · intro m
      rw [← Finset.sum_smul, h, one_smul]
  · intro H _ β B hB P hs hd hc i v
    have h := congrFun (hc i (Pi.single i v)) (i + 1)
    rw [hB, hs, Pi.single_eq_same, hd i (i + 1) _ (Nat.succ_ne_self i)] at h
    exact h
  · intro R _ d heven
    constructor
    · rintro ⟨e, he⟩
      obtain ⟨k, hk⟩ := heven e
      omega
    · intro x hx
      rw [hx]
      norm_num
  · have hdiv (a b : ℤ) (p : Polynomial ℤ) (ha : p.eval a = 1)
        (hb : p.eval b = 0) : a - b ∣ 1 := by
      simpa [ha, hb] using sub_dvd_eval_sub a b p
    refine ⟨hdiv, ?_, ?_⟩
    · rintro ⟨p, hp, hq⟩
      have h := hdiv 2 4 p hp hq
      norm_num at h
    · let f : Polynomial ℚ := C (1 / 3) * (X - C 2) * (X - C 4)
      let g : Polynomial ℚ := C (-1 / 2) * (X - C 1) * (X - C 4)
      refine ⟨f, g, 1 - f - g, ?_, ?_⟩
      · ring
      · norm_num [f, g, eval_add, eval_sub, eval_mul]
