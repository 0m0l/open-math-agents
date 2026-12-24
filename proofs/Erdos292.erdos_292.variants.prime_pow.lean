import FormalConjectures.ErdosProblems.«292»

/-!
# The prime-power obstruction for Egyptian fractions

Shortens the existing Left to Solve proof at f7e5d98. Related work in PR #179134.
Incumbent source: https://github.com/lefttosolve2/open-math-agents/blob/27e49af5d5533844ff8ac2ad2115b78a694ce4c8/proofs/Erdos292.erdos_292.variants.prime_pow.lean
Gregory Fairweather | AI-assisted formalization
-/
open Finset in
theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.prime_pow := by
  rintro n ⟨s, h, hn, e⟩ a
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 a
  simp only [one_div] at e
  -- The remaining reciprocals sum to a fraction with reduced denominator p ^ k.
  have b := Rat.den_sum_dvd_lcm_den (s.erase (p ^ k)) fun i => (i : ℚ)⁻¹
  rw [eq_sub_of_add_eq ((sum_erase_add _ _ hn).trans e)] at b
  conv_lhs at b => simp [hp.ne_zero]
  -- Some remaining denominator must attain the required exponent, since k is positive.
  have c := (hp.pow_dvd_iff_le_factorization
    (lcm_ne_zero_iff.2 fun _ _ => Rat.den_ne_zero _)).1 b
  rw [factorization_lcm (fun _ _ => Rat.den_ne_zero _), Finset.le_sup_iff hk] at c
  obtain ⟨d,hd,v⟩ := c
  have := h (mem_erase.1 hd).2
  grind [mem_erase, mem_Icc, Rat.inv_natCast_den_of_pos, hp.pow_dvd_iff_le_factorization, → Nat.le_of_dvd]
