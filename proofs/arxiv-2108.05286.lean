import OMAStatements.S_arxiv_2108_05286
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2108_05286.main := by
  refine ⟨?_, ?_⟩
  · intro F _ p r _ _ a b c d x y z ha hb hc hd hdet hC
    have h1 : (c * x + d * y) ^ p ^ r = c * x ^ p ^ r + d * y ^ p ^ r := by
      rw [add_pow_char_pow, mul_pow, mul_pow, hc, hd]
    have h2 : (a * x + b * y) ^ p ^ r = a * x ^ p ^ r + b * y ^ p ^ r := by
      rw [add_pow_char_pow, mul_pow, mul_pow, ha, hb]
    rw [h1, h2]
    linear_combination (x * y ^ p ^ r - x ^ p ^ r * y) * hdet + hC
  · intro F _ p r _ _ x0 y0 x y h0 h
    rw [sub_pow_char_pow, sub_pow_char_pow]
    linear_combination h - h0
