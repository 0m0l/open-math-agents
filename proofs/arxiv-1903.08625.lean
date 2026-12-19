import OMAStatements.S_arxiv_1903_08625
import Mathlib

open OMA.S_arxiv_1903_08625 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1903_08625.main := by
  refine ⟨fun x => ?_, fun x y z hxy hyz => ?_⟩
  · refine ⟨2, 1, fun q => Part.some q, by norm_num, by norm_num,
      Computable.partrec Computable.id, fun q hq => ⟨q, Part.mem_some q, hq, ?_⟩⟩
    have : 0 < (x : ℝ) - value q := by linarith
    rw [pow_one]; push_cast; linarith
  · obtain ⟨d1, k1, f1, hd1, hk1, hf1, h1⟩ := hxy
    obtain ⟨d2, k2, f2, hd2, hk2, hf2, h2⟩ := hyz
    refine ⟨d1 ^ k2 * d2, k1 * k2, fun q => (f2 q).bind f1, by positivity, by positivity,
      Partrec.bind hf2 (hf1.comp Computable.snd), fun q hq => ?_⟩
    obtain ⟨r, hr, hry, hr2⟩ := h2 q hq
    obtain ⟨s, hs, hsx, hs1⟩ := h1 r hry
    refine ⟨s, Part.mem_bind_iff.mpr ⟨r, hr, hs⟩, hsx, ?_⟩
    have hpos1 : 0 ≤ (x : ℝ) - value s := by linarith
    have hpos2 : 0 ≤ (y : ℝ) - value r := by linarith
    calc ((x : ℝ) - value s) ^ (k1 * k2) = (((x : ℝ) - value s) ^ k1) ^ k2 := by rw [pow_mul]
      _ ≤ ((d1 : ℝ) * ((y : ℝ) - value r)) ^ k2 :=
          pow_le_pow_left₀ (by positivity) hs1.le k2
      _ = (d1 : ℝ) ^ k2 * ((y : ℝ) - value r) ^ k2 := by rw [mul_pow]
      _ < (d1 : ℝ) ^ k2 * ((d2 : ℝ) * ((z : ℝ) - value q)) := by
          apply mul_lt_mul_of_pos_left hr2
          have : (0 : ℝ) < d1 := by exact_mod_cast hd1
          positivity
      _ = ((d1 ^ k2 * d2 : ℕ) : ℝ) * ((z : ℝ) - value q) := by push_cast; ring
