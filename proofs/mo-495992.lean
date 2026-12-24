import OMAStatements.S_mo_495992
import Mathlib

namespace OMA_H_O
open OMA.S_mo_495992

lemma dup (s : ℂ) : gammaR s * gammaR (s + 1) = gammaC s := by
  have h := Complex.Gammaℝ_mul_Gammaℝ_add_one s
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, Complex.Gammaℂ_def] at h
  unfold gammaR gammaC
  rw [h]
  push_cast
  rfl

lemma rec1 (z : ℂ) (hz : ∀ j : ℕ, z ≠ -(j : ℂ)) (n : ℕ) :
    Complex.Gamma (z + n) = (∏ j ∈ Finset.range n, (z + (j : ℂ))) * Complex.Gamma z := by
  induction n with
  | zero => simp
  | succ n ih =>
    have : z + n ≠ 0 := fun h => hz n (eq_neg_of_add_eq_zero_left h)
    rw [Finset.prod_range_succ, Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ this, ih]
    ring

lemma pair (p q X : ℂ) (h : p * q = 1) (hX : X ≠ 0) :
    X ^ 2 * ((1 - p * X⁻¹) * (1 - q * X⁻¹)) = (1 - p * X) * (1 - q * X) := by
  have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ hX
  have h1 : X ^ 2 * ((1 - p * X⁻¹) * (1 - q * X⁻¹)) =
      (X - p * (X * X⁻¹)) * (X - q * (X * X⁻¹)) := by ring
  rw [h1, hx]
  linear_combination (1 - X ^ 2) * h

lemma eqw (k : ℕ) (hk : 2 ≤ k) (s : ℂ) : asaiRankinGamma k k s =
    gammaC (s + (3 * (k : ℂ) - 3) / 2) * gammaC (s + ((k : ℂ) - 1) / 2) ^ 3 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  unfold asaiRankinGamma
  rw [show (2 * (k : ℝ) - (k : ℝ) - 1) / 2 = ((k : ℝ) - 1) / 2 by ring,
    abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((k : ℝ) - 1) / 2),
    show s + (2 * (k : ℂ) + (k : ℂ) - 3) / 2 = s + (3 * (k : ℂ) - 3) / 2 by ring]
  push_cast
  ring

lemma refute (k : ℕ) (hk : 2 ≤ k) :
    ¬ ∃ c : ℂ, ∀ s : ℂ, 0 < s.re → c * opGuessGamma k s = trueRankinGamma k s := by
  rintro ⟨c, hc⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have key : ∀ x : ℝ, 0 < x → c * Complex.Gamma x = Complex.Gamma (x + ((k : ℂ) - 1)) := by
    intro x hx
    have h := hc (((k : ℂ) - 1) / 2 + x) (by
      have : (((k : ℂ) - 1) / 2 + x) = ((((k : ℝ) - 1) / 2 + x : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
      linarith)
    unfold opGuessGamma trueRankinGamma at h
    rw [show ((k : ℂ) - 1) / 2 + x + (3 * (k : ℂ) - 3) / 2 = ((x + 2 * ((k : ℝ) - 1) : ℝ) : ℂ) by
        push_cast; ring,
      show ((k : ℂ) - 1) / 2 + x + ((k : ℂ) - 1) / 2 = ((x + ((k : ℝ) - 1) : ℝ) : ℂ) by
        push_cast; ring,
      show ((k : ℂ) - 1) / 2 + x - ((k : ℂ) - 1) / 2 = (x : ℂ) by ring] at h
    have h1 : Complex.Gamma ((x + 2 * ((k : ℝ) - 1) : ℝ) : ℂ) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      rw [Complex.ofReal_re]; linarith
    have h2 : Complex.Gamma ((x + ((k : ℝ) - 1) : ℝ) : ℂ) ≠ 0 := by
      apply Complex.Gamma_ne_zero_of_re_pos
      rw [Complex.ofReal_re]; linarith
    have e : (x : ℂ) + ((k : ℂ) - 1) = ((x + ((k : ℝ) - 1) : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    apply mul_left_cancel₀ (mul_ne_zero h1 (pow_ne_zero 2 h2))
    linear_combination h
  have a1 := key 1 one_pos
  have a2 := key 2 two_pos
  have hk0 : (k : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : k ≠ 0)
  rw [show ((1 : ℝ) : ℂ) + ((k : ℂ) - 1) = k by push_cast; ring, Complex.ofReal_one,
    Complex.Gamma_one, mul_one] at a1
  rw [show ((2 : ℝ) : ℂ) + ((k : ℂ) - 1) = k + 1 by push_cast; ring,
    show ((2 : ℝ) : ℂ) = 1 + 1 by push_cast; norm_num,
    Complex.Gamma_add_one _ one_ne_zero, Complex.Gamma_one, Complex.Gamma_add_one _ hk0] at a2
  have h0 : Complex.Gamma (k : ℂ) ≠ 0 := by
    apply Complex.Gamma_ne_zero_of_re_pos
    rw [Complex.natCast_re]; linarith
  have h3 : (k : ℂ) = 1 := by
    apply mul_right_cancel₀ h0
    rw [← a2, a1]; ring
  have : k = 1 := by exact_mod_cast h3
  omega

end OMA_H_O

open OMA_H_O OMA.S_mo_495992 in
theorem OMA.solution : type_of% @OMA.S_mo_495992.main := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  refine ⟨dup, ?_, ?_, ?_, ?_, ?_⟩
  · intro k s
    unfold asaiGamma
    rw [mul_assoc, dup]
    unfold gammaC
    have : ((2 * Real.pi : ℝ) : ℂ) ^ (1 - (k : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) ^ (-2 * s) =
        ((2 * Real.pi : ℝ) : ℂ) ^ (-(s + ((k : ℂ) - 1))) * ((2 * Real.pi : ℝ) : ℂ) ^ (-s) := by
      rw [← Complex.cpow_add _ _ hpi, ← Complex.cpow_add _ _ hpi]
      congr 1
      ring
    rw [show s + (k : ℂ) - 1 = s + ((k : ℂ) - 1) by ring]
    linear_combination (-4 * Complex.Gamma (s + ((k : ℂ) - 1)) * Complex.Gamma s) * this
  · intro k l hk hl s
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, zero_add]
    unfold asaiRankinGamma
    rw [show -((k : ℝ) - 1) + ((l : ℝ) - 1) / 2 = -((2 * (k : ℝ) - (l : ℝ) - 1) / 2) by ring, abs_neg,
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ ((l : ℝ) - 1) / 2),
      abs_of_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) - 1 + ((l : ℝ) - 1) / 2),
      show (((k : ℝ) - 1 + ((l : ℝ) - 1) / 2 : ℝ) : ℂ) = (2 * (k : ℂ) + (l : ℂ) - 3) / 2 by
        push_cast; ring,
      show ((((l : ℝ) - 1) / 2 : ℝ) : ℂ) = ((l : ℂ) - 1) / 2 by push_cast; ring]
    ring
  · intro k hk
    refine ⟨eqw k hk, fun s hs => ?_, refute k hk⟩
    rw [← rec1 _ hs (k - 1), Nat.cast_sub (by omega)]
    congr 1
    push_cast
    ring
  · intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    unfold condAs condG condAsaiG
    push_cast
    generalize (n : ℝ) = x at hn
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← sub_nonneg]; ring_nf; positivity
    · rw [← sub_nonneg]; ring_nf; positivity
    · rw [← sub_pos]; ring_nf; positivity
    · rw [← sub_nonneg]; ring_nf; positivity
    · rw [← sub_nonneg]; ring_nf; positivity
  · intro a1 b1 a2 b2 a b X h1 h2 h3 hX
    have p1 := pair (a1 * a2 * a) (b1 * b2 * b) X (by
      calc _ = (a1 * b1) * (a2 * b2) * (a * b) := by ring
        _ = 1 := by rw [h1, h2, h3]; ring) hX
    have p2 := pair (a1 * a2 * b) (b1 * b2 * a) X (by
      calc _ = (a1 * b1) * (a2 * b2) * (a * b) := by ring
        _ = 1 := by rw [h1, h2, h3]; ring) hX
    have p3 := pair (a1 * b2 * a) (b1 * a2 * b) X (by
      calc _ = (a1 * b1) * (a2 * b2) * (a * b) := by ring
        _ = 1 := by rw [h1, h2, h3]; ring) hX
    have p4 := pair (a1 * b2 * b) (b1 * a2 * a) X (by
      calc _ = (a1 * b1) * (a2 * b2) * (a * b) := by ring
        _ = 1 := by rw [h1, h2, h3]; ring) hX
    unfold eulerPoly8
    generalize X⁻¹ = Y at *
    calc _ = (X ^ 2 * ((1 - a1 * a2 * a * Y) * (1 - b1 * b2 * b * Y))) *
          (X ^ 2 * ((1 - a1 * a2 * b * Y) * (1 - b1 * b2 * a * Y))) *
          (X ^ 2 * ((1 - a1 * b2 * a * Y) * (1 - b1 * a2 * b * Y))) *
          (X ^ 2 * ((1 - a1 * b2 * b * Y) * (1 - b1 * a2 * a * Y))) := by ring
      _ = _ := by rw [p1, p2, p3, p4]; ring
