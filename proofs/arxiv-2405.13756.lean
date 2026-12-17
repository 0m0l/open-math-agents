import OMAStatements.S_arxiv_2405_13756

/-!
For $A=1/2$, $B=(1+x)/4$, and $G=z-y$, the two terms in the numerator have
equal binomial factors on the diagonal $j=k$. Their difference in the remaining
polynomial contains $A-B=(1-x)/4$, so the coefficient sum telescopes.
-/

namespace OMA.FacetAsymptotics

open Polynomial Filter Asymptotics S_arxiv_2405_13756
open scoped BigOperators

private noncomputable def A : Polynomial ℝ := C (1 / 2)

private noncomputable def B : Polynomial ℝ := C (1 / 4) * (1 + X)

private noncomputable def G : Numerator := [(0, 1, 1), (1, 0, -1)]

private lemma eq_one_of_norm_le_one_of_re_eq_one {w : ℂ}
    (hw : ‖w‖ ≤ 1) (hr : w.re = 1) : w = 1 := by
  have hn : |w.re| = ‖w‖ := by
    rw [hr, abs_one]
    exact le_antisymm (hr ▸ Complex.re_le_norm w) hw
  apply Complex.ext
  · simpa using hr
  · simpa using Complex.abs_re_eq_norm.mp hn

private lemma unique_zero : uniquePolydiscZero A B := by
  intro x y z hx hy hz he
  norm_num [A, B] at he
  have hscaled : y + y + z + x * z = (4 : ℂ) := by
    linear_combination 4 * he
  have hreal : y.re + y.re + z.re + (x * z).re = 4 := by
    change _ = (4 : ℂ).re
    simpa only [Complex.add_re] using congrArg Complex.re hscaled
  have hyr : y.re ≤ 1 := (Complex.re_le_norm y).trans hy
  have hzr : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have hxzr : (x * z).re ≤ 1 := calc
    (x * z).re ≤ ‖x * z‖ := Complex.re_le_norm _
    _ = ‖x‖ * ‖z‖ := norm_mul _ _
    _ ≤ 1 := by simpa using mul_le_mul hx hz (norm_nonneg z) (zero_le_one' ℝ)
  have hy1 : y = 1 := eq_one_of_norm_le_one_of_re_eq_one hy (by linarith)
  have hz1 : z = 1 := eq_one_of_norm_le_one_of_re_eq_one hz (by linarith)
  have hxz1 : x * z = 1 := by
    apply eq_one_of_norm_le_one_of_re_eq_one
    · simpa [hz1] using hx
    · linarith
  exact ⟨by simpa [hz1] using hxz1, hy1, hz1⟩

private lemma sum_coeff_one_sub_X_mul (P : Polynomial ℝ) (i : ℕ) :
    (∑ a ∈ Finset.range (i + 1), ((1 - X) * P).coeff a) = P.coeff i := by
  induction i with
  | zero => simp [sub_mul]
  | succ i ih =>
    rw [Finset.sum_range_succ, ih, sub_mul, coeff_sub, one_mul, coeff_X_mul]
    ring

private lemma series_diagonal (i m : ℕ) :
    seriesCoeff A B G i (m + 1) (m + 1) =
      (Nat.choose (m + 1 + m) (m + 1) : ℝ) *
        ((1 / 4 : ℝ) * ((1 / 2) ^ m * (1 / 4) ^ m) * (m.choose i : ℝ)) := by
  have hC : C (1 / 2 : ℝ) = C (1 / 4) + C (1 / 4) := by
    rw [← C_add]
    norm_num
  have hAB : A - B = (1 - X) * C (1 / 4) := by
    rw [A, B, hC]
    ring
  have hfactor :
      A ^ (m + 1) * B ^ m - A ^ m * B ^ (m + 1) =
        (1 - X) * (C ((1 / 4 : ℝ) * ((1 / 2) ^ m * (1 / 4) ^ m)) * (1 + X) ^ m) :=
    calc
      _ = (A - B) * (A ^ m * B ^ m) := by rw [pow_succ, pow_succ]; ring
      _ = _ := by
        rw [hAB]
        simp only [A, B, mul_pow, C_mul, C_pow]
        ring
  have hchoose : Nat.choose (m + (m + 1)) m = Nat.choose (m + 1 + m) (m + 1) := by
    rw [Nat.choose_symm_add, Nat.add_comm m]
  have hle : 1 ≤ m + 1 := by omega
  simp only [seriesCoeff, G, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, zero_le, hle, and_self, if_true, Nat.sub_zero, Nat.add_sub_cancel,
    one_mul, neg_one_mul, coeff_neg, Finset.sum_neg_distrib, hchoose]
  rw [← mul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  simp_rw [← sub_eq_add_neg, ← coeff_sub, hfactor]
  rw [sum_coeff_one_sub_X_mul, coeff_C_mul, coeff_one_add_X_pow]

end OMA.FacetAsymptotics

open OMA.FacetAsymptotics
open OMA.S_arxiv_2405_13756 Polynomial Filter Asymptotics

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_13756.main) := by
  intro h
  have hsum : A.eval 1 + B.eval 1 = 1 := by norm_num [A, B]
  have hG : ∃ y z : ℝ, A.eval 1 * y + B.eval 1 * z = 1 ∧ evalNumerator G 1 y z ≠ 0 := by
    refine ⟨0, 2, ?_, ?_⟩ <;> norm_num [A, B, G, evalNumerator]
  have hfacet : facetDirection A B 1 2 2 := by
    refine ⟨4, ?_, ?_, ?_, ?_⟩ <;> norm_num [A, B, derivative_mul]
  have hequiv := h A B G 1 2 2 1 (by decide) (by decide) (by decide) (by decide)
    hsum unique_zero hG hfacet
  have hpositive (n : ℕ) (hn : 1 ≤ n) : 0 < seriesCoeff A B G n (2 * n) (2 * n) := by
    let m := 2 * n - 1
    have hm : 2 * n = m + 1 := by dsimp [m]; omega
    have hchoose : 0 < (m.choose n : ℝ) := by
      exact_mod_cast Nat.choose_pos (show n ≤ m by omega)
    have hcentral : 0 < (Nat.choose (m + 1 + m) (m + 1) : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.le_add_right (m + 1) m)
    rw [hm, series_diagonal]
    positivity
  have hinterior : (fun n : ℕ => (1 / 2 : ℝ) * seriesCoeff A B G (2 * n) (2 * n) (2 * n))
      =ᶠ[atTop] 0 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    let m := 2 * n - 1
    have hm : 2 * n = m + 1 := by dsimp [m]; omega
    simp [hm, series_diagonal]
  have hequiv' : Asymptotics.IsEquivalent atTop
      (fun n : ℕ => seriesCoeff A B G n (2 * n) (2 * n))
      (fun n : ℕ => (1 / 2 : ℝ) * seriesCoeff A B G (2 * n) (2 * n) (2 * n)) := by
    simpa only [one_mul, one_add_one_eq_two] using hequiv
  have hzero := isEquivalent_zero_iff_eventually_zero.mp
    (hequiv'.congr_right hinterior)
  obtain ⟨n, hn, hz⟩ := ((eventually_ge_atTop (1 : ℕ)).and hzero).exists
  exact (ne_of_gt (hpositive n hn)) hz
