import OMAReductions.R_arxiv_2611_24563_R1_H1_R1

/-!
# Strict interior positivity at Schur index one

Write G_m for the Nørlund polynomials of the merged reduction. Put
D_m = (X+m) G_m. The Stirling recurrence gives D_m(X+1) as (X+1)
times the partial sum of the unshifted G_i. Summing this identity
with harmonic weights gives a translation formula. Differencing the
weighted sums expresses m G_m as a positive combination of D_i for
i < m. The decrease in each weight is at most half its original
value. This gives the bound needed for the Schur difference.

Credit: @kimihiro64. Uses the Nørlund construction in PR #279784.
-/

open scoped BigOperators
open Polynomial Finset
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient)
open OMA.R_arxiv_2611_24563_R1 (schurCoefficient_zero_zero
  schurCoefficient_succ_zero_zero schurCoefficient_succ_zero_succ)
open OMA.R_arxiv_2611_24563_R1_H1_R1

namespace NorlundPositive

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/reductions/arxiv-2611.24563.R1.H2.R1.lean
-- Adapted from the natural evaluation lemma in PR #279695, shifting the samples by one.
private lemma shifted_eval (F G : Polynomial ℚ)
    (h : ∀ u : ℕ, F.eval ((u : ℚ) + 1) = G.eval ((u : ℚ) + 1)) : F = G := by
  by_contra hne
  have hdiff : F - G ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (Finset.range ((F - G).natDegree + 1)).image (fun u : ℕ => (u : ℚ) + 1) ⊆
      (F - G).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h u, sub_self]
  have hcard1 : ((Finset.range ((F - G).natDegree + 1)).image (fun u : ℕ => (u : ℚ) + 1)).card =
      (F - G).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun u : ℕ => (u : ℚ) + 1) from fun _ _ h => Nat.cast_injective (add_right_cancel h)), Finset.card_range]
  have hcard2 : (F - G).roots.toFinset.card ≤ (F - G).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (F - G))
  have hle := Finset.card_le_card hsub
  omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/reductions/arxiv-2611.24563.R1.H1.R1.lean (via LTS Wiki)
-- Private coefficient lemmas by @zxcipo753 in PR #279784.
private lemma coeff_one_sub_X_pow_zero (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 0 = 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Polynomial.mul_coeff_zero, ih]; simp

private lemma coeff_one_sub_X_pow_one (n : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff 1 = -(n : ℤ) := by
  induction n with
  | zero => simp [Polynomial.coeff_one]
  | succ n ih =>
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_mul_X,
      coeff_one_sub_X_pow_zero, ih]; push_cast; ring

private lemma schurCoefficient_one_formula (k d : ℕ) (hk : 1 ≤ k) :
    (schurCoefficient k 1 d : ℚ) =
      ((d : ℚ) + 2 - (k : ℚ)) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) -
        ((k : ℚ) + 1) * (schurCoefficient k 0 d : ℚ) := by
  have hint : schurCoefficient k 1 d =
      ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d -
        ((k + 1 : ℕ) : ℤ) * schurCoefficient k 0 d := by
    rw [schurCoefficient_eq_coeff_one_sub_X k 1 d (le_refl 1), chernAtOne_eq_stirling_sum,
      Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hsplit : ∀ m ∈ Finset.range (k + 1),
        ((1 - Polynomial.X) *
          (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m)).coeff 1 =
        if m = k - 1 then
          ((d + 2 - k : ℕ) : ℤ) * (d : ℤ) * schurCoefficient (k - 1) 0 d
        else if m = k then
          -((k + 1 : ℕ) : ℤ) * schurCoefficient k 0 d
        else 0 := by
      intro m hm
      have hmk : m ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hrearr :
          (1 - Polynomial.X) *
            (Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
              schurCoefficient m 0 d) * Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ m) =
          Polynomial.C (((d + 1 - m).choose (k - m) : ℤ) * (d : ℤ) ^ (k - m) *
            schurCoefficient m 0 d) * (Polynomial.X ^ (k - m) * (1 - Polynomial.X) ^ (m + 1)) := by
        rw [pow_succ]; ring
      rw [hrearr, Polynomial.coeff_C_mul]
      by_cases hm1 : m = k - 1
      · subst hm1
        have hksub : k - (k - 1) = 1 := by omega
        have hdsub : d + 1 - (k - 1) = d + 2 - k := by omega
        have hkm : k - 1 + 1 = k := by omega
        simp only [↓reduceIte, hksub, hdsub, hkm, pow_one, Nat.choose_one_right,
          Polynomial.coeff_X_mul, coeff_one_sub_X_pow_zero, mul_one]
      · by_cases hmk' : m = k
        · subst hmk'
          simp only [hm1, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, Nat.choose_zero_right,
            Nat.cast_one, coeff_one_sub_X_pow_one]; ring
        · simp only [hm1, hmk', ↓reduceIte]
          rw [Polynomial.coeff_X_pow_mul']
          simp [show ¬ (k - m ≤ 1) by omega]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_range_succ, Finset.sum_eq_single (k - 1)]
    · simp [show k ≠ k - 1 by omega]; ring
    · intro b hb hne; rw [Finset.mem_range] at hb; simp [hne, show b ≠ k by omega]
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr (by omega)))
  have hq : (schurCoefficient k 1 d : ℚ) =
      (((d + 2 - k : ℕ) : ℚ) * (d : ℚ) * (schurCoefficient (k - 1) 0 d : ℚ) -
        ((k + 1 : ℕ) : ℚ) * (schurCoefficient k 0 d : ℚ)) := by exact_mod_cast hint
  rw [hq]
  by_cases hdk : k ≤ d + 2
  · have hcast : ((d + 2 - k : ℕ) : ℚ) = (d : ℚ) + 2 - (k : ℚ) := by
      have : ((d + 2 - k : ℕ) : ℚ) + (k : ℚ) = (d : ℚ) + 2 := by
        exact_mod_cast Nat.sub_add_cancel hdk
      linarith
    rw [hcast]; push_cast; ring
  · have hzero : schurCoefficient (k - 1) 0 d = 0 :=
      schurCoefficient_zero_eq_zero_of_lt (k - 1) d (by omega)
    rw [hzero]; push_cast; ring


def StirlingFits (G : ℕ → Polynomial ℚ) : Prop :=
  ∀ m d : ℕ, (schurCoefficient m 0 d : ℚ) =
    (∏ i ∈ range m, ((d : ℚ) + 1 - (i : ℚ))) *
      (G m).eval ((d : ℚ) + 1 - (m : ℚ))

private lemma falling_cancel (d k : ℕ) (h : k ≤ d + 1) :
    (∏ i ∈ range k, ((d : ℚ) + 1 - (i : ℚ))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i hi
  have hi' : i < d + 1 := lt_of_lt_of_le (mem_range.mp hi) h
  exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hi' : (i : ℚ) < (d : ℚ) + 1))

variable {G : ℕ → Polynomial ℚ}

private lemma norlund_base (hG : StirlingFits G) : G 0 = 1 := by
  apply shifted_eval
  intro n
  simpa [schurCoefficient_zero_zero] using (hG 0 n).symm

private lemma norlund_recur (hG : StirlingFits G) (k n : ℕ) :
    ((n : ℚ) + 1 + (k + 1 : ℕ)) * (G (k+1)).eval (n+1 : ℚ) =
      ((n : ℚ)+1) * (G (k+1)).eval (n : ℚ) +
      ((n : ℚ)+1+k) * (G k).eval (n+1 : ℚ) := by
  let d := n + k
  let W := ∏ i ∈ range k, ((d : ℚ) + 1 - (i : ℚ))
  have hr : (schurCoefficient (k+1) 0 (d+1) : ℚ) =
      (schurCoefficient (k+1) 0 d : ℚ) + ((d+1 : ℕ) : ℚ) * (schurCoefficient k 0 d : ℚ) := by
    exact_mod_cast schurCoefficient_succ_zero_succ k d
  have fact : (∏ i ∈ range (k+1), (((d+1 : ℕ) : ℚ) + 1 - (i : ℚ))) =
      W * ((d : ℚ) + 2) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, sub_zero]
    congr 1
    · exact Finset.prod_congr rfl (fun i _ => by ring)
    · ring
  rw [hG, hG, hG, fact, Finset.prod_range_succ] at hr
  have hd : (d : ℚ) = (n : ℚ) + k := by simp [d]
  have t : ((d+1 : ℕ) : ℚ) + 1 - (↑(k+1 : ℕ) : ℚ) = (n : ℚ)+1 := by
    push_cast; rw [hd]; ring
  have u : (d : ℚ)+1 - (↑(k+1 : ℕ) : ℚ) = (n : ℚ) := by push_cast; rw [hd]; ring
  have v : (d : ℚ)+1 - k = (n : ℚ)+1 := by rw [hd]; ring
  rw [t, u, v] at hr
  apply mul_left_cancel₀ (falling_cancel d k (by dsimp [d]; omega))
  dsimp only [W] at hr
  push_cast at hr ⊢
  rw [hd] at hr ⊢
  linarith only [hr]

private lemma norlund_prefix (hG : StirlingFits G) (k n : ℕ) :
    ((n : ℚ) + 1 + k) * (G k).eval (n+1 : ℚ) =
      ((n : ℚ)+1) * ∑ i ∈ range (k+1), (G i).eval (n : ℚ) := by
  induction k with
  | zero => simp [norlund_base hG]
  | succ k ih =>
    rw [norlund_recur hG, ih]
    conv_rhs => rw [sum_range_succ]
    ring


private lemma norlund_zero (hG : StirlingFits G) (k : ℕ) :
    (k : ℚ) * (G k).eval 0 = 0 := by
  have hp : (X + C (k : ℚ)) * G k =
      X * ∑ i ∈ range (k+1), (G i).comp (X - 1) := by
    apply shifted_eval
    intro n
    simp only [eval_mul, eval_add, eval_X, eval_C, eval_finsetSum,
      eval_comp, eval_sub, eval_one, add_sub_cancel_right]
    exact norlund_prefix hG k n
  simpa only [eval_mul, eval_add, eval_X, eval_C, zero_add, zero_mul] using
    congrArg (fun P : Polynomial ℚ => P.eval 0) hp

private lemma harmonic_sum_swap (a : ℕ → ℚ) (k : ℕ) :
    (∑ i ∈ range (k+1), (∑ j ∈ range (i+1), a j) / ((k : ℚ)+1-i)) =
      ∑ i ∈ range (k+1), ∑ j ∈ range (i+1), a j / ((i : ℚ)+1-j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    conv_lhs => rw [sum_range_succ']
    conv_rhs => rw [sum_range_succ, ← ih]
    have h (i : ℕ) : (↑(k+1 : ℕ) : ℚ) + 1 - (↑(i+1 : ℕ) : ℚ) = (k : ℚ)+1-i := by
      push_cast; ring
    simp only [h, sum_range_succ (n := 0), sum_range_zero, zero_add, Nat.cast_zero, sub_zero]
    conv_rhs =>
      rhs
      rw [sum_range_succ']
    simp only [h, Nat.cast_zero, sub_zero]
    have h' (i : ℕ) : (∑ j ∈ range (i + 1 + 1), a j) / ((k : ℚ)+1-i) =
        (∑ j ∈ range (i + 1), a j) / ((k : ℚ)+1-i) + a (i+1) / ((k : ℚ)+1-i) := by
      rw [sum_range_succ, add_div]
    simp only [h', sum_add_distrib]
    rw [add_assoc]

private lemma harmonic_shift (hG : StirlingFits G) (n : ℕ) :
    (∀ k : ℕ, (∑ i ∈ range (k+1),
      (((n : ℚ)+i) * (G i).eval (n : ℚ)) / ((k : ℚ)+1-i)) =
      (n : ℚ) * ∑ i ∈ range (k+1), (G i).eval (n : ℚ)) ∧
    (∀ k : ℕ, (G k).eval ((n : ℚ)+1) =
      ∑ i ∈ range (k+1), (G i).eval (n : ℚ) / ((k : ℚ)+1-i)) := by
  have advance (n : ℕ) (moment : ∀ k : ℕ, (∑ i ∈ range (k+1),
      (((n : ℚ)+i) * (G i).eval (n : ℚ)) / ((k : ℚ)+1-i)) =
      (n : ℚ) * ∑ i ∈ range (k+1), (G i).eval (n : ℚ)) :
      ∀ k : ℕ, (G k).eval ((n : ℚ)+1) =
        ∑ i ∈ range (k+1), (G i).eval (n : ℚ) / ((k : ℚ)+1-i) := by
    intro k
    apply mul_left_cancel₀ (by positivity : (n : ℚ) + 1 + k ≠ 0)
    rw [norlund_prefix hG, Finset.mul_sum, Finset.mul_sum]
    have h := moment k
    rw [Finset.mul_sum] at h
    have ht (i : ℕ) (hi : i ∈ range (k+1)) :
        ((n : ℚ)+1+k) * ((G i).eval (n : ℚ) / ((k : ℚ)+1-i)) =
          (G i).eval (n : ℚ) +
          (((n : ℚ)+i) * (G i).eval (n : ℚ)) / ((k : ℚ)+1-i) := by
      have hi' : (i : ℚ) < (k : ℚ)+1 := by exact_mod_cast mem_range.mp hi
      have hd : (k : ℚ)+1-i ≠ 0 := by linarith
      field_simp
      ring
    rw [sum_congr rfl ht, sum_add_distrib, h, ← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by ring)

  induction n with
  | zero =>
    have moment : ∀ k : ℕ, (∑ i ∈ range (k+1),
        (((↑(0 : ℕ) : ℚ)+i) * (G i).eval (↑(0 : ℕ) : ℚ)) / ((k : ℚ)+1-i)) =
        (↑(0 : ℕ) : ℚ) * ∑ i ∈ range (k+1), (G i).eval (↑(0 : ℕ) : ℚ) := by
      intro k
      simp [norlund_zero hG]
    exact ⟨moment, advance 0 moment⟩
  | succ n ih =>
    have moment (k : ℕ) : (∑ i ∈ range (k+1),
        (((↑(n+1 : ℕ) : ℚ)+i) * (G i).eval (↑(n+1 : ℕ) : ℚ)) / ((k : ℚ)+1-i)) =
        (↑(n+1 : ℕ) : ℚ) * ∑ i ∈ range (k+1), (G i).eval (↑(n+1 : ℕ) : ℚ) := by
      push_cast
      simp_rw [norlund_prefix hG, mul_div_assoc, ← Finset.mul_sum]
      rw [harmonic_sum_swap]
      simp_rw [ih.2]
    exact ⟨moment, advance (n+1) moment⟩


private lemma harmonic_translate (hG : StirlingFits G) (k : ℕ) :
    (G k).comp (X + 1) = ∑ i ∈ range (k+1), C (((k : ℚ)+1-i)⁻¹) * G i := by
  apply shifted_eval
  intro n
  simp only [eval_comp, eval_add, eval_X, eval_one, eval_finsetSum, eval_mul, eval_C]
  have h := (harmonic_shift hG (n+1)).2 k
  push_cast at h
  simpa only [div_eq_inv_mul] using h

private lemma harmonic_moment (hG : StirlingFits G) (k r : ℕ) :
    (∑ i ∈ range (k+1),
      ((G i).coeff r + (i : ℚ)*(G i).coeff (r+1)) / ((k : ℚ)+1-i)) =
      ∑ i ∈ range (k+1), (G i).coeff r := by
  have poly : (∑ i ∈ range (k+1),
      C (((k : ℚ)+1-i)⁻¹) * ((X + C (i : ℚ)) * G i)) =
      X * ∑ i ∈ range (k+1), G i := by
    apply shifted_eval
    intro n
    simp only [eval_mul, eval_finsetSum, eval_C, eval_X, eval_add]
    have h := (harmonic_shift hG (n+1)).1 k
    push_cast at h
    simpa only [div_eq_inv_mul] using h
  have h := congrArg (fun P : Polynomial ℚ => P.coeff (r+1)) poly
  simpa only [finsetSum_coeff, coeff_C_mul, add_mul, coeff_add,
    coeff_X_mul, div_eq_inv_mul] using h

private lemma harmonic_drop (hG : StirlingFits G) (k r : ℕ)
    (ha : ∀ i ≤ k, 0 ≤ (G i).coeff r)
    (hb : ∀ i ≤ k, 0 ≤ (G i).coeff (r+1))
    (hpos : ∃ i ≤ k, 0 < (G i).coeff r) :
    0 < (G (k+1)).coeff (r+1) ∧
    2 * ((k : ℚ)+1) * (G (k+1)).coeff (r+1) ≤ ∑ i ∈ range (k+1), (G i).coeff r := by
  let d (i : ℕ) := (G i).coeff r + (i : ℚ) * (G i).coeff (r+1)
  let w (i : ℕ) := (k : ℚ)+1-i
  have hd (i : ℕ) (hi : i ∈ range (k+1)) : 0 ≤ d i := by
    have hm := Nat.le_of_lt_succ (mem_range.mp hi)
    exact add_nonneg (ha i hm) (mul_nonneg (Nat.cast_nonneg _) (hb i hm))
  have hw (i : ℕ) (hi : i ∈ range (k+1)) : 1 ≤ w i := by
    have hm : (i : ℚ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
    dsimp [w]; linarith
  have prev : (∑ i ∈ range (k+1), d i / w i) = ∑ i ∈ range (k+1), (G i).coeff r :=
    harmonic_moment hG k r
  have next : (∑ i ∈ range (k+1), d i / (w i + 1)) +
      ((k : ℚ)+1) * (G (k+1)).coeff (r+1) = ∑ i ∈ range (k+1), (G i).coeff r := by
    have h := harmonic_moment hG (k+1) r
    rw [sum_range_succ] at h
    conv_rhs at h => rw [sum_range_succ]
    have hu (i : ℕ) : (↑(k+1 : ℕ) : ℚ)+1-i = w i + 1 := by
      dsimp [w]; push_cast; ring
    have hl : (↑(k+1 : ℕ) : ℚ)+1-(↑(k+1 : ℕ) : ℚ) = 1 := by ring
    rw [hl, div_one] at h
    simp_rw [hu] at h
    rw [Nat.cast_add, Nat.cast_one] at h
    dsimp only [d]
    linarith only [h]
  have strict : (∑ i ∈ range (k+1), d i / (w i + 1)) <
      ∑ i ∈ range (k+1), d i / w i := by
    apply Finset.sum_lt_sum
    · intro i hi
      exact div_le_div_of_nonneg_left (hd i hi) (by linarith [hw i hi]) (by linarith)
    · obtain ⟨i, hi, hi'⟩ := hpos
      have him := mem_range.mpr (Nat.lt_succ_of_le hi)
      have hdi : 0 < d i := add_pos_of_pos_of_nonneg hi'
        (mul_nonneg (Nat.cast_nonneg _) (hb i hi))
      exact ⟨i, him, div_lt_div_of_pos_left hdi (by linarith [hw i him]) (by linarith)⟩
  have half : (∑ i ∈ range (k+1), d i / w i) ≤
      2 * ∑ i ∈ range (k+1), d i / (w i + 1) := by
    rw [mul_sum]
    refine sum_le_sum (fun i hi => ?_)
    have h1 := hw i hi
    have h2 : 0 < w i := by linarith
    have h3 : 0 < w i + 1 := by linarith
    rw [← mul_div_assoc, div_le_div_iff₀ h2 h3]
    nlinarith [hd i hi]
  constructor
  · by_contra! h
    have hh := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (k : ℚ)+1) h
    linarith only [prev, next, strict, hh]
  · linarith only [prev, next, half]


private lemma norlund_profile (hG : StirlingFits G)
    (deg : ∀ i, (G i).natDegree ≤ i)
    (lead : ∀ i, 0 < (G i).coeff i) (k : ℕ) :
    ∀ r, 0 ≤ (G k).coeff r := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r
    by_cases h : k < r
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (deg k) h)]
    cases k with
    | zero =>
      have hr : r = 0 := by omega
      rw [hr]
      exact (lead 0).le
    | succ k =>
      cases r with
      | zero =>
        have hz := norlund_zero hG (k+1)
        have ha := (mul_eq_zero.mp hz).resolve_left (by positivity)
        rw [Polynomial.coeff_zero_eq_eval_zero, ha]
      | succ r =>
        have hh (i : ℕ) (hi : i ≤ k) := ih i (by omega)
        exact (harmonic_drop hG k r (fun i hi => hh i hi _)
          (fun i hi => hh i hi _) ⟨r, by omega, lead r⟩).1.le

private lemma harmonic_shift_bound (hG : StirlingFits G)
    (hn : ∀ i r, 0 ≤ (G i).coeff r) (k r : ℕ) :
    ((G k).comp (X + 1)).coeff r ≤ ∑ i ∈ range (k+1), (G i).coeff r := by
  rw [harmonic_translate hG, finsetSum_coeff]
  refine sum_le_sum (fun i hi => ?_)
  have hi' : (i : ℚ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  rw [coeff_C_mul, ← div_eq_inv_mul]
  exact div_le_self (hn i r) (by linarith)

private lemma row_identity (hG : StirlingFits G) (k : ℕ) (F : Polynomial ℚ)
    (hf : ∀ d : ℕ, (schurCoefficient (k+1) 1 d : ℚ) =
      (∏ i ∈ range (k+1), ((d : ℚ)+1-i)) * F.eval ((d : ℚ)+1-(↑(k+1 : ℕ) : ℚ))) :
    F = (X+1) * (∑ i ∈ range (k+1), G i) -
      (G k).comp (X + 1) - C ((k : ℚ)+2) * G (k+1) := by
  apply shifted_eval
  intro n
  let d := n + k + 1
  have hd : (d : ℚ) = (n : ℚ) + k + 1 := by simp [d]
  have hv : (d : ℚ)+1-(↑(k+1 : ℕ) : ℚ) = (n : ℚ)+1 := by push_cast; rw [hd]; ring
  have hu : (d : ℚ)+1-k = (n : ℚ)+1+1 := by rw [hd]; ring
  have ht : (d : ℚ)+2-(↑(k+1 : ℕ) : ℚ) = (n : ℚ)+1+1 := by push_cast; rw [hd]; ring
  have h := schurCoefficient_one_formula (k+1) d (by omega)
  rw [hf, Nat.add_sub_cancel, hG, hG, hv, hu, ht, prod_range_succ, hu] at h
  have eq : F.eval ((n : ℚ)+1) =
      (d : ℚ)*(G k).eval ((n : ℚ)+1+1) - ((k : ℚ)+2)*(G (k+1)).eval ((n : ℚ)+1) := by
    apply mul_left_cancel₀ (falling_cancel d (k+1) (by dsimp [d]; omega))
    rw [prod_range_succ, hu]
    push_cast at h
    linarith only [h]
  have hu' := norlund_prefix hG k (n+1)
  push_cast at hu'
  rw [eq, hd]
  simp only [eval_sub, eval_add, eval_mul, eval_comp, eval_X, eval_one, eval_C, eval_finsetSum]
  linarith only [hu']

private lemma positive_row_one (hG : StirlingFits G)
    (deg : ∀ i, (G i).natDegree ≤ i) (lead : ∀ i, 0 < (G i).coeff i)
    (k r : ℕ) (hk : 1 ≤ k) (hr : r < k) (F : Polynomial ℚ)
    (hf : ∀ d : ℕ, (schurCoefficient (k+1) 1 d : ℚ) =
      (∏ i ∈ range (k+1), ((d : ℚ)+1-i)) * F.eval ((d : ℚ)+1-(↑(k+1 : ℕ) : ℚ))) :
    0 < F.coeff (r+1) := by
  have hn := norlund_profile hG deg lead
  have ht := harmonic_shift_bound hG hn k (r+1)
  obtain ⟨hpos, hbound⟩ := harmonic_drop hG k r (fun i _ => hn i r)
    (fun i _ => hn i (r+1)) ⟨r, hr.le, lead r⟩
  have hkp : (0 : ℚ) < k := by exact_mod_cast (show 0 < k from hk)
  have hstrict := mul_pos hkp hpos
  rw [row_identity hG k F hf, coeff_sub, coeff_sub, coeff_C_mul, add_mul,
    coeff_add, coeff_X_mul, one_mul, finsetSum_coeff, finsetSum_coeff]
  linarith only [ht, hbound, hstrict]

end NorlundPositive

open NorlundPositive

theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H1_R1.H1 := by
  intro k hk F hf r hr hrk
  choose G deg fits lead using exists_norlund_stirling_poly
  have pos (i : ℕ) : 0 < (G i).coeff i := by
    rw [lead]
    positivity
  cases k with
  | zero => omega
  | succ k =>
    cases r with
    | zero => omega
    | succ r => exact positive_row_one (G := G) fits deg pos k r (by omega) (by omega) F hf
