import OMAReductions.R_oeis_a290268_R2

-- Reduction oeis-a290268.R2.H1.R1 of step oeis-a290268.R2.H1
-- Credit: @drmarkolukic-afk
/-!
The zero logarithmic column of OEIS A290268, after removing the factor X.
The center and adjacent positions are handled here. The two interior
hypotheses have finite ranges for each depth. The fourth hypothesis
isolates an arithmetic tail with a ceiling-log cutoff depending on the depth.
Prepared by drmarkolukic-afk with HAL and Codex.

The statement was formalized by Sudharsan Rajendiran. The reduction by
@i-qedaudit uses the earlier work of @balacccpbule-ux and @7fff-zip.
We use its coefficient reflection lemma. The underlying sequence is due
to Vladimir Reshetnikov. For prior results on fixed depths, paired
factors, central strips and cutoffs see the ProveIt reports prepared for
Vladimir Reshetnikov with OpenAI. We make no priority claim for those
results. This is a separate elementary argument in rational polynomials.

https://oeis.org/A290268
https://lefttosolve.com/r/15215#reductions/oeis-a290268.R2.lean
https://github.com/lefttosolve2/open-math-agents/pull/180486
https://github.com/VladimirReshetnikov/ProveIt/tree/main/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/power-tower-derivative-term-counts
https://github.com/VladimirReshetnikov/ProveIt/tree/main/SetTheory/Cardinals/docs/reports/generating-functions-and-asymptotics/oeis-sequence-asymptotics/a290268-unbounded-deficits
-/

namespace OMA.R_oeis_a290268_R2_H1_R1
open Polynomial Finset

/-- Seven fixed depths, including the first depth beyond the through-eight
classification in the cited report. Only the zero logarithmic column is used. -/
def H1 : Prop :=
  ∀ D q : ℕ, 3 ≤ D → D ≤ 9 → 1 ≤ q → (q ≠ 2*D ∨ Odd D) →
    (∏ i ∈ range (2*D+q+1), (C (2*(D:ℚ)) + X - C (i:ℚ))).coeff D ≠ 0

/-- The shorter negative block. -/
def H2 : Prop :=
  ∀ D q : ℕ, 10 ≤ D → 1 ≤ q → q+2 ≤ 2*D →
    ((∏ i ∈ Ico q (2*D), (C ((i:ℚ)+1) + X)) *
      ∏ i ∈ range q, (C (((i:ℚ)+1)^2) - X^2)).coeff (D-1) ≠ 0

/-- The longer negative block below the explicit prime cutoff. -/
def H3 : Prop :=
  ∀ D q : ℕ, 10 ≤ D → 2*D+2 ≤ q →
    q < 2*(D-1) * max (max 3200 (2*D))
      (Nat.clog 2 ((∏ k ∈ Ico (D-1) (2*(D-1)),
        (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff (D-1))^3)) →
    ((∏ i ∈ Ico (2*D) q, (C ((i:ℚ)+1) + X)) *
      ∏ i ∈ range (2*D), (C (((i:ℚ)+1)^2) - X^2)).coeff (D-1) ≠ 0

/-- Uniform nonvanishing from the explicit prime cutoff onward.
The compressed positive products specify the cutoff without any local definitions. -/
def H4 : Prop :=
  ∀ D q : ℕ, 10 ≤ D →
    2*(D-1) * max (max 3200 (2*D))
      (Nat.clog 2 ((∏ k ∈ Ico (D-1) (2*(D-1)),
        (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff (D-1))^3)) ≤ q →
    (∏ i ∈ range (2*D+q+1), (C (2*(D:ℚ)) + X - C (i:ℚ))).coeff D ≠ 0

lemma fallen (m q : ℕ) :
    (∏ i ∈ range (m+q+1), (C (m:ℚ) + X - C (i:ℚ))) =
      X * ((∏ i ∈ range m, (C ((i:ℚ)+1) + X)) *
        ∏ i ∈ range q, (X - C ((i:ℚ)+1))) := by
  induction q with
  | zero =>
    rw [add_zero, prod_range_succ, prod_range_zero, mul_one]
    have hp : (∏ i ∈ range m, (C (m:ℚ) + X - C (i:ℚ))) =
        ∏ i ∈ range m, (C ((i:ℚ)+1) + X) := by
      rw [← prod_range_reflect (fun i : ℕ => C (m:ℚ) + X - C (i:ℚ)) m]
      apply prod_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      simp only [map_sub, map_one, map_add]
      ring
    rw [hp, add_sub_cancel_left, mul_comm]
  | succ q ih =>
    rw [← add_assoc m q 1, prod_range_succ, ih, prod_range_succ (f := fun i : ℕ => X - C ((i:ℚ)+1))]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one]
    ring

lemma pair_identity (m q : ℕ) (hm : m ≤ q) :
    (∏ i ∈ range m, (C ((i:ℚ)+1) - X)) * (∏ i ∈ range q, (C ((i:ℚ)+1) + X)) =
      (∏ i ∈ Ico m q, (C ((i:ℚ)+1) + X)) *
      ∏ i ∈ range m, (C (((i:ℚ)+1)^2) - X^2) := by
  rw [← prod_range_mul_prod_Ico (fun i : ℕ => C ((i:ℚ)+1) + X) hm, ← mul_assoc,
      ← prod_mul_distrib, mul_comm]
  apply congrArg
  apply prod_congr rfl
  intro i _
  rw [map_pow]
  ring

lemma orient_left (m q d : ℕ) (hm : q ≤ m)
    (h : ((∏ i ∈ Ico q m, (C ((i:ℚ)+1) + X)) *
          ∏ i ∈ range q, (C (((i:ℚ)+1)^2) - X^2)).coeff d ≠ 0) :
    (∏ i ∈ range (m+q+1), (C (m:ℚ) + X - C (i:ℚ))).coeff (d+1) ≠ 0 := by
  rw [fallen, coeff_X_mul]
  have swap : (∏ i ∈ range q, (X - C ((i:ℚ)+1))) =
      C ((-1:ℚ)^q) * ∏ i ∈ range q, (C ((i:ℚ)+1) - X) := by
    rw [map_pow, map_neg, map_one]
    simp_rw [show ∀ i : ℕ, X - C ((i:ℚ)+1) = -1 * (C ((i:ℚ)+1) - X) by
      intro i; ring]
    rw [prod_mul_distrib, prod_const, card_range]
  rw [swap, mul_comm, mul_assoc, pair_identity q m hm, coeff_C_mul]
  exact mul_ne_zero (by simp) h

lemma orient_right (m q d : ℕ) (hm : m ≤ q)
    (h : ((∏ i ∈ Ico m q, (C ((i:ℚ)+1) + X)) *
          ∏ i ∈ range m, (C (((i:ℚ)+1)^2) - X^2)).coeff d ≠ 0) :
    (∏ i ∈ range (m+q+1), (C (m:ℚ) + X - C (i:ℚ))).coeff (d+1) ≠ 0 := by
  rw [fallen, coeff_X_mul]
  intro he
  have he' := congrArg (fun z : ℚ => (-1:ℚ)^d * z) he
  rw [← A290268PriorKernelR2.coeff_neg_input, mul_comp, Polynomial.prod_comp,
      Polynomial.prod_comp] at he'
  simp only [add_comp, sub_comp, C_comp, X_comp, ← sub_eq_add_neg, mul_zero] at he'
  have swap : (∏ i ∈ range q, (-X - C ((i:ℚ)+1))) =
      C ((-1:ℚ)^q) * ∏ i ∈ range q, (C ((i:ℚ)+1) + X) := by
    rw [map_pow, map_neg, map_one]
    simp_rw [show ∀ i : ℕ, -X - C ((i:ℚ)+1) = -1 * (C ((i:ℚ)+1) + X) by
      intro i; ring]
    rw [prod_mul_distrib, prod_const, card_range]
  rw [swap, mul_left_comm, pair_identity m q hm, coeff_C_mul] at he'
  exact (mul_ne_zero (by simp) h) he'

lemma paired_signs (m j : ℕ) :
    let p := ∏ i ∈ range m, (C (((i:ℚ)+1)^2) - X^2)
    p.coeff (2*j+1) = 0 ∧ 0 ≤ (-1:ℚ)^j * p.coeff (2*j) ∧
    (j ≤ m → 0 < (-1:ℚ)^j * p.coeff (2*j)) := by
  induction m generalizing j with
  | zero =>
    cases j <;> simp [coeff_one]
  | succ m ih =>
    let p := ∏ i ∈ range m, (C (((i:ℚ)+1)^2) - X^2)
    have c (n : ℕ) : (p * (C (((m:ℚ)+1)^2) - X^2)).coeff (n+2) =
        p.coeff (n+2) * ((m:ℚ)+1)^2 - p.coeff n := by
      rw [mul_sub, coeff_sub, coeff_mul_C, coeff_mul_X_pow]
    rw [prod_range_succ]
    dsimp only
    cases j with
    | zero =>
      have hz : 0 < p.coeff 0 := by simpa [p] using (ih 0).2.2 (Nat.zero_le m)
      have h1 : p.coeff 1 = 0 := by simpa [p] using (ih 0).1
      change let a := p * (C (((m:ℚ)+1)^2) - X^2)
             a.coeff (2*0+1) = 0 ∧ _
      simp only [mul_zero, zero_add, mul_sub, coeff_sub, coeff_mul_C, coeff_mul_X_pow',
        show ¬ 2 ≤ (1:ℕ) by decide, show ¬ 2 ≤ (0:ℕ) by decide, if_false,
        h1, zero_mul, sub_zero, pow_zero, one_mul, true_and]
      exact ⟨(mul_pos hz (by positivity)).le, fun _ => mul_pos hz (by positivity)⟩
    | succ j =>
      have hs : 0 < ((m:ℚ)+1)^2 := by positivity
      have h1 : p.coeff (2*(j+1)+1) = 0 := (ih (j+1)).1
      have h2 : p.coeff (2*j+1) = 0 := (ih j).1
      have he : (-1:ℚ)^(j+1) * (p * (C (((m:ℚ)+1)^2) - X^2)).coeff (2*(j+1)) =
          (-1:ℚ)^(j+1) * p.coeff (2*(j+1)) * ((m:ℚ)+1)^2 + (-1:ℚ)^j * p.coeff (2*j) := by
        rw [show 2*(j+1) = 2*j+2 by omega, c, pow_succ]
        ring
      refine ⟨?_, ?_⟩
      · rw [show 2*(j+1)+1 = 2*j+1+2 by omega, c, h2,
            show 2*j+1+2 = 2*(j+1)+1 by omega, h1]
        ring
      · rw [he]
        have hn := mul_nonneg (ih (j+1)).2.1 hs.le
        exact ⟨add_nonneg hn (ih j).2.1, fun hj =>
          add_pos_of_nonneg_of_pos hn ((ih j).2.2 (by omega))⟩

lemma near_pair (m n d : ℕ) (hm : m ≤ n) (hn : n ≤ m+1)
    (hd : d ≤ 2*m) (he : n ≠ m ∨ Even d) :
    ((∏ i ∈ Ico m n, (C ((i:ℚ)+1) + X)) *
         ∏ i ∈ range m, (C (((i:ℚ)+1)^2) - X^2)).coeff d ≠ 0 := by
  let p := ∏ i ∈ range m, (C (((i:ℚ)+1)^2) - X^2)
  have ev (j : ℕ) (hj : j ≤ m) : p.coeff (2*j) ≠ 0 := by
    intro h
    have hpos : 0 < (-1:ℚ)^j * p.coeff (2*j) := (paired_signs m j).2.2 hj
    rw [h, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have od (j : ℕ) : p.coeff (2*j+1) = 0 := (paired_signs m j).1
  by_cases hn' : n = m
  · subst n
    obtain ⟨j,hj⟩ := he.resolve_left (by simp)
    rw [Ico_self, prod_empty, one_mul, show d = 2*j by omega]
    exact ev j (by omega)
  · rw [show n = m+1 by omega, prod_Ico_succ_top le_rfl, Ico_self, prod_empty, one_mul]
    change ((C ((m:ℚ)+1) + X) * p).coeff d ≠ 0
    rw [add_mul, coeff_add, coeff_C_mul]
    rcases Nat.even_or_odd d with ⟨j,hj⟩ | ⟨j,hj⟩
    · have hx : (X*p).coeff d = 0 := by
        cases j with
        | zero => rw [show d = 0 by omega, coeff_X_mul_zero]
        | succ j => rw [show d = (2*j+1)+1 by omega, coeff_X_mul, od]
      rw [hx, add_zero, show d = 2*j by omega]
      exact mul_ne_zero (by positivity) (ev j (by omega))
    · rw [hj, coeff_X_mul, od, mul_zero, zero_add]
      exact ev j (by omega)

lemma center (D q : ℕ) (hD : 3 ≤ D) (hl : 2*D ≤ q+1) (hr : q ≤ 2*D+1)
    (he : q ≠ 2*D ∨ Odd D) :
    (∏ i ∈ range (2*D+q+1), (C (2*(D:ℚ)) + X - C (i:ℚ))).coeff D ≠ 0 := by
  have hcast : 2*(D:ℚ) = ((2*D:ℕ):ℚ) := by push_cast; rfl
  rw [hcast]
  have hd : q = 2*D → Even (D-1) := by
    intro h
    obtain ⟨k,hk⟩ := he.resolve_left (not_ne_iff.mpr h)
    exact ⟨k, by omega⟩
  rcases le_total (2*D) q with h|h
  · have hh := orient_right (2*D) q (D-1) h (near_pair _ _ _ h hr (by omega)
      (or_iff_not_imp_left.mpr (fun hn => hd (not_ne_iff.mp hn))))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)] at hh
  · have hh := orient_left (2*D) q (D-1) h (near_pair _ _ _ h hl (by omega)
      (or_iff_not_imp_left.mpr (fun hn => hd (not_ne_iff.mp hn).symm)))
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ D)] at hh

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a290268_R2.H1 := by
  intro hband hleft hright htail D q hD hq he
  by_cases small : D ≤ 9
  · exact hband D q hD small hq he
  have h10 : 10 ≤ D := by omega
  have hcast : 2*(D:ℚ) = ((2*D:ℕ):ℚ) := by push_cast; rfl
  by_cases hl : q+2 ≤ 2*D
  · have h := orient_left (2*D) q (D-1) (by omega) (hleft D q h10 hq hl)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ D)] at h
    rwa [hcast]
  by_cases hr : 2*D+2 ≤ q
  · rcases lt_or_ge q (2*(D-1) * max (max 3200 (2*D))
      (Nat.clog 2 ((∏ k ∈ Ico (D-1) (2*(D-1)),
        (∏ j ∈ range k, (X + C (j+1) : Polynomial ℕ)).coeff (D-1))^3))) with hs | hs
    · have h := orient_right (2*D) q (D-1) (by omega) (hright D q h10 hr hs)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ D)] at h
      rwa [hcast]
    · exact htail D q h10 hs
  exact center D q hD (by omega) (by omega) he

end OMA.R_oeis_a290268_R2_H1_R1
