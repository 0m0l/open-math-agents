import OMAStatements.S_mo_304781

open OMA.S_mo_304781

namespace OMA.P_mo_304781

private lemma part1 {F : Type} [Field F] (a b c : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    frickePoly (lambdaToTrace ⟨a, b, c⟩) = 0 := by
  dsimp only [frickePoly, lambdaToTrace]
  let s := a * a + b * b + c * c
  change s / (b * c) * (s / (b * c)) + s / (c * a) * (s / (c * a)) +
      s / (a * b) * (s / (a * b)) - s / (b * c) * (s / (c * a)) * (s / (a * b)) = 0
  have habc : a * a * (b * b) * (c * c) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha) (mul_ne_zero hb hb)) (mul_ne_zero hc hc)
  have hmul : (s / (b * c) * (s / (b * c)) + s / (c * a) * (s / (c * a)) +
      s / (a * b) * (s / (a * b)) - s / (b * c) * (s / (c * a)) * (s / (a * b))) *
      (a * a * (b * b) * (c * c)) = 0 := by
    have h1 : s / (b * c) * (s / (b * c)) * (a * a * (b * b) * (c * c)) = s * s * (a * a) := by
      have hbc : b * c ≠ 0 := mul_ne_zero hb hc
      have hden : a * a * (b * b) * (c * c) = b * c * (b * c) * (a * a) := by ac_rfl
      rw [div_mul_div_comm, hden, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hbc hbc)]
    have h2 : s / (c * a) * (s / (c * a)) * (a * a * (b * b) * (c * c)) = s * s * (b * b) := by
      have hca : c * a ≠ 0 := mul_ne_zero hc ha
      have hden : a * a * (b * b) * (c * c) = c * a * (c * a) * (b * b) := by ac_rfl
      rw [div_mul_div_comm, hden, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hca hca)]
    have h3 : s / (a * b) * (s / (a * b)) * (a * a * (b * b) * (c * c)) = s * s * (c * c) := by
      have hab : a * b ≠ 0 := mul_ne_zero ha hb
      have hden : a * a * (b * b) * (c * c) = a * b * (a * b) * (c * c) := by ac_rfl
      rw [div_mul_div_comm, hden, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hab hab)]
    have h4 : s / (b * c) * (s / (c * a)) * (s / (a * b)) * (a * a * (b * b) * (c * c)) = s * s * s := by
      have hden : b * c * (c * a) * (a * b) = a * a * (b * b) * (c * c) := by ac_rfl
      rw [div_mul_div_comm, div_mul_div_comm, hden, div_mul_cancel₀ _ habc]
    rw [sub_mul, add_mul, add_mul, h1, h2, h3, h4, ← mul_add, ← mul_add, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right habc

private lemma add_div' {F : Type} [Field F] (a b c : F) :
    (a + b) / c = a / c + b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, add_mul]

private lemma sub_div' {F : Type} [Field F] (a b c : F) :
    (a - b) / c = a / c - b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, sub_mul]

private lemma rat_trace_gt_two (a b c : ℚ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    2 < (a * a + b * b + c * c) / (b * c) := by
  have hbc : 0 < b * c := Rat.mul_pos hb hc
  have hbc_ne : b * c ≠ 0 := ne_of_gt hbc
  have hdiff : (a * a + b * b + c * c) / (b * c) - 2 = (a * a + (b - c) * (b - c)) / (b * c) := by
    rw [← mul_div_cancel_right₀ (2 : ℚ) hbc_ne, ← sub_div']
    congr 1
    rw [two_mul, sub_mul, mul_sub, mul_sub]
    simp only [sub_eq_add_neg, neg_add, neg_neg, mul_comm c b]
    ac_rfl
  have hsq : 0 ≤ (b - c) * (b - c) := by
    rcases le_total 0 (b - c) with h | h
    · exact Rat.mul_nonneg h h
    · have hneg : 0 ≤ c - b := sub_nonneg.mpr (sub_nonpos.mp h)
      have heq : (b - c) * (b - c) = (c - b) * (c - b) := by rw [← neg_sub c b, neg_mul_neg]
      rw [heq]; exact Rat.mul_nonneg hneg hneg
  have hnum : 0 < a * a + (b - c) * (b - c) :=
    add_pos_of_pos_of_nonneg (Rat.mul_pos ha ha) hsq
  have hinv : 0 < (b * c)⁻¹ := Rat.inv_pos.mpr hbc
  have hpos : 0 < (a * a + b * b + c * c) / (b * c) - 2 := by
    rw [hdiff, div_eq_mul_inv]
    exact Rat.mul_pos hnum hinv
  exact sub_pos.mp hpos

private lemma shear_trace {F : Type} [Field F] (a b c : F) (_ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a * a + b * b + c * c) / (b * c) = b / c + (b / c)⁻¹ + (b / c)⁻¹ * (c / a * (c / a))⁻¹ := by
  have hbc : b * c ≠ 0 := mul_ne_zero hb hc
  have h1 : (b / c)⁻¹ = c / b := inv_div b c
  have h2 : (b / c)⁻¹ * (c / a * (c / a))⁻¹ = a * a / (b * c) := by
    rw [h1, div_mul_div_comm, inv_div, div_mul_div_comm]
    have hnum : c * (a * a) = (a * a) * c := mul_comm _ _
    have hden : b * (c * c) = (b * c) * c := by ac_rfl
    rw [hnum, hden, mul_div_mul_right _ _ hc]
  rw [h2, h1]
  refine (eq_div_of_mul_eq hbc ?_).symm
  rw [add_mul, add_mul, div_mul_cancel₀ _ hbc]
  have hb1 : b / c * (b * c) = b * b := by rw [mul_comm b c, ← mul_assoc, div_mul_cancel₀ _ hc]
  have hc1 : c / b * (b * c) = c * c := by rw [← mul_assoc, div_mul_cancel₀ _ hb]
  rw [hb1, hc1]; ac_rfl

end OMA.P_mo_304781

theorem OMA.solution : type_of% @OMA.S_mo_304781.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro F _ ⟨a, b, c⟩ ha hb hc
    exact OMA.P_mo_304781.part1 a b c ha hb hc
  · intro ⟨a, b, c⟩ ha hb hc
    refine ⟨OMA.P_mo_304781.rat_trace_gt_two a b c ha hb hc, ?_, ?_⟩
    · have h := OMA.P_mo_304781.rat_trace_gt_two b c a hb hc ha
      have heq : b * b + c * c + a * a = a * a + b * b + c * c := by ac_rfl
      simpa [lambdaToTrace, heq] using h
    · have h := OMA.P_mo_304781.rat_trace_gt_two c a b hc ha hb
      have heq : c * c + a * a + b * b = a * a + b * b + c * c := by ac_rfl
      simpa [lambdaToTrace, heq] using h
  · intro F _ ⟨a, b, c⟩ ha hb hc hbc habc
    dsimp only at ha hb hc hbc habc
    let s := a * a + b * b + c * c
    let d := b * b + c * c
    have hx_ne : s / (b * c) ≠ 0 := div_ne_zero habc (mul_ne_zero hb hc)
    have hfr := OMA.P_mo_304781.part1 a b c ha hb hc
    dsimp only [frickePoly, lambdaToTrace] at hfr
    have hs' : d / a * (d / a) + b * b + c * c = d * s / (a * a) := by
      refine eq_div_of_mul_eq (mul_ne_zero ha ha) ?_
      rw [add_assoc (d / a * (d / a)), div_mul_div_comm, add_mul,
          div_mul_cancel₀ _ (mul_ne_zero ha ha), ← mul_add]
      congr 1; dsimp only [s, d]; ac_rfl
    have hyz_sum : s / (c * a) * (s / (c * a)) + s / (a * b) * (s / (a * b)) =
        s * s * d / (a * a * (b * b) * (c * c)) := by
      have hden : a * a * (b * b) * (c * c) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha) (mul_ne_zero hb hb)) (mul_ne_zero hc hc)
      refine eq_div_of_mul_eq hden ?_
      have h1 : s / (c * a) * (s / (c * a)) * (a * a * (b * b) * (c * c)) = s * s * (b * b) := by
        have hca : c * a ≠ 0 := mul_ne_zero hc ha
        have hd : a * a * (b * b) * (c * c) = c * a * (c * a) * (b * b) := by ac_rfl
        rw [div_mul_div_comm, hd, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hca hca)]
      have h2 : s / (a * b) * (s / (a * b)) * (a * a * (b * b) * (c * c)) = s * s * (c * c) := by
        have hab : a * b ≠ 0 := mul_ne_zero ha hb
        have hd : a * a * (b * b) * (c * c) = a * b * (a * b) * (c * c) := by ac_rfl
        rw [div_mul_div_comm, hd, ← mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hab hab)]
      rw [add_mul, h1, h2, ← mul_add]
    have hmut_eq : lambdaToTrace (mutateA1 ⟨a, b, c⟩) = mutateT1 (lambdaToTrace ⟨a, b, c⟩) := by
      dsimp only [lambdaToTrace, mutateA1, mutateT1]
      change (⟨(d / a * (d / a) + b * b + c * c) / (b * c),
               (d / a * (d / a) + b * b + c * c) / (c * (d / a)),
               (d / a * (d / a) + b * b + c * c) / (d / a * b)⟩ : TraceTriple F) =
             ⟨(s / (c * a) * (s / (c * a)) + s / (a * b) * (s / (a * b))) / (s / (b * c)),
              s / (c * a), s / (a * b)⟩
      congr 1
      · rw [hs', hyz_sum, div_div, div_div_div_eq]
        have hnum : s * s * d * (b * c) = d * s * (s * (b * c)) := by ac_rfl
        have hden : a * a * (b * b) * (c * c) * s = a * a * (b * c) * (s * (b * c)) := by ac_rfl
        rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero habc (mul_ne_zero hb hc))]
      · rw [hs', ← mul_div_assoc c d a, div_div_div_eq]
        have hnum : d * s * a = s * (a * d) := by ac_rfl
        have hden : a * a * (c * d) = c * a * (a * d) := by ac_rfl
        rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero ha hbc)]
      · rw [hs', div_mul_eq_mul_div, div_div_div_eq]
        have hnum : d * s * a = s * (a * d) := by ac_rfl
        have hden : a * a * (d * b) = a * b * (a * d) := by ac_rfl
        rw [hnum, hden, mul_div_mul_right _ _ (mul_ne_zero ha hbc)]
    refine ⟨hmut_eq, ?_, ?_, ?_, ?_⟩
    · dsimp only [lambdaToTrace, mutateT1]
      exact mul_div_cancel₀ _ hx_ne
    · dsimp only [lambdaToTrace, mutateT1]
      have h1 : (s / (b * c) + (s / (c * a) * (s / (c * a)) + s / (a * b) * (s / (a * b))) /
          (s / (b * c))) * (s / (b * c)) = s / (c * a) * (s / (a * b)) * (s / (b * c)) := by
        rw [add_mul, div_mul_cancel₀ _ hx_ne]
        have h2 := sub_eq_zero.mp hfr
        change s / (b * c) * (s / (b * c)) + s / (c * a) * (s / (c * a)) + s / (a * b) * (s / (a * b)) =
          s / (b * c) * (s / (c * a)) * (s / (a * b)) at h2
        rw [← add_assoc, h2]; ac_rfl
      exact mul_right_cancel₀ hx_ne h1
    · dsimp only [mutateA1]
      congr 1
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ a hbc]
    · dsimp only [lambdaToTrace, mutateT1]
      congr 1
      have hnum : s / (c * a) * (s / (c * a)) + s / (a * b) * (s / (a * b)) ≠ 0 := by
        rw [hyz_sum]
        exact div_ne_zero (mul_ne_zero (mul_ne_zero habc habc) hbc)
          (mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha) (mul_ne_zero hb hb)) (mul_ne_zero hc hc))
      rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hnum]
  · intro F _ ⟨a, b, c⟩ ha hb hc
    dsimp only at ha hb hc
    dsimp only [shearFromLambda, lambdaToTrace]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [div_mul_div_cancel₀ hc, div_mul_div_cancel₀ ha, div_self hb]
    · exact OMA.P_mo_304781.shear_trace a b c ha hb hc
    · have h := OMA.P_mo_304781.shear_trace b c a hb hc ha
      have heq : b * b + c * c + a * a = a * a + b * b + c * c := by ac_rfl
      rwa [heq] at h
    · have h := OMA.P_mo_304781.shear_trace c a b hc ha hb
      have heq : c * c + a * a + b * b = a * a + b * b + c * c := by ac_rfl
      rwa [heq] at h
  · intro F _ ⟨x, y, z⟩ hfr
    dsimp only [frickePoly] at hfr
    refine ⟨?_, ?_⟩
    · dsimp only [frickePoly, dehnTwist1]
      have h1 : (x * z - y) * (x * z - y) - x * z * (x * z - y) = y * y - x * y * z := by
        rw [← sub_mul, sub_sub_cancel_left, neg_mul, mul_sub, neg_sub]
        congr 1; ac_rfl
      rw [add_sub_assoc, h1, ← add_sub_assoc]
      have h2 : x * x + z * z + y * y = x * x + y * y + z * z := by ac_rfl
      rw [h2]; exact hfr
    · intro hy
      dsimp only [dehnTwist1]
      congr 1
      have h1 : (x * z - y) * y = x * x + z * z := by
        rw [sub_mul]
        have h2 := sub_eq_zero.mp hfr
        have h3 : x * x + z * z + y * y = x * z * y := by
          have hl : x * x + z * z + y * y = x * x + y * y + z * z := by ac_rfl
          have hr : x * y * z = x * z * y := by ac_rfl
          rw [hl, ← hr]; exact h2
        exact (eq_sub_of_add_eq h3).symm
      exact eq_div_of_mul_eq hy h1
  · intro F _ ⟨a, b, c⟩ ha hb hbc
    dsimp only at ha hb hbc
    dsimp only [mutateA1, mutateA2]
    let d := b * b + c * c
    have hb2 : ((d / a * (d / a) + c * c) / b) = (d * d + a * a * (c * c)) / (a * a * b) := by
      have ha2 : a * a ≠ 0 := mul_ne_zero ha ha
      refine eq_div_of_mul_eq (mul_ne_zero ha2 hb) ?_
      rw [mul_comm (a * a) b, ← mul_assoc, div_mul_cancel₀ _ hb, div_mul_div_comm,
          add_mul, div_mul_cancel₀ _ ha2, mul_comm (c * c)]
    have hnum : ((d * d + a * a * (c * c)) / (a * a * b)) * ((d * d + a * a * (c * c)) / (a * a * b)) + c * c =
        d * (d * d * d + 2 * (a * a) * (c * c) * d + a * a * (a * a) * (c * c)) / (a * a * (a * a) * (b * b)) := by
      have hden : a * a * (a * a) * (b * b) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha) (mul_ne_zero ha ha)) (mul_ne_zero hb hb)
      refine eq_div_of_mul_eq hden ?_
      have h1 : (d * d + a * a * (c * c)) / (a * a * b) * ((d * d + a * a * (c * c)) / (a * a * b)) *
          (a * a * (a * a) * (b * b)) = (d * d + a * a * (c * c)) * (d * d + a * a * (c * c)) := by
        have hd : a * a * (a * a) * (b * b) = (a * a * b) * (a * a * b) := by ac_rfl
        rw [div_mul_div_comm, hd, div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha) hb)
          (mul_ne_zero (mul_ne_zero ha ha) hb))]
      rw [add_mul, h1, mul_add (d * d + a * a * (c * c)), add_mul (d * d), add_mul (d * d)]
      have h2 : (d * d) * (a * a * (c * c)) + (a * a * (c * c)) * (d * d) =
          d * (2 * (a * a) * (c * c) * d) := by
        rw [mul_comm (a * a * (c * c)) (d * d), ← two_mul]; ac_rfl
      have h3 : (a * a * (c * c)) * (a * a * (c * c)) + c * c * (a * a * (a * a) * (b * b)) =
          d * (a * a * (a * a) * (c * c)) := by
        have hl : (a * a * (c * c)) * (a * a * (c * c)) = (c * c) * (a * a * (a * a) * (c * c)) := by ac_rfl
        have hr : c * c * (a * a * (a * a) * (b * b)) = (b * b) * (a * a * (a * a) * (c * c)) := by ac_rfl
        rw [hl, hr, ← add_mul, add_comm (c * c) (b * b)]
      have h4 : d * d * (d * d) = d * (d * d * d) := by ac_rfl
      have hrearr : d * d * (d * d) + a * a * (c * c) * (d * d) + (d * d * (a * a * (c * c)) +
            a * a * (c * c) * (a * a * (c * c))) + c * c * (a * a * (a * a) * (b * b)) =
          d * d * (d * d) + (d * d * (a * a * (c * c)) + a * a * (c * c) * (d * d)) +
            (a * a * (c * c) * (a * a * (c * c)) + c * c * (a * a * (a * a) * (b * b))) := by ac_rfl
      rw [hrearr, h2, h3, h4, ← mul_add, ← mul_add]
    change (((d / a * (d / a) + c * c) / b) * ((d / a * (d / a) + c * c) / b) + c * c) / (d / a) *
        (a * a * a * (b * b)) =
      d * d * d + 2 * (a * a) * (c * c) * d + a * a * (a * a) * (c * c)
    rw [hb2, hnum, div_div_div_eq, div_mul_eq_mul_div]
    have hnum2 : d * (d * d * d + 2 * (a * a) * (c * c) * d + a * a * (a * a) * (c * c)) * a *
        (a * a * a * (b * b)) =
        (d * d * d + 2 * (a * a) * (c * c) * d + a * a * (a * a) * (c * c)) *
        (a * a * (a * a) * (b * b) * d) := by ac_rfl
    rw [hnum2, mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ha ha) (mul_ne_zero ha ha)) (mul_ne_zero hb hb)) hbc)]
