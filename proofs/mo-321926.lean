import OMAStatements.S_mo_321926
import Mathlib

-- Problem: mo-321926
-- Upstream: https://mathoverflow.net/questions/321926
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace MO321926
open OMA.S_mo_321926

theorem kext {x y : QSqrtNeg3} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x; cases y; simp_all

theorem norm_ne {x : QSqrtNeg3} (hx : x ≠ kZero) : kNorm x ≠ 0 := by
  intro h
  apply hx
  unfold kNorm at h
  have h1 : x.re = 0 := by nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]
  have h2 : x.im = 0 := by nlinarith [mul_self_nonneg x.re, mul_self_nonneg x.im]
  exact kext h1 h2

theorem mul_inv' (x : QSqrtNeg3) (hx : x ≠ kZero) : kMul x (kInv x) = kOne := by
  have h := norm_ne hx
  apply kext
  · simp only [kMul, kInv, kOne]
    field_simp
    unfold kNorm; ring
  · simp only [kMul, kInv, kOne]
    field_simp
    ring

instance : Zero QSqrtNeg3 := ⟨kZero⟩
instance : One QSqrtNeg3 := ⟨kOne⟩
instance : Add QSqrtNeg3 := ⟨kAdd⟩
instance : Neg QSqrtNeg3 := ⟨kNeg⟩

instance : CommRing QSqrtNeg3 where
  add := kAdd
  zero := kZero
  neg := kNeg
  sub := kSub
  mul := kMul
  one := kOne
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := kext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add a := kext (zero_add _) (zero_add _)
  add_zero a := kext (add_zero _) (add_zero _)
  add_comm a b := kext (add_comm _ _) (add_comm _ _)
  neg_add_cancel a := kext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg a b := kext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  mul_assoc a b c := by
    apply kext
    · change (kMul (kMul a b) c).re = (kMul a (kMul b c)).re
      simp only [kMul]; ring
    · change (kMul (kMul a b) c).im = (kMul a (kMul b c)).im
      simp only [kMul]; ring
  mul_comm a b := by
    apply kext
    · change (kMul a b).re = (kMul b a).re
      simp only [kMul]; ring
    · change (kMul a b).im = (kMul b a).im
      simp only [kMul]; ring
  one_mul a := by
    apply kext
    · change (kMul kOne a).re = a.re
      simp only [kMul, kOne]; ring
    · change (kMul kOne a).im = a.im
      simp only [kMul, kOne]; ring
  mul_one a := by
    apply kext
    · change (kMul a kOne).re = a.re
      simp only [kMul, kOne]; ring
    · change (kMul a kOne).im = a.im
      simp only [kMul, kOne]; ring
  zero_mul a := by
    apply kext
    · change (kMul kZero a).re = 0
      simp only [kMul, kZero]; ring
    · change (kMul kZero a).im = 0
      simp only [kMul, kZero]; ring
  mul_zero a := by
    apply kext
    · change (kMul a kZero).re = 0
      simp only [kMul, kZero]; ring
    · change (kMul a kZero).im = 0
      simp only [kMul, kZero]; ring
  left_distrib a b c := by
    apply kext
    · change (kMul a (kAdd b c)).re = (kAdd (kMul a b) (kMul a c)).re
      simp only [kMul, kAdd]; ring
    · change (kMul a (kAdd b c)).im = (kAdd (kMul a b) (kMul a c)).im
      simp only [kMul, kAdd]; ring
  right_distrib a b c := by
    apply kext
    · change (kMul (kAdd a b) c).re = (kAdd (kMul a c) (kMul b c)).re
      simp only [kMul, kAdd]; ring
    · change (kMul (kAdd a b) c).im = (kAdd (kMul a c) (kMul b c)).im
      simp only [kMul, kAdd]; ring
  natCast_zero := kext Nat.cast_zero rfl
  natCast_succ n := kext (Nat.cast_succ n) (add_zero (0:ℚ)).symm
  intCast_ofNat n := kext (Int.cast_natCast n) rfl
  intCast_negSucc n := kext (Int.cast_negSucc n) (neg_zero (G := ℚ)).symm

instance : Field QSqrtNeg3 where
  inv := kInv
  exists_pair_ne := ⟨kZero, kOne, by decide +kernel⟩
  mul_inv_cancel := mul_inv'
  inv_zero := by
    change kInv kZero = kZero
    decide +kernel
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharZero QSqrtNeg3 where
  cast_injective a b h := by
    have : ((a:ℚ)) = b := congrArg QSqrtNeg3.re h
    exact_mod_cast this

theorem eAdd (x y) : kAdd x y = x + y := rfl
theorem eSub (x y) : kSub x y = x - y := rfl
theorem eMul (x y) : kMul x y = x * y := rfl
theorem eNeg (x) : kNeg x = - x := rfl
theorem eDiv (x y) : kDiv x y = x / y := (div_eq_mul_inv x y).symm
theorem eOne : kOne = 1 := rfl
theorem eZero : kZero = 0 := rfl
theorem eInt (n : ℤ) : kOfRat (n : ℚ) = (n : QSqrtNeg3) := rfl
theorem e0 : kOfRat 0 = 0 := rfl
theorem e1 : kOfRat 1 = 1 := rfl
theorem e2 : kOfRat 2 = 2 := by have := eInt 2; exact_mod_cast this
theorem e3 : kOfRat 3 = 3 := by have := eInt 3; exact_mod_cast this
theorem e6 : kOfRat 6 = 6 := by have := eInt 6; exact_mod_cast this
theorem e4 : kOfRat 4 = 4 := by have := eInt 4; exact_mod_cast this
theorem e8 : kOfRat 8 = 8 := by have := eInt 8; exact_mod_cast this
theorem e22 : kOfRat 22 = 22 := by have := eInt 22; exact_mod_cast this
theorem e15 : kOfRat (-15) = -15 := by have := eInt (-15); exact_mod_cast this
theorem eom : kOmega * kOmega = - (kOmega + 1) := by
  change kMul kOmega kOmega = kNeg (kAdd kOmega kOne)
  decide +kernel

theorem max_iff (z) : inMaxOrder z ↔ ∃ a b : ℤ, z.re = a - b / 2 ∧ z.im = b / 2 := by
  constructor
  · rintro ⟨a, b, rfl⟩
    refine ⟨a, b, ?_, ?_⟩ <;> simp only [kAdd, kMul, kOfRat, kOmega] <;> ring
  · rintro ⟨a, b, h1, h2⟩
    refine ⟨a, b, kext ?_ ?_⟩
    · rw [h1]; simp only [kAdd, kMul, kOfRat, kOmega]; ring
    · rw [h2]; simp only [kAdd, kMul, kOfRat, kOmega]; ring

theorem c2_iff (z) : inCond2Order z ↔ ∃ a b : ℤ, z.re = a ∧ z.im = b := by
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, rfl, rfl⟩
  · rintro ⟨a, b, h1, h2⟩; exact ⟨a, b, kext h1 h2⟩

theorem max_mul {x y} (hx : inMaxOrder x) (hy : inMaxOrder y) : inMaxOrder (kMul x y) := by
  rw [max_iff] at *
  obtain ⟨a, b, h1, h2⟩ := hx
  obtain ⟨c, d, h3, h4⟩ := hy
  refine ⟨a * c - b * d, a * d + b * c - b * d, ?_, ?_⟩ <;> simp only [kMul, h1, h2, h3, h4] <;>
    push_cast <;> ring

theorem c2_mul {x y} (hx : inCond2Order x) (hy : inCond2Order y) : inCond2Order (kMul x y) := by
  rw [c2_iff] at *
  obtain ⟨a, b, h1, h2⟩ := hx
  obtain ⟨c, d, h3, h4⟩ := hy
  refine ⟨a * c - 3 * b * d, a * d + b * c, ?_, ?_⟩ <;> simp only [kMul, h1, h2, h3, h4] <;>
    push_cast <;> ring

theorem c2_max {z} (h : inCond2Order z) : inMaxOrder z := by
  rw [c2_iff] at h
  rw [max_iff]
  obtain ⟨a, b, h1, h2⟩ := h
  refine ⟨a + b, 2 * b, ?_, ?_⟩ <;> simp only [h1, h2] <;> push_cast <;> ring

theorem mul_one' (x) : kMul x kOne = x := mul_one x

theorem one_c2 : inCond2Order kOne := ⟨1, 0, by simp [kOne]⟩

theorem norm_mul (x y) : kNorm (kMul x y) = kNorm x * kNorm y := by
  simp only [kNorm, kMul]; ring

theorem max_norm {z : QSqrtNeg3} {a b : ℤ} (h1 : z.re = a - b / 2) (h2 : z.im = b / 2) :
    kNorm z = ((a * a - a * b + b * b : ℤ) : ℚ) := by
  simp only [kNorm, h1, h2]; push_cast; ring

theorem unit_max {u} (h : isOrderUnit inMaxOrder u) :
    u = kOne ∨ u = kNeg kOne ∨ u = kOmega ∨ u = kNeg kOmega ∨
        u = kMul kOmega kOmega ∨ u = kNeg (kMul kOmega kOmega) := by
  obtain ⟨hu, v, hv, huv⟩ := h
  rw [max_iff] at hu hv
  obtain ⟨a, b, h1, h2⟩ := hu
  obtain ⟨c, d, h3, h4⟩ := hv
  have hn := norm_mul u v
  rw [huv, max_norm h1 h2, max_norm h3 h4] at hn
  have h5 : (1 : ℤ) = (a * a - a * b + b * b) * (c * c - c * d + d * d) := by
    have : kNorm kOne = 1 := by decide +kernel
    rw [this] at hn
    exact_mod_cast hn
  have h6 : a * a - a * b + b * b = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h5.symm with h | h
    · exact h
    · nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have b1 : b ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
  have b2 : -1 ≤ b := by nlinarith [sq_nonneg (2 * a - b)]
  have a1 : a ≤ 1 := by nlinarith [sq_nonneg (2 * b - a)]
  have a2 : -1 ≤ a := by nlinarith [sq_nonneg (2 * b - a)]
  have hu : u = ⟨(a:ℚ) - b / 2, (b:ℚ) / 2⟩ := kext h1 h2
  clear h1 h2 hn h5 huv
  subst hu
  interval_cases a <;> interval_cases b <;> first | (exfalso; omega) | decide +kernel

theorem unit_max' {u} (h : u = kOne ∨ u = kNeg kOne ∨ u = kOmega ∨ u = kNeg kOmega ∨
        u = kMul kOmega kOmega ∨ u = kNeg (kMul kOmega kOmega)) : isOrderUnit inMaxOrder u := by
  have key : ∀ (a b c d : ℤ) (u v : QSqrtNeg3), u = ⟨(a:ℚ) - b / 2, (b:ℚ) / 2⟩ →
      v = ⟨(c:ℚ) - d / 2, (d:ℚ) / 2⟩ → kMul u v = kOne → isOrderUnit inMaxOrder u := by
    intro a b c d u v hu hv h
    exact ⟨(max_iff _).2 ⟨a, b, by rw [hu], by rw [hu]⟩, v,
      (max_iff _).2 ⟨c, d, by rw [hv], by rw [hv]⟩, h⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact key 1 0 1 0 _ kOne (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key (-1) 0 (-1) 0 _ (kNeg kOne) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 0 1 (-1) (-1) _ (kMul kOmega kOmega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key 0 (-1) 1 1 _ (kNeg (kMul kOmega kOmega)) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)
  · exact key (-1) (-1) 0 1 _ kOmega (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact key 1 1 0 (-1) _ (kNeg kOmega) (by decide +kernel) (by decide +kernel)
      (by decide +kernel)

theorem not_c2_half {z : QSqrtNeg3} (h : 2 * z.im = 1 ∨ 2 * z.im = -1) : ¬ inCond2Order z := by
  rw [c2_iff]
  rintro ⟨a, b, -, h2⟩
  rw [h2] at h
  have : 2 * b = 1 ∨ 2 * b = -1 := by exact_mod_cast h
  omega

theorem unit_c2 (u) : isOrderUnit inCond2Order u ↔ u = kOne ∨ u = kNeg kOne := by
  constructor
  · rintro ⟨hu, v, hv, huv⟩
    rcases unit_max ⟨c2_max hu, v, c2_max hv, huv⟩ with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    all_goals exact absurd hu (not_c2_half (by rw [h]; decide +kernel))
  · rintro (rfl | rfl)
    · exact ⟨one_c2, kOne, one_c2, by decide +kernel⟩
    · have : inCond2Order (kNeg kOne) := ⟨-1, 0, by decide +kernel⟩
      exact ⟨this, _, this, by decide +kernel⟩

theorem max_split (z) (h : inMaxOrder z) : inCond2Order z ∨ inCond2Order (kSub z kOmega) := by
  rw [max_iff] at h
  obtain ⟨a, b, h1, h2⟩ := h
  rcases Int.even_or_odd' b with ⟨k, rfl | rfl⟩
  · left
    rw [c2_iff]
    refine ⟨a - k, k, ?_, ?_⟩ <;> simp only [h1, h2] <;> push_cast <;> ring
  · right
    rw [c2_iff]
    refine ⟨a - k, k, ?_, ?_⟩ <;> simp only [h1, h2, kSub, kOmega] <;> push_cast <;> ring

theorem omega_act (x y : QSqrtNeg3) (h : onCurve curveMax x y) :
    onCurve curveMax (omegaActCoords x y).1 (omegaActCoords x y).2 ∧
        ecAddRaw curveMax x y (omegaActCoords x y).1 (omegaActCoords x y).2 =
          (kMul (kMul kOmega kOmega) x, kNeg y) := by
  have w := eom
  have w3 : kOmega * kOmega * kOmega = 1 := by linear_combination (kOmega - 1) * w
  simp only [onCurve, curveMax, omegaActCoords, ecAddRaw, ecAddSlope, eAdd, eSub, eMul, eNeg, eDiv,
    e0, e1, e2, e3] at *
  refine ⟨by linear_combination h - x ^ 3 * w3, ?_⟩
  split_ifs with hx
  · have h0 : x = 0 := by
      have h1 : (1 - kOmega) * x = 0 := by linear_combination hx
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exfalso
        have : kOmega = 1 := by linear_combination -h2
        revert this
        change ¬ (kOmega = kOne)
        decide +kernel
      · exact h2
    subst h0
    simp
  · refine Prod.ext ?_ ?_
    · simp only [sub_self, zero_div]
      linear_combination (-x) * w
    · simp

theorem iso1 (x y : QSqrtNeg3) (h : onCurve curveMax x y) (hx : kAdd x kOne ≠ kZero) :
    onCurve curveCond2 (twoIsogCoords x y).1 (twoIsogCoords x y).2 := by
  simp only [onCurve, curveMax, curveCond2, twoIsogCoords, eAdd, eSub, eMul, eNeg, eDiv, eOne,
    eZero, e0, e1, e2, e3, e15, e22] at *
  have h' : y ^ 2 = x ^ 3 + 1 := by linear_combination h
  field_simp
  rw [h']
  ring

theorem iso2 (x y : QSqrtNeg3) (h : onCurve curveCond2 x y) (hx : kSub x (kOfRat 2) ≠ kZero) :
    onCurve curveMax (dualTwoIsogCoords x y).1 (dualTwoIsogCoords x y).2 := by
  simp only [onCurve, curveMax, curveCond2, dualTwoIsogCoords, eAdd, eSub, eMul, eNeg, eDiv, eOne,
    eZero, e0, e1, e2, e3, e4, e6, e8, e15, e22] at *
  have h' : y ^ 2 = x ^ 3 - 15 * x + 22 := by linear_combination h
  field_simp
  rw [h']
  ring

theorem iso3 (x y : QSqrtNeg3) (h : onCurve curveMax x y) (hx : kAdd x kOne ≠ kZero)
    (hy : y ≠ kZero) :
    dualTwoIsogCoords (twoIsogCoords x y).1 (twoIsogCoords x y).2 = ecAddRaw curveMax x y x y := by
  simp only [onCurve, curveMax, twoIsogCoords, dualTwoIsogCoords, ecAddRaw, ecAddSlope, if_true,
    eAdd, eSub, eMul, eNeg, eDiv, eOne, eZero, e0, e1, e2, e3, e4, e6, e8] at *
  have h' : y ^ 2 = (x + 1) * (x ^ 2 - x + 1) := by linear_combination h
  have hq : x ^ 2 - x + 1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at h'
    exact hy (pow_eq_zero_iff (two_ne_zero) |>.1 h')
  have hU : x + 3 / (x + 1) - 2 = (x ^ 2 - x + 1) / (x + 1) := by field_simp; ring
  rw [hU]
  have e : (3 * (x * x) + 0) / (2 * y) = 3 * x ^ 2 * y / (2 * ((x + 1) * (x ^ 2 - x + 1))) := by
    rw [← h']; field_simp; ring
  have e' : (3 * x ^ 2 * y / (2 * ((x + 1) * (x ^ 2 - x + 1)))) *
      (3 * x ^ 2 * y / (2 * ((x + 1) * (x ^ 2 - x + 1)))) =
      9 * x ^ 4 / (4 * ((x + 1) * (x ^ 2 - x + 1))) := by
    rw [div_mul_div_comm, div_eq_div_iff (by simp [hx, hq]) (by simp [hx, hq])]
    linear_combination (36 * x ^ 4 * ((x + 1) * (x ^ 2 - x + 1))) * h'
  simp only [e, e']
  clear e e' hU h' h
  generalize hqd : x ^ 2 - x + 1 = q at *
  refine Prod.ext ?_ ?_
  · simp only
    field_simp
    rw [← hqd]
    ring
  · simp only
    field_simp
    rw [← hqd]
    ring

theorem form_bd {D : ℤ} (f : ReducedForm D) (hD : -28 ≤ D) :
    f.a ≤ 3 ∧ f.c ≤ 9 := by
  obtain ⟨a, b, c, ha, hd, hp, hl, hh, hac, ht⟩ := f
  simp only
  have h1 : b * b ≤ a * a := by nlinarith
  have h2 : a * a ≤ a * c := by nlinarith
  have h3 : a ≤ 3 := by nlinarith
  refine ⟨h3, ?_⟩
  have h4 : c ≤ a * c := by nlinarith
  nlinarith

end MO321926

open OMA.S_mo_321926 MO321926 in
theorem OMA.solution : type_of% @OMA.S_mo_321926.main := by
  refine ⟨⟨⟨by decide +kernel, by decide +kernel, mul_inv'⟩, ?_, ?_,
    ⟨fun z => c2_max, not_c2_half (by decide +kernel), max_split⟩,
    fun u => ⟨unit_max, unit_max'⟩, unit_c2⟩,
    ⟨by decide +kernel, omega_act, by unfold onCurve; decide +kernel,
      by unfold onCurve; decide +kernel, iso1, iso2, iso3⟩, ?_⟩
  · exact fun α => ⟨fun h => mul_one' α ▸ h _ (c2_max one_c2), fun h z hz => max_mul h hz⟩
  · exact fun α => ⟨fun h => mul_one' α ▸ h _ one_c2, fun h z hz => c2_mul h hz⟩
  · refine ⟨⟨⟨⟨1, 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩, ?_⟩,
      ⟨⟨⟨1, 0, 3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩, ?_⟩,
      ⟨⟨⟨1, 1, 7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩, ?_⟩,
      ⟨⟨⟨1, 0, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩, ?_⟩,
      ⟨⟨⟨1, 0, 4, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩, ?_⟩,
      ⟨⟨⟨1, 1, 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩, ?_⟩,
      ⟨⟨⟨1, 0, 7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩, ?_⟩⟩
    all_goals first
      | decide
      | (intro f
         obtain ⟨h1, h2⟩ := form_bd f (by norm_num)
         obtain ⟨a, b, c, ha, hd, hp, hl, hh, hac, ht⟩ := f
         simp only at h1 h2 ⊢
         interval_cases a <;> interval_cases b <;> interval_cases c <;>
           first
             | (exfalso; omega)
             | (exfalso; revert hp; decide)
             | decide)
