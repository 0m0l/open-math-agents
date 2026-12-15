import OMAReductions.R_oeis_a328078_R1

namespace OMA.Proof_oeis_a328078_R1_H1

open Finset OMA.S_oeis_a328078

private def drawingGrid (s : ℕ) (g : Grid) : Set (ℝ × ℝ) :=
  {p | ∃ x y : ℕ,
    (g.vertical x y = true ∧ (s : ℝ) * p.1 = x ∧
      (y : ℝ) ≤ (s : ℝ) * p.2 ∧ (s : ℝ) * p.2 ≤ (y : ℝ) + 1) ∨
    (g.horizontal x y = true ∧ (s : ℝ) * p.2 = y ∧
      (x : ℝ) ≤ (s : ℝ) * p.1 ∧ (s : ℝ) * p.1 ≤ (x : ℝ) + 1)}

private lemma drawing_eq (n : ℕ) :
    drawing n = drawingGrid (side n) (passes (side n) n) := rfl

private lemma nat_div2_le_real (a : ℕ) : ((a / 2 : ℕ) : ℝ) ≤ (a : ℝ) / 2 := by
  have h1 : 2 * (a / 2) ≤ a := Nat.mul_div_le a 2
  have h2 : ((2 * (a / 2) : ℕ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_mul, Nat.cast_ofNat] at h2
  linarith

private lemma real_le_nat_div2_add (a : ℕ) : (a : ℝ) / 2 ≤ ((a / 2 : ℕ) : ℝ) + 1 / 2 := by
  have h1 : a ≤ 2 * (a / 2) + 1 := by omega
  have h2 : (a : ℝ) ≤ ((2 * (a / 2) + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h2
  linarith

private lemma penDown_congr {w w' : ℕ → Bool} {j : ℕ}
    (h : ∀ t, 1 ≤ t → t ≤ j → w t = w' t) : penDown w j = penDown w' j := by
  simp only [penDown]
  have hfilt : (Finset.Icc 1 j).filter (fun t => w t = true) =
      (Finset.Icc 1 j).filter (fun t => w' t = true) := by
    apply Finset.filter_congr
    intro t ht
    rw [Finset.mem_Icc] at ht
    simp [h t ht.1 ht.2]
  rw [hfilt]

private lemma penDown_double {w w' : ℕ → Bool} (he : ∀ u, w (2 * u) = w' u)
    (ho : ∀ u, w (2 * u + 1) = false) (y : ℕ) : penDown w y = penDown w' (y / 2) := by
  simp only [penDown]
  have hset : (Finset.Icc 1 y).filter (fun t => w t = true) =
      ((Finset.Icc 1 (y / 2)).filter (fun u => w' u = true)).image (fun u => 2 * u) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨ht1, hty⟩, hwt⟩
      rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
      · refine ⟨u, ⟨⟨by omega, by omega⟩, ?_⟩, rfl⟩
        simpa [he u] using hwt
      · simp [ho u] at hwt
    · rintro ⟨u, ⟨⟨hu1, huy⟩, hwu⟩, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by simpa [he u] using hwu⟩
  rw [hset, Finset.card_image_of_injective _ (fun a b h => by omega)]

private lemma passes_succ_vertical (s k x y : ℕ) :
    (passes s (k + 1)).vertical x y =
      if k % 2 = 0 then
        ((passes s k).vertical x y ||
          (decide (0 < x ∧ x < s ∧ x % (2 * (s / 2 ^ (k / 2 + 1))) = s / 2 ^ (k / 2 + 1)) &&
            decide (y < s) && penDown (fun j => (passes s k).horizontal x j) y))
      else (passes s k).vertical x y := by
  simp only [passes, weave]
  split_ifs <;> simp_all

private lemma passes_succ_horizontal (s k x y : ℕ) :
    (passes s (k + 1)).horizontal x y =
      if k % 2 = 0 then (passes s k).horizontal x y
      else
        ((passes s k).horizontal x y ||
          (decide (0 < y ∧ y < s ∧ y % (2 * (s / 2 ^ (k / 2 + 1))) = s / 2 ^ (k / 2 + 1)) &&
            decide (x < s) && penDown (fun i => (passes s k).vertical i y) x)) := by
  simp only [passes, weave]
  split_ifs <;> simp_all

private lemma vertical_bound (s k x y : ℕ) (h : (passes s k).vertical x y = true) :
    x ≤ s ∧ y < s := by
  induction k generalizing x y with
  | zero =>
    simp only [passes, boundary, decide_eq_true_eq] at h
    omega
  | succ k ih =>
    rw [passes_succ_vertical] at h
    split_ifs at h with hk
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨⟨_, _, _⟩, _⟩, _⟩
      · exact ih _ _ h
      · exact ⟨by omega, by omega⟩
    · exact ih _ _ h

private lemma horizontal_bound (s k x y : ℕ) (h : (passes s k).horizontal x y = true) :
    x < s ∧ y ≤ s := by
  induction k generalizing x y with
  | zero =>
    simp only [passes, boundary, decide_eq_true_eq] at h
    omega
  | succ k ih =>
    rw [passes_succ_horizontal] at h
    split_ifs at h with hk
    · exact ih _ _ h
    · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨⟨⟨_, _, _⟩, _⟩, _⟩
      · exact ih _ _ h
      · exact ⟨by omega, by omega⟩

private lemma top_boundary (s k x : ℕ) (hx : x < s) :
    (passes s k).horizontal x s = true := by
  induction k with
  | zero => simp [passes, boundary, hx]
  | succ k ih =>
    rw [passes_succ_horizontal]
    split_ifs
    · exact ih
    · simp [ih]

private lemma pow2_div_pos (e m : ℕ) (h : e ≤ m) : 0 < 2 ^ m / 2 ^ e :=
  Nat.div_pos (Nat.pow_le_pow_right (by omega) h) (by positivity)

private lemma two_mul_pow2_div (e m : ℕ) (h : e ≤ m) :
    2 * 2 ^ m / 2 ^ e = 2 * (2 ^ m / 2 ^ e) :=
  Nat.mul_div_assoc 2 (Nat.pow_dvd_pow 2 h)

private lemma two_mul_pow2_div_succ (e m : ℕ) :
    2 * 2 ^ m / 2 ^ (e + 1) = 2 ^ m / 2 ^ e := by
  rw [pow_succ', Nat.mul_div_mul_left _ _ (by omega)]

private lemma pow2_mod_two_mul_div (e m : ℕ) (he : 1 ≤ e) (hm : e ≤ m) :
    2 ^ m % (2 * (2 ^ m / 2 ^ e)) = 0 := by
  apply Nat.mod_eq_zero_of_dvd
  have h1 : 2 ^ m = 2 ^ e * 2 ^ (m - e) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have h2 : 2 ^ m / 2 ^ e = 2 ^ (m - e) := by
    rw [h1, Nat.mul_div_cancel_left _ (by positivity)]
  have h3 : 2 ^ e = 2 * 2 ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
  rw [h2]
  refine ⟨2 ^ (e - 1), ?_⟩
  rw [h1, h3]
  ring

private lemma stepA (m : ℕ) : ∀ k, (k + 1) / 2 ≤ m →
    (∀ x y, (passes (2 * 2 ^ m) k).vertical (2 * x) y = (passes (2 ^ m) k).vertical x (y / 2)) ∧
    (∀ x y, (passes (2 * 2 ^ m) k).vertical (2 * x + 1) y = false) ∧
    (∀ x y, (passes (2 * 2 ^ m) k).horizontal x (2 * y) = (passes (2 ^ m) k).horizontal (x / 2) y) ∧
    (∀ x y, (passes (2 * 2 ^ m) k).horizontal x (2 * y + 1) = false) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
    · simp only [passes, boundary]; rw [decide_eq_decide]; omega
    · simp only [passes, boundary, decide_eq_false_iff_not]; omega
    · simp only [passes, boundary]; rw [decide_eq_decide]; omega
    · simp only [passes, boundary, decide_eq_false_iff_not]; omega
  | succ i ih =>
    intro hi
    obtain ⟨hV, hVo, hH, hHo⟩ := ih (by omega)
    have hpow : i / 2 + 1 ≤ m := by omega
    have hd1_pos : 0 < 2 ^ m / 2 ^ (i / 2 + 1) := pow2_div_pos (i / 2 + 1) m hpow
    have hd2 : 2 * 2 ^ m / 2 ^ (i / 2 + 1) = 2 * (2 ^ m / 2 ^ (i / 2 + 1)) :=
      two_mul_pow2_div (i / 2 + 1) m hpow
    rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
    · refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
      · rw [passes_succ_vertical, passes_succ_vertical, if_pos hpar, if_pos hpar, hd2, hV]
        congr 1
        have hpen : penDown (fun j => (passes (2 * 2 ^ m) i).horizontal (2 * x) j) y =
            penDown (fun j => (passes (2 ^ m) i).horizontal x j) (y / 2) := by
          apply penDown_double
          · intro u
            rw [hH]
            simp
          · intro u
            exact hHo (2 * x) u
        rw [hpen]
        congr 1
        have hint : decide (0 < 2 * x ∧ 2 * x < 2 * 2 ^ m ∧
            2 * x % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) = 2 * (2 ^ m / 2 ^ (i / 2 + 1))) =
            decide (0 < x ∧ x < 2 ^ m ∧
              x % (2 * (2 ^ m / 2 ^ (i / 2 + 1))) = 2 ^ m / 2 ^ (i / 2 + 1)) := by
          rw [decide_eq_decide]
          have hm : 2 * x % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) =
              2 * (x % (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) := by
            rw [Nat.mul_mod_mul_left]
          rw [hm]
          omega
        have hlt : decide (y < 2 * 2 ^ m) = decide (y / 2 < 2 ^ m) := by
          rw [decide_eq_decide]
          omega
        rw [hint, hlt]
      · rw [passes_succ_vertical, if_pos hpar, hd2, hVo]
        have hf : decide (0 < 2 * x + 1 ∧ 2 * x + 1 < 2 * 2 ^ m ∧
            (2 * x + 1) % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) = 2 * (2 ^ m / 2 ^ (i / 2 + 1))) = false := by
          rw [decide_eq_false_iff_not]
          intro ⟨_, _, hmod⟩
          have hdvd : 2 ∣ 2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1))) := ⟨_, rfl⟩
          have hm2 := Nat.mod_mod_of_dvd (2 * x + 1) hdvd
          rw [hmod] at hm2
          omega
        rw [hf]; simp
      · rw [passes_succ_horizontal, passes_succ_horizontal, if_pos hpar, if_pos hpar, hH]
      · rw [passes_succ_horizontal, if_pos hpar, hHo]
    · refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
      · rw [passes_succ_vertical, passes_succ_vertical, if_neg (by omega), if_neg (by omega), hV]
      · rw [passes_succ_vertical, if_neg (by omega), hVo]
      · rw [passes_succ_horizontal, passes_succ_horizontal, if_neg (by omega), if_neg (by omega), hd2, hH]
        congr 1
        have hpen : penDown (fun j => (passes (2 * 2 ^ m) i).vertical j (2 * y)) x =
            penDown (fun j => (passes (2 ^ m) i).vertical j y) (x / 2) := by
          apply penDown_double
          · intro u
            rw [hV]
            simp
          · intro u
            exact hVo u (2 * y)
        rw [hpen]
        congr 1
        have hint : decide (0 < 2 * y ∧ 2 * y < 2 * 2 ^ m ∧
            2 * y % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) = 2 * (2 ^ m / 2 ^ (i / 2 + 1))) =
            decide (0 < y ∧ y < 2 ^ m ∧
              y % (2 * (2 ^ m / 2 ^ (i / 2 + 1))) = 2 ^ m / 2 ^ (i / 2 + 1)) := by
          rw [decide_eq_decide]
          have hm : 2 * y % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) =
              2 * (y % (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) := by
            rw [Nat.mul_mod_mul_left]
          rw [hm]
          omega
        have hlt : decide (x < 2 * 2 ^ m) = decide (x / 2 < 2 ^ m) := by
          rw [decide_eq_decide]
          omega
        rw [hint, hlt]
      · rw [passes_succ_horizontal, if_neg (by omega), hd2, hHo]
        have hf : decide (0 < 2 * y + 1 ∧ 2 * y + 1 < 2 * 2 ^ m ∧
            (2 * y + 1) % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) = 2 * (2 ^ m / 2 ^ (i / 2 + 1))) = false := by
          rw [decide_eq_false_iff_not]
          intro ⟨_, _, hmod⟩
          have hdvd : 2 ∣ 2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1))) := ⟨_, rfl⟩
          have hm2 := Nat.mod_mod_of_dvd (2 * y + 1) hdvd
          rw [hmod] at hm2
          omega
        rw [hf]; simp

private lemma stepB (m : ℕ) : ∀ k, (k + 1) / 2 ≤ m →
    (∀ x y, x ≤ 2 ^ m →
      (passes (2 * 2 ^ m) (k + 1)).vertical x y = (passes (2 ^ m) k).horizontal (y / 2) x) ∧
    (∀ x y, x < 2 ^ m →
      (passes (2 * 2 ^ m) (k + 1)).horizontal x y =
        (decide (y % 2 = 0) && (passes (2 ^ m) k).vertical (y / 2) x)) := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · intro x y hx
      rw [passes_succ_vertical, if_pos rfl]
      have hd : 2 * 2 ^ m / 2 ^ (0 / 2 + 1) = 2 ^ m := by simp
      rw [hd]
      have hpen : ∀ y0, y0 < 2 * 2 ^ m →
          penDown (fun j => (passes (2 * 2 ^ m) 0).horizontal x j) y0 = true := by
        intro y0 hy0
        simp only [penDown, decide_eq_true_eq]
        have hemp : (Finset.Icc 1 y0).filter
            (fun t => (passes (2 * 2 ^ m) 0).horizontal x t = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro t ht
          rw [Finset.mem_Icc] at ht
          simp only [passes, boundary, decide_eq_true_eq]
          omega
        simp [hemp]
      by_cases hy : y < 2 * 2 ^ m
      · rw [hpen y hy]
        simp only [passes, boundary]
        have hmod : x % (2 * 2 ^ m) = x := Nat.mod_eq_of_lt (by omega)
        rcases eq_or_lt_of_le hx with rfl | hxlt
        · have hspos : 0 < 2 ^ m := by positivity
          have hcond : 0 < 2 ^ m ∧ 2 ^ m < 2 * 2 ^ m ∧ (2 ^ m) % (2 * 2 ^ m) = 2 ^ m :=
            ⟨hspos, by omega, hmod⟩
          simp [hcond, hy, show y / 2 < 2 ^ m by omega]
        · have hcond : ¬ (0 < x ∧ x < 2 * 2 ^ m ∧ x % (2 * 2 ^ m) = 2 ^ m) := by
            rw [hmod]; omega
          simp only [decide_eq_false hcond, Bool.false_and, Bool.or_false]
          rw [decide_eq_decide]
          omega
      · simp only [decide_eq_false hy, Bool.and_false, Bool.false_and, Bool.or_false,
          passes, boundary]
        rw [decide_eq_decide]
        omega
    · intro x y hx
      rw [passes_succ_horizontal, if_pos rfl]
      simp only [passes, boundary]
      rcases Nat.mod_two_eq_zero_or_one y with hy | hy
      · have hx2 : x < 2 * 2 ^ m := by omega
        simp [hy, hx, hx2]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      · simp [hy]
        omega
  | succ i ih =>
    intro hi
    obtain ⟨hV, hH⟩ := ih (by omega)
    rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
    · have hpar1 : (i + 1) % 2 ≠ 0 := by omega
      have hpow : i / 2 + 1 ≤ m := by omega
      have hd1_pos : 0 < 2 ^ m / 2 ^ (i / 2 + 1) := pow2_div_pos (i / 2 + 1) m hpow
      have hdiv_eq : 2 * 2 ^ m / 2 ^ ((i + 1) / 2 + 1) = 2 * (2 ^ m / 2 ^ (i / 2 + 1)) := by
        rw [show (i + 1) / 2 = i / 2 by omega]
        exact two_mul_pow2_div (i / 2 + 1) m hpow
      constructor
      · intro x y hx
        rw [passes_succ_vertical, passes_succ_horizontal, if_neg hpar1, if_pos hpar]
        exact hV x y hx
      · intro x y hx
        rw [passes_succ_horizontal, passes_succ_vertical, if_neg hpar1, if_pos hpar, hdiv_eq]
        rcases Nat.mod_two_eq_zero_or_one y with hy | hy
        · obtain ⟨y0, rfl⟩ : ∃ y0, y = 2 * y0 := ⟨y / 2, by omega⟩
          have hdiv2 : (2 * y0) / 2 = y0 := by omega
          have hmod2 : (2 * y0) % 2 = 0 := by omega
          have h0true : decide (0 = 0) = true := rfl
          rw [hH x (2 * y0) hx, hmod2, hdiv2, h0true, Bool.true_and, Bool.true_and]
          congr 1
          have hpen : penDown (fun t => (passes (2 * 2 ^ m) (i + 1)).vertical t (2 * y0)) x =
              penDown (fun t => (passes (2 ^ m) i).horizontal y0 t) x := by
            apply penDown_congr
            intro t _ htx
            rw [hV t (2 * y0) (by omega), hdiv2]
          rw [hpen]
          congr 1
          have hint : decide (0 < 2 * y0 ∧ 2 * y0 < 2 * 2 ^ m ∧
              2 * y0 % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) = 2 * (2 ^ m / 2 ^ (i / 2 + 1))) =
              decide (0 < y0 ∧ y0 < 2 ^ m ∧
                y0 % (2 * (2 ^ m / 2 ^ (i / 2 + 1))) = 2 ^ m / 2 ^ (i / 2 + 1)) := by
            rw [decide_eq_decide]
            have hm : 2 * y0 % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) =
                2 * (y0 % (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) := by
              rw [Nat.mul_mod_mul_left]
            rw [hm]
            omega
          have hlt : decide (x < 2 * 2 ^ m) = decide (x < 2 ^ m) := by
            rw [decide_eq_decide]
            omega
          rw [hint, hlt]
        · have hy2 : ¬ (y % 2 = 0) := by omega
          rw [hH x y hx]
          have hf : decide (0 < y ∧ y < 2 * 2 ^ m ∧
              y % (2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1)))) = 2 * (2 ^ m / 2 ^ (i / 2 + 1))) = false := by
            rw [decide_eq_false_iff_not]
            intro ⟨_, _, hmod⟩
            have hdvd : 2 ∣ 2 * (2 * (2 ^ m / 2 ^ (i / 2 + 1))) := ⟨_, rfl⟩
            have hm2 := Nat.mod_mod_of_dvd y hdvd
            rw [hmod] at hm2
            omega
          rw [hf]; simp [hy2]
    · have hpar1 : (i + 1) % 2 = 0 := by omega
      have hdiv_eq : 2 * 2 ^ m / 2 ^ ((i + 1) / 2 + 1) = 2 ^ m / 2 ^ (i / 2 + 1) := by
        rw [show (i + 1) / 2 = i / 2 + 1 by omega]
        exact two_mul_pow2_div_succ (i / 2 + 1) m
      constructor
      · intro x y hx
        rw [passes_succ_vertical, passes_succ_horizontal, if_pos hpar1, if_neg (by omega), hdiv_eq]
        rcases eq_or_lt_of_le hx with rfl | hxlt
        · have hmod0 : 2 ^ m % (2 * (2 ^ m / 2 ^ (i / 2 + 1))) = 0 :=
            pow2_mod_two_mul_div (i / 2 + 1) m (by omega) (by omega)
          have hdpos : 0 < 2 ^ m / 2 ^ (i / 2 + 1) :=
            pow2_div_pos (i / 2 + 1) m (by omega)
          have hf1 : ¬ (0 < 2 ^ m ∧ 2 ^ m < 2 * 2 ^ m ∧
              2 ^ m % (2 * (2 ^ m / 2 ^ (i / 2 + 1))) = 2 ^ m / 2 ^ (i / 2 + 1)) := by
            rw [hmod0]; omega
          have hf2 : ¬ (0 < 2 ^ m ∧ 2 ^ m < 2 ^ m ∧
              2 ^ m % (2 * (2 ^ m / 2 ^ (i / 2 + 1))) = 2 ^ m / 2 ^ (i / 2 + 1)) := by omega
          simp only [decide_eq_false hf1, decide_eq_false hf2, Bool.false_and, Bool.or_false]
          exact hV (2 ^ m) y (le_refl _)
        · rw [hV x y (by omega)]
          congr 1
          have hpen : penDown (fun j => (passes (2 * 2 ^ m) (i + 1)).horizontal x j) y =
              penDown (fun u => (passes (2 ^ m) i).vertical u x) (y / 2) := by
            apply penDown_double
            · intro u
              rw [hH x (2 * u) hxlt]
              simp
            · intro u
              rw [hH x (2 * u + 1) hxlt]
              simp
          have hint : decide (0 < x ∧ x < 2 * 2 ^ m ∧
              x % (2 * (2 ^ m / 2 ^ (i / 2 + 1))) = 2 ^ m / 2 ^ (i / 2 + 1)) =
              decide (0 < x ∧ x < 2 ^ m ∧
                x % (2 * (2 ^ m / 2 ^ (i / 2 + 1))) = 2 ^ m / 2 ^ (i / 2 + 1)) := by
            rw [decide_eq_decide]
            omega
          have hlt : decide (y < 2 * 2 ^ m) = decide (y / 2 < 2 ^ m) := by
            rw [decide_eq_decide]
            omega
          rw [hpen, hint, hlt]
      · intro x y hx
        rw [passes_succ_horizontal, passes_succ_vertical, if_pos hpar1, if_neg (by omega)]
        exact hH x y hx

private lemma drawingGrid_double (m k : ℕ) (hk : (k + 1) / 2 ≤ m) :
    drawingGrid (2 * 2 ^ m) (passes (2 * 2 ^ m) k) = drawingGrid (2 ^ m) (passes (2 ^ m) k) := by
  obtain ⟨hV, hVo, hH, hHo⟩ := stepA m k hk
  ext p
  constructor
  · rintro ⟨X, Y, ⟨hve, hx, hy1, hy2⟩ | ⟨hhe, hy, hx1, hx2⟩⟩
    · rcases Nat.even_or_odd' X with ⟨x, rfl | rfl⟩
      · rw [hV] at hve
        refine ⟨x, Y / 2, Or.inl ⟨hve, ?_, ?_, ?_⟩⟩
        · push_cast at hx ⊢; linarith
        · have hle := nat_div2_le_real Y
          push_cast at hy1 ⊢; linarith
        · have hge := real_le_nat_div2_add Y
          push_cast at hy2 ⊢; linarith
      · rw [hVo] at hve; simp at hve
    · rcases Nat.even_or_odd' Y with ⟨y, rfl | rfl⟩
      · rw [hH] at hhe
        refine ⟨X / 2, y, Or.inr ⟨hhe, ?_, ?_, ?_⟩⟩
        · push_cast at hy ⊢; linarith
        · have hle := nat_div2_le_real X
          push_cast at hx1 ⊢; linarith
        · have hge := real_le_nat_div2_add X
          push_cast at hx2 ⊢; linarith
      · rw [hHo] at hhe; simp at hhe
  · rintro ⟨x, y, ⟨hve, hx, hy1, hy2⟩ | ⟨hhe, hy, hx1, hx2⟩⟩
    · by_cases hmid : (2 * 2 ^ m : ℝ) * p.2 ≤ (2 * y : ℝ) + 1
      · refine ⟨2 * x, 2 * y, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [hV, show (2 * y) / 2 = y by omega]; exact hve
        · push_cast at hx ⊢; linarith
        · push_cast at hy1 ⊢; linarith
        · push_cast at hmid ⊢; linarith
      · refine ⟨2 * x, 2 * y + 1, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [hV, show (2 * y + 1) / 2 = y by omega]; exact hve
        · push_cast at hx ⊢; linarith
        · push_cast at hmid ⊢; linarith
        · push_cast at hy2 ⊢; linarith
    · by_cases hmid : (2 * 2 ^ m : ℝ) * p.1 ≤ (2 * x : ℝ) + 1
      · refine ⟨2 * x, 2 * y, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [hH, show (2 * x) / 2 = x by omega]; exact hhe
        · push_cast at hy ⊢; linarith
        · push_cast at hx1 ⊢; linarith
        · push_cast at hmid ⊢; linarith
      · refine ⟨2 * x + 1, 2 * y, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
        · rw [hH, show (2 * x + 1) / 2 = x by omega]; exact hhe
        · push_cast at hy ⊢; linarith
        · push_cast at hmid ⊢; linarith
        · push_cast at hx2 ⊢; linarith

private lemma left_half (m k : ℕ) (hk : (k + 1) / 2 ≤ m) :
    drawingGrid (2 * 2 ^ m) (passes (2 * 2 ^ m) (k + 1)) ∩ {p | p.1 ≤ 1 / 2} =
      (fun p : ℝ × ℝ => (p.2 / 2, p.1)) '' drawingGrid (2 ^ m) (passes (2 ^ m) k) := by
  obtain ⟨hV, hH⟩ := stepB m k hk
  have hs_nat : 0 < 2 ^ m := by positivity
  have hs : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hs_nat
  have hm_cast : ((2 * 2 ^ m : ℕ) : ℝ) = 2 * ((2 ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
  ext p
  constructor
  · rintro ⟨⟨x, y, ⟨hve, hx, hy1, hy2⟩ | ⟨hhe, hy, hx1, hx2⟩⟩, hp⟩
    · have hp_le : p.1 ≤ 1 / 2 := hp
      have hxs : x ≤ 2 ^ m := by
        rw [hm_cast] at hx
        have hxr : (x : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by nlinarith
        exact_mod_cast hxr
      rw [hV x y hxs] at hve
      refine ⟨(p.2, 2 * p.1), ⟨y / 2, x, Or.inr ⟨hve, ?_, ?_, ?_⟩⟩, ?_⟩
      · rw [hm_cast] at hx; dsimp; linarith
      · have hle := nat_div2_le_real y
        rw [hm_cast] at hy1; dsimp; linarith
      · have hge := real_le_nat_div2_add y
        rw [hm_cast] at hy2; dsimp; linarith
      · ext <;> simp
    · have hp_le : p.1 ≤ 1 / 2 := hp
      have hxs : x ≤ 2 ^ m := by
        rw [hm_cast] at hx1
        have hxr : (x : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by nlinarith
        exact_mod_cast hxr
      rcases eq_or_lt_of_le hxs with rfl | hxlt
      · have hys : y ≤ 2 * 2 ^ m := (horizontal_bound _ _ _ _ hhe).2
        have hp1 : p.1 = 1 / 2 := by
          rw [hm_cast] at hx1; nlinarith
        let x' := min (y / 2) (2 ^ m - 1)
        have hx'lt : x' < 2 ^ m := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hs_nat zero_lt_one)
        refine ⟨(p.2, 1), ⟨x', 2 ^ m, Or.inr ⟨top_boundary (2 ^ m) k x' hx'lt, ?_, ?_, ?_⟩⟩, ?_⟩
        · simp
        · have hydiv : ((x' : ℕ) : ℝ) ≤ (y : ℝ) / 2 := by
            dsimp [x']
            rcases le_total (y / 2) (2 ^ m - 1) with hmin | hmin
            · rw [min_eq_left hmin]
              exact nat_div2_le_real y
            · rw [min_eq_right hmin]
              have hle2 : 2 * (2 ^ m - 1) ≤ y := by omega
              have hle2r : ((2 * (2 ^ m - 1) : ℕ) : ℝ) ≤ (y : ℝ) := by exact_mod_cast hle2
              rw [Nat.cast_mul, Nat.cast_ofNat] at hle2r
              linarith
          rw [hm_cast] at hy; dsimp; linarith
        · have hydiv2 : (y : ℝ) / 2 ≤ ((x' : ℕ) : ℝ) + 1 := by
            dsimp [x']
            rcases le_total (y / 2) (2 ^ m - 1) with hmin | hmin
            · rw [min_eq_left hmin]
              have := real_le_nat_div2_add y; linarith
            · rw [min_eq_right hmin]
              have hyr : (y : ℝ) ≤ ((2 * 2 ^ m : ℕ) : ℝ) := by exact_mod_cast hys
              rw [hm_cast] at hyr
              have hsr : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = ((2 ^ m : ℕ) : ℝ) := by
                exact_mod_cast Nat.sub_add_cancel hs_nat
              linarith
          rw [hm_cast] at hy; dsimp; linarith
        · ext <;> simp [hp1]
      · rw [hH x y hxlt] at hhe
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hhe
        rcases hhe with ⟨hmod, hv⟩
        refine ⟨(p.2, 2 * p.1), ⟨y / 2, x, Or.inl ⟨hv, ?_, ?_, ?_⟩⟩, ?_⟩
        · have hy2 : ((y / 2 : ℕ) : ℝ) = (y : ℝ) / 2 := by
            obtain ⟨y0, rfl⟩ : ∃ y0, y = 2 * y0 := ⟨y / 2, by omega⟩
            push_cast; simp
          push_cast at hy ⊢; linarith
        · push_cast at hx1 ⊢; linarith
        · push_cast at hx2 ⊢; linarith
        · ext <;> simp
  · rintro ⟨p', ⟨x, y, ⟨hve, hx, hy1, hy2⟩ | ⟨hhe, hy, hx1, hx2⟩⟩, rfl⟩
    · have hbd := vertical_bound (2 ^ m) k x y hve
      have hp1 : p'.2 / 2 ≤ 1 / 2 := by
        have hyr : ((y : ℝ) + 1) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hbd.2
        nlinarith
      refine ⟨⟨y, 2 * x, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩, hp1⟩
      · rw [hH y (2 * x) hbd.2]
        simp [hve]
      · push_cast at hx ⊢; linarith
      · push_cast at hy1 ⊢; linarith
      · push_cast at hy2 ⊢; linarith
    · have hbd := horizontal_bound (2 ^ m) k x y hhe
      have hp1 : p'.2 / 2 ≤ 1 / 2 := by
        have hyr : (y : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hbd.2
        nlinarith
      by_cases hmid : (2 * 2 ^ m : ℝ) * p'.1 ≤ (2 * x : ℝ) + 1
      · refine ⟨⟨y, 2 * x, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩, hp1⟩
        · rw [hV y (2 * x) hbd.2, show (2 * x) / 2 = x by omega]; exact hhe
        · push_cast at hy ⊢; linarith
        · push_cast at hx1 ⊢; linarith
        · push_cast at hmid ⊢; linarith
      · refine ⟨⟨y, 2 * x + 1, Or.inl ⟨?_, ?_, ?_, ?_⟩⟩, hp1⟩
        · rw [hV y (2 * x + 1) hbd.2, show (2 * x + 1) / 2 = x by omega]; exact hhe
        · push_cast at hy ⊢; linarith
        · push_cast at hmid ⊢; linarith
        · push_cast at hx2 ⊢; linarith

private lemma side_succ_cases (n : ℕ) :
    side (n + 1) = 2 * side n ∨ (side (n + 1) = side n ∧ n % 2 = 1) := by
  simp only [side]
  rcases Nat.even_or_odd' n with ⟨r, rfl | rfl⟩
  · left
    rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega]
    ring
  · right
    refine ⟨?_, by omega⟩
    rw [show (2 * r + 1 + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega]

theorem H1_proof : OMA.R_oeis_a328078_R1.H1 := by
  intro n
  have key : drawing (n + 1) =
      drawingGrid (2 * 2 ^ ((n + 1) / 2)) (passes (2 * 2 ^ ((n + 1) / 2)) (n + 1)) := by
    rcases side_succ_cases n with h | ⟨h, hodd⟩
    · rw [drawing_eq, h]
      rfl
    · rw [drawing_eq, h]
      exact (drawingGrid_double ((n + 1) / 2) (n + 1) (by omega)).symm
  rw [key, left_half ((n + 1) / 2) n le_rfl]
  rfl

end OMA.Proof_oeis_a328078_R1_H1

theorem OMA.solution : OMA.R_oeis_a328078_R1.H1 :=
  OMA.Proof_oeis_a328078_R1_H1.H1_proof
