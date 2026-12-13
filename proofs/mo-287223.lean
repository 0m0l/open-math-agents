import OMAStatements.S_mo_287223

open OMA.S_mo_287223

namespace OMA.P_mo_287223

lemma arm_dist_bounds {R h : ℝ} {i j : ℤ} {axis forward : Bool}
    (hh : 0 < h) (hint : S_mo_287223.interior R h i j) :
    0 < (arm R h i j axis forward).dist ∧ (arm R h i j axis forward).dist ≤ h := by
  set s : ℤ := if forward then 1 else -1
  set k : ℤ := if axis then i + s else i
  set l : ℤ := if axis then j else j + s
  set parallel : ℝ := if axis then (i : ℝ) * h else (j : ℝ) * h
  set ortho : ℝ := if axis then (j : ℝ) * h else (i : ℝ) * h
  by_cases hkl : S_mo_287223.interior R h k l
  · have hdist : (arm R h i j axis forward).dist = h := by
      unfold arm; dsimp only; rw [if_pos hkl]
    rw [hdist]
    exact ⟨hh, le_rfl⟩
  · have hdist : (arm R h i j axis forward).dist = Real.sqrt (R ^ 2 - ortho ^ 2) - (s : ℝ) * parallel := by
      unfold arm; dsimp only; rw [if_neg hkl]
    rw [hdist]
    have hs_eq : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
      cases forward <;> simp [s]
    have hpar_ortho : parallel ^ 2 + ortho ^ 2 < R ^ 2 := by
      unfold S_mo_287223.interior at hint
      cases axis <;> simp only [parallel, ortho, ↓reduceIte, Bool.false_eq_true] <;> linarith
    have hstep_ge : R ^ 2 ≤ (parallel + (s : ℝ) * h) ^ 2 + ortho ^ 2 := by
      unfold S_mo_287223.interior at hkl
      push_neg at hkl
      cases axis <;> simp only [k, l, parallel, ortho, ↓reduceIte, Bool.false_eq_true] at hkl ⊢ <;>
        push_cast at hkl <;> linarith
    have hsq_pos : parallel ^ 2 < R ^ 2 - ortho ^ 2 := by linarith
    have hsq_le : R ^ 2 - ortho ^ 2 ≤ (parallel + (s : ℝ) * h) ^ 2 := by linarith
    have hgt : (s : ℝ) * parallel < Real.sqrt (R ^ 2 - ortho ^ 2) := by
      have h1 : ((s : ℝ) * parallel) ^ 2 < R ^ 2 - ortho ^ 2 := by
        rcases hs_eq with h | h <;> rw [h] <;> nlinarith
      calc (s : ℝ) * parallel ≤ |(s : ℝ) * parallel| := le_abs_self _
        _ = Real.sqrt (((s : ℝ) * parallel) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ < Real.sqrt (R ^ 2 - ortho ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg _) h1
    have hle : Real.sqrt (R ^ 2 - ortho ^ 2) ≤ (s : ℝ) * parallel + h := by
      have hnonneg : 0 ≤ (s : ℝ) * parallel + h := by
        rcases hs_eq with h | h <;> rw [h] at hsq_le ⊢ <;> nlinarith
      have hsq : R ^ 2 - ortho ^ 2 ≤ ((s : ℝ) * parallel + h) ^ 2 := by
        rcases hs_eq with h | h <;> rw [h] at hsq_le ⊢ <;> nlinarith
      calc Real.sqrt (R ^ 2 - ortho ^ 2)
          ≤ Real.sqrt (((s : ℝ) * parallel + h) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = (s : ℝ) * parallel + h := Real.sqrt_sq hnonneg
    exact ⟨by linarith, by linarith⟩

lemma arms_dist_bounds {R h : ℝ} {p : Site} {axis forward : Bool}
    (hh : 0 < h) (hp : active R h p) :
    0 < (arms R h p axis forward).dist ∧ (arms R h p axis forward).dist ≤ h := by
  cases p with
  | grid i j => exact arm_dist_bounds hh hp
  | wall _ _ _ _ => exact False.elim hp

lemma position_arms_node {R h : ℝ} {p : Site} {axis forward : Bool}
    (hp : active R h p) :
    position R h (arms R h p axis forward).node =
      shift (position R h p) axis
        ((if forward then (1 : ℝ) else -1) * (arms R h p axis forward).dist) := by
  cases p with
  | wall _ _ _ _ => exact False.elim hp
  | grid i j =>
    simp only [arms]
    by_cases hkl : interior R h
        (if axis then i + (if forward then 1 else -1) else i)
        (if axis then j else j + (if forward then 1 else -1))
    · have harm : arm R h i j axis forward =
          ⟨.grid (if axis then i + (if forward then 1 else -1) else i)
            (if axis then j else j + (if forward then 1 else -1)), h⟩ := by
        unfold arm; dsimp only; rw [if_pos hkl]
      rw [harm]
      cases axis <;> cases forward <;>
        (simp only [position, shift, ↓reduceIte, Bool.false_eq_true]; ext <;> push_cast <;> ring)
    · have hnode : (arm R h i j axis forward).node = .wall i j axis forward := by
        unfold arm; dsimp only; rw [if_neg hkl]
      rw [hnode]
      rfl

lemma taylor2 {f : ℝ → ℝ} {d : ℝ} (hd : 0 < d) (hf : ContDiff ℝ 2 f) :
    ∃ ξ ∈ Set.Icc 0 d, f d - (f 0 + d * deriv f 0) = iteratedDeriv 2 f ξ * d ^ 2 / 2 := by
  have hx : (0 : ℝ) ≠ d := ne_of_lt hd
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 d) := uniqueDiffOn_Icc (min_lt_max.mpr hx)
  have hf1 : ContDiffOn ℝ 1 f (Set.uIcc 0 d) := (hf.of_le (by norm_num)).contDiffOn
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 1 f (Set.uIcc 0 d)) (Set.uIoo 0 d) := by
    have h1 : DifferentiableOn ℝ (iteratedDeriv 1 f) (Set.uIoo 0 d) :=
      (hf.differentiable_iteratedDeriv 1 (by norm_num)).differentiableOn
    refine h1.congr fun y hy => ?_
    exact iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf.of_le (by norm_num)).contDiffAt) (Set.Ioo_subset_Icc_self hy)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange hx hf1 hdiff
  have hξ_icc : ξ ∈ Set.uIcc 0 d := Set.Ioo_subset_Icc_self hξ
  have h0_icc : (0 : ℝ) ∈ Set.uIcc 0 d := Set.left_mem_uIcc
  have h2 : iteratedDerivWithin 2 f (Set.uIcc 0 d) ξ = iteratedDeriv 2 f ξ :=
    iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hξ_icc
  have h10 : iteratedDerivWithin 1 f (Set.uIcc 0 d) 0 = deriv f 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf.of_le (by norm_num)).contDiffAt) h0_icc,
      iteratedDeriv_one]
  have htay : taylorWithinEval f 1 (Set.uIcc 0 d) 0 d = f 0 + d * deriv f 0 := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, h10]
    simp [Nat.factorial]
  rw [htay, h2] at hrem
  rw [Set.uIcc_of_le (le_of_lt hd)] at hξ_icc
  refine ⟨ξ, hξ_icc, ?_⟩
  simpa [Nat.factorial] using hrem

lemma taylor3 {f : ℝ → ℝ} {x : ℝ} (hx0 : x ≠ 0) (hf : ContDiff ℝ 3 f) :
    ∃ ξ ∈ Set.uIcc 0 x,
      f x - (f 0 + x * deriv f 0 + x ^ 2 / 2 * iteratedDeriv 2 f 0) =
        iteratedDeriv 3 f ξ * x ^ 3 / 6 := by
  have hx : (0 : ℝ) ≠ x := hx0.symm
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 x) := uniqueDiffOn_Icc (min_lt_max.mpr hx)
  have hf2 : ContDiffOn ℝ 2 f (Set.uIcc 0 x) := (hf.of_le (by norm_num)).contDiffOn
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin 2 f (Set.uIcc 0 x)) (Set.uIoo 0 x) := by
    have h2 : DifferentiableOn ℝ (iteratedDeriv 2 f) (Set.uIoo 0 x) :=
      (hf.differentiable_iteratedDeriv 2 (by norm_num)).differentiableOn
    refine h2.congr fun y hy => ?_
    exact iteratedDerivWithin_eq_iteratedDeriv hu
      ((hf.of_le (by norm_num)).contDiffAt) (Set.Ioo_subset_Icc_self hy)
  obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange hx hf2 hdiff
  have hξ_icc : ξ ∈ Set.uIcc 0 x := Set.Ioo_subset_Icc_self hξ
  have h0_icc : (0 : ℝ) ∈ Set.uIcc 0 x := Set.left_mem_uIcc
  have h3 : iteratedDerivWithin 3 f (Set.uIcc 0 x) ξ = iteratedDeriv 3 f ξ :=
    iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt hξ_icc
  have h20 : iteratedDerivWithin 2 f (Set.uIcc 0 x) 0 = iteratedDeriv 2 f 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hu ((hf.of_le (by norm_num)).contDiffAt) h0_icc
  have h10 : iteratedDerivWithin 1 f (Set.uIcc 0 x) 0 = deriv f 0 := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hf.of_le (by norm_num)).contDiffAt) h0_icc,
      iteratedDeriv_one]
  have htay : taylorWithinEval f 2 (Set.uIcc 0 x) 0 x =
      f 0 + x * deriv f 0 + x ^ 2 / 2 * iteratedDeriv 2 f 0 := by
    rw [taylorWithinEval_succ, taylorWithinEval_succ, taylor_within_zero_eval, h20, h10]
    simp only [Nat.factorial, Nat.cast_one, Nat.cast_zero, zero_add, mul_one, inv_one,
      sub_zero, smul_eq_mul, pow_one, one_mul]
    ring
  rw [htay, h3] at hrem
  refine ⟨ξ, hξ_icc, ?_⟩
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [sub_zero, hfac] at hrem
  exact hrem

lemma shortley_weller_error {f : ℝ → ℝ} {a b h M : ℝ}
    (ha : 0 < a) (hah : a ≤ h) (hb : 0 < b) (hbh : b ≤ h) (hM : 0 ≤ M)
    (hf : ContDiff ℝ 3 f) (hbound : ∀ z ∈ Set.Icc (-a) b, |iteratedDeriv 3 f z| ≤ M) :
    |weight a b * (f (-a) - f 0) + weight b a * (f b - f 0) - iteratedDeriv 2 f 0| ≤
      M * h / 3 := by
  obtain ⟨ξa, hξa, hta⟩ := taylor3 (neg_ne_zero.mpr (ne_of_gt ha)) hf
  obtain ⟨ξb, hξb, htb⟩ := taylor3 (ne_of_gt hb) hf
  have hξa_mem : ξa ∈ Set.Icc (-a) b := by
    rw [Set.uIcc_of_ge (by linarith)] at hξa
    exact ⟨hξa.1, by linarith [hξa.2]⟩
  have hξb_mem : ξb ∈ Set.Icc (-a) b := by
    rw [Set.uIcc_of_le (le_of_lt hb)] at hξb
    exact ⟨by linarith [hξb.1], hξb.2⟩
  have hab : a + b ≠ 0 := ne_of_gt (by linarith)
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hb0 : b ≠ 0 := ne_of_gt hb
  have hfa : f (-a) - f 0 =
      -a * deriv f 0 + a ^ 2 / 2 * iteratedDeriv 2 f 0 - iteratedDeriv 3 f ξa * a ^ 3 / 6 := by
    linarith [hta]
  have hfb : f b - f 0 =
      b * deriv f 0 + b ^ 2 / 2 * iteratedDeriv 2 f 0 + iteratedDeriv 3 f ξb * b ^ 3 / 6 := by
    linarith [htb]
  have hcomb : weight a b * (f (-a) - f 0) + weight b a * (f b - f 0) - iteratedDeriv 2 f 0 =
      (-(a ^ 2) * iteratedDeriv 3 f ξa + b ^ 2 * iteratedDeriv 3 f ξb) / (3 * (a + b)) := by
    rw [hfa, hfb]
    unfold weight
    field_simp [ha0, hb0, hab]
    ring
  rw [hcomb, abs_div, abs_of_pos (show 0 < 3 * (a + b) by linarith)]
  rw [div_le_iff₀ (show 0 < 3 * (a + b) by linarith)]
  have hma : |iteratedDeriv 3 f ξa| ≤ M := hbound ξa hξa_mem
  have hmb : |iteratedDeriv 3 f ξb| ≤ M := hbound ξb hξb_mem
  have htri : |-(a ^ 2) * iteratedDeriv 3 f ξa + b ^ 2 * iteratedDeriv 3 f ξb| ≤
      a ^ 2 * M + b ^ 2 * M := by
    calc |-(a ^ 2) * iteratedDeriv 3 f ξa + b ^ 2 * iteratedDeriv 3 f ξb|
        ≤ |-(a ^ 2) * iteratedDeriv 3 f ξa| + |b ^ 2 * iteratedDeriv 3 f ξb| := abs_add_le _ _
      _ = a ^ 2 * |iteratedDeriv 3 f ξa| + b ^ 2 * |iteratedDeriv 3 f ξb| := by
          rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg a), abs_mul, abs_of_nonneg (sq_nonneg b)]
      _ ≤ a ^ 2 * M + b ^ 2 * M := by
          gcongr
  have hsq : a ^ 2 + b ^ 2 ≤ (a + b) * h := by nlinarith
  calc |-(a ^ 2) * iteratedDeriv 3 f ξa + b ^ 2 * iteratedDeriv 3 f ξb|
      ≤ (a ^ 2 + b ^ 2) * M := by linarith
    _ ≤ ((a + b) * h) * M := by gcongr
    _ = M * h / 3 * (3 * (a + b)) := by ring

lemma local_truncation_error {R h dt D r B M : ℝ} {u : ℝ → ℝ × ℝ → ℝ} {n : ℕ} {p : Site}
    (hh : 0 < h) (hdt : 0 < dt) (hD : 0 ≤ D) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hsol : classicalSolution R h dt D r B M u) (hp : active R h p) :
    |stencil R h dt D r (sample R h dt u n) p - sample R h dt u (n + 1) p| ≤
      dt * (B * dt / 2 + 2 * D * M * h / 3) := by
  have ht : 0 ≤ (n : ℝ) * dt := mul_nonneg (Nat.cast_nonneg n) (le_of_lt hdt)
  obtain ⟨hX, hY, hT, hXM, hYM, hTB, hpde⟩ := hsol ((n : ℝ) * dt) ht p hp
  set q := position R h p
  set X : ℝ → ℝ := fun z => u ((n : ℝ) * dt) (shift q true z)
  set Y : ℝ → ℝ := fun z => u ((n : ℝ) * dt) (shift q false z)
  set T : ℝ → ℝ := fun s => u ((n : ℝ) * dt + s) q
  have hax := arms_dist_bounds (R := R) (axis := true) (forward := false) hh hp
  have hbx := arms_dist_bounds (R := R) (axis := true) (forward := true) hh hp
  have hay := arms_dist_bounds (R := R) (axis := false) (forward := false) hh hp
  have hby := arms_dist_bounds (R := R) (axis := false) (forward := true) hh hp
  have herrX := shortley_weller_error hax.1 hax.2 hbx.1 hbx.2 hM hX hXM
  have herrY := shortley_weller_error hay.1 hay.2 hby.1 hby.2 hM hY hYM
  obtain ⟨ξt, hξt, htay⟩ := taylor2 hdt hT
  have herrT : |T dt - (T 0 + dt * deriv T 0)| ≤ B * dt ^ 2 / 2 := by
    rw [htay, abs_div, abs_mul, abs_of_nonneg (sq_nonneg dt), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htb : |iteratedDeriv 2 T ξt| ≤ B := hTB ξt hξt
    nlinarith [sq_nonneg dt]
  have hX0 : X 0 = u ((n : ℝ) * dt) q := by simp [X, shift]
  have hY0 : Y 0 = u ((n : ℝ) * dt) q := by simp [Y, shift]
  have hT0 : T 0 = u ((n : ℝ) * dt) q := by simp [T]
  have hTdt : T dt = sample R h dt u (n + 1) p := by
    simp only [T, sample, q]
    congr 1
    push_cast
    ring
  have hXneg : sample R h dt u n (arms R h p true false).node = X (-(arms R h p true false).dist) := by
    simp only [sample, X, q, position_arms_node hp]
    simp
  have hXpos : sample R h dt u n (arms R h p true true).node = X (arms R h p true true).dist := by
    simp only [sample, X, q, position_arms_node hp]
    simp
  have hYneg : sample R h dt u n (arms R h p false false).node = Y (-(arms R h p false false).dist) := by
    simp only [sample, Y, q, position_arms_node hp]
    simp
  have hYpos : sample R h dt u n (arms R h p false true).node = Y (arms R h p false true).dist := by
    simp only [sample, Y, q, position_arms_node hp]
    simp
  set ax := (arms R h p true false).dist
  set bx := (arms R h p true true).dist
  set ay := (arms R h p false false).dist
  set by_ := (arms R h p false true).dist
  have hdiff : stencil R h dt D r (sample R h dt u n) p - sample R h dt u (n + 1) p =
      dt * D * (weight ax bx * (X (-ax) - X 0) + weight bx ax * (X bx - X 0) - iteratedDeriv 2 X 0) +
      dt * D * (weight ay by_ * (Y (-ay) - Y 0) + weight by_ ay * (Y by_ - Y 0) - iteratedDeriv 2 Y 0) -
      (T dt - (T 0 + dt * deriv T 0)) := by
    unfold stencil coeff
    rw [hXneg, hXpos, hYneg, hYpos, ← hTdt]
    simp only [Bool.not_false, Bool.not_true, sample, q, hX0, hY0, hT0, hpde, ax, bx, ay, by_]
    ring
  rw [hdiff]
  have hdtD : 0 ≤ dt * D := mul_nonneg (le_of_lt hdt) hD
  calc |dt * D * (weight ax bx * (X (-ax) - X 0) + weight bx ax * (X bx - X 0) - iteratedDeriv 2 X 0) +
        dt * D * (weight ay by_ * (Y (-ay) - Y 0) + weight by_ ay * (Y by_ - Y 0) - iteratedDeriv 2 Y 0) -
        (T dt - (T 0 + dt * deriv T 0))|
      ≤ |dt * D * (weight ax bx * (X (-ax) - X 0) + weight bx ax * (X bx - X 0) - iteratedDeriv 2 X 0) +
        dt * D * (weight ay by_ * (Y (-ay) - Y 0) + weight by_ ay * (Y by_ - Y 0) - iteratedDeriv 2 Y 0)| +
        |T dt - (T 0 + dt * deriv T 0)| := abs_sub _ _
    _ ≤ |dt * D * (weight ax bx * (X (-ax) - X 0) + weight bx ax * (X bx - X 0) - iteratedDeriv 2 X 0)| +
        |dt * D * (weight ay by_ * (Y (-ay) - Y 0) + weight by_ ay * (Y by_ - Y 0) - iteratedDeriv 2 Y 0)| +
        |T dt - (T 0 + dt * deriv T 0)| := by gcongr; exact abs_add_le _ _
    _ = dt * D * |weight ax bx * (X (-ax) - X 0) + weight bx ax * (X bx - X 0) - iteratedDeriv 2 X 0| +
        dt * D * |weight ay by_ * (Y (-ay) - Y 0) + weight by_ ay * (Y by_ - Y 0) - iteratedDeriv 2 Y 0| +
        |T dt - (T 0 + dt * deriv T 0)| := by
          rw [abs_mul (dt * D), abs_mul (dt * D), abs_of_nonneg hdtD]
    _ ≤ dt * D * (M * h / 3) + dt * D * (M * h / 3) + B * dt ^ 2 / 2 := by
          gcongr
    _ = dt * (B * dt / 2 + 2 * D * M * h / 3) := by ring

lemma coeff_nonneg {R h dt D : ℝ} {p : Site} {a f : Bool}
    (hh : 0 < h) (hdt : 0 < dt) (hD : 0 ≤ D) (hp : active R h p) :
    0 ≤ coeff R h dt D p a f := by
  unfold coeff weight
  have h1 := (arms_dist_bounds (R := R) (axis := a) (forward := f) hh hp).1
  have h2 := (arms_dist_bounds (R := R) (axis := a) (forward := !f) hh hp).1
  positivity

lemma stencil_bounds {R h dt D r : ℝ} {v : Site → ℝ} {p : Site}
    (hh : 0 < h) (hdt : 0 < dt) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hadm : admissible R h dt D r) (hp : active R h p)
    (hv : ∀ q, 0 ≤ v q ∧ v q ≤ 1) :
    0 ≤ stencil R h dt D r v p ∧ stencil R h dt D r v p ≤ 1 := by
  have hw1 : 0 ≤ coeff R h dt D p true false := coeff_nonneg hh hdt hD hp
  have hw2 : 0 ≤ coeff R h dt D p true true := coeff_nonneg hh hdt hD hp
  have hw3 : 0 ≤ coeff R h dt D p false false := coeff_nonneg hh hdt hD hp
  have hw4 : 0 ≤ coeff R h dt D p false true := coeff_nonneg hh hdt hD hp
  have hsum : coeff R h dt D p true false + coeff R h dt D p true true +
      coeff R h dt D p false false + coeff R h dt D p false true + dt * r ≤ 1 := hadm p hp
  have hz := hv p
  have h1 := hv (arms R h p true false).node
  have h2 := hv (arms R h p true true).node
  have h3 := hv (arms R h p false false).node
  have h4 := hv (arms R h p false true).node
  have htr : 0 ≤ dt * r := mul_nonneg (le_of_lt hdt) hr
  have hreact : 0 ≤ dt * r * v p * (1 - v p) := by
    have : 0 ≤ v p * (1 - v p) := mul_nonneg hz.1 (by linarith [hz.2])
    nlinarith
  have hreact_le : dt * r * v p * (1 - v p) ≤ dt * r * (1 - v p) := by
    have : v p * (1 - v p) ≤ 1 - v p := by nlinarith [hz.1, hz.2]
    nlinarith
  unfold stencil
  dsimp only
  constructor
  · nlinarith [hz.1, hz.2, h1.1, h2.1, h3.1, h4.1, hw1, hw2, hw3, hw4, hsum, htr, hreact]
  · nlinarith [hz.1, hz.2, h1.2, h2.2, h3.2, h4.2, hw1, hw2, hw3, hw4, hsum, htr, hreact_le]

lemma stencil_diff_bound {R h dt D r e : ℝ} {v w : Site → ℝ} {p : Site}
    (hh : 0 < h) (hdt : 0 < dt) (hD : 0 ≤ D) (hr : 0 ≤ r)
    (hadm : admissible R h dt D r) (hp : active R h p)
    (hv : ∀ q, 0 ≤ v q ∧ v q ≤ 1) (hw : ∀ q, 0 ≤ w q ∧ w q ≤ 1)
    (he : ∀ q, |v q - w q| ≤ e) :
    |stencil R h dt D r v p - stencil R h dt D r w p| ≤ (1 + dt * r) * e := by
  set w1 := coeff R h dt D p true false
  set w2 := coeff R h dt D p true true
  set w3 := coeff R h dt D p false false
  set w4 := coeff R h dt D p false true
  have hw1 : 0 ≤ w1 := coeff_nonneg hh hdt hD hp
  have hw2 : 0 ≤ w2 := coeff_nonneg hh hdt hD hp
  have hw3 : 0 ≤ w3 := coeff_nonneg hh hdt hD hp
  have hw4 : 0 ≤ w4 := coeff_nonneg hh hdt hD hp
  have hsum : w1 + w2 + w3 + w4 + dt * r ≤ 1 := hadm p hp
  set z := v p
  set y := w p
  set z1 := v (arms R h p true false).node
  set z2 := v (arms R h p true true).node
  set z3 := v (arms R h p false false).node
  set z4 := v (arms R h p false true).node
  set y1 := w (arms R h p true false).node
  set y2 := w (arms R h p true true).node
  set y3 := w (arms R h p false false).node
  set y4 := w (arms R h p false true).node
  have hre : stencil R h dt D r v p - stencil R h dt D r w p =
      (1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * (z - y) +
      w1 * (z1 - y1) + w2 * (z2 - y2) + w3 * (z3 - y3) + w4 * (z4 - y4) := by
    unfold stencil
    dsimp only
    ring
  rw [hre]
  have hc_nonneg : 0 ≤ 1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y) := by
    nlinarith [(hv p).1, (hv p).2, (hw p).1, (hw p).2, mul_nonneg (le_of_lt hdt) hr]
  have hc_le : 1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y) ≤
      1 - (w1 + w2 + w3 + w4) + dt * r := by
    nlinarith [(hv p).1, (hw p).1, mul_nonneg (le_of_lt hdt) hr]
  have he0 : 0 ≤ e := le_trans (abs_nonneg _) (he p)
  have htri : |(1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * (z - y) +
      w1 * (z1 - y1) + w2 * (z2 - y2) + w3 * (z3 - y3) + w4 * (z4 - y4)| ≤
      (1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * |z - y| +
      w1 * |z1 - y1| + w2 * |z2 - y2| + w3 * |z3 - y3| + w4 * |z4 - y4| := by
    calc |(1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * (z - y) +
          w1 * (z1 - y1) + w2 * (z2 - y2) + w3 * (z3 - y3) + w4 * (z4 - y4)|
        ≤ |(1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * (z - y) +
          w1 * (z1 - y1) + w2 * (z2 - y2) + w3 * (z3 - y3)| + |w4 * (z4 - y4)| := abs_add_le _ _
      _ ≤ |(1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * (z - y) +
          w1 * (z1 - y1) + w2 * (z2 - y2)| + |w3 * (z3 - y3)| + |w4 * (z4 - y4)| := by
            gcongr; exact abs_add_le _ _
      _ ≤ |(1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * (z - y) +
          w1 * (z1 - y1)| + |w2 * (z2 - y2)| + |w3 * (z3 - y3)| + |w4 * (z4 - y4)| := by
            gcongr; exact abs_add_le _ _
      _ ≤ |(1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * (z - y)| +
          |w1 * (z1 - y1)| + |w2 * (z2 - y2)| + |w3 * (z3 - y3)| + |w4 * (z4 - y4)| := by
            gcongr; exact abs_add_le _ _
      _ = (1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * |z - y| +
          w1 * |z1 - y1| + w2 * |z2 - y2| + w3 * |z3 - y3| + w4 * |z4 - y4| := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg hc_nonneg, abs_of_nonneg hw1, abs_of_nonneg hw2,
              abs_of_nonneg hw3, abs_of_nonneg hw4]
  calc |(1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * (z - y) +
        w1 * (z1 - y1) + w2 * (z2 - y2) + w3 * (z3 - y3) + w4 * (z4 - y4)|
      ≤ (1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * |z - y| +
        w1 * |z1 - y1| + w2 * |z2 - y2| + w3 * |z3 - y3| + w4 * |z4 - y4| := htri
    _ ≤ (1 - (w1 + w2 + w3 + w4) + dt * r * (1 - z - y)) * e +
        w1 * e + w2 * e + w3 * e + w4 * e := by
          gcongr
          · exact he p
          · exact he (arms R h p true false).node
          · exact he (arms R h p true true).node
          · exact he (arms R h p false false).node
          · exact he (arms R h p false true).node
    _ ≤ (1 - (w1 + w2 + w3 + w4) + dt * r) * e +
        w1 * e + w2 * e + w3 * e + w4 * e := by gcongr
    _ = (1 + dt * r) * e := by ring

end OMA.P_mo_287223

theorem OMA.solution : type_of% @OMA.S_mo_287223.main := by
  intro R h dt D r B M data u hh hdt hD hr hB hM hadm hsol hu hinit hbd n
  induction n with
  | zero =>
    intro p
    simp only [simulate, hinit, sub_self, abs_zero, Nat.cast_zero, zero_mul, le_refl, and_true]
    exact hu 0 p
  | succ n ih =>
    intro p
    simp only [simulate]
    split_ifs with hp
    · constructor
      · exact OMA.P_mo_287223.stencil_bounds hh hdt hD hr hadm hp (fun q => (ih q).1)
      · have hdiff := OMA.P_mo_287223.stencil_diff_bound hh hdt hD hr hadm hp
          (fun q => (ih q).1) (fun q => hu n q) (fun q => (ih q).2)
        have hloc := OMA.P_mo_287223.local_truncation_error (n := n) hh hdt hD hB hM hsol hp
        have hE : 0 ≤ B * dt / 2 + 2 * D * M * h / 3 := by positivity
        have hpow : (1 : ℝ) ≤ (1 + dt * r) ^ (n + 1) :=
          one_le_pow₀ (by nlinarith [mul_nonneg (le_of_lt hdt) hr])
        calc |stencil R h dt D r (simulate R h dt D r data n) p - sample R h dt u (n + 1) p|
            = |(stencil R h dt D r (simulate R h dt D r data n) p -
                stencil R h dt D r (sample R h dt u n) p) +
                (stencil R h dt D r (sample R h dt u n) p - sample R h dt u (n + 1) p)| := by
                  congr 1; ring
          _ ≤ |stencil R h dt D r (simulate R h dt D r data n) p -
                stencil R h dt D r (sample R h dt u n) p| +
                |stencil R h dt D r (sample R h dt u n) p - sample R h dt u (n + 1) p| :=
                  abs_add_le _ _
          _ ≤ (1 + dt * r) * ((n : ℝ) * dt * (1 + dt * r) ^ n * (B * dt / 2 + 2 * D * M * h / 3)) +
                dt * (B * dt / 2 + 2 * D * M * h / 3) := add_le_add hdiff hloc
          _ ≤ (1 + dt * r) * ((n : ℝ) * dt * (1 + dt * r) ^ n * (B * dt / 2 + 2 * D * M * h / 3)) +
                dt * (1 + dt * r) ^ (n + 1) * (B * dt / 2 + 2 * D * M * h / 3) := by
                  have : dt * (B * dt / 2 + 2 * D * M * h / 3) ≤
                      dt * (1 + dt * r) ^ (n + 1) * (B * dt / 2 + 2 * D * M * h / 3) := by
                    nlinarith [mul_nonneg (le_of_lt hdt) hE]
                  linarith
          _ = ((n + 1 : ℕ) : ℝ) * dt * (1 + dt * r) ^ (n + 1) *
                (B * dt / 2 + 2 * D * M * h / 3) := by
                  push_cast
                  ring
    · rw [hbd (n + 1) p hp, sub_self, abs_zero]
      exact ⟨hu (n + 1) p, by positivity⟩
