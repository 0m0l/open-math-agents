import OMAReductions.R_oeis_a308033_R1

open OMA.S_oeis_a308033

private def sigmaAux (k d : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | fuel + 1, acc =>
    if d * d > k then acc
    else if k % d = 0 then
      let acc' := if d * d = k then acc + d else acc + d + k / d
      sigmaAux k (d + 1) fuel acc'
    else sigmaAux k (d + 1) fuel acc

private def sigmaFast (k : ℕ) : ℕ := sigmaAux k 1 72 0

private def expInt : ℕ → ℕ
  | 0 => 1000000
  | q + 1 => expInt q * 2718281 / 1000000

private def expLoScaled (h : ℕ) : ℕ :=
  let q := h / 10000000
  let r1 := (h % 10000000) / 10
  let t0 := 1000000
  let t1 := r1
  let t2 := r1 * r1 / 2000000
  let t3 := t2 * r1 / 3000000
  let t4 := t3 * r1 / 4000000
  let t5 := t4 * r1 / 5000000
  let er := t0 + t1 + t2 + t3 + t4 + t5
  expInt q * er / 100000000

private def logLoScaled (h : ℕ) : ℕ :=
  let M := 10000000
  let (j, u) :=
    if h < 2 * M then (0, h)
    else if h < 4 * M then (1, h / 2)
    else if h < 8 * M then (2, h / 4)
    else (3, h / 8)
  j * 693147 / 100 + 20000 * (u - M) / (u + M)

private def checkStep (k hNext : ℕ) : Bool :=
  if k < 1024 || k % 6 == 0 then
    sigmaFast k * 100000000 ≤ hNext * 10 + expLoScaled hNext * logLoScaled hNext
  else true

private def checkChunk : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, hAcc => some hAcc
  | steps + 1, k, hAcc =>
    let hNext := hAcc + 10000000 / k
    if checkStep k hNext then checkChunk steps (k + 1) hNext
    else none

private def checkBlocks : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | blocks + 1, k, hAcc =>
    match checkChunk 51 k hAcc with
    | some hOut => checkBlocks blocks (k + 51) hOut
    | none => false

private def hLo : ℕ → ℕ
  | 0 => 0
  | n + 1 => hLo n + 10000000 / (n + 1)

private lemma hLo_one : hLo 1 = 10000000 := by decide

private lemma checkChunk_sound :
    ∀ steps k hAcc hOut,
      hAcc = hLo (k - 1) → 1 ≤ k →
      checkChunk steps k hAcc = some hOut →
      hOut = hLo (k + steps - 1) ∧
        ∀ j, k ≤ j → j < k + steps → checkStep j (hLo j) = true := by
  intro steps
  induction steps with
  | zero =>
    intro k hAcc hOut hEq _ hRes
    simp only [checkChunk, Option.some.injEq] at hRes
    refine ⟨by rw [← hRes, hEq]; simp, fun j hj1 hj2 => by omega⟩
  | succ s ih =>
    intro k hAcc hOut hEq hk hRes
    simp only [checkChunk] at hRes
    split_ifs at hRes with hstep
    have hk_eq : hAcc + 10000000 / k = hLo k := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      simp only [Nat.add_sub_cancel] at hEq
      simp only [hLo, hEq]
    obtain ⟨hOut_eq, hAll⟩ := ih (k + 1) (hAcc + 10000000 / k) hOut
      (by simpa using hk_eq) (by omega) hRes
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hOut_eq, ?_⟩
    intro j hj1 hj2
    by_cases hjk : j = k
    · subst hjk; simpa [hk_eq] using hstep
    · exact hAll j (by omega) (by omega)

private lemma checkBlocks_sound :
    ∀ blocks k hAcc,
      hAcc = hLo (k - 1) → 1 ≤ k →
      checkBlocks blocks k hAcc = true →
      ∀ j, k ≤ j → j < k + 51 * blocks → checkStep j (hLo j) = true := by
  intro blocks
  induction blocks with
  | zero =>
    intro k hAcc _ _ _ j hj1 hj2; omega
  | succ b ih =>
    intro k hAcc hEq hk hRes
    simp only [checkBlocks] at hRes
    cases hch : checkChunk 51 k hAcc with
    | none => rw [hch] at hRes; cases hRes
    | some hOut =>
      rw [hch] at hRes
      obtain ⟨hOut_eq, hChunk⟩ := checkChunk_sound 51 k hAcc hOut hEq hk hch
      have hRest := ih (k + 51) hOut (by simpa [Nat.add_sub_cancel] using hOut_eq) (by omega) hRes
      intro j hj1 hj2
      by_cases hlt : j < k + 51
      · exact hChunk j hj1 hlt
      · exact hRest j (by omega) (by omega)

private lemma checkBlocks_ok : checkBlocks 99 2 10000000 = true := by decide +kernel

private lemma checkStep_all (k : ℕ) (hk2 : 2 ≤ k) (hk5040 : k ≤ 5040) :
    checkStep k (hLo k) = true := by
  exact checkBlocks_sound 99 2 10000000 (by simp [hLo_one]) (by omega) checkBlocks_ok k hk2 (by omega)

private lemma sigmaAux_eq (k : ℕ) :
    ∀ fuel d acc,
      sigmaAux k d fuel acc =
        acc + ∑ i ∈ Finset.range fuel,
          if (d + i) * (d + i) ≤ k ∧ k % (d + i) = 0 then
            if (d + i) * (d + i) = k then d + i else d + i + k / (d + i)
          else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro d acc; simp [sigmaAux]
  | succ f ih =>
    intro d acc
    simp only [sigmaAux]
    by_cases hgt : d * d > k
    · rw [if_pos hgt]
      symm
      have hzero : ∑ i ∈ Finset.range (f + 1),
          (if (d + i) * (d + i) ≤ k ∧ k % (d + i) = 0 then
            if (d + i) * (d + i) = k then d + i else d + i + k / (d + i)
          else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        have hbig : ¬ (d + i) * (d + i) ≤ k := by nlinarith
        simp [hbig]
      rw [hzero, add_zero]
    · rw [if_neg hgt, Finset.sum_range_succ']
      have hle : d * d ≤ k := by omega
      have hsum_shift : ∑ i ∈ Finset.range f,
          (if (d + (i + 1)) * (d + (i + 1)) ≤ k ∧ k % (d + (i + 1)) = 0 then
            if (d + (i + 1)) * (d + (i + 1)) = k then d + (i + 1) else d + (i + 1) + k / (d + (i + 1))
          else 0) =
          ∑ i ∈ Finset.range f,
          (if (d + 1 + i) * (d + 1 + i) ≤ k ∧ k % (d + 1 + i) = 0 then
            if (d + 1 + i) * (d + 1 + i) = k then d + 1 + i else d + 1 + i + k / (d + 1 + i)
          else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        have h : d + (i + 1) = d + 1 + i := by omega
        rw [h]
      rw [hsum_shift]
      simp only [add_zero]
      by_cases hmod : k % d = 0
      · rw [if_pos hmod, ih (d + 1)]
        simp only [hle, hmod, and_self, ↓reduceIte]
        by_cases hsq : d * d = k <;> simp [hsq] <;> omega
      · rw [if_neg hmod, ih (d + 1)]
        simp only [hle, hmod, and_false, ↓reduceIte, add_zero]

private lemma sum_divisors_le_sigmaFast {k : ℕ} (hk1 : 1 ≤ k) (hk5040 : k ≤ 5040) :
    ∑ d ∈ k.divisors, d ≤ sigmaFast k := by
  have hk0 : k ≠ 0 := by omega
  let A := k.divisors.filter (fun d => d * d ≤ k)
  let B := k.divisors.filter (fun d => k < d * d)
  have hsplit : ∑ d ∈ k.divisors, d = (∑ d ∈ A, d) + ∑ d ∈ B, d := by
    have h := Finset.sum_filter_add_sum_filter_not k.divisors (fun d => d * d ≤ k) (fun d => d)
    have hBeq : B = k.divisors.filter (fun d => ¬ d * d ≤ k) := by
      ext d; simp [B]
    rw [← hBeq] at h
    exact h.symm
  have hB_le : ∑ d ∈ B, d ≤ ∑ d ∈ A, (if d * d = k then 0 else k / d) := by
    let f : ℕ → ℕ := fun d => k / d
    have hf_maps : ∀ d ∈ B, f d ∈ A.filter (fun x => x * x ≠ k) := by
      intro d hd
      have hmem := Finset.mem_filter.mp hd
      have hdvd : d ∣ k := (Nat.mem_divisors.mp hmem.1).1
      have hlt : k < d * d := hmem.2
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
      have hq_lt : k / d < d := by nlinarith
      have hq_sq_lt : (k / d) * (k / d) < k := by nlinarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hk0⟩, by dsimp only [f]; omega⟩, by dsimp only [f]; omega⟩
      exact ⟨d, by rw [mul_comm, hmul]⟩
    have hf_inj : Set.InjOn f B := by
      intro d1 hd1 d2 hd2 heq
      have h1 : d1 * (k / d1) = k := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp hd1).1).1
      have h2 : d2 * (k / d2) = k := Nat.mul_div_cancel' (Nat.mem_divisors.mp (Finset.mem_filter.mp hd2).1).1
      have hqpos : 0 < k / d1 := by
        by_contra h0
        have h0' : k / d1 = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
        rw [h0', mul_zero] at h1; omega
      have hmul_eq : d1 * (k / d1) = d2 * (k / d1) := by
        dsimp only [f] at heq
        rw [h1, heq, h2]
      exact Nat.eq_of_mul_eq_mul_right hqpos hmul_eq
    have hsum_img : ∑ d ∈ B, d = ∑ x ∈ B.image f, k / x := by
      rw [Finset.sum_image hf_inj]
      apply Finset.sum_congr rfl
      intro d hd
      have hdvd : d ∣ k := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
      have hmul : d * (k / d) = k := Nat.mul_div_cancel' hdvd
      have hqpos : 0 < k / d := by
        by_contra h0
        have h0' : k / d = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt h0)
        rw [h0', mul_zero] at hmul; omega
      exact (Nat.div_eq_of_eq_mul_left hqpos hmul.symm).symm
    have hsub : B.image f ⊆ A.filter (fun x => x * x ≠ k) := by
      intro x hx
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
      exact hf_maps d hd
    calc
      ∑ d ∈ B, d = ∑ x ∈ B.image f, k / x := hsum_img
      _ ≤ ∑ x ∈ A.filter (fun x => x * x ≠ k), k / x :=
          Finset.sum_le_sum_of_subset hsub
      _ = ∑ d ∈ A, (if d * d = k then 0 else k / d) := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          by_cases h : d * d = k <;> simp [h]
  have htot : ∑ d ∈ k.divisors, d ≤ ∑ d ∈ A, (if d * d = k then d else d + k / d) := by
    rw [hsplit]
    have hadd : (∑ d ∈ A, d) + ∑ d ∈ A, (if d * d = k then 0 else k / d) =
        ∑ d ∈ A, (if d * d = k then d else d + k / d) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : d * d = k <;> simp [h]
    omega
  have hfast : sigmaFast k = ∑ d ∈ Finset.Icc 1 72,
      (if d * d ≤ k ∧ k % d = 0 then (if d * d = k then d else d + k / d) else 0) := by
    unfold sigmaFast
    rw [sigmaAux_eq, zero_add]
    have heq_img : Finset.Icc 1 72 = (Finset.range 72).image (fun i => 1 + i) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx; exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [heq_img, Finset.sum_image (fun a _ b _ h => by omega)]
  rw [hfast]
  have hA_eq : ∑ d ∈ A, (if d * d = k then d else d + k / d) =
      ∑ d ∈ Finset.Icc 1 72,
        (if d * d ≤ k ∧ k % d = 0 then (if d * d = k then d else d + k / d) else 0) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [A, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨⟨hmod, _⟩, hsq⟩
      have hdpos : 0 < d := by
        by_contra h0
        have hd0 : d = 0 := by omega
        rw [hd0, Nat.mod_zero] at hmod; omega
      exact ⟨⟨hdpos, by nlinarith⟩, hsq, hmod⟩
    · rintro ⟨_, hsq, hmod⟩
      exact ⟨⟨hmod, hk0⟩, hsq⟩
  linarith

private lemma hLo_le_harmonic (n : ℕ) :
    (hLo n : ℝ) / 10000000 ≤ (harmonicCyclic n : ℝ) := by
  induction n with
  | zero => simp [hLo, harmonicCyclic]
  | succ k ih =>
    have hcyc : harmonicCyclic (k + 1) = harmonicCyclic k + (1 : ℚ) / (k + 1) := by
      simp [harmonicCyclic, Finset.sum_range_succ]
    rw [hcyc, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    simp only [hLo, Nat.cast_add, add_div]
    have hterm : ((10000000 / (k + 1) : ℕ) : ℝ) / 10000000 ≤ 1 / ((k : ℝ) + 1) := by
      have hdiv : ((10000000 / (k + 1) : ℕ) : ℝ) ≤ (10000000 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        Nat.cast_div_le
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Nat.cast_add, Nat.cast_one] at hdiv
      rw [div_le_div_iff₀ (by norm_num) hk1]
      have := (le_div_iff₀ hk1).mp hdiv
      linarith
    linarith

private lemma expInt_le (q : ℕ) :
    (expInt q : ℝ) / 1000000 ≤ Real.exp (q : ℝ) := by
  induction q with
  | zero => simp [expInt]
  | succ n ih =>
    have he : (2718281 : ℝ) / 1000000 ≤ Real.exp 1 :=
      le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
    have hstep : ((expInt n * 2718281 / 1000000 : ℕ) : ℝ) ≤
        (expInt n : ℝ) * 2718281 / 1000000 := by
      have h : ((expInt n * 2718281 / 1000000 : ℕ) : ℝ) ≤
          ((expInt n * 2718281 : ℕ) : ℝ) / (1000000 : ℕ) := Nat.cast_div_le
      simpa [Nat.cast_mul] using h
    simp only [expInt, Nat.cast_add, Nat.cast_one, Real.exp_add]
    have h1 : ((expInt n * 2718281 / 1000000 : ℕ) : ℝ) / 1000000 ≤
        ((expInt n : ℝ) / 1000000) * ((2718281 : ℝ) / 1000000) := by
      linarith
    exact h1.trans (mul_le_mul ih he (by positivity) (Real.exp_pos _).le)

private lemma expLoScaled_le (h : ℕ) :
    (expLoScaled h : ℝ) / 10000 ≤ Real.exp ((h : ℝ) / 10000000) := by
  let q := h / 10000000
  let r1 := (h % 10000000) / 10
  let t0 := 1000000
  let t1 := r1
  let t2 := r1 * r1 / 2000000
  let t3 := t2 * r1 / 3000000
  let t4 := t3 * r1 / 4000000
  let t5 := t4 * r1 / 5000000
  let er := t0 + t1 + t2 + t3 + t4 + t5
  let r : ℝ := (r1 : ℝ) / 1000000
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ ((h % 10000000 : ℕ) : ℝ) / 10000000 := by
    have hdiv : (r1 : ℝ) ≤ ((h % 10000000 : ℕ) : ℝ) / 10 := by
      have := Nat.cast_div_le (m := h % 10000000) (n := 10) (α := ℝ)
      simpa [r1] using this
    dsimp only [r]; linarith
  have ht2 : (t2 : ℝ) / 1000000 ≤ r ^ 2 / 2 := by
    have hdiv : (t2 : ℝ) ≤ ((r1 * r1 : ℕ) : ℝ) / 2000000 := by
      simpa [t2] using Nat.cast_div_le (m := r1 * r1) (n := 2000000) (α := ℝ)
    push_cast at hdiv
    dsimp only [r]; nlinarith
  have ht3 : (t3 : ℝ) / 1000000 ≤ r ^ 3 / 6 := by
    have hdiv : (t3 : ℝ) ≤ ((t2 * r1 : ℕ) : ℝ) / 3000000 := by
      simpa [t3] using Nat.cast_div_le (m := t2 * r1) (n := 3000000) (α := ℝ)
    push_cast at hdiv
    have hmul : ((t2 : ℝ) / 1000000) * r ≤ (r ^ 2 / 2) * r := mul_le_mul_of_nonneg_right ht2 hr_nn
    dsimp only [r] at hmul ⊢
    linarith
  have ht4 : (t4 : ℝ) / 1000000 ≤ r ^ 4 / 24 := by
    have hdiv : (t4 : ℝ) ≤ ((t3 * r1 : ℕ) : ℝ) / 4000000 := by
      simpa [t4] using Nat.cast_div_le (m := t3 * r1) (n := 4000000) (α := ℝ)
    push_cast at hdiv
    have hmul : ((t3 : ℝ) / 1000000) * r ≤ (r ^ 3 / 6) * r := mul_le_mul_of_nonneg_right ht3 hr_nn
    dsimp only [r] at hmul ⊢
    linarith
  have ht5 : (t5 : ℝ) / 1000000 ≤ r ^ 5 / 120 := by
    have hdiv : (t5 : ℝ) ≤ ((t4 * r1 : ℕ) : ℝ) / 5000000 := by
      simpa [t5] using Nat.cast_div_le (m := t4 * r1) (n := 5000000) (α := ℝ)
    push_cast at hdiv
    have hmul : ((t4 : ℝ) / 1000000) * r ≤ (r ^ 4 / 24) * r := mul_le_mul_of_nonneg_right ht4 hr_nn
    dsimp only [r] at hmul ⊢
    linarith
  have her_le : (er : ℝ) / 1000000 ≤ Real.exp r := by
    have hsum := Real.sum_le_exp_of_nonneg hr_nn 6
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hsum
    have h1 : (er : ℝ) / 1000000 = 1 + r + (t2 : ℝ) / 1000000 + (t3 : ℝ) / 1000000 +
        (t4 : ℝ) / 1000000 + (t5 : ℝ) / 1000000 := by
      dsimp only [er, t0, t1, r]; push_cast; ring
    linarith
  have hprod : (expLoScaled h : ℝ) / 10000 ≤ ((expInt q : ℝ) / 1000000) * ((er : ℝ) / 1000000) := by
    have hdiv : (expLoScaled h : ℝ) ≤ ((expInt q * er : ℕ) : ℝ) / 100000000 := by
      simpa [expLoScaled, q, r1, t0, t1, t2, t3, t4, t5, er] using
        Nat.cast_div_le (m := expInt q * er) (n := 100000000) (α := ℝ)
    push_cast at hdiv
    linarith
  have hqr_le : (q : ℝ) + r ≤ (h : ℝ) / 10000000 := by
    have hdm : h = 10000000 * q + h % 10000000 := (Nat.div_add_mod h 10000000).symm
    have hdmR : (h : ℝ) = 10000000 * (q : ℝ) + ((h % 10000000 : ℕ) : ℝ) := by exact_mod_cast hdm
    linarith
  calc
    (expLoScaled h : ℝ) / 10000
        ≤ ((expInt q : ℝ) / 1000000) * ((er : ℝ) / 1000000) := hprod
    _ ≤ Real.exp (q : ℝ) * Real.exp r :=
        mul_le_mul (expInt_le q) her_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp ((q : ℝ) + r) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((h : ℝ) / 10000000) := Real.exp_le_exp.mpr hqr_le

private lemma two_mul_sub_div_add_le_log {x : ℝ} (hx : 1 ≤ x) :
    2 * (x - 1) / (x + 1) ≤ Real.log x := by
  let f : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hf_mono : MonotoneOn f (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · apply ContinuousOn.sub
      · exact Real.continuousOn_log.mono (fun t ht => ne_of_gt (lt_of_lt_of_le zero_lt_one ht))
      · apply ContinuousOn.div
        · exact (continuous_const.mul (continuous_id.sub continuous_const)).continuousOn
        · exact (continuous_id.add continuous_const).continuousOn
        · intro t ht; linarith [Set.mem_Ici.mp ht]
    · intro t ht
      have ht1 : 1 < t := by simpa [interior_Ici] using ht
      have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (by linarith)
      have h2 : HasDerivAt (fun s => 2 * (s - 1)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
      have h3 : HasDerivAt (fun s => s + 1) 1 t := by
        simpa using (hasDerivAt_id t).add_const 1
      exact (h1.fun_sub (h2.fun_div h3 (by linarith))).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht1 : 1 < t := by simpa [interior_Ici] using ht
      have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log (by linarith)
      have h2 : HasDerivAt (fun s => 2 * (s - 1)) 2 t := by
        simpa using ((hasDerivAt_id t).sub_const 1).const_mul 2
      have h3 : HasDerivAt (fun s => s + 1) 1 t := by
        simpa using (hasDerivAt_id t).add_const 1
      have hd := (h1.fun_sub (h2.fun_div h3 (by linarith))).deriv
      change 0 ≤ deriv (fun s => Real.log s - 2 * (s - 1) / (s + 1)) t
      rw [hd]
      have hpos : 0 < t * (t + 1) ^ 2 := by positivity
      have hident : t⁻¹ - (2 * (t + 1) - 2 * (t - 1) * 1) / (t + 1) ^ 2 =
          (t - 1) ^ 2 / (t * (t + 1) ^ 2) := by
        field_simp
        ring
      rw [hident]
      positivity
  have hle := hf_mono (Set.mem_Ici.mpr (le_refl (1 : ℝ))) hx hx
  dsimp only [f] at hle
  simp only [Real.log_one, sub_self, mul_zero, zero_div] at hle
  linarith

private lemma logLoScaled_le {h : ℕ} (hh : 10000000 ≤ h) :
    (logLoScaled h : ℝ) / 10000 ≤ Real.log ((h : ℝ) / 10000000) := by
  have hlog2 : (693147 : ℝ) / 1000000 ≤ Real.log 2 :=
    le_of_lt (lt_trans (by norm_num) Real.log_two_gt_d9)
  have haux : ∀ (j u : ℕ), 10000000 ≤ u → (2 ^ j * u : ℕ) ≤ h →
      ((j * 693147 / 100 + 20000 * (u - 10000000) / (u + 10000000) : ℕ) : ℝ) / 10000 ≤
        Real.log ((h : ℝ) / 10000000) := by
    intro j u hu hmul
    have huR : (1 : ℝ) ≤ (u : ℝ) / 10000000 := by
      rw [one_le_div (by norm_num)]
      exact_mod_cast hu
    have hlog_u := two_mul_sub_div_add_le_log huR
    have hpart1 : ((j * 693147 / 100 : ℕ) : ℝ) / 10000 ≤ (j : ℝ) * Real.log 2 := by
      have hdiv : ((j * 693147 / 100 : ℕ) : ℝ) ≤ ((j * 693147 : ℕ) : ℝ) / 100 := Nat.cast_div_le
      push_cast at hdiv
      have h1 : ((j * 693147 / 100 : ℕ) : ℝ) / 10000 ≤ (j : ℝ) * (693147 / 1000000) := by linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg j))
    have hpart2 : ((20000 * (u - 10000000) / (u + 10000000) : ℕ) : ℝ) / 10000 ≤
        Real.log ((u : ℝ) / 10000000) := by
      have hdiv : ((20000 * (u - 10000000) / (u + 10000000) : ℕ) : ℝ) ≤
          ((20000 * (u - 10000000) : ℕ) : ℝ) / ((u + 10000000 : ℕ) : ℝ) := Nat.cast_div_le
      have hsub : ((u - 10000000 : ℕ) : ℝ) = (u : ℝ) - 10000000 := by
        rw [Nat.cast_sub hu]; norm_num
      have hrew : ((20000 * (u - 10000000) : ℕ) : ℝ) / ((u + 10000000 : ℕ) : ℝ) / 10000 =
          2 * ((u : ℝ) / 10000000 - 1) / ((u : ℝ) / 10000000 + 1) := by
        push_cast
        rw [hsub]
        field_simp
        ring
      have h1 : ((20000 * (u - 10000000) / (u + 10000000) : ℕ) : ℝ) / 10000 ≤
          ((20000 * (u - 10000000) : ℕ) : ℝ) / ((u + 10000000 : ℕ) : ℝ) / 10000 := by
        linarith
      rw [hrew] at h1
      exact h1.trans hlog_u
    have hlog_mul : (j : ℝ) * Real.log 2 + Real.log ((u : ℝ) / 10000000) ≤
        Real.log ((h : ℝ) / 10000000) := by
      have hpos1 : (0 : ℝ) < (2 : ℝ) ^ j * ((u : ℝ) / 10000000) := by positivity
      have hle_arg : (2 : ℝ) ^ j * ((u : ℝ) / 10000000) ≤ (h : ℝ) / 10000000 := by
        have hmulR : (2 : ℝ) ^ j * (u : ℝ) ≤ (h : ℝ) := by exact_mod_cast hmul
        linarith
      have hlog_eq : Real.log ((2 : ℝ) ^ j * ((u : ℝ) / 10000000)) =
          (j : ℝ) * Real.log 2 + Real.log ((u : ℝ) / 10000000) := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      rw [← hlog_eq]
      exact Real.log_le_log hpos1 hle_arg
    push_cast
    rw [add_div]
    linarith
  unfold logLoScaled
  dsimp only
  split_ifs with h1 h2 h3
  · exact haux 0 h hh (by omega)
  · exact haux 1 (h / 2) (by omega) (by omega)
  · exact haux 2 (h / 4) (by omega) (by omega)
  · exact haux 3 (h / 8) (by omega) (by omega)

private lemma sigma_prime_pow_le {p a : ℕ} (hp : p.Prime) :
    (∑ d ∈ (p ^ a).divisors, (d : ℝ)) ≤ ((p ^ a : ℕ) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp1pos : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hgeom : (∑ x ∈ Finset.range (a + 1), ((p ^ x : ℕ) : ℝ)) * ((p : ℝ) - 1) =
      (p : ℝ) ^ (a + 1) - 1 := by
    have h1 : (∑ x ∈ Finset.range (a + 1), ((p ^ x : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range (a + 1), (p : ℝ) ^ x := by
      apply Finset.sum_congr rfl; intro x _; push_cast; rfl
    rw [h1]
    exact geom_sum_mul (p : ℝ) (a + 1)
  rw [mul_div_assoc', le_div_iff₀ hp1pos]
  have hpow : ((p ^ a : ℕ) : ℝ) * (p : ℝ) = (p : ℝ) ^ (a + 1) := by push_cast; rw [pow_succ]
  linarith

private lemma sigma_mul_of_coprime {a b : ℕ} (hcop : a.Coprime b) :
    (∑ d ∈ (a * b).divisors, (d : ℝ)) =
      (∑ d ∈ a.divisors, (d : ℝ)) * (∑ d ∈ b.divisors, (d : ℝ)) := by
  have h1 : (∑ d ∈ (a * b).divisors, d) = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
    simpa [ArithmeticFunction.sigma_apply] using (@ArithmeticFunction.isMultiplicative_sigma 1).map_mul_of_coprime hcop
  have hR : ((∑ d ∈ (a * b).divisors, d : ℕ) : ℝ) =
      ((∑ d ∈ a.divisors, d : ℕ) : ℝ) * ((∑ d ∈ b.divisors, d : ℕ) : ℝ) := by exact_mod_cast h1
  simpa using hR

private lemma sigma_div_le_prod :
    ∀ k : ℕ, k ≠ 0 →
      (∑ d ∈ k.divisors, (d : ℝ)) ≤ (k : ℝ) * ∏ p ∈ k.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk0
    by_cases h1 : k = 1
    · subst h1; simp
    · let p := k.minFac
      have hp : p.Prime := Nat.minFac_prime h1
      let a := k.factorization p
      have hpdvd : p ∣ k := Nat.minFac_dvd k
      have ha_pos : 0 < a := hp.factorization_pos_of_dvd hk0 hpdvd
      have hpa_dvd : p ^ a ∣ k := Nat.ordProj_dvd k p
      obtain ⟨m, hm⟩ := hpa_dvd
      have hm0 : m ≠ 0 := by
        intro hm0; rw [hm0, mul_zero] at hm; exact hk0 hm
      have hp_ndvd_m : ¬ p ∣ m := by
        intro hpm
        have hpa1 : p ^ (a + 1) ∣ k := by
          rcases hpm with ⟨r, rfl⟩
          exact ⟨r, by rw [hm, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization hk0).mp hpa1
        omega
      have hcop : (p ^ a).Coprime m := (hp.coprime_iff_not_dvd.mpr hp_ndvd_m).pow_left a
      have hpa_gt1 : 1 < p ^ a := one_lt_pow₀ hp.one_lt ha_pos.ne'
      have hm_lt : m < k := by
        have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
        rw [hm]; exact lt_mul_of_one_lt_left hmpos hpa_gt1
      have hpf : k.primeFactors = insert p m.primeFactors := by
        rw [hm, Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) hm0,
          Nat.primeFactors_pow p ha_pos.ne', hp.primeFactors]
        simp
      have hp_nmem : p ∉ m.primeFactors := by
        intro hmem; exact hp_ndvd_m (Nat.dvd_of_mem_primeFactors hmem)
      rw [hm, sigma_mul_of_coprime hcop, ← hm, hpf, Finset.prod_insert hp_nmem]
      have hsp := sigma_prime_pow_le (a := a) hp
      have hsm := ih m hm_lt hm0
      have hm_cast : (k : ℝ) = ((p ^ a : ℕ) : ℝ) * (m : ℝ) := by rw [hm]; push_cast; rfl
      rw [hm_cast]
      have hnn1 : 0 ≤ (m : ℝ) * ∏ q ∈ m.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) := by
        refine mul_nonneg (Nat.cast_nonneg m) (Finset.prod_nonneg fun q hq => ?_)
        have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt
        exact div_nonneg (by linarith) (by linarith)
      have hnn2 : 0 ≤ ∑ d ∈ (p ^ a).divisors, (d : ℝ) := Finset.sum_nonneg (fun d _ => Nat.cast_nonneg d)
      have hmul := mul_le_mul hsp hsm (Finset.sum_nonneg fun d _ => Nat.cast_nonneg d) (by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
        exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (by linarith)))
      linarith [hmul, show ((p ^ a : ℕ) : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) *
          ((m : ℝ) * ∏ q ∈ m.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) =
          ((p ^ a : ℕ) : ℝ) * (m : ℝ) *
            (((p : ℝ) / ((p : ℝ) - 1)) * ∏ q ∈ m.primeFactors, ((q : ℝ) / ((q : ℝ) - 1))) by ring]

private lemma prod_primeFactors_le_77_24 {k : ℕ} (hk1 : 1 ≤ k) (hk5040 : k ≤ 5040)
    (hmod6 : k % 6 ≠ 0) :
    ∏ p ∈ k.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 77 / 24 := by
  have hk0 : k ≠ 0 := by omega
  let S := k.primeFactors
  let Sbig := S.filter (fun p => 11 ≤ p)
  let Ssmall := S.filter (fun p => p < 11)
  have hdisj : Disjoint Ssmall Sbig := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega
  have hunion : S = Ssmall ∪ Sbig := by
    ext p
    simp only [Ssmall, Sbig, Finset.mem_union, Finset.mem_filter]
    have : p < 11 ∨ 11 ≤ p := lt_or_ge p 11
    tauto
  have hprod_split : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) =
      (∏ p ∈ Ssmall, ((p : ℝ) / ((p : ℝ) - 1))) * (∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1))) := by
    conv_lhs => rw [hunion]
    exact Finset.prod_union hdisj
  have hprod_le_k : ∏ p ∈ S, p ≤ k := by
    have hdvd : ∏ p ∈ S, p ∣ k := Nat.prod_primeFactors_dvd k
    exact Nat.le_of_dvd (by omega) hdvd
  have hbig_pow : 11 ^ Sbig.card ≤ ∏ p ∈ Sbig, p := by
    calc
      11 ^ Sbig.card = ∏ _p ∈ Sbig, 11 := by simp
      _ ≤ ∏ p ∈ Sbig, p := Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2)
  have hbig_prod_le : ∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (11 / 10 : ℝ) ^ Sbig.card := by
    calc
      ∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1))
          ≤ ∏ _p ∈ Sbig, (11 / 10 : ℝ) := by
            apply Finset.prod_le_prod
            · intro p hp
              have hp11 : 11 ≤ p := (Finset.mem_filter.mp hp).2
              have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 1 < p)
              positivity
            · intro p hp
              have hp11 : (11 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
              rw [div_le_div_iff₀ (by linarith) (by norm_num)]
              linarith
      _ = (11 / 10 : ℝ) ^ Sbig.card := by rw [Finset.prod_const]
  have hbig_card_le3 : Sbig.card ≤ 3 := by
    have h1 : ∏ p ∈ Sbig, p ≤ ∏ p ∈ S, p :=
      Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
    by_contra h4
    have hge4 : 4 ≤ Sbig.card := by omega
    have hp4 : 11 ^ 4 ≤ 11 ^ Sbig.card := Nat.pow_le_pow_right (by decide) hge4
    have h14641 : 11 ^ 4 = 14641 := by norm_num
    omega
  have hsmall_sub : Ssmall ⊆ ({2, 3, 5, 7} : Finset ℕ) := by
    intro p hp
    have hmem := Finset.mem_filter.mp hp
    have hpP : p.Prime := Nat.prime_of_mem_primeFactors hmem.1
    have hlt11 : p < 11 := hmem.2
    have hge2 : 2 ≤ p := hpP.two_le
    interval_cases p <;> (try norm_num at hpP) <;> simp
  have one_le_prod_real : ∀ (U : Finset ℕ) (f : ℕ → ℝ), (∀ x ∈ U, 1 ≤ f x) → 1 ≤ ∏ x ∈ U, f x := by
    intro U f hf
    induction U using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have h1 : 1 ≤ f a := hf a (Finset.mem_cons_self a s)
      have h2 : 1 ≤ ∏ x ∈ s, f x := ih (fun x hx => hf x (Finset.mem_cons_of_mem hx))
      nlinarith
  have hsmall_le : ∀ T : Finset ℕ, Ssmall ⊆ T → (∀ p ∈ T, 2 ≤ p) →
      ∏ p ∈ Ssmall, ((p : ℝ) / ((p : ℝ) - 1)) ≤ ∏ p ∈ T, ((p : ℝ) / ((p : ℝ) - 1)) := by
    intro T hsub hT
    rw [← Finset.prod_sdiff hsub]
    have hge1 : 1 ≤ ∏ p ∈ T \ Ssmall, ((p : ℝ) / ((p : ℝ) - 1)) := by
      apply one_le_prod_real
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hT p (Finset.mem_sdiff.mp hp).1
      rw [one_le_div (by linarith)]
      linarith
    have hnn : 0 ≤ ∏ p ∈ Ssmall, ((p : ℝ) / ((p : ℝ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hT p (hsub hp)
      exact div_nonneg (by linarith) (by linarith)
    nlinarith
  have hdiv23 : ¬ (2 ∈ Ssmall ∧ 3 ∈ Ssmall) := by
    rintro ⟨h2, h3⟩
    have d2 : k % 2 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h2).1)
    have d3 : k % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp h3).1)
    omega
  rw [hprod_split]
  by_cases h2 : 2 ∈ Ssmall
  · have h3 : 3 ∉ Ssmall := fun h => hdiv23 ⟨h2, h⟩
    have hsub257 : Ssmall ⊆ ({2, 5, 7} : Finset ℕ) := by
      intro p hp
      have h4 := hsmall_sub hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
      rcases h4 with rfl | rfl | rfl | rfl
      · left; rfl
      · exact (h3 hp).elim
      · right; left; rfl
      · right; right; rfl
    have hcard_cases : Sbig.card ≤ 1 ∨ Sbig.card = 2 ∨ Sbig.card = 3 := by omega
    rcases hcard_cases with hc1 | hc2 | hc3
    · have hs := hsmall_le {2, 5, 7} hsub257 (by decide)
      have hb : (11 / 10 : ℝ) ^ Sbig.card ≤ 11 / 10 := by
        have h1 : (11 / 10 : ℝ) ^ Sbig.card ≤ (11 / 10 : ℝ) ^ 1 :=
          pow_le_pow_right₀ (by norm_num) hc1
        simpa using h1
      have hval : ∏ p ∈ ({2, 5, 7} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = 35 / 12 := by norm_num
      rw [hval] at hs
      have h1 : ∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 11 / 10 := hbig_prod_le.trans hb
      have hnn : 0 ≤ ∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg (fun p hp => by
          have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 1 < p)
          positivity)
      nlinarith
    · have hnot57 : ¬ (5 ∈ Ssmall ∧ 7 ∈ Ssmall) := by
        rintro ⟨h5, h7⟩
        have hsub_all : ({2, 5, 7} : Finset ℕ) ∪ Sbig ⊆ S := by
          intro p hp
          rcases Finset.mem_union.mp hp with hs | hb
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl | rfl
            · exact (Finset.mem_filter.mp h2).1
            · exact (Finset.mem_filter.mp h5).1
            · exact (Finset.mem_filter.mp h7).1
          · exact (Finset.mem_filter.mp hb).1
        have hd_257 : Disjoint ({2, 5, 7} : Finset ℕ) Sbig := by
          rw [Finset.disjoint_left]
          intro p hp hp2
          have h11 := (Finset.mem_filter.mp hp2).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          omega
        have hle_prod : (∏ p ∈ ({2, 5, 7} : Finset ℕ), p) * (∏ p ∈ Sbig, p) ≤ ∏ p ∈ S, p := by
          rw [← Finset.prod_union hd_257]
          exact Finset.prod_le_prod_of_subset_of_one_le' hsub_all (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
        have h70 : ∏ p ∈ ({2, 5, 7} : Finset ℕ), p = 70 := by decide
        rw [h70] at hle_prod
        rw [hc2] at hbig_pow
        omega
      have hs : ∏ p ∈ Ssmall, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 5 / 2 := by
        by_cases h5 : 5 ∈ Ssmall
        · have h7 : 7 ∉ Ssmall := fun h => hnot57 ⟨h5, h⟩
          have hsub25 : Ssmall ⊆ ({2, 5} : Finset ℕ) := by
            intro p hp
            have h3' := hsub257 hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h3' ⊢
            rcases h3' with rfl | rfl | rfl
            · left; rfl
            · right; rfl
            · exact (h7 hp).elim
          have h := hsmall_le {2, 5} hsub25 (by decide)
          have hval : ∏ p ∈ ({2, 5} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = 5 / 2 := by norm_num
          linarith
        · have hsub27 : Ssmall ⊆ ({2, 7} : Finset ℕ) := by
            intro p hp
            have h3' := hsub257 hp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h3' ⊢
            rcases h3' with rfl | rfl | rfl
            · left; rfl
            · exact (h5 hp).elim
            · right; rfl
          have h := hsmall_le {2, 7} hsub27 (by decide)
          have hval : ∏ p ∈ ({2, 7} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = 7 / 3 := by norm_num
          linarith
      rw [hc2] at hbig_prod_le
      have hnn : 0 ≤ ∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg (fun p hp => by
          have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 1 < p)
          positivity)
      nlinarith
    · have hnot5 : 5 ∉ Ssmall := by
        intro h5
        have hsub_all : ({2, 5} : Finset ℕ) ∪ Sbig ⊆ S := by
          intro p hp
          rcases Finset.mem_union.mp hp with hs | hb
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact (Finset.mem_filter.mp h2).1
            · exact (Finset.mem_filter.mp h5).1
          · exact (Finset.mem_filter.mp hb).1
        have hd_25 : Disjoint ({2, 5} : Finset ℕ) Sbig := by
          rw [Finset.disjoint_left]
          intro p hp hp2
          have h11 := (Finset.mem_filter.mp hp2).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          omega
        have hle_prod : (∏ p ∈ ({2, 5} : Finset ℕ), p) * (∏ p ∈ Sbig, p) ≤ ∏ p ∈ S, p := by
          rw [← Finset.prod_union hd_25]
          exact Finset.prod_le_prod_of_subset_of_one_le' hsub_all (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
        have h10 : ∏ p ∈ ({2, 5} : Finset ℕ), p = 10 := by decide
        rw [h10] at hle_prod
        rw [hc3] at hbig_pow
        omega
      have hnot7 : 7 ∉ Ssmall := by
        intro h7
        have hsub_all : ({2, 7} : Finset ℕ) ∪ Sbig ⊆ S := by
          intro p hp
          rcases Finset.mem_union.mp hp with hs | hb
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact (Finset.mem_filter.mp h2).1
            · exact (Finset.mem_filter.mp h7).1
          · exact (Finset.mem_filter.mp hb).1
        have hd_27 : Disjoint ({2, 7} : Finset ℕ) Sbig := by
          rw [Finset.disjoint_left]
          intro p hp hp2
          have h11 := (Finset.mem_filter.mp hp2).2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp
          omega
        have hle_prod : (∏ p ∈ ({2, 7} : Finset ℕ), p) * (∏ p ∈ Sbig, p) ≤ ∏ p ∈ S, p := by
          rw [← Finset.prod_union hd_27]
          exact Finset.prod_le_prod_of_subset_of_one_le' hsub_all (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_le)
        have h14 : ∏ p ∈ ({2, 7} : Finset ℕ), p = 14 := by decide
        rw [h14] at hle_prod
        rw [hc3] at hbig_pow
        omega
      have hsub2 : Ssmall ⊆ ({2} : Finset ℕ) := by
        intro p hp
        have h3' := hsub257 hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at h3' ⊢
        rcases h3' with rfl | rfl | rfl
        · rfl
        · exact (hnot5 hp).elim
        · exact (hnot7 hp).elim
      have hs := hsmall_le {2} hsub2 (by decide)
      have hval : ∏ p ∈ ({2} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = 2 := by norm_num
      rw [hval] at hs
      rw [hc3] at hbig_prod_le
      have hnn : 0 ≤ ∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1)) :=
        Finset.prod_nonneg (fun p hp => by
          have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 1 < p)
          positivity)
      nlinarith
  · have hsub357 : Ssmall ⊆ ({3, 5, 7} : Finset ℕ) := by
      intro p hp
      have h4 := hsmall_sub hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h4 ⊢
      rcases h4 with rfl | rfl | rfl | rfl
      · exact (h2 hp).elim
      · left; rfl
      · right; left; rfl
      · right; right; rfl
    have hs := hsmall_le {3, 5, 7} hsub357 (by decide)
    have hval : ∏ p ∈ ({3, 5, 7} : Finset ℕ), ((p : ℝ) / ((p : ℝ) - 1)) = 35 / 16 := by norm_num
    rw [hval] at hs
    have hb : (11 / 10 : ℝ) ^ Sbig.card ≤ (11 / 10 : ℝ) ^ 3 :=
      pow_le_pow_right₀ (by norm_num) hbig_card_le3
    have h1 : ∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (11 / 10 : ℝ) ^ 3 := hbig_prod_le.trans hb
    have hnn : 0 ≤ ∏ p ∈ Sbig, ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg (fun p hp => by
        have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (by have := (Finset.mem_filter.mp hp).2; omega : 1 < p)
        positivity)
    nlinarith

private lemma harmonicCyclic_eq_harmonic (n : ℕ) :
    harmonicCyclic n = harmonic n := by
  unfold harmonicCyclic harmonic
  apply Finset.sum_congr rfl
  intro k _
  simp [one_div]

private lemma lagarias_ge_1024_of_not_mod6 {k : ℕ} (hk1024 : 1024 ≤ k) (hk5040 : k ≤ 5040)
    (hmod6 : k % 6 ≠ 0) :
    (∑ d ∈ k.divisors, (d : ℝ)) ≤
      (harmonicCyclic k : ℝ) +
        Real.exp (harmonicCyclic k : ℝ) * Real.log (harmonicCyclic k : ℝ) := by
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hH_eq : (harmonicCyclic k : ℝ) = (harmonic k : ℝ) := by rw [harmonicCyclic_eq_harmonic]
  have hγ_lt : Real.eulerMascheroniConstant < (harmonic k : ℝ) - Real.log k := by
    simpa [Real.eulerMascheroniSeq', hk_ne] using Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' k
  have hhalf_lt : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hH_gt : Real.log k + 1 / 2 < (harmonic k : ℝ) := by linarith
  have hlog2 : (693147 : ℝ) / 1000000 < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogk : (693147 : ℝ) / 100000 < Real.log (k : ℝ) := by
    have h210 : (2 : ℝ) ^ 10 ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ^ 10 ≤ k)
    have h1 : Real.log ((2 : ℝ) ^ 10) ≤ Real.log (k : ℝ) := Real.log_le_log (by positivity) h210
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hH_ge74 : (74 / 10 : ℝ) ≤ (harmonic k : ℝ) := by linarith
  have hlogH : (198 / 100 : ℝ) ≤ Real.log (harmonic k : ℝ) := by
    have h1 : Real.log (74 / 10 : ℝ) ≤ Real.log (harmonic k : ℝ) := Real.log_le_log (by norm_num) hH_ge74
    have h2 : Real.log (74 / 10 : ℝ) = 2 * Real.log 2 + Real.log (37 / 20 : ℝ) := by
      rw [show (74 / 10 : ℝ) = (2 : ℝ) ^ (2 : ℕ) * (37 / 20) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      norm_num
    have h3 : (2 * (37 / 20 - 1) / (37 / 20 + 1) : ℝ) ≤ Real.log (37 / 20 : ℝ) :=
      two_mul_sub_div_add_le_log (by norm_num)
    linarith
  have hexp_half : (79 / 48 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
    have hs := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at hs
    linarith
  have hexpH : (79 / 48 : ℝ) * (k : ℝ) ≤ Real.exp (harmonic k : ℝ) := by
    have h1 : Real.exp (Real.log k + 1 / 2) ≤ Real.exp (harmonic k : ℝ) :=
      Real.exp_le_exp.mpr hH_gt.le
    rw [Real.exp_add, Real.exp_log hk_pos] at h1
    nlinarith
  have hsig_le : (∑ d ∈ k.divisors, (d : ℝ)) ≤ (77 / 24 : ℝ) * (k : ℝ) := by
    have h1 := sigma_div_le_prod k hk_ne
    have h2 := prod_primeFactors_le_77_24 (by omega) hk5040 hmod6
    nlinarith
  have hH_nn : (0 : ℝ) ≤ (harmonic k : ℝ) := by linarith
  have hprod_le : (77 / 24 : ℝ) * (k : ℝ) ≤ Real.exp (harmonic k : ℝ) * Real.log (harmonic k : ℝ) := by
    have h1 : ((79 / 48 : ℝ) * (k : ℝ)) * (198 / 100 : ℝ) ≤
        Real.exp (harmonic k : ℝ) * Real.log (harmonic k : ℝ) :=
      mul_le_mul hexpH hlogH (by norm_num) (Real.exp_pos _).le
    linarith
  rw [hH_eq]
  linarith

theorem OMA.solution : OMA.R_oeis_a308033_R1.H3 := by
  intro k hk1 hk5040
  by_cases h1 : k = 1
  · subst h1
    simp [harmonicCyclic]
  · by_cases hbranch : k < 1024 ∨ k % 6 = 0
    · have hk2 : 2 ≤ k := by omega
      have hchk : checkStep k (hLo k) = true := checkStep_all k hk2 hk5040
      have hcond : (k < 1024 || k % 6 == 0) = true := by
        rcases hbranch with hlt | hm6
        · simp [hlt]
        · simp [hm6]
      unfold checkStep at hchk
      rw [hcond, if_pos rfl] at hchk
      have hnat : sigmaFast k * 100000000 ≤
          hLo k * 10 + expLoScaled (hLo k) * logLoScaled (hLo k) :=
        of_decide_eq_true hchk
      have hLo_ge : 10000000 ≤ hLo k := by
        have hmono : ∀ n, 1 ≤ n → 10000000 ≤ hLo n := by
          intro n hn
          induction n with
          | zero => omega
          | succ m ih =>
            by_cases hm : m = 0
            · subst hm; simp [hLo]
            · have := ih (by omega); simp only [hLo]; exact le_trans this (Nat.le_add_right _ _)
        exact hmono k hk1
      have hH_ge : (hLo k : ℝ) / 10000000 ≤ (harmonicCyclic k : ℝ) := hLo_le_harmonic k
      have hH_pos : (0 : ℝ) < (hLo k : ℝ) / 10000000 := by
        have : (10000000 : ℝ) ≤ (hLo k : ℝ) := by exact_mod_cast hLo_ge
        linarith
      have hexp : (expLoScaled (hLo k) : ℝ) / 10000 ≤ Real.exp (harmonicCyclic k : ℝ) :=
        (expLoScaled_le (hLo k)).trans (Real.exp_le_exp.mpr hH_ge)
      have hlog : (logLoScaled (hLo k) : ℝ) / 10000 ≤ Real.log (harmonicCyclic k : ℝ) :=
        (logLoScaled_le hLo_ge).trans (Real.log_le_log hH_pos hH_ge)
      have hsig : (∑ d ∈ k.divisors, (d : ℝ)) ≤ (sigmaFast k : ℝ) := by
        have h : ((∑ d ∈ k.divisors, d : ℕ) : ℝ) ≤ (sigmaFast k : ℝ) := by
          exact_mod_cast sum_divisors_le_sigmaFast hk1 hk5040
        simpa using h
      have hnatR : (sigmaFast k : ℝ) ≤
          (hLo k : ℝ) / 10000000 +
            ((expLoScaled (hLo k) : ℝ) / 10000) * ((logLoScaled (hLo k) : ℝ) / 10000) := by
        have hR : (sigmaFast k : ℝ) * 100000000 ≤
            (hLo k : ℝ) * 10 + (expLoScaled (hLo k) : ℝ) * (logLoScaled (hLo k) : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hprod : ((expLoScaled (hLo k) : ℝ) / 10000) * ((logLoScaled (hLo k) : ℝ) / 10000) ≤
          Real.exp (harmonicCyclic k : ℝ) * Real.log (harmonicCyclic k : ℝ) :=
        mul_le_mul hexp hlog (by positivity) (Real.exp_pos _).le
      linarith
    · push Not at hbranch
      exact lagarias_ge_1024_of_not_mod6 hbranch.1 hk5040 hbranch.2
