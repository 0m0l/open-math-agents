import OMAStatements.S_mo_277967

-- Problem: mo-277967 (statement written in this run, statements/mo-277967.lean)
-- Credit: @julianibarz

open scoped BigOperators
open Set intervalIntegral Filter

namespace OMA.Mo277967

-- Average the exponential potential over the next sample and choose a point at most the average bound.
lemma sampleStep {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ) (B : ℝ)
    (hB : 1 ≤ B) (hg : ∀ i, Continuous (g i))
    (hb : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |g i x| ≤ B)
    (hm : ∀ i, 1 / 8 ≤ ∫ x in (0 : ℝ)..1, g i x)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ x ∈ Ioc (0 : ℝ) 1,
      (∑ i, w i * Real.exp (-(1 / (32 * B ^ 2)) * g i x)) ≤
        (∑ i, w i) * Real.exp (-(1 / (32 * B ^ 2)) * (3 / 32)) := by
  classical
  let l : ℝ := 1 / (32 * B ^ 2)
  have hl : 0 < l := by dsimp [l]; positivity
  have hlB : l * B ^ 2 = 1 / 32 := by
    dsimp [l]
    field_simp
  have hsmall : l * B ≤ 1 := by
    have hsq : B ≤ B ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hsq hl.le]
  have hsingle (i : ι) :
      (∫ x in (0 : ℝ)..1, Real.exp (-l * g i x)) ≤ Real.exp (-l * (3 / 32)) := by
    have hcont : Continuous (fun x => Real.exp (-l * g i x)) := by fun_prop
    have hpoly : Continuous (fun x => 1 + -l * g i x + l ^ 2 * B ^ 2) := by fun_prop
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, 1 + -l * g i x + l ^ 2 * B ^ 2 := by
        apply integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1) (hpoly.intervalIntegrable 0 1)
        intro x hx
        have ha : |-l * g i x| ≤ l * B := by
          rw [abs_mul, abs_neg, abs_of_pos hl]
          exact mul_le_mul_of_nonneg_left (hb i x hx) hl.le
        have hh := (le_abs_self (Real.exp (-l * g i x) - 1 - (-l * g i x))).trans
          (Real.abs_exp_sub_one_sub_id_le (ha.trans hsmall))
        have hs : (-l * g i x) ^ 2 ≤ l ^ 2 * B ^ 2 := by
          calc
            _ = |-l * g i x| ^ 2 := (sq_abs _).symm
            _ ≤ (l * B) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ha 2
            _ = _ := by ring
        linarith
      _ = 1 + -l * (∫ x in (0 : ℝ)..1, g i x) + l ^ 2 * B ^ 2 := by
        have hmul : Continuous (fun x => -l * g i x) := by fun_prop
        have hadd : Continuous (fun x => 1 + -l * g i x) := continuous_const.add hmul
        rw [integral_add (hadd.intervalIntegrable 0 1)
          (continuous_const.intervalIntegrable 0 1), integral_add (continuous_const.intervalIntegrable 0 1)
          (hmul.intervalIntegrable 0 1), integral_const_mul]
        simp
      _ ≤ 1 + -l * (3 / 32) := by
        have hmul := mul_le_mul_of_nonneg_left (hm i) hl.le
        nlinarith [congrArg (fun y : ℝ => l * y) hlB]
      _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp (-l * (3 / 32))
  let F : ℝ → ℝ := fun x => ∑ i, w i * Real.exp (-l * g i x)
  let K : ℝ := (∑ i, w i) * Real.exp (-l * (3 / 32))
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hbound : (∫ x in (0 : ℝ)..1, F x) ≤ K := by
    dsimp [F, K]
    rw [integral_finsetSum, Finset.sum_mul]
    · exact Finset.sum_le_sum fun i _ => by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hsingle i) (hw i)
    · intro i _
      exact (show Continuous (fun x => w i * Real.exp (-l * g i x)) by fun_prop).intervalIntegrable 0 1
  change ∃ x ∈ Ioc (0 : ℝ) 1, F x ≤ K
  by_contra! h
  have hp : 0 < ∫ x in (0 : ℝ)..1, F x - K := by
    apply intervalIntegral.integral_pos
    · exact zero_lt_one
    · exact hF.sub continuous_const |>.continuousOn
    · intro x hx
      exact (sub_pos.mpr (h x hx)).le
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, sub_pos.mpr (h 1 ⟨zero_lt_one, le_rfl⟩)⟩
  rw [integral_sub (hF.intervalIntegrable 0 1) (continuous_const.intervalIntegrable 0 1), integral_const] at hp
  simp at hp
  linarith

lemma chooseSamples {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ) (B : ℝ)
    (hB : 1 ≤ B) (hg : ∀ i, Continuous (g i))
    (hb : ∀ i x, x ∈ Icc (0 : ℝ) 1 → |g i x| ≤ B)
    (hm : ∀ i, 1 / 8 ≤ ∫ x in (0 : ℝ)..1, g i x)
    (m : ℕ) :
    ∃ x : Fin m → ℝ, (∀ j, x j ∈ Ioc (0 : ℝ) 1) ∧
      (∑ i, Real.exp (-(1 / (32 * B ^ 2)) * ∑ j, g i (x j))) ≤
        (Fintype.card ι : ℝ) * Real.exp (-(1 / (32 * B ^ 2)) * (3 / 32) * m) := by
  classical
  let l : ℝ := 1 / (32 * B ^ 2)
  induction m with
  | zero =>
    refine ⟨Fin.elim0, (fun j => j.elim0), ?_⟩
    simp
  | succ m ih =>
    obtain ⟨x, hx, hsum⟩ := ih
    let w : ι → ℝ := fun i => Real.exp (-l * ∑ j, g i (x j))
    obtain ⟨y, hy, hstep⟩ := sampleStep g B hB hg hb hm w fun i => (Real.exp_pos _).le
    refine ⟨Fin.cons y x, Fin.cases hy hx, ?_⟩
    calc
      _ = ∑ i, w i * Real.exp (-l * g i y) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, w, ← Real.exp_add]
        congr 1
        ring
      _ ≤ (∑ i, w i) * Real.exp (-l * (3 / 32)) := hstep
      _ ≤ _ := by
        calc
          _ ≤ ((Fintype.card ι : ℝ) * Real.exp (-l * (3 / 32) * m)) *
              Real.exp (-l * (3 / 32)) :=
            mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
          _ = _ := by
            rw [mul_assoc, ← Real.exp_add, Nat.cast_succ]
            congr 2
            ring


noncomputable def dyadic (j : ℕ) : ℝ := (1 / 2) ^ j

noncomputable def wave (k : ℕ) (t x : ℝ) : ℝ :=
  ∑ j : Fin (k + 1), Real.sin (dyadic j * x * t)

lemma dyadic_pos (j : ℕ) : 0 < dyadic j := by
  unfold dyadic
  positivity

lemma dyadic_le_one (j : ℕ) : dyadic j ≤ 1 := by
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma wave_cont (k : ℕ) (t : ℝ) : Continuous (wave k t) := by
  unfold wave
  fun_prop

lemma wave_abs (k : ℕ) (t x : ℝ) : |wave k t x| ≤ (k + 1 : ℕ) := by
  unfold wave
  calc
    _ ≤ ∑ j : Fin (k + 1), |Real.sin (dyadic j * x * t)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin (k + 1), (1 : ℝ) :=
      Finset.sum_le_sum fun _ _ => Real.abs_sin_le_one _
    _ = _ := by simp

lemma dyadic_cover (k : ℕ) (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 2 ^ (k + 1)) :
    ∃ j : Fin (k + 1), 1 ≤ dyadic j * t ∧ dyadic j * t ≤ 2 := by
  induction k with
  | zero =>
    exact ⟨0, by simpa [dyadic] using ht, by simpa [dyadic] using ht'⟩
  | succ k ih =>
    by_cases h : t ≤ 2 ^ (k + 1)
    · obtain ⟨j, h₁, h₂⟩ := ih h
      exact ⟨j.castSucc, h₁, h₂⟩
    · have he : dyadic (k + 1) * t = t / (2 : ℝ) ^ (k + 1) := by
        simp [dyadic, div_eq_mul_inv, mul_comm]
      refine ⟨Fin.last (k + 1), ?_, ?_⟩
      · change 1 ≤ dyadic (k + 1) * t
        rw [he, le_div_iff₀ (by positivity), one_mul]
        exact le_of_not_ge h
      · change dyadic (k + 1) * t ≤ 2
        rw [he, div_le_iff₀ (by positivity), ← pow_succ']
        exact ht'

lemma meanSine (s : ℝ) (hs : 0 < s) :
    (∫ x in (0 : ℝ)..1, Real.sin (s * x)) = (1 - Real.cos s) / s := by
  rw [integral_comp_mul_left (f := Real.sin) hs.ne', mul_zero, mul_one, integral_sin,
    Real.cos_zero, div_eq_inv_mul, smul_eq_mul]

lemma meanSine_lower (s : ℝ) (h₁ : 1 ≤ s) (h₂ : s ≤ 2) :
    1 / 8 ≤ (1 - Real.cos s) / s := by
  have hs : 0 < s := by linarith
  have hcos : Real.cos s ≤ Real.cos (Real.pi / 4) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_gt_three])
      (by linarith [Real.pi_lt_four])
  rw [Real.cos_pi_div_four] at hcos
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsr := Real.sqrt_nonneg 2
  rw [le_div_iff₀ hs]
  nlinarith [sq_nonneg (Real.sqrt 2 - (3 / 2 : ℝ))]

-- The average of every dyadic scale is nonnegative, and one scale contributes at least one eighth.
lemma wave_mean (k : ℕ) (t : ℝ) (ht : 1 ≤ t) (ht' : t ≤ 2 ^ (k + 1)) :
    1 / 8 ≤ ∫ x in (0 : ℝ)..1, wave k t x := by
  have hpositive (j : Fin (k + 1)) : 0 < dyadic j * t :=
    mul_pos (dyadic_pos _) (by linarith)
  have heq (j : Fin (k + 1)) :
      (∫ x in (0 : ℝ)..1, Real.sin (dyadic j * x * t)) =
        (1 - Real.cos (dyadic j * t)) / (dyadic j * t) := by
    simp only [mul_right_comm (dyadic (j : ℕ)) _ t]
    exact meanSine _ (hpositive j)
  unfold wave
  rw [integral_finsetSum]
  · simp only [heq]
    obtain ⟨j, h₁, h₂⟩ := dyadic_cover k t ht ht'
    exact (meanSine_lower _ h₁ h₂).trans
      (Finset.single_le_sum (f := fun i : Fin (k + 1) =>
        (1 - Real.cos (dyadic i * t)) / (dyadic i * t))
        (fun i _ => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (hpositive i).le)
        (Finset.mem_univ j))
  · intro j _
    exact (show Continuous (fun x => Real.sin (dyadic (j : ℕ) * x * t)) by fun_prop).intervalIntegrable 0 1

lemma dyadic_sum (k : ℕ) : (∑ j : Fin (k + 1), dyadic j) ≤ 2 := by
  induction k with
  | zero => norm_num [dyadic]
  | succ k ih =>
    rw [Fin.sum_univ_succ]
    have he : (∑ i : Fin (k + 1), dyadic (i.succ : ℕ)) =
        (∑ i : Fin (k + 1), dyadic i) * (1 / 2) := by
      rw [Finset.sum_mul]
      simp [dyadic, pow_succ]
    rw [he]
    simp only [Fin.val_zero, dyadic, pow_zero] at *
    linarith

lemma wave_lip (k : ℕ) (s t x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
    |wave k s x - wave k t x| ≤ 2 * |s - t| := by
  unfold wave
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j : Fin (k + 1), |Real.sin (dyadic j * x * s) - Real.sin (dyadic j * x * t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (k + 1), dyadic j * |s - t| := by
      apply Finset.sum_le_sum
      intro j _
      have hp := (dyadic_pos j).le
      calc
        _ ≤ |dyadic j * x * s - dyadic j * x * t| := Real.abs_sin_sub_sin_le _ _
        _ = dyadic j * x * |s - t| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg (mul_nonneg hp hx.1.le)]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right hp hx.2) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (dyadic_sum k) (abs_nonneg _)


noncomputable def gridTime {k : ℕ} (i : Fin (128 * 2 ^ (k + 1))) : ℝ :=
  max 2 ((i : ℕ) / 128 : ℝ)

lemma grid_upper {k : ℕ} (i : Fin (128 * 2 ^ (k + 1))) :
    gridTime i ≤ (2 : ℝ) ^ (k + 1) := by
  have hi : (i : ℕ) < 128 * 2 ^ (k + 1) := i.isLt
  have hcast : ((i : ℕ) : ℝ) < 128 * 2 ^ (k + 1) := by exact_mod_cast hi
  refine max_le ?_ ((div_le_iff₀ (by norm_num : (0 : ℝ) < 128)).2 (by linarith))
  rw [pow_succ]
  have hp : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  linarith

lemma grid_near (k : ℕ) (t : ℝ) (ht : 2 ≤ t) (ht' : t < (2 : ℝ) ^ (k + 1)) :
    ∃ i : Fin (128 * 2 ^ (k + 1)), |t - gridTime i| ≤ 1 / 128 := by
  have hnon : (0 : ℝ) ≤ 128 * t := by linarith
  have hi : ⌊128 * t⌋₊ < 128 * 2 ^ (k + 1) := by
    apply (Nat.floor_lt hnon).2
    push_cast
    linarith
  refine ⟨⟨⌊128 * t⌋₊, hi⟩, ?_⟩
  have hle := Nat.floor_le hnon
  have hlt := Nat.lt_floor_add_one (128 * t)
  change |t - max 2 ((⌊128 * t⌋₊ : ℝ) / 128)| ≤ 1 / 128
  rw [abs_of_nonneg (sub_nonneg.mpr (max_le ht (by linarith)))]
  have hmax : (⌊128 * t⌋₊ : ℝ) / 128 ≤ max 2 ((⌊128 * t⌋₊ : ℝ) / 128) :=
    le_max_right _ _
  linarith

def sampleCount (k : ℕ) : ℕ := 8192 * (k + 1) ^ 3

lemma sampleCount_ge (k : ℕ) : 32 ≤ sampleCount k := by
  have hp : 1 ≤ (k + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
  unfold sampleCount
  omega

-- A finite grid controls the entire interval by the Lipschitz bound on each sampled wave.
lemma counterexampleSamples (k : ℕ) :
    ∃ x : Fin (sampleCount k) → ℝ,
      (∀ j, x j ∈ Ioc (0 : ℝ) 1) ∧
      ∀ t : ℝ, 2 ≤ t → t < (2 : ℝ) ^ (k + 1) →
        (sampleCount k : ℝ) / 32 + (sampleCount k : ℝ) / 64 ≤
          ∑ j, wave k t (x j) := by
  let B : ℝ := (k + 1 : ℕ)
  let l : ℝ := 1 / (32 * B ^ 2)
  let m := sampleCount k
  have hB : 1 ≤ B := by
    change (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)
    exact_mod_cast (show 1 ≤ k + 1 by omega)
  have hl : 0 < l := by dsimp [l]; positivity
  have hm : (m : ℝ) = 8192 * B ^ 3 := by simp [m, sampleCount, B]
  let g : Fin (128 * 2 ^ (k + 1)) → ℝ → ℝ := fun i => wave k (gridTime i)
  obtain ⟨x, hx, hpot⟩ := chooseSamples g B hB
    (fun i => wave_cont k (gridTime i)) (fun i z _ => wave_abs k (gridTime i) z)
    (fun i => wave_mean k _ ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
       (grid_upper i)) m
  have hlm : l * m / 32 = 8 * B := by
    rw [hm]
    dsimp [l]
    have hB0 : B ≠ 0 := by positivity
    field_simp
    norm_num
  have hcard : (Fintype.card (Fin (128 * 2 ^ (k + 1))) : ℝ) ≤ Real.exp (l * m / 32) := by
    rw [hlm, Fintype.card_fin]
    push_cast
    calc
      128 * (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ ((k + 1) + 7) := by
        rw [pow_add]
        norm_num
        ring
      _ ≤ Real.exp 1 ^ ((k + 1) + 7) := by
        apply pow_le_pow_left₀ (by norm_num)
        exact (by simpa only [one_add_one_eq_two] using Real.add_one_le_exp (1 : ℝ))
      _ ≤ Real.exp (8 * B) := by
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        dsimp [B]
        push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k]
  have hgrid (i : Fin (128 * 2 ^ (k + 1))) : (m : ℝ) / 16 ≤ ∑ j, g i (x j) := by
    have hs : Real.exp (-l * ∑ j, g i (x j)) ≤ Real.exp (-l * (m / 16)) := calc
      _ ≤ ∑ i, Real.exp (-l * ∑ j, g i (x j)) :=
        Finset.single_le_sum (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i)
      _ ≤ _ := hpot
      _ ≤ Real.exp (l * m / 32) * Real.exp (-l * (3 / 32) * m) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
    have hs' := Real.exp_le_exp.mp hs
    exact le_of_mul_le_mul_left (by linarith only [hs']) hl
  refine ⟨x, hx, ?_⟩
  intro t ht ht'
  obtain ⟨i, hi⟩ := grid_near k t ht ht'
  have hpoint (j : Fin m) : g i (x j) ≤ wave k t (x j) + 1 / 64 := by
    have hh := (le_abs_self (g i (x j) - wave k t (x j))).trans
      (wave_lip k (gridTime i) t (x j) (hx j))
    rw [abs_sub_comm] at hh
    linarith
  have hsum : (∑ j, g i (x j)) ≤ (∑ j, wave k t (x j)) + (m : ℝ) / 64 := by
    simpa [Finset.sum_add_distrib, div_eq_mul_inv] using
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => hpoint j)
  linarith [hgrid i]

lemma counterexample (k : ℕ) :
    ∃ a w : Fin (sampleCount k * (k + 1) + 1) → ℝ,
      OMA.S_mo_277967.Normalized a w ∧
      ∀ t : ℝ, 0 < t → t < (2 : ℝ) ^ (k + 1) →
        0 < OMA.S_mo_277967.sineSum a w t := by
  obtain ⟨x, hx, hlarge⟩ := counterexampleSamples k
  let m := sampleCount k
  let e := (finProdFinEquiv : Fin m × Fin (k + 1) ≃ Fin (m * (k + 1)))
  let a : Fin (m * (k + 1) + 1) → ℝ := Fin.cons 1 (fun _ => 32 / (m : ℝ))
  let w : Fin (m * (k + 1) + 1) → ℝ := Fin.cons 1 (fun i =>
    dyadic (e.symm i).2 * x (e.symm i).1)
  have hm : (32 : ℝ) ≤ m := by exact_mod_cast sampleCount_ge k
  have hm0 : (0 : ℝ) < m := by linarith
  have ha : 0 ≤ (32 : ℝ) / m := by positivity
  have ha' : (32 : ℝ) / m ≤ 1 := (div_le_iff₀ hm0).2 (by simpa using hm)
  have hw : ∀ i, 0 < w i ∧ w i ≤ 1 := by
    intro i
    refine Fin.cases (by simp [w]) (fun j => ?_) i
    simp only [w, Fin.cons_succ]
    exact ⟨mul_pos (dyadic_pos _) (hx _).1,
      (mul_le_of_le_one_right (dyadic_pos _).le (hx _).2).trans (dyadic_le_one _)⟩
  refine ⟨a, w, ⟨by simp [a], by simp [w], ?_, fun i => (hw i).1⟩, ?_⟩
  · intro i
    exact Fin.cases (by simp [a]) (fun j => by simpa [a] using And.intro ha ha') i
  · intro t ht ht'
    by_cases ht₂ : 2 ≤ t
    · have heq : OMA.S_mo_277967.sineSum a w t =
          Real.sin t + (32 / (m : ℝ)) * ∑ j, wave k t (x j) := by
        unfold OMA.S_mo_277967.sineSum
        rw [Fin.sum_univ_succ]
        simp only [a, w, Fin.cons_zero, Fin.cons_succ, one_mul, ← Finset.mul_sum]
        apply congrArg (fun v : ℝ => Real.sin t + (32 / (m : ℝ)) * v)
        rw [← e.sum_comp]
        simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, wave]
        rfl
      rw [heq]
      have hh := mul_le_mul_of_nonneg_left (hlarge t ht₂ ht') ha
      change (32 / (m : ℝ)) * ((m : ℝ) / 32 + (m : ℝ) / 64) ≤ _ at hh
      have he : (32 / (m : ℝ)) * ((m : ℝ) / 32 + (m : ℝ) / 64) = 3 / 2 := by
        field_simp
        ring
      rw [he] at hh
      linarith [Real.neg_one_le_sin t]
    · unfold OMA.S_mo_277967.sineSum
      rw [Fin.sum_univ_succ]
      simp only [a, w, Fin.cons_zero, one_mul]
      have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht
        (by linarith [Real.pi_gt_three])
      refine add_pos_of_pos_of_nonneg hsin (Finset.sum_nonneg fun j _ => ?_)
      change 0 ≤ (32 / (m : ℝ)) * Real.sin (w j.succ * t)
      apply mul_nonneg ha
      exact (Real.sin_pos_of_pos_of_lt_pi (mul_pos (hw _).1 ht)
        ((mul_le_of_le_one_left ht.le (hw _).2).trans_lt (by linarith [Real.pi_gt_three]))).le

lemma long_interval (C p : ℝ) (hC : 0 < C) :
    ∃ k : ℕ, C * ((sampleCount k * (k + 1) + 1 : ℕ) : ℝ) ^ p < (2 : ℝ) ^ (k + 1) := by
  obtain ⟨P, hP⟩ := exists_nat_ge p
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt (4 * P) (by norm_num : (1 : ℝ) < 2)
  have hev := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < (C * (8193 : ℝ) ^ P)⁻¹ by positivity))
  obtain ⟨k, hk⟩ := eventually_atTop.1 hev
  refine ⟨k, ?_⟩
  have hh := hk (k + 1) (by omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hcp : (0 : ℝ) < C * (8193 : ℝ) ^ P := by positivity
  have hgrowth : C * (8193 : ℝ) ^ P * ((k + 1 : ℕ) : ℝ) ^ (4 * P) <
      (2 : ℝ) ^ (k + 1) := by
    have h := (div_lt_iff₀ hpos).1 hh
    have h' := mul_lt_mul_of_pos_left h hcp
    rw [← mul_assoc, mul_inv_cancel₀ hcp.ne', one_mul] at h'
    exact h'
  have hb : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 1 by omega)
  have hn : ((sampleCount k * (k + 1) + 1 : ℕ) : ℝ) ≤ 8193 * ((k + 1 : ℕ) : ℝ) ^ 4 := by
    simp only [sampleCount, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have h4 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 4 := one_le_pow₀ (by simp)
    calc
      _ = 8192 * ((k : ℝ) + 1) ^ 4 + 1 := by ring
      _ ≤ _ := by linarith
  calc
    _ ≤ C * ((sampleCount k * (k + 1) + 1 : ℕ) : ℝ) ^ (P : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hbase : (1 : ℝ) ≤ ((sampleCount k * (k + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ sampleCount k * (k + 1) + 1 by omega)
      exact Real.rpow_le_rpow_of_exponent_le hbase hP
    _ ≤ C * (8193 * ((k + 1 : ℕ) : ℝ) ^ 4) ^ P := by
      rw [Real.rpow_natCast]
      gcongr
    _ = C * (8193 : ℝ) ^ P * ((k + 1 : ℕ) : ℝ) ^ (4 * P) := by
      rw [mul_pow, ← pow_mul, mul_assoc]
    _ < _ := hgrowth

end OMA.Mo277967

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277967.main) := by
  rintro ⟨C, p, hC, h⟩
  obtain ⟨k, hk⟩ := OMA.Mo277967.long_interval C p hC
  obtain ⟨a, w, hw, hpos⟩ := OMA.Mo277967.counterexample k
  obtain ⟨t, ht, ht', hz⟩ := h _ a w hw
  exact (hpos t ht (ht'.trans_lt hk)).ne' hz
