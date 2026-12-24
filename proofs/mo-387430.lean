import OMAStatements.S_mo_387430
import Mathlib
-- Credit: @pankajarm

open Filter MeasureTheory
open scoped Topology ENNReal ComplexConjugate

namespace OMA.S_mo_387430

theorem den_ne {z : ℂ} (hz : ‖z‖ ≤ 1) : 1 + z / 2 ≠ 0 := by
  intro h
  have : z = -2 := by linear_combination 2 * h
  rw [this] at hz; norm_num at hz

theorem T_re (z : ℂ) (h : 1 + z / 2 ≠ 0) :
    (translation z).re = ((z.re + 1/2) * (1 + z.re/2) + z.im * (z.im/2)) /
      ((1 + z.re/2)^2 + (z.im/2)^2) := by
  unfold translation
  rw [Complex.div_re]
  simp [Complex.normSq_apply]
  ring

theorem T_im (z : ℂ) (h : 1 + z / 2 ≠ 0) :
    (translation z).im = (3/4) * z.im / ((1 + z.re/2)^2 + (z.im/2)^2) := by
  unfold translation
  rw [Complex.div_im]
  simp [Complex.normSq_apply]
  ring

theorem D_pos {z : ℂ} (h : 1 + z / 2 ≠ 0) : 0 < (1 + z.re/2)^2 + (z.im/2)^2 := by
  have : (1 + z/2).re ≠ 0 ∨ (1 + z/2).im ≠ 0 := by
    by_contra hc; push_neg at hc; exact h (Complex.ext hc.1 hc.2)
  simp at this
  rcases this with h1 | h1
  · have := pow_pos (abs_pos.mpr h1) 2; rw [sq_abs] at this; positivity
  · have : z.im / 2 ≠ 0 := by intro h2; apply h1; linarith
    have := pow_pos (abs_pos.mpr this) 2; rw [sq_abs] at this; positivity

theorem T_nsq (z : ℂ) (h : 1 + z / 2 ≠ 0) :
    1 - ‖translation z‖^2 = (3/4) * (1 - ‖z‖^2) / ((1 + z.re/2)^2 + (z.im/2)^2) := by
  have hD := D_pos h
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, T_re z h, T_im z h]
  generalize hDd : (1 + z.re/2)^2 + (z.im/2)^2 = D at hD ⊢
  have hD0 : D ≠ 0 := hD.ne'
  field_simp
  rw [← hDd]; ring

theorem T_disk {z : ℂ} (hz : ‖z‖ < 1) : ‖translation z‖ < 1 := by
  have h := den_ne hz.le
  have hD := D_pos h
  have e := T_nsq z h
  have h1 : 0 < 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
  have : 0 < 1 - ‖translation z‖^2 := by rw [e]; positivity
  nlinarith [norm_nonneg (translation z)]

theorem T_quad {z : ℂ} (hre : 0 ≤ z.re) (hz : ‖z‖ < 1) :
    0 ≤ (translation z).re ∧ (0 ≤ z.im → 0 ≤ (translation z).im) ∧
    (z.im ≤ 0 → (translation z).im ≤ 0) ∧
    1 - ‖translation z‖^2 ≤ (3/4) * (1 - ‖z‖^2) := by
  have h := den_ne hz.le
  have hD := D_pos h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [T_re z h]; apply div_nonneg _ hD.le; nlinarith [sq_nonneg z.im]
  · intro hi; rw [T_im z h]; apply div_nonneg _ hD.le; linarith
  · intro hi; rw [T_im z h]; apply div_nonpos_of_nonpos_of_nonneg _ hD.le; linarith
  · rw [T_nsq z h]
    have h1 : 0 ≤ 1 - ‖z‖^2 := by nlinarith [norm_nonneg z]
    apply div_le_self (by positivity)
    nlinarith [sq_nonneg (z.im / 2)]

noncomputable def pd (z w : ℂ) : ℝ := ‖(z - w) / (1 - conj w * z)‖

theorem dist_eq (z w : ℂ) : distance z w = Real.log ((1 + pd z w) / (1 - pd z w)) := rfl

theorem one_sub_ne {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) : 1 - conj w * z ≠ 0 := by
  intro h
  have : conj w * z = 1 := by linear_combination -h
  have h2 : ‖conj w * z‖ = 1 := by rw [this, norm_one]
  rw [norm_mul, Complex.norm_conj] at h2
  nlinarith [norm_nonneg z, norm_nonneg w]

theorem conj_T (w : ℂ) : conj (translation w) = (conj w + 1/2) / (1 + conj w / 2) := by
  simp [translation, map_div₀, map_ofNat]

theorem pd_T {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pd (translation z) (translation w) = pd z w := by
  have h1 := den_ne hz.le
  have h2 := den_ne hw.le
  have h3 : 1 + conj w / 2 ≠ 0 := den_ne (by rw [Complex.norm_conj]; exact hw.le)
  have h4 := one_sub_ne hz hw
  have h1' : 2 + z ≠ 0 := by intro h; apply h1; linear_combination h / 2
  have h2' : 2 + w ≠ 0 := by intro h; apply h2; linear_combination h / 2
  have h3' : 2 + conj w ≠ 0 := by intro h; apply h3; linear_combination h / 2
  have E1 : translation z - translation w = (3/4) * (z - w) / ((1 + z/2) * (1 + w/2)) := by
    unfold translation; field_simp; ring
  have E2 : 1 - conj (translation w) * translation z
      = (3/4) * (1 - conj w * z) / ((1 + conj w/2) * (1 + z/2)) := by
    rw [conj_T]; unfold translation; field_simp; ring
  have E : (translation z - translation w) / (1 - conj (translation w) * translation z)
      = (z - w) / (1 - conj w * z) * ((1 + conj w / 2) / (1 + w / 2)) := by
    rw [E1, E2]; field_simp
  unfold pd
  rw [E, norm_mul, norm_div (1 + conj w / 2)]
  have : 1 + conj w / 2 = conj (1 + w / 2) := by simp [map_div₀, map_ofNat]
  rw [this, Complex.norm_conj, div_self (by simpa using h2), mul_one]

theorem pd_rot {c : ℂ} (hc : conj c * c = 1) (hn : ‖c‖ = 1) (z w : ℂ) :
    pd (c * z) (c * w) = pd z w := by
  unfold pd
  have : (c * z - c * w) / (1 - conj (c * w) * (c * z)) = c * ((z - w) / (1 - conj w * z)) := by
    rw [map_mul]
    rw [show conj c * conj w * (c * z) = (conj c * c) * (conj w * z) by ring, hc, one_mul]
    ring
  rw [this, norm_mul, hn, one_mul]

theorem cI : conj Complex.I * Complex.I = 1 := by simp
theorem cnI : conj (-Complex.I) * (-Complex.I) = 1 := by simp

theorem nI (z : ℂ) : ‖-Complex.I * z‖ = ‖z‖ := by simp

theorem step_disk (b : Bool) {z : ℂ} (hz : ‖z‖ < 1) : ‖step b z‖ < 1 := by
  cases b
  · exact T_disk hz
  · simp only [step, if_true]
    rw [norm_mul, Complex.norm_I, one_mul]
    exact T_disk (by rw [nI]; exact hz)

theorem pd_step (b : Bool) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pd (step b z) (step b w) = pd z w := by
  cases b
  · exact pd_T hz hw
  · simp only [step, if_true]
    rw [pd_rot cI (by simp), pd_T (by rw [nI]; exact hz) (by rw [nI]; exact hw),
      pd_rot cnI (by simp)]

def Q (z : ℂ) : Prop := 0 ≤ z.re ∧ 0 ≤ z.im ∧ ‖z‖ < 1

theorem stepQ (b : Bool) {z : ℂ} (hz : Q z) :
    Q (step b z) ∧ 1 - ‖step b z‖^2 ≤ (3/4) * (1 - ‖z‖^2) := by
  obtain ⟨hre, him, hn⟩ := hz
  cases b
  · obtain ⟨a1, a2, _, a4⟩ := T_quad hre hn
    exact ⟨⟨a1, a2 him, T_disk hn⟩, a4⟩
  · simp only [step, if_true]
    have hu1 : (-Complex.I * z).re = z.im := by simp
    have hu2 : (-Complex.I * z).im = -z.re := by simp
    have hun : ‖-Complex.I * z‖ < 1 := by rw [nI]; exact hn
    obtain ⟨a1, _, a3, a4⟩ := T_quad (by rw [hu1]; exact him) hun
    have a3' := a3 (by rw [hu2]; linarith)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rw [Complex.mul_re, Complex.I_re, Complex.I_im]; linarith
    · rw [Complex.mul_im, Complex.I_re, Complex.I_im]; linarith
    · rw [norm_mul, Complex.norm_I, one_mul]; exact T_disk hun
    · rw [norm_mul, Complex.norm_I, one_mul]; rw [nI] at a4; exact a4

theorem leftQ (w : ℕ → Bool) (n : ℕ) :
    Q (leftWalk w n) ∧ 1 - ‖leftWalk w n‖^2 ≤ (3/4 : ℝ)^n := by
  induction n with
  | zero => refine ⟨⟨by simp [leftWalk], by simp [leftWalk], by simp [leftWalk]⟩, by simp [leftWalk]⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := stepQ (w n) ih.1
    refine ⟨h1, ?_⟩
    simp only [leftWalk]
    calc 1 - ‖step (w n) (leftWalk w n)‖ ^ 2 ≤ 3/4 * (1 - ‖leftWalk w n‖^2) := h2
      _ ≤ 3/4 * (3/4)^n := by linarith [ih.2]
      _ = (3/4)^(n+1) := by ring

theorem rightQ (w : ℕ → Bool) (n : ℕ) : ∀ z, Q z →
    Q (rightWalk w n z) ∧ 1 - ‖rightWalk w n z‖^2 ≤ (3/4 : ℝ)^n * (1 - ‖z‖^2) := by
  induction n with
  | zero => intro z hz; simp [rightWalk, hz]
  | succ n ih =>
    intro z hz
    obtain ⟨h1, h2⟩ := stepQ (w n) hz
    obtain ⟨h3, h4⟩ := ih _ h1
    refine ⟨h3, ?_⟩
    simp only [rightWalk]
    have : (0:ℝ) ≤ (3/4)^n := by positivity
    calc 1 - ‖rightWalk w n (step (w n) z)‖ ^ 2 ≤ (3/4)^n * (1 - ‖step (w n) z‖^2) := h4
      _ ≤ (3/4)^n * (3/4 * (1 - ‖z‖^2)) := mul_le_mul_of_nonneg_left h2 this
      _ = (3/4)^(n+1) * (1 - ‖z‖^2) := by ring

theorem rightDisk (w : ℕ → Bool) (n : ℕ) : ∀ z, ‖z‖ < 1 → ‖rightWalk w n z‖ < 1 := by
  induction n with
  | zero => intro z hz; simpa [rightWalk] using hz
  | succ n ih => intro z hz; exact ih _ (step_disk _ hz)

theorem rightPd (w : ℕ → Bool) (n : ℕ) : ∀ z z', ‖z‖ < 1 → ‖z'‖ < 1 →
    pd (rightWalk w n z) (rightWalk w n z') = pd z z' := by
  induction n with
  | zero => intro z z' _ _; rfl
  | succ n ih =>
    intro z z' hz hz'
    simp only [rightWalk]
    rw [ih _ _ (step_disk _ hz) (step_disk _ hz'), pd_step _ hz hz']

theorem key_id (A B : ℂ) :
    Complex.normSq (1 - conj B * A) - Complex.normSq (A - B)
      = (1 - Complex.normSq A) * (1 - Complex.normSq B) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

theorem pd_zero (z : ℂ) : pd 0 z = ‖z‖ := by
  unfold pd; simp

theorem part3 (w : ℕ → Bool) : Tendsto (fun n => distance 0 (leftWalk w n)) atTop atTop := by
  simp only [dist_eq, pd_zero]
  apply Real.tendsto_log_atTop.comp
  apply tendsto_atTop_mono _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4/3))
  intro n
  obtain ⟨⟨_, _, hn⟩, h2⟩ := leftQ w n
  set r := ‖leftWalk w n‖ with hr
  have r0 : 0 ≤ r := norm_nonneg _
  have h1r : 0 < 1 - r := by linarith
  have hle : 1 - r ≤ (3/4 : ℝ)^n := by nlinarith
  rw [le_div_iff₀ h1r]
  have hp : (4/3 : ℝ)^n * (3/4)^n = 1 := by rw [← mul_pow]; norm_num
  have hpos : (0:ℝ) ≤ (4/3)^n := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hle hpos]

theorem part5 (w : ℕ → Bool) : ∃ a : ℂ, ‖a‖ = 1 ∧
    Tendsto (fun n => rightWalk w n 0) atTop (𝓝 a) := by
  set z : ℕ → ℂ := fun n => rightWalk w n 0 with hzdef
  have Q0 : Q 0 := ⟨by simp, by simp, by simp⟩
  have hQ : ∀ n, Q (z n) ∧ 1 - ‖z n‖^2 ≤ (3/4 : ℝ)^n := by
    intro n
    obtain ⟨h1, h2⟩ := rightQ w n 0 Q0
    exact ⟨h1, by simpa using h2⟩
  have hstep : ∀ n, dist (z n) (z (n+1)) ≤ 1 * (7/8 : ℝ)^n := by
    intro n
    have e : z (n+1) = rightWalk w n (step (w n) 0) := rfl
    have hp : pd (z (n+1)) (z n) = 1/2 := by
      rw [e, hzdef]
      simp only
      rw [rightPd w n _ _ (step_disk _ (by simp)) (by simp)]
      cases w n <;> simp [pd, step, translation] <;> norm_num
    set A := z (n+1)
    set B := z n
    have hA : ‖A‖ < 1 := (hQ (n+1)).1.2.2
    have hB : ‖B‖ < 1 := (hQ n).1.2.2
    have hBn := (hQ n).2
    have hne := one_sub_ne hA hB
    have h1 : ‖A - B‖ = (1/2) * ‖1 - conj B * A‖ := by
      unfold pd at hp; rw [norm_div] at hp
      have hn0 : ‖1 - conj B * A‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      rw [← hp, div_mul_cancel₀ _ hn0]
    have kid := key_id A B
    rw [← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm, ← Complex.sq_norm] at kid
    have h3 : 3 * ‖A - B‖^2 = (1 - ‖A‖^2) * (1 - ‖B‖^2) := by
      have : ‖1 - conj B * A‖^2 = 4 * ‖A - B‖^2 := by rw [h1]; ring
      linarith
    have hA2 : 0 ≤ 1 - ‖A‖^2 := by nlinarith [norm_nonneg A]
    have hA3 : 1 - ‖A‖^2 ≤ 1 := by nlinarith [norm_nonneg A]
    have hB2 : 0 ≤ 1 - ‖B‖^2 := by nlinarith [norm_nonneg B]
    have h4 : ‖A - B‖^2 ≤ ((7/8 : ℝ)^n)^2 := by
      have : (1 - ‖A‖^2) * (1 - ‖B‖^2) ≤ (3/4 : ℝ)^n := by nlinarith
      have h78 : (3/4 : ℝ)^n ≤ ((7/8 : ℝ)^n)^2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        apply pow_le_pow_left₀ (by norm_num); norm_num
      nlinarith
    rw [one_mul, dist_eq_norm, norm_sub_rev]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num)).mp h4
  have hc : CauchySeq z := cauchySeq_of_le_geometric (7/8 : ℝ) 1 (by norm_num) hstep
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨a, ?_, ha⟩
  have t1 : Tendsto (fun n => ‖z n‖) atTop (𝓝 ‖a‖) := ha.norm
  have t2 : Tendsto (fun n => ‖z n‖) atTop (𝓝 1) := by
    have l : Tendsto (fun n => 1 - (3/4 : ℝ)^n) atTop (𝓝 1) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)).const_sub (1:ℝ)
      simpa using this
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
    · intro n
      have := (hQ n).2
      have h0 := (hQ n).1.2.2
      show 1 - (3/4:ℝ)^n ≤ ‖z n‖
      nlinarith [norm_nonneg (z n)]
    · intro n; exact (hQ n).1.2.2.le
  exact tendsto_nhds_unique t1 t2

theorem T_cont {z : ℂ} (h : 1 + z / 2 ≠ 0) : ContinuousAt translation z := by
  unfold translation
  exact ContinuousAt.div (by fun_prop) (by fun_prop) h

theorem step_cont (b : Bool) {a : ℂ} (ha : ‖a‖ ≤ 1) : ContinuousAt (step b) a := by
  cases b
  · exact T_cont (den_ne ha)
  · show ContinuousAt (fun z => Complex.I * translation (-Complex.I * z)) a
    have : ContinuousAt translation (-Complex.I * a) := T_cont (den_ne (by rw [nI]; exact ha))
    exact continuousAt_const.mul (this.comp (by fun_prop))

theorem T_fix {a : ℂ} (h : 1 + a / 2 ≠ 0) (hf : translation a = a) : a = 1 ∨ a = -1 := by
  unfold translation at hf
  rw [div_eq_iff h] at hf
  have : (a - 1) * (a + 1) = 0 := by linear_combination (-2) * hf
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

theorem no_fix {a : ℂ} (ha : ‖a‖ ≤ 1) (h0 : step false a = a) (h1 : step true a = a) : False := by
  have e0 := T_fix (den_ne ha) h0
  simp only [step, if_true] at h1
  have hu : translation (-Complex.I * a) = -Complex.I * a := by
    have e : -Complex.I * (Complex.I * translation (-Complex.I * a)) = translation (-Complex.I * a) := by
      rw [← mul_assoc]; simp
    rw [← e, h1]
  have e1 := T_fix (den_ne (by rw [nI]; exact ha)) hu
  rcases e0 with rfl | rfl <;> rcases e1 with h | h <;>
    simp [Complex.ext_iff] at h

theorem bad_null (μ : Measure (ℕ → Bool)) (hμ : Fair μ) (c : Bool) (N : ℕ) :
    μ {w | ∀ i, N ≤ i → w i = c} = 0 := by
  have hk : ∀ k : ℕ, μ {w : ℕ → Bool | ∀ i, N ≤ i → w i = c} ≤ (2⁻¹ : ℝ≥0∞)^k := by
    intro k
    have sub : {w : ℕ → Bool | ∀ i, N ≤ i → w i = c} ⊆
        ⋃ b' ∈ (Finset.univ : Finset (Fin N → Bool)),
          {w | ∀ i : Fin (N+k), w i.val = (fun i : Fin (N+k) =>
            if h : i.val < N then b' ⟨i.val, h⟩ else c) i} := by
      intro w hw
      simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ, exists_true_left]
      refine ⟨fun j => w j.val, ?_⟩
      intro i
      by_cases h : i.val < N
      · simp [h]
      · simp only [h, dite_false]; exact hw _ (by omega)
    calc μ {w : ℕ → Bool | ∀ i, N ≤ i → w i = c}
        ≤ μ (⋃ b' ∈ (Finset.univ : Finset (Fin N → Bool)),
          {w | ∀ i : Fin (N+k), w i.val = (fun i : Fin (N+k) =>
            if h : i.val < N then b' ⟨i.val, h⟩ else c) i}) := measure_mono sub
      _ ≤ ∑ b' ∈ (Finset.univ : Finset (Fin N → Bool)), μ {w | ∀ i : Fin (N+k), w i.val = (fun i : Fin (N+k) =>
            if h : i.val < N then b' ⟨i.val, h⟩ else c) i} := measure_biUnion_finset_le _ _
      _ = ∑ b' ∈ (Finset.univ : Finset (Fin N → Bool)), ((2 : ℝ≥0∞) ^ (N+k))⁻¹ := by
          apply Finset.sum_congr rfl; intro b' _; exact hμ _ _
      _ = (2⁻¹ : ℝ≥0∞)^k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat]
          rw [pow_add, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp)), ← mul_assoc,
            ENNReal.mul_inv_cancel (by simp) (by simp), one_mul, ENNReal.inv_pow]
  have t : Tendsto (fun k : ℕ => (2⁻¹ : ℝ≥0∞)^k) atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  exact le_antisymm (ge_of_tendsto' t hk) bot_le

theorem part4 (μ : Measure (ℕ → Bool)) (hμ : Fair μ) :
    ∀ᵐ w ∂μ, ¬ ∃ a : ℂ, Tendsto (leftWalk w) atTop (𝓝 a) := by
  have hio : ∀ᵐ w ∂μ, ∀ c : Bool, ∃ᶠ n in atTop, w n = c := by
    rw [ae_iff]
    apply measure_mono_null (t := ⋃ c : Bool, ⋃ N : ℕ, {w | ∀ i, N ≤ i → w i = c})
    · intro w hw
      simp only [Set.mem_setOf_eq, not_forall, Filter.not_frequently] at hw
      obtain ⟨c, hc⟩ := hw
      rw [Filter.eventually_atTop] at hc
      obtain ⟨N, hN⟩ := hc
      simp only [Set.mem_iUnion, Set.mem_setOf_eq]
      refine ⟨!c, N, fun i hi => ?_⟩
      have := hN i hi
      cases h : w i <;> cases c <;> simp_all
    · exact measure_iUnion_null (fun c => measure_iUnion_null (fun N => bad_null μ hμ c N))
  filter_upwards [hio] with w hw
  rintro ⟨a, ha⟩
  have hna : ‖a‖ ≤ 1 := by
    apply le_of_tendsto' ha.norm
    intro n; exact (leftQ w n).1.2.2.le
  have fix : ∀ b, step b a = a := by
    intro b
    have t1 : Tendsto (fun n => leftWalk w (n+1)) atTop (𝓝 a) :=
      (tendsto_add_atTop_iff_nat 1).mpr ha
    have t2 : Tendsto (fun n => step b (leftWalk w n)) atTop (𝓝 (step b a)) :=
      (step_cont b hna).tendsto.comp ha
    have fr : ∃ᶠ n in atTop, leftWalk w (n+1) = step b (leftWalk w n) := by
      apply (hw b).mono
      intro n hn
      simp only [leftWalk, hn]
    exact (tendsto_nhds_unique_of_frequently_eq t1 t2 fr).symm
  exact no_fix hna (fix false) (fix true)

end OMA.S_mo_387430

theorem OMA.solution : type_of% @OMA.S_mo_387430.main := by
  refine ⟨?_, ?_, OMA.S_mo_387430.part3, ?_, OMA.S_mo_387430.part5⟩
  · intro b z w hz hw
    exact ⟨OMA.S_mo_387430.step_disk b hz, OMA.S_mo_387430.step_disk b hw, by
      rw [OMA.S_mo_387430.dist_eq, OMA.S_mo_387430.dist_eq, OMA.S_mo_387430.pd_step b hz hw]⟩
  · intro w n; exact (OMA.S_mo_387430.leftQ w n).2
  · intro μ _ hμ; exact OMA.S_mo_387430.part4 μ hμ
