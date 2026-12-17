import OMAStatements.S_mo_487650
import Mathlib

open MeasureTheory Set Filter
open scoped BigOperators ContDiff

namespace OMA.Aux487650

noncomputable def wave (x t : ℝ) : ℂ := Complex.exp (Complex.I * x * t)

@[simp] lemma norm_wave (x t : ℝ) : ‖wave x t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re]

@[simp] lemma wave_zero (t : ℝ) : wave 0 t = 1 := by simp [wave]

lemma wave_add (x t h : ℝ) : wave x (t + h) = wave x t * wave x h := by
  simp [wave, mul_add, Complex.exp_add]

def Gap {ι : Type*} (freq : ι → ℝ) (c : ι → ℂ) (w : ℝ) : Prop :=
  ∀ t : ℝ, |t| ≤ w → HasSum (fun i => c i * wave (freq i) t) 0

def Acts (f : ℝ → ℂ) (h : ℝ) : Prop :=
  ∀ (ι : Type) [Countable ι] (freq : ι → ℝ) (c : ι → ℂ) (w : ℝ), Gap freq c w →
    Gap freq (fun i => c i * f (freq i)) (w-h)

lemma acts_one : Acts (fun _ => 1) 0 := by
  intro ι _ freq c w hg
  simpa using hg

lemma acts_mul {f g : ℝ → ℂ} {d e : ℝ} (hf : Acts f d) (hg : Acts g e) :
    Acts (fun x => f x * g x) (d+e) := by
  intro ι _ freq c w h
  simpa [mul_assoc, sub_sub] using hg ι freq _ _ (hf ι freq c w h)

lemma acts_prod {J : Type*} (s : Finset J) (f : J → ℝ → ℂ) (d : J → ℝ)
    (hf : ∀ j ∈ s, Acts (f j) (d j)) :
    Acts (fun x => ∏ j ∈ s, f j x) (∑ j ∈ s, d j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using acts_one
  | @insert i s hi ih =>
    simpa [hi] using acts_mul (hf i (by simp)) (ih (fun j hj => hf j (by simp [hj])))

lemma acts_pow {f : ℝ → ℂ} {d : ℝ} (hf : Acts f d) (n : ℕ) :
    Acts (fun x => f x ^ n) (n*d) := by
  induction n with
  | zero => simpa using acts_one
  | succ n ih => simpa [Nat.cast_add_one, add_mul, pow_succ] using acts_mul ih hf

noncomputable def eraseWave (z h x : ℝ) : ℂ := (wave x h - wave z h) / (1-wave z h)

lemma acts_erase (z h : ℝ) : Acts (eraseWave z h) |h| := by
  intro ι _ freq c w hg t ht
  have h₁ := hg (t+h) (le_trans (abs_add_le _ _) (by linarith))
  have h₂ := (hg t (by linarith [abs_nonneg h])).mul_right (wave z h)
  have H := (h₁.sub h₂).mul_right (1-wave z h)⁻¹
  simp only [zero_mul, sub_zero] at H
  apply H.congr_fun
  intro i
  rw [wave_add]
  simp [eraseWave, div_eq_mul_inv]
  ring

lemma erase_self (z h : ℝ) : eraseWave z h z = 0 := by simp [eraseWave]

lemma base_lower {z h : ℝ} (hu : |z*h| ≤ 1/2) :
    |z*h| / 2 ≤ ‖1-wave z h‖ := by
  let u : ℂ := Complex.I * z * h
  have hu' : ‖u‖ = |z*h| := by simp [u, abs_mul]
  have h₁ := Complex.norm_exp_sub_one_sub_id_le (x := u) (by rw [hu']; linarith)
  have h₂ := norm_sub_le (Complex.exp u - 1) (Complex.exp u - 1 - u)
  have h₃ : Complex.exp u - 1 - (Complex.exp u - 1 - u) = u := by ring
  rw [h₃] at h₂
  change |z*h| / 2 ≤ ‖1 - Complex.exp u‖
  rw [norm_sub_rev, ← hu']
  nlinarith [mul_nonneg (norm_nonneg u) (show 0 ≤ 1/2 - ‖u‖ by rw [hu']; linarith)]

lemma erase_zero {z h : ℝ} (hu : |z*h| ≤ 1/2) (hz : z*h ≠ 0) :
    eraseWave z h 0 = 1 := by
  have H := base_lower hu
  have : 1-wave z h ≠ 0 := norm_pos_iff.mp (by linarith [abs_pos.mpr hz])
  simp [eraseWave, this]

lemma erase_bound (x : ℝ) {z h : ℝ} (hu : |z*h| ≤ 1/2) (hz : z*h ≠ 0) :
    ‖eraseWave z h x‖ ≤ 4 / |z*h| := by
  have H := base_lower hu
  have hp := abs_pos.mpr hz
  have hd : 0 < ‖1-wave z h‖ := by linarith
  have hn := norm_sub_le (wave x h) (wave z h)
  simp only [norm_wave] at hn
  rw [eraseWave, norm_div, div_le_div_iff₀ hd hp]
  nlinarith [mul_le_mul_of_nonneg_right hn hp.le]

noncomputable def damp (h x : ℝ) : ℂ := ∫ t in (0:ℝ)..1, wave x (h*t)

@[simp] lemma damp_zero (h : ℝ) : damp h 0 = 1 := by
  simp [damp]

lemma norm_damp (h x : ℝ) : ‖damp h x‖ ≤ 1 := by
  rw [damp, intervalIntegral.integral_of_le (by norm_num)]
  apply (norm_integral_le_integral_norm _).trans
  simp

lemma norm_damp_le {h x : ℝ} (hz : h*x ≠ 0) : ‖damp h x‖ ≤ 2/|h*x| := by
  let u : ℂ := Complex.I * x * h
  have hnorm : ‖u‖ = |h*x| := by simp [u, abs_mul, mul_comm]
  have hu : u ≠ 0 := norm_pos_iff.mp (hnorm ▸ abs_pos.mpr hz)
  have hw (t : ℝ) : wave x (h*t) = Complex.exp (u*t) := by simp [wave, u, mul_assoc]
  simp only [damp, hw, integral_exp_mul_complex hu, Complex.ofReal_one, Complex.ofReal_zero,
    mul_one, mul_zero, Complex.exp_zero, norm_div, hnorm]
  gcongr
  have hh : ‖Complex.exp u‖ = 1 := norm_wave x h
  have hn := norm_sub_le (Complex.exp u) 1
  rw [hh, norm_one] at hn
  linarith

lemma acts_damp (h : ℝ) : Acts (damp h) |h| := by
  intro ι _ freq c w hg t ht
  have h₀ := (hg 0 (by simp; linarith [abs_nonneg t, abs_nonneg h])).summable.norm
  simp only [norm_mul, norm_wave, mul_one] at h₀
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let F (i : ι) (s : ℝ) := c i * wave (freq i) (t+h*s)
  have hI (i) : Integrable (F i) μ := by
    change IntegrableOn (F i) (Ioc 0 1)
    apply IntegrableOn.mono_set _ Ioc_subset_Icc_self
    apply Continuous.integrableOn_Icc
    dsimp [F,wave]
    fun_prop
  have hnorm (i) : (∫ s, ‖F i s‖ ∂μ) = ‖c i‖ := by
    simp [μ,F]
  have H := hasSum_integral_of_summable_integral_norm hI (by simpa only [hnorm] using h₀)
  have hsum : (∫ s, ∑' i, F i s ∂μ) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
    apply HasSum.tsum_eq
    apply hg
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hs.1.le]
    linarith [mul_le_mul_of_nonneg_left hs.2 (abs_nonneg h)]
  rw [hsum] at H
  apply H.congr_fun
  intro i
  simp only [F, wave_add, ← mul_assoc, integral_const_mul, μ, damp,
    intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  ring

noncomputable def prodBound {ι : Type} (freq : ι → ℝ) (s : Finset ι) (R : ℝ) : ℝ :=
  ∏ i ∈ s, (8*R / |freq i|)

lemma prod_step {ι : Type} (freq : ι → ℝ) (s t : Finset ι) (hst : s ⊆ t)
    {R : ℝ} (hR : 0 < R) (hn : ∀ i ∈ t, freq i ≠ 0)
    (hs : ∀ i ∈ t, i ∉ s → R < |freq i|) :
    prodBound freq t (2*R) ≤ (16:ℝ)^t.card * prodBound freq s R := by
  classical
  rw [prodBound, ← Finset.prod_sdiff hst, prodBound]
  calc
    _ ≤ (∏ _i ∈ t \ s, (16:ℝ)) * (∏ i ∈ s, 16 * (8*R/|freq i|)) := by
      apply mul_le_mul
      · apply Finset.prod_le_prod
        · intro i hi; positivity
        · intro i hi
          obtain ⟨hit,his⟩ := Finset.mem_sdiff.mp hi
          apply (div_le_iff₀ (abs_pos.mpr (hn i hit))).mpr
          linarith [hs i hit his]
      · apply Finset.prod_le_prod
        · intro i hi; positivity
        · intro i hi
          have hp := abs_pos.mpr (hn i (hst hi))
          field_simp
          linarith
      · apply Finset.prod_nonneg; intro i hi; positivity
      · positivity
    _ = _ := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const]
      rw [← mul_assoc, ← pow_add, Finset.card_sdiff_add_card_eq_card hst]

noncomputable def cutter {ι : Type} (freq : ι → ℝ) (s : Finset ι) (R : ℝ) (n : ℕ) (x : ℝ) :=
  (∏ i ∈ s, eraseWave (freq i) (1/(2*R)) x) * damp (4/R) x ^ n

lemma cutter_acts {ι : Type} (freq : ι → ℝ) (s : Finset ι) (R : ℝ) (n : ℕ) :
    Acts (cutter freq s R n) (s.card * |1/(2*R)| + n * |4/R|) := by
  have he := acts_prod s (fun i => eraseWave (freq i) (1/(2*R)))
    (fun _ => |1/(2*R)|) (fun i _ => acts_erase _ _)
  unfold cutter
  simpa [nsmul_eq_mul] using acts_mul he (acts_pow (acts_damp (4/R)) n)

lemma cutter_zero {ι : Type} (freq : ι → ℝ) (s : Finset ι) {R : ℝ} (n : ℕ)
    (hR : 0 < R) (hs : ∀ i ∈ s, freq i ≠ 0 ∧ |freq i| ≤ R) :
    cutter freq s R n 0 = 1 := by
  simp only [cutter, damp_zero, one_pow, mul_one]
  apply Finset.prod_eq_one
  intro i hi
  have hh : 0 < 1/(2*R) := by positivity
  apply erase_zero
  · rw [abs_mul, abs_of_pos hh]
    calc
      _ ≤ R * (1/(2*R)) := by gcongr; exact (hs i hi).2
      _ = 1/2 := by field_simp
  · exact mul_ne_zero (hs i hi).1 hh.ne'

lemma cutter_near {ι : Type} (freq : ι → ℝ) (s : Finset ι) (R : ℝ) (n : ℕ)
    {i : ι} (hi : i ∈ s) : cutter freq s R n (freq i) = 0 := by
  unfold cutter
  apply mul_eq_zero_of_left
  exact Finset.prod_eq_zero hi (erase_self _ _)

lemma cutter_far {ι : Type} (freq : ι → ℝ) (s : Finset ι) {R x : ℝ} (n : ℕ)
    (hR : 0 < R) (hs : ∀ i ∈ s, freq i ≠ 0 ∧ |freq i| ≤ R) (hx : R ≤ |x|) :
    ‖cutter freq s R n x‖ ≤ prodBound freq s R * ((1:ℝ)/2)^n := by
  rw [cutter, norm_mul, norm_pow, norm_prod, prodBound]
  apply mul_le_mul
  · apply Finset.prod_le_prod (fun i hi => norm_nonneg _)
    intro i hi
    have hh : 0 < 1/(2*R) := by positivity
    have hh' : |freq i * (1/(2*R))| ≤ 1/2 := by
      rw [abs_mul, abs_of_pos hh]
      calc
        _ ≤ R * (1/(2*R)) := by gcongr; exact (hs i hi).2
        _ = 1/2 := by field_simp
    have hb := erase_bound x hh' (mul_ne_zero (hs i hi).1 hh.ne')
    rw [abs_mul, abs_of_pos hh] at hb
    calc
      _ ≤ _ := hb
      _ = _ := by field_simp; ring
  · apply pow_le_pow_left₀ (norm_nonneg _)
    have hz : x ≠ 0 := abs_pos.mp (by linarith)
    have hh : 0 < 4/R := by positivity
    have hb := norm_damp_le (mul_ne_zero hh.ne' hz)
    rw [abs_mul, abs_of_pos hh] at hb
    refine hb.trans ?_
    apply (div_le_iff₀ (mul_pos hh (abs_pos.mpr hz))).mpr
    calc
      2 = 1/2 * (4/R * R) := by field_simp; ring
      _ ≤ _ := by gcongr
  · positivity
  · apply Finset.prod_nonneg; intro i hi; positivity

lemma single_bound {ι : Type} (c k : ι → ℂ) (i₀ : ι) (hw : k i₀ = 1)
    (hs : HasSum (fun i => c i * k i) 0) {B : ℝ} (hB : 0 ≤ B)
    (hk : ∀ i, i ≠ i₀ → ‖k i‖ ≤ B) (hc : Summable (fun i => ‖c i‖)) :
    ‖c i₀‖ ≤ (∑' i, ‖c i‖) * B := by
  classical
  let g (i : ι) : ℂ := if i = i₀ then 0 else c i * k i
  have hg : HasSum g (-c i₀) := by
    have H := hs.sub (hasSum_ite_eq i₀ (c i₀))
    simp only [zero_sub] at H
    apply H.congr_fun
    intro i
    by_cases hi : i = i₀
    · subst i; simp [g,hw]
    · simp [g,hi]
  have hb (i : ι) : ‖g i‖ ≤ ‖c i‖ * B := by
    by_cases hi : i = i₀
    · simp [g,hi,mul_nonneg (norm_nonneg _) hB]
    · simpa [g,hi,norm_mul] using mul_le_mul_of_nonneg_left (hk i hi) (norm_nonneg (c i))
  calc
    _ = ‖∑' i, g i‖ := by rw [hg.tsum_eq, norm_neg]
    _ ≤ _ := norm_tsum_le_tsum_norm hg.summable.norm
    _ ≤ ∑' i, ‖c i‖ * B := hg.summable.norm.tsum_mono (hc.mul_right B) hb
    _ = _ := tsum_mul_right

lemma gap_unique {ι : Type} [Countable ι] (freq : ι → ℝ) (c : ι → ℂ) (i₀ : ι)
    (hi₀ : ∀ i, freq i = 0 ↔ i = i₀) {w L : ℝ} (hL : 0 < L) (hw : 9 ≤ L*w)
    (hg : Gap freq c w) (s : ℕ → Finset ι)
    (hmem : ∀ j i, i ∈ s j ↔ freq i ≠ 0 ∧ |freq i| ≤ L * 2^j)
    (hc : ∀ᶠ j : ℕ in atTop, 8*(s j).card ≤ 2^j) : c i₀ = 0 := by
  classical
  let R (j : ℕ) : ℝ := L * 2^j
  have hRp (j : ℕ) : 0 < R j := by dsimp [R]; positivity
  have hstep (j : ℕ) : R (j+1) = 2 * R j := by simp [R,pow_succ]; ring
  let P (j : ℕ) := prodBound freq (s j) (R j)
  have hP (j) : 0 ≤ P j := by
    apply Finset.prod_nonneg; intro i hi
    exact div_nonneg (mul_nonneg (by norm_num) (hRp j).le) (abs_nonneg _)
  obtain ⟨j₀, hcount⟩ := eventually_atTop.mp hc
  let C := max (P j₀) 1
  have hcpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbound (j : ℕ) (hj : j₀ ≤ j) : P j ≤ C * (2:ℝ)^(2^j : ℕ) := by
    induction j, hj using Nat.le_induction with
    | base =>
      calc
        P j₀ ≤ C := le_max_left _ _
        _ ≤ _ := le_mul_of_one_le_right hcpos.le (one_le_pow₀ (by norm_num))
    | succ j hj ih =>
      have hjR := hRp j
      have hind : s j ⊆ s (j+1) := by
        intro i hi
        obtain ⟨hz,ha⟩ := (hmem j i).mp hi
        apply (hmem _ _).mpr
        exact ⟨hz, ha.trans (show R j ≤ R (j+1) by rw [hstep]; linarith)⟩
      have hs := prod_step freq _ _ hind hjR (fun i hi => ((hmem _ _).mp hi).1)
        (fun i hit his => lt_of_not_ge (fun hh => his ((hmem _ _).mpr ⟨((hmem _ _).mp hit).1,hh⟩)))
      have hcj := hcount (j+1) (by omega)
      rw [pow_succ] at hcj
      have hp : (16:ℝ)^(s (j+1)).card ≤ (2:ℝ)^(2^j : ℕ) := by
        rw [show (16:ℝ) = (2:ℝ)^4 by norm_num, ← pow_mul]
        apply pow_le_pow_right₀ (by norm_num)
        omega
      calc
        P (j+1) ≤ (16:ℝ)^(s (j+1)).card * P j := by simpa [P,hstep] using hs
        _ ≤ 2^(2^j : ℕ) * (C * 2^(2^j : ℕ)) := mul_le_mul hp ih (hP _) (by positivity)
        _ = _ := by rw [pow_succ (n := j), Nat.mul_two, pow_add]; ring
  have hwp : 0 < w := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos hL.le h]
  have hsum := (hg 0 (by simpa using hwp.le)).summable.norm
  simp only [norm_mul,norm_wave,mul_one] at hsum
  let M := ∑' i, ‖c i‖
  have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
  have hall (j : ℕ) (hj : j₀ ≤ j) : ‖c i₀‖ ≤ (M*C) * ((1:ℝ)/2)^(2^j : ℕ) := by
    let n := 2*(2^j : ℕ)
    have hcard : ((s j).card : ℝ) ≤ (2:ℝ)^j := by
      exact_mod_cast (show (s j).card ≤ 2^j by have := hcount j hj; omega)
    have hcost : (s j).card * |1/(2*R j)| + n * |4/R j| ≤ w := by
      rw [abs_of_pos (by positivity : 0 < 1/(2*R j)), abs_of_pos (by positivity : 0 < 4/R j)]
      have hv : (n:ℝ) = 2*(2:ℝ)^j := by simp [n]
      rw [hv]
      calc
        _ ≤ (2:ℝ)^j * (1/(2*R j)) + 2*(2:ℝ)^j * (4/R j) := by gcongr
        _ = (17/2)/L := by dsimp [R]; field_simp; ring
        _ ≤ w := by apply (div_le_iff₀ hL).mpr; linarith [mul_comm w L]
    let K := cutter freq (s j) (R j) n
    have H := cutter_acts freq (s j) (R j) n ι freq c w hg 0
      (by simpa only [abs_zero,sub_nonneg] using hcost)
    have H' : HasSum (fun i => c i * K (freq i)) 0 := by simpa [K,wave] using H
    have hnear (i) (hi : i ∈ s j) := (hmem _ _).mp hi
    have h₀ : K (freq i₀) = 1 := by rw [(hi₀ _).mpr rfl]; exact cutter_zero _ _ _ (hRp _) hnear
    let B := P j * ((1:ℝ)/2)^n
    have hB : 0 ≤ B := mul_nonneg (hP _) (by positivity)
    have hk (i) (hi : i ≠ i₀) : ‖K (freq i)‖ ≤ B := by
      by_cases hm : i ∈ s j
      · simpa [K,cutter_near _ _ _ _ hm] using hB
      · exact cutter_far _ _ _ (hRp _) hnear (le_of_lt (lt_of_not_ge (fun hh =>
          hm ((hmem _ _).mpr ⟨fun hz => hi ((hi₀ _).mp hz),hh⟩))))
    calc
      ‖c i₀‖ ≤ M * B := single_bound c _ i₀ h₀ H' hB hk hsum
      _ ≤ M * ((C * (2:ℝ)^(2^j : ℕ)) * ((1:ℝ)/2)^n) := by dsimp [B]; gcongr; exact hbound _ hj
      _ = _ := by
        dsimp [n]
        rw [two_mul, pow_add]
        have he : (2:ℝ)^(2^j : ℕ) * ((1:ℝ)/2)^(2^j : ℕ) = 1 := by rw [← mul_pow]; norm_num
        linear_combination M*C*((1:ℝ)/2)^(2^j : ℕ)*he
  have ht : Tendsto (fun j : ℕ => ((1:ℝ)/2)^(2^j : ℕ)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ)))
  exact norm_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds
    (by simpa using ht.const_mul (M*C)) (eventually_atTop.mpr ⟨j₀,hall⟩)) (norm_nonneg _))

open OMA.S_mo_487650

lemma small_count {A : Set ℝ} (hh : limsup (centeredCountingRatio A) atTop = 0)
    {δ : ℝ} (hd : 0 < δ) : ∃ T : ℝ, 0 < T ∧ ∀ r ≥ T,
      (A ∩ Icc (-r) r).Finite ∧ ((A ∩ Icc (-r) r).ncard : ℝ) ≤ δ*r := by
  have he : ∀ᶠ r in atTop, centeredCountingRatio A r < ENNReal.ofReal (δ/2) :=
    eventually_lt_of_limsup_lt (by rw [hh]; exact ENNReal.ofReal_pos.mpr (by positivity))
  obtain ⟨T,hT⟩ := eventually_atTop.mp he
  refine ⟨T.val,T.property,?_⟩
  intro r hr
  have hrp : 0 < r := T.property.trans_le hr
  have hb := hT (⟨r,hrp⟩ : Ioi (0:ℝ)) hr
  unfold centeredCountingRatio at hb
  dsimp only at hb
  have H := (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.mpr (by positivity : 0 < 2*r)).ne')
    (Or.inl ENNReal.ofReal_ne_top)).mp hb
  rw [← ENNReal.ofReal_mul (by positivity), show δ/2*(2*r) = δ*r by ring] at H
  have hfin : (A ∩ Icc (-r) r).Finite := by
    apply encard_ne_top_iff.mp
    intro ht
    rw [ht] at H
    exact (not_lt_of_ge le_top) H
  refine ⟨hfin,?_⟩
  rw [← hfin.cast_ncard_eq] at H
  change ((A ∩ Icc (-r) r).ncard : ENNReal) < _ at H
  exact (by simpa [ENNReal.toReal_ofReal (mul_nonneg hd.le hrp.le)] using ENNReal.toReal_le_toReal (by simp) ENNReal.ofReal_ne_top |>.mpr H.le :
    ((A ∩ Icc (-r) r).ncard : ℝ) ≤ δ*r)

lemma dyadic_count {A : Set ℝ} (hh : limsup (centeredCountingRatio A) atTop = 0)
    (a₀ : A) {L : ℝ} (hL : 0 < L) :
    ∃ s : ℕ → Finset A, (∀ j (i : A), i ∈ s j ↔ i.val - a₀.val ≠ 0 ∧
      |i.val - a₀.val| ≤ L*2^j) ∧ (∀ᶠ j : ℕ in atTop, 8*(s j).card ≤ 2^j) := by
  classical
  obtain ⟨T,hTp,hT⟩ := small_count hh (show 0 < 1/(16*L) by positivity)
  let S (j : ℕ) := {i : A | i.val - a₀.val ≠ 0 ∧ |i.val - a₀.val| ≤ L*2^j}
  have hmap (j : ℕ) (r : ℝ) (hr : L*2^j+|a₀.val| ≤ r) :
      MapsTo Subtype.val (S j) (A ∩ Icc (-r) r) := by
    intro i hi
    obtain ⟨_,h⟩ := hi
    obtain ⟨h₁,h₂⟩ := abs_le.mp h
    exact ⟨i.property,by linarith [neg_abs_le a₀.val],by linarith [le_abs_self a₀.val]⟩
  have hfin (j) : (S j).Finite := by
    let r := max T (L*2^j + |a₀.val|)
    exact ((hT r (le_max_left _ _)).1.preimage Subtype.val_injective.injOn).subset
      (hmap j r (le_max_right _ _))
  refine ⟨fun j => (hfin j).toFinset,by simp [S],?_⟩
  have htop : Tendsto (fun j : ℕ => L * (2:ℝ)^j) atTop atTop :=
    Tendsto.const_mul_atTop hL (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  filter_upwards [htop.eventually_ge_atTop (max T |a₀.val|)] with j hj
  have hR : T ≤ L*(2:ℝ)^j := (le_max_left _ _).trans hj
  have ha : |a₀.val| ≤ L*(2:ℝ)^j := (le_max_right _ _).trans hj
  obtain ⟨hf,hc⟩ := hT (L*2^j+|a₀.val|) (by linarith [abs_nonneg a₀.val])
  have hle := ncard_le_ncard_of_injOn _ (hmap j _ le_rfl) Subtype.val_injective.injOn hf
  have hle' : ((S j).ncard : ℝ) ≤ _ := Nat.cast_le.mpr hle
  have hb : (8:ℝ)*(S j).ncard ≤ (2:ℝ)^j := by
    calc
      _ ≤ 8 * (1/(16*L) * (L*2^j+|a₀.val|)) := by gcongr; exact hle'.trans hc
      _ ≤ 8 * (1/(16*L) * (L*2^j+(L*2^j))) := by gcongr
      _ = _ := by field_simp; ring
  rw [← Set.ncard_eq_toFinset_card (S j) (hfin j)]
  exact_mod_cast hb

lemma smooth_gap {A : Set ℝ} (c : A → ℂ) (a₀ : A) {S : TemperedDistribution ℝ ℂ}
    (hS : HasExponentialSum c S) {l u : ℝ} (hlu : l < u) (hv : VanishesOn S (Ioo l u)) :
    ∃ w : ℝ, 0 < w ∧ ∃ b : A → ℂ, b a₀ = c a₀ ∧ Gap (fun i : A => i.val-a₀.val) b w := by
  let m := (l+u)/2
  let w := (u-l)/8
  have hw : 0 < w := by dsimp [w]; linarith
  let bump : ContDiffBump m := ⟨w/2,w,by positivity,by linarith⟩
  let f := bump.normed volume
  let freq (i : A) := i.val-a₀.val
  let b (i : A) := ∫ x : ℝ, c i * wave (freq i) x * (f x : ℂ)
  refine ⟨w,hw,b,?_,?_⟩
  · simp [b,freq,f, integral_const_mul, integral_complex_ofReal, bump.integral_normed]
  intro t ht
  let ψ (x : ℝ) : ℂ := wave (-a₀.val) x * (f (x-t) : ℂ)
  let K := Icc (m+t-w) (m+t+w)
  have hsupp : tsupport ψ ⊆ K := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hne : f (x-t) ≠ 0 := by
      intro hz; exact hx (by simp [ψ,hz])
    have hin : x-t ∈ Function.support (bump.normed volume) := hne
    rw [bump.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hin
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hin
    change _ < w at h₂
    change -w < _ at h₁
    exact ⟨by linarith,by linarith⟩
  have hcomp : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsupp
  have hdiff : ContDiff ℝ ∞ ψ := by
    have hd : ContDiff ℝ ∞ f := bump.contDiff_normed
    have hcast : ContDiff ℝ ∞ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
    dsimp only [ψ,wave]
    fun_prop
  let φ := hcomp.toSchwartzMap hdiff
  have hzero : S φ = 0 := by
    apply hv φ
    refine ⟨hcomp,hsupp.trans ?_⟩
    intro x hx
    obtain ⟨h₁,h₂⟩ := hx
    obtain ⟨h₃,h₄⟩ := abs_le.mp ht
    dsimp [m,w] at *
    constructor <;> linarith
  have H := hS φ
  rw [hzero] at H
  apply H.congr_fun
  intro i
  symm
  change (∫ x : ℝ, c i * wave i.val x * (wave (-a₀.val) x * (f (x-t) : ℂ))) =
    b i * wave (freq i) t
  have hW (x : ℝ) : wave i.val x * wave (-a₀.val) x = wave (freq i) x := by
    simp only [wave,freq, Complex.ofReal_sub,Complex.ofReal_neg,← Complex.exp_add]
    congr 1; ring
  calc
    _ = ∫ x : ℝ, c i * wave (freq i) x * (f (x-t) : ℂ) := by
      congr 1; funext x; rw [← hW]; ring
    _ = ∫ x : ℝ, c i * wave (freq i) (x+t) * (f ((x+t)-t) : ℂ) :=
      (integral_add_right_eq_self (fun x : ℝ => c i * wave (freq i) x * (f (x-t) : ℂ)) t).symm
    _ = (∫ x : ℝ, c i * wave (freq i) x * (f x : ℂ)) * wave (freq i) t := by
      rw [← integral_mul_const]; congr 1; funext x; rw [wave_add,add_sub_cancel_right]; ring

end OMA.Aux487650

open OMA.S_mo_487650 OMA.Aux487650 in
theorem OMA.solution : type_of% @OMA.S_mo_487650.main := by
  intro A hd hh c _ ⟨S,hS,l,u,hlu,hv⟩ a
  obtain ⟨w,hw,b,hb,hg⟩ := smooth_gap c a hS hlu hv
  let _ : Countable A := countable_of_Lindelof_of_discrete
  let L := 9/w
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨s,hm,hc⟩ := dyadic_count hh a hL
  rw [← hb]
  exact gap_unique _ _ a (fun i => by simp [sub_eq_zero,Subtype.ext_iff]) hL
    (show 9 ≤ L*w by dsimp [L]; rw [div_mul_cancel₀ _ hw.ne']) hg s hm hc
