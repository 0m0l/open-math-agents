import OMAStatements.S_mo_88739

namespace OMA.Mo88739Aux

open Metric Set Filter Topology

abbrev X := Fin 3 → ℝ
abbrev Y := Fin 2 → ℝ
abbrev D := Fin 27 × Fin 27

def tc (d : D) : Fin 3 → ℕ := ![(d.1 : ℕ) % 9, (d.2 : ℕ) % 9, 3 * ((d.1 : ℕ) / 9) + (d.2 : ℕ) / 9]

noncomputable def t (d : D) : X := fun l => 2 * (tc d l : ℝ) - 8

lemma tc_le (d : D) (l : Fin 3) : tc d l ≤ 8 := by
  have h1 := d.1.isLt
  have h2 := d.2.isLt
  fin_cases l <;> simp [tc] <;> omega

lemma t_norm (d : D) : ‖t d‖ ≤ 8 := by
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun l => ?_
  have := tc_le d l
  have h : (tc d l : ℝ) ≤ 8 := by exact_mod_cast this
  have h0 : (0:ℝ) ≤ tc d l := by positivity
  simp only [t, Real.norm_eq_abs]
  rw [abs_le]; constructor <;> linarith

lemma t_inj {d d' : D} (h : ‖t d - t d'‖ < 2) : d = d' := by
  have key : ∀ l, tc d l = tc d' l := by
    intro l
    have hl : ‖(t d - t d') l‖ < 2 := lt_of_le_of_lt (norm_le_pi_norm _ l) h
    simp only [t, Pi.sub_apply, Real.norm_eq_abs] at hl
    rw [abs_lt] at hl
    have a1 : (tc d l : ℝ) < tc d' l + 1 := by linarith
    have a2 : (tc d' l : ℝ) < tc d l + 1 := by linarith
    have b1 : tc d l < tc d' l + 1 := by exact_mod_cast a1
    have b2 : tc d' l < tc d l + 1 := by exact_mod_cast a2
    omega
  have k0 := key 0
  have k1 := key 1
  have k2 := key 2
  simp [tc] at k0 k1 k2
  have h1 := d.1.isLt
  have h2 := d.2.isLt
  have h3 := d'.1.isLt
  have h4 := d'.2.isLt
  have e1 : (d.1 : ℕ) = d'.1 := by omega
  have e2 : (d.2 : ℕ) = d'.2 := by omega
  exact Prod.ext (Fin.ext e1) (Fin.ext e2)

lemma uniq {x : X} {d d' : D} (h : ‖(10:ℝ) • x - t d‖ < 1) (h' : ‖(10:ℝ) • x - t d'‖ < 1) :
    d = d' := by
  apply t_inj
  have : t d - t d' = ((10:ℝ) • x - t d') - ((10:ℝ) • x - t d) := by abel
  rw [this]
  calc _ ≤ ‖(10:ℝ) • x - t d'‖ + ‖(10:ℝ) • x - t d‖ := norm_sub_le _ _
    _ < 2 := by linarith

noncomputable def Φ (g : D → X → Y) (x : X) : Y := ∑ d, g d ((10:ℝ) • x - t d)

lemma hasFDerivAt_aff {g : X → Y} {L : X →L[ℝ] Y} (x : X) (v : X)
    (hg : HasFDerivAt g L ((10:ℝ) • x - v)) :
    HasFDerivAt (fun y => g ((10:ℝ) • y - v)) ((10:ℝ) • L) x := by
  have hi : HasFDerivAt (fun y : X => (10:ℝ) • y - v) ((10:ℝ) • ContinuousLinearMap.id ℝ X) x :=
    ((hasFDerivAt_id x).const_smul (10:ℝ)).sub_const v
  have h2 : HasFDerivAt (fun y => g ((10:ℝ) • y - v)) (L.comp ((10:ℝ) • ContinuousLinearMap.id ℝ X)) x :=
    hg.comp x hi
  convert h2 using 1
  ext w; simp

lemma fderiv_aff {g : X → Y} (hg : Differentiable ℝ g) (x v : X) :
    fderiv ℝ (fun y => g ((10:ℝ) • y - v)) x = (10:ℝ) • fderiv ℝ g ((10:ℝ) • x - v) :=
  (hasFDerivAt_aff x v (hg _).hasFDerivAt).fderiv

lemma differentiable_aff {g : X → Y} (hg : Differentiable ℝ g) (v : X) :
    Differentiable ℝ (fun y => g ((10:ℝ) • y - v)) :=
  fun x => (hasFDerivAt_aff x v (hg _).hasFDerivAt).differentiableAt

lemma fderiv_Φ {g : D → X → Y} (hg : ∀ d, Differentiable ℝ (g d)) (x : X) :
    fderiv ℝ (Φ g) x = ∑ d, (10:ℝ) • fderiv ℝ (g d) ((10:ℝ) • x - t d) := by
  have : Φ g = ∑ d, fun y => g d ((10:ℝ) • y - t d) := by
    funext y; simp [Φ]
  rw [this, fderiv_sum (fun d _ => (differentiable_aff (hg d) (t d)) x)]
  exact Finset.sum_congr rfl fun d _ => fderiv_aff (hg d) x (t d)

lemma differentiable_Φ {g : D → X → Y} (hg : ∀ d, Differentiable ℝ (g d)) :
    Differentiable ℝ (Φ g) := by
  have : Φ g = ∑ d, fun y => g d ((10:ℝ) • y - t d) := by
    funext y; simp [Φ]
  rw [this]
  exact Differentiable.sum fun d _ => differentiable_aff (hg d) (t d)

lemma contDiff_Φ {g : D → X → Y} (hg : ∀ d, ContDiff ℝ 1 (g d)) :
    ContDiff ℝ 1 (Φ g) := by
  unfold Φ
  exact ContDiff.sum fun d _ => (hg d).comp ((contDiff_id.const_smul (10:ℝ)).sub contDiff_const)

/-- vanishing hypothesis -/
def Van (g : D → X → Y) : Prop :=
  ∀ d z, 1 ≤ ‖z‖ → g d z = 0 ∧ fderiv ℝ (g d) z = 0

lemma Φ_near {g : D → X → Y} (hv : Van g) (hg : ∀ d, Differentiable ℝ (g d)) {x : X} {d : D}
    (h : ‖(10:ℝ) • x - t d‖ < 1) :
    Φ g x = g d ((10:ℝ) • x - t d) ∧
    fderiv ℝ (Φ g) x = (10:ℝ) • fderiv ℝ (g d) ((10:ℝ) • x - t d) := by
  have other : ∀ d', d' ≠ d → 1 ≤ ‖(10:ℝ) • x - t d'‖ := by
    intro d' hd'
    by_contra hc
    exact hd' (uniq (lt_of_not_ge hc) h)
  constructor
  · unfold Φ
    rw [Finset.sum_eq_single d (fun d' _ hd' => (hv d' _ (other d' hd')).1) (by simp)]
  · rw [fderiv_Φ hg, Finset.sum_eq_single d (fun d' _ hd' => by rw [(hv d' _ (other d' hd')).2, smul_zero]) (by simp)]

lemma Φ_far {g : D → X → Y} (hv : Van g) (hg : ∀ d, Differentiable ℝ (g d)) {x : X}
    (h : ∀ d, 1 ≤ ‖(10:ℝ) • x - t d‖) :
    Φ g x = 0 ∧ fderiv ℝ (Φ g) x = 0 := by
  constructor
  · unfold Φ
    exact Finset.sum_eq_zero fun d _ => (hv d _ (h d)).1
  · rw [fderiv_Φ hg]
    exact Finset.sum_eq_zero fun d _ => by rw [(hv d _ (h d)).2, smul_zero]

lemma van_of {f : X → Y} {r : ℝ} (hr : r < 1) (h : ∀ z, r < ‖z‖ → f z = 0) :
    ∀ z, 1 ≤ ‖z‖ → f z = 0 ∧ fderiv ℝ f z = 0 := by
  intro z hz
  refine ⟨h z (by linarith), ?_⟩
  have hev : f =ᶠ[𝓝 z] fun _ => (0:Y) := by
    have : {w : X | r < ‖w‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds (by show r < ‖z‖; linarith)
    filter_upwards [this] with w hw using h w hw
  rw [hev.fderiv_eq]; simp

lemma far {z : X} (hz : 0.9 < ‖z‖) (d : D) : 1 ≤ ‖(10:ℝ) • z - t d‖ := by
  have h1 := norm_sub_norm_le ((10:ℝ) • z) (t d)
  have h2 := t_norm d
  rw [norm_smul] at h1
  norm_num at h1
  linarith

noncomputable def β : ContDiffBump (0 : X) := ⟨0.95, 0.98, by norm_num, by norm_num⟩

noncomputable def c (d : D) : Y := ![(d.1 : ℝ) / 27, (d.2 : ℝ) / 27]

noncomputable def gP : D → X → Y := fun d z => β z • c d

noncomputable def T : ℕ → X → Y
  | 0 => Φ gP
  | n + 1 => Φ (fun _ z => (1/27 : ℝ) • T n z)

lemma β_zero {z : X} (hz : 0.98 < ‖z‖) : β z = 0 := by
  have : z ∉ Function.support (β : X → ℝ) := by
    rw [β.support_eq]; simp [β]; linarith
  simpa using this

lemma β_contDiff : ContDiff ℝ 1 (β : X → ℝ) := β.contDiff

lemma gP_contDiff (d : D) : ContDiff ℝ 1 (gP d) := β_contDiff.smul contDiff_const

lemma gP_van : Van gP := by
  intro d z hz
  exact van_of (f := gP d) (r := 0.98) (by norm_num) (fun w hw => by simp [gP, β_zero hw]) z hz

lemma T_prop (n : ℕ) : ContDiff ℝ 1 (T n) ∧ ∀ z, 0.9 < ‖z‖ → T n z = 0 := by
  induction n with
  | zero =>
    refine ⟨contDiff_Φ gP_contDiff, fun z hz => ?_⟩
    exact (Φ_far gP_van (fun d => (gP_contDiff d).differentiable one_ne_zero) (far hz)).1
  | succ n ih =>
    have hc : ∀ d : D, ContDiff ℝ 1 (fun z => (1/27:ℝ) • T n z) := fun _ => ih.1.const_smul _
    have hv : Van (fun (_ : D) z => (1/27 : ℝ) • T n z) := by
      intro d z hz
      exact van_of (f := fun z => (1/27:ℝ) • T n z) (r := 0.9) (by norm_num)
        (fun w hw => by simp [ih.2 w hw]) z hz
    refine ⟨contDiff_Φ hc, fun z hz => ?_⟩
    exact (Φ_far hv (fun d => (hc d).differentiable one_ne_zero) (far hz)).1

lemma T_diff (n : ℕ) : Differentiable ℝ (T n) := (T_prop n).1.differentiable one_ne_zero

lemma fderiv_T_zero {n : ℕ} {z : X} (hz : 0.9 < ‖z‖) : fderiv ℝ (T n) z = 0 := by
  have hev : T n =ᶠ[𝓝 z] fun _ => (0:Y) := by
    have : {w : X | 0.9 < ‖w‖} ∈ 𝓝 z :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hz
    filter_upwards [this] with w hw using (T_prop n).2 w hw
  rw [hev.fderiv_eq]; simp

lemma T_van (n : ℕ) : Van (fun (_ : D) z => (1/27 : ℝ) • T n z) := by
  intro d z hz
  exact van_of (f := fun z => (1/27:ℝ) • T n z) (r := 0.9) (by norm_num)
    (fun w hw => by simp [(T_prop n).2 w hw]) z hz

lemma T_sdiff (n : ℕ) : ∀ d : D, Differentiable ℝ ((fun (_ : D) z => (1/27 : ℝ) • T n z) d) :=
  fun _ x => ((T_diff n) x).const_smul (1/27:ℝ)

lemma fderiv_sT (n : ℕ) (z : X) :
    fderiv ℝ (fun z => (1/27:ℝ) • T n z) z = (1/27:ℝ) • fderiv ℝ (T n) z :=
  (((T_diff n) z).hasFDerivAt.const_smul (1/27:ℝ)).fderiv

lemma T_succ_near {n : ℕ} {x : X} {d : D} (h : ‖(10:ℝ) • x - t d‖ < 1) :
    T (n+1) x = (1/27:ℝ) • T n ((10:ℝ) • x - t d) ∧
    fderiv ℝ (T (n+1)) x = (10:ℝ) • (1/27:ℝ) • fderiv ℝ (T n) ((10:ℝ) • x - t d) := by
  have := Φ_near (T_van n) (T_sdiff n) h
  refine ⟨this.1, ?_⟩
  show fderiv ℝ (Φ _) x = _
  rw [this.2, fderiv_sT]

lemma T_succ_far {n : ℕ} {x : X} (h : ∀ d, 1 ≤ ‖(10:ℝ) • x - t d‖) :
    T (n+1) x = 0 ∧ fderiv ℝ (T (n+1)) x = 0 :=
  Φ_far (T_van n) (T_sdiff n) h

lemma gP_diff : ∀ d, Differentiable ℝ (gP d) := fun d => (gP_contDiff d).differentiable one_ne_zero

lemma fderiv_gP (d : D) (z : X) :
    fderiv ℝ (gP d) z = (fderiv ℝ (β : X → ℝ) z).smulRight (c d) :=
  fderiv_smul_const ((β_contDiff.differentiable one_ne_zero) z) (c d)

lemma T0_near {x : X} {d : D} (h : ‖(10:ℝ) • x - t d‖ < 1) :
    T 0 x = β ((10:ℝ) • x - t d) • c d ∧
    fderiv ℝ (T 0) x = (10:ℝ) • (fderiv ℝ (β : X → ℝ) ((10:ℝ) • x - t d)).smulRight (c d) := by
  have := Φ_near gP_van gP_diff h
  refine ⟨this.1, ?_⟩
  show fderiv ℝ (Φ _) x = _
  rw [this.2, fderiv_gP]

lemma T0_far {x : X} (h : ∀ d, 1 ≤ ‖(10:ℝ) • x - t d‖) :
    T 0 x = 0 ∧ fderiv ℝ (T 0) x = 0 :=
  Φ_far gP_van gP_diff h

lemma fderiv_β_inner {z : X} (hz : ‖z‖ < 0.95) : fderiv ℝ (β : X → ℝ) z = 0 := by
  have : z ∈ ball (0:X) β.rIn := by simp [β]; exact hz
  rw [(β.eventuallyEq_one_of_mem_ball this).fderiv_eq]
  simp

lemma β_inner {z : X} (hz : ‖z‖ ≤ 0.95) : β z = 1 :=
  β.one_of_mem_closedBall (by simp [β]; exact hz)

def Good (L : X →L[ℝ] Y) : Prop := ∃ v : Y, ∀ w, ∃ s : ℝ, L w = s • v

lemma T_good (n : ℕ) (x : X) : Good (fderiv ℝ (T n) x) := by
  induction n generalizing x with
  | zero =>
    by_cases h : ∃ d, ‖(10:ℝ) • x - t d‖ < 1
    · obtain ⟨d, hd⟩ := h
      rw [(T0_near hd).2]
      refine ⟨c d, fun w => ⟨10 * fderiv ℝ (β : X → ℝ) ((10:ℝ) • x - t d) w, ?_⟩⟩
      simp [mul_smul]
    · push Not at h
      rw [(T0_far fun d => h d).2]
      exact ⟨0, fun w => ⟨0, by simp⟩⟩
  | succ n ih =>
    by_cases h : ∃ d, ‖(10:ℝ) • x - t d‖ < 1
    · obtain ⟨d, hd⟩ := h
      rw [(T_succ_near hd).2]
      obtain ⟨v, hv⟩ := ih ((10:ℝ) • x - t d)
      refine ⟨v, fun w => ?_⟩
      obtain ⟨s, hs⟩ := hv w
      exact ⟨10 * (1/27) * s, by simp [hs, mul_smul]⟩
    · push Not at h
      rw [(T_succ_far fun d => h d).2]
      exact ⟨0, fun w => ⟨0, by simp⟩⟩

lemma T_cross (n j : ℕ) (x : X) :
    fderiv ℝ (T n) x = 0 ∨ fderiv ℝ (T (n + j + 1)) x = 0 := by
  induction n generalizing x with
  | zero =>
    by_cases h : ∃ d, ‖(10:ℝ) • x - t d‖ < 1
    · obtain ⟨d, hd⟩ := h
      by_cases hz : ‖(10:ℝ) • x - t d‖ ≤ 0.9
      · left
        rw [(T0_near hd).2, fderiv_β_inner (by linarith)]
        simp
      · right
        rw [show 0 + j + 1 = j + 1 by omega, (T_succ_near hd).2, fderiv_T_zero (by linarith)]
        simp
    · push Not at h
      left; exact (T0_far fun d => h d).2
  | succ n ih =>
    by_cases h : ∃ d, ‖(10:ℝ) • x - t d‖ < 1
    · obtain ⟨d, hd⟩ := h
      rw [show n + 1 + j + 1 = (n + j + 1) + 1 by omega, (T_succ_near hd).2, (T_succ_near hd).2]
      rcases ih ((10:ℝ) • x - t d) with h1 | h1
      · left; simp [h1]
      · right; simp [h1]
    · push Not at h
      left; exact (T_succ_far fun d => h d).2

lemma T0_cpt : HasCompactSupport (T 0) :=
  HasCompactSupport.intro (isCompact_closedBall (0:X) 0.9) fun x hx => by
    simp only [mem_closedBall, dist_zero_right, not_le] at hx
    exact (T_prop 0).2 x hx

lemma T_bound : ∃ M0 M1 : ℝ, ∀ n x, ‖T n x‖ ≤ M0 * (1/27:ℝ)^n ∧
    ‖fderiv ℝ (T n) x‖ ≤ M1 * (10/27:ℝ)^n := by
  obtain ⟨M0, h0⟩ := ((T_prop 0).1.continuous).bounded_above_of_compact_support T0_cpt
  obtain ⟨M1, h1⟩ := ((T_prop 0).1.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (T0_cpt.fderiv (𝕜 := ℝ))
  have hM0 : 0 ≤ M0 := le_trans (norm_nonneg _) (h0 0)
  have hM1 : 0 ≤ M1 := le_trans (norm_nonneg _) (h1 0)
  refine ⟨M0, M1, fun n => ?_⟩
  induction n with
  | zero => intro x; simpa using ⟨h0 x, h1 x⟩
  | succ n ih =>
    intro x
    by_cases h : ∃ d, ‖(10:ℝ) • x - t d‖ < 1
    · obtain ⟨d, hd⟩ := h
      rw [(T_succ_near hd).1, (T_succ_near hd).2, norm_smul, norm_smul, norm_smul]
      obtain ⟨a, b⟩ := ih ((10:ℝ) • x - t d)
      constructor
      · rw [pow_succ]; norm_num; nlinarith
      · rw [pow_succ]; norm_num; nlinarith
    · push Not at h
      rw [(T_succ_far fun d => h d).1, (T_succ_far fun d => h d).2]
      simp only [norm_zero]
      constructor <;> positivity

noncomputable def F (x : X) : Y := ∑' n, T n x

lemma T_summable (x : X) : Summable fun n => T n x := by
  obtain ⟨M0, M1, hb⟩ := T_bound
  exact Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M0)
    fun n => (hb n x).1

lemma F_contDiff : ContDiff ℝ 1 F := by
  obtain ⟨M0, M1, hb⟩ := T_bound
  have g0 := (summable_geometric_of_lt_one (r := (1/27:ℝ)) (by norm_num) (by norm_num)).mul_left M0
  have g1 := (summable_geometric_of_lt_one (r := (10/27:ℝ)) (by norm_num) (by norm_num)).mul_left M1
  refine contDiff_tsum (v := fun k n => if k = 0 then M0 * (1/27:ℝ)^n else M1 * (10/27:ℝ)^n)
    (fun n => (T_prop n).1) (fun k _ => ?_) (fun k n x hk => ?_)
  · by_cases hk : k = 0
    · simp only [hk, if_true]; exact g0
    · simp only [hk, if_false]; exact g1
  · have hk' : k ≤ 1 := by exact_mod_cast hk
    interval_cases k
    · simp only [if_true, norm_iteratedFDeriv_zero]; exact (hb n x).1
    · simp only [one_ne_zero, if_false, norm_iteratedFDeriv_one]; exact (hb n x).2

lemma fderiv_F (x : X) : fderiv ℝ F x = ∑' n, fderiv ℝ (T n) x := by
  obtain ⟨M0, M1, hb⟩ := T_bound
  have g1 := (summable_geometric_of_lt_one (r := (10/27:ℝ)) (by norm_num) (by norm_num)).mul_left M1
  exact fderiv_tsum_apply g1 T_diff (fun n x => (hb n x).2) (T_summable 0) x

lemma good_not_surj {L : X →L[ℝ] Y} (h : Good L) : ¬ Function.Surjective L := by
  intro hs
  obtain ⟨v, hv⟩ := h
  obtain ⟨w0, hw0⟩ := hs ![1, 0]
  obtain ⟨w1, hw1⟩ := hs ![0, 1]
  obtain ⟨s0, hs0⟩ := hv w0
  obtain ⟨s1, hs1⟩ := hv w1
  rw [hw0] at hs0
  rw [hw1] at hs1
  have h1 := congrFun hs0 0
  have h2 := congrFun hs0 1
  have h3 := congrFun hs1 0
  have h4 := congrFun hs1 1
  simp at h1 h2 h3 h4
  rcases h2 with h | h <;> simp [h] at h1 h4

lemma F_not_surj (x : X) : ¬ Function.Surjective (fderiv ℝ F x) := by
  rw [fderiv_F]
  have : ∃ n0, ∀ n, n ≠ n0 → fderiv ℝ (T n) x = 0 := by
    by_cases h : ∃ n0, fderiv ℝ (T n0) x ≠ 0
    · obtain ⟨n0, hn0⟩ := h
      refine ⟨n0, fun n hn => ?_⟩
      rcases lt_or_gt_of_ne hn with hlt | hlt
      · obtain ⟨j, rfl⟩ : ∃ j, n0 = n + j + 1 := ⟨n0 - n - 1, by omega⟩
        exact (T_cross n j x).resolve_right hn0
      · obtain ⟨j, rfl⟩ : ∃ j, n = n0 + j + 1 := ⟨n - n0 - 1, by omega⟩
        exact (T_cross n0 j x).resolve_left hn0
    · push Not at h
      exact ⟨0, fun n _ => h n⟩
  obtain ⟨n0, hn0⟩ := this
  rw [tsum_eq_single n0 hn0]
  exact good_not_surj (T_good n0 x)

lemma F_self {x : X} {d : D} (h : ‖(10:ℝ) • x - t d‖ ≤ 0.9) :
    F x = c d + (1/27:ℝ) • F ((10:ℝ) • x - t d) := by
  have h1 : ‖(10:ℝ) • x - t d‖ < 1 := by linarith
  unfold F
  rw [(T_summable x).tsum_eq_zero_add, (T0_near h1).1, β_inner (by linarith), one_smul]
  congr 1
  rw [← tsum_const_smul'']
  exact tsum_congr fun n => (T_succ_near h1).1

def S : Set Y := {y | ∀ i, 0 ≤ y i ∧ y i ≤ 1}

lemma cov1 {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : ∃ i : Fin 27, 0 ≤ 27 * r - i ∧ 27 * r - i ≤ 1 := by
  by_cases hf : ⌊27 * r⌋₊ ≤ 26
  · refine ⟨⟨⌊27 * r⌋₊, by omega⟩, ?_, ?_⟩
    · have := Nat.floor_le (show 0 ≤ 27 * r by linarith); simp; linarith
    · have := Nat.lt_floor_add_one (27 * r); simp; linarith
  · refine ⟨⟨26, by norm_num⟩, ?_, ?_⟩
    · have h27 : (27:ℕ) ≤ ⌊27 * r⌋₊ := by omega
      have := (Nat.le_floor_iff (show 0 ≤ 27 * r by linarith)).1 h27
      push_cast at this; simp; linarith
    · simp; linarith

lemma cov {y : Y} (hy : y ∈ S) : ∃ d : D, (27:ℝ) • (y - c d) ∈ S := by
  obtain ⟨i, hi⟩ := cov1 (hy 0).1 (hy 0).2
  obtain ⟨j, hj⟩ := cov1 (hy 1).1 (hy 1).2
  refine ⟨(i, j), fun l => ?_⟩
  have hc0 : c (i, j) 0 = (i : ℝ) / 27 := rfl
  have hc1 : c (i, j) 1 = (j : ℝ) / 27 := rfl
  fin_cases l
  · show 0 ≤ (27:ℝ) * (y 0 - c (i, j) 0) ∧ (27:ℝ) * (y 0 - c (i, j) 0) ≤ 1
    rw [hc0]; constructor <;> linarith [hi.1, hi.2]
  · show 0 ≤ (27:ℝ) * (y 1 - c (i, j) 1) ∧ (27:ℝ) * (y 1 - c (i, j) 1) ≤ 1
    rw [hc1]; constructor <;> linarith [hj.1, hj.2]

lemma S_norm {y : Y} (hy : y ∈ S) : ‖y‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(hy i).1, (hy i).2]

lemma approx (N : ℕ) : ∀ y ∈ S, ∃ x : X, ‖x‖ ≤ 0.9 ∧ ‖F x - y‖ ≤ (‖F 0‖ + 1) * (1/27:ℝ)^N := by
  induction N with
  | zero =>
    intro y hy
    refine ⟨0, by norm_num, ?_⟩
    simp only [pow_zero, mul_one]
    linarith [norm_sub_le (F 0) y, S_norm hy]
  | succ N ih =>
    intro y hy
    obtain ⟨d, hd⟩ := cov hy
    obtain ⟨x', hx', hF⟩ := ih _ hd
    have he : (10:ℝ) • ((1/10:ℝ) • (x' + t d)) - t d = x' := by
      rw [smul_smul]; norm_num
    refine ⟨(1/10:ℝ) • (x' + t d), ?_, ?_⟩
    · rw [norm_smul]
      have := norm_add_le x' (t d)
      have := t_norm d
      norm_num; nlinarith
    · rw [F_self (by rw [he]; exact hx'), he]
      have : c d + (1/27:ℝ) • F x' - y = (1/27:ℝ) • (F x' - (27:ℝ) • (y - c d)) := by
        rw [smul_sub, smul_smul]; norm_num; abel
      rw [this, norm_smul, pow_succ]
      norm_num
      nlinarith

lemma S_sub_range : S ⊆ F '' closedBall (0:X) 0.9 := by
  intro y hy
  have hc : IsClosed (F '' closedBall (0:X) 0.9) :=
    ((isCompact_closedBall _ _).image F_contDiff.continuous).isClosed
  rw [← hc.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (‖F 0‖ + 1) by positivity)
    (show (1/27:ℝ) < 1 by norm_num)
  obtain ⟨x, hx, hF⟩ := approx N y hy
  refine ⟨F x, ⟨x, by simpa using hx, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hpos : 0 < ‖F 0‖ + 1 := by positivity
  calc ‖F x - y‖ ≤ (‖F 0‖ + 1) * (1/27:ℝ)^N := hF
    _ < (‖F 0‖ + 1) * (ε / (‖F 0‖ + 1)) := by gcongr
    _ = ε := by field_simp

lemma B_sub_S : ball (fun _ => (1/2:ℝ) : Y) (1/2) ⊆ S := by
  intro y hy i
  rw [mem_ball, dist_eq_norm] at hy
  have := lt_of_le_of_lt (norm_le_pi_norm (y - fun _ => (1/2:ℝ)) i) hy
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_lt] at this
  constructor <;> linarith [this.1, this.2]

end OMA.Mo88739Aux

open OMA.Mo88739Aux in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_88739.main) := by
  intro hmain
  let e3 := EuclideanSpace.equiv (Fin 3) ℝ
  let e2 := EuclideanSpace.equiv (Fin 2) ℝ
  let G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun x => e2.symm (F (e3 x))
  let V : Set (EuclideanSpace ℝ (Fin 2)) := e2 ⁻¹' (Metric.ball (fun _ => (1/2:ℝ) : Y) (1/2))
  have hGc : ContDiff ℝ 1 G := e2.symm.contDiff.comp (F_contDiff.comp e3.contDiff)
  have hV : IsOpen V := Metric.isOpen_ball.preimage e2.continuous
  have hVr : V ⊆ Set.range G := by
    intro y hy
    obtain ⟨x, -, hx⟩ := S_sub_range (B_sub_S hy)
    refine ⟨e3.symm x, ?_⟩
    simp only [G, ContinuousLinearEquiv.apply_symm_apply, hx, ContinuousLinearEquiv.symm_apply_apply]
  have hU : IsOpen (G ⁻¹' V) := hV.preimage hGc.continuous
  have hne : (G ⁻¹' V).Nonempty := by
    have hy : e2.symm (fun _ => (1/2:ℝ)) ∈ V := by
      show e2 (e2.symm (fun _ => (1/2:ℝ))) ∈ Metric.ball (fun _ => (1/2:ℝ) : Y) (1/2)
      rw [ContinuousLinearEquiv.apply_symm_apply]; exact Metric.mem_ball_self (by norm_num)
    obtain ⟨x, hx⟩ := hVr hy
    exact ⟨x, by show G x ∈ V; rw [hx]; exact hy⟩
  obtain ⟨x, -, hs⟩ := hmain (G ⁻¹' V) V G hU hV hne hGc.contDiffOn
    (Set.image_preimage_eq_of_subset hVr)
  have hF : HasFDerivAt F (fderiv ℝ F (e3 x)) (e3 x) :=
    ((F_contDiff.differentiable one_ne_zero) (e3 x)).hasFDerivAt
  have hG : HasFDerivAt G ((e2.symm : Y →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
      ((fderiv ℝ F (e3 x)).comp (e3 : EuclideanSpace ℝ (Fin 3) →L[ℝ] X))) x :=
    e2.symm.hasFDerivAt.comp x (hF.comp x e3.hasFDerivAt)
  rw [hG.fderiv] at hs
  apply F_not_surj (e3 x)
  intro w
  obtain ⟨u, hu⟩ := hs (e2.symm w)
  refine ⟨e3 u, ?_⟩
  have := congrArg e2 hu
  simpa using this
