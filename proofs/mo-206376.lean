import OMAStatements.S_mo_206376

open MeasureTheory
open OMA.S_mo_206376

namespace MO206376Proof

private abbrev S2 : Type := Space 2
private abbrev ST2 : Type := SpaceTime 2

private lemma fin2_eq (i : Fin 2) : i = 0 ∨ i = 1 := by
  match i with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma contDiff_coord0_S2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : S2 => x 0) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (0 : Fin 2)).contDiff

private lemma contDiff_coord1_S2 : ContDiff ℝ (⊤ : ℕ∞) (fun x : S2 => x 1) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) (1 : Fin 2)).contDiff

private lemma contDiff_coord0_ST2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ST2 => p.1 0) :=
  contDiff_coord0_S2.comp contDiff_fst

private lemma contDiff_coord1_ST2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ST2 => p.1 1) :=
  contDiff_coord1_S2.comp contDiff_fst

private lemma contDiff_t_ST2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ST2 => p.2) :=
  contDiff_snd

/-! ### Part 1: Basic properties of `expNegInvGlue`, `Real.smoothTransition`, and directional derivatives -/

private lemma fderiv_apply_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p v : E} {c : ℝ}
    (hf : DifferentiableAt ℝ f p)
    (hd : HasDerivAt (fun s : ℝ => f (p + s • v)) c 0) :
    fderiv ℝ f p v = c := by
  have hline : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
    have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const v
    rw [one_smul] at h1
    exact h1.const_add p
  have hf' : HasFDerivAt f (fderiv ℝ f p) (p + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (0 : ℝ) hline).unique hd

private lemma expNegInvGlue_eq_exp_of_pos {x : ℝ} (hx : 0 < x) :
    expNegInvGlue x = Real.exp (-x⁻¹) := by
  simp [expNegInvGlue, not_le.mpr hx]

private lemma expNegInvGlue_mono : Monotone expNegInvGlue := by
  intro a b hab
  by_cases ha : a ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos ha]
    exact expNegInvGlue.nonneg b
  · push Not at ha
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [expNegInvGlue_eq_exp_of_pos ha, expNegInvGlue_eq_exp_of_pos hb]
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff]
    exact inv_anti₀ ha hab

private lemma expNegInvGlue_strictMono_of_pos {a b : ℝ} (hb : 0 < b) (hab : a < b) :
    expNegInvGlue a < expNegInvGlue b := by
  by_cases ha : a ≤ 0
  · rw [expNegInvGlue.zero_of_nonpos ha]
    exact expNegInvGlue.pos_of_pos hb
  · push Not at ha
    rw [expNegInvGlue_eq_exp_of_pos ha, expNegInvGlue_eq_exp_of_pos hb]
    apply Real.exp_lt_exp.mpr
    rw [neg_lt_neg_iff]
    exact inv_strictAnti₀ ha hab

private lemma lt_of_expNegInvGlue_lt {a b : ℝ}
    (h : expNegInvGlue a < expNegInvGlue b) : a < b := by
  by_contra hle
  push Not at hle
  exact not_lt_of_ge (expNegInvGlue_mono hle) h

private lemma hasDerivAt_expNegInvGlue_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt expNegInvGlue (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
  have hev : (fun y : ℝ => Real.exp (-y⁻¹)) =ᶠ[nhds x] expNegInvGlue := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (expNegInvGlue_eq_exp_of_pos hy).symm
  have hd : HasDerivAt (fun y : ℝ => Real.exp (-y⁻¹)) (Real.exp (-x⁻¹) * (x ^ 2)⁻¹) x := by
    have h1 : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx.ne'
    have h2 : HasDerivAt (fun y : ℝ => -y⁻¹) ((x ^ 2)⁻¹) x := by
      have := h1.neg
      rw [neg_neg] at this
      exact this
    exact h2.exp
  exact hd.congr_of_eventuallyEq hev.symm

private lemma hasDerivAt_smoothTransition_half :
    HasDerivAt Real.smoothTransition 2 (1 / 2 : ℝ) := by
  have hpos : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 := hasDerivAt_expNegInvGlue_of_pos hpos
  have h2 : HasDerivAt (fun x : ℝ => expNegInvGlue (1 - x))
      (-(Real.exp (-(1 / 2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ 2)⁻¹)) (1 / 2 : ℝ) := by
    have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) (1 / 2 : ℝ) :=
      (hasDerivAt_id (1 / 2 : ℝ)).const_sub 1
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    have hcomp := (hasDerivAt_expNegInvGlue_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2)).comp
      (1 / 2 : ℝ) hsub
    have heq : (Real.exp (-(1 - 1 / 2 : ℝ)⁻¹) * ((1 - 1 / 2 : ℝ) ^ 2)⁻¹) * (-1) =
        -(Real.exp (-(1 / 2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ 2)⁻¹) := by norm_num
    rw [heq] at hcomp
    exact hcomp
  have hsum := h1.add h2
  have hden_ne : expNegInvGlue (1 / 2 : ℝ) + expNegInvGlue (1 - 1 / 2 : ℝ) ≠ 0 := by
    have hp : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos hpos
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h12]
    linarith
  have hdiv : HasDerivAt Real.smoothTransition
      ((Real.exp (-(1 / 2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ 2)⁻¹ *
          (expNegInvGlue (1 / 2 : ℝ) + expNegInvGlue (1 - 1 / 2 : ℝ)) -
        expNegInvGlue (1 / 2 : ℝ) *
          (Real.exp (-(1 / 2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ 2)⁻¹ +
            -(Real.exp (-(1 / 2 : ℝ)⁻¹) * ((1 / 2 : ℝ) ^ 2)⁻¹))) /
        (expNegInvGlue (1 / 2 : ℝ) + expNegInvGlue (1 - 1 / 2 : ℝ)) ^ 2) (1 / 2 : ℝ) :=
    h1.div hsum hden_ne
  convert hdiv using 1
  have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h12, expNegInvGlue_eq_exp_of_pos hpos]
  have hexp_ne : Real.exp (-(1 / 2 : ℝ)⁻¹) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp_ne]
  ring

/-! ### Part 2: Smooth bounded domain `Ω0`, subdomain `D0 ⊂ Ω0 × (0, 4)`, `ω0`, and `Γ0` -/

private def Ω0 : Set S2 := {x | x 0 ^ 2 + x 1 ^ 2 < 4}
private def ρΩ0 (x : S2) : ℝ := x 0 ^ 2 + x 1 ^ 2 - 4
private def ω0 : Set S2 := {x | x 0 ^ 2 + x 1 ^ 2 < 1}
private def Γ0 : Set S2 := frontier Ω0

private noncomputable def ψR (s : ℝ) : ℝ :=
  expNegInvGlue (s - 1) / expNegInvGlue 3

private noncomputable def ψT (t : ℝ) : ℝ :=
  (expNegInvGlue (1 - t) + expNegInvGlue (t - 3)) / expNegInvGlue 1

private noncomputable def ρD0 (p : ST2) : ℝ :=
  ψR (p.1 0 ^ 2 + p.1 1 ^ 2) + ψT p.2 - 1

private def D0 : Set ST2 := {p | ρD0 p < 0}

private lemma contDiff_ρΩ0 : ContDiff ℝ (⊤ : ℕ∞) ρΩ0 :=
  ((contDiff_coord0_S2.pow 2).add (contDiff_coord1_S2.pow 2)).sub contDiff_const

private lemma isOpen_ball2 (r : ℝ) : IsOpen {x : S2 | x 0 ^ 2 + x 1 ^ 2 < r} :=
  isOpen_lt ((continuous_apply 0 |>.pow 2).add (continuous_apply 1 |>.pow 2)) continuous_const

private lemma isConnected_ball2 {r : ℝ} (hr : 0 < r) :
    IsConnected {x : S2 | x 0 ^ 2 + x 1 ^ 2 < r} := by
  refine ⟨⟨0, by simp [hr]⟩, ?_⟩
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  change (a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2 < r
  have h0 : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have : a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 = a * b * (x 0 - y 0) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 0 - y 0)]
  have h1 : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
    have : a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2 = a * b * (x 1 - y 1) ^ 2 := by
      have ha' : a = 1 - b := by linarith
      rw [ha']; ring
    nlinarith [mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
  have ha_lt : a * (x 0 ^ 2 + x 1 ^ 2) + b * (y 0 ^ 2 + y 1 ^ 2) < (a + b) * r := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp [hy]
    · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]
  rw [hab, one_mul] at ha_lt
  linarith

private lemma isBounded_ball2 (r : ℝ) (hr : 0 ≤ r) :
    Bornology.IsBounded {x : S2 | x 0 ^ 2 + x 1 ^ 2 < r ^ 2} := by
  refine (Metric.isBounded_closedBall (x := (0 : S2)) (r := r)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  intro i
  rcases fin2_eq i with rfl | rfl
  · rw [Real.norm_eq_abs]; nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
  · rw [Real.norm_eq_abs]; nlinarith [sq_abs (x 1), sq_nonneg (x 0)]

private lemma ρΩ0_eq_zero_of_mem_frontier {x : S2} (hx : x ∈ frontier Ω0) :
    x 0 ^ 2 + x 1 ^ 2 = 4 := by
  have hcl : x ∈ closure Ω0 := hx.1
  have hnot : x ∉ Ω0 := by
    intro hmem
    exact hx.2 ((isOpen_ball2 4).interior_eq.symm ▸ hmem)
  have hle : ρΩ0 x ≤ 0 := by
    have hsub : Ω0 ⊆ {y : S2 | ρΩ0 y ≤ 0} := fun y hy => by
      simp only [Ω0, Set.mem_ofPred_eq] at hy
      simp only [Set.mem_ofPred_eq, ρΩ0]; linarith
    have hclosed : IsClosed {y : S2 | ρΩ0 y ≤ 0} :=
      isClosed_le contDiff_ρΩ0.continuous continuous_const
    exact closure_minimal hsub hclosed hcl
  simp only [Ω0, Set.mem_ofPred_eq] at hnot
  simp only [ρΩ0] at hle
  linarith

private lemma isSmoothBoundedDomain_Ω0 : IsSmoothBoundedDomain Ω0 ρΩ0 := by
  refine ⟨isOpen_ball2 4, isConnected_ball2 (by norm_num), ?_, contDiff_ρΩ0, ?_, ?_⟩
  · have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [Ω0, h4]
    exact isBounded_ball2 2 (by norm_num)
  · intro x
    simp [Ω0, ρΩ0]
  · intro x hx hzero
    have hsq := ρΩ0_eq_zero_of_mem_frontier hx
    have hdiff : DifferentiableAt ℝ ρΩ0 x :=
      contDiff_ρΩ0.differentiable (by simp) x
    have h0 : fderiv ℝ ρΩ0 x (Pi.single 0 1) = 2 * x 0 := by
      refine fderiv_apply_eq_of_hasDerivAt hdiff ?_
      have hfun : (fun s : ℝ => ρΩ0 (x + s • Pi.single 0 1)) =
          fun s : ℝ => (x 0 + s) ^ 2 + x 1 ^ 2 - 4 := by
        ext s; simp [ρΩ0]
      rw [hfun]
      have hd : HasDerivAt (fun s : ℝ => (x 0 + s) ^ 2 + x 1 ^ 2 - 4)
          (2 * (x 0 + 0) ^ 1 * 1) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_add (x 0)).pow 2).add_const (x 1 ^ 2) |>.sub_const 4
      simpa using hd
    have h1 : fderiv ℝ ρΩ0 x (Pi.single 1 1) = 2 * x 1 := by
      refine fderiv_apply_eq_of_hasDerivAt hdiff ?_
      have hfun : (fun s : ℝ => ρΩ0 (x + s • Pi.single 1 1)) =
          fun s : ℝ => x 0 ^ 2 + (x 1 + s) ^ 2 - 4 := by
        ext s; simp [ρΩ0]
      rw [hfun]
      have hd : HasDerivAt (fun s : ℝ => x 0 ^ 2 + (x 1 + s) ^ 2 - 4)
          (2 * (x 1 + 0) ^ 1 * 1) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).pow 2).const_add (x 0 ^ 2)).sub_const 4
      simpa using hd
    rw [hzero] at h0 h1
    simp at h0 h1
    nlinarith

private lemma isOpen_ω0 : IsOpen ω0 := isOpen_ball2 1
private lemma isConnected_ω0 : IsConnected ω0 := isConnected_ball2 (by norm_num)
private lemma ω0_subset_Ω0 : ω0 ⊆ Ω0 := fun x hx => by
  simp only [ω0, Ω0, Set.mem_ofPred_eq] at hx ⊢; linarith

private lemma Γ0_nonempty : Γ0.Nonempty := by
  refine ⟨![2, 0], ?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min 1 (ε / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hε)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    refine ⟨![2 - δ, 0], ?_, ?_⟩
    · simp only [Ω0, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      nlinarith
    · rw [dist_eq_norm, pi_norm_lt_iff hε]
      intro i
      rcases fin2_eq i with rfl | rfl
      · simp [Real.norm_eq_abs, abs_of_pos hδ_pos, hδ_lt]
      · simp [hε]
  · have hopen : IsOpen Ω0 := isOpen_ball2 4
    rw [hopen.interior_eq]
    simp [Ω0]
    norm_num

private lemma contDiff_ψR : ContDiff ℝ (⊤ : ℕ∞) ψR :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).div_const _

private lemma contDiff_ψT : ContDiff ℝ (⊤ : ℕ∞) ψT :=
  ((expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).add
    (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const))).div_const _

private lemma contDiff_ρD0 : ContDiff ℝ (⊤ : ℕ∞) ρD0 :=
  ((contDiff_ψR.comp ((contDiff_coord0_ST2.pow 2).add (contDiff_coord1_ST2.pow 2))).add
    (contDiff_ψT.comp contDiff_t_ST2)).sub contDiff_const

private lemma ψR_nonneg (s : ℝ) : 0 ≤ ψR s :=
  div_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

private lemma ψT_nonneg (t : ℝ) : 0 ≤ ψT t :=
  div_nonneg (add_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)) (expNegInvGlue.nonneg _)

private lemma ψR_mono : Monotone ψR := fun _ _ hab =>
  div_le_div_of_nonneg_right (expNegInvGlue_mono (by linarith)) (expNegInvGlue.nonneg _)

private lemma D0_subset_Q : D0 ⊆ Ω0 ×ˢ Set.Ioo (0 : ℝ) 4 := by
  intro ⟨x, t⟩ hp
  simp only [D0, ρD0, Set.mem_ofPred_eq, sub_lt_zero] at hp
  have hR_lt : ψR (x 0 ^ 2 + x 1 ^ 2) < 1 := by linarith [ψT_nonneg t]
  have hT_lt : ψT t < 1 := by linarith [ψR_nonneg (x 0 ^ 2 + x 1 ^ 2)]
  have hβ3 : 0 < expNegInvGlue 3 := expNegInvGlue.pos_of_pos (by norm_num)
  have hβ1 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos (by norm_num)
  have hR_lt' : expNegInvGlue (x 0 ^ 2 + x 1 ^ 2 - 1) < expNegInvGlue 3 := by
    unfold ψR at hR_lt
    rwa [div_lt_one hβ3] at hR_lt
  have hx : x 0 ^ 2 + x 1 ^ 2 < 4 := by
    have := lt_of_expNegInvGlue_lt hR_lt'
    linarith
  have hT_lt' : expNegInvGlue (1 - t) + expNegInvGlue (t - 3) < expNegInvGlue 1 := by
    unfold ψT at hT_lt
    rwa [div_lt_one hβ1] at hT_lt
  have ht0 : 0 < t := by
    have h1 : expNegInvGlue (1 - t) < expNegInvGlue 1 := by
      linarith [expNegInvGlue.nonneg (t - 3)]
    have := lt_of_expNegInvGlue_lt h1
    linarith
  have ht4 : t < 4 := by
    have h2 : expNegInvGlue (t - 3) < expNegInvGlue 1 := by
      linarith [expNegInvGlue.nonneg (1 - t)]
    have := lt_of_expNegInvGlue_lt h2
    linarith
  exact ⟨hx, ht0, ht4⟩

private lemma isOpen_D0 : IsOpen D0 :=
  isOpen_lt contDiff_ρD0.continuous continuous_const

private lemma mem_D0_center : ((0 : S2), (2 : ℝ)) ∈ D0 := by
  simp only [D0, ρD0, ψR, ψT, Set.mem_ofPred_eq]
  have h1 : expNegInvGlue ((0 : S2) 0 ^ 2 + (0 : S2) 1 ^ 2 - 1) = 0 :=
    expNegInvGlue.zero_of_nonpos (by norm_num)
  have h2 : expNegInvGlue (1 - (2 : ℝ)) = 0 :=
    expNegInvGlue.zero_of_nonpos (by norm_num)
  have h3 : expNegInvGlue ((2 : ℝ) - 3) = 0 :=
    expNegInvGlue.zero_of_nonpos (by norm_num)
  rw [h1, h2, h3]
  norm_num

private lemma isConnected_D0 : IsConnected D0 := by
  apply IsPathConnected.isConnected
  refine ⟨((0 : S2), (2 : ℝ)), mem_D0_center, ?_⟩
  intro ⟨x, t⟩ hp
  refine ⟨{
    toFun := fun s => ((s : ℝ) • x, 2 + (s : ℝ) * (t - 2))
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_subtype_val.smul continuous_const
      · exact continuous_const.add (continuous_subtype_val.mul continuous_const)
    source' := by simp
    target' := by simp }, ?_⟩
  intro ⟨s, hs0, hs1⟩
  simp only [D0, ρD0, Set.mem_ofPred_eq] at hp ⊢
  change ψR ((s * x 0) ^ 2 + (s * x 1) ^ 2) + ψT (2 + s * (t - 2)) - 1 < 0
  have hR_le : ψR ((s * x 0) ^ 2 + (s * x 1) ^ 2) ≤ ψR (x 0 ^ 2 + x 1 ^ 2) := by
    apply ψR_mono
    have hs2 : s ^ 2 ≤ 1 := by nlinarith
    have heq : (s * x 0) ^ 2 + (s * x 1) ^ 2 = s ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
    rw [heq]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hT_le : ψT (2 + s * (t - 2)) ≤ ψT t := by
    unfold ψT
    apply div_le_div_of_nonneg_right _ (expNegInvGlue.nonneg _)
    rcases le_total t 2 with ht | ht
    · have hleft : 1 - (2 + s * (t - 2)) ≤ 1 - t := by nlinarith
      have hright : 2 + s * (t - 2) - 3 ≤ 0 := by nlinarith
      rw [expNegInvGlue.zero_of_nonpos hright]
      linarith [expNegInvGlue_mono hleft, expNegInvGlue.nonneg (t - 3)]
    · have hleft : 1 - (2 + s * (t - 2)) ≤ 0 := by nlinarith
      have hright : 2 + s * (t - 2) - 3 ≤ t - 3 := by nlinarith
      rw [expNegInvGlue.zero_of_nonpos hleft]
      linarith [expNegInvGlue_mono hright, expNegInvGlue.nonneg (1 - t)]
  linarith

private lemma ρD0_eq_zero_of_mem_frontier {p : ST2} (hp : p ∈ frontier D0) : ρD0 p = 0 := by
  have hcl : p ∈ closure D0 := hp.1
  have hnot : p ∉ D0 := by
    intro hmem
    exact hp.2 (isOpen_D0.interior_eq.symm ▸ hmem)
  have hle : ρD0 p ≤ 0 := by
    have hsub : D0 ⊆ {q : ST2 | ρD0 q ≤ 0} := fun q (hq : ρD0 q < 0) =>
      show ρD0 q ≤ 0 from le_of_lt hq
    have hclosed : IsClosed {q : ST2 | ρD0 q ≤ 0} :=
      isClosed_le contDiff_ρD0.continuous continuous_const
    exact closure_minimal hsub hclosed hcl
  simp only [D0, Set.mem_ofPred_eq] at hnot
  linarith

private lemma isSmoothBoundedDomain_D0 : IsSmoothBoundedDomain D0 ρD0 := by
  refine ⟨isOpen_D0, isConnected_D0, ?_, contDiff_ρD0, fun _ => Iff.rfl, ?_⟩
  · refine (isSmoothBoundedDomain_Ω0.2.2.1.prod (Metric.isBounded_Ioo (0 : ℝ) 4)).subset D0_subset_Q
  · intro ⟨x, t⟩ hp hzero
    have hρ0 := ρD0_eq_zero_of_mem_frontier hp
    simp only [ρD0] at hρ0
    have hdiff : DifferentiableAt ℝ ρD0 (x, t) :=
      contDiff_ρD0.differentiable (by simp) (x, t)
    have hpos_or : 0 < ψR (x 0 ^ 2 + x 1 ^ 2) ∨ 0 < ψT t := by
      by_contra h
      push Not at h
      linarith
    rcases hpos_or with hRpos | hTpos
    · have hβ3 : 0 < expNegInvGlue 3 := expNegInvGlue.pos_of_pos (by norm_num)
      have hspos : 0 < x 0 ^ 2 + x 1 ^ 2 - 1 := by
        by_contra hle
        push Not at hle
        unfold ψR at hRpos
        rw [expNegInvGlue.zero_of_nonpos hle, zero_div] at hRpos
        exact lt_irrefl 0 hRpos
      have hdβ := hasDerivAt_expNegInvGlue_of_pos hspos
      set c := Real.exp (-(x 0 ^ 2 + x 1 ^ 2 - 1)⁻¹) * ((x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2)⁻¹ /
        expNegInvGlue 3
      have hc_pos : 0 < c := by positivity
      have h0 : fderiv ℝ ρD0 (x, t) (Pi.single 0 1, 0) = c * (2 * x 0) := by
        refine fderiv_apply_eq_of_hasDerivAt hdiff ?_
        have hfun : (fun s : ℝ => ρD0 ((x, t) + s • (Pi.single 0 1, 0))) =
            fun s : ℝ => ψR ((x 0 + s) ^ 2 + x 1 ^ 2) + ψT t - 1 := by
          ext s; simp [ρD0]
        rw [hfun]
        have hinner : HasDerivAt (fun s : ℝ => (x 0 + s) ^ 2 + x 1 ^ 2 - 1) (2 * x 0) 0 := by
          simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (x 0)).pow 2).add_const (x 1 ^ 2)).sub_const 1
        have hcomp : HasDerivAt (fun s : ℝ => ψR ((x 0 + s) ^ 2 + x 1 ^ 2)) (c * (2 * x 0)) 0 := by
          have hdβ' : HasDerivAt expNegInvGlue
              (Real.exp (-(x 0 ^ 2 + x 1 ^ 2 - 1)⁻¹) * ((x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2)⁻¹)
              ((x 0 + 0) ^ 2 + x 1 ^ 2 - 1) := by simpa using hdβ
          have h1 := hdβ'.comp (0 : ℝ) hinner
          simpa [ψR, c, Function.comp_def, div_mul_eq_mul_div] using h1.div_const (expNegInvGlue 3)
        simpa using (hcomp.add_const (ψT t)).sub_const 1
      have h1 : fderiv ℝ ρD0 (x, t) (Pi.single 1 1, 0) = c * (2 * x 1) := by
        refine fderiv_apply_eq_of_hasDerivAt hdiff ?_
        have hfun : (fun s : ℝ => ρD0 ((x, t) + s • (Pi.single 1 1, 0))) =
            fun s : ℝ => ψR (x 0 ^ 2 + (x 1 + s) ^ 2) + ψT t - 1 := by
          ext s; simp [ρD0]
        rw [hfun]
        have hinner : HasDerivAt (fun s : ℝ => x 0 ^ 2 + (x 1 + s) ^ 2 - 1) (2 * x 1) 0 := by
          simpa using ((((hasDerivAt_id (0 : ℝ)).const_add (x 1)).pow 2).const_add (x 0 ^ 2)).sub_const 1
        have hcomp : HasDerivAt (fun s : ℝ => ψR (x 0 ^ 2 + (x 1 + s) ^ 2)) (c * (2 * x 1)) 0 := by
          have hdβ' : HasDerivAt expNegInvGlue
              (Real.exp (-(x 0 ^ 2 + x 1 ^ 2 - 1)⁻¹) * ((x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2)⁻¹)
              (x 0 ^ 2 + (x 1 + 0) ^ 2 - 1) := by simpa using hdβ
          have h1 := hdβ'.comp (0 : ℝ) hinner
          simpa [ψR, c, Function.comp_def, div_mul_eq_mul_div] using h1.div_const (expNegInvGlue 3)
        simpa using (hcomp.add_const (ψT t)).sub_const 1
      rw [hzero] at h0 h1
      simp at h0 h1
      have hx0 : x 0 = 0 := h0.resolve_left hc_pos.ne'
      have hx1 : x 1 = 0 := h1.resolve_left hc_pos.ne'
      rw [hx0, hx1] at hspos
      norm_num at hspos
    · have hβ1 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos (by norm_num)
      have ht_or : t < 1 ∨ 3 < t := by
        by_contra h
        push Not at h
        unfold ψT at hTpos
        rw [expNegInvGlue.zero_of_nonpos (x := 1 - t) (by linarith),
            expNegInvGlue.zero_of_nonpos (x := t - 3) (by linarith), add_zero, zero_div] at hTpos
        exact lt_irrefl 0 hTpos
      rcases ht_or with ht1 | ht3
      · have hpos : 0 < 1 - t := by linarith
        have hdt : fderiv ℝ ρD0 (x, t) (0, 1) =
            -(Real.exp (-(1 - t)⁻¹) * ((1 - t) ^ 2)⁻¹) / expNegInvGlue 1 := by
          refine fderiv_apply_eq_of_hasDerivAt hdiff ?_
          have hfun : (fun s : ℝ => ρD0 ((x, t) + s • (0, 1))) =
              fun s : ℝ => ψR (x 0 ^ 2 + x 1 ^ 2) + ψT (t + s) - 1 := by
            ext s; simp [ρD0]
          rw [hfun]
          have hd1 : HasDerivAt (fun s : ℝ => expNegInvGlue (1 - (t + s)))
              (-(Real.exp (-(1 - t)⁻¹) * ((1 - t) ^ 2)⁻¹)) 0 := by
            have hlin : HasDerivAt (fun s : ℝ => 1 - (t + s)) (-1) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).const_sub 1
            have hd0 : HasDerivAt expNegInvGlue (Real.exp (-(1 - t)⁻¹) * ((1 - t) ^ 2)⁻¹)
                (1 - (t + 0)) := by simpa using hasDerivAt_expNegInvGlue_of_pos hpos
            have hcomp := hd0.comp (0 : ℝ) hlin
            simpa [Function.comp_def, mul_neg] using hcomp
          have hd2 : HasDerivAt (fun s : ℝ => expNegInvGlue ((t + s) - 3)) 0 0 := by
            have hev : (fun s : ℝ => expNegInvGlue ((t + s) - 3)) =ᶠ[nhds (0 : ℝ)] 0 := by
              filter_upwards [isOpen_Iio.mem_nhds (show (0 : ℝ) < 3 - t by linarith)] with s hs
              rw [Set.mem_Iio] at hs
              exact expNegInvGlue.zero_of_nonpos (by linarith)
            exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
          have hdT : HasDerivAt (fun s : ℝ => ψT (t + s))
              (-(Real.exp (-(1 - t)⁻¹) * ((1 - t) ^ 2)⁻¹) / expNegInvGlue 1) 0 := by
            simpa [ψT] using (hd1.add hd2).div_const (expNegInvGlue 1)
          simpa using (hdT.const_add (ψR (x 0 ^ 2 + x 1 ^ 2))).sub_const 1
        rw [hzero] at hdt
        simp at hdt
        have hneg : -(Real.exp (-(1 - t)⁻¹) * ((1 - t) ^ 2)⁻¹) / expNegInvGlue 1 < 0 := by
          have : 0 < Real.exp (-(1 - t)⁻¹) * ((1 - t) ^ 2)⁻¹ / expNegInvGlue 1 := by positivity
          linarith [neg_div (expNegInvGlue 1) (Real.exp (-(1 - t)⁻¹) * ((1 - t) ^ 2)⁻¹)]
        linarith
      · have hpos : 0 < t - 3 := by linarith
        have hdt : fderiv ℝ ρD0 (x, t) (0, 1) =
            (Real.exp (-(t - 3)⁻¹) * ((t - 3) ^ 2)⁻¹) / expNegInvGlue 1 := by
          refine fderiv_apply_eq_of_hasDerivAt hdiff ?_
          have hfun : (fun s : ℝ => ρD0 ((x, t) + s • (0, 1))) =
              fun s : ℝ => ψR (x 0 ^ 2 + x 1 ^ 2) + ψT (t + s) - 1 := by
            ext s; simp [ρD0]
          rw [hfun]
          have hd1 : HasDerivAt (fun s : ℝ => expNegInvGlue (1 - (t + s))) 0 0 := by
            have hev : (fun s : ℝ => expNegInvGlue (1 - (t + s))) =ᶠ[nhds (0 : ℝ)] 0 := by
              filter_upwards [isOpen_Ioi.mem_nhds (show 1 - t < (0 : ℝ) by linarith)] with s hs
              rw [Set.mem_Ioi] at hs
              exact expNegInvGlue.zero_of_nonpos (by linarith)
            exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev
          have hd2 : HasDerivAt (fun s : ℝ => expNegInvGlue ((t + s) - 3))
              (Real.exp (-(t - 3)⁻¹) * ((t - 3) ^ 2)⁻¹) 0 := by
            have hlin : HasDerivAt (fun s : ℝ => (t + s) - 3) 1 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).sub_const 3
            have hd0 : HasDerivAt expNegInvGlue (Real.exp (-(t - 3)⁻¹) * ((t - 3) ^ 2)⁻¹)
                ((t + 0) - 3) := by simpa using hasDerivAt_expNegInvGlue_of_pos hpos
            have hcomp := hd0.comp (0 : ℝ) hlin
            simpa [Function.comp_def] using hcomp
          have hdT : HasDerivAt (fun s : ℝ => ψT (t + s))
              ((Real.exp (-(t - 3)⁻¹) * ((t - 3) ^ 2)⁻¹) / expNegInvGlue 1) 0 := by
            simpa [ψT] using (hd1.add hd2).div_const (expNegInvGlue 1)
          simpa using (hdT.const_add (ψR (x 0 ^ 2 + x 1 ^ 2))).sub_const 1
        rw [hzero] at hdt
        simp at hdt
        have hpos' : 0 < (Real.exp (-(t - 3)⁻¹) * ((t - 3) ^ 2)⁻¹) / expNegInvGlue 1 := by
          positivity
        linarith

private lemma mem_D0_of_ω0_of_Ioc {x : S2} {t : ℝ} (hx : x ∈ ω0) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (x, t) ∈ D0 := by
  simp only [ω0, Set.mem_ofPred_eq] at hx
  simp only [D0, ρD0, ψR, ψT, Set.mem_ofPred_eq]
  rw [expNegInvGlue.zero_of_nonpos (x := x 0 ^ 2 + x 1 ^ 2 - 1) (by linarith), zero_div, zero_add,
    expNegInvGlue.zero_of_nonpos (x := t - 3) (by linarith), add_zero]
  have hlt : expNegInvGlue (1 - t) < expNegInvGlue 1 :=
    expNegInvGlue_strictMono_of_pos (by norm_num) (by linarith)
  have hβ1 : 0 < expNegInvGlue 1 := expNegInvGlue.pos_of_pos (by norm_num)
  rw [sub_lt_zero, div_lt_one hβ1]
  exact hlt

private lemma ω0_zero_subset_frontier_D0 : ω0 ×ˢ {(0 : ℝ)} ⊆ frontier D0 := by
  rintro ⟨x, t⟩ ⟨hx, ht⟩
  simp only [Set.mem_singleton_iff] at ht
  subst ht
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min 1 (ε / 2)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (half_pos hε)
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_lt : δ < ε := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)
    refine ⟨(x, δ), mem_D0_of_ω0_of_Ioc hx hδ_pos hδ_le1, ?_⟩
    simp [Prod.dist_eq, Real.dist_eq, abs_of_pos hδ_pos, hδ_lt, hε]
  · rw [isOpen_D0.interior_eq]
    simp only [D0, ρD0, ψR, ψT, Set.mem_ofPred_eq]
    simp only [ω0, Set.mem_ofPred_eq] at hx
    rw [expNegInvGlue.zero_of_nonpos (x := x 0 ^ 2 + x 1 ^ 2 - 1) (by linarith), zero_div, zero_add,
      expNegInvGlue.zero_of_nonpos (x := (0 : ℝ) - 3) (by norm_num), add_zero, sub_zero,
      div_self (expNegInvGlue.pos_of_pos (by norm_num)).ne']
    norm_num

private lemma Γ0_Ioo_subset_frontier_D0 : Γ0 ×ˢ Set.Ioo (1 : ℝ) (4 - 1) ⊆ frontier D0 := by
  rintro ⟨x, t⟩ ⟨hx, ht1, ht3⟩
  have ht3' : t < 3 := by linarith
  have hsq := ρΩ0_eq_zero_of_mem_frontier hx
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let δ : ℝ := min (1 / 2) (ε / 4)
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
    have hδ_le : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt : δ < ε / 3 := by
      have : δ ≤ ε / 4 := min_le_right _ _
      linarith
    refine ⟨((1 - δ) • x, t), ?_, ?_⟩
    · simp only [D0, ρD0, ψR, ψT, Set.mem_ofPred_eq]
      rw [expNegInvGlue.zero_of_nonpos (x := 1 - t) (by linarith),
        expNegInvGlue.zero_of_nonpos (x := t - 3) (by linarith), add_zero, zero_div, add_zero]
      have hβ3 : 0 < expNegInvGlue 3 := expNegInvGlue.pos_of_pos (by norm_num)
      rw [sub_lt_zero, div_lt_one hβ3]
      apply expNegInvGlue_strictMono_of_pos (by norm_num)
      have heq : ((1 - δ) * x 0) ^ 2 + ((1 - δ) * x 1) ^ 2 = (1 - δ) ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by
        ring
      change ((1 - δ) * x 0) ^ 2 + ((1 - δ) * x 1) ^ 2 - 1 < 3
      rw [heq, hsq]
      nlinarith
    · rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, pi_norm_lt_iff hε]
      intro i
      have hxi : |x i| ≤ 2 := by
        rcases fin2_eq i with rfl | rfl
        · nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
        · nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
      have heq : x i - (1 - δ) * x i = δ * x i := by ring
      change ‖x i - (1 - δ) * x i‖ < ε
      rw [heq, Real.norm_eq_abs, abs_mul, abs_of_pos hδ_pos]
      nlinarith
  · rw [isOpen_D0.interior_eq]
    simp only [D0, ρD0, ψR, ψT, Set.mem_ofPred_eq]
    rw [hsq, show (4 : ℝ) - 1 = 3 by norm_num,
      div_self (expNegInvGlue.pos_of_pos (by norm_num)).ne',
      expNegInvGlue.zero_of_nonpos (x := 1 - t) (by linarith),
      expNegInvGlue.zero_of_nonpos (x := t - 3) (by linarith), add_zero, zero_div]
    norm_num

/-! ### Part 3: Zero lateral data and step initial datum `u0Step ∈ L²(ω0)` -/

private noncomputable def g0Zero : H321Data Ω0 Γ0 ρΩ0 (Set.Ioo (1 : ℝ) (4 - 1)) where
  val := 0
  gradTan := fun _ => 0
  dt := 0
  measurable_val := measurable_const
  measurable_gradTan := fun _ => measurable_const
  measurable_dt := measurable_const
  fin_val := by simp [lateralL2Energy]
  fin_gradTan := fun _ => by simp [lateralL2Energy]
  fin_gradTan_slob := fun _ => by simp [lateralSlobodeckijHalfEnergy]
  fin_dt := by simp [lateralL2Energy]
  ortho_gradTan := fun _ _ _ _ => by simp
  weak_gradTan := fun _ _ _ _ _ => by simp
  weak_dt := fun _ _ _ _ => by simp

private noncomputable def g1Zero : H121Data Ω0 Γ0 (Set.Ioo (1 : ℝ) (4 - 1)) where
  val := 0
  dt := 0
  measurable_val := measurable_const
  measurable_dt := measurable_const
  fin_val := by simp [lateralL2Energy]
  fin_slob := by simp [lateralSlobodeckijHalfEnergy]
  fin_dt := by simp [lateralL2Energy]
  weak_dt := fun _ _ _ _ => by simp

private noncomputable def u0Step (x : S2) : ℝ := if 0 < x 0 then 1 else 0

private lemma isFiniteMeasure_ω0 : IsFiniteMeasure (volume.restrict ω0) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hsub : ω0 ⊆ Metric.closedBall (0 : S2) 1 := by
    intro x hx
    simp only [ω0, Set.mem_ofPred_eq] at hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rcases fin2_eq i with rfl | rfl
    · rw [Real.norm_eq_abs]; nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
    · rw [Real.norm_eq_abs]; nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
  exact lt_of_le_of_lt (measure_mono hsub) measure_closedBall_lt_top

private lemma memLp_u0Step : MemLp u0Step 2 (volume.restrict ω0) := by
  have : IsFiniteMeasure (volume.restrict ω0) := isFiniteMeasure_ω0
  refine MemLp.of_bound ?_ 1 ?_
  · exact (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply 0))
      measurable_const measurable_const).aestronglyMeasurable
  · filter_upwards with x
    unfold u0Step
    split_ifs <;> norm_num

/-! ### Part 4: Cauchy–Schwarz for `l2Norm` and set-integral restriction helper -/

private lemma setIntegral_subset_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} {f : α → ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (hzero : ∀ x ∈ t \ s, f x = 0) :
    ∫ x in t, f x ∂μ = ∫ x in s, f x ∂μ := by
  rw [← integral_indicator ht, ← integral_indicator hs]
  congr 1; ext x
  by_cases hxs : x ∈ s
  · simp [hxs, hst hxs]
  · by_cases hxt : x ∈ t
    · simp [hxs, hxt, hzero x ⟨hxt, hxs⟩]
    · simp [hxs, hxt]

private lemma abs_integral_mul_le_l2Norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ l2Norm μ f * l2Norm μ g := by
  have hff : Integrable (fun x => (f x) ^ 2) μ := hf.integrable_sq
  have hgg : Integrable (fun x => (g x) ^ 2) μ := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) μ := hf.integrable_mul hg
  set A := l2NormSq μ f
  set B := ∫ x, f x * g x ∂μ
  set C := l2NormSq μ g
  have hA : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun x => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A + 2 * t * B + C := by
    intro t
    have hnn : 0 ≤ ∫ x, (t * f x + g x) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
    have hexp : (fun x => (t * f x + g x) ^ 2) =
        fun x => t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x) + (g x) ^ 2 := by
      ext x; ring
    have h1 : Integrable (fun x => t ^ 2 * (f x) ^ 2) μ := hff.const_mul _
    have h2 : Integrable (fun x => (2 * t) * (f x * g x)) μ := hfg.const_mul _
    have h12 : Integrable (fun x => t ^ 2 * (f x) ^ 2 + (2 * t) * (f x * g x)) μ := h1.add h2
    rw [hexp, integral_add h12 hgg, integral_add h1 h2,
      integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hsq : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hlin : ∀ t : ℝ, 0 ≤ 2 * t * B + C := by
        intro t; simpa [hA0] using hquad t
      have hB0 : B = 0 := by
        by_contra hBne
        have := hlin (-(C + 1) / (2 * B))
        have hcalc : 2 * (-(C + 1) / (2 * B)) * B + C = -1 := by
          field_simp [hBne]; ring
        linarith
      simp [hA0, hB0]
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have hval := hquad (-B / A)
      have hcalc : (-B / A) ^ 2 * A + 2 * (-B / A) * B + C = (A * C - B ^ 2) / A := by
        field_simp [hA0]; ring
      rw [hcalc, div_nonneg_iff] at hval
      rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
  have hsqrt : |B| ≤ Real.sqrt (A * C) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_mul hA] at hsqrt
  exact hsqrt

/-! ### Part 5: 1D smooth bump functions `b`, `χ1`, `η`, `gFun` and their bounds -/

private noncomputable def bFun (s : ℝ) : ℝ :=
  Real.smoothTransition (1 + s) * Real.smoothTransition (1 - s)

private noncomputable def bDeriv2 (s : ℝ) : ℝ := deriv (deriv bFun) s

private noncomputable def χ1 (y : ℝ) : ℝ := bFun (2 * y)

private noncomputable def ηPos (s : ℝ) : ℝ := Real.smoothTransition (2 * (1 - s))

private noncomputable def ηFun (s : ℝ) : ℝ :=
  ηPos s * Real.smoothTransition (2 * (1 + s))

private noncomputable def gFun (s : ℝ) : ℝ := deriv ηPos s

private lemma contDiff_bFun : ContDiff ℝ (⊤ : ℕ∞) bFun :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

private lemma contDiff_deriv_bFun : ContDiff ℝ (⊤ : ℕ∞) (deriv bFun) :=
  ContDiff.deriv' (by simpa using contDiff_bFun)

private lemma contDiff_bDeriv2 : ContDiff ℝ (⊤ : ℕ∞) bDeriv2 :=
  ContDiff.deriv' (by simpa using contDiff_deriv_bFun)

private lemma bFun_nonneg (s : ℝ) : 0 ≤ bFun s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma bFun_le_one (s : ℝ) : bFun s ≤ 1 := by
  unfold bFun
  nlinarith [Real.smoothTransition.nonneg (1 + s), Real.smoothTransition.le_one (1 + s),
    Real.smoothTransition.nonneg (1 - s), Real.smoothTransition.le_one (1 - s)]

private lemma bFun_eq_zero_of_abs_ge_one {s : ℝ} (hs : 1 ≤ |s|) : bFun s = 0 := by
  unfold bFun
  rcases le_or_gt 0 s with h0 | h0
  · rw [abs_of_nonneg h0] at hs
    rw [Real.smoothTransition.zero_of_nonpos (x := 1 - s) (by linarith), mul_zero]
  · rw [abs_of_neg h0] at hs
    rw [Real.smoothTransition.zero_of_nonpos (x := 1 + s) (by linarith), zero_mul]

private lemma deriv_bFun_eq_zero_of_abs_gt_one {s : ℝ} (hs : 1 < |s|) : deriv bFun s = 0 := by
  have hev : bFun =ᶠ[nhds s] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with r hr
    exact bFun_eq_zero_of_abs_ge_one (le_of_lt hr)
  simpa using hev.deriv_eq

private lemma bDeriv2_eq_zero_of_abs_gt_one {s : ℝ} (hs : 1 < |s|) : bDeriv2 s = 0 := by
  have hev : deriv bFun =ᶠ[nhds s] 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds hs] with r hr
    exact deriv_bFun_eq_zero_of_abs_gt_one hr
  simpa [bDeriv2] using hev.deriv_eq

private lemma hasDerivAt_bFun_neg_half : HasDerivAt bFun 2 (-1 / 2 : ℝ) := by
  have hev : (fun s : ℝ => Real.smoothTransition (1 + s)) =ᶠ[nhds (-1 / 2 : ℝ)] bFun := by
    filter_upwards [isOpen_Iio.mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0)] with s hs
    rw [Set.mem_Iio] at hs
    unfold bFun
    rw [Real.smoothTransition.one_of_one_le (x := 1 - s) (by linarith), mul_one]
  have hd : HasDerivAt (fun s : ℝ => Real.smoothTransition (1 + s)) 2 (-1 / 2 : ℝ) := by
    have hadd : HasDerivAt (fun s : ℝ => 1 + s) 1 (-1 / 2 : ℝ) :=
      (hasDerivAt_id (-1 / 2 : ℝ)).const_add 1
    have h12 : (1 : ℝ) + (-1 / 2 : ℝ) = 1 / 2 := by norm_num
    have hcomp := (h12.symm ▸ hasDerivAt_smoothTransition_half).comp (-1 / 2 : ℝ) hadd
    simpa [Function.comp_def] using hcomp
  exact hd.congr_of_eventuallyEq hev.symm

private lemma exists_bound_bDeriv2 : ∃ M₂ : ℝ, 0 ≤ M₂ ∧ ∀ s : ℝ, |bDeriv2 s| ≤ M₂ := by
  obtain ⟨x₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, by norm_num, by norm_num⟩ : (Set.Icc (-1 : ℝ) 1).Nonempty)
    contDiff_bDeriv2.continuous.abs.continuousOn
  refine ⟨|bDeriv2 x₀|, abs_nonneg _, fun s => ?_⟩
  by_cases hs : |s| ≤ 1
  · exact hmax (abs_le.mp hs)
  · push Not at hs
    rw [bDeriv2_eq_zero_of_abs_gt_one hs, abs_zero]
    exact abs_nonneg _

private lemma contDiff_χ1 : ContDiff ℝ (⊤ : ℕ∞) χ1 :=
  contDiff_bFun.comp (contDiff_const.mul contDiff_id)

private lemma χ1_nonneg (y : ℝ) : 0 ≤ χ1 y := bFun_nonneg _
private lemma χ1_le_one (y : ℝ) : χ1 y ≤ 1 := bFun_le_one _

private lemma χ1_eq_zero_of_abs_ge_half {y : ℝ} (hy : 1 / 2 ≤ |y|) : χ1 y = 0 := by
  apply bFun_eq_zero_of_abs_ge_one
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private lemma integral_χ1_pos : 0 < ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), χ1 y := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  refine intervalIntegral.integral_pos (by norm_num) contDiff_χ1.continuous.continuousOn
    (fun y _ => χ1_nonneg y) ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp [χ1, bFun, Real.smoothTransition.one_of_one_le (le_refl 1)]

private lemma contDiff_ηPos : ContDiff ℝ (⊤ : ℕ∞) ηPos :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

private lemma contDiff_ηFun : ContDiff ℝ (⊤ : ℕ∞) ηFun :=
  contDiff_ηPos.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.add contDiff_id)))

private lemma contDiff_gFun : ContDiff ℝ (⊤ : ℕ∞) gFun :=
  ContDiff.deriv' (by simpa using contDiff_ηPos)

private lemma ηFun_zero : ηFun 0 = 1 := by
  simp [ηFun, ηPos, Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]

private lemma ηFun_nonneg (s : ℝ) : 0 ≤ ηFun s :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma ηFun_le_one (s : ℝ) : ηFun s ≤ 1 := by
  unfold ηFun ηPos
  nlinarith [Real.smoothTransition.nonneg (2 * (1 - s)),
    Real.smoothTransition.le_one (2 * (1 - s)),
    Real.smoothTransition.nonneg (2 * (1 + s)),
    Real.smoothTransition.le_one (2 * (1 + s))]

private lemma ηFun_eq_zero_of_abs_ge_one {s : ℝ} (hs : 1 ≤ |s|) : ηFun s = 0 := by
  unfold ηFun ηPos
  rcases le_or_gt 0 s with h0 | h0
  · rw [abs_of_nonneg h0] at hs
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (1 - s)) (by linarith), zero_mul]
  · rw [abs_of_neg h0] at hs
    rw [Real.smoothTransition.zero_of_nonpos (x := 2 * (1 + s)) (by linarith), mul_zero]

private lemma deriv_ηFun_eq_gFun_of_pos {s : ℝ} (hs : 0 < s) : deriv ηFun s = gFun s := by
  have hev : ηFun =ᶠ[nhds s] ηPos := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
    rw [Set.mem_Ioi] at hr
    unfold ηFun
    rw [Real.smoothTransition.one_of_one_le (x := 2 * (1 + r)) (by linarith), mul_one]
  exact hev.deriv_eq

private lemma gFun_eq_zero_of_lt_half {s : ℝ} (hs : s < 1 / 2) : gFun s = 0 := by
  have hev : ηPos =ᶠ[nhds s] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with r hr
    rw [Set.mem_Iio] at hr
    exact Real.smoothTransition.one_of_one_le (by linarith)
  simpa [gFun] using hev.deriv_eq

private lemma gFun_eq_zero_of_gt_one {s : ℝ} (hs : 1 < s) : gFun s = 0 := by
  have hev : ηPos =ᶠ[nhds s] 0 := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with r hr
    rw [Set.mem_Ioi] at hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  simpa [gFun] using hev.deriv_eq

private lemma exists_bound_gFun : ∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ s : ℝ, |gFun s| ≤ Mg := by
  obtain ⟨x₀, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨1, by norm_num, by norm_num⟩ : (Set.Icc (1 / 2 : ℝ) 1).Nonempty)
    contDiff_gFun.continuous.abs.continuousOn
  refine ⟨|gFun x₀|, abs_nonneg _, fun s => ?_⟩
  by_cases h1 : s < 1 / 2
  · rw [gFun_eq_zero_of_lt_half h1, abs_zero]; exact abs_nonneg _
  · by_cases h2 : 1 < s
    · rw [gFun_eq_zero_of_gt_one h2, abs_zero]; exact abs_nonneg _
    · push Not at h1 h2
      exact hmax ⟨h1, h2⟩

/-! ### Part 6: Scaled test functions `Φk` and `Ψk` -/

private noncomputable def bk (k : ℕ) (s : ℝ) : ℝ := bFun ((k : ℝ) * s - 1 / 2)

private noncomputable def bk2 (k : ℕ) (s : ℝ) : ℝ :=
  (k : ℝ) ^ 2 * bDeriv2 ((k : ℝ) * s - 1 / 2)

private noncomputable def Φk (k : ℕ) (p : ST2) : ℝ :=
  ηFun ((k : ℝ) ^ 2 * p.2) * (-(bk2 k (p.1 0) * χ1 (p.1 1)))

private noncomputable def Ψk (k : ℕ) (p : ST2) : ℝ :=
  ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * p.2)) * (bk k (p.1 0) * χ1 (p.1 1))

private lemma contDiff_bk (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bk k) :=
  contDiff_bFun.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma contDiff_bk2 (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (bk2 k) :=
  contDiff_const.mul (contDiff_bDeriv2.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))

private lemma hasDerivAt_bk (k : ℕ) (s : ℝ) :
    HasDerivAt (bk k) ((k : ℝ) * deriv bFun ((k : ℝ) * s - 1 / 2)) s := by
  have h1 : HasDerivAt (fun r : ℝ => (k : ℝ) * r - 1 / 2) (k : ℝ) s := by
    simpa using ((hasDerivAt_id s).const_mul (k : ℝ)).sub_const (1 / 2 : ℝ)
  have h2 := (contDiff_bFun.differentiable (by simp) _).hasDerivAt.comp s h1
  rw [mul_comm (deriv bFun _)] at h2
  exact h2

private lemma hasDerivAt_deriv_bk (k : ℕ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => (k : ℝ) * deriv bFun ((k : ℝ) * r - 1 / 2)) (bk2 k s) s := by
  have h1 : HasDerivAt (fun r : ℝ => (k : ℝ) * r - 1 / 2) (k : ℝ) s := by
    simpa using ((hasDerivAt_id s).const_mul (k : ℝ)).sub_const (1 / 2 : ℝ)
  have h2 := (contDiff_deriv_bFun.differentiable (by simp) _).hasDerivAt.comp s h1
  have h3 := h2.const_mul (k : ℝ)
  have heq : (k : ℝ) * (deriv (deriv bFun) ((k : ℝ) * s - 1 / 2) * (k : ℝ)) = bk2 k s := by
    unfold bk2 bDeriv2; ring
  rw [heq] at h3
  exact h3

private lemma contDiff_Φk (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Φk k) :=
  (contDiff_ηFun.comp (contDiff_const.mul contDiff_t_ST2)).mul
    (((contDiff_bk2 k).comp contDiff_coord0_ST2).mul (contDiff_χ1.comp contDiff_coord1_ST2)).neg

private lemma contDiff_Ψk (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (Ψk k) :=
  (contDiff_const.mul (contDiff_gFun.comp (contDiff_const.mul contDiff_t_ST2))).mul
    (((contDiff_bk k).comp contDiff_coord0_ST2).mul (contDiff_χ1.comp contDiff_coord1_ST2))

private lemma bk_eq_zero_of_not_Icc {k : ℕ} (hk : 4 ≤ k) {s : ℝ}
    (hs : s ∉ Set.Icc (-1 / (2 * (k : ℝ))) (3 / (2 * (k : ℝ)))) : bk k s = 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  apply bFun_eq_zero_of_abs_ge_one
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hlt | hgt
  · have h1 : (k : ℝ) * s < -1 / 2 := by
      have := mul_lt_mul_of_pos_left hlt hkpos
      have heq : (k : ℝ) * (-1 / (2 * (k : ℝ))) = -1 / 2 := by field_simp [hkpos.ne']
      linarith
    rw [abs_of_neg (by linarith)]; linarith
  · have h1 : 3 / 2 < (k : ℝ) * s := by
      have := mul_lt_mul_of_pos_left hgt hkpos
      have heq : (k : ℝ) * (3 / (2 * (k : ℝ))) = 3 / 2 := by field_simp [hkpos.ne']
      linarith
    rw [abs_of_pos (by linarith)]; linarith

private lemma bk2_eq_zero_of_not_Icc {k : ℕ} (hk : 4 ≤ k) {s : ℝ}
    (hs : s ∉ Set.Icc (-1 / (2 * (k : ℝ))) (3 / (2 * (k : ℝ)))) : bk2 k s = 0 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  unfold bk2
  rw [bDeriv2_eq_zero_of_abs_gt_one, mul_zero]
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
  rcases hs with hlt | hgt
  · have h1 : (k : ℝ) * s < -1 / 2 := by
      have := mul_lt_mul_of_pos_left hlt hkpos
      have heq : (k : ℝ) * (-1 / (2 * (k : ℝ))) = -1 / 2 := by field_simp [hkpos.ne']
      linarith
    rw [abs_of_neg (by linarith)]; linarith
  · have h1 : 3 / 2 < (k : ℝ) * s := by
      have := mul_lt_mul_of_pos_left hgt hkpos
      have heq : (k : ℝ) * (3 / (2 * (k : ℝ))) = 3 / 2 := by field_simp [hkpos.ne']
      linarith
    rw [abs_of_pos (by linarith)]; linarith

private lemma tsupport_Φk_subset {k : ℕ} (hk : 4 ≤ k) :
    tsupport (Φk k) ⊆
      Metric.closedBall (0 : S2) (1 / 2) ×ˢ Set.Icc (-1 / (k : ℝ) ^ 2) (1 / (k : ℝ) ^ 2) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hclosed : IsClosed
      (Metric.closedBall (0 : S2) (1 / 2) ×ˢ Set.Icc (-1 / (k : ℝ) ^ 2) (1 / (k : ℝ) ^ 2)) :=
    Metric.isClosed_closedBall.prod isClosed_Icc
  refine closure_minimal ?_ hclosed
  intro ⟨x, t⟩ hne
  rw [Function.mem_support] at hne
  have hη : ηFun ((k : ℝ) ^ 2 * t) ≠ 0 := by
    intro h0; exact hne (by simp [Φk, h0])
  have hbk : bk2 k (x 0) ≠ 0 := by
    intro h0; exact hne (by simp [Φk, h0])
  have hχ : χ1 (x 1) ≠ 0 := by
    intro h0; exact hne (by simp [Φk, h0])
  have hx0 : x 0 ∈ Set.Icc (-1 / (2 * (k : ℝ))) (3 / (2 * (k : ℝ))) := by
    by_contra h; exact hbk (bk2_eq_zero_of_not_Icc hk h)
  have hx0_abs : |x 0| ≤ 1 / 2 := by
    rw [abs_le]
    have h1 : -(1 / 2 : ℝ) ≤ -1 / (2 * (k : ℝ)) := by
      have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [neg_div]; linarith
    have h2 : 3 / (2 * (k : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact ⟨le_trans h1 hx0.1, le_trans hx0.2 h2⟩
  have hx1_abs : |x 1| ≤ 1 / 2 := by
    by_contra h; push Not at h; exact hχ (χ1_eq_zero_of_abs_ge_half (le_of_lt h))
  have ht_abs : |(k : ℝ) ^ 2 * t| ≤ 1 := by
    by_contra h; push Not at h; exact hη (ηFun_eq_zero_of_abs_ge_one (le_of_lt h))
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; rcases fin2_eq i with rfl | rfl
    · simpa [Real.norm_eq_abs] using hx0_abs
    · simpa [Real.norm_eq_abs] using hx1_abs
  · rw [abs_mul, abs_of_pos (sq_pos_of_pos hkpos)] at ht_abs
    have ht_le : |t| ≤ 1 / (k : ℝ) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hkpos), mul_comm]; simpa using ht_abs
    have habs := abs_le.mp ht_le
    rw [Set.mem_Icc, neg_div]
    exact habs

private lemma hasCompactSupport_Φk {k : ℕ} (hk : 4 ≤ k) : HasCompactSupport (Φk k) :=
  HasCompactSupport.of_support_subset_isCompact
    ((isCompact_closedBall (0 : S2) (1 / 2)).prod isCompact_Icc)
    (subset_trans subset_closure (tsupport_Φk_subset hk))

private lemma tsupport_Φk_inter_closure_D0 {k : ℕ} (hk : 4 ≤ k) :
    tsupport (Φk k) ∩ closure D0 ⊆ D0 ∪ (ω0 ×ˢ {(0 : ℝ)}) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  rintro ⟨x, t⟩ ⟨hΦ, hcl⟩
  have hbox := tsupport_Φk_subset hk hΦ
  have hxball : x ∈ Metric.closedBall (0 : S2) (1 / 2) := hbox.1
  have htbox : t ∈ Set.Icc (-1 / (k : ℝ) ^ 2) (1 / (k : ℝ) ^ 2) := hbox.2
  have hxω : x ∈ ω0 := by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hxball
    have h0 : |x 0| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hxball 0
    have h1 : |x 1| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hxball 1
    simp only [ω0, Set.mem_ofPred_eq]
    nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
  have ht0 : 0 ≤ t := by
    have hsub : D0 ⊆ Set.univ ×ˢ Set.Ici (0 : ℝ) := fun p hp =>
      ⟨trivial, le_of_lt (D0_subset_Q hp).2.1⟩
    have hclosed : IsClosed (Set.univ ×ˢ Set.Ici (0 : ℝ) : Set ST2) :=
      isClosed_univ.prod isClosed_Ici
    exact (closure_minimal hsub hclosed hcl).2
  have ht1 : t ≤ 1 := by
    have hle : 1 / (k : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    exact le_trans htbox.2 hle
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · exact Or.inr ⟨hxω, rfl⟩
  · exact Or.inl (mem_D0_of_ω0_of_Ioc hxω htpos ht1)

private lemma isTestFun_Ψk {k : ℕ} (hk : 4 ≤ k) : IsTestFun D0 (Ψk k) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  have hsub : tsupport (Ψk k) ⊆
      Metric.closedBall (0 : S2) (1 / 2) ×ˢ
        Set.Icc (1 / (2 * (k : ℝ) ^ 2)) (1 / (k : ℝ) ^ 2) := by
    refine closure_minimal ?_ (Metric.isClosed_closedBall.prod isClosed_Icc)
    intro ⟨x, t⟩ hne
    rw [Function.mem_support] at hne
    have hg : gFun ((k : ℝ) ^ 2 * t) ≠ 0 := by
      intro h0; exact hne (by simp [Ψk, h0])
    have hbk : bk k (x 0) ≠ 0 := by
      intro h0; exact hne (by simp [Ψk, h0])
    have hχ : χ1 (x 1) ≠ 0 := by
      intro h0; exact hne (by simp [Ψk, h0])
    have hx0 : x 0 ∈ Set.Icc (-1 / (2 * (k : ℝ))) (3 / (2 * (k : ℝ))) := by
      by_contra h; exact hbk (bk_eq_zero_of_not_Icc hk h)
    have hx0_abs : |x 0| ≤ 1 / 2 := by
      rw [abs_le]
      have h1 : -(1 / 2 : ℝ) ≤ -1 / (2 * (k : ℝ)) := by
        have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        rw [neg_div]; linarith
      have h2 : 3 / (2 * (k : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact ⟨le_trans h1 hx0.1, le_trans hx0.2 h2⟩
    have hx1_abs : |x 1| ≤ 1 / 2 := by
      by_contra h; push Not at h; exact hχ (χ1_eq_zero_of_abs_ge_half (le_of_lt h))
    have ht_lo : 1 / 2 ≤ (k : ℝ) ^ 2 * t := by
      by_contra h; push Not at h; exact hg (gFun_eq_zero_of_lt_half h)
    have ht_hi : (k : ℝ) ^ 2 * t ≤ 1 := by
      by_contra h; push Not at h; exact hg (gFun_eq_zero_of_gt_one h)
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; rcases fin2_eq i with rfl | rfl
      · simpa [Real.norm_eq_abs] using hx0_abs
      · simpa [Real.norm_eq_abs] using hx1_abs
    · constructor
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [le_div_iff₀ (by positivity)]; linarith
  refine ⟨contDiff_Ψk k, ?_, ?_⟩
  · exact HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : S2) (1 / 2)).prod isCompact_Icc)
      (subset_trans subset_closure hsub)
  · intro ⟨x, t⟩ hp
    have hbox := hsub hp
    have hxball := hbox.1
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)] at hxball
    have h0 : |x 0| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hxball 0
    have h1 : |x 1| ≤ 1 / 2 := by simpa [Real.norm_eq_abs] using hxball 1
    have hxω : x ∈ ω0 := by
      simp only [ω0, Set.mem_ofPred_eq]
      nlinarith [sq_abs (x 0), sq_abs (x 1), abs_nonneg (x 0), abs_nonneg (x 1)]
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) hbox.2.1
    have ht1 : t ≤ 1 := le_trans hbox.2.2 (by rw [div_le_one (by positivity)]; nlinarith)
    exact mem_D0_of_ω0_of_Ioc hxω ht0 ht1

private lemma partialT_Φk_eq_neg_partialXX_Ψk {k : ℕ} (hk : 4 ≤ k) {p : ST2} (hp : p ∈ D0) :
    partialT (Φk k) p = - partialXX 0 0 (Ψk k) p := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have htpos : 0 < p.2 := (D0_subset_Q hp).2.1
  have hT : partialT (Φk k) p =
      -((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * p.2)) * (bk2 k (p.1 0) * χ1 (p.1 1)) := by
    unfold partialT
    refine fderiv_apply_eq_of_hasDerivAt ((contDiff_Φk k).differentiable (by simp) p) ?_
    have hfun : (fun s : ℝ => Φk k (p + s • (0, 1))) =
        fun s : ℝ => ηFun ((k : ℝ) ^ 2 * (p.2 + s)) * (-(bk2 k (p.1 0) * χ1 (p.1 1))) := by
      ext s; simp [Φk]
    rw [hfun]
    have hlin : HasDerivAt (fun s : ℝ => (k : ℝ) ^ 2 * (p.2 + s)) ((k : ℝ) ^ 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add p.2).const_mul ((k : ℝ) ^ 2)
    have hη : HasDerivAt ηFun (gFun ((k : ℝ) ^ 2 * p.2)) ((k : ℝ) ^ 2 * (p.2 + 0)) := by
      rw [add_zero, ← deriv_ηFun_eq_gFun_of_pos (mul_pos (sq_pos_of_pos hkpos) htpos)]
      exact (contDiff_ηFun.differentiable (by simp) _).hasDerivAt
    have hcomp := (hη.comp (0 : ℝ) hlin).mul_const (-(bk2 k (p.1 0) * χ1 (p.1 1)))
    have heq_d : gFun ((k : ℝ) ^ 2 * p.2) * (k : ℝ) ^ 2 * -(bk2 k (p.1 0) * χ1 (p.1 1)) =
        -((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * p.2)) * (bk2 k (p.1 0) * χ1 (p.1 1)) := by ring
    rw [heq_d] at hcomp
    exact hcomp
  have hX1 : ∀ q : ST2, partialX 0 (Ψk k) q =
      ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * q.2)) *
        (((k : ℝ) * deriv bFun ((k : ℝ) * q.1 0 - 1 / 2)) * χ1 (q.1 1)) := by
    intro q
    unfold partialX
    refine fderiv_apply_eq_of_hasDerivAt ((contDiff_Ψk k).differentiable (by simp) q) ?_
    have hfun : (fun s : ℝ => Ψk k (q + s • (Pi.single 0 1, 0))) =
        fun s : ℝ => ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * q.2)) *
          (bk k (q.1 0 + s) * χ1 (q.1 1)) := by
      ext s; simp [Ψk]
    rw [hfun]
    have hadd : HasDerivAt (fun s : ℝ => q.1 0 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (q.1 0)
    have hbk0 : HasDerivAt (bk k) ((k : ℝ) * deriv bFun ((k : ℝ) * q.1 0 - 1 / 2)) (q.1 0 + 0) := by
      simpa using hasDerivAt_bk k (q.1 0)
    have hbk' := hbk0.comp (0 : ℝ) hadd
    simpa [Function.comp_def] using
      (hbk'.mul_const (χ1 (q.1 1))).const_mul ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * q.2))
  have hX2 : partialXX 0 0 (Ψk k) p =
      ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * p.2)) * (bk2 k (p.1 0) * χ1 (p.1 1)) := by
    unfold partialXX
    have hfun_eq : partialX 0 (Ψk k) = fun q : ST2 =>
        ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * q.2)) *
          (((k : ℝ) * deriv bFun ((k : ℝ) * q.1 0 - 1 / 2)) * χ1 (q.1 1)) :=
      funext hX1
    rw [hfun_eq]
    unfold partialX
    have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun q : ST2 =>
        ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * q.2)) *
          (((k : ℝ) * deriv bFun ((k : ℝ) * q.1 0 - 1 / 2)) * χ1 (q.1 1))) :=
      (contDiff_const.mul (contDiff_gFun.comp (contDiff_const.mul contDiff_t_ST2))).mul
        ((contDiff_const.mul
          (contDiff_deriv_bFun.comp ((contDiff_const.mul contDiff_coord0_ST2).sub contDiff_const))).mul
          (contDiff_χ1.comp contDiff_coord1_ST2))
    refine fderiv_apply_eq_of_hasDerivAt (hcd.differentiable (by simp) p) ?_
    have hline : (fun s : ℝ =>
        ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * (p + s • (Pi.single 0 1, 0)).2)) *
          (((k : ℝ) * deriv bFun ((k : ℝ) * (p + s • (Pi.single 0 1, 0)).1 0 - 1 / 2)) *
            χ1 ((p + s • (Pi.single 0 1, 0)).1 1))) =
        fun s : ℝ => ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * p.2)) *
          (((k : ℝ) * deriv bFun ((k : ℝ) * (p.1 0 + s) - 1 / 2)) * χ1 (p.1 1)) := by
      ext s; simp
    rw [hline]
    have hadd : HasDerivAt (fun s : ℝ => p.1 0 + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (p.1 0)
    have hbk20 : HasDerivAt (fun r : ℝ => (k : ℝ) * deriv bFun ((k : ℝ) * r - 1 / 2))
        (bk2 k (p.1 0)) (p.1 0 + 0) := by simpa using hasDerivAt_deriv_bk k (p.1 0)
    have hbk2 := hbk20.comp (0 : ℝ) hadd
    simpa [Function.comp_def] using
      (hbk2.mul_const (χ1 (p.1 1))).const_mul ((k : ℝ) ^ 2 * gFun ((k : ℝ) ^ 2 * p.2))
  rw [hT, hX2]
  ring

/-! ### Part 7: Evaluation of the boundary integral and `L²(D0)` bounds -/

private lemma integral_u0Step_Φk {k : ℕ} (hk : 4 ≤ k) :
    ∫ x in ω0, u0Step x * Φk k (x, 0) =
      (2 * ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), χ1 y) * (k : ℝ) := by
  have hk4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
  let B : Set (ℝ × ℝ) := Set.Icc (-1 / 2 : ℝ) (1 / 2) ×ˢ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  have hB_sub : e ⁻¹' B ⊆ ω0 := by
    intro x hx
    simp only [Set.mem_preimage, B, Set.mem_prod, Set.mem_Icc, e,
      MeasurableEquiv.finTwoArrow_apply] at hx
    simp only [ω0, Set.mem_ofPred_eq]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  have hzero_out : ∀ x ∈ ω0 \ e ⁻¹' B, u0Step x * Φk k (x, 0) = 0 := by
    intro x ⟨_, hxB⟩
    have hxB' : ¬ (|x 0| ≤ 1 / 2 ∧ |x 1| ≤ 1 / 2) := by
      intro ⟨h0, h1⟩
      apply hxB
      simp only [Set.mem_preimage, B, Set.mem_prod, Set.mem_Icc, e,
        MeasurableEquiv.finTwoArrow_apply]
      rw [neg_div]
      exact ⟨abs_le.mp h0, abs_le.mp h1⟩
    rw [not_and_or, not_le, not_le] at hxB'
    rcases hxB' with h0 | h1
    · have hnot : x 0 ∉ Set.Icc (-1 / (2 * (k : ℝ))) (3 / (2 * (k : ℝ))) := by
        intro hmem
        have hlo : -(1 / 2 : ℝ) ≤ -1 / (2 * (k : ℝ)) := by
          have : 1 / (2 * (k : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          rw [neg_div]; linarith
        have hhi : 3 / (2 * (k : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        have := abs_le.mpr ⟨le_trans hlo hmem.1, le_trans hmem.2 hhi⟩
        linarith
      simp [Φk, bk2_eq_zero_of_not_Icc hk hnot]
    · simp [Φk, χ1_eq_zero_of_abs_ge_half (le_of_lt h1)]
  have hstep1 : ∫ x in ω0, u0Step x * Φk k (x, 0) = ∫ x in e ⁻¹' B, u0Step x * Φk k (x, 0) :=
    setIntegral_subset_eq ((measurableSet_Icc.prod measurableSet_Icc).preimage e.measurable)
      isOpen_ω0.measurableSet hB_sub hzero_out
  rw [hstep1]
  have hfn : (fun x : S2 => u0Step x * Φk k (x, 0)) =
      fun x : S2 => (-(if 0 < (e x).1 then bk2 k (e x).1 else 0)) * χ1 (e x).2 := by
    ext x
    simp only [e, MeasurableEquiv.finTwoArrow_apply, u0Step, Φk, mul_zero,
      ηFun_zero, one_mul]
    split_ifs <;> ring
  rw [hfn, hmp.setIntegral_preimage_emb e.measurableEmbedding
    (fun p : ℝ × ℝ => (-(if 0 < p.1 then bk2 k p.1 else 0)) * χ1 p.2) B]
  dsimp only [B]
  rw [Measure.volume_eq_prod,
    MeasureTheory.setIntegral_prod_mul (f := fun s => -(if 0 < s then bk2 k s else 0)) (g := χ1)]
  rw [integral_neg]
  have h1d : ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), (if 0 < s then bk2 k s else 0) =
      ∫ s in (0 : ℝ)..(1 / 2 : ℝ), bk2 k s := by
    have hsplit : ∫ s in Set.Icc (-1 / 2 : ℝ) (1 / 2), (if 0 < s then bk2 k s else 0) =
        ∫ s in Set.Ioc (0 : ℝ) (1 / 2), bk2 k s := by
      have hsub : Set.Ioc (0 : ℝ) (1 / 2) ⊆ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
        fun s ⟨h0, h1⟩ => ⟨by linarith, h1⟩
      have hcongr : ∫ s in Set.Ioc (0 : ℝ) (1 / 2), (if 0 < s then bk2 k s else 0) =
          ∫ s in Set.Ioc (0 : ℝ) (1 / 2), bk2 k s := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
        simp [hs.1]
      rw [← hcongr]
      refine setIntegral_subset_eq measurableSet_Ioc measurableSet_Icc hsub fun s ⟨hs1, hs2⟩ => ?_
      have hle : s ≤ 0 := by
        by_contra hlt; push Not at hlt; exact hs2 ⟨hlt, hs1.2⟩
      simp [not_lt.mpr hle]
    rw [hsplit, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [h1d]
  have hftc : ∫ s in (0 : ℝ)..(1 / 2 : ℝ), bk2 k s =
      ((k : ℝ) * deriv bFun ((k : ℝ) * (1 / 2 : ℝ) - 1 / 2)) -
      ((k : ℝ) * deriv bFun ((k : ℝ) * (0 : ℝ) - 1 / 2)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hasDerivAt_deriv_bk k s)
      ((contDiff_bk2 k).continuous.intervalIntegrable _ _)
  rw [hftc]
  have hhi : deriv bFun ((k : ℝ) * (1 / 2 : ℝ) - 1 / 2) = 0 := by
    apply deriv_bFun_eq_zero_of_abs_gt_one
    rw [abs_of_pos (by linarith)]; linarith
  have hlo : deriv bFun ((k : ℝ) * (0 : ℝ) - 1 / 2) = 2 := by
    rw [show (k : ℝ) * (0 : ℝ) - 1 / 2 = (-1 / 2 : ℝ) by norm_num]
    exact hasDerivAt_bFun_neg_half.deriv
  rw [hhi, hlo]
  ring

private lemma l2NormSq_D0_le_of_support_box {k : ℕ} (hk : 4 ≤ k)
    {f : ST2 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hcont : Continuous f)
    (hbound : ∀ p ∈ D0, |f p| ≤ M)
    (hsupp : ∀ p ∈ D0,
      (p.1 0 ∉ Set.Icc (-1 / (2 * (k : ℝ))) (3 / (2 * (k : ℝ))) ∨
       p.1 1 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∨
       p.2 ∉ Set.Icc (0 : ℝ) (1 / (k : ℝ) ^ 2)) → f p = 0) :
    l2NormSq (volume.restrict D0) f ≤ (2 / (k : ℝ) ^ 3) * M ^ 2 := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e volume volume := MeasureTheory.volume_preserving_finTwoArrow ℝ
  let Sx : Set S2 := e ⁻¹' (Set.Icc (-1 / (2 * (k : ℝ))) (3 / (2 * (k : ℝ))) ×ˢ
      Set.Icc (-1 / 2 : ℝ) (1 / 2))
  let St : Set ℝ := Set.Icc (0 : ℝ) (1 / (k : ℝ) ^ 2)
  let Box : Set ST2 := Sx ×ˢ St
  have hBox_meas : MeasurableSet Box :=
    ((measurableSet_Icc.prod measurableSet_Icc).preimage e.measurable).prod measurableSet_Icc
  have hBox_vol : volume Box = ENNReal.ofReal (2 / (k : ℝ) ^ 3) := by
    change volume (Sx ×ˢ St) = _
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    have hSx_vol : volume Sx = ENNReal.ofReal (2 / (k : ℝ)) := by
      rw [hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
      have hnn : 0 ≤ 3 / (2 * (k : ℝ)) - -1 / (2 * (k : ℝ)) := by
        rw [neg_div, sub_neg_eq_add]; positivity
      rw [← ENNReal.ofReal_mul hnn]
      congr 1
      field_simp [hkpos.ne']
      ring
    rw [hSx_vol, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hkpos.ne']
  have hD0_fin : volume (D0 ∩ Box) ≤ ENNReal.ofReal (2 / (k : ℝ) ^ 3) := by
    rw [← hBox_vol]
    exact measure_mono Set.inter_subset_right
  have hsplit : l2NormSq (volume.restrict D0) f = ∫ p in D0 ∩ Box, (f p) ^ 2 := by
    unfold l2NormSq
    refine setIntegral_subset_eq (isOpen_D0.measurableSet.inter hBox_meas) isOpen_D0.measurableSet
      Set.inter_subset_left fun p ⟨hpD, hpnot⟩ => ?_
    have hnotBox : p ∉ Box := fun h => hpnot ⟨hpD, h⟩
    have hdisj : p.1 0 ∉ Set.Icc (-1 / (2 * (k : ℝ))) (3 / (2 * (k : ℝ))) ∨
        p.1 1 ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∨
        p.2 ∉ Set.Icc (0 : ℝ) (1 / (k : ℝ) ^ 2) := by
      by_contra h
      push Not at h
      exact hnotBox ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    rw [hsupp p hpD hdisj]
    norm_num
  rw [hsplit]
  have hfin : volume (D0 ∩ Box) < ⊤ := lt_of_le_of_lt hD0_fin ENNReal.ofReal_lt_top
  have hle1 : ∫ p in D0 ∩ Box, (f p) ^ 2 ≤ ∫ _ in D0 ∩ Box, M ^ 2 := by
    refine setIntegral_mono_on ?_ (integrableOn_const hfin.ne)
      (isOpen_D0.measurableSet.inter hBox_meas) ?_
    · refine (integrableOn_const (C := M ^ 2) hfin.ne).mono'
        (hcont.pow 2).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (isOpen_D0.measurableSet.inter hBox_meas)] with p hp
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := hbound p hp.1
      nlinarith [sq_abs (f p), abs_nonneg (f p)]
    · intro p ⟨hpD, _⟩
      have := hbound p hpD
      nlinarith [sq_abs (f p), abs_nonneg (f p)]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at hle1
  have hvol_le : (volume (D0 ∩ Box)).toReal ≤ 2 / (k : ℝ) ^ 3 := by
    calc (volume (D0 ∩ Box)).toReal
        ≤ (ENNReal.ofReal (2 / (k : ℝ) ^ 3)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hD0_fin
      _ = 2 / (k : ℝ) ^ 3 := ENNReal.toReal_ofReal (by positivity)
  nlinarith [sq_nonneg M]

/-! ### Part 8: Final contradiction -/

private lemma D0_subset_closedBall4 : D0 ⊆ Metric.closedBall (0 : ST2) 4 := by
  rintro ⟨x, t⟩ hp
  have hQ := D0_subset_Q hp
  have hx : x 0 ^ 2 + x 1 ^ 2 < 4 := hQ.1
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
  refine ⟨?_, ?_⟩
  · rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i; rcases fin2_eq i with rfl | rfl
    · rw [Real.norm_eq_abs]; nlinarith [sq_abs (x 0), sq_nonneg (x 1)]
    · rw [Real.norm_eq_abs]; nlinarith [sq_abs (x 1), sq_nonneg (x 0)]
  · rw [Real.norm_eq_abs, abs_of_pos hQ.2.1]; exact le_of_lt hQ.2.2

private lemma abs_Φk_le {k : ℕ} {M₂ : ℝ} (hM₂_nn : 0 ≤ M₂) (hM₂ : ∀ s : ℝ, |bDeriv2 s| ≤ M₂)
    (p : ST2) : |Φk k p| ≤ (k : ℝ) ^ 2 * M₂ := by
  unfold Φk bk2
  rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ))]
  have h1 : |ηFun ((k : ℝ) ^ 2 * p.2)| ≤ 1 := by
    rw [abs_of_nonneg (ηFun_nonneg _)]; exact ηFun_le_one _
  have h2 : |bDeriv2 ((k : ℝ) * p.1 0 - 1 / 2)| ≤ M₂ := hM₂ _
  have h3 : |χ1 (p.1 1)| ≤ 1 := by
    rw [abs_of_nonneg (χ1_nonneg _)]; exact χ1_le_one _
  have h23 : (k : ℝ) ^ 2 * |bDeriv2 ((k : ℝ) * p.1 0 - 1 / 2)| * |χ1 (p.1 1)| ≤ (k : ℝ) ^ 2 * M₂ := by
    calc (k : ℝ) ^ 2 * |bDeriv2 ((k : ℝ) * p.1 0 - 1 / 2)| * |χ1 (p.1 1)|
        ≤ (k : ℝ) ^ 2 * M₂ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) h3 (abs_nonneg _)
            (mul_nonneg (sq_nonneg _) hM₂_nn)
      _ = (k : ℝ) ^ 2 * M₂ := mul_one _
  calc |ηFun ((k : ℝ) ^ 2 * p.2)| * ((k : ℝ) ^ 2 * |bDeriv2 ((k : ℝ) * p.1 0 - 1 / 2)| * |χ1 (p.1 1)|)
      ≤ 1 * ((k : ℝ) ^ 2 * M₂) :=
        mul_le_mul h1 h23 (by positivity) zero_le_one
    _ = (k : ℝ) ^ 2 * M₂ := one_mul _

private lemma abs_Ψk_le {k : ℕ} {Mg : ℝ} (hMg_nn : 0 ≤ Mg) (hMg : ∀ s : ℝ, |gFun s| ≤ Mg)
    (p : ST2) : |Ψk k p| ≤ (k : ℝ) ^ 2 * Mg := by
  unfold Ψk bk
  rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (k : ℝ)), abs_mul]
  have h1 : |gFun ((k : ℝ) ^ 2 * p.2)| ≤ Mg := hMg _
  have h2 : |bFun ((k : ℝ) * p.1 0 - 1 / 2)| ≤ 1 := by
    rw [abs_of_nonneg (bFun_nonneg _)]; exact bFun_le_one _
  have h3 : |χ1 (p.1 1)| ≤ 1 := by
    rw [abs_of_nonneg (χ1_nonneg _)]; exact χ1_le_one _
  have h23 : |bFun ((k : ℝ) * p.1 0 - 1 / 2)| * |χ1 (p.1 1)| ≤ 1 := by
    calc |bFun ((k : ℝ) * p.1 0 - 1 / 2)| * |χ1 (p.1 1)|
        ≤ 1 * 1 := mul_le_mul h2 h3 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  calc (k : ℝ) ^ 2 * |gFun ((k : ℝ) ^ 2 * p.2)| * (|bFun ((k : ℝ) * p.1 0 - 1 / 2)| * |χ1 (p.1 1)|)
      ≤ ((k : ℝ) ^ 2 * Mg) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (sq_nonneg _)) h23 (by positivity)
          (mul_nonneg (sq_nonneg _) hMg_nn)
    _ = (k : ℝ) ^ 2 * Mg := mul_one _

private lemma no_H21_extension_u0Step :
    ¬ ∃ u : H21Data D0, HasInitialTrace D0 ω0 u u0Step := by
  rintro ⟨u, hu⟩
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := exists_bound_bDeriv2
  obtain ⟨Mg, hMg_nn, hMg⟩ := exists_bound_gFun
  have hIχ_pos : 0 < ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), χ1 y := integral_χ1_pos
  set c0 : ℝ := 2 * ∫ y in Set.Icc (-1 / 2 : ℝ) (1 / 2), χ1 y
  have hc0_pos : 0 < c0 := by positivity
  set K : ℝ := l2Norm (volume.restrict D0) (u.dxx 0 0) * Real.sqrt (2 * Mg ^ 2) +
      l2Norm (volume.restrict D0) u.dt * Real.sqrt (2 * M₂ ^ 2)
  have hbound_all : ∀ k : ℕ, 4 ≤ k → c0 * (k : ℝ) ≤ K * Real.sqrt (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have htrace := hu (Φk k) (contDiff_Φk k) (hasCompactSupport_Φk hk)
      (tsupport_Φk_inter_closure_D0 hk)
    have hD0_fin : IsFiniteMeasure (volume.restrict D0) := by
      refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      exact lt_of_le_of_lt (measure_mono D0_subset_closedBall4) measure_closedBall_lt_top
    have hΦ_memL2 : MemLp (Φk k) 2 (volume.restrict D0) := by
      refine MemLp.of_bound (contDiff_Φk k).continuous.aestronglyMeasurable ((k : ℝ) ^ 2 * M₂) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact abs_Φk_le hM₂_nn hM₂ p
    have hΨ_memL2 : MemLp (Ψk k) 2 (volume.restrict D0) := by
      refine MemLp.of_bound (contDiff_Ψk k).continuous.aestronglyMeasurable ((k : ℝ) ^ 2 * Mg) ?_
      filter_upwards with p
      rw [Real.norm_eq_abs]
      exact abs_Ψk_le hMg_nn hMg p
    have hptΦ_memL2 : MemLp (partialT (Φk k)) 2 (volume.restrict D0) := by
      have hcont : Continuous (partialT (Φk k)) := by
        unfold partialT
        exact ((contDiff_Φk k).continuous_fderiv (by simp)).clm_apply continuous_const
      obtain ⟨p₀, -, hp₀⟩ := (isCompact_closedBall (0 : ST2) 4).exists_isMaxOn
        (Metric.nonempty_closedBall.mpr (by norm_num)) hcont.norm.continuousOn
      refine MemLp.of_bound hcont.aestronglyMeasurable ‖partialT (Φk k) p₀‖ ?_
      filter_upwards [ae_restrict_mem isOpen_D0.measurableSet] with p hp
      exact hp₀ (D0_subset_closedBall4 hp)
    have hsplit : ∫ p in D0, (u.val p * partialT (Φk k) p + u.dt p * Φk k p) =
        (∫ p in D0, u.val p * partialT (Φk k) p) + (∫ p in D0, u.dt p * Φk k p) :=
      integral_add (u.memL2_val.integrable_mul hptΦ_memL2) (u.memL2_dt.integrable_mul hΦ_memL2)
    have hibp : ∫ p in D0, u.val p * partialT (Φk k) p = - ∫ p in D0, u.dxx 0 0 p * Ψk k p := by
      have hcongr : ∫ p in D0, u.val p * partialT (Φk k) p =
          ∫ p in D0, -(u.val p * partialXX 0 0 (Ψk k) p) := by
        refine setIntegral_congr_fun isOpen_D0.measurableSet fun p hp => ?_
        rw [partialT_Φk_eq_neg_partialXX_Ψk hk hp]
        ring
      rw [hcongr, integral_neg, u.weak_dxx 0 0 (Ψk k) (isTestFun_Ψk hk)]
    rw [hsplit, hibp] at htrace
    have heval : c0 * (k : ℝ) =
        (∫ p in D0, u.dxx 0 0 p * Ψk k p) - (∫ p in D0, u.dt p * Φk k p) := by
      have h1 : ∫ x in ω0, u0Step x * Φk k (x, 0) = c0 * (k : ℝ) := integral_u0Step_Φk hk
      rw [h1] at htrace
      linarith
    have hΦ_l2 : l2Norm (volume.restrict D0) (Φk k) ≤ Real.sqrt (2 * M₂ ^ 2) * Real.sqrt (k : ℝ) := by
      have hsq : l2NormSq (volume.restrict D0) (Φk k) ≤ (2 * M₂ ^ 2) * (k : ℝ) := by
        have hle := l2NormSq_D0_le_of_support_box hk (mul_nonneg (sq_nonneg (k : ℝ)) hM₂_nn)
          (contDiff_Φk k).continuous
          (fun p _ => abs_Φk_le hM₂_nn hM₂ p)
          (fun p hp hdisj => by
            rcases hdisj with h0 | h1 | h2
            · simp [Φk, bk2_eq_zero_of_not_Icc hk h0]
            · have h1' : 1 / 2 < |p.1 1| := by
                by_contra hle'; push Not at hle'
                apply h1; rw [Set.mem_Icc, neg_div]; exact abs_le.mp hle'
              simp [Φk, χ1_eq_zero_of_abs_ge_half (le_of_lt h1')]
            · have htpos : 0 < p.2 := (D0_subset_Q hp).2.1
              have h2' : 1 / (k : ℝ) ^ 2 < p.2 := by
                by_contra hle'; push Not at hle'; exact h2 ⟨le_of_lt htpos, hle'⟩
              have hgt1 : 1 ≤ |(k : ℝ) ^ 2 * p.2| := by
                rw [abs_of_pos (mul_pos (sq_pos_of_pos hkpos) htpos)]
                rw [div_lt_iff₀ (sq_pos_of_pos hkpos)] at h2'
                linarith
              simp [Φk, ηFun_eq_zero_of_abs_ge_one hgt1])
        calc l2NormSq (volume.restrict D0) (Φk k)
            ≤ 2 / (k : ℝ) ^ 3 * ((k : ℝ) ^ 2 * M₂) ^ 2 := hle
          _ = 2 * M₂ ^ 2 * (k : ℝ) := by field_simp [hkpos.ne']
      calc l2Norm (volume.restrict D0) (Φk k)
          ≤ Real.sqrt ((2 * M₂ ^ 2) * (k : ℝ)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (2 * M₂ ^ 2) * Real.sqrt (k : ℝ) := Real.sqrt_mul (by positivity) _
    have hΨ_l2 : l2Norm (volume.restrict D0) (Ψk k) ≤ Real.sqrt (2 * Mg ^ 2) * Real.sqrt (k : ℝ) := by
      have hsq : l2NormSq (volume.restrict D0) (Ψk k) ≤ (2 * Mg ^ 2) * (k : ℝ) := by
        have hle := l2NormSq_D0_le_of_support_box hk (mul_nonneg (sq_nonneg (k : ℝ)) hMg_nn)
          (contDiff_Ψk k).continuous
          (fun p _ => abs_Ψk_le hMg_nn hMg p)
          (fun p hp hdisj => by
            rcases hdisj with h0 | h1 | h2
            · simp [Ψk, bk_eq_zero_of_not_Icc hk h0]
            · have h1' : 1 / 2 < |p.1 1| := by
                by_contra hle'; push Not at hle'
                apply h1; rw [Set.mem_Icc, neg_div]; exact abs_le.mp hle'
              simp [Ψk, χ1_eq_zero_of_abs_ge_half (le_of_lt h1')]
            · have htpos : 0 < p.2 := (D0_subset_Q hp).2.1
              have h2' : 1 / (k : ℝ) ^ 2 < p.2 := by
                by_contra hle'; push Not at hle'; exact h2 ⟨le_of_lt htpos, hle'⟩
              have hgt1 : 1 < (k : ℝ) ^ 2 * p.2 := by
                rw [div_lt_iff₀ (sq_pos_of_pos hkpos)] at h2'; linarith
              simp [Ψk, gFun_eq_zero_of_gt_one hgt1])
        calc l2NormSq (volume.restrict D0) (Ψk k)
            ≤ 2 / (k : ℝ) ^ 3 * ((k : ℝ) ^ 2 * Mg) ^ 2 := hle
          _ = 2 * Mg ^ 2 * (k : ℝ) := by field_simp [hkpos.ne']
      calc l2Norm (volume.restrict D0) (Ψk k)
          ≤ Real.sqrt ((2 * Mg ^ 2) * (k : ℝ)) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt (2 * Mg ^ 2) * Real.sqrt (k : ℝ) := Real.sqrt_mul (by positivity) _
    have hcs1 := abs_integral_mul_le_l2Norm (u.memL2_dxx 0 0) hΨ_memL2
    have hcs2 := abs_integral_mul_le_l2Norm u.memL2_dt hΦ_memL2
    have hle1 : ∫ p in D0, u.dxx 0 0 p * Ψk k p ≤
        l2Norm (volume.restrict D0) (u.dxx 0 0) * (Real.sqrt (2 * Mg ^ 2) * Real.sqrt (k : ℝ)) := by
      calc ∫ p in D0, u.dxx 0 0 p * Ψk k p
          ≤ |∫ p in D0, u.dxx 0 0 p * Ψk k p| := le_abs_self _
        _ ≤ l2Norm (volume.restrict D0) (u.dxx 0 0) * l2Norm (volume.restrict D0) (Ψk k) := hcs1
        _ ≤ l2Norm (volume.restrict D0) (u.dxx 0 0) * (Real.sqrt (2 * Mg ^ 2) * Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hΨ_l2 (Real.sqrt_nonneg _)
    have hle2 : -(∫ p in D0, u.dt p * Φk k p) ≤
        l2Norm (volume.restrict D0) u.dt * (Real.sqrt (2 * M₂ ^ 2) * Real.sqrt (k : ℝ)) := by
      calc -(∫ p in D0, u.dt p * Φk k p)
          ≤ |∫ p in D0, u.dt p * Φk k p| := neg_le_abs _
        _ ≤ l2Norm (volume.restrict D0) u.dt * l2Norm (volume.restrict D0) (Φk k) := hcs2
        _ ≤ l2Norm (volume.restrict D0) u.dt * (Real.sqrt (2 * M₂ ^ 2) * Real.sqrt (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hΦ_l2 (Real.sqrt_nonneg _)
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((max K 0 / c0) ^ 2 + 4)
  set m : ℕ := max N 4
  have hk4 : 4 ≤ m := le_max_right _ _
  have hle := hbound_all m hk4
  have hk_real : (max K 0 / c0) ^ 2 + 4 < (m : ℝ) := by
    have : (N : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_left N 4
    linarith
  have hk_pos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℝ) ≤ (max K 0 / c0) ^ 2 := sq_nonneg _
    linarith
  have hsqrt_gt : max K 0 / c0 < Real.sqrt (m : ℝ) := by
    rw [← Real.sqrt_sq (div_nonneg (le_max_right K 0) hc0_pos.le)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hK_lt : K < c0 * Real.sqrt (m : ℝ) := by
    have : max K 0 < Real.sqrt (m : ℝ) * c0 := (div_lt_iff₀ hc0_pos).mp hsqrt_gt
    linarith [le_max_left K 0]
  have hmul_lt : K * Real.sqrt (m : ℝ) < c0 * (m : ℝ) := by
    have h1 := mul_lt_mul_of_pos_right hK_lt (Real.sqrt_pos.mpr hk_pos)
    rw [mul_assoc, Real.mul_self_sqrt hk_pos.le] at h1
    exact h1
  linarith

end MO206376Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206376.main) := by
  intro h
  obtain ⟨C, -, hC⟩ := h 2 (by omega)
    MO206376Proof.Ω0 MO206376Proof.ρΩ0 MO206376Proof.isSmoothBoundedDomain_Ω0
    4 (by norm_num)
    MO206376Proof.D0 MO206376Proof.ρD0 MO206376Proof.isSmoothBoundedDomain_D0
    MO206376Proof.D0_subset_Q
    MO206376Proof.ω0 MO206376Proof.isOpen_ω0 MO206376Proof.isConnected_ω0 MO206376Proof.ω0_subset_Ω0
    MO206376Proof.Γ0 MO206376Proof.Γ0_nonempty Set.Subset.rfl ⟨Set.univ, isOpen_univ, by simp [MO206376Proof.Γ0]⟩
    1 (by norm_num) (by norm_num)
    MO206376Proof.ω0_zero_subset_frontier_D0
    MO206376Proof.Γ0_Ioo_subset_frontier_D0
  obtain ⟨u, hu, -, -, -⟩ := hC
    MO206376Proof.g0Zero
    MO206376Proof.g1Zero
    MO206376Proof.u0Step MO206376Proof.memLp_u0Step
  exact MO206376Proof.no_H21_extension_u0Step ⟨u, hu⟩
