import OMAStatements.S_mo_388876
import Mathlib

-- Credit: @pankajarm
-- Plan: work with one combined integrand (local copies of the notions below), prove the three
-- divergence identities by Fubini and the fundamental theorem of calculus on lines, combine them
-- into the H^2 bound, then translate to the statement's split form.
open MeasureTheory
open scoped ContDiff

namespace OMA.Pf_mo_388876

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

def annulus (r₁ r₂ : ℝ) : Set E3 := {x | r₁ ≤ ‖x‖ ∧ ‖x‖ ≤ r₂}

noncomputable def pd (i : Fin 3) (u : E3 → ℝ) : E3 → ℝ :=
  fun x => fderiv ℝ u x (EuclideanSpace.single i 1)

noncomputable def lap (u : E3 → ℝ) : E3 → ℝ :=
  fun x => ∑ i, pd i (pd i u) x

noncomputable def H2NormSq (U : Set E3) (u : E3 → ℝ) : ℝ :=
  ∫ x in U, (u x ^ 2 + ∑ i, pd i u x ^ 2 + ∑ i, ∑ j, pd i (pd j u) x ^ 2)

noncomputable def L2NormSq (U : Set E3) (f : E3 → ℝ) : ℝ :=
  ∫ x in U, f x ^ 2

end OMA.Pf_mo_388876

namespace OMA.Pf_mo_388876

lemma ftc_Icc (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g')
    (a b : ℝ) (hab : a ≤ b) : ∫ t in Set.Icc a b, g' t = g b - g a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    (hc.intervalIntegrable a b)

lemma line_int (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hc : Continuous g')
    (S r₁ r₂ : ℝ) (h0 : 0 < r₁) (h12 : r₁ < r₂) (hS : 0 ≤ S)
    (hb : ∀ t, t ^ 2 + S = r₁ ^ 2 ∨ t ^ 2 + S = r₂ ^ 2 → g t = 0) :
    ∫ t in {t : ℝ | r₁ ^ 2 ≤ t ^ 2 + S ∧ t ^ 2 + S ≤ r₂ ^ 2}, g' t = 0 := by
  rcases lt_or_ge (r₂ ^ 2) S with h | h
  · have : {t : ℝ | r₁ ^ 2 ≤ t ^ 2 + S ∧ t ^ 2 + S ≤ r₂ ^ 2} = ∅ := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
      intro _; nlinarith [sq_nonneg t]
    rw [this]; simp
  set a := Real.sqrt (r₂ ^ 2 - S) with ha
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = r₂ ^ 2 - S := Real.sq_sqrt (by linarith)
  rcases le_or_gt (r₁ ^ 2) S with h' | h'
  · have : {t : ℝ | r₁ ^ 2 ≤ t ^ 2 + S ∧ t ^ 2 + S ≤ r₂ ^ 2} = Set.Icc (-a) a := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨_, h2⟩; constructor <;> nlinarith
      · rintro ⟨h1, h2⟩; constructor
        · nlinarith [sq_nonneg t]
        · nlinarith
    rw [this, ftc_Icc g g' hg hc _ _ (by linarith), hb a (Or.inr (by linarith)),
      hb (-a) (Or.inr (by nlinarith))]
    ring
  set b := Real.sqrt (r₁ ^ 2 - S) with hb'
  have hb0 : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb2 : b ^ 2 = r₁ ^ 2 - S := Real.sq_sqrt (by linarith)
  have hba : b ≤ a := by nlinarith
  have : {t : ℝ | r₁ ^ 2 ≤ t ^ 2 + S ∧ t ^ 2 + S ≤ r₂ ^ 2} =
      Set.Icc (-a) (-b) ∪ Set.Icc b a := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_or_gt 0 t with ht | ht
      · right; constructor <;> nlinarith
      · left; constructor <;> nlinarith
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> nlinarith
  have hd : Disjoint (Set.Icc (-a) (-b)) (Set.Icc b a) := by
    rw [Set.disjoint_left]; rintro t ⟨_, h2⟩ ⟨h3, _⟩; linarith
  rw [this, setIntegral_union hd measurableSet_Icc (hc.integrableOn_Icc) (hc.integrableOn_Icc),
    ftc_Icc g g' hg hc _ _ (by linarith), ftc_Icc g g' hg hc _ _ hba,
    hb a (Or.inr (by linarith)), hb (-a) (Or.inr (by nlinarith)),
    hb b (Or.inl (by linarith)), hb (-b) (Or.inl (by nlinarith))]
  ring

lemma annulus_compact (r₁ r₂ : ℝ) : IsCompact (annulus r₁ r₂) := by
  have : annulus r₁ r₂ = Metric.closedBall 0 r₂ ∩ {x | r₁ ≤ ‖x‖} := by
    ext x; simp [annulus, and_comm]
  rw [this]
  exact (isCompact_closedBall 0 r₂).inter_right (isClosed_le continuous_const continuous_norm)

lemma annulus_meas (r₁ r₂ : ℝ) : MeasurableSet (annulus r₁ r₂) :=
  (annulus_compact r₁ r₂).isClosed.measurableSet

noncomputable def eqv (i : Fin 3) : E3 ≃ᵐ ℝ × (Fin 2 → ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i)

lemma eqv_mp (i : Fin 3) : MeasurePreserving (eqv i) (volume : Measure E3)
    ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ))) :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    (measurePreserving_piFinSuccAbove (fun _ => (volume : Measure ℝ)) i)

lemma eqv_symm (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    (eqv i).symm (t, y) = WithLp.toLp 2 (Fin.insertNth i t y) := rfl

lemma eqv_symm_eq (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    (eqv i).symm (t, y) = (eqv i).symm (0, y) + t • EuclideanSpace.single i 1 := by
  rw [eqv_symm, eqv_symm]
  ext k
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp
  · simp [Fin.insertNth_apply_succAbove, (Fin.succAbove_ne i j)]

lemma eqv_norm_sq (i : Fin 3) (t : ℝ) (y : Fin 2 → ℝ) :
    ‖(eqv i).symm (t, y)‖ ^ 2 = t ^ 2 + ∑ j, y j ^ 2 := by
  rw [eqv_symm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity),
    Fin.sum_univ_succAbove _ i]
  simp [Fin.insertNth_apply_succAbove]

lemma lemA (F : E3 → ℝ) (hF : ContDiff ℝ 1 F) (r₁ r₂ : ℝ) (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hb : ∀ x : E3, ‖x‖ = r₁ ∨ ‖x‖ = r₂ → F x = 0) (i : Fin 3) :
    ∫ x in annulus r₁ r₂, pd i F x = 0 := by
  have hcont : Continuous (pd i F) :=
    (hF.continuous_fderiv (by simp)).clm_apply continuous_const
  have hint : Integrable ((annulus r₁ r₂).indicator (pd i F)) :=
    (integrable_indicator_iff (annulus_meas r₁ r₂)).mpr
      (hcont.continuousOn.integrableOn_compact (annulus_compact r₁ r₂))
  rw [← integral_indicator (annulus_meas r₁ r₂)]
  set φ := (annulus r₁ r₂).indicator (pd i F)
  have he := eqv_mp i
  have h1 : ∫ x, φ x = ∫ z, φ ((eqv i).symm z) ∂((volume : Measure ℝ).prod volume) := by
    rw [← he.integral_comp' (fun z => φ ((eqv i).symm z))]
    simp
  have hint2 : Integrable (fun z => φ ((eqv i).symm z)) ((volume : Measure ℝ).prod volume) := by
    have := (he.symm (eqv i)).integrable_comp_emb (eqv i).symm.measurableEmbedding (g := φ)
    exact this.mpr hint
  rw [h1, integral_prod_symm _ hint2]
  have key : ∀ y : Fin 2 → ℝ, ∫ t, φ ((eqv i).symm (t, y)) = 0 := by
    intro y
    set p : ℝ → E3 := fun t => (eqv i).symm (t, y) with hp
    have hpd : ∀ t, HasDerivAt p (EuclideanSpace.single i 1) t := by
      intro t
      have : p = fun t => (eqv i).symm (0, y) + t • EuclideanSpace.single i 1 := by
        funext s; exact eqv_symm_eq i s y
      rw [this]
      simpa using ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1:ℝ))).const_add
        ((eqv i).symm (0, y))
    have hpc : Continuous p := continuous_iff_continuousAt.mpr fun t => (hpd t).continuousAt
    have hg : ∀ t, HasDerivAt (fun t => F (p t)) (pd i F (p t)) t := by
      intro t
      have := ((hF.differentiable (by simp)) (p t)).hasFDerivAt.comp_hasDerivAt t (hpd t)
      exact this
    have hS : 0 ≤ ∑ j, y j ^ 2 := by positivity
    have hset : (fun t => φ (p t)) = {t : ℝ | r₁ ^ 2 ≤ t ^ 2 + ∑ j, y j ^ 2 ∧
        t ^ 2 + ∑ j, y j ^ 2 ≤ r₂ ^ 2}.indicator (fun t => pd i F (p t)) := by
      funext t
      simp only [φ, Set.indicator, annulus, Set.mem_ofPred_eq]
      have hn := eqv_norm_sq i t y
      have hn0 : 0 ≤ ‖p t‖ := norm_nonneg _
      congr 1
      apply propext
      constructor
      · rintro ⟨h1, h2⟩; constructor <;> [skip; skip] <;> rw [← hn] <;> nlinarith
      · rintro ⟨h1, h2⟩; rw [← hn] at h1 h2; constructor <;> nlinarith
    show ∫ t, φ (p t) = 0
    rw [hset, integral_indicator]
    · apply line_int (fun t => F (p t)) _ hg (hcont.comp hpc) _ r₁ r₂ h0 h12 hS
      intro t ht
      apply hb
      have hn := eqv_norm_sq i t y
      have hn0 : 0 ≤ ‖p t‖ := norm_nonneg _
      rcases ht with ht | ht
      · left; nlinarith
      · right; nlinarith
    · exact (measurableSet_le (f := fun _ : ℝ => r₁ ^ 2) (g := fun t : ℝ => t ^ 2 + ∑ j, y j ^ 2)
        (by fun_prop) (by fun_prop)).inter (measurableSet_le (f := fun t : ℝ => t ^ 2 + ∑ j, y j ^ 2)
        (g := fun _ => r₂ ^ 2) (by fun_prop) (by fun_prop))
  simp [key]

end OMA.Pf_mo_388876

namespace OMA.Pf_mo_388876

abbrev Sm (f : E3 → ℝ) : Prop := ContDiff ℝ ∞ f

lemma Sm.diff {f : E3 → ℝ} (hf : Sm f) : Differentiable ℝ f := hf.differentiable (by simp)

lemma Sm.pd {f : E3 → ℝ} (hf : Sm f) (i : Fin 3) : Sm (pd i f) := by
  unfold OMA.Pf_mo_388876.pd
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

lemma sm_coord (k : Fin 3) : Sm (fun y : E3 => y k) :=
  (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).contDiff

lemma pd_add {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) (i : Fin 3) (x : E3) :
    pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  simp only [OMA.Pf_mo_388876.pd]
  rw [fderiv_fun_add (hf.diff x) (hg.diff x)]; rfl

lemma pd_sub {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) (i : Fin 3) (x : E3) :
    pd i (fun y => f y - g y) x = pd i f x - pd i g x := by
  simp only [OMA.Pf_mo_388876.pd]
  rw [fderiv_fun_sub (hf.diff x) (hg.diff x)]; rfl

lemma pd_neg {f : E3 → ℝ} (i : Fin 3) (x : E3) :
    pd i (fun y => -f y) x = -pd i f x := by
  simp only [OMA.Pf_mo_388876.pd]
  rw [fderiv_fun_neg]; rfl

lemma pd_mul {f g : E3 → ℝ} (hf : Sm f) (hg : Sm g) (i : Fin 3) (x : E3) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  simp only [OMA.Pf_mo_388876.pd]
  rw [fderiv_fun_mul (hf.diff x) (hg.diff x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma pd_const (c : ℝ) (i : Fin 3) (x : E3) : pd i (fun _ => c) x = 0 := by
  simp [OMA.Pf_mo_388876.pd]

lemma pd_sum {f : Fin 3 → E3 → ℝ} (hf : ∀ k, Sm (f k)) (i : Fin 3) (x : E3) :
    pd i (fun y => ∑ k, f k y) x = ∑ k, pd i (f k) x := by
  simp only [OMA.Pf_mo_388876.pd]
  rw [fderiv_fun_sum (fun k _ => (hf k).diff x)]
  simp

lemma pd_coord (k i : Fin 3) (x : E3) : pd i (fun y : E3 => y k) x = if k = i then 1 else 0 := by
  simp only [OMA.Pf_mo_388876.pd]
  have : (fun y : E3 => y k) = (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) := rfl
  rw [this, ContinuousLinearMap.fderiv]
  simp [EuclideanSpace.single_apply]

lemma pd_comm {f : E3 → ℝ} (hf : Sm f) (i j : Fin 3) : pd i (pd j f) = pd j (pd i f) := by
  funext x
  have hs := (hf.contDiffAt (x := x)).isSymmSndFDerivAt (by
    simp only [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)
  have h1 : ∀ a b : Fin 3, pd a (pd b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    show fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single b 1)) x _ = _
    rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
      (differentiableAt_const _)]
    simp
  rw [h1, h1, hs]

end OMA.Pf_mo_388876

namespace OMA.Pf_mo_388876

lemma rot_norm (x : E3) (i j : Fin 3) (hij : i ≠ j) (t : ℝ) :
    ‖x + (Real.cos t - 1) • (x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ))
      + Real.sin t • (x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ))‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  have h := Real.sin_sq_add_cos_sq t
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp [Fin.sum_univ_three] <;>
    first
    | linear_combination (x 0 ^ 2 + x 1 ^ 2) * h
    | linear_combination (x 0 ^ 2 + x 2 ^ 2) * h
    | linear_combination (x 1 ^ 2 + x 2 ^ 2) * h

lemma tang (u : E3 → ℝ) (hu : Sm u) (R : ℝ) (x : E3) (hx : ‖x‖ = R)
    (hz : ∀ y : E3, ‖y‖ = R → u y = 0) (i j : Fin 3) :
    x i * pd j u x - x j * pd i u x = 0 := by
  by_cases hij : i = j
  · subst hij; ring
  set a : E3 := x i • EuclideanSpace.single i (1:ℝ) + x j • EuclideanSpace.single j (1:ℝ)
  set b : E3 := x i • EuclideanSpace.single j (1:ℝ) - x j • EuclideanSpace.single i (1:ℝ)
  set c : ℝ → E3 := fun t => x + (Real.cos t - 1) • a + Real.sin t • b with hc
  have hcd : HasDerivAt c ((-Real.sin 0) • a + Real.cos 0 • b) 0 := by
    have h1 := ((Real.hasDerivAt_cos 0).sub_const 1).smul_const a
    have h2 := (Real.hasDerivAt_sin 0).smul_const b
    exact ((h1.const_add x).add h2)
  simp only [Real.sin_zero, neg_zero, zero_smul, Real.cos_zero, one_smul, zero_add] at hcd
  have hc0 : c 0 = x := by simp [c]
  have hcomp : HasDerivAt (fun t => u (c t)) (fderiv ℝ u x b) 0 := by
    have := (hu.diff (c 0)).hasFDerivAt.comp_hasDerivAt 0 hcd
    rw [hc0] at this
    exact this
  have hconst : (fun t => u (c t)) = fun _ => 0 := by
    funext t; apply hz; rw [← hx]; exact rot_norm x i j hij t
  rw [hconst] at hcomp
  have h0 := hcomp.unique (hasDerivAt_const 0 (0:ℝ))
  have : fderiv ℝ u x b = x i * pd j u x - x j * pd i u x := by
    simp only [b, map_sub, map_smul, smul_eq_mul, OMA.Pf_mo_388876.pd]
  rw [← this, h0]

end OMA.Pf_mo_388876

namespace OMA.Pf_mo_388876

noncomputable def nsq (x : E3) : ℝ := ∑ k, x k * x k
noncomputable def hh (r₁ r₂ : ℝ) (x : E3) : ℝ := (r₁ ^ 2 + r₂ ^ 2 - nsq x) / (r₁ ^ 2 * r₂ ^ 2)
noncomputable def Du (u : E3 → ℝ) (x : E3) : ℝ := ∑ k, x k * pd k u x
noncomputable def ss (r₁ r₂ : ℝ) (u : E3 → ℝ) (x : E3) : ℝ := hh r₁ r₂ x * Du u x
noncomputable def LL (u : E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ := x i * pd j u x - x j * pd i u x
noncomputable def BB (r₁ r₂ : ℝ) (u : E3 → ℝ) (i j : Fin 3) (x : E3) : ℝ :=
  ss r₁ r₂ u x * LL u i j x
noncomputable def VV (u : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  ∑ j, pd j u x * pd i (pd j u) x - pd i u x * lap u x
noncomputable def YY (r₁ r₂ : ℝ) (u : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  2 * (ss r₁ r₂ u x * ss r₁ r₂ u x) * x i
noncomputable def WW (r₁ r₂ : ℝ) (u : E3 → ℝ) (i : Fin 3) (x : E3) : ℝ :=
  VV u i x + ∑ j, pd j (BB r₁ r₂ u i j) x + YY r₁ r₂ u i x

lemma nsq_eq (x : E3) : nsq x = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), nsq]
  congr 1; funext k; simp [sq]

section
variable (r₁ r₂ : ℝ) {u : E3 → ℝ} (hu : Sm u)
include hu

lemma sm1 (i : Fin 3) : Sm (pd i u) := hu.pd i
lemma sm2 (i j : Fin 3) : Sm (pd i (pd j u)) := (hu.pd j).pd i
lemma sm3 (i j k : Fin 3) : Sm (pd i (pd j (pd k u))) := ((hu.pd k).pd j).pd i

omit hu in
lemma sm_nsq : Sm nsq := by
  unfold nsq
  have := sm_coord
  simp only [Sm] at *
  fun_prop

omit hu in
lemma sm_hh : Sm (hh r₁ r₂) := by
  unfold hh
  have := sm_nsq
  simp only [Sm] at *
  fun_prop

lemma sm_lap : Sm (lap u) := by
  unfold OMA.Pf_mo_388876.lap
  have := sm2 hu
  simp only [Sm] at *
  fun_prop

lemma sm_Du : Sm (Du u) := by
  unfold Du
  have := sm_coord; have := sm1 hu
  simp only [Sm] at *
  fun_prop

lemma sm_ss : Sm (ss r₁ r₂ u) := by
  unfold ss
  have := sm_hh r₁ r₂; have := sm_Du hu
  simp only [Sm] at *
  fun_prop

lemma sm_LL (i j : Fin 3) : Sm (LL u i j) := by
  unfold LL
  have := sm_coord; have := sm1 hu
  simp only [Sm] at *
  fun_prop

lemma sm_BB (i j : Fin 3) : Sm (BB r₁ r₂ u i j) := by
  unfold BB
  have := sm_ss r₁ r₂ hu; have := sm_LL hu
  simp only [Sm] at *
  fun_prop

lemma sm_VV (i : Fin 3) : Sm (VV u i) := by
  unfold VV
  have := sm1 hu; have := sm2 hu; have := sm_lap hu
  simp only [Sm] at *
  fun_prop

lemma sm_YY (i : Fin 3) : Sm (YY r₁ r₂ u i) := by
  unfold YY
  have := sm_ss r₁ r₂ hu; have := sm_coord
  simp only [Sm] at *
  fun_prop

lemma sm_WW (i : Fin 3) : Sm (WW r₁ r₂ u i) := by
  unfold WW
  have := sm_VV hu; have := sm_YY r₁ r₂ hu
  have : ∀ j, Sm (pd j (BB r₁ r₂ u i j)) := fun j => (sm_BB r₁ r₂ hu i j).pd j
  simp only [Sm] at *
  fun_prop

end

end OMA.Pf_mo_388876

namespace OMA.Pf_mo_388876

section
variable (r₁ r₂ : ℝ) {u : E3 → ℝ} (hu : Sm u)
include hu

lemma smcu (a b : Fin 3) : Sm (fun y : E3 => y a * pd b u y) := (sm_coord a).mul (sm1 hu b)

lemma pdLL (i j : Fin 3) (x : E3) :
    pd j (LL u i j) x = (if i = j then 1 else 0) * pd j u x + x i * pd j (pd j u) x
      - (pd i u x + x j * pd j (pd i u) x) := by
  unfold LL
  rw [pd_sub (smcu hu i j) (smcu hu j i), pd_mul (sm_coord i) (sm1 hu j),
    pd_mul (sm_coord j) (sm1 hu i), pd_coord, pd_coord]
  simp

lemma pdBB (i j : Fin 3) (x : E3) :
    pd j (BB r₁ r₂ u i j) x = pd j (ss r₁ r₂ u) x * LL u i j x + ss r₁ r₂ u x * pd j (LL u i j) x := by
  unfold BB
  rw [pd_mul (sm_ss r₁ r₂ hu) (sm_LL hu i j)]

omit hu in
lemma pdnsq (i : Fin 3) (x : E3) : pd i nsq x = 2 * x i := by
  unfold nsq
  rw [pd_sum (fun k => (sm_coord k).mul (sm_coord k))]
  simp only [pd_mul (sm_coord _) (sm_coord _), pd_coord]
  simp [Fin.sum_univ_three]
  fin_cases i <;> simp <;> ring

omit hu in
lemma pdhh (i : Fin 3) (x : E3) : pd i (hh r₁ r₂) x = -(2 * x i) / (r₁ ^ 2 * r₂ ^ 2) := by
  have : hh r₁ r₂ = fun y => (1 / (r₁ ^ 2 * r₂ ^ 2)) * ((fun _ => r₁ ^ 2 + r₂ ^ 2) y - nsq y) := by
    funext y; unfold hh; ring
  rw [this, pd_mul contDiff_const ((contDiff_const).sub sm_nsq), pd_const,
    pd_sub contDiff_const sm_nsq, pd_const, pdnsq]
  ring

lemma pdDu (i : Fin 3) (x : E3) :
    pd i (Du u) x = pd i u x + ∑ k, x k * pd i (pd k u) x := by
  unfold Du
  rw [pd_sum (fun k => smcu hu k k)]
  simp only [pd_mul (sm_coord _) (sm1 hu _), pd_coord]
  rw [Finset.sum_add_distrib]
  simp

lemma pdss (i : Fin 3) (x : E3) :
    pd i (ss r₁ r₂ u) x = -(2 * x i) / (r₁ ^ 2 * r₂ ^ 2) * Du u x
      + hh r₁ r₂ x * (pd i u x + ∑ k, x k * pd i (pd k u) x) := by
  unfold ss
  rw [pd_mul (sm_hh r₁ r₂) (sm_Du hu), pdhh, pdDu hu]

lemma pdYY (i : Fin 3) (x : E3) :
    pd i (YY r₁ r₂ u i) x = 4 * ss r₁ r₂ u x * pd i (ss r₁ r₂ u) x * x i
      + 2 * (ss r₁ r₂ u x * ss r₁ r₂ u x) := by
  unfold YY
  have h1 := sm_ss r₁ r₂ hu
  rw [pd_mul (contDiff_const.mul (h1.mul h1)) (sm_coord i), pd_mul contDiff_const (h1.mul h1),
    pd_mul h1 h1, pd_const, pd_coord]
  simp only [if_true]; ring

lemma pdVV (i : Fin 3) (x : E3) :
    pd i (VV u i) x = ∑ j, (pd i (pd j u) x * pd i (pd j u) x + pd j u x * pd i (pd i (pd j u)) x)
      - (pd i (pd i u) x * lap u x + pd i u x * ∑ j, pd i (pd j (pd j u)) x) := by
  unfold VV
  have hA : Sm (fun y => ∑ j, pd j u y * pd i (pd j u) y) := by
    have := sm1 hu; have := sm2 hu; simp only [Sm] at *; fun_prop
  rw [pd_sub hA ((sm1 hu i).mul (sm_lap hu)),
    pd_sum (fun j => (sm1 hu j).mul (sm2 hu i j)), pd_mul (sm1 hu i) (sm_lap hu)]
  simp only [pd_mul (sm1 hu _) (sm2 hu _ _)]
  congr 2
  unfold OMA.Pf_mo_388876.lap
  rw [pd_sum (fun j => sm2 hu j j)]

lemma pdWW (i : Fin 3) (x : E3) :
    pd i (WW r₁ r₂ u i) x = pd i (VV u i) x + ∑ j, pd i (pd j (BB r₁ r₂ u i j)) x
      + pd i (YY r₁ r₂ u i) x := by
  unfold WW
  have hS : Sm (fun y => ∑ j, pd j (BB r₁ r₂ u i j) y) := by
    have : ∀ j, Sm (pd j (BB r₁ r₂ u i j)) := fun j => (sm_BB r₁ r₂ hu i j).pd j
    simp only [Sm] at *; fun_prop
  rw [pd_add ((sm_VV hu i).add hS) (sm_YY r₁ r₂ hu i), pd_add (sm_VV hu i) hS,
    pd_sum (fun j => (sm_BB r₁ r₂ hu i j).pd j)]

end

end OMA.Pf_mo_388876

namespace OMA.Pf_mo_388876

section
variable (r₁ r₂ : ℝ) {u : E3 → ℝ} (hu : Sm u)
include hu

lemma third (i j : Fin 3) : pd i (pd i (pd j u)) = pd j (pd i (pd i u)) := by
  rw [pd_comm hu i j, pd_comm (sm1 hu i) i j]

lemma divVV (x : E3) : ∑ i, pd i (VV u i) x =
    (∑ i, ∑ j, pd i (pd j u) x ^ 2) - lap u x ^ 2 := by
  simp only [pdVV hu]
  simp only [OMA.Pf_mo_388876.lap, Fin.sum_univ_three]
  simp only [third hu 0 1, third hu 0 2, third hu 1 0, third hu 1 2, third hu 2 0, third hu 2 1]
  ring

lemma divBB (x : E3) : ∑ i, ∑ j, pd i (pd j (BB r₁ r₂ u i j)) x = 0 := by
  have hsym : ∀ i j, BB r₁ r₂ u j i = fun y => -BB r₁ r₂ u i j y := by
    intro i j; funext y; unfold BB LL; ring
  have hB : ∀ i j, pd i (pd j (BB r₁ r₂ u i j)) x = -pd j (pd i (BB r₁ r₂ u j i)) x := by
    intro i j
    rw [pd_comm (sm_BB r₁ r₂ hu i j), hsym i j]
    have : pd i (fun y => -BB r₁ r₂ u i j y) = fun y => -pd i (BB r₁ r₂ u i j) y := by
      funext y; exact pd_neg i y
    rw [this, pd_neg]; ring
  have h1 : ∑ i, ∑ j, pd i (pd j (BB r₁ r₂ u i j)) x =
      -∑ i, ∑ j, pd j (pd i (BB r₁ r₂ u j i)) x := by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro i _
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro j _
    exact hB i j
  have h2 : ∑ i, ∑ j, pd j (pd i (BB r₁ r₂ u j i)) x =
      ∑ i, ∑ j, pd i (pd j (BB r₁ r₂ u i j)) x := Finset.sum_comm
  linarith

lemma divWW (x : E3) : ∑ i, pd i (WW r₁ r₂ u i) x =
    (∑ i, ∑ j, pd i (pd j u) x ^ 2) - lap u x ^ 2 + ∑ i, pd i (YY r₁ r₂ u i) x := by
  simp only [pdWW r₁ r₂ hu, Finset.sum_add_distrib, divVV hu, divBB r₁ r₂ hu]
  ring

lemma WW_bdry (h0 : 0 < r₁) (h12 : r₁ < r₂)
    (hz : ∀ y : E3, ‖y‖ = r₁ ∨ ‖y‖ = r₂ → u y = 0) (x : E3) (hx : ‖x‖ = r₁ ∨ ‖x‖ = r₂)
    (i : Fin 3) : WW r₁ r₂ u i x = 0 := by
  have hL : ∀ a b, LL u a b x = 0 := by
    intro a b
    rcases hx with hx | hx
    · exact tang u hu r₁ x hx (fun y hy => hz y (Or.inl hy)) a b
    · exact tang u hu r₂ x hx (fun y hy => hz y (Or.inr hy)) a b
  have hhx : hh r₁ r₂ x * nsq x = 1 := by
    have := h0.ne'; have : r₂ ≠ 0 := by linarith
    unfold hh; rw [nsq_eq]
    rcases hx with hx | hx <;> rw [hx] <;> field_simp <;> ring
  have hNd : ∀ j, nsq x * pd j u x = x j * Du u x := by
    intro j
    unfold nsq Du
    rw [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have := hL k j
    unfold LL at this
    linear_combination x k * this
  have hd : ∀ j, pd j u x = ss r₁ r₂ u x * x j := by
    intro j
    unfold ss
    calc pd j u x = hh r₁ r₂ x * (nsq x * pd j u x) := by rw [← mul_assoc, hhx, one_mul]
      _ = _ := by rw [hNd]; ring
  unfold WW
  simp only [pdBB r₁ r₂ hu, pdLL hu, hL, mul_zero, zero_add]
  unfold VV YY
  simp only [OMA.Pf_mo_388876.lap]
  generalize ss r₁ r₂ u x = σ at hd ⊢
  simp only [hd]
  fin_cases i <;> simp [Fin.sum_univ_three, pd_comm hu 1 0, pd_comm hu 2 0, pd_comm hu 2 1] <;> ring_nf

end

end OMA.Pf_mo_388876

namespace OMA.Pf_mo_388876

lemma key_ineq (σ T hv q D M G Q κ R : ℝ) (hκ : 0 < κ) (hR : 0 < R) (hG : 0 ≤ G) (hQ : 0 ≤ Q)
    (hσ : σ = hv * D) (hT : T = (hv - q) * D + hv * M)
    (hh0 : 0 ≤ hv) (hh1 : hv ≤ κ) (hq0 : 0 ≤ q) (hq1 : q ≤ 2 * κ)
    (hD : D ^ 2 ≤ R ^ 2 * G) (hM : M ^ 2 ≤ R ^ 4 * Q) :
    -(1 / 2) * Q - (2 / R ^ 2 + 16 * κ ^ 4 * R ^ 6) * G ≤ 4 * σ * T + 6 * σ ^ 2 := by
  have e1 : (hv - q) ^ 2 ≤ 4 * κ ^ 2 := by nlinarith
  have e2 : hv ^ 2 ≤ κ ^ 2 := by nlinarith
  have ha : ((hv - q) * D) ^ 2 ≤ 4 * κ ^ 2 * (R ^ 2 * G) := by
    rw [mul_pow]; exact mul_le_mul e1 hD (sq_nonneg _) (by positivity)
  have hb : (hv * M) ^ 2 ≤ κ ^ 2 * (R ^ 4 * Q) := by
    rw [mul_pow]; exact mul_le_mul e2 hM (sq_nonneg _) (by positivity)
  have hs : σ ^ 2 ≤ κ ^ 2 * (R ^ 2 * G) := by
    rw [hσ, mul_pow]; exact mul_le_mul e2 hD (sq_nonneg _) (by positivity)
  have hT2 : T ^ 2 ≤ 2 * (4 * κ ^ 2 * (R ^ 2 * G)) + 2 * (κ ^ 2 * (R ^ 4 * Q)) := by
    rw [hT]; nlinarith [sq_nonneg ((hv - q) * D - hv * M)]
  set l := 8 * κ ^ 2 * R ^ 4 with hl
  have hl0 : 0 < l := by positivity
  have h4 : -2 * l * σ ^ 2 - 2 * T ^ 2 / l ≤ 4 * σ * T := by
    have : 4 * σ * T + 2 * l * σ ^ 2 + 2 * T ^ 2 / l = (2 / l) * (l * σ + T) ^ 2 := by
      field_simp; ring
    have : 0 ≤ (2 / l) * (l * σ + T) ^ 2 := by positivity
    linarith
  have h5 : 2 * T ^ 2 / l ≤ 2 * G / R ^ 2 + Q / 2 := by
    rw [div_le_iff₀ hl0]
    have : (2 * G / R ^ 2 + Q / 2) * l = 16 * κ ^ 2 * R ^ 2 * G + 4 * κ ^ 2 * R ^ 4 * Q := by
      rw [hl]; field_simp; ring
    rw [this]; nlinarith
  have h6 : 2 * l * σ ^ 2 ≤ 16 * κ ^ 4 * R ^ 6 * G := by
    have := mul_le_mul_of_nonneg_left hs (le_of_lt (by positivity : (0:ℝ) < 2 * l))
    calc 2 * l * σ ^ 2 ≤ 2 * l * (κ ^ 2 * (R ^ 2 * G)) := this
      _ = 16 * κ ^ 4 * R ^ 6 * G := by rw [hl]; ring
  have h7 : 2 / R ^ 2 * G = 2 * G / R ^ 2 := by ring
  nlinarith [sq_nonneg σ]

lemma cs3 (a b : Fin 3 → ℝ) : (∑ k, a k * b k) ^ 2 ≤ (∑ k, a k * a k) * ∑ k, b k ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
  simpa [sq] using this

section
variable (r₁ r₂ : ℝ) {u : E3 → ℝ} (hu : Sm u)
include hu

lemma divYY_eq (x : E3) : ∑ i, pd i (YY r₁ r₂ u i) x =
    4 * ss r₁ r₂ u x * (∑ i, pd i (ss r₁ r₂ u) x * x i) + 6 * ss r₁ r₂ u x ^ 2 := by
  simp only [pdYY r₁ r₂ hu, Fin.sum_univ_three]; ring

lemma T_eq (x : E3) : ∑ i, pd i (ss r₁ r₂ u) x * x i =
    (hh r₁ r₂ x - 2 * nsq x / (r₁ ^ 2 * r₂ ^ 2)) * Du u x
      + hh r₁ r₂ x * ∑ i, (∑ k, x k * pd i (pd k u) x) * x i := by
  simp only [pdss r₁ r₂ hu]
  simp only [nsq, Du, Fin.sum_univ_three]; ring

lemma Du_sq (x : E3) : Du u x ^ 2 ≤ nsq x * ∑ k, pd k u x ^ 2 := cs3 _ _

lemma M_sq (x : E3) : (∑ i, (∑ k, x k * pd i (pd k u) x) * x i) ^ 2 ≤
    nsq x ^ 2 * ∑ i, ∑ k, pd i (pd k u) x ^ 2 := by
  have h1 := cs3 (fun i => ∑ k, x k * pd i (pd k u) x) (fun i => x i)
  have h2 : ∀ i, (∑ k, x k * pd i (pd k u) x) ^ 2 ≤ nsq x * ∑ k, pd i (pd k u) x ^ 2 :=
    fun i => cs3 _ _
  have h3 : ∑ i, (∑ k, x k * pd i (pd k u) x) * (∑ k, x k * pd i (pd k u) x) ≤
      nsq x * ∑ i, ∑ k, pd i (pd k u) x ^ 2 := by
    rw [Finset.mul_sum]; apply Finset.sum_le_sum; intro i _; rw [← sq]; exact h2 i
  have hn : 0 ≤ nsq x := by unfold nsq; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  have h4 : ∑ k, x k ^ 2 = nsq x := by unfold nsq; simp [sq]
  simp only at h1
  rw [h4] at h1
  calc _ ≤ _ := h1
    _ ≤ (nsq x * ∑ i, ∑ k, pd i (pd k u) x ^ 2) * nsq x := mul_le_mul_of_nonneg_right h3 hn
    _ = _ := by ring

lemma divYY_lb (h0 : 0 < r₁) (h12 : r₁ < r₂) (x : E3) (hx : x ∈ annulus r₁ r₂) :
    -(1 / 2) * (∑ i, ∑ j, pd i (pd j u) x ^ 2)
      - (2 / r₂ ^ 2 + 16 * (1 / r₁ ^ 2) ^ 4 * r₂ ^ 6) * (∑ i, pd i u x ^ 2)
      ≤ ∑ i, pd i (YY r₁ r₂ u i) x := by
  rw [divYY_eq r₁ r₂ hu, T_eq r₁ r₂ hu]
  obtain ⟨hx1, hx2⟩ := hx
  have hN : nsq x = ‖x‖ ^ 2 := nsq_eq x
  have hN1 : r₁ ^ 2 ≤ nsq x := by rw [hN]; nlinarith
  have hN2 : nsq x ≤ r₂ ^ 2 := by rw [hN]; nlinarith [norm_nonneg x]
  have hr2 : 0 < r₂ := by linarith
  have hc : 0 < r₁ ^ 2 * r₂ ^ 2 := by positivity
  have hG : 0 ≤ ∑ i, pd i u x ^ 2 := by positivity
  have hQ : 0 ≤ ∑ i, ∑ j, pd i (pd j u) x ^ 2 := by positivity
  apply key_ineq _ _ (hh r₁ r₂ x) (2 * nsq x / (r₁ ^ 2 * r₂ ^ 2)) (Du u x) _ _ _ (1 / r₁ ^ 2) r₂
    (by positivity) hr2 hG hQ rfl rfl
  · unfold hh; apply div_nonneg _ hc.le; nlinarith [sq_nonneg r₁]
  · unfold hh; rw [div_le_iff₀ hc]; field_simp; nlinarith
  · apply div_nonneg (by nlinarith [sq_nonneg r₁]) hc.le
  · rw [div_le_iff₀ hc]; field_simp; nlinarith
  · calc Du u x ^ 2 ≤ nsq x * ∑ k, pd k u x ^ 2 := Du_sq hu x
      _ ≤ r₂ ^ 2 * ∑ k, pd k u x ^ 2 := mul_le_mul_of_nonneg_right hN2 hG
  · calc _ ≤ nsq x ^ 2 * ∑ i, ∑ k, pd i (pd k u) x ^ 2 := M_sq hu x
      _ ≤ r₂ ^ 4 * ∑ i, ∑ k, pd i (pd k u) x ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ hQ
        have : 0 ≤ nsq x := by linarith [sq_nonneg r₁]
        nlinarith

end

end OMA.Pf_mo_388876

namespace OMA.Pf_mo_388876

lemma ion {r₁ r₂ : ℝ} {f : E3 → ℝ} (hf : Continuous f) : IntegrableOn f (annulus r₁ r₂) :=
  hf.continuousOn.integrableOn_compact (annulus_compact r₁ r₂)

lemma sm_c1 {f : E3 → ℝ} (hf : Sm f) : ContDiff ℝ 1 f := hf.of_le (by exact ENat.LEInfty.out)

lemma zero_sum {r₁ r₂ : ℝ} (h0 : 0 < r₁) (h12 : r₁ < r₂) (F : Fin 3 → E3 → ℝ)
    (hF : ∀ i, Sm (F i)) (hb : ∀ i, ∀ x : E3, ‖x‖ = r₁ ∨ ‖x‖ = r₂ → F i x = 0) :
    ∫ x in annulus r₁ r₂, ∑ i, pd i (F i) x = 0 := by
  rw [integral_finset_sum _ (fun i _ => ion ((hF i).pd i).continuous)]
  exact Finset.sum_eq_zero (fun i _ => lemA (F i) (sm_c1 (hF i)) r₁ r₂ h0 h12 (hb i) i)

section
variable {r₁ r₂ : ℝ} {u : E3 → ℝ} (hu : Sm u) (h0 : 0 < r₁) (h12 : r₁ < r₂)
  (hz : ∀ x : E3, ‖x‖ = r₁ ∨ ‖x‖ = r₂ → u x = 0)
include hu h0 h12 hz

lemma P1 : ∫ x in annulus r₁ r₂, (∑ i, pd i u x ^ 2 + u x * lap u x) = 0 := by
  have h := zero_sum h0 h12 (fun i x => u x * pd i u x) (fun i => hu.mul (sm1 hu i))
    (fun i x hx => by simp [hz x hx])
  rw [← h]; congr 1; funext x
  simp only [pd_mul hu (sm1 hu _), OMA.Pf_mo_388876.lap, Fin.sum_univ_three]; ring

lemma P2 : ∫ x in annulus r₁ r₂, (3 * u x ^ 2 + 2 * (u x * Du u x)) = 0 := by
  have h := zero_sum h0 h12 (fun i x => x i * (u x * u x))
    (fun i => (sm_coord i).mul (hu.mul hu)) (fun i x hx => by simp [hz x hx])
  rw [← h]; congr 1; funext x
  simp only [pd_mul (sm_coord _) (hu.mul hu), pd_mul hu hu, pd_coord, Du, Fin.sum_univ_three]
  simp; ring

lemma P3 : ∫ x in annulus r₁ r₂, ((∑ i, ∑ j, pd i (pd j u) x ^ 2) - lap u x ^ 2
    + ∑ i, pd i (YY r₁ r₂ u i) x) = 0 := by
  have h := zero_sum h0 h12 (WW r₁ r₂ u) (sm_WW r₁ r₂ hu) (fun i x hx => WW_bdry r₁ r₂ hu h0 h12 hz x hx i)
  rw [← h]; congr 1; funext x
  rw [divWW r₁ r₂ hu]

lemma H2bound : H2NormSq (annulus r₁ r₂) u ≤
    (r₂ ^ 4 / 4 + r₂ ^ 2 / 2 + 2 + (2 / r₂ ^ 2 + 16 * (1 / r₁ ^ 2) ^ 4 * r₂ ^ 6) * r₂ ^ 2) *
      L2NormSq (annulus r₁ r₂) (lap u) := by
  unfold H2NormSq L2NormSq
  set K := 2 / r₂ ^ 2 + 16 * (1 / r₁ ^ 2) ^ 4 * r₂ ^ 6 with hK
  have hr2 : 0 < r₂ := by linarith
  have hK0 : 0 ≤ K := by positivity
  have c1 := fun i => (sm1 hu i).continuous
  have c2 := fun i j => (sm2 hu i j).continuous
  have cu := hu.continuous
  have cl := (sm_lap hu).continuous
  have cD := (sm_Du hu).continuous
  have cY : Continuous (fun x => ∑ i, pd i (YY r₁ r₂ u i) x) := by
    have := fun i => ((sm_YY r₁ r₂ hu i).pd i).continuous
    fun_prop
  have cG : Continuous (fun x => ∑ i, pd i u x ^ 2) := by fun_prop
  have cQ : Continuous (fun x => ∑ i, ∑ j, pd i (pd j u) x ^ 2) := by fun_prop
  have hm := annulus_meas r₁ r₂
  set U := annulus r₁ r₂
  set I0 := ∫ x in U, u x ^ 2
  set IG := ∫ x in U, ∑ i, pd i u x ^ 2
  set IQ := ∫ x in U, ∑ i, ∑ j, pd i (pd j u) x ^ 2
  set A := ∫ x in U, lap u x ^ 2
  set IU := ∫ x in U, u x * lap u x
  set ID := ∫ x in U, u x * Du u x
  set IY := ∫ x in U, ∑ i, pd i (YY r₁ r₂ u i) x
  have hsplit : ∫ x in U, (u x ^ 2 + ∑ i, pd i u x ^ 2 + ∑ i, ∑ j, pd i (pd j u) x ^ 2)
      = I0 + IG + IQ := by
    rw [integral_add (ion (by fun_prop)) (ion cQ), integral_add (ion (by fun_prop)) (ion cG)]
  have E1 : IG + IU = 0 := by
    have := P1 hu h0 h12 hz
    rwa [integral_add (ion cG) (ion (by fun_prop))] at this
  have E2 : 3 * I0 + 2 * ID = 0 := by
    have := P2 hu h0 h12 hz
    rwa [integral_add (ion (by fun_prop)) (ion (by fun_prop)), integral_const_mul,
      integral_const_mul] at this
  have E3 : IQ - A + IY = 0 := by
    have := P3 hu h0 h12 hz
    rwa [integral_add (ion (by fun_prop)) (ion cY), integral_sub (ion cQ) (ion (by fun_prop))]
      at this
  have In1 : -2 * ID ≤ I0 + r₂ ^ 2 * IG := by
    have := setIntegral_mono_on (ion (f := fun x => -2 * (u x * Du u x)) (by fun_prop))
      (ion (f := fun x => u x ^ 2 + r₂ ^ 2 * ∑ i, pd i u x ^ 2) (by fun_prop)) hm
      (by
        intro x hx
        obtain ⟨hx1, hx2⟩ := hx
        have hN : nsq x = ‖x‖ ^ 2 := nsq_eq x
        have hN2 : nsq x ≤ r₂ ^ 2 := by rw [hN]; nlinarith [norm_nonneg x]
        have hG : 0 ≤ ∑ i, pd i u x ^ 2 := by positivity
        have h1 := Du_sq hu x
        have h2 : nsq x * ∑ i, pd i u x ^ 2 ≤ r₂ ^ 2 * ∑ i, pd i u x ^ 2 :=
          mul_le_mul_of_nonneg_right hN2 hG
        nlinarith [sq_nonneg (u x + Du u x)])
    rwa [integral_const_mul, integral_add (ion (by fun_prop)) (ion (by fun_prop)),
      integral_const_mul] at this
  have In2 : -IU ≤ (1 / r₂ ^ 2) * I0 + (r₂ ^ 2 / 4) * A := by
    have := setIntegral_mono_on (ion (f := fun x => -(u x * lap u x)) (by fun_prop))
      (ion (f := fun x => (1 / r₂ ^ 2) * u x ^ 2 + (r₂ ^ 2 / 4) * lap u x ^ 2) (by fun_prop)) hm
      (by
        intro x _
        have : 0 ≤ (u x / r₂ + r₂ * lap u x / 2) ^ 2 := sq_nonneg _
        have e : (u x / r₂ + r₂ * lap u x / 2) ^ 2 =
            (1 / r₂ ^ 2) * u x ^ 2 + (r₂ ^ 2 / 4) * lap u x ^ 2 + u x * lap u x := by
          field_simp; ring
        linarith)
    rwa [integral_neg, integral_add (ion (by fun_prop)) (ion (by fun_prop)),
      integral_const_mul, integral_const_mul] at this
  have In3 : -(1 / 2) * IQ - K * IG ≤ IY := by
    have := setIntegral_mono_on
      (ion (f := fun x => -(1 / 2) * (∑ i, ∑ j, pd i (pd j u) x ^ 2) - K * ∑ i, pd i u x ^ 2)
        (by fun_prop)) (ion cY) hm (fun x hx => divYY_lb r₁ r₂ hu h0 h12 x hx)
    rwa [integral_sub (ion (by fun_prop)) (ion (by fun_prop)), integral_const_mul,
      integral_const_mul] at this
  have n0 : 0 ≤ I0 := setIntegral_nonneg hm (fun x _ => sq_nonneg _)
  have nG : 0 ≤ IG := setIntegral_nonneg hm (fun x _ => by positivity)
  have nQ : 0 ≤ IQ := setIntegral_nonneg hm (fun x _ => by positivity)
  have nA : 0 ≤ A := setIntegral_nonneg hm (fun x _ => sq_nonneg _)
  rw [hsplit]
  have s1 : I0 ≤ r₂ ^ 2 * IG / 2 := by linarith
  have s2 : (1 / r₂ ^ 2) * I0 ≤ IG / 2 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have s3 : IG ≤ r₂ ^ 2 * A / 2 := by linarith
  have s4 : IQ ≤ 2 * A + 2 * K * IG := by linarith
  have s5 : 2 * K * IG ≤ K * r₂ ^ 2 * A := by
    have := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ 2 * K)
    linarith
  have s6 : r₂ ^ 2 * IG / 2 ≤ r₂ ^ 4 / 4 * A := by
    have := mul_le_mul_of_nonneg_left s3 (by positivity : 0 ≤ r₂ ^ 2 / 2)
    nlinarith
  nlinarith

end
lemma bridge_H2 {r₁ r₂ : ℝ} {u : E3 → ℝ} (hu : Sm u) :
    OMA.S_mo_388876.sobolevTwoSq (OMA.S_mo_388876.shell r₁ r₂) u = H2NormSq (annulus r₁ r₂) u := by
  have c1 := fun i => (sm1 hu i).continuous
  have c2 := fun i j => (sm2 hu i j).continuous
  have cu := hu.continuous
  have cG : Continuous (fun x => ∑ i, pd i u x ^ 2) := by fun_prop
  have cQ : Continuous (fun x => ∑ i, ∑ j, pd i (pd j u) x ^ 2) := by fun_prop
  have hG : ∫ x in annulus r₁ r₂, ∑ i, pd i u x ^ 2 = ∑ i, ∫ x in annulus r₁ r₂, pd i u x ^ 2 :=
    integral_finset_sum _ (fun i _ => ion ((c1 i).pow 2))
  have hQ : ∫ x in annulus r₁ r₂, ∑ i, ∑ j, pd i (pd j u) x ^ 2 =
      ∑ i, ∑ j, ∫ x in annulus r₁ r₂, pd i (pd j u) x ^ 2 := by
    rw [integral_finset_sum _ (fun i _ => ion (by fun_prop))]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_finset_sum _ (fun j _ => ion ((c2 i j).pow 2))
  unfold H2NormSq
  rw [integral_add (ion (by fun_prop)) (ion cQ), integral_add (ion (by fun_prop)) (ion cG),
    hG, hQ]
  rfl

end OMA.Pf_mo_388876

theorem OMA.solution : type_of% @OMA.S_mo_388876.main := by
  intro a b ha hab
  have hb : 0 < b := by linarith
  refine ⟨Real.sqrt (b ^ 4 / 4 + b ^ 2 / 2 + 2 +
    (2 / b ^ 2 + 16 * (1 / a ^ 2) ^ 4 * b ^ 6) * b ^ 2), Real.sqrt_pos.mpr (by positivity), ?_⟩
  intro u f hu hz hf
  rw [Real.sq_sqrt (by positivity), OMA.Pf_mo_388876.bridge_H2 hu]
  have e : ∫ x in OMA.S_mo_388876.shell a b, f x ^ 2 =
      OMA.Pf_mo_388876.L2NormSq (OMA.Pf_mo_388876.annulus a b) (OMA.Pf_mo_388876.lap u) := by
    unfold OMA.Pf_mo_388876.L2NormSq
    refine MeasureTheory.setIntegral_congr_fun (OMA.Pf_mo_388876.annulus_meas a b) ?_
    intro x hx
    have := hf x hx
    simp only [OMA.S_mo_388876.laplacian] at this
    simp only [OMA.Pf_mo_388876.lap, Fin.sum_univ_three, ← this]
    rfl
  rw [e]
  exact OMA.Pf_mo_388876.H2bound hu ha hab hz
