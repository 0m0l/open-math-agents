import OMAStatements.S_mo_380071
import Mathlib
open OMA.S_mo_380071

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def Phi (x : E2) : ℝ := -2 * x 0 - x 0 ^ 2 + x 1 ^ 2 - x 1 ^ 4
noncomputable def Psi (x : E2) : ℝ := x 1 ^ 2 / (1 + x 1 ^ 2)

lemma nsq (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two]

lemma coord_cd (i : Fin 2) : ContDiff ℝ 1 (fun x : E2 => x i) := by
  have : ContDiff ℝ 1 (fun x : E2 => (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) x) :=
    (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).contDiff
  simpa using this

lemma Phi_cd : ContDiff ℝ 1 Phi := by
  unfold Phi
  have h0 := coord_cd 0
  have h1 := coord_cd 1
  fun_prop

lemma Psi_cd : ContDiff ℝ 1 Psi := by
  unfold Psi
  have h1 := coord_cd 1
  apply ContDiff.div (by fun_prop) (by fun_prop)
  intro x; positivity

lemma Psi_nn (x : E2) : 0 ≤ Psi x := by unfold Psi; positivity
lemma Psi_lt (x : E2) : Psi x < 1 := by
  unfold Psi; rw [div_lt_one (by positivity)]; linarith

lemma F_cont (θ : ℝ) : Continuous (fun z => Phi z + θ * Psi z) :=
  (Phi_cd.continuous).add (continuous_const.mul Psi_cd.continuous)

/-- the closure of the positivity set lies in {F ≥ 0} -/
lemma closure_sub (f : E2 → ℝ) (hf : Continuous f) : closure {x | 0 < f x} ⊆ {x | 0 ≤ f x} := by
  apply closure_minimal
  · intro x hx; exact le_of_lt (show 0 < f x from hx)
  · exact isClosed_le continuous_const hf

lemma frontier_sub_zero (f : E2 → ℝ) (hf : Continuous f) : frontier {x | 0 < f x} ⊆ {x | f x = 0} := by
  intro x hx
  have h1 := closure_sub f hf hx.1
  have h2 : x ∉ interior {x | 0 < f x} := hx.2
  have hopen : IsOpen {x | 0 < f x} := isOpen_lt continuous_const hf
  rw [hopen.interior_eq] at h2
  simp only [Set.mem_setOf_eq, not_lt] at h2 h1
  simp only [Set.mem_setOf_eq]
  linarith

def X0 : E2 := !₂[1, 0]

lemma X0_0 : X0 0 = 1 := by simp [X0]
lemma X0_1 : X0 1 = 0 := by simp [X0]

lemma signed_eq (θ : ℝ) :
    OMA.S_mo_380071.signedDist (fun z => Phi z + θ * Psi z) X0 =
      Metric.infDist X0 (frontier (omega (fun z => Phi z + θ * Psi z))) := by
  have hc := F_cont θ
  unfold OMA.S_mo_380071.signedDist
  have h1 : X0 ∉ omega (fun z => Phi z + θ * Psi z) := by
    simp only [omega, Set.mem_setOf_eq, not_lt]
    simp only [Phi, Psi, X0_0, X0_1]; norm_num
  have h2 : X0 ∉ frontier (omega (fun z => Phi z + θ * Psi z)) := by
    intro h
    have := frontier_sub_zero _ hc h
    simp only [Set.mem_setOf_eq, Phi, Psi, X0_0, X0_1] at this
    norm_num at this
  simp [h1, h2]

lemma realq (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1/100) :
    let w := θ / 2
    let g := w - w ^ 2 + θ * (w / (1 + w))
    0 ≤ g ∧ 0 ≤ Real.sqrt (1 + g) - 1 ∧
    2 * (Real.sqrt (1 + g) - 1) ^ 2 + w ^ 2 - θ * (w / (1 + w)) ≤ -θ ^ 2 / 9 := by
  intro w g
  have hw : 0 < w := by positivity
  have hw1 : w ≤ 1/200 := by simp only [w]; linarith
  have hfrac : 0 ≤ w / (1 + w) := by positivity
  have hfrac2 : w / (1 + w) ≤ w := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hfrac3 : w / (1 + w) ≥ w - w ^ 2 := by
    rw [ge_iff_le, le_div_iff₀ (by positivity)]; nlinarith
  have hg0 : 0 ≤ g := by
    simp only [g]; nlinarith
  have hgle : g ≤ w * (1 + θ) := by
    simp only [g]; nlinarith
  refine ⟨hg0, ?_, ?_⟩
  · have : 1 ≤ Real.sqrt (1 + g) := by
      rw [Real.one_le_sqrt]; linarith
    linarith
  · have hu0 : 0 ≤ Real.sqrt (1 + g) - 1 := by
      have : 1 ≤ Real.sqrt (1 + g) := by rw [Real.one_le_sqrt]; linarith
      linarith
    have hsq : Real.sqrt (1 + g) ≤ 1 + g / 2 := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hu : Real.sqrt (1 + g) - 1 ≤ g / 2 := by linarith
    have hu2 : (Real.sqrt (1 + g) - 1) ^ 2 ≤ (g / 2) ^ 2 := by
      apply pow_le_pow_left₀ hu0 hu
    have hg2 : g ^ 2 ≤ (w * (1 + θ)) ^ 2 := pow_le_pow_left₀ hg0 hgle 2
    have hwθ : w = θ / 2 := rfl
    have hs : w / (1 + w) ≥ w - w ^ 2 := hfrac3
    have : θ * (w / (1 + w)) ≥ θ * (w - w ^ 2) := by
      apply mul_le_mul_of_nonneg_left hs h0.le
    rw [hwθ] at hs this hg2 ⊢
    nlinarith [sq_nonneg θ, mul_pos h0 h0, pow_pos h0 3, pow_pos h0 4]

lemma sub_single (p : E2) (δ : ℝ) : (p - EuclideanSpace.single (0 : Fin 2) δ) 0 = p 0 - δ ∧
    (p - EuclideanSpace.single (0 : Fin 2) δ) 1 = p 1 := by
  simp

lemma frontier_pt (θ : ℝ) (p : E2) (hp : Phi p + θ * Psi p = 0) (hp0 : -1 < p 0) :
    p ∈ frontier (omega (fun z => Phi z + θ * Psi z)) := by
  have hc := F_cont θ
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) (p 0 + 1) with hδ
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ p 0 + 1 := min_le_right _ _
    refine ⟨p - EuclideanSpace.single (0 : Fin 2) δ, ?_, ?_⟩
    · obtain ⟨h0, h1⟩ := sub_single p δ
      simp only [omega, Set.mem_setOf_eq]
      simp only [Phi, Psi] at hp ⊢
      rw [h0, h1]
      nlinarith
    · rw [dist_eq_norm]
      simp [EuclideanSpace.norm_single]
      rw [abs_of_pos hδ0]; linarith
  · intro h
    have := interior_subset h
    simp only [omega, Set.mem_setOf_eq] at this
    linarith

lemma dist_formula (θ : ℝ) (y : E2) (hy : Phi y + θ * Psi y = 0) :
    ‖X0 - y‖ ^ 2 = 1 + 2 * y 0 ^ 2 + y 1 ^ 4 - θ * Psi y := by
  rw [nsq]
  simp only [Phi] at hy
  simp [X0_0, X0_1]
  nlinarith

lemma q_exists (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1/100) :
    ∃ q : E2, q ∈ frontier (omega (fun z => Phi z + θ * Psi z)) ∧
      ‖X0 - q‖ ^ 2 ≤ 1 - θ ^ 2 / 9 := by
  obtain ⟨hg0, hu0, hb⟩ := realq θ h0 h1
  set w : ℝ := θ / 2 with hw
  set g : ℝ := w - w ^ 2 + θ * (w / (1 + w)) with hg
  set u : ℝ := Real.sqrt (1 + g) - 1 with hu
  have hwpos : 0 < w := by positivity
  let q : E2 := !₂[u, Real.sqrt w]
  have hq0 : q 0 = u := by simp [q]
  have hq1 : q 1 = Real.sqrt w := by simp [q]
  have hsw : Real.sqrt w ^ 2 = w := Real.sq_sqrt hwpos.le
  have hPsi : Psi q = w / (1 + w) := by
    simp only [Psi, hq1, hsw]
  have hF : Phi q + θ * Psi q = 0 := by
    have hs : Real.sqrt (1 + g) ^ 2 = 1 + g := Real.sq_sqrt (by linarith)
    simp only [Phi, hq0, hq1, hPsi]
    have : Real.sqrt w ^ 4 = w ^ 2 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, hsw]
    rw [this]
    simp only [hu]
    nlinarith
  have hpos : 0 < Real.sqrt (1 + g) := Real.sqrt_pos.mpr (by linarith)
  have hqf : q ∈ frontier (omega (fun z => Phi z + θ * Psi z)) :=
    frontier_pt θ q hF (by rw [hq0]; simp only [hu]; linarith)
  refine ⟨q, hqf, ?_⟩
  rw [dist_formula θ q hF, hq0, hPsi]
  have : q 1 ^ 4 = w ^ 2 := by
    rw [hq1, show (4:ℕ) = 2 * 2 from rfl, pow_mul, hsw]
  rw [this]
  linarith

open Filter Topology in
lemma grad_closure (f : E2 → ℝ) (hf : ContDiff ℝ 1 f) (p : E2) (hp : f p = 0)
    (hne : fderiv ℝ f p ≠ 0) : p ∈ closure {x | 0 < f x} := by
  have hd : DifferentiableAt ℝ f p := (hf.differentiable one_ne_zero) p
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ f p v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hne (ContinuousLinearMap.ext hcon)
  obtain ⟨v', hv'⟩ : ∃ v', 0 < fderiv ℝ f p v' := by
    rcases lt_or_gt_of_ne hv with h | h
    · exact ⟨-v, by simpa using h⟩
    · exact ⟨v, h⟩
  set L := fderiv ℝ f p v' with hL
  have hline : HasDerivAt (fun t : ℝ => p + t • v') v' 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v').const_add p
  have hg : HasDerivAt (fun t : ℝ => f (p + t • v')) L 0 :=
    hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hg
  have hslope2 : Tendsto (fun t : ℝ => t⁻¹ • (f (p + (0 + t) • v') - f (p + (0:ℝ) • v')))
      (𝓝[>] 0) (𝓝 L) :=
    hslope.mono_left (nhdsWithin_mono _ (fun t ht => ne_of_gt ht))
  have hev := hslope2.eventually_const_lt hv'
  rw [Metric.mem_closure_iff]
  intro ε hε
  have h2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < ε / (‖v'‖ + 1) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by positivity))
  obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (h2.and self_mem_nhdsWithin)).exists
  have ht0 : (0:ℝ) < t := ht3
  refine ⟨p + t • v', ?_, ?_⟩
  · simp only [Set.mem_setOf_eq]
    simp only [zero_add, zero_smul, add_zero, hp, sub_zero, smul_eq_mul] at ht1
    by_contra hcon
    push_neg at hcon
    have : t⁻¹ * f (p + t • v') ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht0.le) hcon
    linarith
  · rw [dist_eq_norm]
    have : ‖p - (p + t • v')‖ = t * ‖v'‖ := by
      rw [show p - (p + t • v') = -(t • v') by abel, norm_neg, norm_smul, Real.norm_of_nonneg ht0.le]
    rw [this]
    have h3 : t * ‖v'‖ ≤ t * (‖v'‖ + 1) := by nlinarith
    have h4 : t * (‖v'‖ + 1) < ε := by
      have := (lt_div_iff₀ (by positivity : (0:ℝ) < ‖v'‖ + 1)).mp ht2
      linarith
    linarith

lemma Phi_line_val (p e : E2) :
    HasDerivAt (fun t : ℝ => Phi (p + t • e))
      (-2 * e 0 - 2 * p 0 * e 0 + 2 * p 1 * e 1 - 4 * p 1 ^ 3 * e 1) 0 := by
  have ha : HasDerivAt (fun t : ℝ => p 0 + t * e 0) (e 0) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e 0)).const_add (p 0)
  have hb : HasDerivAt (fun t : ℝ => p 1 + t * e 1) (e 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (e 1)).const_add (p 1)
  have := (((ha.const_mul (-2)).sub (ha.pow 2)).add (hb.pow 2)).sub (hb.pow 4)
  refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp <;> ring
  · exact Filter.Eventually.of_forall (fun t => by simp [Phi] <;> ring)

lemma Phi_line_fd (p e : E2) : HasDerivAt (fun t : ℝ => Phi (p + t • e)) (fderiv ℝ Phi p e) 0 := by
  have hd : DifferentiableAt ℝ Phi p := (Phi_cd.differentiable one_ne_zero) p
  have hline : HasDerivAt (fun t : ℝ => p + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add p
  exact hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)

lemma Phi_grad (p : E2) (hp : Phi p = 0) : fderiv ℝ Phi p ≠ 0 := by
  intro h
  have h0 := (Phi_line_fd p (EuclideanSpace.single 0 1)).unique (Phi_line_val p (EuclideanSpace.single 0 1))
  have h1 := (Phi_line_fd p (EuclideanSpace.single 1 1)).unique (Phi_line_val p (EuclideanSpace.single 1 1))
  rw [h] at h0 h1
  simp at h0 h1
  simp only [Phi] at hp
  have ha : p 0 = -1 := by linarith
  have hb : p 1 * (1 - 2 * p 1 ^ 2) = 0 := by linarith
  rcases mul_eq_zero.mp hb with hb | hb
  · rw [ha, hb] at hp; norm_num at hp
  · rw [ha] at hp
    have : p 1 ^ 2 = 1 / 2 := by linarith
    nlinarith

lemma Phi_frontier : frontier (omega Phi) = Phi ⁻¹' {0} := by
  have hc := Phi_cd.continuous
  ext p
  constructor
  · intro h
    exact frontier_sub_zero Phi hc h
  · intro h
    have hp : Phi p = 0 := h
    refine ⟨grad_closure Phi Phi_cd p hp (Phi_grad p hp), ?_⟩
    intro hi
    have := interior_subset hi
    simp only [omega, Set.mem_setOf_eq] at this
    linarith

def O : E2 := !₂[0, 0]
lemma O_0 : O 0 = 0 := by simp [O]
lemma O_1 : O 1 = 0 := by simp [O]

lemma Phi_O : Phi O = 0 := by simp [Phi, O_0, O_1]

lemma O_frontier : O ∈ frontier (omega Phi) := by
  rw [Phi_frontier]; exact Phi_O

lemma norm_X0_O : ‖X0 - O‖ = 1 := by
  have h : ‖X0 - O‖ ^ 2 = 1 := by rw [nsq]; simp [X0_0, X0_1, O_0, O_1]
  have h0 : 0 ≤ ‖X0 - O‖ := norm_nonneg _
  nlinarith

lemma infDist_Phi : Metric.infDist X0 (frontier (omega Phi)) = 1 := by
  apply le_antisymm
  · have := Metric.infDist_le_dist_of_mem (x := X0) O_frontier
    rw [dist_eq_norm, norm_X0_O] at this; exact this
  · rw [Metric.le_infDist ⟨O, O_frontier⟩]
    intro y hy
    rw [Phi_frontier] at hy
    have hy0 : Phi y = 0 := hy
    have hd := dist_formula 0 y (by simp [hy0])
    simp at hd
    rw [dist_eq_norm]
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 ^ 2), norm_nonneg (X0 - y)]

lemma bounded_omega : Bornology.IsBounded (omega Phi) := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨10, fun x hx => ?_⟩
  simp only [omega, Set.mem_setOf_eq, Phi] at hx
  have h1 : x 1 ^ 2 < 2 := by nlinarith [sq_nonneg (x 0 + 1), sq_nonneg (x 1 ^ 2 - 1)]
  have h2 : (x 0 + 1) ^ 2 < 2 := by nlinarith [sq_nonneg (x 1 ^ 2 - 1)]
  have h3 : x 0 ^ 2 < 10 := by nlinarith [sq_nonneg (x 0 + 1)]
  have : ‖x‖ ^ 2 ≤ 10 ^ 2 := by rw [nsq]; nlinarith
  nlinarith [norm_nonneg x]

lemma X0_notin : X0 ∉ closure (omega Phi) := by
  intro h
  have := closure_sub Phi Phi_cd.continuous h
  simp only [Set.mem_setOf_eq, Phi, X0_0, X0_1] at this
  norm_num at this

lemma zero_dist_unique (y : E2) (hy : Phi y = 0) (h : ‖X0 - y‖ = 1) : y = O := by
  have hd := dist_formula 0 y (by simp [hy])
  simp only [zero_mul, sub_zero, h] at hd
  have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 ^ 2)]
  have h1 : y 1 = 0 := by
    have : y 1 ^ 4 = 0 := by nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 ^ 2)]
    exact pow_eq_zero_iff (by norm_num) |>.mp this
  ext i; fin_cases i
  · simpa [O_0] using h0
  · simpa [O_1] using h1

lemma key (θ : ℝ) (h0 : 0 < θ) (h1 : θ ≤ 1 / 100) (y : E2)
    (hy : y ∈ minSet Phi Psi X0 θ) : θ / 9 ≤ y 1 ^ 2 := by
  obtain ⟨hz, hs⟩ := hy
  rw [signed_eq] at hs
  obtain ⟨q, hq, hqd⟩ := q_exists θ h0 h1
  have h2 : ‖X0 - y‖ ≤ ‖X0 - q‖ := by
    rw [← hs]
    have := Metric.infDist_le_dist_of_mem (x := X0) hq
    rwa [dist_eq_norm] at this
  have h3 : ‖X0 - y‖ ^ 2 ≤ 1 - θ ^ 2 / 9 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  rw [dist_formula θ y hz] at h3
  have hp : Psi y ≤ y 1 ^ 2 := by
    unfold Psi
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (y 1)]
  have : θ * Psi y ≤ θ * y 1 ^ 2 := mul_le_mul_of_nonneg_left hp h0.le
  have h4 : θ ^ 2 / 9 ≤ θ * y 1 ^ 2 := by
    nlinarith [sq_nonneg (y 0), sq_nonneg (y 1 ^ 2)]
  by_contra hcon
  push_neg at hcon
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_380071.main := by
  intro H
  have hψ : ∃ M : ℝ, ∀ x, |Psi x| < M :=
    ⟨2, fun x => by rw [abs_of_nonneg (Psi_nn x)]; linarith [Psi_lt x]⟩
  have hex : ∃! y₀, y₀ ∈ frontier (omega Phi) ∧
      ‖X0 - y₀‖ = Metric.infDist X0 (frontier (omega Phi)) := by
    refine ⟨O, ⟨O_frontier, by rw [norm_X0_O, infDist_Phi]⟩, ?_⟩
    rintro y ⟨hy1, hy2⟩
    rw [infDist_Phi] at hy2
    rw [Phi_frontier] at hy1
    exact zero_dist_unique y hy1 hy2
  obtain ⟨θ₀, hθ₀, y, hy, hc, hd⟩ := H 2 (by norm_num) Phi Psi X0 Phi_cd bounded_omega
    ⟨O, O_frontier⟩ Phi_frontier.symm
    (fun x hx => Phi_grad x (by rw [Phi_frontier] at hx; exact hx)) X0_notin hex Psi_cd hψ
  have e0 : (fun z => Phi z + 0 * Psi z) = Phi := by funext z; simp
  have hy0 : y 0 = O := by
    obtain ⟨hz, hs⟩ := hy 0 ⟨le_refl _, hθ₀⟩
    rw [signed_eq, e0, infDist_Phi] at hs
    simp only [zero_mul, add_zero] at hz
    exact zero_dist_unique _ hz hs.symm
  have hdw : HasDerivWithinAt y (derivWithin y (Set.Ico 0 θ₀) 0) (Set.Ico 0 θ₀) 0 :=
    ((hd 0 ⟨le_refl _, hθ₀⟩).hasDerivWithinAt)
  set D := derivWithin y (Set.Ico 0 θ₀) 0
  have hlo := (hasDerivWithinAt_iff_isLittleO.mp hdw).def (zero_lt_one' ℝ)
  set C : ℝ := ‖D‖ + 1 with hCdef
  have hev1 : ∀ᶠ θ in nhdsWithin (0:ℝ) (Set.Ioo 0 θ₀), ‖y θ - y 0‖ ≤ C * ‖θ - 0‖ := by
    have hlo' := hlo.filter_mono (nhdsWithin_mono _ Set.Ioo_subset_Ico_self)
    filter_upwards [hlo'] with θ hθ
    have h1 : ‖y θ - y 0‖ ≤ ‖y θ - y 0 - (θ - 0) • D‖ + ‖(θ - 0) • D‖ := by
      have := norm_add_le (y θ - y 0 - (θ - 0) • D) ((θ - 0) • D)
      simpa using this
    rw [norm_smul] at h1
    rw [hCdef]
    nlinarith [norm_nonneg (θ - 0), norm_nonneg D]
  rw [nhdsWithin_Ioo_eq_nhdsGT hθ₀] at hev1
  have hev2 : ∀ᶠ θ in nhdsWithin (0:ℝ) (Set.Ioi 0), θ < min (min θ₀ (1 / 100)) (1 / (9 * C ^ 2 + 1)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min (lt_min hθ₀ (by norm_num)) (by positivity)))
  obtain ⟨θ, h1, h2, h3⟩ := (hev1.and (hev2.and self_mem_nhdsWithin)).exists
  have h3' : 0 < θ := h3
  have hθa : θ < θ₀ := lt_of_lt_of_le h2 ((min_le_left _ _).trans (min_le_left _ _))
  have hθb : θ ≤ 1 / 100 := (h2.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  have hθc : θ < 1 / (9 * C ^ 2 + 1) := h2.trans_le (min_le_right _ _)
  have hk := key θ h3' hθb (y θ) (hy θ ⟨h3'.le, hθa⟩)
  rw [hy0] at h1
  have hn : ‖y θ - O‖ ^ 2 = (y θ 0) ^ 2 + (y θ 1) ^ 2 := by
    rw [nsq]; simp [O_0, O_1]
  rw [Real.norm_of_nonneg (by linarith : (0:ℝ) ≤ θ - 0)] at h1
  have h5 : ‖y θ - O‖ ^ 2 ≤ (C * (θ - 0)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h6 : θ / 9 ≤ (C * θ) ^ 2 := by
    have : (y θ 1) ^ 2 ≤ ‖y θ - O‖ ^ 2 := by rw [hn]; nlinarith [sq_nonneg (y θ 0)]
    simp only [sub_zero] at h5
    linarith
  have h7 : 1 ≤ 9 * C ^ 2 * θ := by
    have : θ / 9 ≤ C ^ 2 * θ ^ 2 := by nlinarith
    have h8 : 1 / 9 ≤ C ^ 2 * θ := by
      by_contra hcon; push_neg at hcon
      nlinarith [mul_lt_mul_of_pos_left hcon h3']
    nlinarith
  rw [lt_div_iff₀ (by positivity)] at hθc
  nlinarith [sq_nonneg C]
