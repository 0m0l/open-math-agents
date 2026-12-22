import OMAStatements.S_mo_137834

namespace OMA.P_mo_137834

open OMA.S_mo_137834 MeasureTheory Set Metric
open scoped Topology

private lemma integrable_of_supported {X : Type*} [MeasureSpace X] [TopologicalSpace X]
    [BorelSpace X] [T2Space X] [IsFiniteMeasureOnCompacts (volume : Measure X)]
    {f : X → ℂ} {S : Set X} {M : ℝ} (hS : IsCompact S) (hf : Measurable f)
    (hs : Function.support f ⊆ S) (hb : ∀ x ∈ S, ‖f x‖ ≤ M) : Integrable f := by
  apply (integrableOn_iff_integrable_of_support_subset hs).mp
  have hM : Integrable (fun _ : X => M) (volume.restrict S) :=
    integrableOn_const hS.measure_ne_top
  exact hM.mono' hf.aestronglyMeasurable
    ((ae_restrict_iff' hS.measurableSet).2 (Filter.Eventually.of_forall hb))

private lemma cap_coords {m : ℕ} {x : Space m} {σ r : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ cap σ r) : |x.1 - σ| ≤ r ∧ ‖x.2‖ ≤ r := by
  change (x.1 - σ) ^ 2 + ‖x.2 - 0‖ ^ 2 ≤ r ^ 2 at hx
  rw [sub_zero] at hx
  constructor
  · rw [← sq_le_sq₀ (abs_nonneg _) hr, sq_abs]
    linarith [sq_nonneg ‖x.2‖]
  · rw [← sq_le_sq₀ (norm_nonneg _) hr]
    linarith [sq_nonneg (x.1 - σ)]

private lemma cap_box {m : ℕ} {σ r : ℝ} (hr : 0 ≤ r) :
    cap (m := m) σ r ⊆ Metric.closedBall ((σ, 0) : Space m) r := by
  intro x hx
  obtain ⟨h₁, h₂⟩ := cap_coords hr hx
  simpa [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, dist_zero_right, max_le_iff]
    using And.intro h₁ h₂

private lemma freq_box {m : ℕ} {x x' : Space m} {r : ℝ} (hr : 0 ≤ r)
    (hr' : r ≤ 1 / 4) (hx : x ∈ cap 1 r) (hx' : x' ∈ cap (-1) r) :
    graph x + graph x' ∈ Metric.closedBall ((-1, 0) : Spacetime m) (4 * r) := by
  obtain ⟨hx₀, hxu⟩ := cap_coords hr hx
  obtain ⟨hx'₀, hx'u⟩ := cap_coords hr hx'
  have hs (a : ℝ) (h : |a - 1| ≤ r) : |a ^ 2 - 1| ≤ 3 * r := by
    have ha : |a + 1| ≤ 3 := by
      rw [abs_le] at h ⊢
      constructor <;> linarith
    rw [show a ^ 2 - 1 = (a - 1) * (a + 1) by ring, abs_mul]
    nlinarith [mul_le_mul h ha (abs_nonneg _) hr]
  have he₁ := hs x.1 hx₀
  have he₂ := hs (-x'.1) (by
    rw [show -x'.1 - 1 = -(x'.1 - -1) by ring, abs_neg]
    exact hx'₀)
  have hsq (a : ℝ) (ha : 0 ≤ a) (har : a ≤ r) : a ^ 2 ≤ r := by
    calc
      a ^ 2 = a * a := by ring
      _ ≤ r * 1 := mul_le_mul har (by linarith) ha hr
      _ = r := mul_one _
  have htime : |-(sqNorm x) / 2 + -(sqNorm x') / 2 + 1| ≤ 4 * r := by
    rw [abs_le] at he₁ he₂ ⊢
    dsimp [sqNorm]
    constructor <;> nlinarith [hsq _ (norm_nonneg _) hxu, hsq _ (norm_nonneg _) hx'u,
      sq_nonneg ‖x.2‖, sq_nonneg ‖x'.2‖]
  have hhead : |x.1 + x'.1| ≤ 4 * r := by
    rw [abs_le] at hx₀ hx'₀ ⊢
    constructor <;> linarith
  have htail : ‖x.2 + x'.2‖ ≤ 4 * r :=
    (norm_add_le _ _).trans (by linarith)
  simpa [graph, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, dist_zero_right,
    Prod.norm_def, Real.norm_eq_abs, max_le_iff, sub_neg_eq_add] using And.intro htime (And.intro hhead htail)

private noncomputable def vertex {m : ℕ} (y : Space m) (u : Tail m) : ℝ :=
  -(y.1 ^ 2 / 2 + ‖u‖ ^ 2 + ‖y.2 - u‖ ^ 2) / 2

private noncomputable def height {m : ℕ} (y : Space m) (u : Tail m) (s : ℝ) : ℝ :=
  vertex y u - (s - y.1 / 2) ^ 2

private noncomputable def root {m : ℕ} (z : Spacetime m) (u : Tail m) : ℝ :=
  √(vertex z.2 u - z.1)

-- On the contributing branch, the positive root gives the first frequency coordinate.
-- The cap separation makes the absolute derivative at least one wherever the numerator is nonzero.
private noncomputable def kernel {m : ℕ} (f₁ f₂ : Space m → ℂ)
    (z : Spacetime m) (u : Tail m) : ℂ :=
  let s := z.2.1 / 2 + root z u
  (f₁ (s, u) * f₂ (z.2 - (s, u))) / ((max 1 (2 * root z u) : ℝ) : ℂ)

private lemma graph_sum {m : ℕ} (y : Space m) (u : Tail m) (s : ℝ) :
    graph (s, u) + graph (y - (s, u)) = (height y u s, y) := by
  apply Prod.ext
  · dsimp [graph, height, vertex, sqNorm]
    ring
  · change (s, u) + (y - (s, u)) = y
    abel

private lemma kernel_continuous {m : ℕ} {f₁ f₂ : Space m → ℂ}
    (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun p : Spacetime m × Tail m => kernel f₁ f₂ p.1 p.2) := by
  unfold kernel root vertex
  fun_prop (disch :=
    intro x
    exact_mod_cast (ne_of_gt (zero_lt_one.trans_le (le_max_left (1 : ℝ) _))))

private lemma separation {m : ℕ} {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    {x x' : Space m} (h₁ : x ∈ cap 1 r) (h₂ : x' ∈ cap (-1) r) :
    1 ≤ x.1 - x'.1 := by
  have h₁' := (abs_le.mp (cap_coords hr h₁).1).1
  have h₂' := (abs_le.mp (cap_coords hr h₂).1).2
  linarith

private lemma kernel_support {m : ℕ} {f₁ f₂ : Space m → ℂ}
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (h₁ : tsupport f₁ ⊆ cap 1 r) (h₂ : tsupport f₂ ⊆ cap (-1) r)
    {z : Spacetime m} {u : Tail m} (hk : kernel f₁ f₂ z u ≠ 0) :
    z ∈ Metric.closedBall ((-1, 0) : Spacetime m) (4 * r) ∧
      u ∈ Metric.closedBall (0 : Tail m) r ∧ z.1 < vertex z.2 u := by
  let s := z.2.1 / 2 + root z u
  have hf₁ : f₁ (s, u) ≠ 0 := by
    intro hz
    apply hk
    change (f₁ (s, u) * f₂ (z.2 - (s, u))) /
      ((max 1 (2 * root z u) : ℝ) : ℂ) = 0
    simp [hz]
  have hf₂ : f₂ (z.2 - (s, u)) ≠ 0 := by
    intro hz
    apply hk
    change (f₁ (s, u) * f₂ (z.2 - (s, u))) /
      ((max 1 (2 * root z u) : ℝ) : ℂ) = 0
    simp [hz]
  have hc₁ := h₁ (subset_tsupport f₁ hf₁)
  have hc₂ := h₂ (subset_tsupport f₂ hf₂)
  have hs := separation hr hr' hc₁ hc₂
  change 1 ≤ s - (z.2.1 - s) at hs
  have hroot : 0 < root z u := by dsimp [s] at hs; linarith
  have ha : 0 < vertex z.2 u - z.1 := Real.sqrt_pos.mp hroot
  have hz : height z.2 u s = z.1 := by
    have hsq := Real.sq_sqrt ha.le
    dsimp [height, s, root]
    rw [add_sub_cancel_left, hsq]
    ring
  refine ⟨?_, ?_, sub_pos.mp ha⟩
  · have h := freq_box hr hr' hc₁ hc₂
    rwa [graph_sum, hz, Prod.eta] at h
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (cap_coords hr hc₁).2

private lemma kernel_bound {m : ℕ} {f₁ f₂ : Space m → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (h₁ : ∀ x, ‖f₁ x‖ ≤ M) (h₂ : ∀ x, ‖f₂ x‖ ≤ M)
    (z : Spacetime m) (u : Tail m) :
    ‖kernel f₁ f₂ z u‖ ≤ M ^ 2 := by
  unfold kernel
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans (le_max_left _ _)), div_le_iff₀
      (zero_lt_one.trans_le (le_max_left _ _)), pow_two]
  refine (mul_le_mul (h₁ _) (h₂ _) (norm_nonneg _) hM).trans ?_
  exact le_mul_of_one_le_right (mul_nonneg hM hM) (le_max_left _ _)

private lemma height_image (a b : ℝ) :
    (fun s : ℝ => b - (s - a) ^ 2) '' Ioi a = Iio b := by
  ext t
  constructor
  · rintro ⟨s, hs, rfl⟩
    change b - (s - a) ^ 2 < b
    exact sub_lt_self _ (sq_pos_of_pos (sub_pos.mpr hs))
  · intro ht
    have hd : 0 < b - t := sub_pos.mpr ht
    refine ⟨a + √(b - t), ?_, ?_⟩
    · exact lt_add_of_pos_right _ (Real.sqrt_pos.2 hd)
    · change b - (a + √(b - t) - a) ^ 2 = t
      rw [add_sub_cancel_left, Real.sq_sqrt hd.le]
      ring

private lemma substitution {m : ℕ} {f₁ f₂ : Space m → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (h₁ : tsupport f₁ ⊆ cap 1 r) (h₂ : tsupport f₂ ⊆ cap (-1) r)
    (h : Spacetime m → ℂ) (y : Space m) (u : Tail m) :
    (∫ t : ℝ, h (t, y) * kernel f₁ f₂ (t, y) u) =
    ∫ s : ℝ, h (height y u s, y) * (f₁ (s, u) * f₂ (y - (s, u))) := by
  let a := y.1 / 2
  let b := vertex y u
  have hsep (s : ℝ) (hf₁ : f₁ (s, u) ≠ 0) (hf₂ : f₂ (y - (s, u)) ≠ 0) :
      1 ≤ 2 * (s - a) := by
    have hs := separation hr hr' (h₁ (subset_tsupport f₁ hf₁)) (h₂ (subset_tsupport f₂ hf₂))
    change 1 ≤ s - (y.1 - s) at hs
    dsimp [a]
    linarith
  have hderiv (s : ℝ) (_ : s ∈ Ioi a) :
      HasDerivWithinAt (height y u) (- (2 * (s - a))) (Ioi a) s := by
    exact ((hasDerivAt_const s b).sub (((hasDerivAt_id s).sub_const a).pow 2)).hasDerivWithinAt.congr_deriv (by dsimp; ring)
  have hinj : InjOn (height y u) (Ioi a) := by
    intro s hs s' hs' he
    change b - (s - a) ^ 2 = b - (s' - a) ^ 2 at he
    have he' : (s - a) ^ 2 = (s' - a) ^ 2 := by linarith
    have := (sq_le_sq₀ (sub_pos.mpr hs).le (sub_pos.mpr hs').le).mp he'.le
    have := (sq_le_sq₀ (sub_pos.mpr hs').le (sub_pos.mpr hs).le).mp he'.ge
    linarith
  have himage : height y u '' Ioi a = Iio b := height_image a b
  have htzero (t : ℝ) (ht : t ∉ Iio b) : h (t, y) * kernel f₁ f₂ (t, y) u = 0 := by
    by_cases hk : kernel f₁ f₂ (t, y) u = 0
    · simp [hk]
    · exact False.elim (ht (kernel_support hr hr' h₁ h₂ hk).2.2)
  have hszero (s : ℝ) (hs : s ∉ Ioi a) :
      h (height y u s, y) * (f₁ (s, u) * f₂ (y - (s, u))) = 0 := by
    by_cases hf₁ : f₁ (s, u) = 0
    · simp [hf₁]
    by_cases hf₂ : f₂ (y - (s, u)) = 0
    · simp [hf₂]
    exact False.elim (hs (show a < s from by linarith [hsep s hf₁ hf₂]))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero htzero,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hszero, ← himage,
      integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hs' : 0 < s - a := sub_pos.mpr hs
  have hroot : root (height y u s, y) u = s - a := by
    change √(b - (b - (s - a) ^ 2)) = s - a
    rw [show b - (b - (s - a) ^ 2) = (s - a) ^ 2 by ring, Real.sqrt_sq hs'.le]
  have habs : |-(2 * (s - a))| = 2 * (s - a) := by rw [abs_neg, abs_of_pos (by positivity)]
  have hx : y.1 / 2 + root (height y u s, y) u = s := by rw [hroot]; dsimp [a]; ring
  unfold kernel
  dsimp only
  rw [hx, hroot, habs]
  by_cases hf₁ : f₁ (s, u) = 0
  · simp [hf₁]
  by_cases hf₂ : f₂ (y - (s, u)) = 0
  · simp [hf₂]
  rw [max_eq_right (hsep s hf₁ hf₂), Complex.real_smul]
  have hn : ((2 * (s - a) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 2 * (s - a)).ne'
  field_simp


private lemma pairing {m : ℕ} {f₁ f₂ : Space m → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1 / 4)
    (hc₁ : Continuous f₁) (hc₂ : Continuous f₂)
    (h₁ : tsupport f₁ ⊆ cap 1 r) (h₂ : tsupport f₂ ⊆ cap (-1) r)
    (h : Spacetime m → ℂ) (hh : Continuous h)
    (hi : Integrable (fun z => h z * ∫ u, kernel f₁ f₂ z u)) :
    (∫ z, h z * ∫ u, kernel f₁ f₂ z u) =
      ∫ p : Space m × Space m, h (graph p.1 + graph p.2) * (f₁ p.1 * f₂ p.2) := by
  let F := fun p : Space m × Space m => h (graph p.1 + graph p.2) * (f₁ p.1 * f₂ p.2)
  -- Replace the second frequency by the sum of both frequencies.
  let e := MeasurableEquiv.shearSubRight (Space m)
  let : (volume : Measure (Space m)).IsAddLeftInvariant := by
    change ((volume : Measure ℝ).prod (volume : Measure (Tail m))).IsAddLeftInvariant
    infer_instance
  have he : MeasurePreserving e volume volume :=
    measurePreserving_prod_sub (volume : Measure (Space m)) (volume : Measure (Space m))
  have hF : Integrable F := by
    have hcF : Continuous F := by dsimp [F, graph, sqNorm]; fun_prop
    refine hcF.integrable_of_hasCompactSupport ?_
    apply ((isCompact_closedBall ((1, 0) : Space m) r).prod
      (isCompact_closedBall ((-1, 0) : Space m) r)).of_isClosed_subset
        (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
    intro p hp
    change F p ≠ 0 at hp
    have hp₁ : f₁ p.1 ≠ 0 := by intro hz; apply hp; simp [F, hz]
    have hp₂ : f₂ p.2 ≠ 0 := by intro hz; apply hp; simp [F, hz]
    exact ⟨cap_box hr (h₁ (subset_tsupport f₁ hp₁)), cap_box hr (h₂ (subset_tsupport f₂ hp₂))⟩
  have hslice (y : Space m) : Integrable (fun x : Space m => F (x, y - x)) := by
    apply Continuous.integrable_of_hasCompactSupport
    · dsimp [F, graph, sqNorm]; fun_prop
    · apply (isCompact_closedBall ((1, 0) : Space m) r).of_isClosed_subset
        (isClosed_tsupport _)
      apply closure_minimal _ isClosed_closedBall
      intro x hx
      apply cap_box hr (h₁ (subset_tsupport f₁ _))
      change F (x, y - x) ≠ 0 at hx
      intro hz
      exact hx (by simp [F, hz])
  have hkslice (y : Space m) :
      Integrable (fun q : ℝ × Tail m => h (q.1, y) * kernel f₁ f₂ (q.1, y) q.2) := by
    apply Continuous.integrable_of_hasCompactSupport
    · have hc := kernel_continuous hc₁ hc₂
      fun_prop
    · apply ((isCompact_closedBall (-1 : ℝ) (4 * r)).prod
        (isCompact_closedBall (0 : Tail m) r)).of_isClosed_subset
          (isClosed_tsupport _)
      apply closure_minimal _ (isClosed_closedBall.prod isClosed_closedBall)
      intro q hq
      change h (q.1, y) * kernel f₁ f₂ (q.1, y) q.2 ≠ 0 at hq
      have hk : kernel f₁ f₂ (q.1, y) q.2 ≠ 0 := by intro hz; simp [hz] at hq
      obtain ⟨ht, hu, _⟩ := kernel_support hr hr' h₁ h₂ hk
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at ht
      exact ⟨ht.1, hu⟩
  change _ = ∫ p, F p
  rw [← he.integral_comp' F]
  calc
    (∫ z, h z * ∫ u, kernel f₁ f₂ z u) =
        ∫ y : Space m, ∫ t : ℝ, h (t, y) * ∫ u, kernel f₁ f₂ (t, y) u :=
      integral_prod_symm _ hi
    _ = ∫ y : Space m, ∫ u : Tail m, ∫ t : ℝ, h (t, y) * kernel f₁ f₂ (t, y) u := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp_rw [← integral_const_mul]
      exact integral_integral_swap (hkslice y)
    _ = ∫ y : Space m, ∫ u : Tail m, ∫ s : ℝ, F ((s, u), y - (s, u)) := by
      apply integral_congr_ae
      filter_upwards [] with y
      apply integral_congr_ae
      filter_upwards [] with u
      simpa only [F, graph_sum] using substitution hr hr' h₁ h₂ h y u
    _ = ∫ y : Space m, ∫ x : Space m, F (x, y - x) := by
      apply integral_congr_ae
      filter_upwards [] with y
      exact (integral_prod_symm _ (hslice y)).symm
    _ = ∫ p, F (e p) := (integral_prod_symm _ (he.integrable_comp_of_integrable hF)).symm

private theorem solve : type_of% @OMA.S_mo_137834.main := by
  intro m K A hK hA
  let V := (volume : Measure (Tail m)).real (Metric.closedBall 0 1)
  let B := A ^ 2 * K ^ m * V
  let C := 8 * K
  let D := B + 1
  have hD : 0 < D := by dsimp [D, B, V]; positivity
  refine ⟨max 1 (4 * K), C, le_max_left _ _, (by dsimp [C]; positivity), ?_⟩
  intro ε hε
  refine ⟨D, hD, ?_⟩
  intro L hL f₁ f₂ hd₁ hd₂ h₁ h₂ hm₁ hm₂
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hL₄ : 4 * K ≤ L := (le_max_right _ _).trans hL
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  let r := K / L
  have hr : 0 < r := div_pos hK hL₀
  have hr' : r ≤ 1 / 4 := (div_le_iff₀ hL₀).2 (by linarith)
  let M := A * Real.sqrt L ^ (m + 1)
  have hM : 0 ≤ M := by positivity
  have hc := kernel_continuous hd₁.continuous hd₂.continuous
  let g := fun z : Spacetime m => ∫ u, kernel f₁ f₂ z u
  have hgm : Measurable g := hc.stronglyMeasurable.integral_prod_right'.measurable
  let S := Metric.closedBall ((-1, 0) : Spacetime m) (4 * r)
  let U := Metric.closedBall (0 : Tail m) r
  have hgs : Function.support g ⊆ S := by
    intro z hz
    by_contra hz'
    apply hz
    apply integral_eq_zero_of_ae
    filter_upwards [] with u
    by_contra hk
    exact hz' (kernel_support hr.le hr' h₁ h₂ hk).1
  have hg_bound (z : Spacetime m) : ‖g z‖ ≤ B * L := by
    have hzero (u : Tail m) (hu : u ∉ U) : kernel f₁ f₂ z u = 0 := by
      by_contra hk
      exact hu (kernel_support hr.le hr' h₁ h₂ hk).2.1
    change ‖∫ u, kernel f₁ f₂ z u‖ ≤ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    refine (norm_setIntegral_le_of_norm_le_const measure_closedBall_lt_top
      (fun u _ => kernel_bound hM hm₁ hm₂ z u)).trans_eq ?_
    have hvol : (volume : Measure (Tail m)).real U = r ^ m * V := by
      rw [Measure.addHaar_real_closedBall' _ _ hr.le, finrank_euclideanSpace_fin]
    rw [hvol]
    have hp : M ^ 2 = A ^ 2 * L ^ (m + 1) := by
      dsimp [M]
      rw [mul_pow, ← pow_mul, Nat.mul_comm (m + 1) 2, pow_mul, Real.sq_sqrt hL₀.le]
    rw [hp]
    dsimp [r, B]
    rw [div_pow, pow_succ L m]
    field_simp
    <;> ring
  have hgi : Integrable g :=
    integrable_of_supported (isCompact_closedBall _ _) hgm hgs (fun z _ => hg_bound z)
  refine ⟨g, hgm, hgi, ?_, ?_, ?_⟩
  · have hs := closure_minimal hgs isClosed_closedBall
    intro z hz
    have hp := hs hz
    simp only [S, Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, sub_neg_eq_add,
      dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff] at hp
    change (z.1 + 1) ^ 2 + (z.2.1 ^ 2 + ‖z.2.2‖ ^ 2) < (C / L) ^ 2
    have ht : (z.1 + 1) ^ 2 ≤ (4 * r) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hp.1
    have hx : z.2.1 ^ 2 ≤ (4 * r) ^ 2 := by
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).2 hp.2.1
    have hu : ‖z.2.2‖ ^ 2 ≤ (4 * r) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hp.2.2
    have hC : 8 * r ≤ C / L := by
      simp [r, C, mul_div_assoc]
    have hC' := (sq_le_sq₀ (by positivity : 0 ≤ 8 * r) (by positivity : 0 ≤ C / L)).2 hC
    nlinarith [sq_pos_of_pos hr]
  · intro z
    have hBD : B ≤ D := le_add_of_nonneg_right zero_le_one
    have hpow : 1 ≤ L ^ (2 * ε : ℝ) := Real.one_le_rpow hL₁ (by positivity)
    exact (hg_bound z).trans (mul_le_mul_of_nonneg_right
      (hBD.trans (le_mul_of_one_le_right hD.le hpow)) hL₀.le)
  · intro h hh hh'
    apply pairing hr.le hr' hd₁.continuous hd₂.continuous h₁ h₂ h hh
    have hS : IsCompact S := isCompact_closedBall _ _
    obtain ⟨N, hN⟩ := hS.exists_bound_of_continuousOn hh.continuousOn
    refine integrable_of_supported (M := N * (B * L)) hS (hh.measurable.mul hgm) ?_ ?_
    · intro z hz
      apply hgs
      intro hg
      change h z * g z ≠ 0 at hz
      exact hz (by rw [hg, mul_zero])
    · intro z hz
      rw [norm_mul]
      exact mul_le_mul (hN _ hz) (hg_bound _) (norm_nonneg _)
        ((norm_nonneg _).trans (hN _ hz))

end OMA.P_mo_137834

theorem OMA.solution : type_of% @OMA.S_mo_137834.main := OMA.P_mo_137834.solve
