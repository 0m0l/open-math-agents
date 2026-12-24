import OMAReductions.R_mo_115427_R2

/-!
# The sphere step: a density of total mass zero is a Jacobian on the sphere

Let `f` be smooth, compactly supported in `ℝⁿ`, `n ≥ 2`, with integral zero. We construct a smooth
map `W` of the sphere to `ℝⁿ` with `det DW = f`. No h-principle is used.

* If `G > 0` at `0`, every ray from `0` to `∞` has total mass `0` and all partial masses are positive, then
  `W y = y (n ∫₀¹ G (s y) sⁿ⁻¹ ds)^(1/n)` works, and the same formula holds in the chart at `∞` (`formula`).
* A diffeomorphism isotopic to the identity may be applied first. Positive densities with equal mass on a
  connected open set are related by explicit moves along coordinate lines (`moser`).
* Move a point where `f < 0` to `0` and a point where `f > 0` to `∞` (`sphere_main`; inversions reverse
  orientation). Rotating towards the phase chosen by the sign of `G` in `N` thin sectors, then moving in or out
  along rays, puts almost all positive mass in the unit ball and almost all negative mass outside (`comb`).
* Then `G` is positive up to a small error in the ball, so it can be made almost radial (`unif`), and the small
  errors on rays are absorbed by redistributing the mass near `0` and `∞` (`final`).
-/

section PartA1

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Jacobian determinant. -/
noncomputable def jac (f : E → E) (x : E) : ℝ := LinearMap.det (fderiv ℝ f x).toLinearMap

lemma jac_comp {f g : E → E} {x : E} (hf : DifferentiableAt ℝ f (g x)) (hg : DifferentiableAt ℝ g x) :
    jac (f ∘ g) x = jac f (g x) * jac g x := by
  unfold jac
  rw [fderiv_comp x hf hg]
  exact LinearMap.det_comp _ _

lemma jac_congr {f g : E → E} {x : E} (h : f =ᶠ[𝓝 x] g) : jac f x = jac g x := by
  unfold jac; rw [h.fderiv_eq]

lemma jac_id (x : E) : jac (fun y : E => y) x = 1 := by
  unfold jac; simp

lemma continuous_jac {f : E → E} (hf : ContDiff ℝ ∞ f) : Continuous (jac f) :=
  ContinuousLinearMap.continuous_det.comp (hf.continuous_fderiv (by simp))

lemma jac_smul_rank {f : E → E} {x : E} {m : ℝ} {l : E →L[ℝ] ℝ} {v : E}
    (h : fderiv ℝ f x = m • ContinuousLinearMap.id ℝ E + l.smulRight v) (hm : m ≠ 0) :
    jac f x = m ^ (Module.finrank ℝ E) * (1 + l v / m) := by
  unfold jac
  rw [h]
  have : (m • ContinuousLinearMap.id ℝ E + l.smulRight v).toLinearMap
      = m • LinearMap.transvection (l.toLinearMap) (m⁻¹ • v) := by
    ext y
    simp [LinearMap.transvection, smul_smul]
    rw [mul_comm m, mul_assoc, inv_mul_cancel₀ hm, mul_one]
  rw [this, LinearMap.det_smul, LinearMap.transvection.det]
  simp [div_eq_inv_mul]

/-- Moving along a direction. -/
lemma jac_shift {p : E → ℝ} {x : E} (hp : DifferentiableAt ℝ p x) (e : E) :
    jac (fun y => y + p y • e) x = 1 + fderiv ℝ p x e := by
  have h : fderiv ℝ (fun y => y + p y • e) x
      = (1:ℝ) • ContinuousLinearMap.id ℝ E + (fderiv ℝ p x).smulRight e := by
    have := (hasFDerivAt_id x).add (hp.hasFDerivAt.smul_const e)
    rw [one_smul]; exact this.fderiv
  rw [jac_smul_rank h one_ne_zero]; simp

/-- Radial maps. -/
lemma jac_radial {p : E → ℝ} {x : E} (hp : DifferentiableAt ℝ p x) (h0 : p x ≠ 0) :
    jac (fun y => p y • y) x
      = p x ^ (Module.finrank ℝ E) * (1 + fderiv ℝ p x x / p x) := by
  have h : fderiv ℝ (fun y => p y • y) x
      = p x • ContinuousLinearMap.id ℝ E + (fderiv ℝ p x).smulRight x := by
    have := hp.hasFDerivAt.smul (hasFDerivAt_id x)
    exact this.fderiv
  exact jac_smul_rank h h0

/-- A smooth bijection with invertible derivative has a smooth inverse. -/
lemma smooth_inverse {f g : E → E} (hf : ContDiff ℝ ∞ f) (hd : ∀ x, jac f x ≠ 0)
    (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) : ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro y
  let A : E ≃L[ℝ] E := (fderiv ℝ f (g y)).toContinuousLinearEquivOfDetNeZero (hd _)
  have hA : HasFDerivAt f (A : E →L[ℝ] E) (g y) := by
    have e : (A : E →L[ℝ] E) = fderiv ℝ f (g y) :=
      ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
    rw [e]; exact (hf.differentiable (by simp) _).hasFDerivAt
  have h1 := hf.contDiffAt.to_localInverse (a := g y) hA (by simp)
  rw [fg] at h1
  refine h1.congr_of_eventuallyEq ?_
  have hs : HasStrictFDerivAt f (A : E →L[ℝ] E) (g y) :=
    hf.contDiffAt.hasStrictFDerivAt' hA (by simp)
  have h2 := hs.eventually_right_inverse
  rw [fg] at h2
  filter_upwards [h2] with z hz
  have : f (hf.contDiffAt.localInverse hA (by simp) z) = z := hz
  rw [← gf (hf.contDiffAt.localInverse hA (by simp) z), this]

/-- Diffeomorphisms equal to the identity outside a compact subset of `U`. -/
structure Dif (U : Set E) (f g : E → E) : Prop where
  sf : ContDiff ℝ ∞ f
  sg : ContDiff ℝ ∞ g
  gf : ∀ x, g (f x) = x
  fg : ∀ x, f (g x) = x
  pos : ∀ x, 0 < jac f x
  sup : ∃ K, IsCompact K ∧ K ⊆ U ∧ ∀ x ∉ K, f x = x

namespace Dif
variable {U V : Set E} {f g f' g' : E → E}

lemma mono (h : Dif U f g) (hUV : U ⊆ V) : Dif V f g :=
  ⟨h.sf, h.sg, h.gf, h.fg, h.pos, let ⟨K, a, b, c⟩ := h.sup; ⟨K, a, b.trans hUV, c⟩⟩

lemma jac_mul (h : Dif U f g) (x : E) : jac f (g x) * jac g x = 1 := by
  rw [← jac_comp (h.sf.differentiable (by simp) _) (h.sg.differentiable (by simp) _),
    jac_congr (f := f ∘ g) (g := fun y => y) (Eventually.of_forall h.fg), jac_id]

lemma posg (h : Dif U f g) (x : E) : 0 < jac g x := by
  have := h.jac_mul x
  have h2 := h.pos (g x)
  by_contra hc
  nlinarith [mul_nonneg h2.le (neg_nonneg.2 (not_lt.1 hc))]

lemma jac_mul' (h : Dif U f g) (x : E) : jac g (f x) * jac f x = 1 := by
  have := h.jac_mul (f x); rw [h.gf] at this; rw [mul_comm]; exact this

lemma symm (h : Dif U f g) : Dif U g f := by
  refine ⟨h.sg, h.sf, h.fg, h.gf, h.posg, ?_⟩
  obtain ⟨K, a, b, c⟩ := h.sup
  refine ⟨K, a, b, fun x hx => ?_⟩
  have := h.gf x; rwa [c x hx] at this

lemma refl (U : Set E) : Dif U (fun x : E => x) (fun x => x) :=
  ⟨contDiff_id, contDiff_id, fun _ => rfl, fun _ => rfl, fun x => by rw [jac_id]; exact one_pos,
    ∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩

lemma comp (h : Dif U f g) (h' : Dif U f' g') : Dif U (f ∘ f') (g' ∘ g) := by
  refine ⟨h.sf.comp h'.sf, h'.sg.comp h.sg, fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · simp [h.gf, h'.gf]
  · simp [h.fg, h'.fg]
  · rw [jac_comp (h.sf.differentiable (by simp) _) (h'.sf.differentiable (by simp) _)]
    exact mul_pos (h.pos _) (h'.pos _)
  · obtain ⟨K, a, b, c⟩ := h.sup
    obtain ⟨K', a', b', c'⟩ := h'.sup
    refine ⟨K ∪ K', a.union a', union_subset b b', fun x hx => ?_⟩
    simp only [mem_union, not_or] at hx
    simp [c' x hx.2, c x hx.1]

lemma iterate (h : Dif U f g) (k : ℕ) : Dif U (f^[k]) (g^[k]) := by
  induction k with
  | zero => exact refl U
  | succ k ih =>
    rw [Function.iterate_succ, Function.iterate_succ']
    exact ih.comp h

lemma eq_off (h : Dif U f g) {x : E} (hx : x ∉ U) : f x = x := by
  obtain ⟨K, _, b, c⟩ := h.sup; exact c x fun hk => hx (b hk)

lemma mem_iff (h : Dif U f g) (x : E) : f x ∈ U ↔ x ∈ U := by
  constructor
  · intro hx; by_contra hc; rw [h.eq_off hc] at hx; exact hc hx
  · intro hx; by_contra hc
    have := h.symm.eq_off hc
    rw [h.gf] at this; rw [← this] at hc; exact hc hx

end Dif

/-- Density transported by a diffeomorphism with inverse `g`. -/
noncomputable def push (G : E → ℝ) (g : E → E) (y : E) : ℝ := G (g y) * jac g y

lemma smooth_jac {f : E → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (jac f) := by
  have h1 : ContDiff ℝ ∞ (fun x => fderiv ℝ f x) := hf.fderiv_right (by simp)
  have h2 : jac f = fun x => LinearMap.det
      (fderiv ℝ f x).toLinearMap := rfl
  let b := stdOrthonormalBasis ℝ E
  have h3 : jac f = fun x => Matrix.det (Matrix.of fun i j => inner ℝ (b i) (fderiv ℝ f x (b j))) := by
    funext x
    rw [h2]; simp only
    rw [← LinearMap.det_toMatrix b.toBasis]
    congr 1
    ext i j
    simp [LinearMap.toMatrix_apply, b.repr_apply_apply]
  rw [h3]
  simp only [Matrix.det_apply]
  refine ContDiff.sum fun s _ => ContDiff.const_smul _ (contDiff_prod fun i _ => ?_)
  simp only [Matrix.of_apply]
  exact contDiff_const.inner ℝ (h1.clm_apply contDiff_const)

lemma push_smooth {U : Set E} {G : E → ℝ} {f g : E → E} (h : Dif U f g) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (push G g) := (hG.comp h.sg).mul (smooth_jac h.sg)

lemma push_pull {U : Set E} {G : E → ℝ} {f g : E → E} (h : Dif U f g) (x : E) :
    push G g (f x) * jac f x = G x := by
  unfold push; rw [h.gf, mul_assoc, h.jac_mul', mul_one]

lemma push_eq_off {U : Set E} {G : E → ℝ} {f g : E → E} (h : Dif U f g) {x : E} (hx : x ∉ U) :
    push G g x = G x := by
  obtain ⟨K, a, b, c⟩ := h.symm.sup
  have h1 : g =ᶠ[𝓝 x] fun y => y := by
    filter_upwards [a.isClosed.isOpen_compl.mem_nhds (fun hk => hx (b hk))] with y hy
    exact c y hy
  unfold push; rw [jac_congr h1, jac_id, h1.eq_of_nhds, mul_one]

lemma integral_push [MeasurableSpace E] [BorelSpace E] {U : Set E} {f g : E → E} (h : Dif U f g)
    (F : E → ℝ) {S : Set E} (hS : MeasurableSet S) :
    ∫ y in S, F (g y) * jac g y = ∫ x in f ⁻¹' S, F x := by
  have hi : g '' S = f ⁻¹' S := by
    ext x; constructor
    · rintro ⟨y, hy, rfl⟩; simpa [h.fg] using hy
    · intro hx; exact ⟨f x, hx, h.gf x⟩
  rw [← hi, integral_image_eq_integral_abs_det_fderiv_smul volume hS
    (fun x _ => (h.sg.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
    (fun a _ b _ hab => by rw [← h.fg a, ← h.fg b, hab])]
  refine setIntegral_congr_fun hS fun y _ => ?_
  have : |(fderiv ℝ g y).det| = jac g y := abs_of_pos (h.posg y)
  simp only [this, smul_eq_mul, mul_comm]

lemma small_family {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {P : ℝ → E → E}
    (hP : ContDiff ℝ ∞ (fun p : ℝ × E => P p.1 p.2)) (h0 : ∀ y, P 0 y = y)
    (hoff : ∀ t, ∀ y ∉ K, P t y = y) : ∀ᶠ t in 𝓝 (0:ℝ), ∃ g, Dif U (P t) g := by
  let D : ℝ × E → E →L[ℝ] E := fun p =>
    (fderiv ℝ (fun p : ℝ × E => P p.1 p.2) p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  have hD : ∀ t y, HasFDerivAt (P t) (D (t, y)) y := fun t y =>
    ((hP.differentiable (by simp) (t, y)).hasFDerivAt).comp y (hasFDerivAt_prodMk_right t y)
  have cD : Continuous D := (hP.continuous_fderiv (by simp)).clm_comp continuous_const
  have D0 : ∀ y, D (0, y) = ContinuousLinearMap.id ℝ E := fun y => by
    have h1 : P 0 = id := funext h0
    have := hD 0 y; rw [h1] at this; exact this.unique (hasFDerivAt_id y)
  have ev : ∀ᶠ t in 𝓝 (0:ℝ), ∀ y ∈ K,
      ‖D (t, y) - ContinuousLinearMap.id ℝ E‖ < 1/2 ∧ 0 < (D (t, y)).det := by
    refine hK.eventually_forall_of_forall_eventually fun y _ => ?_
    have c1 : Continuous fun p : ℝ × E => ‖D p - ContinuousLinearMap.id ℝ E‖ :=
      (cD.sub continuous_const).norm
    have c2 : Continuous fun p : ℝ × E => (D p).det := ContinuousLinearMap.continuous_det.comp cD
    refine (c1.continuousAt.eventually_lt continuousAt_const ?_).and
      (continuousAt_const.eventually_lt c2.continuousAt ?_)
    · rw [D0]; norm_num
    · rw [D0]; simp [ContinuousLinearMap.det]
  filter_upwards [ev] with t ht
  have all : ∀ y, ‖D (t, y) - ContinuousLinearMap.id ℝ E‖ ≤ 1/2 ∧ 0 < (D (t, y)).det := by
    intro y
    by_cases hy : y ∈ K
    · exact ⟨(ht y hy).1.le, (ht y hy).2⟩
    · have h1 : P t =ᶠ[𝓝 y] id := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hy] with z hz
        exact hoff t z hz
      have : D (t, y) = ContinuousLinearMap.id ℝ E :=
        (hD t y).unique ((hasFDerivAt_id y).congr_of_eventuallyEq h1)
      rw [this]; simp [ContinuousLinearMap.det]
  have st : ContDiff ℝ ∞ (P t) := hP.comp (contDiff_const.prodMk contDiff_id)
  have jj : ∀ y, jac (P t) y = (D (t, y)).det := fun y => by unfold jac; rw [(hD t y).fderiv]
  have lip : LipschitzWith (1/2) (fun y => P t y - y) := by
    refine lipschitzWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      ((st.differentiable (by simp)).sub differentiable_id) fun y => ?_
    have : fderiv ℝ (fun y => P t y - y) y = D (t, y) - ContinuousLinearMap.id ℝ E :=
      ((hD t y).sub (hasFDerivAt_id y)).fderiv
    rw [this, ← NNReal.coe_le_coe]; simpa using (all y).1
  have app : ApproximatesLinearOn (P t) (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) univ (1/2) := by
    intro x _ y _
    have := lip.norm_sub_le x y
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    have e : P t x - P t y - (x - y) = P t x - x - (P t y - y) := by abel
    rw [e]; exact this
  have hc : Subsingleton E ∨ (1/2 : NNReal) <
      ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial E with h | h
    · exact Or.inl h
    · right
      have : ‖((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E)‖₊ = 1 := by
        rw [← NNReal.coe_inj]; simp
      rw [this, inv_one, ← NNReal.coe_lt_coe]; norm_num
  let e := app.toHomeomorph (P t) hc
  have he : ∀ y, e y = P t y := fun y => rfl
  have i1 : ∀ x, e.symm (P t x) = x := fun x => e.symm_apply_apply x
  have i2 : ∀ x, P t (e.symm x) = x := fun x => e.apply_symm_apply x
  exact ⟨e.symm, st, smooth_inverse st (fun x => by rw [jj]; exact (all x).2.ne') i1 i2, i1, i2,
    fun x => by rw [jj]; exact (all x).2, K, hK, hKU, hoff t⟩

end JS

end PartA1

section PartB1

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff

lemma smooth_inverse' {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {g : F → E}
    (hf : ContDiff ℝ ∞ f) (hd : ∀ x, ∃ A : E ≃L[ℝ] F, HasFDerivAt f (A : E →L[ℝ] F) x)
    (gf : ∀ x, g (f x) = x) (fg : ∀ x, f (g x) = x) : ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro y
  obtain ⟨A, hA⟩ := hd (g y)
  have h1 := hf.contDiffAt.to_localInverse (a := g y) hA (by simp)
  rw [fg] at h1
  refine h1.congr_of_eventuallyEq ?_
  have hs : HasStrictFDerivAt f (A : E →L[ℝ] F) (g y) :=
    hf.contDiffAt.hasStrictFDerivAt' hA (by simp)
  have h2 := hs.eventually_right_inverse
  rw [fg] at h2
  filter_upwards [h2] with z hz
  have : f (hf.contDiffAt.localInverse hA (by simp) z) = z := hz
  rw [← gf (hf.contDiffAt.localInverse hA (by simp) z), this]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Mass along a segment in direction `e`. -/
noncomputable def lineI (b : E → ℝ) (e : E) (x : E) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, b (x + s • e)

lemma lineI_cont {b : E → ℝ} (hb : Continuous b) (e x : E) : Continuous fun s : ℝ => b (x + s • e) := by
  fun_prop

lemma lineI_deriv {b : E → ℝ} (hb : Continuous b) (e x : E) (t : ℝ) :
    HasDerivAt (lineI b e x) (b (x + t • e)) t :=
  (lineI_cont hb e x).integral_hasStrictDerivAt 0 t |>.hasDerivAt

lemma lineI_zero (b : E → ℝ) (e x : E) : lineI b e x 0 = 0 := by simp [lineI]

lemma lineI_add {b : E → ℝ} (hb : Continuous b) (e x : E) (s r : ℝ) :
    lineI b e (x + s • e) r = lineI b e x (s + r) - lineI b e x s := by
  unfold lineI
  have h1 : ∀ u : ℝ, b (x + s • e + u • e) = (fun v => b (x + v • e)) (s + u) := fun u => by
    simp only [add_smul, add_assoc]
  simp_rw [h1]
  rw [intervalIntegral.integral_comp_add_left (fun v => b (x + v • e)) s, add_zero,
    intervalIntegral.integral_interval_sub_left]
  · exact (lineI_cont hb e x).intervalIntegrable _ _
  · exact (lineI_cont hb e x).intervalIntegrable _ _

lemma lineI_smooth {b : E → ℝ} (hb : ContDiff ℝ ∞ b) (e : E) :
    ContDiff ℝ ∞ (fun p : E × ℝ => lineI b e p.1 p.2) := by
  have h1 : (fun p : E × ℝ => lineI b e p.1 p.2)
      = fun p => p.2 * ∫ s in Icc (0:ℝ) 1, b (p.1 + (s * p.2) • e) := by
    funext p
    unfold lineI
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
      (f := fun s => b (p.1 + s • e)) p.2
    simp only [zero_mul, one_mul] at this
    rw [← this]
  rw [h1]
  refine contDiff_snd.mul ?_
  exact OMA.R_mo_115427_R2.param_smooth (A := fun q : (E × ℝ) × ℝ => b (q.1.1 + (q.2 * q.1.2) • e))
    isCompact_Icc (by fun_prop)

lemma lineI_ftc {a b z : E → ℝ} (ha : Continuous a) (hb : Continuous b) (hz : ContDiff ℝ ∞ z) {e : E}
    (h : ∀ x, b x = a x + fderiv ℝ z x e) (x : E) (t : ℝ) :
    lineI b e x t = lineI a e x t + z (x + t • e) - z x := by
  have hd : ∀ s, HasDerivAt (fun s : ℝ => z (x + s • e)) (fderiv ℝ z (x + s • e) e) s := fun s => by
    have h1 := (hz.differentiable (by simp) (x + s • e)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => x + s • e) e s := by
      simpa using ((hasDerivAt_id s).smul_const e).const_add x
    exact h1.comp_hasDerivAt s h2
  have key : ∀ s, HasDerivAt (fun s => lineI b e x s - lineI a e x s - z (x + s • e)) 0 s := fun s => by
    have := ((lineI_deriv hb e x s).sub (lineI_deriv ha e x s)).sub (hd s)
    rw [h] at this
    have e2 : a (x + s • e) + fderiv ℝ z (x + s • e) e - a (x + s • e) - fderiv ℝ z (x + s • e) e = 0 := by ring
    rw [e2] at this; exact this
  have := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt) (fun s => (key s).deriv) t 0
  simp only [lineI_zero, zero_smul, add_zero] at this
  linarith

lemma lineI_strictMono {b : E → ℝ} (hb : Continuous b) (h0 : ∀ x, 0 < b x) (e x : E) :
    StrictMono (lineI b e x) :=
  strictMono_of_deriv_pos fun t => by rw [(lineI_deriv hb e x t).deriv]; exact h0 _

lemma lineI_surj {b : E → ℝ} (hb : Continuous b) {d : ℝ} (hd : 0 < d) (h0 : ∀ x, d ≤ b x) (e x : E) :
    Function.Surjective (lineI b e x) := by
  have mono : Monotone fun t => lineI b e x t - d * t := by
    refine monotone_of_deriv_nonneg
      (fun t => ((lineI_deriv hb e x t).sub ((hasDerivAt_id t).const_mul d)).differentiableAt) fun t => ?_
    have := ((lineI_deriv hb e x t).sub ((hasDerivAt_id t).const_mul d)).deriv
    have h2 : deriv (fun t => lineI b e x t - d * t) t = b (x + t • e) - d * 1 := this
    rw [h2]; linarith [h0 (x + t • e)]
  have c : Continuous (lineI b e x) :=
    continuous_iff_continuousAt.2 fun t => (lineI_deriv hb e x t).continuousAt
  refine c.surjective ?_ ?_
  · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hd)
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := mono ht; simp only [lineI_zero, mul_zero, sub_zero] at this
    simp only [id]; linarith
  · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hd)
    filter_upwards [eventually_le_atBot 0] with t ht
    have := mono ht; simp only [lineI_zero, mul_zero, sub_zero] at this
    simp only [id]; linarith

lemma exists_phi {b z : E → ℝ} (hb : ContDiff ℝ ∞ b) {d : ℝ} (hd : 0 < d) (h0 : ∀ x, d ≤ b x)
    (hz : ContDiff ℝ ∞ z) (e : E) :
    ∃ p : E → ℝ, ContDiff ℝ ∞ p ∧ ∀ x, lineI b e x (p x) = - z x := by
  choose T hT using fun x => lineI_surj hb.continuous hd h0 e x
  let f : E × ℝ → E × ℝ := fun p => (p.1, lineI b e p.1 p.2)
  let g : E × ℝ → E × ℝ := fun p => (p.1, T p.1 p.2)
  have hf : ContDiff ℝ ∞ f := contDiff_fst.prodMk (lineI_smooth hb e)
  have hp : ∀ x, 0 < b x := fun x => hd.trans_le (h0 x)
  have hg : ContDiff ℝ ∞ g := by
    refine smooth_inverse' hf (fun q => ?_) (fun q => ?_) (fun q => ?_)
    · let L := fderiv ℝ (fun p : E × ℝ => lineI b e p.1 p.2) q
      have hL : HasFDerivAt (fun p : E × ℝ => lineI b e p.1 p.2) L q :=
        ((lineI_smooth hb e).differentiable (by simp) q).hasFDerivAt
      have hL1 : L (0, 1) = b (q.1 + q.2 • e) := by
        have h1 := hL.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
        exact h1.unique (lineI_deriv hb.continuous e q.1 q.2)
      have hL2 : ∀ v : E, ∀ r : ℝ, L (v, r) = L (v, 0) + r * b (q.1 + q.2 • e) := fun v r => by
        have : ((v, r) : E × ℝ) = (v, 0) + r • (0, 1) := by simp
        rw [this, map_add, map_smul, hL1]; rfl
      have hq := (hp (q.1 + q.2 • e)).ne'
      let A1 : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod L
      let A2 : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod
        ((b (q.1 + q.2 • e))⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ -
          L.comp ((ContinuousLinearMap.inl ℝ E ℝ).comp (ContinuousLinearMap.fst ℝ E ℝ))))
      refine ⟨ContinuousLinearEquiv.equivOfInverse A1 A2 (fun v => ?_) (fun v => ?_), ?_⟩
      · obtain ⟨v, r⟩ := v
        ext
        · simp [A1, A2]
        · simp [A1, A2, hL2 v r]; field_simp
      · obtain ⟨v, r⟩ := v
        ext
        · simp [A1, A2]
        · simp [A1, A2, hL2 v (_ * _)]; field_simp; ring
      · exact hasFDerivAt_fst.prodMk hL
    · refine Prod.ext rfl ?_
      exact (lineI_strictMono hb.continuous hp e q.1).injective (hT _ _)
    · exact Prod.ext rfl (hT _ _)
  refine ⟨fun x => T x (- z x), ?_, fun x => hT _ _⟩
  exact contDiff_snd.comp (hg.comp (contDiff_id.prodMk hz.neg))

/-- One step: move mass along a direction. -/
lemma one_step {a b z : E → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hz : ContDiff ℝ ∞ z)
    {d : ℝ} (hd : 0 < d) (a0 : ∀ x, d ≤ a x) (b0 : ∀ x, d ≤ b x) {e : E}
    (h : ∀ x, b x = a x + fderiv ℝ z x e) {U : Set E} (cz : HasCompactSupport z) (sz : tsupport z ⊆ U) :
    ∃ f g, Dif U f g ∧ ∀ x, a x = b (f x) * jac f x := by
  have h' : ∀ x, a x = b x + fderiv ℝ (fun y => - z y) x e := fun x => by
    rw [fderiv_fun_neg, h x]; simp
  obtain ⟨p, sp, hp⟩ := exists_phi hb hd b0 hz e
  obtain ⟨q, sq, hq⟩ := exists_phi ha hd a0 hz.neg e
  have ap : ∀ x, 0 < a x := fun x => hd.trans_le (a0 x)
  have bp : ∀ x, 0 < b x := fun x => hd.trans_le (b0 x)
  have gen : ∀ {a b z p q : E → ℝ}, ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ z →
      (∀ x, 0 < a x) → (∀ x, b x = a x + fderiv ℝ z x e) → (∀ x, lineI b e x (p x) = - z x) →
      (∀ x, lineI a e x (q x) = z x) → ∀ x, x + p x • e + q (x + p x • e) • e = x := by
    intro a b z p q ha hb hz ap h hp hq x
    have h1 := lineI_ftc ha.continuous hb.continuous hz h x (p x)
    rw [hp] at h1
    have h2 := lineI_add ha.continuous e x (p x) (- p x)
    rw [add_neg_cancel, lineI_zero] at h2
    have h3 : q (x + p x • e) = - p x := by
      apply (lineI_strictMono ha.continuous ap e (x + p x • e)).injective
      rw [hq, h2]; linarith
    rw [h3]; simp
  have eq : ∀ x, a x = b (x + p x • e) * jac (fun y => y + p y • e) x := by
    intro x
    have dp := sp.differentiable (by simp) x
    rw [jac_shift dp]
    have h1 : ∀ s : ℝ, lineI b e x (s + p (x + s • e)) = lineI a e x s - z x := fun s => by
      have h2 := lineI_add hb.continuous e x s (p (x + s • e))
      rw [hp] at h2
      have h3 := lineI_ftc ha.continuous hb.continuous hz h x s
      linarith
    have l1 : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).smul_const e).const_add x
    have l2 : HasDerivAt (fun s : ℝ => s + p (x + s • e)) (1 + fderiv ℝ p x e) 0 := by
      have dp' : HasFDerivAt p (fderiv ℝ p x) (x + (0:ℝ) • e) := by simpa using dp.hasFDerivAt
      exact (hasDerivAt_id (0:ℝ)).add (dp'.comp_hasDerivAt 0 l1)
    have l3 := (lineI_deriv hb.continuous e x (0 + p (x + (0:ℝ) • e))).comp (0:ℝ) l2
    have l4 := ((lineI_deriv ha.continuous e x 0).sub_const (z x))
    have l5 : (lineI b e x ∘ fun s : ℝ => s + p (x + s • e)) = fun s => lineI a e x s - z x := funext h1
    rw [l5] at l3
    have := l4.unique l3
    simpa using this
  refine ⟨fun x => x + p x • e, fun x => x + q x • e,
    ⟨contDiff_id.add (sp.smul contDiff_const), contDiff_id.add (sq.smul contDiff_const), ?_, ?_, ?_, ?_⟩, eq⟩
  · exact gen ha hb hz ap h hp (fun x => by rw [hq]; simp)
  · exact gen hb ha hz.neg bp h' hq (fun x => hp x)
  · intro x
    have h1 := eq x
    have h2 := ap x
    rw [h1] at h2
    exact (pos_iff_pos_of_mul_pos h2).1 (bp _)
  · refine ⟨tsupport z, cz, sz, fun x hx => ?_⟩
    have h1 := hp x
    rw [image_eq_zero_of_notMem_tsupport hx, neg_zero, ← lineI_zero b e x] at h1
    rw [(lineI_strictMono hb.continuous bp e x).injective h1]; simp

end JS

end PartB1

section PartB2

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

/-- `a` is the pull back of `b` by a diffeomorphism supported in `U`. -/
def Rel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (a b : E → ℝ) : Prop :=
  ∃ f g, Dif U f g ∧ ∀ x, a x = b (f x) * jac f x

lemma Rel.refl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : Set E) (a : E → ℝ) : Rel U a a := ⟨_, _, Dif.refl U, fun x => by rw [jac_id, mul_one]⟩

lemma Rel.trans {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} {a b c : E → ℝ} (h : Rel U a b) (h' : Rel U b c) : Rel U a c := by
  obtain ⟨f, g, d, e⟩ := h
  obtain ⟨f', g', d', e'⟩ := h'
  refine ⟨f' ∘ f, g ∘ g', d'.comp d, fun x => ?_⟩
  rw [e, e', jac_comp (d'.sf.differentiable (by simp) _) (d.sf.differentiable (by simp) _)]
  simp only [Function.comp]; ring

variable {n : ℕ}

lemma moser_div {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {d : ℝ} (hd : 0 < d)
    (a0 : ∀ x, d ≤ a x) (b0 : ∀ x, d ≤ b x) {U : Set (Space n)} {g : Fin n → Space n → ℝ}
    (hg : ∀ i, ContDiff ℝ ∞ (g i) ∧ HasCompactSupport (g i) ∧ tsupport (g i) ⊆ U)
    (h : ∀ x, ∑ i, fderiv ℝ (g i) x (EuclideanSpace.single i 1) = b x - a x) : Rel U a b := by
  let e : Fin n → Space n := fun i => EuclideanSpace.single i 1
  have sd : ∀ i, ContDiff ℝ ∞ fun x => fderiv ℝ (g i) x (e i) := fun i =>
    ((hg i).1.fderiv_right (by simp)).clm_apply contDiff_const
  have bd : ∀ i, ∃ C, ∀ x, ‖fderiv ℝ (g i) x (e i)‖ ≤ C := fun i => by
    have c1 : HasCompactSupport fun x => fderiv ℝ (g i) x (e i) := (hg i).2.1.fderiv_apply ℝ (e i)
    exact c1.exists_bound_of_continuous (sd i).continuous
  choose C hC using bd
  let M := ∑ i, |C i|
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => abs_nonneg _
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * M / d)
  have N0 : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hNM : M / N ≤ d / 2 := by
    rw [div_lt_iff₀ hd] at hN
    rw [div_le_iff₀ N0]; linarith
  let c : ℕ → ℕ → Space n → ℝ := fun k j x => a x + (k / N : ℝ) * (b x - a x) +
    (1 / N : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j), fderiv ℝ (g i) x (e i)
  have sc : ∀ k j, ContDiff ℝ ∞ (c k j) := fun k j =>
    (ha.add (contDiff_const.mul (hb.sub ha))).add
      (contDiff_const.mul (ContDiff.sum fun i _ => sd i))
  have lc : ∀ k ≤ N, ∀ j x, d / 2 ≤ c k j x := by
    intro k hk j x
    have h1 : |∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j), fderiv ℝ (g i) x (e i)| ≤ M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun i _ _ => abs_nonneg _)).trans ?_
      exact Finset.sum_le_sum fun i _ => (hC i x).trans (le_abs_self _)
    have h2 : -(d/2) ≤ (1 / N : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j),
        fderiv ℝ (g i) x (e i) := by
      have h3 := (abs_le.1 h1).1
      have h4 : (1 / N : ℝ) * (-M) ≤ (1 / N : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j),
        fderiv ℝ (g i) x (e i) := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h5 : (1 / N : ℝ) * (-M) = - (M / N) := by ring
      linarith
    have t0 : (0:ℝ) ≤ k / N := by positivity
    have t1 : (k / N : ℝ) ≤ 1 := by rw [div_le_one N0]; exact_mod_cast hk
    have h6 : d ≤ a x + (k / N : ℝ) * (b x - a x) := by nlinarith [a0 x, b0 x]
    simp only [c]; linarith
  have step : ∀ k ≤ N, ∀ j < n, Rel U (c k j) (c k (j+1)) := by
    intro k hk j hj
    let i : Fin n := ⟨j, hj⟩
    have hz : ContDiff ℝ ∞ fun x => (1 / N : ℝ) * g i x := contDiff_const.mul (hg i).1
    refine one_step (sc k j) (sc k (j+1)) hz (half_pos hd) (lc k hk j) (lc k hk (j+1)) (e := e i)
      (fun x => ?_) (hg i).2.1.mul_left ?_
    · have h1 : Finset.univ.filter (fun i : Fin n => (i:ℕ) < j + 1)
          = insert i (Finset.univ.filter (fun i : Fin n => (i:ℕ) < j)) := by
        ext l; simp [i, Fin.ext_iff]; omega
      have h2 : i ∉ Finset.univ.filter (fun i : Fin n => (i:ℕ) < j) := by simp [i]
      simp only [c]
      rw [h1, Finset.sum_insert h2, fderiv_const_mul ((hg i).1.differentiable (by simp) x)]
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]; ring
    · exact (closure_mono (Function.support_mul_subset_right _ _)).trans (hg i).2.2
  have row : ∀ k ≤ N, ∀ j ≤ n, Rel U (c k 0) (c k j) := by
    intro k hk j
    induction j with
    | zero => intro _; exact Rel.refl _ _
    | succ j ih => intro hj; exact (ih (by omega)).trans (step k hk j (by omega))
  have next : ∀ k, c k n = c (k+1) 0 := by
    intro k; funext x
    have h1 : Finset.univ.filter (fun i : Fin n => (i:ℕ) < n) = Finset.univ := by
      ext l; simp
    simp only [c, h1, e, h]
    simp; ring
  have all : ∀ k ≤ N, Rel U (c 0 0) (c k 0) := by
    intro k
    induction k with
    | zero => intro _; exact Rel.refl _ _
    | succ k ih =>
      intro hk; have := row k (by omega) n le_rfl
      rw [next] at this; exact (ih (by omega)).trans this
  have e0 : c 0 0 = a := by funext x; simp [c]
  have e1 : c N 0 = b := by funext x; simp [c, N0.ne']
  have := all N le_rfl
  rwa [e0, e1] at this

/-- Two positive densities with the same mass, equal off a compact subset of a connected open set. -/
lemma moser {a b : Space n → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {d : ℝ} (hd : 0 < d)
    (a0 : ∀ x, d ≤ a x) (b0 : ∀ x, d ≤ b x) {U : Set (Space n)} (hU : IsOpen U) (cU : IsConnected U)
    {K : Set (Space n)} (hK : IsCompact K) (hKU : K ⊆ U) (off : ∀ x ∉ K, b x = a x)
    (hi : ∫ x in U, (b x - a x) = 0) : Rel U a b := by
  have ts : tsupport (fun x => b x - a x) ⊆ K :=
    closure_minimal (fun x hx => by by_contra hc; exact hx (by simp [off x hc])) hK.isClosed
  obtain ⟨g, h1, h2⟩ := OMA.R_mo_115427_R2.divergence_representation hU cU (fun x => b x - a x)
    (hb.sub ha) (HasCompactSupport.of_support_subset_isCompact hK
      (subset_tsupport _ |>.trans ts)) (ts.trans hKU) hi
  exact moser_div ha hb hd a0 b0 h1 h2

end JS

end PartB2

section PartC1

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

variable {n : ℕ}

/-- Inversion in the unit sphere. -/
noncomputable def iv (y : Space n) : Space n := (‖y‖ ^ 2)⁻¹ • y

/-- Its Jacobian. -/
noncomputable def J (y : Space n) : ℝ := - ((‖y‖ ^ 2)⁻¹) ^ n

lemma iv_eq (y : Space n) : EuclideanGeometry.inversion 0 1 y = iv y := by
  simp [EuclideanGeometry.inversion, iv]

lemma nsq {y : Space n} (hy : y ≠ 0) : ‖y‖ ^ 2 ≠ 0 := by simpa using hy

lemma norm_iv {y : Space n} : ‖iv y‖ = ‖y‖⁻¹ := by
  by_cases hy : y = 0
  · simp [hy, iv]
  have : ‖y‖ ≠ 0 := by simpa using hy
  unfold iv; rw [norm_smul, norm_inv, norm_pow, norm_norm]; field_simp

lemma iv_ne {y : Space n} (hy : y ≠ 0) : iv y ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_iv]; simpa using hy

lemma iv_iv (y : Space n) : iv (iv y) = y := by
  by_cases hy : y = 0
  · simp [hy, iv]
  have h := norm_iv (y := y)
  conv_lhs => unfold iv
  have h2 : (‖y‖) ≠ 0 := by simpa using hy
  rw [show (‖y‖ ^ 2)⁻¹ • y = iv y from rfl, h]
  unfold iv; rw [smul_smul]; field_simp; simp

lemma sm_nsq : ContDiff ℝ ∞ (fun y : Space n => ‖y‖ ^ 2) := contDiff_norm_sq ℝ

lemma sm_nsqi {y : Space n} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (fun y : Space n => (‖y‖ ^ 2)⁻¹) y :=
  sm_nsq.contDiffAt.inv (nsq hy)

lemma sm_iv {y : Space n} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (iv (n := n)) y :=
  (sm_nsqi hy).smul contDiffAt_id

lemma sm_J {y : Space n} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (J (n := n)) y := ((sm_nsqi hy).pow n).neg

lemma J_neg {y : Space n} (hy : y ≠ 0) : J y < 0 := by
  have := norm_pos_iff.2 hy
  unfold J; have : 0 < ((‖y‖ ^ 2)⁻¹) ^ n := by positivity
  linarith

lemma J_mul {y : Space n} (hy : y ≠ 0) : J (iv y) * J y = 1 := by
  have h2 : (‖y‖) ≠ 0 := by simpa using hy
  unfold J; rw [norm_iv, neg_mul_neg, ← mul_pow]; field_simp; simp

lemma jac_iv {y : Space n} (hy : y ≠ 0) : jac iv y = J y := by
  have h2 : (‖y‖) ≠ 0 := by simpa using hy
  have h3 := (sm_nsqi hy).differentiableAt (by simp)
  have h1 := jac_radial h3 (inv_ne_zero (nsq hy))
  have h4 : fderiv ℝ (fun y : Space n => (‖y‖ ^ 2)⁻¹) y y = -2 * (‖y‖ ^ 2)⁻¹ := by
    have := ((hasDerivAt_inv (nsq hy)).comp_hasFDerivAt y (hasStrictFDerivAt_norm_sq y).hasFDerivAt).fderiv
    have e : (fun y : Space n => (‖y‖ ^ 2)⁻¹) = (fun t : ℝ => t⁻¹) ∘ fun y => ‖y‖ ^ 2 := rfl
    rw [e, this]
    simp; field_simp
  have h5 : jac iv y = jac (fun y : Space n => (‖y‖ ^ 2)⁻¹ • y) y := rfl
  rw [h5, h1, h4, finrank_euclideanSpace_fin]
  unfold J; field_simp; ring

/-- Gluing a smooth value at the origin. -/
lemma glue {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F V : Space n → X} {r : ℝ} (hr : 0 < r)
    (hF : ∀ y ≠ 0, ContDiffAt ℝ ∞ F y) (hV : ∀ y ∈ ball (0 : Space n) r, ContDiffAt ℝ ∞ V y)
    (h : ∀ y ≠ 0, ‖y‖ < r → V y = F y) :
    ∃ V' : Space n → X, ContDiff ℝ ∞ V' ∧ (∀ y ≠ 0, V' y = F y) ∧ ∀ y, ‖y‖ < r → V' y = V y := by
  classical
  have h2 : ∀ y, ‖y‖ < r → (if y = 0 then V 0 else F y) = V y := fun y hy => by
    split_ifs with h0
    · rw [h0]
    · exact (h y h0 hy).symm
  refine ⟨fun y => if y = 0 then V 0 else F y, ?_, fun y hy => by simp [hy], h2⟩
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    refine (hV 0 (mem_ball_self hr)).congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : Space n) hr] with z hz
    exact h2 z (by simpa using hz)
  · refine (hF y hy).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hy] with z hz
    exact if_neg hz

/-- A density on the sphere in the two charts. -/
structure Pair (G H : Space n → ℝ) : Prop where
  sG : ContDiff ℝ ∞ G
  sH : ContDiff ℝ ∞ H
  link : ∀ y ≠ 0, H y = G (iv y) * J y

lemma Pair.symm {G H : Space n → ℝ} (h : Pair G H) : Pair H G :=
  ⟨h.sH, h.sG, fun y hy => by rw [h.link _ (iv_ne hy), iv_iv, mul_assoc, J_mul hy, mul_one]⟩

/-- `G` is the Jacobian of a smooth map on the sphere. -/
def Rz (G : Space n → ℝ) : Prop :=
  ∃ W V : Space n → Space n, ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ V ∧ (∀ y ≠ 0, V y = W (iv y)) ∧
    ∀ x, jac W x = G x

lemma dense_ne (hn : 0 < n) : Dense {y : Space n | y ≠ 0} := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact dense_compl_singleton 0

lemma Rz.swap (hn : 0 < n) {G H : Space n → ℝ} (h : Pair G H) (hr : Rz H) : Rz G := by
  obtain ⟨W, V, sW, sV, l, e⟩ := hr
  refine ⟨V, W, sV, sW, fun y hy => by rw [l _ (iv_ne hy), iv_iv], ?_⟩
  have : jac V = G := by
    refine Continuous.ext_on (dense_ne hn) (continuous_jac sV) h.sG.continuous fun y hy => ?_
    have hy : y ≠ 0 := hy
    have h1 : V =ᶠ[𝓝 y] W ∘ iv := by
      filter_upwards [isOpen_ne.mem_nhds hy] with z hz using l z hz
    rw [jac_congr h1, jac_comp (sW.differentiable (by simp) _) ((sm_iv hy).differentiableAt (by simp)),
      e, jac_iv hy, h.symm.link y hy]
  exact fun x => congrFun this x

lemma iv_out {R : ℝ} (hR : 0 < R) {y : Space n} (hy : y ≠ 0) (h : ‖y‖ < R⁻¹) : iv y ∉ ball (0:Space n) R := by
  rw [mem_ball_zero_iff, norm_iv, not_lt]
  exact ((lt_inv_comm₀ (norm_pos_iff.2 hy) hR).1 h).le

/-- Transport of a density by a diffeomorphism supported in a ball. -/
lemma pull {R : ℝ} (hR : 0 < R) {f g : Space n → Space n} (d : Dif (ball 0 R) f g)
    {G H : Space n → ℝ} (h : Pair G H) :
    ∃ H', Pair (push G g) H' ∧ (∀ z, ‖z‖ < R⁻¹ → H' z = H z) ∧ (Rz (push G g) → Rz G) := by
  have sp := push_smooth d h.sG
  obtain ⟨H', s, a, b⟩ := glue (F := fun y => push G g (iv y) * J y) (V := H) (inv_pos.2 hR)
    (fun y hy => (sp.contDiffAt.comp y (sm_iv hy)).mul (sm_J hy)) (fun y _ => h.sH.contDiffAt)
    (fun y hy hy' => by simp only [push_eq_off d (iv_out hR hy hy'), h.link y hy])
  refine ⟨H', ⟨sp, s, a⟩, b, ?_⟩
  rintro ⟨W, V, sW, sV, l, e⟩
  obtain ⟨V', s', a', -⟩ := glue (F := fun y => W (f (iv y))) (V := V) (inv_pos.2 hR)
    (fun y hy => sW.contDiffAt.comp y (d.sf.contDiffAt.comp y (sm_iv hy))) (fun y _ => sV.contDiffAt)
    (fun y hy hy' => by simp only [d.eq_off (iv_out hR hy hy'), l y hy])
  refine ⟨W ∘ f, V', sW.comp d.sf, s', a', fun x => ?_⟩
  rw [jac_comp (sW.differentiable (by simp) _) (d.sf.differentiable (by simp) _), e, push_pull d]

/-- Mass of a ray. -/
noncomputable def ray (G : Space n → ℝ) (x : Space n) (r : ℝ) : ℝ := ∫ s in (0:ℝ)..r, G (s • x) * s ^ (n - 1)

noncomputable def kap (G : Space n → ℝ) (x : Space n) : ℝ := ∫ s in Icc (0:ℝ) 1, G (s • x) * s ^ (n - 1)

lemma ray_deriv {G : Space n → ℝ} (hG : Continuous G) (x : Space n) (r : ℝ) :
    HasDerivAt (ray G x) (G (r • x) * r ^ (n - 1)) r :=
  (show Continuous fun s : ℝ => G (s • x) * s ^ (n - 1) by fun_prop).integral_hasStrictDerivAt 0 r
    |>.hasDerivAt

lemma ray_kap (hn : 0 < n) (G : Space n → ℝ) (x : Space n) (r : ℝ) : ray G x r = r ^ n * kap G (r • x) := by
  unfold ray kap
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have := intervalIntegral.mul_integral_comp_mul_right (a := 0) (b := 1)
      (f := fun s => G (s • x) * s ^ (n - 1)) r
  simp only [zero_mul, one_mul] at this
  rw [← this, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  congr 1; funext s
  rw [smul_smul, mul_pow]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

lemma kap_smooth {G : Space n → ℝ} (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (kap G) :=
  OMA.R_mo_115427_R2.param_smooth (A := fun q : Space n × ℝ => G (q.2 • q.1) * q.2 ^ (n - 1))
    isCompact_Icc (by fun_prop)

lemma kap_euler (hn : 0 < n) {G : Space n → ℝ} (hG : ContDiff ℝ ∞ G) (x : Space n) :
    n * kap G x + fderiv ℝ (kap G) x x = G x := by
  have h1 := ray_deriv hG.continuous x 1
  have h2 : HasDerivAt (fun r : ℝ => r • x) x 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  have h3 : HasFDerivAt (kap G) (fderiv ℝ (kap G) x) ((1:ℝ) • x) := by
    rw [one_smul]; exact ((kap_smooth hG).differentiable (by simp) x).hasFDerivAt
  have h4 := (hasDerivAt_pow n (1:ℝ)).mul (h3.comp_hasDerivAt 1 h2)
  have h5 : ray G x = (fun r : ℝ => r ^ n) * (kap G ∘ fun r : ℝ => r • x) :=
    funext fun r => ray_kap hn G x r
  rw [h5] at h1
  have := h4.unique h1
  simpa using this

/-- Rays read in the two charts. -/
lemma ray_link {G H : Space n → ℝ} (hn : 0 < n) (h : Pair G H) {x : Space n} (hx : ‖x‖ = 1)
    (h1 : ray G x 1 = ray H x 1) {r : ℝ} (hr : 0 < r) : ray G x r = ray H x r⁻¹ := by
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (fun t => ray G x t - ray H x t⁻¹) 0 t := by
    intro t ht
    have ht : 0 < t := ht
    have h2 := (ray_deriv h.sG.continuous x t).sub
      ((ray_deriv h.sH.continuous x t⁻¹).comp t (hasDerivAt_inv ht.ne'))
    have h3 : t⁻¹ • x ≠ 0 := smul_ne_zero (inv_ne_zero ht.ne') (norm_ne_zero_iff.1 (by rw [hx]; simp))
    have h4 : ‖t⁻¹ • x‖ = t⁻¹ := by rw [norm_smul, hx, mul_one, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
    have h5 : iv (t⁻¹ • x) = t • x := by
      unfold iv; rw [h4, smul_smul]; congr 1; field_simp
    have h6 : J (t⁻¹ • x) = - (t ^ 2) ^ n := by unfold J; rw [h4]; simp
    rw [h.link _ h3, h5, h6] at h2
    have h7 : G (t • x) * t ^ (n - 1) - G (t • x) * -(t ^ 2) ^ n * t⁻¹ ^ (n - 1) * -(t ^ 2)⁻¹ = 0 := by
      generalize G (t • x) = u
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e1 : t ^ m * t⁻¹ ^ m = 1 := by rw [← mul_pow, mul_inv_cancel₀ ht.ne', one_pow]
      have e2 : t ^ 2 * (t ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
      simp only [Nat.add_sub_cancel]
      linear_combination (-u * t ^ m * (t ^ 2 * (t ^ 2)⁻¹)) * e1 - u * t ^ m * e2
    rw [h7] at h2; exact h2
  have h2 := (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (f := fun t => ray G x t - ray H x t⁻¹)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      have h7 := (hd t ht).hasFDerivAt.hasFDerivWithinAt (s := Ioi 0)
      rw [h7.fderivWithin (uniqueDiffOn_Ioi 0 t ht)]; ext; simp) (x := r) (y := 1) hr (mem_Ioi.2 one_pos)
  simp only [inv_one, h1, sub_self] at h2
  linarith

/-- The explicit formula. -/
lemma formula (hn : 0 < n) {G H : Space n → ℝ} (h : Pair G H) (G0 : 0 < G 0) (H0 : 0 < H 0)
    (rG : ∀ x, ‖x‖ = 1 → ∀ r, 0 < r → r ≤ 1 → 0 < ray G x r)
    (rH : ∀ x, ‖x‖ = 1 → ∀ r, 0 < r → r ≤ 1 → 0 < ray H x r)
    (tot : ∀ x, ‖x‖ = 1 → ray G x 1 = ray H x 1) : Rz G := by
  have n0 : (0:ℝ) < n := by exact_mod_cast hn
  have pos : ∀ {G H : Space n → ℝ}, Pair G H → 0 < G 0 →
      (∀ x, ‖x‖ = 1 → ∀ r, 0 < r → r ≤ 1 → 0 < ray G x r) →
      (∀ x, ‖x‖ = 1 → ∀ r, 0 < r → r ≤ 1 → 0 < ray H x r) →
      (∀ x, ‖x‖ = 1 → ray G x 1 = ray H x 1) → ∀ y, 0 < kap G y := by
    intro G H h G0 rG rH tot y
    by_cases hy : y = 0
    · subst hy
      have := kap_euler hn h.sG 0
      simp only [map_zero, add_zero] at this
      rw [← this] at G0; exact (pos_iff_pos_of_mul_pos G0).1 n0
    · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
      have e1 : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']
      have e2 : ‖y‖ • ‖y‖⁻¹ • y = y := by rw [smul_smul, mul_inv_cancel₀ hy'.ne', one_smul]
      have e3 := ray_kap hn G (‖y‖⁻¹ • y) ‖y‖
      rw [e2] at e3
      have : 0 < ray G (‖y‖⁻¹ • y) ‖y‖ := by
        rcases le_total ‖y‖ 1 with h1 | h1
        · exact rG _ e1 _ hy' h1
        · rw [ray_link hn h e1 (tot _ e1) hy']
          exact rH _ e1 _ (inv_pos.2 hy') (inv_le_one_of_one_le₀ h1)
      rw [e3] at this; exact (pos_iff_pos_of_mul_pos this).1 (by positivity)
  have pG := pos h G0 rG rH tot
  have pH := pos h.symm H0 rH rG (fun x hx => (tot x hx).symm)
  have sm : ∀ {G : Space n → ℝ}, ContDiff ℝ ∞ G → (∀ y, 0 < kap G y) →
      ContDiff ℝ ∞ (fun y => (n * kap G y) ^ ((1:ℝ)/n)) := by
    intro G hG hp
    exact (contDiff_const.mul (kap_smooth hG)).rpow_const_of_ne fun y => (mul_pos n0 (hp y)).ne'
  refine ⟨fun y => (n * kap G y) ^ ((1:ℝ)/n) • y, fun y => (n * kap H y) ^ ((1:ℝ)/n) • y,
    (sm h.sG pG).smul contDiff_id, (sm h.sH pH).smul contDiff_id, ?_, ?_⟩
  · intro y hy
    have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have e1 : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']
    have e2 : ‖y‖ • ‖y‖⁻¹ • y = y := by rw [smul_smul, mul_inv_cancel₀ hy'.ne', one_smul]
    have e3 := ray_kap hn H (‖y‖⁻¹ • y) ‖y‖
    have e4 := ray_kap hn G (‖y‖⁻¹ • y) ‖y‖⁻¹
    have e5 : ‖y‖⁻¹ • ‖y‖⁻¹ • y = iv y := by unfold iv; rw [smul_smul]; congr 1; field_simp
    rw [e2] at e3
    rw [e5, ray_link hn h e1 (tot _ e1) (inv_pos.2 hy'), inv_inv, e3] at e4
    have e6 : kap G (iv y) = (‖y‖ ^ 2) ^ n * kap H y := by
      have : (‖y‖⁻¹) ^ n ≠ 0 := by positivity
      apply mul_left_cancel₀ this
      rw [← e4]; rw [inv_pow, ← pow_mul, mul_comm 2 n, pow_mul]; field_simp
    have e7 : ((n:ℝ) * kap G (iv y)) ^ ((1:ℝ)/n) = ‖y‖ ^ 2 * (n * kap H y) ^ ((1:ℝ)/n) := by
      rw [e6, show (n:ℝ) * ((‖y‖ ^ 2) ^ n * kap H y) = (‖y‖ ^ 2) ^ n * (n * kap H y) by ring,
        Real.mul_rpow (by positivity) (mul_pos n0 (pH y)).le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      rw [mul_one_div_cancel n0.ne', Real.rpow_one]
    simp only [e7]
    unfold iv; rw [smul_smul]; congr 1; field_simp
  · intro x
    let m := fun y => (n * kap G y) ^ ((1:ℝ)/n)
    have sm' := sm h.sG pG
    have mp : ∀ y, 0 < m y := fun y => Real.rpow_pos_of_pos (mul_pos n0 (pG y)) _
    have mn : ∀ y, m y ^ n = n * kap G y := fun y => by
      simp only [m]; rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_pos n0 (pG y)).le,
        one_div_mul_cancel n0.ne', Real.rpow_one]
    have dm : DifferentiableAt ℝ m x := sm'.differentiable (by simp) x
    have h1 := jac_radial dm (mp x).ne'
    rw [finrank_euclideanSpace_fin] at h1
    have h2 : fderiv ℝ (fun y => m y ^ n) x x = n * m x ^ (n-1) * fderiv ℝ m x x := by
      rw [(dm.hasFDerivAt.pow n).fderiv]; simp
    have h3 : fderiv ℝ (fun y => m y ^ n) x x = n * fderiv ℝ (kap G) x x := by
      rw [funext mn, fderiv_const_mul ((kap_smooth h.sG).differentiable (by simp) x)]; simp
    have h4 : m x ^ (n-1) * fderiv ℝ m x x = fderiv ℝ (kap G) x x := by
      apply mul_left_cancel₀ n0.ne'
      rw [← h3, h2]; ring
    have h5 : m x ^ n = m x ^ (n-1) * m x := by
      rw [← pow_succ]; congr 1; omega
    show jac (fun y => m y • y) x = G x
    rw [h1, ← kap_euler hn h.sG x, ← h4, ← mn x, mul_add, mul_one]
    congr 1
    rw [h5]; have := (mp x).ne'; field_simp

end JS

end PartC1

section PartD1

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

/-- One dimensional dynamics. -/
lemma dyn {K : ℝ → ℝ} (hK : Continuous K) {b : ℕ → ℝ} (b0 : b 0 ∈ Ioo 0 Real.pi)
    (Kp : ∀ x ∈ Icc 0 Real.pi, 0 < K x) (K1 : ∀ x, K x < 1)
    (hb : ∀ m, b (m+1) = b m - K (b m) * Real.sin (b m)) : Tendsto b atTop (𝓝 0) := by
  have inv : ∀ m, 0 < b m ∧ b m ≤ b 0 := by
    intro m
    induction m with
    | zero => exact ⟨b0.1, le_rfl⟩
    | succ m ih =>
      have h1 : b m < Real.pi := ih.2.trans_lt b0.2
      have h2 := Real.sin_pos_of_pos_of_lt_pi ih.1 h1
      have h3 := Real.sin_lt ih.1
      have h4 := Kp (b m) ⟨ih.1.le, h1.le⟩
      have h5 := K1 (b m)
      rw [hb]
      constructor
      · nlinarith
      · nlinarith [mul_pos h4 h2, ih.2]
  have anti : Antitone b := antitone_nat_of_succ_le fun m => by
    have h1 : b m < Real.pi := (inv m).2.trans_lt b0.2
    have h2 := Real.sin_pos_of_pos_of_lt_pi (inv m).1 h1
    have h4 := Kp (b m) ⟨(inv m).1.le, h1.le⟩
    rw [hb]; nlinarith [mul_pos h4 h2]
  have bb : BddBelow (range b) := ⟨0, by rintro _ ⟨m, rfl⟩; exact (inv m).1.le⟩
  have hL := tendsto_atTop_ciInf anti bb
  set L := ⨅ m, b m
  have L0 : 0 ≤ L := ge_of_tendsto' hL fun m => (inv m).1.le
  have L1 : L ≤ b 0 := le_of_tendsto' hL fun m => (inv m).2
  have h1 : Tendsto (fun m => b (m+1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m => b (m+1)) atTop (𝓝 (L - K L * Real.sin L)) := by
    simp_rw [hb]
    exact hL.sub (((hK.tendsto L).comp hL).mul ((Real.continuous_sin.tendsto L).comp hL))
  have h3 := tendsto_nhds_unique h1 h2
  have h4 : K L * Real.sin L = 0 := by linarith
  have h5 : L = 0 := by
    by_contra hc
    have hp : 0 < L := lt_of_le_of_ne L0 (Ne.symm hc)
    have h6 := Real.sin_pos_of_pos_of_lt_pi hp (L1.trans_lt b0.2)
    have h7 := Kp L ⟨L0, (L1.trans_lt b0.2).le⟩
    exact absurd h4 (mul_pos h7 h6).ne'
  rwa [h5] at hL

lemma dyn_pos {K : ℝ → ℝ} (hK : Continuous K) {b : ℕ → ℝ} (b0 : b 0 ∈ Ioo (-Real.pi) Real.pi) (b00 : b 0 ≠ 0)
    (Kp : ∀ x ∈ Icc (-Real.pi) Real.pi, 0 < K x) (K1 : ∀ x, K x < 1)
    (hb : ∀ m, b (m+1) = b m - K (b m) * Real.sin (b m)) : ∀ᶠ m in atTop, 0 < Real.cos (b m) := by
  have fin : Tendsto b atTop (𝓝 0) → ∀ᶠ m in atTop, 0 < Real.cos (b m) := fun h => by
    have := (Real.continuous_cos.tendsto 0).comp h
    rw [Real.cos_zero] at this
    exact this.eventually (lt_mem_nhds one_pos)
  rcases lt_or_gt_of_ne b00 with h | h
  · have := dyn (K := fun x => K (-x)) (b := fun m => - b m) (by fun_prop)
      ⟨by linarith, by linarith [b0.1]⟩ (fun x hx => Kp _ ⟨by linarith [hx.2], by linarith [hx.1, Real.pi_pos]⟩)
      (fun x => K1 _) (fun m => by rw [hb, neg_neg, Real.sin_neg]; ring)
    exact fin (by simpa using this.neg)
  · exact fin (dyn hK ⟨h, b0.2⟩ (fun x hx => Kp _ ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩) K1 hb)

lemma dyn_neg {K : ℝ → ℝ} (hK : Continuous K) {b : ℕ → ℝ} (b0 : b 0 ∈ Ioo (-Real.pi) Real.pi) (b00 : b 0 ≠ 0)
    (Kp : ∀ x ∈ Icc (-Real.pi) Real.pi, K x < 0) (K1 : ∀ x, -1 < K x)
    (hb : ∀ m, b (m+1) = b m - K (b m) * Real.sin (b m)) : ∀ᶠ m in atTop, Real.cos (b m) < 0 := by
  rcases lt_or_gt_of_ne b00 with h | h
  · have := dyn (K := fun x => - K (x - Real.pi)) (b := fun m => b m + Real.pi) (by fun_prop)
      ⟨by linarith [b0.1], by linarith⟩
      (fun x hx => by have := Kp (x - Real.pi) ⟨by linarith [hx.1], by linarith [hx.2, Real.pi_pos]⟩; linarith)
      (fun x => by linarith [K1 (x - Real.pi)])
      (fun m => by rw [hb, add_sub_cancel_right, Real.sin_add_pi]; ring)
    have h2 := (Real.continuous_cos.tendsto 0).comp this
    rw [Real.cos_zero] at h2
    filter_upwards [h2.eventually (lt_mem_nhds one_pos)] with m hm
    simp only [Function.comp, Real.cos_add_pi] at hm; linarith
  · have := dyn (K := fun x => - K (Real.pi - x)) (b := fun m => Real.pi - b m) (by fun_prop)
      ⟨by linarith [b0.2], by linarith⟩
      (fun x hx => by have := Kp (Real.pi - x) ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1]⟩; linarith)
      (fun x => by linarith [K1 (Real.pi - x)])
      (fun m => by rw [hb, sub_sub_cancel, Real.sin_pi_sub]; ring)
    have h2 := (Real.continuous_cos.tendsto 0).comp this
    rw [Real.cos_zero] at h2
    filter_upwards [h2.eventually (lt_mem_nhds one_pos)] with m hm
    simp only [Function.comp, Real.cos_pi_sub] at hm; linarith

variable {n : ℕ}

/-- Bump of the annulus. -/
noncomputable def bmp (ρ : ℝ) (y : Space n) : ℝ :=
  expNegInvGlue (‖y‖ ^ 2 - ρ ^ 2) * expNegInvGlue ((ρ⁻¹) ^ 2 - ‖y‖ ^ 2)

lemma bmp_smooth (ρ : ℝ) : ContDiff ℝ ∞ (bmp (n := n) ρ) := by
  unfold bmp
  exact (expNegInvGlue.contDiff.comp (sm_nsq.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub sm_nsq))

lemma bmp_nonneg (ρ : ℝ) (y : Space n) : 0 ≤ bmp ρ y :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

lemma bmp_pos {ρ : ℝ} (hρ : 0 < ρ) {y : Space n} (h1 : ρ < ‖y‖) (h2 : ‖y‖ < ρ⁻¹) : 0 < bmp ρ y := by
  unfold bmp
  refine mul_pos (expNegInvGlue.pos_of_pos ?_) (expNegInvGlue.pos_of_pos ?_)
  · have := pow_lt_pow_left₀ h1 hρ.le two_ne_zero; linarith
  · have := pow_lt_pow_left₀ h2 (norm_nonneg y) two_ne_zero; linarith

lemma bmp_zero {ρ : ℝ} (hρ : 0 < ρ) {y : Space n} (h : ‖y‖ ≤ ρ ∨ ρ⁻¹ ≤ ‖y‖) : bmp ρ y = 0 := by
  unfold bmp
  rcases h with h | h
  · rw [expNegInvGlue.zero_of_nonpos, zero_mul]
    have := pow_le_pow_left₀ (norm_nonneg y) h 2; linarith
  · rw [mul_comm, expNegInvGlue.zero_of_nonpos, zero_mul]
    have := pow_le_pow_left₀ (inv_nonneg.2 hρ.le) h 2; linarith

/-- Radial move. -/
noncomputable def Rm (ρ : ℝ) (p : Space n → ℝ) (t : ℝ) (y : Space n) : Space n := (1 - t * (bmp ρ y * p y)) • y

lemma radial_dyn {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) {p : Space n → ℝ} {N : ℕ} (cp : Continuous p)
    (hp : ∀ r : ℝ, ∀ y, p (r • y) = r ^ N * p y) {t : ℝ} (ht : 0 < t) (hs : ∀ y, t * |bmp ρ y * p y| < 1)
    {x : Space n} (x1 : ρ < ‖x‖) (x2 : ‖x‖ < ρ⁻¹) :
    (0 < p x → ∀ᶠ k in atTop, ‖(Rm ρ p t)^[k] x‖ < 1) ∧
    (p x < 0 → ∀ᶠ k in atTop, 1 < ‖(Rm ρ p t)^[k] x‖) := by
  let r : ℕ → ℝ := fun k => Nat.rec 1 (fun _ r => r * (1 - t * (bmp ρ (r • x) * p (r • x)))) k
  have r0 : r 0 = 1 := rfl
  have rs : ∀ k, r (k+1) = r k * (1 - t * (bmp ρ (r k • x) * p (r k • x))) := fun k => rfl
  have hr : ∀ k, (Rm ρ p t)^[k] x = r k • x := by
    intro k
    induction k with
    | zero => simp [r0]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, rs, Rm, smul_smul, mul_comm]
  have fac : ∀ y, 0 < 1 - t * (bmp ρ y * p y) := fun y => by
    have h2 := hs y
    have h3 : t * (bmp ρ y * p y) ≤ t * |bmp ρ y * p y| := mul_le_mul_of_nonneg_left (le_abs_self _) ht.le
    linarith
  have rp : ∀ k, 0 < r k := by
    intro k; induction k with
    | zero => rw [r0]; exact one_pos
    | succ k ih => rw [rs]; exact mul_pos ih (fac _)
  have xp : 0 < ‖x‖ := hρ.trans x1
  have nr : ∀ k, ‖(Rm ρ p t)^[k] x‖ = r k * ‖x‖ := fun k => by
    rw [hr, norm_smul, Real.norm_of_nonneg (rp k).le]
  have lim : ∀ L, Tendsto r atTop (𝓝 L) → p x ≠ 0 → L = 0 ∨ (0 ≤ L ∧ (L * ‖x‖ ≤ ρ ∨ ρ⁻¹ ≤ L * ‖x‖)) := by
    intro L hL hpx
    have L0 : 0 ≤ L := ge_of_tendsto' hL fun m => (rp m).le
    have a1 : Tendsto (fun m => r (m+1)) atTop (𝓝 L) := hL.comp (tendsto_add_atTop_nat 1)
    have c : Continuous fun s : ℝ => s * (1 - t * (bmp ρ (s • x) * p (s • x))) := by
      have := (bmp_smooth (n := n) ρ).continuous
      fun_prop
    have a2 : Tendsto (fun m => r (m+1)) atTop (𝓝 (L * (1 - t * (bmp ρ (L • x) * p (L • x))))) := by
      simp_rw [rs]; exact (c.tendsto L).comp hL
    have a3 := tendsto_nhds_unique a1 a2
    by_cases hz : L = 0
    · exact Or.inl hz
    · right; refine ⟨L0, ?_⟩
      by_contra hc
      simp only [not_or, not_le] at hc
      have n1 : ‖L • x‖ = L * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg L0]
      have b1 : 0 < bmp ρ (L • x) := bmp_pos hρ (by rw [n1]; exact hc.1) (by rw [n1]; exact hc.2)
      have a4 : L * (t * (bmp ρ (L • x) * (L ^ N * p x))) = 0 := by rw [← hp]; linarith
      have : L * (t * (bmp ρ (L • x) * (L ^ N * p x))) ≠ 0 := by
        have := pow_ne_zero N hz
        have := b1.ne'; have := ht.ne'
        positivity
      exact this a4
  have ri : 1 < ρ⁻¹ := (one_lt_inv₀ hρ).2 h1
  constructor
  · intro hpx
    have anti : Antitone r := antitone_nat_of_succ_le fun k => by
      rw [rs, hp]
      have : 0 ≤ t * (bmp ρ (r k • x) * (r k ^ N * p x)) := by
        have := bmp_nonneg ρ (r k • x); have := rp k; positivity
      nlinarith [rp k]
    have hL := tendsto_atTop_ciInf anti ⟨0, by rintro _ ⟨m, rfl⟩; exact (rp m).le⟩
    set L := ⨅ m, r m
    have L1 : L ≤ 1 := le_of_tendsto' hL fun m => by rw [← r0]; exact anti (Nat.zero_le m)
    have h3 : L * ‖x‖ < 1 := by
      rcases lim L hL hpx.ne' with h | ⟨h0, h | h⟩
      · rw [h]; simp
      · linarith
      · exfalso; nlinarith
    filter_upwards [(hL.mul_const ‖x‖).eventually (gt_mem_nhds h3)] with k hk
    rw [nr]; exact hk
  · intro hpx
    have mono : Monotone r := monotone_nat_of_le_succ fun k => by
      rw [rs, hp]
      have : 0 ≤ t * (bmp ρ (r k • x) * (r k ^ N * (-p x))) := by
        have := bmp_nonneg ρ (r k • x); have := rp k; have : 0 < - p x := by linarith
        positivity
      nlinarith [rp k]
    rcases tendsto_of_monotone mono with h | ⟨L, hL⟩
    · filter_upwards [(h.atTop_mul_const xp).eventually (eventually_gt_atTop 1)] with k hk
      rw [nr]; exact hk
    · have L1 : 1 ≤ L := ge_of_tendsto' hL fun m => by rw [← r0]; exact mono (Nat.zero_le m)
      have h3 : 1 < L * ‖x‖ := by
        rcases lim L hL hpx.ne with h | ⟨h0, h | h⟩
        · linarith
        · exfalso; nlinarith
        · linarith
      filter_upwards [(hL.mul_const ‖x‖).eventually (lt_mem_nhds h3)] with k hk
      rw [nr]; exact hk

end JS

end PartD1

section PartD2

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427 Complex

variable {n : ℕ} (hn : 2 ≤ n)

noncomputable def zt (y : Space n) : ℂ := (y ⟨0, by omega⟩ : ℂ) + (y ⟨1, by omega⟩ : ℂ) * I

noncomputable def jt (w : ℂ) : Space n :=
  EuclideanSpace.single ⟨0, by omega⟩ w.re + EuclideanSpace.single ⟨1, by omega⟩ w.im

lemma zt_re (y : Space n) : (zt hn y).re = y ⟨0, by omega⟩ := by simp [zt]
lemma zt_im (y : Space n) : (zt hn y).im = y ⟨1, by omega⟩ := by simp [zt]

lemma zt_smooth : ContDiff ℝ ∞ (zt (n := n) hn) := by
  unfold zt
  have h : ∀ i : Fin n, ContDiff ℝ ∞ fun y : Space n => ((y i : ℝ) : ℂ) := fun i =>
    Complex.ofRealCLM.contDiff.comp (contDiff_euclidean.1 contDiff_id i)
  exact (h _).add ((h _).mul contDiff_const)

lemma jt_smooth : ContDiff ℝ ∞ (jt (n := n) hn) := by
  have e : jt (n := n) hn = fun w => w.re • EuclideanSpace.single ⟨0, by omega⟩ (1:ℝ)
      + w.im • EuclideanSpace.single ⟨1, by omega⟩ (1:ℝ) := by
    funext w; unfold jt; ext i; simp [Pi.single_apply]
  rw [e]
  exact (Complex.reCLM.contDiff.smul contDiff_const).add (Complex.imCLM.contDiff.smul contDiff_const)

lemma jt_add (w v : ℂ) : jt (n := n) hn (w + v) = jt hn w + jt hn v := by
  unfold jt; ext i; simp [Pi.single_apply]; split_ifs <;> ring

lemma zt_jt (y : Space n) (w : ℂ) : zt hn (y + jt hn w) = zt hn y + w := by
  apply Complex.ext
  · rw [Complex.add_re, zt_re, zt_re]; simp [jt, Pi.single_apply]
  · rw [Complex.add_im, zt_im, zt_im]; simp [jt, Pi.single_apply]

lemma zt_smul (r : ℝ) (y : Space n) : zt hn (r • y) = r * zt hn y := by
  apply Complex.ext
  · rw [zt_re]; simp [zt_re]
  · rw [zt_im]; simp [zt_im]

lemma norm_jt (y : Space n) (w : ℂ) (h : normSq (zt hn y + w) = normSq (zt hn y)) :
    ‖y + jt hn w‖ = ‖y‖ := by
  have h1 : ‖y + jt hn w‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [@norm_add_sq_real]
    have h2 : inner ℝ y (jt hn w) = (zt hn y).re * w.re + (zt hn y).im * w.im := by
      unfold jt
      rw [inner_add_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right, zt_re, zt_im]
      simp; ring
    have h3 : ‖jt (n := n) hn w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      unfold jt
      rw [@norm_add_sq_real, EuclideanSpace.inner_single_right]
      simp [Pi.single_apply]
    rw [h2, h3]
    simp only [normSq_apply, add_re, add_im] at h
    linarith
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

/-- Rotation in the first two coordinates. -/
noncomputable def rot (φ : ℝ) (y : Space n) : Space n := y + jt hn ((exp (φ * I) - 1) * zt hn y)

lemma zt_rot (φ : ℝ) (y : Space n) : zt hn (rot hn φ y) = exp (φ * I) * zt hn y := by
  unfold rot; rw [zt_jt]; ring

lemma norm_rot (φ : ℝ) (y : Space n) : ‖rot hn φ y‖ = ‖y‖ := by
  apply norm_jt
  have : zt hn y + (exp (φ * I) - 1) * zt hn y = exp (φ * I) * zt hn y := by ring
  rw [this, normSq_mul, normSq_eq_norm_sq (exp _), norm_exp_ofReal_mul_I]; simp

lemma rot_zero (y : Space n) : rot hn 0 y = y := by
  unfold rot; ext i; simp [jt]

lemma rot_rot (a b : ℝ) (y : Space n) : rot hn a (rot hn b y) = rot hn (a + b) y := by
  have h : rot hn a (rot hn b y) = rot hn b y + jt hn ((exp (a * I) - 1) * zt hn (rot hn b y)) := rfl
  rw [h, zt_rot]
  unfold rot
  rw [add_assoc, ← jt_add]
  congr 2
  push_cast; rw [add_mul, Complex.exp_add]; ring

lemma rot_smooth : ContDiff ℝ ∞ (fun p : ℝ × Space n => rot hn p.1 p.2) := by
  unfold rot
  refine contDiff_snd.add ((jt_smooth hn).comp (ContDiff.mul (ContDiff.sub ?_ contDiff_const)
    ((zt_smooth hn).comp contDiff_snd)))
  exact ContDiff.cexp ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)

/-- Angular move. -/
noncomputable def Sm (ρ : ℝ) (G : Space n → ℝ) (N : ℕ) (t : ℝ) (y : Space n) : Space n :=
  rot hn (- (t * (bmp ρ y * G y * (zt hn y ^ N).im))) y

lemma angular_dyn {ρ : ℝ} (hρ : 0 < ρ) {G : Space n → ℝ} (cG : Continuous G) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : 0 < t) (hs : ∀ y, N * t * (|bmp ρ y * G y| * ‖zt hn y‖ ^ N) < 1)
    {x : Space n} (x1 : ρ < ‖x‖) (x2 : ‖x‖ < ρ⁻¹) (hx : (zt hn x ^ N).im ≠ 0) :
    (∀ m, ‖(Sm hn ρ G N t)^[m] x‖ = ‖x‖) ∧
    ((∀ φ : ℝ, |φ| ≤ 2 * Real.pi / N → 0 < G (rot hn φ x)) →
      ∀ᶠ m in atTop, 0 < (zt hn ((Sm hn ρ G N t)^[m] x) ^ N).re) ∧
    ((∀ φ : ℝ, |φ| ≤ 2 * Real.pi / N → G (rot hn φ x) < 0) →
      ∀ᶠ m in atTop, (zt hn ((Sm hn ρ G N t)^[m] x) ^ N).re < 0) := by
  have N0 : (0:ℝ) < N := by exact_mod_cast hN
  let φ : ℕ → ℝ := fun k => Nat.rec 0 (fun _ f => f + (- (t * (bmp ρ (rot hn f x) * G (rot hn f x) *
    (zt hn (rot hn f x) ^ N).im)))) k
  have f0 : φ 0 = 0 := rfl
  have fs : ∀ k, φ (k+1) = φ k + (- (t * (bmp ρ (rot hn (φ k) x) * G (rot hn (φ k) x) *
    (zt hn (rot hn (φ k) x) ^ N).im))) := fun k => rfl
  have hf : ∀ k, (Sm hn ρ G N t)^[k] x = rot hn (φ k) x := by
    intro k
    induction k with
    | zero => rw [f0, rot_zero]; rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, fs, Sm, rot_rot, add_comm]
  set z := zt hn x with hz
  have z0 : z ≠ 0 := fun h => hx (by rw [h, zero_pow hN.ne']; simp)
  have zp : 0 < ‖z‖ := norm_pos_iff.2 z0
  let b : ℕ → ℝ := fun k => arg (z ^ N) + N * φ k
  have b0 : b 0 = arg (z ^ N) := by simp [b, f0]
  have pw : ∀ φ : ℝ, zt hn (rot hn φ x) ^ N = (‖z‖ ^ N : ℝ) * exp ((arg (z ^ N) + N * φ : ℝ) * I) := by
    intro φ
    rw [zt_rot, mul_pow, ← Complex.exp_nat_mul]
    conv_lhs => rw [← hz, ← norm_mul_exp_arg_mul_I (z ^ N), norm_pow]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  have im' : ∀ k, (zt hn (rot hn (φ k) x) ^ N).im = ‖z‖ ^ N * Real.sin (b k) := fun k => by
    rw [pw, im_ofReal_mul, exp_ofReal_mul_I_im]
  have re' : ∀ k, (zt hn (rot hn (φ k) x) ^ N).re = ‖z‖ ^ N * Real.cos (b k) := fun k => by
    rw [pw, re_ofReal_mul, exp_ofReal_mul_I_re]
  let K : ℝ → ℝ := fun β => N * t * (bmp ρ (rot hn ((β - b 0) / N) x) * G (rot hn ((β - b 0) / N) x) * ‖z‖ ^ N)
  have cK : Continuous K := by
    have h1 : Continuous fun β : ℝ => rot hn ((β - b 0) / N) x :=
      (rot_smooth hn).continuous.comp (by fun_prop : Continuous fun β : ℝ => (((β - b 0) / N : ℝ), x))
    have h2 := (bmp_smooth (n := n) ρ).continuous
    fun_prop
  have hK : ∀ β, |K β| < 1 := fun β => by
    have h1 := hs (rot hn ((β - b 0) / N) x)
    have h2 : ‖zt hn (rot hn ((β - b 0) / N) x)‖ = ‖z‖ := by
      rw [zt_rot, norm_mul, norm_exp_ofReal_mul_I, one_mul]
    rw [h2] at h1
    have : |K β| = N * t * (|bmp ρ (rot hn ((β - b 0) / N) x) * G (rot hn ((β - b 0) / N) x)| * ‖z‖ ^ N) := by
      simp only [K]; rw [abs_mul, abs_mul _ (‖z‖ ^ N), abs_of_pos (mul_pos N0 ht), abs_of_pos (pow_pos zp N)]
    rw [this]; exact h1
  have bs : ∀ k, b (k+1) = b k - K (b k) * Real.sin (b k) := fun k => by
    have h1 : (b k - b 0) / N = φ k := by simp only [b, f0]; field_simp; ring
    simp only [K, h1]
    have : b (k+1) = arg (z ^ N) + N * φ (k+1) := rfl
    rw [this, fs, im']; simp only [b]; ring
  have bI : b 0 ∈ Ioo (-Real.pi) Real.pi := by
    rw [b0]
    refine ⟨neg_pi_lt_arg _, lt_of_le_of_ne (arg_le_pi _) fun h => hx ?_⟩
    exact (arg_eq_pi_iff.1 h).2
  have bne : b 0 ≠ 0 := by
    rw [b0]; intro h
    exact hx (arg_eq_zero_iff.1 h).2
  have small : ∀ β ∈ Icc (-Real.pi) Real.pi, |(β - b 0) / N| ≤ 2 * Real.pi / N := fun β hβ => by
    rw [abs_div, abs_of_pos N0]
    refine div_le_div_of_nonneg_right ?_ N0.le
    rw [abs_le]; constructor <;> linarith [hβ.1, hβ.2, bI.1, bI.2]
  have bp : ∀ φ, 0 < bmp ρ (rot hn φ x) := fun φ =>
    bmp_pos hρ (by rw [norm_rot]; exact x1) (by rw [norm_rot]; exact x2)
  refine ⟨fun m => by rw [hf, norm_rot], fun h => ?_, fun h => ?_⟩
  · have := dyn_pos cK bI bne (fun β hβ => by
      have h1 := h _ (small β hβ); have h2 := bp ((β - b 0) / N); positivity)
      (fun β => (abs_lt.1 (hK β)).2) bs
    filter_upwards [this] with m hm
    rw [hf, re']; positivity
  · have := dyn_neg cK bI bne (fun β hβ => by
      have h1 := h _ (small β hβ); have h2 := bp ((β - b 0) / N)
      have h3 : 0 < N * t * (bmp ρ (rot hn ((β - b 0) / N) x) * (- G (rot hn ((β - b 0) / N) x)) * ‖z‖ ^ N) := by
        have : 0 < - G (rot hn ((β - b 0) / N) x) := by linarith
        positivity
      simp only [K]; linarith)
      (fun β => (abs_lt.1 (hK β)).1) bs
    filter_upwards [this] with m hm
    rw [hf, re']; exact mul_neg_of_pos_of_neg (pow_pos zp N) hm

/-- The bad directions form a null set. -/
lemma null_dirs : ∀ᵐ x : Space n, ∀ N : ℕ, 0 < N → (zt hn x ^ N).im ≠ 0 := by
  have key : ∀ c : ℚ, ∀ᵐ x : Space n, (exp ((-(Real.pi * c) : ℝ) * I) * zt hn x).im ≠ 0 := by
    intro c
    let L : Space n →ₗ[ℝ] ℝ :=
      { toFun := fun x => (exp ((-(Real.pi * c) : ℝ) * I) * zt hn x).im
        map_add' := fun x y => by
          simp only [mul_im, zt_re, zt_im, PiLp.add_apply]; ring
        map_smul' := fun r x => by
          simp only [mul_im, zt_re, zt_im, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
    have hL : LinearMap.ker L ≠ ⊤ := by
      intro h
      rw [LinearMap.ker_eq_top] at h
      have h1 : L (jt hn (exp ((Real.pi * c : ℝ) * I) * I)) = 1 := by
        show (_ * zt hn _).im = 1
        have : zt hn (jt hn (exp ((Real.pi * c : ℝ) * I) * I)) = exp ((Real.pi * c : ℝ) * I) * I := by
          have h2 := zt_jt hn 0 (exp ((Real.pi * c : ℝ) * I) * I)
          have h3 : zt (n := n) hn 0 = 0 := by simp [zt]
          rwa [zero_add, h3, zero_add] at h2
        rw [this, ← mul_assoc, ← Complex.exp_add]
        have : ((-(Real.pi * c) : ℝ) * I + (Real.pi * c : ℝ) * I : ℂ) = 0 := by push_cast; ring
        rw [this]; simp
      rw [h] at h1; simp at h1
    have := Measure.addHaar_submodule (volume : Measure (Space n)) _ hL
    rw [ae_iff]
    refine (congrArg _ ?_).trans this
    ext x
    simp only [mem_setOf_eq, not_not, SetLike.mem_coe, LinearMap.mem_ker]
    rfl
  filter_upwards [ae_all_iff.2 key] with x hx N hN h0
  have N0 : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  set z := zt hn x with hz
  have h1 : z ^ N = (‖z‖ ^ N : ℝ) * exp ((N * arg z : ℝ) * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, mul_pow, ← Complex.exp_nat_mul]
    push_cast; congr 2; ring
  rw [h1, im_ofReal_mul, exp_ofReal_mul_I_im] at h0
  rcases mul_eq_zero.1 h0 with h | h
  · have : z = 0 := by simpa using (pow_eq_zero_iff hN.ne').1 h
    exact hx 0 (by rw [this]; simp)
  · obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h
    apply hx (m / N)
    have h2 : arg z = Real.pi * ((m / N : ℚ) : ℝ) := by
      push_cast; field_simp; linarith
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, h2]
    rw [mul_left_comm, ← Complex.exp_add]
    have : ((-(Real.pi * ((m / N : ℚ) : ℝ)) : ℝ) * I + (Real.pi * ((m / N : ℚ) : ℝ) : ℝ) * I : ℂ) = 0 := by
      push_cast; ring
    rw [this]; simp

end JS

end PartD2

section PartD3

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

lemma meas_ev {α : Type*} [MeasurableSpace α] {E : ℕ → Set α} (hE : ∀ k, MeasurableSet (E k)) :
    MeasurableSet {x | ∀ᶠ k in atTop, x ∈ E k} := by
  have : {x | ∀ᶠ k in atTop, x ∈ E k} = ⋃ j, ⋂ k, ⋂ (_ : j ≤ k), E k := by
    ext x; simp [eventually_atTop]
  rw [this]
  exact MeasurableSet.iUnion fun j => MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hE k

lemma select1 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {E : ℕ → Set α}
    (hE : ∀ k, MeasurableSet (E k)) {δ : ENNReal} (h : μ {x | ∀ᶠ k in atTop, x ∈ E k}ᶜ < δ) :
    ∃ k, μ (E k)ᶜ < δ := by
  let T : ℕ → Set α := fun j => (⋂ k, ⋂ (_ : j ≤ k), E k)ᶜ
  have hT : ∀ j, MeasurableSet (T j) := fun j =>
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => hE k).compl
  have anti : Antitone T := fun i j hij => compl_subset_compl.2 fun x hx => by
    simp only [mem_iInter] at hx ⊢; exact fun k hk => hx k (hij.trans hk)
  have lim := tendsto_measure_iInter_atTop (μ := μ) (fun j => (hT j).nullMeasurableSet) anti
    ⟨0, measure_ne_top _ _⟩
  have e : ⋂ j, T j = {x | ∀ᶠ k in atTop, x ∈ E k}ᶜ := by
    ext x; simp [T, eventually_atTop]
  rw [e] at lim
  obtain ⟨j, hj⟩ := (lim.eventually (gt_mem_nhds h)).exists
  refine ⟨j, (measure_mono ?_).trans_lt hj⟩
  exact compl_subset_compl.2 fun x hx => by simp only [mem_iInter] at hx; exact hx j le_rfl

lemma select3 {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] {E : ℕ → ℕ → ℕ → Set α}
    (hE : ∀ i j k, MeasurableSet (E i j k))
    (h : ∀ᵐ x ∂μ, ∀ᶠ i in atTop, ∀ᶠ j in atTop, ∀ᶠ k in atTop, x ∈ E i j k) {δ : ENNReal} (hδ : 0 < δ) :
    ∃ i j k, μ (E i j k)ᶜ < δ := by
  have h1 : ∀ i j, MeasurableSet {x | ∀ᶠ k in atTop, x ∈ E i j k} := fun i j => meas_ev (hE i j)
  have h2 : ∀ i, MeasurableSet {x | ∀ᶠ j in atTop, x ∈ {x | ∀ᶠ k in atTop, x ∈ E i j k}} :=
    fun i => meas_ev (h1 i)
  have h0 : μ {x | ∀ᶠ i in atTop, x ∈ {x | ∀ᶠ j in atTop, x ∈ {x | ∀ᶠ k in atTop, x ∈ E i j k}}}ᶜ < δ := by
    have := ae_iff.1 h
    refine lt_of_eq_of_lt ?_ hδ
    exact this
  obtain ⟨i, hi⟩ := select1 μ h2 h0
  obtain ⟨j, hj⟩ := select1 μ (h1 i) hi
  obtain ⟨k, hk⟩ := select1 μ (hE i j) hj
  exact ⟨i, j, k, hk⟩

variable {n : ℕ}

lemma annulus_compact (a b : ℝ) : IsCompact {y : Space n | a ≤ ‖y‖ ∧ ‖y‖ ≤ b} := by
  refine (isCompact_closedBall (0 : Space n) b).of_isClosed_subset ?_ fun y hy => by simpa using hy.2
  exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

/-- Separation of the signs. -/
lemma comb (hn : 2 ≤ n) {G : Space n → ℝ} (hG : ContDiff ℝ ∞ G) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1)
    {δ : ENNReal} (hδ : 0 < δ) :
    ∃ f g, Dif {y : Space n | ρ / 2 < ‖y‖ ∧ ‖y‖ < (ρ / 2)⁻¹} f g ∧
      (∀ x, (‖x‖ ≤ ρ ∨ ρ⁻¹ ≤ ‖x‖) → f x = x) ∧
      volume {x : Space n | (ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹) ∧
        ¬ ((0 < G x → ‖f x‖ < 1) ∧ (G x < 0 → 1 < ‖f x‖))} < δ := by
  set K : Set (Space n) := {y | ρ ≤ ‖y‖ ∧ ‖y‖ ≤ ρ⁻¹} with hK
  set U : Set (Space n) := {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < (ρ / 2)⁻¹} with hU
  have cK : IsCompact K := annulus_compact _ _
  have KU : K ⊆ U := fun y hy => ⟨by linarith [hy.1], hy.2.trans_lt (inv_strictAnti₀ (by linarith) (by linarith))⟩
  have off : ∀ y ∉ K, bmp ρ y = 0 := fun y hy => by
    apply bmp_zero hρ
    by_contra hc; push Not at hc
    exact hy ⟨hc.1.le, hc.2.le⟩
  let p : ℕ → Space n → ℝ := fun N y => (zt hn y ^ N).re
  have sp : ∀ N, ContDiff ℝ ∞ (p N) := fun N =>
    Complex.reCLM.contDiff.comp ((zt_smooth hn).pow N)
  have sq : ∀ N, ContDiff ℝ ∞ (fun y : Space n => (zt hn y ^ N).im) := fun N =>
    Complex.imCLM.contDiff.comp ((zt_smooth hn).pow N)
  have hp : ∀ N, ∀ r : ℝ, ∀ y, p N (r • y) = r ^ N * p N y := fun N r y => by
    simp only [p]; rw [zt_smul, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have sb := bmp_smooth (n := n) ρ
  have bdd : ∀ F : Space n → ℝ, Continuous F → ∃ C, 0 < C ∧ ∀ y, |bmp ρ y * F y| ≤ C := by
    intro F hF
    obtain ⟨C, hC⟩ := cK.exists_bound_of_continuousOn (sb.continuous.mul hF).continuousOn
    refine ⟨|C| + 1, by positivity, fun y => ?_⟩
    by_cases hy : y ∈ K
    · exact (hC y hy).trans ((le_abs_self C).trans (by linarith))
    · rw [off y hy, zero_mul, abs_zero]; positivity
  have ex : ∀ N : ℕ, ∃ t : ℝ, 0 < N → (0 < t ∧ (∃ g, Dif U (Sm hn ρ G N t) g) ∧ (∃ g, Dif U (Rm ρ (p N) t) g) ∧
      (∀ y, N * t * (|bmp ρ y * G y| * ‖zt hn y‖ ^ N) < 1) ∧ ∀ y, t * |bmp ρ y * p N y| < 1) := by
    intro N
    have a1 : ∀ᶠ t in 𝓝 (0:ℝ), ∃ g, Dif U (Sm hn ρ G N t) g := by
      refine small_family cK KU ?_ ?_ ?_
      · unfold Sm
        exact (rot_smooth hn).comp (ContDiff.prodMk (ContDiff.neg (contDiff_fst.mul
          (((sb.comp contDiff_snd).mul (hG.comp contDiff_snd)).mul ((sq N).comp contDiff_snd)))) contDiff_snd)
      · intro y; unfold Sm; rw [zero_mul, neg_zero, rot_zero]
      · intro t y hy; unfold Sm; rw [off y hy]; simp [rot_zero]
    have a2 : ∀ᶠ t in 𝓝 (0:ℝ), ∃ g, Dif U (Rm ρ (p N) t) g := by
      refine small_family cK KU ?_ ?_ ?_
      · unfold Rm
        exact (contDiff_const.sub (contDiff_fst.mul
          ((sb.comp contDiff_snd).mul ((sp N).comp contDiff_snd)))).smul contDiff_snd
      · intro y; unfold Rm; simp
      · intro t y hy; unfold Rm; rw [off y hy]; simp
    obtain ⟨C1, c1, b1⟩ := bdd (fun y => G y * ‖zt hn y‖ ^ N)
      (hG.continuous.mul ((zt_smooth hn).continuous.norm.pow N))
    obtain ⟨C2, c2, b2⟩ := bdd (p N) (sp N).continuous
    have a3 : ∀ᶠ t in 𝓝 (0:ℝ), N * t * C1 < 1 :=
      (by fun_prop : Continuous fun t : ℝ => N * t * C1).continuousAt.eventually_lt continuousAt_const (by simp)
    have a4 : ∀ᶠ t in 𝓝 (0:ℝ), t * C2 < 1 :=
      (by fun_prop : Continuous fun t : ℝ => t * C2).continuousAt.eventually_lt continuousAt_const (by simp)
    have a5 : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, t0, h1, h2, h3, h4⟩ := (a5.and ((a1.and (a2.and (a3.and a4))).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨t, fun hN => ⟨t0, h1, h2, fun y => ?_, fun y => ?_⟩⟩
    · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) h3
      have := b1 y
      rwa [← mul_assoc, abs_mul _ (‖zt hn y‖ ^ N), abs_of_nonneg (pow_nonneg (norm_nonneg _) N)] at this
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (b2 y) t0.le) h4
  choose t ht using ex
  let f : ℕ → ℕ → ℕ → Space n → Space n := fun N m k =>
    (Rm ρ (p (N+1)) (t (N+1)))^[k] ∘ (Sm hn ρ G (N+1) (t (N+1)))^[m]
  have hf : ∀ N m k, ∃ g, Dif U (f N m k) g := fun N m k => by
    obtain ⟨-, ⟨g1, d1⟩, ⟨g2, d2⟩, -⟩ := ht (N+1) N.succ_pos
    exact ⟨_, (d2.iterate k).comp (d1.iterate m)⟩
  let E : ℕ → ℕ → ℕ → Set (Space n) := fun N m k =>
    {x | (0 < G x → ‖f N m k x‖ < 1) ∧ (G x < 0 → 1 < ‖f N m k x‖)}
  have mE : ∀ N m k, MeasurableSet (E N m k) := by
    intro N m k
    obtain ⟨g, d⟩ := hf N m k
    have c1 : Measurable fun x => ‖f N m k x‖ := d.sf.continuous.norm.measurable
    have c2 : Measurable G := hG.continuous.measurable
    have e : E N m k = ({x | 0 < G x}ᶜ ∪ {x | ‖f N m k x‖ < 1}) ∩ ({x | G x < 0}ᶜ ∪ {x | 1 < ‖f N m k x‖}) := by
      ext x; simp only [E, mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact ((measurableSet_lt measurable_const c2).compl.union (measurableSet_lt c1 measurable_const)).inter
      ((measurableSet_lt c2 measurable_const).compl.union (measurableSet_lt measurable_const c1))
  let A : Set (Space n) := {x | ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹}
  have mA : MeasurableSet A := (measurableSet_lt measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)
  have fin : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (fun x hx => ⟨hx.1.le, hx.2.le⟩ : A ⊆ K)).trans_lt cK.measure_lt_top⟩
  have good : ∀ᵐ x ∂(volume.restrict A), ∀ᶠ N in atTop, ∀ᶠ m in atTop, ∀ᶠ k in atTop, x ∈ E N m k := by
    rw [ae_restrict_iff' mA]
    filter_upwards [null_dirs hn] with x hx hA
    have arc : ∀ V : Set ℝ, IsOpen V → G x ∈ V →
        ∀ᶠ N : ℕ in atTop, ∀ φ : ℝ, |φ| ≤ 2 * Real.pi / ((N+1 : ℕ) : ℝ) → G (rot hn φ x) ∈ V := by
      intro V hV hG'
      have c : Continuous fun φ : ℝ => G (rot hn φ x) :=
        hG.continuous.comp ((rot_smooth hn).continuous.comp (by fun_prop : Continuous fun φ : ℝ => (φ, x)))
      have h2 : ∀ᶠ φ in 𝓝 (0:ℝ), G (rot hn φ x) ∈ V :=
        c.continuousAt.eventually (hV.mem_nhds (by simpa [rot_zero] using hG'))
      obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 h2
      have h3 : Tendsto (fun N : ℕ => 2 * Real.pi / ((N+1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp (tendsto_add_atTop_nat 1)
      filter_upwards [h3.eventually (gt_mem_nhds r0)] with N hN φ hφ
      exact hr (by rw [Real.dist_eq, sub_zero]; exact hφ.trans_lt hN)
    have rad : ∀ N m, (∀ k, ‖(Sm hn ρ G (N+1) (t (N+1)))^[k] x‖ = ‖x‖) →
        (0 < p (N+1) ((Sm hn ρ G (N+1) (t (N+1)))^[m] x) → ∀ᶠ k in atTop, ‖f N m k x‖ < 1) ∧
        (p (N+1) ((Sm hn ρ G (N+1) (t (N+1)))^[m] x) < 0 → ∀ᶠ k in atTop, 1 < ‖f N m k x‖) := by
      intro N m hm
      obtain ⟨t0, -, -, -, h4⟩ := ht (N+1) N.succ_pos
      exact radial_dyn hρ h1 (sp (N+1)).continuous (hp (N+1)) t0 h4 (by rw [hm]; exact hA.1) (by rw [hm]; exact hA.2)
    rcases lt_trichotomy (G x) 0 with h | h | h
    · filter_upwards [arc (Iio 0) isOpen_Iio h] with N hN
      obtain ⟨t0, -, -, h3, -⟩ := ht (N+1) N.succ_pos
      obtain ⟨q1, -, q2⟩ := angular_dyn hn hρ hG.continuous N.succ_pos t0 h3 hA.1 hA.2 (hx (N+1) N.succ_pos)
      filter_upwards [q2 hN] with m hm
      filter_upwards [(rad N m q1).2 hm] with k hk
      exact ⟨fun h' => absurd h' (not_lt.2 h.le), fun _ => hk⟩
    · exact Eventually.of_forall fun N => Eventually.of_forall fun m => Eventually.of_forall fun k =>
        ⟨fun h' => absurd h' (by rw [h]; exact lt_irrefl _), fun h' => absurd h' (by rw [h]; exact lt_irrefl _)⟩
    · filter_upwards [arc (Ioi 0) isOpen_Ioi h] with N hN
      obtain ⟨t0, -, -, h3, -⟩ := ht (N+1) N.succ_pos
      obtain ⟨q1, q2, -⟩ := angular_dyn hn hρ hG.continuous N.succ_pos t0 h3 hA.1 hA.2 (hx (N+1) N.succ_pos)
      filter_upwards [q2 hN] with m hm
      filter_upwards [(rad N m q1).1 hm] with k hk
      exact ⟨fun _ => hk, fun h' => absurd h' (not_lt.2 h.le)⟩
  obtain ⟨N, m, k, hh⟩ := select3 (volume.restrict A) mE good hδ
  obtain ⟨g, d⟩ := hf N m k
  refine ⟨f N m k, g, d, fun x hx => ?_, ?_⟩
  · have b0 := bmp_zero hρ hx
    have s1 : Sm hn ρ G (N+1) (t (N+1)) x = x := by unfold Sm; rw [b0]; simp [rot_zero]
    have s2 : Rm ρ (p (N+1)) (t (N+1)) x = x := by unfold Rm; rw [b0]; simp
    simp only [f, Function.comp]
    rw [Function.iterate_fixed s1, Function.iterate_fixed s2]
  · rw [Measure.restrict_apply (mE N m k).compl] at hh
    refine lt_of_le_of_lt (measure_mono ?_) hh
    rintro x ⟨hA, hx⟩
    exact ⟨hx, hA⟩

end JS

end PartD3

section PartE1

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

variable {n : ℕ}

abbrev Sp (n : ℕ) := sphere (0 : Space n) 1
noncomputable abbrev sg (n : ℕ) : Measure (Sp n) := (volume : Measure (Space n)).toSphere

lemma polar0 (hn : 0 < n) {F : Space n → ℝ} (hF : Integrable F) :
    ∫ x, F x = ∫ θ : Sp n, (∫ s in Ioi (0:ℝ), F (s • θ.1) * s ^ (n - 1)) ∂(sg n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have d : Module.finrank ℝ (Space n) = n := finrank_euclideanSpace_fin
  have mp := (volume : Measure (Space n)).measurePreserving_homeomorphUnitSphereProd
  rw [d] at mp
  let F' : Sp n × Ioi (0:ℝ) → ℝ := fun p => F (p.2.1 • p.1.1)
  have hc : ∀ x : ({(0 : Space n)}ᶜ : Set (Space n)), F' (homeomorphUnitSphereProd (Space n) x) = F x.1 := by
    intro x
    have hx : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp only [F', homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe]
    rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
  have i1 : Integrable F' ((sg n).prod (Measure.volumeIoiPow (n - 1))) := by
    rw [← mp.integrable_comp_emb (Homeomorph.measurableEmbedding _)]
    have : F' ∘ homeomorphUnitSphereProd (Space n) = F ∘ Subtype.val := funext hc
    rw [this, ← integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hF.integrableOn
  calc ∫ x, F x = ∫ x : ({(0 : Space n)}ᶜ : Set (Space n)), F x.1 ∂(volume.comap Subtype.val) := by
        rw [integral_subtype_comap (measurableSet_singleton _).compl fun x => F x, restrict_compl_singleton]
    _ = ∫ p, F' p ∂((sg n).prod (Measure.volumeIoiPow (n - 1))) := by
        rw [← mp.integral_comp (Homeomorph.measurableEmbedding _) F']
        exact integral_congr_ae (Eventually.of_forall fun x => (hc x).symm)
    _ = ∫ θ : Sp n, (∫ r, F' (θ, r) ∂(Measure.volumeIoiPow (n - 1))) ∂(sg n) := integral_prod _ i1
    _ = _ := by
        congr 1; funext θ
        simp only [Measure.volumeIoiPow, ENNReal.ofReal, F']
        rw [integral_withDensity_eq_integral_smul (by fun_prop),
          integral_subtype_comap measurableSet_Ioi (fun r : ℝ => (r ^ (n-1)).toNNReal • F (r • θ.1))]
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr : 0 < r := hr
        simp only [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hr.le _), smul_eq_mul]; ring

/-- Open annulus. -/
def Ann (n : ℕ) (a b : ℝ) : Set (Space n) := {y | a < ‖y‖ ∧ ‖y‖ < b}

lemma Ann_meas (a b : ℝ) : MeasurableSet (Ann n a b) :=
  (measurableSet_lt measurable_const measurable_norm).inter (measurableSet_lt measurable_norm measurable_const)

lemma Ann_open (a b : ℝ) : IsOpen (Ann n a b) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma cont_int {F : Space n → ℝ} (hF : Continuous F) {S : Set (Space n)} {b : ℝ} (hS : S ⊆ closedBall 0 b) :
    IntegrableOn F S :=
  (hF.continuousOn.integrableOn_compact (isCompact_closedBall 0 b)).mono_set hS

lemma Ann_sub (a b : ℝ) : Ann n a b ⊆ closedBall 0 b := fun y hy => by simpa using hy.2.le

/-- Mass of a ray segment. -/
noncomputable def rI (a b : ℝ) (F : Space n → ℝ) (x : Space n) : ℝ := ∫ s in Icc a b, F (s • x) * s ^ (n - 1)

lemma rI_smooth (a b : ℝ) {F : Space n → ℝ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (rI a b F) :=
  OMA.R_mo_115427_R2.param_smooth (A := fun q : Space n × ℝ => F (q.2 • q.1) * q.2 ^ (n - 1))
    isCompact_Icc (by fun_prop)

lemma rI_cont {F : Space n → ℝ} (hF : Continuous F) (x : Space n) :
    Continuous fun s : ℝ => F (s • x) * s ^ (n - 1) := by fun_prop

lemma rI_intOn {F : Space n → ℝ} (hF : Continuous F) (x : Space n) (a b : ℝ) :
    IntegrableOn (fun s : ℝ => F (s • x) * s ^ (n - 1)) (Icc a b) :=
  (rI_cont hF x).continuousOn.integrableOn_compact isCompact_Icc

lemma rI_split {F : Space n → ℝ} (hF : Continuous F) (x : Space n) {a b c : ℝ} (h1 : a ≤ b) (h2 : b ≤ c) :
    rI a c F x = rI a b F x + rI b c F x := by
  unfold rI
  simp only [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le h1, ← intervalIntegral.integral_of_le h2,
    ← intervalIntegral.integral_of_le (h1.trans h2)]
  exact (intervalIntegral.integral_add_adjacent_intervals ((rI_cont hF x).intervalIntegrable _ _)
    ((rI_cont hF x).intervalIntegrable _ _)).symm

lemma ray_eq (F : Space n → ℝ) (x : Space n) {r : ℝ} (hr : 0 ≤ r) : ray F x r = rI 0 r F x := by
  unfold ray rI; rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hr]

lemma polar (hn : 0 < n) {F : Space n → ℝ} (hF : Continuous F) {a b : ℝ} (ha : 0 ≤ a) :
    ∫ x in Ann n a b, F x = ∫ θ : Sp n, rI a b F θ.1 ∂(sg n) := by
  rw [← integral_indicator (Ann_meas a b), polar0 hn
    ((integrable_indicator_iff (Ann_meas a b)).2 (cont_int hF (Ann_sub a b)))]
  congr 1; funext θ
  have hθ : ‖θ.1‖ = 1 := by simp
  unfold rI
  rw [integral_Icc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioo]
  congr 1; funext s
  by_cases hs : s ∈ Ioo a b
  · have h0 : s ∈ Ioi (0:ℝ) := ha.trans_lt hs.1
    have h1 : s • θ.1 ∈ Ann n a b := by
      have : ‖s • θ.1‖ = s := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (le_of_lt h0)]
      exact ⟨by rw [this]; exact hs.1, by rw [this]; exact hs.2⟩
    rw [indicator_of_mem h0, indicator_of_mem hs, indicator_of_mem h1]
  · rw [indicator_of_notMem hs]
    by_cases h0 : s ∈ Ioi (0:ℝ)
    · have h1 : s • θ.1 ∉ Ann n a b := by
        have : ‖s • θ.1‖ = s := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (le_of_lt h0)]
        intro h; exact hs ⟨by rw [← this]; exact h.1, by rw [← this]; exact h.2⟩
      rw [indicator_of_mem h0, indicator_of_notMem h1, zero_mul]
    · rw [indicator_of_notMem h0]

lemma sph_int {F : Space n → ℝ} (hF : ContinuousOn F {y | y ≠ 0}) : Integrable (fun θ : Sp n => F θ.1) (sg n) := by
  have : Continuous fun θ : Sp n => F θ.1 :=
    hF.comp_continuous continuous_subtype_val fun θ => by
      have hθ : ‖θ.1‖ = 1 := by simp
      exact norm_ne_zero_iff.1 (by rw [hθ]; exact one_ne_zero)
  exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma ball_ann (hn : 0 < n) (F : Space n → ℝ) (b : ℝ) : ∫ x in ball 0 b, F x = ∫ x in Ann n 0 b, F x := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine setIntegral_congr_set ?_
  have h0 : ∀ᵐ x : Space n, x ≠ 0 := by
    rw [ae_iff]; simp
  filter_upwards [h0] with x hx
  apply propext
  show x ∈ ball 0 b ↔ x ∈ Ann n 0 b
  simp [Ann, hx]

/-- Change of variables by inversion. -/
lemma invI (hn : 0 < n) (F : Space n → ℝ) :
    ∫ y in {y : Space n | 1 < ‖y‖}, F y = ∫ z in ball 0 1, F (iv z) * (- J z) := by
  rw [ball_ann hn]
  have hi : iv '' (Ann n 0 1) = {y : Space n | 1 < ‖y‖} := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩
      show 1 < ‖iv z‖
      rw [norm_iv]; exact (one_lt_inv₀ hz.1).2 hz.2
    · intro hy
      have hy : 1 < ‖y‖ := hy
      refine ⟨iv y, ⟨?_, ?_⟩, iv_iv y⟩
      · rw [norm_iv]; positivity
      · rw [norm_iv]; exact inv_lt_one_of_one_lt₀ hy
  have ne : ∀ z ∈ Ann n 0 1, z ≠ 0 := fun z hz => norm_pos_iff.1 hz.1
  rw [← hi, integral_image_eq_integral_abs_det_fderiv_smul volume (Ann_meas 0 1)
    (fun x hx => ((sm_iv (ne x hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
    (fun a _ b _ hab => by rw [← iv_iv a, ← iv_iv b, hab])]
  refine setIntegral_congr_fun (Ann_meas 0 1) fun z hz => ?_
  have h1 : (fderiv ℝ iv z).det = J z := jac_iv (ne z hz)
  simp only [h1, abs_of_neg (J_neg (ne z hz)), smul_eq_mul, mul_comm]

lemma sphere_null : volume {y : Space n | ‖y‖ = 1} = 0 := by
  have : {y : Space n | ‖y‖ = 1} = sphere 0 1 := by ext; simp
  rw [this]; exact Measure.addHaar_sphere_of_ne_zero _ _ one_ne_zero

/-- Total mass. -/
lemma total (hn : 0 < n) {G H : Space n → ℝ} (h : Pair G H) :
    ∫ x, G x = (∫ x in ball 0 1, G x) - ∫ x in ball 0 1, H x := by
  have key : ∫ y in {y : Space n | 1 < ‖y‖}, G y = - ∫ x in ball 0 1, H x := by
    rw [invI hn, ← integral_neg]
    rw [ball_ann hn, ball_ann hn]
    refine setIntegral_congr_fun (Ann_meas 0 1) fun z hz => ?_
    simp only [h.link z (norm_pos_iff.1 hz.1)]; ring
  have m1 : MeasurableSet {y : Space n | 1 < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  have i1 : IntegrableOn G {y : Space n | 1 < ‖y‖} := by
    have hi : iv '' (Ann n 0 1) = {y : Space n | 1 < ‖y‖} := by
      ext y; constructor
      · rintro ⟨z, hz, rfl⟩
        show 1 < ‖iv z‖
        rw [norm_iv]; exact (one_lt_inv₀ hz.1).2 hz.2
      · intro hy
        have hy : 1 < ‖y‖ := hy
        refine ⟨iv y, ⟨?_, ?_⟩, iv_iv y⟩
        · rw [norm_iv]; positivity
        · rw [norm_iv]; exact inv_lt_one_of_one_lt₀ hy
    have ne : ∀ z ∈ Ann n 0 1, z ≠ 0 := fun z hz => norm_pos_iff.1 hz.1
    rw [← hi, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume (Ann_meas 0 1)
      (fun x hx => ((sm_iv (ne x hx)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt)
      (fun a _ b _ hab => by rw [← iv_iv a, ← iv_iv b, hab])]
    refine (cont_int h.sH.continuous.neg (Ann_sub 0 1)).congr_fun (fun z hz => ?_) (Ann_meas 0 1)
    have h1 : (fderiv ℝ iv z).det = J z := jac_iv (ne z hz)
    simp only [h1, abs_of_neg (J_neg (ne z hz)), smul_eq_mul, Pi.neg_apply]; rw [h.link z (ne z hz)]; ring
  have e : ({y : Space n | 1 < ‖y‖} ∪ ball 0 1 : Set (Space n)) =ᵐ[volume] univ := by
    have h0 : ∀ᵐ x : Space n, ‖x‖ ≠ 1 := by rw [ae_iff]; simpa using sphere_null
    filter_upwards [h0] with x hx
    apply propext
    show (x ∈ ({y : Space n | 1 < ‖y‖} ∪ ball 0 1 : Set (Space n))) ↔ x ∈ univ
    simp only [mem_union, mem_setOf_eq, mem_ball_zero_iff, mem_univ, iff_true]
    exact (lt_or_gt_of_ne hx).symm
  rw [← setIntegral_univ, ← setIntegral_congr_set e, setIntegral_union ?_ measurableSet_ball i1
    (cont_int h.sG.continuous ball_subset_closedBall), key]
  · ring
  · rw [Set.disjoint_left]; intro x hx hx'
    have : ‖x‖ < 1 := by simpa using hx'
    exact absurd hx (not_lt.2 this.le)

/-- Radial cutoff. -/
lemma radcut {a b δ : ℝ} (hab : a < b) (hδ : 0 < δ) :
    ∃ x : ℝ → ℝ, ∃ τ > 0, τ ≤ (b - a) / 8 ∧ ContDiff ℝ ∞ x ∧ (∀ s, 0 ≤ x s ∧ x s ≤ 1) ∧
      (∀ s, x s ≠ 0 → a + τ ≤ s ∧ s ≤ b - τ) ∧ (∀ s ∈ Ioo (a + 2 * τ) (b - 2 * τ), x s = 1) ∧
      ∫ s in Icc a b, (1 - x s) ≤ δ := by
  let τ := min (δ / 4) ((b - a) / 8)
  have t0 : 0 < τ := lt_min (by positivity) (by linarith)
  have t1 : τ ≤ δ / 4 := min_le_left _ _
  have t2 : τ ≤ (b - a) / 8 := min_le_right _ _
  let x : ℝ → ℝ := fun s => Real.smoothTransition ((s - a - τ) / τ) * Real.smoothTransition ((b - τ - s) / τ)
  have sx : ContDiff ℝ ∞ x :=
    (Real.smoothTransition.contDiff.comp ((((contDiff_id.sub contDiff_const).sub contDiff_const)).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1 := fun s =>
    ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  have one : ∀ s ∈ Icc (a + 2 * τ) (b - 2 * τ), x s = 1 := fun s hs => by
    simp only [x]
    rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
    · rw [le_div_iff₀ t0]; linarith [hs.2]
    · rw [le_div_iff₀ t0]; linarith [hs.1]
  refine ⟨x, τ, t0, t2, sx, bx, fun s hs => ?_, fun s hs => one s ⟨hs.1.le, hs.2.le⟩, ?_⟩
  · by_contra hc
    apply hs
    simp only [x]
    rw [not_and_or, not_le, not_le] at hc
    rcases hc with h | h
    · rw [Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) t0.le
    · rw [mul_comm, Real.smoothTransition.zero_of_nonpos, zero_mul]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) t0.le
  · have c : Continuous fun s => 1 - x s := continuous_const.sub sx.continuous
    have ii : ∀ u v : ℝ, IntervalIntegrable (fun s => 1 - x s) volume u v := fun u v => c.intervalIntegrable _ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
      ← intervalIntegral.integral_add_adjacent_intervals (ii a (a + 2 * τ)) (ii _ b),
      ← intervalIntegral.integral_add_adjacent_intervals (ii (a + 2 * τ) (b - 2 * τ)) (ii _ b)]
    have bd : ∀ s, |1 - x s| ≤ 1 := fun s => by rw [abs_le]; constructor <;> linarith [(bx s).1, (bx s).2]
    have i1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + 2 * τ) (f := fun s => 1 - x s)
      (C := 1) fun s _ => bd s
    have i3 := intervalIntegral.norm_integral_le_of_norm_le_const (a := b - 2 * τ) (b := b) (f := fun s => 1 - x s)
      (C := 1) fun s _ => bd s
    have i2 : ∫ s in (a + 2 * τ)..(b - 2 * τ), (1 - x s) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0)]
      · simp
      · intro s hs
        rw [uIcc_of_le (by linarith)] at hs
        simp only [one s hs, sub_self]
    rw [i2]
    rw [show a + 2 * τ - a = 2 * τ by ring, abs_of_pos (by linarith)] at i1
    rw [show b - (b - 2 * τ) = 2 * τ by ring, abs_of_pos (by linarith)] at i3
    have := le_abs_self (∫ s in a..(a + 2 * τ), (1 - x s))
    have := le_abs_self (∫ s in (b - 2 * τ)..b, (1 - x s))
    rw [Real.norm_eq_abs] at i1 i3
    linarith

lemma radcut_smooth {a b τ : ℝ} (ha : 0 ≤ a) (t0 : 0 < τ) {x : ℝ → ℝ} (sx : ContDiff ℝ ∞ x)
    (h : ∀ s, x s ≠ 0 → a + τ ≤ s ∧ s ≤ b - τ) : ContDiff ℝ ∞ (fun y : Space n => x ‖y‖) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · have : (fun y : Space n => x ‖y‖) =ᶠ[𝓝 y] fun _ => 0 := by
      subst hy
      filter_upwards [ball_mem_nhds (0 : Space n) t0] with z hz
      by_contra hc
      have := (h _ hc).1
      have hz : ‖z‖ < τ := by simpa using hz
      linarith
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact sx.contDiffAt.comp y (contDiffAt_norm ℝ hy)

end JS

end PartE1

section PartE2

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

variable {n : ℕ}

structure St (ρ : ℝ) (G H : Space n → ℝ) : Prop where
  pair : Pair G H
  posG : ∀ y, ‖y‖ ≤ ρ → 0 < G y
  posH : ∀ y, ‖y‖ ≤ ρ → 0 < H y
  bal : ∫ x in ball 0 1, G x = ∫ x in ball 0 1, H x

lemma St.symm {ρ : ℝ} {G H : Space n → ℝ} (h : St ρ G H) : St ρ H G :=
  ⟨h.pair.symm, h.posH, h.posG, h.bal.symm⟩

lemma push_bal (hn : 0 < n) {G H H' : Space n → ℝ} {U : Set (Space n)} {f g : Space n → Space n} (d : Dif U f g)
    (h : Pair G H) (h' : Pair (push G g) H') (b : ∫ x in ball 0 1, G x = ∫ x in ball 0 1, H x) :
    ∫ x in ball 0 1, push G g x = ∫ x in ball 0 1, H' x := by
  have h1 := total hn h
  have h2 := total hn h'
  have h3 := integral_push d G MeasurableSet.univ
  simp only [preimage_univ, Measure.restrict_univ] at h3
  have h4 : ∫ x, push G g x = ∫ x, G x := h3
  rw [b, sub_self] at h1
  linarith

/-- An integral supported on a small set. -/
lemma small_int {F : Space n → ℝ} (hF : Continuous F) {S T : Set (Space n)} (hS : MeasurableSet S)
    {b C : ℝ} (hT : MeasurableSet T) (hTb : T ⊆ closedBall 0 b)
    (h0 : ∀ x ∈ S, x ∉ T → F x = 0) (hC : ∀ x ∈ T, |F x| ≤ C) :
    ∫ x in S, F x ≤ C * volume.real T := by
  have fin : volume T < ⊤ := (measure_mono hTb).trans_lt (isCompact_closedBall _ _).measure_lt_top
  have C0 : 0 ≤ C * volume.real T := by
    by_cases hne : T.Nonempty
    · obtain ⟨x, hx⟩ := hne
      exact mul_nonneg ((abs_nonneg _).trans (hC x hx)) measureReal_nonneg
    · rw [not_nonempty_iff_eq_empty.1 hne]; simp
  have e : ∫ x in S, F x = ∫ x in S ∩ T, F x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS inter_subset_left fun x hx =>
      h0 x hx.1 fun ht => hx.2 ⟨hx.1, ht⟩
  rw [e]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := F) (s := S ∩ T) (C := C)
    ((measure_mono inter_subset_right).trans_lt fin) fun x hx => hC x hx.2
  refine (le_abs_self _).trans (this.trans ?_)
  by_cases hne : T.Nonempty
  · obtain ⟨x, hx⟩ := hne
    exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right fin.ne) ((abs_nonneg _).trans (hC x hx))
  · rw [not_nonempty_iff_eq_empty.1 hne]; simp

lemma comb_app (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) {G H : Space n → ℝ} (s : St ρ G H) {η : ℝ}
    (hη : 0 < η) :
    ∃ G' H', St (ρ / 4) G' H' ∧ (∀ y, ‖y‖ ≤ ρ / 4 → G' y = G y ∧ H' y = H y) ∧
      ∫ x in ball 0 1, max (- G' x) 0 ≤ η ∧ ∫ x in ball 0 1, max (- H' x) 0 ≤ η ∧ (Rz G' → Rz G) := by
  have hn0 : 0 < n := by omega
  have cG := s.pair.sG.continuous
  obtain ⟨C, hC⟩ := (annulus_compact (n := n) ρ ρ⁻¹).exists_bound_of_continuousOn cG.continuousOn
  have C0 : 0 < |C| + 1 := by positivity
  let A : Set (Space n) := {x | ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹}
  obtain ⟨f, g, d, hoff, hbad⟩ := comb hn s.pair.sG hρ h1 (δ := ENNReal.ofReal (η / (|C| + 1)))
    (ENNReal.ofReal_pos.2 (by positivity))
  set T : Set (Space n) := {x | (ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹) ∧ ¬ ((0 < G x → ‖f x‖ < 1) ∧ (G x < 0 → 1 < ‖f x‖))} with hT
  have mT : MeasurableSet T := by
    have c1 : Measurable fun x => ‖f x‖ := d.sf.continuous.norm.measurable
    have c2 : Measurable G := cG.measurable
    have e : T = {x | ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹} ∩
        (({x | 0 < G x}ᶜ ∪ {x | ‖f x‖ < 1}) ∩ ({x | G x < 0}ᶜ ∪ {x | 1 < ‖f x‖}))ᶜ := by
      ext x; simp only [hT, mem_setOf_eq, mem_inter_iff, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]
    exact (Ann_meas _ _).inter (((measurableSet_lt measurable_const c2).compl.union
      (measurableSet_lt c1 measurable_const)).inter
      ((measurableSet_lt c2 measurable_const).compl.union (measurableSet_lt measurable_const c1))).compl
  have Tb : T ⊆ closedBall 0 ρ⁻¹ := fun x hx => by simpa using hx.1.2.le
  have CT : ∀ x ∈ T, |G x| ≤ |C| + 1 := fun x hx =>
    (hC x ⟨hx.1.1.le, hx.1.2.le⟩).trans ((le_abs_self C).trans (by linarith))
  have vT : (|C| + 1) * volume.real T ≤ η := by
    have : volume.real T ≤ η / (|C| + 1) := by
      rw [measureReal_def]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbad.le
    calc (|C| + 1) * volume.real T ≤ (|C| + 1) * (η / (|C| + 1)) := mul_le_mul_of_nonneg_left this C0.le
      _ = η := by field_simp
  have R0 : 0 < (ρ / 2)⁻¹ := by positivity
  have ri : 1 < ρ⁻¹ := (one_lt_inv₀ hρ).2 h1
  have d' : Dif (ball 0 (ρ / 2)⁻¹) f g := d.mono fun y hy => by simpa using hy.2
  obtain ⟨H', p, eH, rz⟩ := pull R0 d' s.pair
  rw [inv_inv] at eH
  have eG : ∀ y, ‖y‖ ≤ ρ / 2 → push G g y = G y := fun y hy =>
    push_eq_off d fun h => absurd h.1 (not_lt.2 hy)
  have max_push : ∀ (F : ℝ → ℝ), (∀ a c, 0 ≤ c → F (a * c) = F a * c) → ∀ y, F (push G g y) = F (G (g y)) * jac g y :=
    fun F hF y => hF _ _ (d.posg y).le
  have hm1 : ∀ a c : ℝ, 0 ≤ c → max (-(a * c)) 0 = max (-a) 0 * c := fun a c hc => by
    rw [max_mul_of_nonneg _ _ hc]; simp
  have hm2 : ∀ a c : ℝ, 0 ≤ c → max (a * c) 0 = max a 0 * c := fun a c hc => by
    rw [max_mul_of_nonneg _ _ hc]; simp
  refine ⟨push G g, H', ⟨p, ?_, ?_, push_bal hn0 d s.pair p s.bal⟩, ?_, ?_, ?_, rz⟩
  · intro y hy; rw [eG y (by linarith)]; exact s.posG y (by linarith)
  · intro y hy; rw [eH y (by linarith)]; exact s.posH y (by linarith)
  · intro y hy; exact ⟨eG y (by linarith), eH y (by linarith)⟩
  · have e1 : ∫ x in ball 0 1, max (- push G g x) 0 = ∫ x in f ⁻¹' ball 0 1, max (- G x) 0 := by
      rw [← integral_push d (fun x => max (- G x) 0) measurableSet_ball]
      exact integral_congr_ae (Eventually.of_forall fun y => max_push (fun a => max (-a) 0) hm1 y)
    rw [e1]
    refine (small_int (F := fun x => max (- G x) 0) (T := T) (b := ρ⁻¹) (C := |C| + 1) (cG.neg.max continuous_const)
      (d.sf.continuous.measurable measurableSet_ball) mT Tb ?_ ?_).trans vT
    · intro x hx hxT
      have hx : ‖f x‖ < 1 := by simpa using hx
      apply max_eq_right
      by_contra hc
      have hG : G x < 0 := by have := not_le.1 hc; linarith
      by_cases hA : ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹
      · exact hxT ⟨hA, fun h => absurd (h.2 hG) (not_lt.2 hx.le)⟩
      · rw [not_and_or, not_lt, not_lt] at hA
        rcases hA with h | h
        · linarith [s.posG x h]
        · rw [hoff x (Or.inr h)] at hx; linarith
    · intro x hx
      refine (abs_max_le_max_abs_abs).trans ?_
      rw [abs_neg, abs_zero, max_eq_left (abs_nonneg _)]; exact CT x hx
  · have e0 : ∫ x in ball 0 1, max (- H' x) 0 = ∫ y in {y : Space n | 1 < ‖y‖}, max (push G g y) 0 := by
      rw [invI hn0, ball_ann hn0, ball_ann hn0]
      refine setIntegral_congr_fun (Ann_meas 0 1) fun z hz => ?_
      have hz0 := norm_pos_iff.1 hz.1
      simp only [p.link z hz0]
      rw [← hm2 _ _ (by linarith [J_neg hz0])]; congr 1; ring
    have m1 : MeasurableSet {y : Space n | 1 < ‖y‖} := measurableSet_lt measurable_const measurable_norm
    have e1 : ∫ y in {y : Space n | 1 < ‖y‖}, max (push G g y) 0 =
        ∫ x in f ⁻¹' {y : Space n | 1 < ‖y‖}, max (G x) 0 := by
      rw [← integral_push d (fun x => max (G x) 0) m1]
      exact integral_congr_ae (Eventually.of_forall fun y => max_push (fun a => max a 0) hm2 y)
    rw [e0, e1]
    refine (small_int (F := fun x => max (G x) 0) (T := T) (b := ρ⁻¹) (C := |C| + 1) (cG.max continuous_const)
      (d.sf.continuous.measurable m1) mT Tb ?_ ?_).trans vT
    · intro x hx hxT
      have hx : 1 < ‖f x‖ := hx
      apply max_eq_right
      by_contra hc
      have hG : 0 < G x := not_le.1 hc
      by_cases hA : ρ < ‖x‖ ∧ ‖x‖ < ρ⁻¹
      · exact hxT ⟨hA, fun h => absurd (h.1 hG) (not_lt.2 hx.le)⟩
      · rw [not_and_or, not_lt, not_lt] at hA
        rcases hA with h | h
        · rw [hoff x (Or.inl h)] at hx; linarith
        · have hx0 : x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)
          have h3 := s.pair.symm.link x hx0
          have h4 := s.posH (iv x) (by rw [norm_iv]; exact inv_le_of_inv_le₀ hρ h)
          have h5 := mul_neg_of_pos_of_neg h4 (J_neg hx0)
          linarith
    · intro x hx
      refine (abs_max_le_max_abs_abs).trans ?_
      rw [abs_zero, max_eq_left (abs_nonneg _)]; exact CT x hx

lemma Ann_conn (hn : 2 ≤ n) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : IsConnected (Ann n a b) := by
  have r : 1 < Module.rank ℝ (Space n) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast (by omega : 1 < n)
  have c1 : IsConnected (sphere (0 : Space n) 1) := isConnected_sphere r 0 zero_le_one
  have c2 := (isConnected_Ioo hab).prod c1
  have e : Ann n a b = (fun p : ℝ × Space n => p.1 • p.2) '' (Ioo a b ×ˢ sphere 0 1) := by
    ext y; constructor
    · intro hy
      have : ‖y‖ ≠ 0 := (ha.trans_lt hy.1).ne'
      refine ⟨(‖y‖, ‖y‖⁻¹ • y), ⟨hy, ?_⟩, ?_⟩
      · simp [norm_smul, this]
      · simp only [smul_smul]; rw [mul_inv_cancel₀ this, one_smul]
    · rintro ⟨⟨s, θ⟩, ⟨hs, hθ⟩, rfl⟩
      have hs : a < s ∧ s < b := hs
      have hθ : ‖θ‖ = 1 := by simpa using hθ
      have : ‖s • θ‖ = s := by rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (ha.trans hs.1.le)]
      exact ⟨by simp only [this]; exact hs.1, by simp only [this]; exact hs.2⟩
  rw [e]; exact c2.image _ (by fun_prop)

/-- Making a nearly positive density nearly radial. -/
lemma unif (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) {G : Space n → ℝ} (sG : ContDiff ℝ ∞ G)
    {χ : Space n → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ0 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) {K : Set (Space n)} (cK : IsCompact K)
    (hK : K ⊆ Ann n ρ 1) (χK : ∀ y ∉ K, χ y = 0) (χp : 0 < ∫ x in Ann n ρ 1, χ x) {η : ℝ} (hη : 0 < η)
    (neg : ∫ x in ball 0 1, max (- G x) 0 ≤ η) (rest : ∫ x in Ann n ρ 1, (1 - χ x) * (|G x| + 1) ≤ η) :
    ∃ f g, Dif (Ann n ρ 1) f g ∧ ∃ c, 0 ≤ c ∧ ∫ x in Ann n ρ 1, |push G g x - c * χ x| ≤ 4 * η := by
  set A := Ann n ρ 1 with hA
  have mA : MeasurableSet A := Ann_meas _ _
  have Ab : A ⊆ closedBall 0 1 := Ann_sub _ _
  have fA : volume A ≠ ⊤ := ((measure_mono Ab).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne
  have ne : A.Nonempty := by
    by_contra hc; rw [not_nonempty_iff_eq_empty.1 hc] at χp; simp at χp
  have hρ1 : ρ < 1 := by obtain ⟨x, hx⟩ := ne; exact hx.1.trans hx.2
  obtain ⟨κ, k0, k1, k2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ κ * volume.real A ≤ η := by
    refine ⟨min 1 (η / (volume.real A + 1)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    calc _ ≤ η / (volume.real A + 1) * (volume.real A + 1) :=
          mul_le_mul (min_le_right _ _) (by linarith) measureReal_nonneg (by positivity)
      _ = η := by field_simp
  let P : Space n → ℝ := fun x => Real.sqrt (G x ^ 2 + κ ^ 2)
  have sP : ContDiff ℝ ∞ P := (((sG.pow 2).add contDiff_const)).sqrt fun x => by positivity
  have P1 : ∀ x, κ ≤ P x := fun x => Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (G x)])
  have P2 : ∀ x, |G x| ≤ P x := fun x => Real.abs_le_sqrt (by nlinarith [sq_nonneg κ])
  have P3 : ∀ x, P x ≤ |G x| + κ := fun x => by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := mul_nonneg (abs_nonneg (G x)) k0.le
    nlinarith [sq_abs (G x)]
  have iC : ∀ {F : Space n → ℝ}, Continuous F → IntegrableOn F A := fun hF => cont_int hF Ab
  let c := (∫ x in A, χ x * P x) / ∫ x in A, χ x
  have cp : 0 < c := by
    refine div_pos ?_ χp
    calc 0 < κ * ∫ x in A, χ x := mul_pos k0 χp
      _ = ∫ x in A, κ * χ x := (integral_const_mul _ _).symm
      _ ≤ ∫ x in A, χ x * P x := by
        refine setIntegral_mono_on (iC (continuous_const.mul sχ.continuous)) (iC (sχ.continuous.mul sP.continuous)) mA
          fun x _ => ?_
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left (P1 x) (χ0 x).1
  let Q : Space n → ℝ := fun x => (1 - χ x) * P x + c * χ x
  have sQ : ContDiff ℝ ∞ Q := ((contDiff_const.sub sχ).mul sP).add (contDiff_const.mul sχ)
  have Q1 : ∀ x, min κ c ≤ Q x := fun x => by
    have h1 := (χ0 x).1
    have h2 := (χ0 x).2
    have h3 : (1 - χ x) * min κ c ≤ (1 - χ x) * P x :=
      mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (P1 x)) (by linarith)
    have h4 : χ x * min κ c ≤ χ x * c := mul_le_mul_of_nonneg_left (min_le_right _ _) h1
    simp only [Q]; nlinarith
  have bal : ∫ x in A, (Q x - P x) = 0 := by
    have : ∀ x, Q x - P x = c * χ x - χ x * P x := fun x => by simp only [Q]; ring
    simp_rw [this]
    rw [integral_sub (iC (F := fun x => c * χ x) (continuous_const.mul sχ.continuous))
      (iC (F := fun x => χ x * P x) (sχ.continuous.mul sP.continuous)), integral_const_mul]
    simp only [c]; rw [div_mul_cancel₀ _ χp.ne', sub_self]
  obtain ⟨f, g, d, e⟩ := moser sP sQ (lt_min k0 cp) (fun x => (min_le_left _ _).trans (P1 x)) Q1
    (Ann_open ρ 1) (Ann_conn hn hρ.le hρ1) cK hK (fun x hx => by simp only [Q, χK x hx]; ring) bal
  refine ⟨f, g, d, c, cp.le, ?_⟩
  have pre : f ⁻¹' A = A := by ext x; exact d.mem_iff x
  have pQ : ∀ y, P (g y) * jac g y = Q y := fun y => by
    rw [e (g y), d.fg, mul_assoc, d.jac_mul, mul_one]
  have b1 : ∫ y in A, |G (g y) - P (g y)| * jac g y ≤ 3 * η := by
    rw [integral_push d (fun x => |G x - P x|) mA, pre]
    have b2 : ∫ x in A, |G x - P x| ≤ ∫ x in A, (κ + 2 * max (- G x) 0) := by
      refine setIntegral_mono_on (iC (sG.continuous.sub sP.continuous).abs)
        (iC (continuous_const.add (continuous_const.mul (sG.continuous.neg.max continuous_const)))) mA fun x _ => ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith [P2 x, le_abs_self (G x)])]
      have := P3 x
      rcases le_total 0 (G x) with h | h
      · rw [abs_of_nonneg h] at this; rw [max_eq_right (by linarith)]; linarith
      · rw [abs_of_nonpos h] at this; rw [max_eq_left (by linarith)]; linarith
    rw [integral_add (iC (F := fun _ => κ) continuous_const) (iC (F := fun x => 2 * max (- G x) 0)
      (continuous_const.mul (sG.continuous.neg.max continuous_const))),
      integral_const_mul] at b2
    have b3 : ∫ x in A, max (- G x) 0 ≤ ∫ x in ball 0 1, max (- G x) 0 := by
      refine setIntegral_mono_set (cont_int (sG.continuous.neg.max continuous_const) ball_subset_closedBall)
        (Eventually.of_forall fun x => le_max_right _ _) (Eventually.of_forall fun x hx => ?_)
      have hx : x ∈ A := hx
      show x ∈ ball 0 1
      simpa using hx.2
    have b4 : ∫ _x in A, κ = κ * volume.real A := by simp [mul_comm]
    rw [b4] at b2; linarith
  have b5 : ∫ x in A, (1 - χ x) * P x ≤ η := by
    refine le_trans (setIntegral_mono_on (iC ((continuous_const.sub sχ.continuous).mul sP.continuous))
      (iC ((continuous_const.sub sχ.continuous).mul (sG.continuous.abs.add continuous_const))) mA fun x _ => ?_) rest
    exact mul_le_mul_of_nonneg_left ((P3 x).trans (add_le_add le_rfl k1)) (sub_nonneg.2 (χ0 x).2)
  have cg := d.sg.continuous
  have cj := continuous_jac d.sg
  have c1 : Continuous fun y => |G (g y) - P (g y)| * jac g y :=
    ((sG.continuous.comp cg).sub (sP.continuous.comp cg)).abs.mul cj
  have c2 : Continuous fun x => (1 - χ x) * P x := (continuous_const.sub sχ.continuous).mul sP.continuous
  have fin : ∫ x in A, |push G g x - c * χ x| ≤ ∫ y in A, (|G (g y) - P (g y)| * jac g y + (1 - χ y) * P y) := by
    refine setIntegral_mono_on (iC ((push_smooth d sG).continuous.sub (continuous_const.mul sχ.continuous)).abs)
      (iC (c1.add c2)) mA fun y _ => ?_
    have h1 : push G g y - c * χ y = (G (g y) - P (g y)) * jac g y + (1 - χ y) * P y := by
      unfold push; have := pQ y; simp only [Q] at this; linarith
    rw [h1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (d.posg y), abs_of_nonneg (mul_nonneg (by linarith [(χ0 y).2]) (k0.le.trans (P1 y)))]
  rw [integral_add (iC c1) (iC c2)] at fin
  linarith

/-- Redistribution of mass in a small ball where the density is positive. -/
lemma cap (hn : 0 < n) {r ρ : ℝ} (r0 : 0 < r) (hr : r < ρ) {G : Space n → ℝ} (sG : ContDiff ℝ ∞ G)
    (pG : ∀ y, ‖y‖ ≤ ρ → 0 < G y) {χ b : Space n → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ0 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1)
    {K : Set (Space n)} (cK : IsCompact K) (hK : K ⊆ ball 0 r) (χK : ∀ y ∉ K, χ y = 0)
    (sb : ContDiff ℝ ∞ fun y => χ y * b y) (b0 : ∀ y, χ y ≠ 0 → 0 < b y)
    (bal : ∫ x in ball 0 ρ, χ x * G x = ∫ x in ball 0 ρ, χ x * b x) :
    ∃ f g, Dif (ball 0 r) f g ∧ ∀ y, push G g y = (1 - χ y) * G y + χ y * b y := by
  let h : ContDiffBump (0 : Space n) := ⟨r, ρ, r0, hr⟩
  have sh : ContDiff ℝ ∞ h := h.contDiff
  have h1 : ∀ y, ‖y‖ ≤ r → h y = 1 := fun y hy => h.one_of_mem_closedBall (by simpa using hy)
  have h2 : ∀ y, ρ ≤ ‖y‖ → h y = 0 := fun y hy => h.zero_of_le_dist (by simpa using hy)
  let P : Space n → ℝ := fun y => h y * G y + (1 - h y)
  let Q : Space n → ℝ := fun y => P y + (χ y * b y - χ y * G y)
  have sP : ContDiff ℝ ∞ P := (sh.mul sG).add (contDiff_const.sub sh)
  have sQ : ContDiff ℝ ∞ Q := sP.add (sb.sub (sχ.mul sG))
  have Pp : ∀ y, 0 < P y := fun y => by
    rcases le_or_gt ‖y‖ ρ with hy | hy
    · have a1 := pG y hy
      have a2 := h.nonneg (x := y)
      have a3 := h.le_one (x := y)
      simp only [P]
      rcases eq_or_lt_of_le a2 with h0 | h0
      · rw [← h0]; norm_num
      · have := mul_pos h0 a1; linarith
    · simp only [P, h2 y hy.le]; norm_num
  have cχ : ∀ y, χ y ≠ 0 → ‖y‖ < r := fun y hy => by
    by_contra hc
    exact hy (χK y fun hk => hc (by simpa using hK hk))
  have PG : ∀ y, ‖y‖ ≤ r → P y = G y := fun y hy => by simp only [P, h1 y hy]; ring
  have Qp : ∀ y, 0 < Q y := fun y => by
    by_cases hy : χ y = 0
    · simp only [Q, hy]; simpa using Pp y
    · have a1 := cχ y hy
      have a2 := b0 y hy
      have a3 := pG y (a1.le.trans hr.le)
      simp only [Q]; rw [PG y a1.le]
      have a4 : 0 < χ y := lt_of_le_of_ne (χ0 y).1 (Ne.symm hy)
      have a5 := mul_pos a4 a2
      have a6 := mul_nonneg (sub_nonneg.2 (χ0 y).2) a3.le
      nlinarith
  have low : ∀ F : Space n → ℝ, Continuous F → (∀ y, 0 < F y) → (∀ y, ρ ≤ ‖y‖ → F y = 1) →
      ∃ d > 0, ∀ y, d ≤ F y := by
    intro F cF hF h3
    obtain ⟨m, -, hm⟩ := (isCompact_closedBall (0 : Space n) ρ).exists_isMinOn
      ⟨0, by simpa using (r0.trans hr).le⟩ cF.continuousOn
    refine ⟨min (F m) 1, lt_min (hF m) one_pos, fun y => ?_⟩
    rcases le_or_gt ‖y‖ ρ with hy | hy
    · exact (min_le_left _ _).trans (hm (by simpa using hy))
    · rw [h3 y hy.le]; exact min_le_right _ _
  have Pout : ∀ y, ρ ≤ ‖y‖ → P y = 1 := fun y hy => by simp only [P, h2 y hy]; ring
  have χout : ∀ y, r ≤ ‖y‖ → χ y = 0 := fun y hy => by by_contra hc; linarith [cχ y hc]
  obtain ⟨d1, d10, d1P⟩ := low P sP.continuous Pp Pout
  obtain ⟨d2, d20, d2Q⟩ := low Q sQ.continuous Qp fun y hy => by
    simp only [Q, Pout y hy, χout y (hr.le.trans hy)]; ring
  have bal' : ∫ x in ball 0 r, (Q x - P x) = 0 := by
    have e1 : ∀ F : Space n → ℝ, (∀ y, r ≤ ‖y‖ → F y = 0) → ∫ x in ball 0 r, F x = ∫ x in ball 0 ρ, F x := by
      intro F hF
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_ball (ball_subset_ball hr.le)
        fun x hx => hF x ?_).symm
      simpa using hx.2
    rw [e1 _ fun y hy => by simp only [Q, χout y hy]; ring]
    have : ∀ x, Q x - P x = χ x * b x - χ x * G x := fun x => by simp only [Q]; ring
    simp_rw [this]
    rw [integral_sub (cont_int sb.continuous ball_subset_closedBall)
      (cont_int (F := fun x => χ x * G x) (sχ.mul sG).continuous ball_subset_closedBall), bal, sub_self]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨f, g, d, e⟩ := moser sP sQ (lt_min d10 d20) (fun x => (min_le_left _ _).trans (d1P x))
    (fun x => (min_le_right _ _).trans (d2Q x)) isOpen_ball
    ((convex_ball (0 : Space n) r).isConnected ⟨0, by simpa using r0⟩) cK hK
    (fun x hx => by simp only [Q, χK x hx]; ring) bal'
  refine ⟨f, g, d, fun y => ?_⟩
  by_cases hy : y ∈ ball (0 : Space n) r
  · have hg : g y ∈ ball (0 : Space n) r := (d.symm.mem_iff y).2 hy
    have a1 := e (g y)
    rw [d.fg, PG _ (by simpa using (mem_ball_zero_iff.1 hg).le)] at a1
    unfold push
    rw [a1, mul_assoc, d.jac_mul, mul_one]
    simp only [Q]; rw [PG y (mem_ball_zero_iff.1 hy).le]; ring
  · rw [push_eq_off d hy, χout y (by simpa using hy)]; ring

end JS

end PartE2

section PartE3

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

variable {n : ℕ}

lemma nsm {θ : Space n} (h : ‖θ‖ = 1) {s : ℝ} (hs : 0 ≤ s) : ‖s • θ‖ = s := by
  rw [norm_smul, h, mul_one, Real.norm_of_nonneg hs]

lemma rI_mono {F F' : Space n → ℝ} (hF : Continuous F) (hF' : Continuous F') {θ : Space n} (hθ : ‖θ‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ y, a ≤ ‖y‖ → ‖y‖ ≤ b → F y ≤ F' y) : rI a b F θ ≤ rI a b F' θ := by
  refine setIntegral_mono_on (rI_intOn hF θ a b) (rI_intOn hF' θ a b) measurableSet_Icc fun s hs => ?_
  have s0 := ha.trans hs.1
  exact mul_le_mul_of_nonneg_right (h _ (by rw [nsm hθ s0]; exact hs.1) (by rw [nsm hθ s0]; exact hs.2))
    (pow_nonneg s0 _)

lemma rI_congr {F F' : Space n → ℝ} {θ : Space n} (hθ : ‖θ‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ y, a < ‖y‖ → ‖y‖ < b → F y = F' y) : rI a b F θ = rI a b F' θ := by
  unfold rI
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have s0 := ha.trans hs.1.le
  rw [h _ (by rw [nsm hθ s0]; exact hs.1) (by rw [nsm hθ s0]; exact hs.2)]

lemma rI_add {F F' : Space n → ℝ} (hF : Continuous F) (hF' : Continuous F') (θ : Space n) (a b : ℝ) :
    rI a b (fun y => F y + F' y) θ = rI a b F θ + rI a b F' θ := by
  unfold rI
  rw [← integral_add (rI_intOn hF θ a b) (rI_intOn hF' θ a b)]
  congr 1; funext s; ring

lemma rI_smul (c : ℝ) (F : Space n → ℝ) (θ : Space n) (a b : ℝ) :
    rI a b (fun y => c * F y) θ = c * rI a b F θ := by
  unfold rI; rw [← integral_const_mul]; congr 1; funext s; ring

/-- Radial weight. -/
noncomputable def wt (n : ℕ) (a b : ℝ) (x : ℝ → ℝ) : ℝ := ∫ s in Icc a b, x s * s ^ (n - 1)

lemma rI_rad (x : ℝ → ℝ) {p : Space n → ℝ} {θ : Space n} (hθ : ‖θ‖ = 1) {a b : ℝ} (ha : 0 ≤ a)
    (hp : ∀ s : ℝ, 0 < s → p (s • θ) = p θ) :
    rI a b (fun y => x ‖y‖ * p y) θ = wt n a b x * p θ := by
  unfold rI wt
  rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have s0 := ha.trans_lt hs.1
  simp only [nsm hθ s0.le, hp s s0]; ring

lemma rI_rad1 (x : ℝ → ℝ) {θ : Space n} (hθ : ‖θ‖ = 1) {a b : ℝ} (ha : 0 ≤ a) :
    rI a b (fun y => x ‖y‖) θ = wt n a b x := by
  have := rI_rad x (p := fun _ : Space n => 1) hθ (a := a) (b := b) ha (fun _ _ => rfl)
  simpa using this

lemma rI_abs {F E : Space n → ℝ} (hF : Continuous F) (hE : Continuous E) {θ : Space n} (hθ : ‖θ‖ = 1)
    {a b : ℝ} (ha : 0 ≤ a) (h : ∀ y, |F y| ≤ E y) : |rI a b F θ| ≤ rI a b E θ := by
  rw [abs_le]
  constructor
  · have := rI_mono (hE.neg) hF hθ (b := b) ha fun y _ _ => (abs_le.1 (h y)).1
    have e : rI a b (-E) θ = - rI a b E θ := by
      have := rI_smul (-1) E θ a b
      have e2 : (-E) = fun y => -1 * E y := by funext y; simp
      rw [e2, this]; ring
    rwa [e] at this
  · exact rI_mono hF hE hθ ha fun y _ _ => (abs_le.1 (h y)).2

lemma rI_sub_mono {E : Space n → ℝ} (hE : Continuous E) {θ : Space n} (hθ : ‖θ‖ = 1)
    {a a' b b' : ℝ} (ha : 0 ≤ a) (h1 : a ≤ a') (h2 : b' ≤ b) (h : ∀ y, 0 ≤ E y) : rI a' b' E θ ≤ rI a b E θ := by
  refine setIntegral_mono_set (rI_intOn hE θ a b) ?_ (Eventually.of_forall fun s hs => ?_)
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact mul_nonneg (h _) (pow_nonneg (ha.trans hs.1) _)
  · have hs : a' ≤ s ∧ s ≤ b' := hs
    exact (⟨h1.trans hs.1, hs.2.trans h2⟩ : a ≤ s ∧ s ≤ b)

lemma rI_pos {F : Space n → ℝ} (hF : Continuous F) {θ : Space n} (hθ : ‖θ‖ = 1) {r ρ : ℝ} (hr : 0 < r)
    (h2 : r ≤ ρ) (h : ∀ y, ‖y‖ ≤ ρ → 0 < F y) : 0 < rI 0 r F θ := by
  unfold rI
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr.le]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on ((rI_cont hF θ).intervalIntegrable _ _) (fun s hs => ?_) hr
  exact mul_pos (h _ (by rw [nsm hθ hs.1.le]; exact hs.2.le.trans h2)) (pow_pos hs.1 _)

/-- Direction. -/
noncomputable def dr (y : Space n) : Space n := ‖y‖⁻¹ • y

lemma dr_unit {θ : Space n} (h : ‖θ‖ = 1) : dr θ = θ := by unfold dr; rw [h]; simp

lemma dr_smul {y : Space n} {s : ℝ} (hs : 0 < s) : dr (s • y) = dr y := by
  unfold dr; rw [norm_smul, Real.norm_of_nonneg hs.le, smul_smul, mul_inv]
  congr 1; field_simp

lemma dr_norm {y : Space n} (hy : y ≠ 0) : ‖dr y‖ = 1 := by
  unfold dr; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

lemma dr_smooth {y : Space n} (hy : y ≠ 0) : ContDiffAt ℝ ∞ (dr (n := n)) y :=
  ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id

lemma rad_mul_smooth {x : ℝ → ℝ} {p : Space n → ℝ} {τ : ℝ} (t0 : 0 < τ) (sx : ContDiff ℝ ∞ (fun y : Space n => x ‖y‖))
    (h : ∀ s, x s ≠ 0 → τ ≤ s) (sp : ∀ y ≠ 0, ContDiffAt ℝ ∞ p y) :
    ContDiff ℝ ∞ (fun y : Space n => x ‖y‖ * p y) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · have : (fun y : Space n => x ‖y‖ * p y) =ᶠ[𝓝 y] fun _ => 0 := by
      subst hy
      filter_upwards [ball_mem_nhds (0 : Space n) t0] with z hz
      have : x ‖z‖ = 0 := by
        by_contra hc
        have := h _ hc
        have hz : ‖z‖ < τ := by simpa using hz
        linarith
      rw [this, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq this
  · exact sx.contDiffAt.mul (sp y hy)

lemma wt_pos {x : ℝ → ℝ} (cx : Continuous x) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h0 : ∀ s, 0 ≤ x s)
    (h1 : ∃ s ∈ Ioo a b, 0 < x s) : 0 < wt n a b x := by
  obtain ⟨s, hs, hx⟩ := h1
  unfold wt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le]
  refine intervalIntegral.integral_pos hab (by fun_prop) (fun s hs => ?_) ⟨s, ⟨hs.1.le, hs.2.le⟩, ?_⟩
  · exact mul_nonneg (h0 s) (pow_nonneg (ha.trans hs.1.le) _)
  · exact mul_pos hx (pow_pos (ha.trans_lt hs.1) _)

/-- Small masses near the cut. -/
lemma cut_small {F : Space n → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ y, ‖y‖ ≤ 1 → |F y| ≤ C) {x : ℝ → ℝ}
    (sx : Continuous x) (bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : ∫ s in Icc a b, (1 - x s) ≤ δ) {θ : Space n} (hθ : ‖θ‖ = 1) :
    rI a b (fun y => (1 - x ‖y‖) * F y) θ ≤ C * δ := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 (by simp))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx C0)
  rw [← integral_const_mul]
  have c1 : Continuous fun y : Space n => (1 - x ‖y‖) * F y := by fun_prop
  refine setIntegral_mono_on (rI_intOn c1 θ a b)
    ((continuous_const.mul (continuous_const.sub sx)).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc fun s hs => ?_
  have s0 := ha.trans hs.1
  have s1 := hs.2.trans hb
  simp only [nsm hθ s0]
  have h1 := (abs_le.1 (hC (s • θ) (by rw [nsm hθ s0]; exact s1))).2
  have h2 : 0 ≤ 1 - x s := by linarith [(bx s).2]
  have h3 : s ^ (n-1) ≤ 1 := pow_le_one₀ s0 s1
  have h4 := pow_nonneg s0 (n-1)
  calc (1 - x s) * F (s • θ) * s ^ (n-1) ≤ (1 - x s) * C * s ^ (n-1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 h2) h4
    _ ≤ (1 - x s) * C * 1 := mul_le_mul_of_nonneg_left h3 (mul_nonneg h2 C0)
    _ = C * (1 - x s) := by ring

lemma cut_small_int (hn : 0 < n) {F : Space n → ℝ} (hF : Continuous F) {C : ℝ} (hC : ∀ y, ‖y‖ ≤ 1 → |F y| ≤ C)
    {x : ℝ → ℝ} (sx : Continuous x) (bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1) {a b δ : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hx : ∫ s in Icc a b, (1 - x s) ≤ δ) :
    ∫ y in Ann n a b, (1 - x ‖y‖) * F y ≤ (sg n).real univ * (C * δ) := by
  have c1 : Continuous fun y : Space n => (1 - x ‖y‖) * F y := by fun_prop
  rw [polar hn c1 ha]
  have c2 : Continuous (rI a b fun y : Space n => (1 - x ‖y‖) * F y) := by
    unfold rI
    exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
  calc _ ≤ ∫ _θ : Sp n, C * δ ∂(sg n) := by
        refine integral_mono (sph_int c2.continuousOn) (integrable_const _) fun θ => ?_
        exact cut_small hF hC sx bx ha hb hx (by simp)
    _ = _ := by simp

lemma ball_split (hn : 0 < n) {F : Space n → ℝ} (hF : Continuous F) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    ∫ x in ball 0 1, F x = (∫ x in ball 0 ρ, F x) + ∫ x in Ann n ρ 1, F x := by
  have c2 : ∀ a b, Continuous (rI a b F) := fun a b => by
    unfold rI
    exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
  rw [ball_ann hn, ball_ann hn, polar hn hF le_rfl, polar hn hF le_rfl, polar hn hF h0,
    ← integral_add (sph_int (c2 _ _).continuousOn) (sph_int (c2 _ _).continuousOn)]
  congr 1; funext θ; exact rI_split hF _ h0 h1

end JS

end PartE3

section PartE4

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

variable {n : ℕ}

/-- Pointwise estimates along one ray. -/
lemma ray_low {G χ E : Space n → ℝ} (cG : Continuous G) (cχ : Continuous χ) (cE : Continuous E) {c : ℝ}
    (h : ∀ y, |G y - c * χ y| ≤ E y) {θ : Space n} (hθ : ‖θ‖ = 1) {ρ a b : ℝ} (hρ : 0 ≤ ρ) (h1 : ρ ≤ a) (h2 : b ≤ 1) :
    |rI a b G θ - c * rI a b χ θ| ≤ rI ρ 1 E θ := by
  have e : rI a b G θ - c * rI a b χ θ = rI a b (fun y => G y - c * χ y) θ := by
    have h3 := rI_add (F := fun y => G y - c * χ y) (F' := fun y => c * χ y) (by fun_prop) (by fun_prop) θ a b
    rw [rI_smul] at h3
    have h4 : (fun y => (fun y => G y - c * χ y) y + c * χ y) = G := by funext y; simp
    have h5 : rI a b G θ = rI a b (fun y => G y - c * χ y) θ + c * rI a b χ θ := by
      rw [← h3]; congr 1; funext y; simp
    linarith
  rw [e]
  have E0 : ∀ y, 0 ≤ E y := fun y => (abs_nonneg _).trans (h y)
  exact (rI_abs (F := fun y => G y - c * χ y) (by fun_prop) cE hθ (hρ.trans h1) h).trans (rI_sub_mono cE hθ hρ h1 h2 E0)

/-- The positivity of all partial sums, from numbers. -/
lemma rays_ok {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) {G H G4 H4 χ EG EH : Space n → ℝ}
    (cG : Continuous G) (cH : Continuous H) (c4 : Continuous G4) (d4 : Continuous H4) (cχ : Continuous χ)
    (cE : Continuous EG) (cF : Continuous EH) {a b s κ : ℝ} (hs : 0 < s)
    (hG : ∀ y, |G y - a * χ y| ≤ EG y) (hH : ∀ y, |H y - b * χ y| ≤ EH y) (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (χ0 : ∀ y, 0 ≤ χ y) {θ : Space n} (hθ : ‖θ‖ = 1) (hκ : rI ρ 1 χ θ = κ)
    (p4 : ∀ y, ‖y‖ ≤ ρ → 0 < G4 y) (q4 : ∀ y, ‖y‖ ≤ ρ → 0 < H4 y)
    (o4 : ∀ y, ρ < ‖y‖ → ‖y‖ < 1 → G4 y = G y) (o5 : ∀ y, ρ < ‖y‖ → ‖y‖ < 1 → H4 y = H y)
    (cap : s + κ * max 0 (b - a) + rI ρ 1 EG θ + rI ρ 1 EH θ ≤ rI 0 ρ G4 θ)
    (tot : rI 0 1 G4 θ = rI 0 1 H4 θ) :
    (∀ r, 0 < r → r ≤ 1 → 0 < ray G4 θ r) ∧ (∀ r, 0 < r → r ≤ 1 → 0 < ray H4 θ r) := by
  have E0 : ∀ y, 0 ≤ EG y := fun y => (abs_nonneg _).trans (hG y)
  have F0 : ∀ y, 0 ≤ EH y := fun y => (abs_nonneg _).trans (hH y)
  have ann0 : ∀ {F : Space n → ℝ} {u v : ℝ}, (∀ y, 0 ≤ F y) → 0 ≤ u → 0 ≤ rI u v F θ := fun h hu =>
    setIntegral_nonneg measurableSet_Icc fun s hs => mul_nonneg (h _) (pow_nonneg (hu.trans hs.1) _)
  have e0 := ann0 (v := 1) E0 r0.le
  have f0 := ann0 (v := 1) F0 r0.le
  have κ0 : 0 ≤ κ := by rw [← hκ]; exact ann0 χ0 r0.le
  have m1 := le_max_left 0 (b - a)
  have m2 := le_max_right 0 (b - a)
  have low : s ≤ rI 0 1 G4 θ - b * κ - rI ρ 1 EH θ := by
    rw [rI_split c4 θ r0.le r1.le, rI_congr (F := G4) (F' := G) hθ r0.le o4]
    have h1 := (abs_le.1 (ray_low cG cχ cE hG hθ r0.le le_rfl le_rfl)).1
    rw [hκ] at h1
    have h2 : κ * (b - a) ≤ κ * max 0 (b - a) := mul_le_mul_of_nonneg_left m2 κ0
    nlinarith
  constructor
  · intro r h0 h1
    rw [ray_eq _ _ h0.le]
    rcases le_total r ρ with h | h
    · exact rI_pos c4 hθ h0 h p4
    · rw [rI_split c4 θ r0.le h, rI_congr (F := G4) (F' := G) (a := ρ) (b := r) hθ r0.le
        fun y h2 h3 => o4 y h2 (h3.trans_le h1)]
      have h2 := (abs_le.1 (ray_low (a := ρ) (b := r) cG cχ cE hG hθ r0.le le_rfl h1)).1
      have h3 := mul_nonneg a0 (ann0 (u := ρ) (v := r) χ0 r0.le)
      have h4 := mul_nonneg κ0 m1
      linarith
  · intro r h0 h1
    rw [ray_eq _ _ h0.le]
    rcases le_total r ρ with h | h
    · exact rI_pos d4 hθ h0 h q4
    · have h5 := rI_split d4 θ h0.le h1
      rw [← tot, rI_congr (F := H4) (F' := H) (a := r) (b := 1) hθ h0.le
        fun y h2 h3 => o5 y (h.trans_lt h2) h3] at h5
      have h2 := (abs_le.1 (ray_low (a := r) (b := 1) cH cχ cF hH hθ r0.le h le_rfl)).2
      have h3 : b * rI r 1 χ θ ≤ b * κ := by
        rw [← hκ]; exact mul_le_mul_of_nonneg_left (rI_sub_mono cχ hθ r0.le h le_rfl χ0) b0
      linarith

lemma rI_dr_smooth (a b : ℝ) {F : Space n → ℝ} (hF : ContDiff ℝ ∞ F) :
    ∀ y ≠ 0, ContDiffAt ℝ ∞ (fun y => rI a b F (dr y)) y := fun y hy =>
  (rI_smooth a b hF).contDiffAt.comp y (dr_smooth hy)

lemma rI_cont' (a b : ℝ) {F : Space n → ℝ} (hF : Continuous F) : Continuous (rI a b F) := by
  unfold rI
  exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc

/-- One application of `cap` with a degree zero target. -/
lemma cap' (hn : 0 < n) {ρ τ : ℝ} (_r0 : 0 < ρ) (r1 : ρ < 1) (t0 : 0 < τ) (t1 : τ ≤ ρ / 8) {x : ℝ → ℝ}
    (sx : ContDiff ℝ ∞ (fun y : Space n => x ‖y‖)) (bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1)
    (hx : ∀ s, x s ≠ 0 → τ ≤ s ∧ s ≤ ρ - τ) (wp : 0 < wt n 0 ρ x)
    {G H : Space n → ℝ} (st : St ρ G H) {q : Space n → ℝ} (sq : ∀ y ≠ 0, ContDiffAt ℝ ∞ q y)
    (hq : ∀ y, ∀ s : ℝ, 0 < s → q (s • y) = q y) (q0 : ∀ θ, ‖θ‖ = 1 → 0 < q θ)
    (bal : ∫ y in ball 0 ρ, x ‖y‖ * G y = ∫ θ : Sp n, q θ.1 ∂(sg n)) :
    ∃ G' H', St ρ G' H' ∧ (∀ y, G' y = (1 - x ‖y‖) * G y + x ‖y‖ * (q y / wt n 0 ρ x)) ∧
      (∀ y, ‖y‖ < 1 → H' y = H y) ∧ (Rz G' → Rz G) := by
  set w := wt n 0 ρ x
  have sb : ContDiff ℝ ∞ fun y : Space n => x ‖y‖ * (q y / w) :=
    rad_mul_smooth t0 sx (fun s hs => (hx s hs).1) fun y hy => (sq y hy).div_const _
  have qpos : ∀ y, y ≠ 0 → 0 < q y := fun y hy => by
    have h1 := q0 (dr y) (dr_norm hy)
    unfold dr at h1; rwa [hq _ _ (by positivity)] at h1
  have b1 : ∀ y : Space n, x ‖y‖ ≠ 0 → 0 < q y / w := fun y hy =>
    div_pos (qpos y (norm_pos_iff.1 (t0.trans_le (hx _ hy).1))) wp
  have K : IsCompact {y : Space n | τ ≤ ‖y‖ ∧ ‖y‖ ≤ ρ - τ} := annulus_compact _ _
  obtain ⟨f, g, d, e⟩ := cap hn (r := ρ - τ / 2) (ρ := ρ) (by linarith) (by linarith) st.pair.sG st.posG
    sx (fun y => bx _) K (fun y hy => by simpa using (show ‖y‖ < ρ - τ/2 by linarith [hy.2]))
    (fun y hy => by by_contra hc; exact hy (hx _ hc)) sb b1 (by
      rw [bal, ball_ann hn (fun y => x ‖y‖ * (q y / w)), polar hn sb.continuous le_rfl]
      congr 1; funext θ
      have hθ : ‖θ.1‖ = 1 := by simp
      rw [rI_rad x hθ le_rfl fun s hs => by rw [hq _ _ hs]]
      show q θ.1 = w * (q θ.1 / w)
      field_simp)
  have d' : Dif (ball 0 1) f g := d.mono (ball_subset_ball (by linarith))
  obtain ⟨H', p, eH, rz⟩ := pull one_pos d' st.pair
  rw [inv_one] at eH
  refine ⟨push G g, H', ⟨p, fun y hy => ?_, fun y hy => ?_, push_bal hn d st.pair p st.bal⟩, e, eH, rz⟩
  · rw [e]
    have h1 := st.posG y hy
    have h2 := bx ‖y‖
    by_cases h3 : x ‖y‖ = 0
    · rw [h3]; simpa using h1
    · have h4 := mul_pos (lt_of_le_of_ne h2.1 (Ne.symm h3)) (b1 y h3)
      have h5 := mul_nonneg (sub_nonneg.2 h2.2) h1.le
      linarith
  · rw [eH y (by linarith)]; exact st.posH y hy

/-- The smooth error function. -/
lemma err_fun {F : Space n → ℝ} (sF : ContDiff ℝ ∞ F) {ρ η : ℝ} (hη : 0 < η)
    (h : ∫ y in Ann n ρ 1, |F y| ≤ 4 * η) :
    ∃ E : Space n → ℝ, ContDiff ℝ ∞ E ∧ (∀ y, |F y| ≤ E y) ∧ ∫ y in Ann n ρ 1, E y ≤ 5 * η := by
  obtain ⟨κ, k0, k2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * volume.real (Ann n ρ 1) ≤ η := by
    refine ⟨η / (volume.real (Ann n ρ 1) + 1), by positivity, ?_⟩
    calc _ ≤ η / (volume.real (Ann n ρ 1) + 1) * (volume.real (Ann n ρ 1) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η := by field_simp
  let P : Space n → ℝ := fun x => Real.sqrt (F x ^ 2 + κ ^ 2)
  have sP : ContDiff ℝ ∞ P := (((sF.pow 2).add contDiff_const)).sqrt fun x => by positivity
  refine ⟨P, sP, fun x => Real.abs_le_sqrt (by nlinarith [sq_nonneg κ]), ?_⟩
  have c : Continuous F := sF.continuous
  have h1 : ∫ y in Ann n ρ 1, P y ≤ ∫ y in Ann n ρ 1, (|F y| + κ) := by
    refine setIntegral_mono_on (cont_int sP.continuous (Ann_sub _ _))
      (cont_int (by fun_prop) (Ann_sub _ _)) (Ann_meas _ _) fun x _ => ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have := mul_nonneg (abs_nonneg (F x)) k0.le
    nlinarith [sq_abs (F x)]
  rw [integral_add (cont_int c.abs (Ann_sub _ _)) (cont_int continuous_const (Ann_sub _ _))] at h1
  have : ∫ _y in Ann n ρ 1, κ = κ * volume.real (Ann n ρ 1) := by simp [mul_comm]
  linarith

lemma sg_pos (hn : 0 < n) : 0 < (sg n).real univ := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  have h1 : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : 0 < volume.real (ball (0 : Space n) 1) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  positivity

/-- The masses of the radial profiles. -/
lemma prof_mass (hn : 0 < n) {ρ : ℝ} (r0 : 0 < ρ) {x1 : ℝ → ℝ} (cx1 : Continuous (fun y : Space n => x1 ‖y‖))
    {F : Space n → ℝ} (hF : Continuous F) {c η : ℝ} (h : ∫ y in Ann n ρ 1, |F y - c * x1 ‖y‖| ≤ 4 * η) :
    |(∫ y in Ann n ρ 1, F y) - c * ((sg n).real univ * wt n ρ 1 x1)| ≤ 4 * η := by
  have iκ : ∫ y in Ann n ρ 1, x1 ‖y‖ = (sg n).real univ * wt n ρ 1 x1 := by
    rw [polar hn cx1 r0.le,
      integral_congr_ae (g := fun _ => wt n ρ 1 x1) (Eventually.of_forall fun θ => rI_rad1 x1 (by simp) r0.le),
      integral_const, smul_eq_mul]
  have iC : ∀ {F : Space n → ℝ}, Continuous F → IntegrableOn F (Ann n ρ 1) := fun hF => cont_int hF (Ann_sub _ _)
  rw [← iκ, ← integral_const_mul, ← integral_sub (iC hF) (iC (F := fun y => c * x1 ‖y‖) (continuous_const.mul cx1))]
  exact (abs_integral_le_integral_abs).trans h

lemma split_cut {ρ : ℝ} {x : ℝ → ℝ} (cx : Continuous x) {F : Space n → ℝ} (hF : Continuous F) :
    ∫ y in ball 0 ρ, F y = (∫ y in ball 0 ρ, (1 - x ‖y‖) * F y) + ∫ y in ball 0 ρ, x ‖y‖ * F y := by
  rw [← integral_add (cont_int (F := fun y => (1 - x ‖y‖) * F y) (by fun_prop) ball_subset_closedBall)
    (cont_int (F := fun y => x ‖y‖ * F y) (by fun_prop) ball_subset_closedBall)]
  congr 1; funext y; ring

lemma bound_num {a b κ om mg mh ag ah η : ℝ} (o0 : 0 < om) (κ0 : 0 ≤ κ)
    (h1 : |ag - a * (om * κ)| ≤ 4 * η) (h2 : |ah - b * (om * κ)| ≤ 4 * η) (bal : mg + ag = mh + ah) :
    om * (κ * max 0 (b - a)) ≤ max 0 (mg - mh + 8 * η) := by
  have m1 := abs_le.1 h1
  have m2 := abs_le.1 h2
  rcases le_total (b - a) 0 with h | h
  · rw [max_eq_left h]; simp
  · rw [max_eq_right h]
    refine le_trans ?_ (le_max_right _ _)
    have : om * (κ * (b - a)) = b * (om * κ) - a * (om * κ) := by ring
    rw [this]; linarith [m1.2, m2.1]

/-- Data of the cutoff in the caps. -/
structure Cut (n : ℕ) (ρ τ : ℝ) (x : ℝ → ℝ) : Prop where
  t0 : 0 < τ
  t1 : τ ≤ ρ / 8
  sX : ContDiff ℝ ∞ (fun y : Space n => x ‖y‖)
  cx : Continuous x
  bx : ∀ s, 0 ≤ x s ∧ x s ≤ 1
  hx : ∀ s, x s ≠ 0 → τ ≤ s ∧ s ≤ ρ - τ
  wp : 0 < wt n 0 ρ x

lemma exists_cut {ρ δ : ℝ} (r0 : 0 < ρ) (hδ : 0 < δ) :
    ∃ x τ, Cut n ρ τ x ∧ ∫ s in Icc 0 ρ, (1 - x s) ≤ δ := by
  obtain ⟨x, τ, t0, t1, sx, bx, hx, ox, ix⟩ := radcut (a := 0) (b := ρ) r0 hδ
  have t1' : τ ≤ ρ / 8 := by simpa using t1
  refine ⟨x, τ, ⟨t0, t1', radcut_smooth (n := n) (a := 0) (b := ρ) le_rfl t0 sx hx, sx.continuous, bx,
    fun s hs => by simpa using hx s hs, ?_⟩, ix⟩
  refine wt_pos sx.continuous le_rfl r0 (fun s => (bx s).1) ⟨ρ / 2, ⟨by linarith, by linarith⟩, ?_⟩
  rw [ox _ ⟨by linarith, by linarith⟩]; exact one_pos

lemma both_bound {G H : Space n → ℝ} (cG : Continuous G) (cH : Continuous H) :
    ∃ C : ℝ, 0 < C ∧ (∀ y, ‖y‖ ≤ 1 → |G y| ≤ C) ∧ (∀ y, ‖y‖ ≤ 1 → |H y| ≤ C) := by
  obtain ⟨C1, h1⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn cG.continuousOn
  obtain ⟨C2, h2⟩ := (isCompact_closedBall (0 : Space n) 1).exists_bound_of_continuousOn cH.continuousOn
  refine ⟨|C1| + |C2| + 1, by positivity, fun y hy => ?_, fun y hy => ?_⟩
  · have := h1 y (by simpa using hy); rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C1, abs_nonneg C2]
  · have := h2 y (by simpa using hy); rw [Real.norm_eq_abs] at this
    linarith [le_abs_self C2, abs_nonneg C1]

lemma E_nonneg {E F : Space n → ℝ} {ρ : ℝ} (r0 : 0 ≤ ρ) (h : ∀ y, |F y| ≤ E y) (θ : Space n) : 0 ≤ rI ρ 1 E θ :=
  setIntegral_nonneg measurableSet_Icc fun _ hs =>
    mul_nonneg ((abs_nonneg _).trans (h _)) (pow_nonneg (r0.trans hs.1) _)

/-- The value of a cap after redistribution. -/
lemma cap_ray {ρ τ : ℝ} {x : ℝ → ℝ} (c : Cut n ρ τ x) {q : Space n → ℝ}
    (hq : ∀ y, ∀ s : ℝ, 0 < s → q (s • y) = q y) {θ : Space n} (hθ : ‖θ‖ = 1) :
    rI 0 ρ (fun y => x ‖y‖ * (q y / wt n 0 ρ x)) θ = q θ := by
  have wp := c.wp
  rw [rI_rad x hθ le_rfl fun s hs => by rw [hq _ _ hs]]
  exact mul_div_cancel₀ _ wp.ne'

/-- Redistribution in the first cap. -/
lemma final1 (hn : 0 < n) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) {G H EG EH : Space n → ℝ} (st : St ρ G H)
    {M η : ℝ} (hη : 0 < η) (M0 : 0 ≤ M) (sEG : ContDiff ℝ ∞ EG) (sEH : ContDiff ℝ ∞ EH)
    (EG1 : ∀ θ, 0 ≤ rI ρ 1 EG θ) (EH1 : ∀ θ, 0 ≤ rI ρ 1 EH θ)
    (EG2 : ∫ y in Ann n ρ 1, EG y ≤ 5 * η) (EH2 : ∫ y in Ann n ρ 1, EH y ≤ 5 * η)
    (hM : (sg n).real univ * M ≤ max 0 ((∫ y in ball 0 ρ, G y) - (∫ y in ball 0 ρ, H y) + 8 * η))
    (mG : 40 * η ≤ ∫ y in ball 0 ρ, G y) (mH : 40 * η ≤ ∫ y in ball 0 ρ, H y) :
    ∃ x τ, Cut n ρ τ x ∧ ∃ s, 0 < s ∧ (∀ θ : Space n, ‖θ‖ = 1 → rI 0 ρ (fun y => (1 - x ‖y‖) * H y) θ < s) ∧
      ∃ G3 H3, St ρ G3 H3 ∧ (∀ y, ρ < ‖y‖ → G3 y = G y) ∧ (∀ y, ‖y‖ < 1 → H3 y = H y) ∧ (Rz G3 → Rz G) ∧
      ∀ θ : Space n, ‖θ‖ = 1 → s + M + rI ρ 1 EG θ + rI ρ 1 EH θ ≤ rI 0 ρ G3 θ := by
  have cG := st.pair.sG.continuous
  have cH := st.pair.sH.continuous
  have o0 := sg_pos hn
  obtain ⟨C, C0, hCG, hCH⟩ := both_bound cG cH
  obtain ⟨x, τ, c, ix⟩ := exists_cut (n := n) (δ := η / ((sg n).real univ * C)) r0 (by positivity)
  have small := cut_small_int hn cG hCG c.cx c.bx le_rfl r1.le ix
  have iE1 := polar hn sEG.continuous (a := ρ) (b := 1) r0.le
  have iE2 := polar hn sEH.continuous (a := ρ) (b := 1) r0.le
  have hom : (sg n).real univ = (∫ _θ : Sp n, (1:ℝ) ∂(sg n)) := by simp
  generalize homd : (sg n).real univ = om at *
  have Cd : om * (C * (η / (om * C))) = η := by field_simp
  have Cd' : C * (η / (om * C)) = η / om := by field_simp
  rw [Cd, ← ball_ann hn] at small
  let s : ℝ := ((∫ y in ball 0 ρ, x ‖y‖ * G y) - om * M - (∫ y in Ann n ρ 1, EG y) - ∫ y in Ann n ρ 1, EH y) / om
  have hs : 20 * η / om ≤ s := by
    refine div_le_div_of_nonneg_right ?_ o0.le
    have h1 := split_cut (ρ := ρ) c.cx cG
    rcases le_total ((∫ y in ball 0 ρ, G y) - (∫ y in ball 0 ρ, H y) + 8 * η) 0 with h | h
    · rw [max_eq_left h] at hM; linarith
    · rw [max_eq_right h] at hM; linarith
  have s0 : 0 < s := lt_of_lt_of_le (by positivity) hs
  let q : Space n → ℝ := fun y => s + M + rI ρ 1 EG (dr y) + rI ρ 1 EH (dr y)
  have q0 : ∀ y, 0 < q y := fun y => by have := EG1 (dr y); have := EH1 (dr y); simp only [q]; linarith
  have sq : ∀ y ≠ 0, ContDiffAt ℝ ∞ q y := fun y hy =>
    ((contDiffAt_const.add (rI_dr_smooth ρ 1 sEG y hy)).add (rI_dr_smooth ρ 1 sEH y hy))
  have hq : ∀ y, ∀ s : ℝ, 0 < s → q (s • y) = q y := fun y s hs => by simp only [q]; rw [dr_smul hs]
  have iq : ∫ y in ball 0 ρ, x ‖y‖ * G y = ∫ θ : Sp n, q θ.1 ∂(sg n) := by
    have e : ∀ θ : Sp n, q θ.1 = (s + M + rI ρ 1 EG θ.1) + rI ρ 1 EH θ.1 := fun θ => by
      simp only [q]; rw [dr_unit (by simp)]
    have i1 := sph_int (rI_cont' ρ 1 sEG.continuous).continuousOn
    have i2 := sph_int (rI_cont' ρ 1 sEH.continuous).continuousOn
    have i12 : Integrable (fun θ : Sp n => s + M + rI ρ 1 EG θ.1) (sg n) := (integrable_const _).add i1
    rw [integral_congr_ae (Eventually.of_forall e), integral_add i12 i2,
      integral_add (integrable_const _) i1, ← iE1, ← iE2, integral_const, homd, smul_eq_mul]
    have : om * s = (∫ y in ball 0 ρ, x ‖y‖ * G y) - om * M - (∫ y in Ann n ρ 1, EG y) - ∫ y in Ann n ρ 1, EH y :=
      mul_div_cancel₀ _ o0.ne'
    linarith
  obtain ⟨G3, H3, st3, e3, eH3, rz3⟩ := cap' hn r0 r1 c.t0 c.t1 c.sX c.bx c.hx c.wp st sq hq (fun θ _ => q0 θ) iq
  refine ⟨x, τ, c, s, s0, fun θ hθ => ?_, G3, H3, st3, fun y h1 => ?_, eH3, rz3, fun θ hθ => ?_⟩
  · have h1 := cut_small cH hCH c.cx c.bx le_rfl r1.le ix hθ
    rw [Cd'] at h1
    refine (h1.trans_lt ?_).trans_le hs
    exact div_lt_div_of_pos_right (by linarith) o0
  · have : x ‖y‖ = 0 := by by_contra hc; linarith [(c.hx _ hc).2, c.t0]
    rw [e3, this]; ring
  · have qθ : q θ = s + M + rI ρ 1 EG θ + rI ρ 1 EH θ := by simp only [q]; rw [dr_unit hθ]
    have sb : ContDiff ℝ ∞ fun y : Space n => x ‖y‖ * (q y / wt n 0 ρ x) :=
      rad_mul_smooth c.t0 c.sX (fun s hs => (c.hx s hs).1) fun y hy => (sq y hy).div_const _
    rw [← qθ, ← cap_ray c hq hθ]
    refine rI_mono sb.continuous st3.pair.sG.continuous hθ le_rfl fun y _ h2 => ?_
    rw [e3]
    have := mul_nonneg (sub_nonneg.2 (c.bx ‖y‖).2) (st.posG y h2).le
    linarith

/-- Redistribution in the second cap: total masses of rays agree afterwards. -/
lemma final2 (hn : 0 < n) {ρ τ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) {G H : Space n → ℝ} (st : St ρ G H)
    {x : ℝ → ℝ} (c : Cut n ρ τ x)
    (pos : ∀ θ : Space n, ‖θ‖ = 1 → 0 < rI 0 1 G θ - rI ρ 1 H θ - rI 0 ρ (fun y => (1 - x ‖y‖) * H y) θ) :
    ∃ G4 H4, St ρ G4 H4 ∧ (∀ y, ρ < ‖y‖ → H4 y = H y) ∧ (∀ y, ‖y‖ < 1 → G4 y = G y) ∧ (Rz H4 → Rz H) ∧
      ∀ θ : Space n, ‖θ‖ = 1 → rI 0 1 G4 θ = rI 0 1 H4 θ := by
  have cG := st.pair.sG.continuous
  have cH := st.pair.sH.continuous
  let T : Space n → ℝ := fun y => rI 0 1 G (dr y) - rI ρ 1 H (dr y) - rI 0 ρ (fun y => (1 - x ‖y‖) * H y) (dr y)
  have sH' : ContDiff ℝ ∞ (fun y : Space n => (1 - x ‖y‖) * H y) := (contDiff_const.sub c.sX).mul st.pair.sH
  have sT : ∀ y ≠ 0, ContDiffAt ℝ ∞ T y := fun y hy =>
    ((rI_dr_smooth 0 1 st.pair.sG y hy).sub (rI_dr_smooth ρ 1 st.pair.sH y hy)).sub (rI_dr_smooth 0 ρ sH' y hy)
  have Tθ : ∀ θ : Space n, ‖θ‖ = 1 → T θ = rI 0 1 G θ - rI ρ 1 H θ - rI 0 ρ (fun y => (1 - x ‖y‖) * H y) θ :=
    fun θ hθ => by simp only [T]; rw [dr_unit hθ]
  have hT : ∀ y, ∀ s : ℝ, 0 < s → T (s • y) = T y := fun y s hs => by simp only [T]; rw [dr_smul hs]
  have iT : ∫ y in ball 0 ρ, x ‖y‖ * H y = ∫ θ : Sp n, T θ.1 ∂(sg n) := by
    have i1 := sph_int (rI_cont' 0 1 cG).continuousOn
    have i2 := sph_int (rI_cont' ρ 1 cH).continuousOn
    have i3 := sph_int (rI_cont' 0 ρ sH'.continuous).continuousOn
    have i12 : Integrable (fun θ : Sp n => rI 0 1 G θ.1 - rI ρ 1 H θ.1) (sg n) := i1.sub i2
    rw [integral_congr_ae (Eventually.of_forall fun θ : Sp n => Tθ θ.1 (by simp)), integral_sub i12 i3,
      integral_sub i1 i2, ← polar hn cG le_rfl, ← polar hn cH r0.le,
      ← polar hn sH'.continuous le_rfl, ← ball_ann hn, ← ball_ann hn, st.bal]
    have h2 := split_cut (ρ := ρ) c.cx cH
    have h3 := ball_split hn cH r0.le r1.le
    linarith
  obtain ⟨H4, G4, st4, e4, eG4, rz4⟩ := cap' hn r0 r1 c.t0 c.t1 c.sX c.bx c.hx c.wp st.symm sT hT
    (fun θ hθ => by rw [Tθ θ hθ]; exact pos θ hθ) iT
  have o5 : ∀ y, ρ < ‖y‖ → H4 y = H y := fun y h => by
    have : x ‖y‖ = 0 := by by_contra hc; linarith [(c.hx _ hc).2, c.t0]
    rw [e4, this]; ring
  refine ⟨G4, H4, st4.symm, o5, eG4, rz4, fun θ hθ => ?_⟩
  have sb : ContDiff ℝ ∞ fun y : Space n => x ‖y‖ * (T y / wt n 0 ρ x) :=
    rad_mul_smooth c.t0 c.sX (fun s hs => (c.hx s hs).1) fun y hy => (sT y hy).div_const _
  have h2 : rI 0 ρ H4 θ = rI 0 ρ (fun y => (1 - x ‖y‖) * H y) θ + T θ := by
    rw [← cap_ray c hT hθ, ← rI_add sH'.continuous sb.continuous]
    exact congrArg (fun F => rI 0 ρ F θ) (funext e4)
  rw [rI_congr (F := G4) (F' := G) hθ le_rfl fun y _ h => eG4 y h,
    rI_split st4.pair.sG.continuous θ r0.le r1.le, h2, rI_congr (F := H4) (F' := H) hθ r0.le fun y h _ => o5 y h, Tθ θ hθ]
  ring

/-- Last step: both caps are redistributed, then the formula applies. -/
lemma final (hn : 0 < n) {ρ : ℝ} (r0 : 0 < ρ) (r1 : ρ < 1) {G H : Space n → ℝ} (st : St ρ G H)
    {x1 : ℝ → ℝ} (s1 : ContDiff ℝ ∞ (fun y : Space n => x1 ‖y‖)) (b1 : ∀ s, 0 ≤ x1 s)
    {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) {η : ℝ} (hη : 0 < η)
    (eG : ∫ y in Ann n ρ 1, |G y - a * x1 ‖y‖| ≤ 4 * η) (eH : ∫ y in Ann n ρ 1, |H y - b * x1 ‖y‖| ≤ 4 * η)
    (mG : 40 * η ≤ ∫ y in ball 0 ρ, G y) (mH : 40 * η ≤ ∫ y in ball 0 ρ, H y) : Rz G := by
  have cG := st.pair.sG.continuous
  have cH := st.pair.sH.continuous
  obtain ⟨EG, sEG, EG1, EG2⟩ := err_fun (st.pair.sG.sub (contDiff_const.mul s1)) hη eG
  obtain ⟨EH, sEH, EH1, EH2⟩ := err_fun (st.pair.sH.sub (contDiff_const.mul s1)) hη eH
  have cx1 : Continuous fun y : Space n => x1 ‖y‖ := s1.continuous
  have rκ : ∀ θ : Space n, ‖θ‖ = 1 → rI ρ 1 (fun y => x1 ‖y‖) θ = wt n ρ 1 x1 := fun θ hθ => rI_rad1 x1 hθ r0.le
  have κ0 : 0 ≤ wt n ρ 1 x1 :=
    setIntegral_nonneg measurableSet_Icc fun s hs => mul_nonneg (b1 s) (pow_nonneg (r0.le.trans hs.1) _)
  have hM := bound_num (sg_pos hn) κ0 (prof_mass hn r0 cx1 cG eG) (prof_mass hn r0 cx1 cH eH)
    (by rw [← ball_split hn cG r0.le r1.le, ← ball_split hn cH r0.le r1.le]; exact st.bal)
  have M0 : 0 ≤ wt n ρ 1 x1 * max 0 (b - a) := mul_nonneg κ0 (le_max_left _ _)
  obtain ⟨x, τ, c, s, s0, small, G3, H3, st3, o3, eH3, rz3, cap3⟩ := final1 hn r0 r1 st hη M0 sEG sEH
    (E_nonneg r0.le EG1) (E_nonneg r0.le EH1) EG2 EH2 hM mG mH
  refine rz3 ?_
  have c3 := st3.pair.sG.continuous
  obtain ⟨G4, H4, st4, o5, eG4, rz4, tot⟩ := final2 hn r0 r1 st3 c fun θ hθ => by
    have h2 := (abs_le.1 (ray_low (a := ρ) (b := 1) cG cx1 sEG.continuous EG1 hθ r0.le le_rfl le_rfl)).1
    have h3 := (abs_le.1 (ray_low (a := ρ) (b := 1) cH cx1 sEH.continuous EH1 hθ r0.le le_rfl le_rfl)).2
    rw [rκ θ hθ] at h2 h3
    have h4 := cap3 θ hθ
    have h5 : wt n ρ 1 x1 * (b - a) ≤ wt n ρ 1 x1 * max 0 (b - a) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) κ0
    have h6 := small θ hθ
    rw [rI_split c3 θ r0.le r1.le, rI_congr (F := G3) (F' := G) hθ r0.le fun y h _ => o3 y h,
      rI_congr (F := H3) (F' := H) hθ r0.le fun y _ h => eH3 y h,
      rI_congr (F := fun y => (1 - x ‖y‖) * H3 y) (F' := fun y => (1 - x ‖y‖) * H y) hθ le_rfl
        fun y _ h => by simp only [eH3 y (h.trans r1)]]
    have h7 : wt n ρ 1 x1 * (b - a) = b * wt n ρ 1 x1 - a * wt n ρ 1 x1 := by ring
    linarith
  refine Rz.swap hn st3.pair (rz4 (Rz.swap hn st4.pair.symm ?_))
  have ok := fun (θ : Space n) (hθ : ‖θ‖ = 1) => rays_ok r0 r1 cG cH st4.pair.sG.continuous st4.pair.sH.continuous cx1
    sEG.continuous sEH.continuous s0 EG1 EH1 a0 b0 (fun y => b1 _) hθ (rκ θ hθ) st4.posG st4.posH
    (fun y h h' => by rw [eG4 y h', o3 y h]) (fun y h h' => by rw [o5 y h, eH3 y h'])
    (by rw [rI_congr (F := G4) (F' := G3) hθ le_rfl fun y _ h => eG4 y (h.trans r1)]; exact cap3 θ hθ) (tot θ hθ)
  refine formula hn st4.pair (st4.posG 0 (by simpa using r0.le)) (st4.posH 0 (by simpa using r0.le))
    (fun θ hθ => (ok θ hθ).1) (fun θ hθ => (ok θ hθ).2) fun θ hθ => ?_
  rw [ray_eq _ _ zero_le_one, ray_eq _ _ zero_le_one, tot θ hθ]

end JS

end PartE4

section PartE5

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

variable {n : ℕ}

lemma stepU (hn : 2 ≤ n) {ρ : ℝ} (hρ : 0 < ρ) (h1 : ρ < 1) {G H : Space n → ℝ} (st : St ρ G H)
    {χ : Space n → ℝ} (sχ : ContDiff ℝ ∞ χ) (χ0 : ∀ y, 0 ≤ χ y ∧ χ y ≤ 1) {K : Set (Space n)} (cK : IsCompact K)
    (hK : K ⊆ Ann n ρ 1) (χK : ∀ y ∉ K, χ y = 0) (χp : 0 < ∫ x in Ann n ρ 1, χ x) {η : ℝ} (hη : 0 < η)
    (neg : ∫ x in ball 0 1, max (- G x) 0 ≤ η) (rest : ∫ x in Ann n ρ 1, (1 - χ x) * (|G x| + 1) ≤ η) :
    ∃ G' H', St ρ G' H' ∧ (∀ y, ‖y‖ ≤ ρ → G' y = G y) ∧ (∀ y, ‖y‖ < 1 → H' y = H y) ∧ (Rz G' → Rz G) ∧
      ∃ c, 0 ≤ c ∧ ∫ x in Ann n ρ 1, |G' x - c * χ x| ≤ 4 * η := by
  obtain ⟨f, g, d, c, c0, e⟩ := unif hn hρ st.pair.sG sχ χ0 cK hK χK χp hη neg rest
  have d' : Dif (ball 0 1) f g := d.mono fun y hy => by simpa using hy.2
  obtain ⟨H', p, eH, rz⟩ := pull one_pos d' st.pair
  rw [inv_one] at eH
  have eG : ∀ y, ‖y‖ ≤ ρ → push G g y = G y := fun y hy => push_eq_off d fun h => absurd h.1 (not_lt.2 hy)
  exact ⟨push G g, H', ⟨p, fun y hy => by rw [eG y hy]; exact st.posG y hy,
    fun y hy => by rw [eH y (by linarith)]; exact st.posH y hy, push_bal (by omega) d st.pair p st.bal⟩,
    eG, eH, rz, c, c0, e⟩

lemma balance (hn : 2 ≤ n) {ρ0 : ℝ} (hρ : 0 < ρ0) (h1 : ρ0 < 1) {G H : Space n → ℝ} (st : St ρ0 G H) : Rz G := by
  have hn0 : 0 < n := by omega
  set ρ := ρ0 / 4 with hρ'
  have r0 : 0 < ρ := by positivity
  have r1 : ρ < 1 := by linarith
  have mp : ∀ {F : Space n → ℝ}, Continuous F → (∀ y, ‖y‖ ≤ ρ0 → 0 < F y) → 0 < ∫ y in ball 0 ρ, F y := by
    intro F hF h
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have : Function.support F ∩ ball 0 ρ = ball 0 ρ := by
        apply inter_eq_right.2
        intro y hy
        have hy : ‖y‖ < ρ := by simpa using hy
        exact (h y (by linarith)).ne'
      rw [this]; exact measure_ball_pos _ _ r0
    · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      have hy : ‖y‖ < ρ := by simpa using hy
      exact (h y (by linarith)).le
    · exact cont_int hF ball_subset_closedBall
  have m1 := mp st.pair.sG.continuous st.posG
  have m2 := mp st.pair.sH.continuous st.posH
  set mG := ∫ y in ball 0 ρ, G y
  set mH := ∫ y in ball 0 ρ, H y
  obtain ⟨η, η0, e1, e2⟩ : ∃ η : ℝ, 0 < η ∧ 40 * η ≤ mG ∧ 40 * η ≤ mH :=
    ⟨min mG mH / 40, by have := lt_min m1 m2; positivity, by linarith [min_le_left mG mH], by linarith [min_le_right mG mH]⟩
  obtain ⟨G1, H1, st1, q1, n1, n2, rz1⟩ := comb_app hn hρ h1 st η0
  refine rz1 ?_
  obtain ⟨C, C0, hC1, hC2⟩ := both_bound st1.pair.sG.continuous st1.pair.sH.continuous
  have o0 := sg_pos hn0
  obtain ⟨x, τ, t0, t1, sx, bx, hx, ox, ix⟩ := radcut (a := ρ) (b := 1)
    (δ := η / ((sg n).real univ * (C + 1))) r1 (by positivity)
  have sX := radcut_smooth (n := n) r0.le t0 sx hx
  have cX : Continuous fun y : Space n => x ‖y‖ := sX.continuous
  have rest : ∀ {F : Space n → ℝ}, Continuous F → (∀ y, ‖y‖ ≤ 1 → |F y| ≤ C) →
      ∫ y in Ann n ρ 1, (1 - x ‖y‖) * (|F y| + 1) ≤ η := by
    intro F hF hb
    refine (cut_small_int hn0 (F := fun y => |F y| + 1) (C := C + 1) (by fun_prop) (fun y hy => ?_) sx.continuous bx r0.le le_rfl ix).trans
      (le_of_eq ?_)
    · rw [abs_of_nonneg (by positivity)]; linarith [hb y hy]
    · field_simp
  have χp : 0 < ∫ y in Ann n ρ 1, x ‖y‖ := by
    have wp : 0 < wt n ρ 1 x := wt_pos sx.continuous r0.le r1 (fun s => (bx s).1)
      ⟨(ρ + 1) / 2, ⟨by linarith, by linarith⟩, by rw [ox _ ⟨by linarith, by linarith⟩]; exact one_pos⟩
    rw [polar hn0 cX r0.le,
      integral_congr_ae (g := fun _ => wt n ρ 1 x) (Eventually.of_forall fun θ => rI_rad1 x (by simp) r0.le),
      integral_const, smul_eq_mul]
    exact mul_pos o0 wp
  have cK : IsCompact {y : Space n | ρ + τ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 - τ} := annulus_compact _ _
  have hK : {y : Space n | ρ + τ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 - τ} ⊆ Ann n ρ 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have χK : ∀ y : Space n, y ∉ {y : Space n | ρ + τ ≤ ‖y‖ ∧ ‖y‖ ≤ 1 - τ} → x ‖y‖ = 0 := fun y hy => by
    by_contra hc; exact hy (hx _ hc)
  obtain ⟨G2, H2, st2, a1, a2, rz2, c, c0, b1⟩ := stepU hn r0 r1 st1 sX (fun y => bx _) cK hK χK χp η0 n1
    (rest st1.pair.sG.continuous hC1)
  refine rz2 (Rz.swap hn0 st2.pair ?_)
  have n2' : ∫ y in ball 0 1, max (- H2 y) 0 ≤ η := by
    refine le_of_eq_of_le (setIntegral_congr_fun measurableSet_ball fun y hy => ?_) n2
    simp only [a2 y (by simpa using hy)]
  have rest2 : ∫ y in Ann n ρ 1, (1 - x ‖y‖) * (|H2 y| + 1) ≤ η := by
    refine le_of_eq_of_le (setIntegral_congr_fun (Ann_meas _ _) fun y hy => ?_) (rest st1.pair.sH.continuous hC2)
    simp only [a2 y hy.2]
  obtain ⟨H3, G3, st3, a3, a4, rz3, c', c0', b2⟩ := stepU hn r0 r1 st2.symm sX (fun y => bx _) cK hK χK χp η0 n2' rest2
  refine rz3 ?_
  refine final hn0 r0 r1 st3 sX (fun s => (bx s).1) c0' c0 η0 b2 ?_ ?_ ?_
  · refine le_of_eq_of_le (setIntegral_congr_fun (Ann_meas _ _) fun y hy => ?_) b1
    simp only [a4 y hy.2]
  · refine e2.trans (le_of_eq (setIntegral_congr_fun measurableSet_ball fun y hy => ?_))
    have hy : ‖y‖ < ρ := by simpa using hy
    simp only [a3 y hy.le, a2 y (hy.trans r1), (q1 y hy.le).2]
  · refine e1.trans (le_of_eq (setIntegral_congr_fun measurableSet_ball fun y hy => ?_))
    have hy : ‖y‖ < ρ := by simpa using hy
    simp only [a4 y (hy.trans r1), a1 y hy.le, (q1 y hy.le).1]

end JS

end PartE5

section PartF1

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

variable {n : ℕ}

/-- The translated inversion near the origin. -/
lemma mob (c : Space n) : ∃ r > 0, ∃ φ : Space n → Space n, ∃ ψ : Space n → ℝ,
    (∀ y ∈ ball (0 : Space n) r, ContDiffAt ℝ ∞ φ y ∧ ContDiffAt ℝ ∞ ψ y) ∧ φ 0 = 0 ∧ ψ 0 = 1 ∧
    ∀ y ≠ 0, ‖y‖ < r → iv y + c ≠ 0 ∧ φ y = iv (iv y + c) ∧ ψ y = J (iv y + c) * J y := by
  let D : Space n → ℝ := fun y => 1 + 2 * inner ℝ c y + ‖c‖ ^ 2 * ‖y‖ ^ 2
  have sD : ContDiff ℝ ∞ D :=
    (contDiff_const.add (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id))).add (contDiff_const.mul sm_nsq)
  have D0 : D 0 = 1 := by simp [D]
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1
    (sD.continuous.continuousAt.eventually (lt_mem_nhds (by rw [D0]; exact one_pos : (0:ℝ) < D 0)))
  have hr' : ∀ y : Space n, ‖y‖ < r → 0 < D y := fun y hy => hr (by simpa using hy)
  refine ⟨r, r0, fun y => (D y)⁻¹ • (y + ‖y‖ ^ 2 • c), fun y => ((D y)⁻¹) ^ n, fun y hy => ?_, by simp, by simp [D0], ?_⟩
  · have h := (hr' y (by simpa using hy)).ne'
    have h1 := sD.contDiffAt.inv h
    exact ⟨h1.smul (contDiffAt_id.add (sm_nsq.contDiffAt.smul contDiffAt_const)), h1.pow n⟩
  · intro y hy hyr
    have Dp := hr' y hyr
    have ny : ‖y‖ ^ 2 ≠ 0 := nsq hy
    have key : ‖iv y + c‖ ^ 2 = D y * (‖y‖ ^ 2)⁻¹ := by
      rw [@norm_add_sq_real, norm_iv]
      unfold iv
      rw [inner_smul_left, real_inner_comm]
      simp only [D, conj_trivial]
      field_simp
    have ne : iv y + c ≠ 0 := by
      intro h; rw [h] at key; simp at key
      rcases key with h | h
      · exact Dp.ne' h
      · exact hy h
    refine ⟨ne, ?_, ?_⟩
    · have : iv (iv y + c) = (‖iv y + c‖ ^ 2)⁻¹ • (iv y + c) := rfl
      rw [this, key]
      unfold iv
      simp only [smul_add, smul_smul, mul_inv, inv_inv]
      congr 1
      rw [mul_assoc, mul_inv_cancel₀ ny, mul_one]
    · unfold J
      rw [key, neg_mul_neg, ← mul_pow, mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ ny, mul_one]

lemma Rz.translate {G : Space n → ℝ} (h : Rz G) (c : Space n) : Rz (fun y => G (y + c)) := by
  obtain ⟨W, V, sW, sV, l, e⟩ := h
  obtain ⟨r, r0, φ, ψ, sm, φ0, -, hm⟩ := mob c
  obtain ⟨V', s', a', -⟩ := glue (F := fun y => W (iv y + c)) (V := fun y => V (φ y)) r0
    (fun y hy => sW.contDiffAt.comp y ((sm_iv hy).add contDiffAt_const))
    (fun y hy => sV.contDiffAt.comp y (sm y hy).1)
    (fun y hy hyr => by
      obtain ⟨h1, h2, -⟩ := hm y hy hyr
      simp only [h2]; rw [l _ (iv_ne h1), iv_iv])
  refine ⟨fun y => W (y + c), V', sW.comp (contDiff_id.add contDiff_const), s', a', fun x => ?_⟩
  simp only; rw [← e]; unfold jac
  rw [fderiv_comp_add_right]

lemma Pair.translate {G H : Space n → ℝ} (h : Pair G H) (c : Space n) :
    ∃ H', Pair (fun y => G (y + c)) H' ∧ H' 0 = H 0 := by
  obtain ⟨r, r0, φ, ψ, sm, φ0, ψ0, hm⟩ := mob c
  obtain ⟨H', s', a', b'⟩ := glue (F := fun y => G (iv y + c) * J y) (V := fun y => H (φ y) * ψ y) r0
    (fun y hy => (h.sG.contDiffAt.comp y ((sm_iv hy).add contDiffAt_const)).mul (sm_J hy))
    (fun y hy => (h.sH.contDiffAt.comp y (sm y hy).1).mul (sm y hy).2)
    (fun y hy hyr => by
      obtain ⟨h1, h2, h3⟩ := hm y hy hyr
      simp only [h2, h3]; rw [h.symm.link _ h1]; ring)
  refine ⟨H', ⟨h.sG.comp (contDiff_id.add contDiff_const), s', a'⟩, ?_⟩
  rw [b' 0 (by simpa using r0), φ0, ψ0, mul_one]

lemma pair_of_compact {f : Space n → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f) : ∃ G, Pair f G := by
  obtain ⟨R, hR⟩ := cf.isCompact.isBounded.subset_closedBall 0
  have R0 : 0 < |R| + 1 := by positivity
  have out : ∀ y, |R| + 1 ≤ ‖y‖ → f y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => by
    have := hR h
    have : ‖y‖ ≤ R := by simpa using this
    linarith [le_abs_self R]
  obtain ⟨G, s, a, -⟩ := glue (F := fun y => f (iv y) * J y) (V := fun _ => (0:ℝ)) (inv_pos.2 R0)
    (fun y hy => (sf.contDiffAt.comp y (sm_iv hy)).mul (sm_J hy)) (fun y _ => contDiffAt_const)
    (fun y hy hyr => by
      have := iv_out R0 hy hyr
      rw [mem_ball_zero_iff, not_lt] at this
      simp only [out _ this, zero_mul])
  exact ⟨G, sf, s, a⟩

/-- Every compactly supported density of total mass zero is a Jacobian on the sphere. -/
theorem sphere_main (hn : 2 ≤ n) {f : Space n → ℝ} (sf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hi : ∫ x, f x = 0) : Rz f := by
  have hn0 : 0 < n := by omega
  have int : Integrable f := sf.continuous.integrable_of_hasCompactSupport cf
  by_cases h0 : ∀ x, f x = 0
  · refine ⟨fun _ => 0, fun _ => 0, contDiff_const, contDiff_const, fun _ _ => rfl, fun x => ?_⟩
    rw [h0]; unfold jac
    have : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
    simp [LinearMap.det_zero, hn0.ne']
  have sgn : ∀ {f : Space n → ℝ}, ContDiff ℝ ∞ f → Integrable f → ∫ x, f x = 0 → ¬ (∀ x, f x = 0) → ∃ q, 0 < f q := by
    intro f sf int hi h0
    by_contra hc; push Not at hc
    have h1 : ∫ x, - f x = 0 := by rw [integral_neg, hi, neg_zero]
    have h2 := (integral_eq_zero_iff_of_nonneg (fun x => by simpa using hc x) int.neg).1 h1
    have h3 := (Continuous.ae_eq_iff_eq volume sf.continuous.neg (continuous_const (y := (0:ℝ)))).1 h2
    exact h0 fun x => by have h4 : - f x = 0 := congrFun h3 x; linarith
  obtain ⟨q, hq⟩ := sgn sf int hi h0
  obtain ⟨p, hp⟩ := sgn sf.neg int.neg (by simp [integral_neg, hi]) (fun h => h0 fun x => by simpa using h x)
  have hp : f p < 0 := by simpa using hp
  have hpq : p - q ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at hp; linarith
  let g : Space n → ℝ := fun x => f (x + q)
  have sg : ContDiff ℝ ∞ g := sf.comp (contDiff_id.add contDiff_const)
  have cg : HasCompactSupport g := cf.comp_homeomorph (Homeomorph.addRight q)
  obtain ⟨G0, P0⟩ := pair_of_compact sg cg
  obtain ⟨H1, P1, e1⟩ := P0.symm.translate (iv (p - q))
  have hc := iv_ne hpq
  have a1 : 0 < G0 (0 + iv (p - q)) := by
    rw [zero_add, P0.link _ hc, iv_iv]
    have : g (p - q) = f p := by simp [g]
    rw [this]; exact mul_pos_of_neg_of_neg hp (J_neg hc)
  have a2 : 0 < H1 0 := by rw [e1]; simpa [g] using hq
  have i0 : ∫ x, g x = 0 := by rw [← hi]; exact integral_add_right_eq_self f q
  have b0 := total hn0 P0
  have b1 := total hn0 P0.symm
  have b2 := total hn0 P1
  have b3 : ∫ x, G0 (x + iv (p - q)) = ∫ x, G0 x := integral_add_right_eq_self G0 _
  have ev1 := P1.sG.continuous.continuousAt.eventually (lt_mem_nhds a1)
  have ev2 := P1.sH.continuous.continuousAt.eventually (lt_mem_nhds a2)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 (ev1.and ev2)
  have hm : ∀ y : Space n, ‖y‖ ≤ min (r / 2) (1 / 2) → dist y 0 < r := fun y hy => by
    rw [dist_zero_right]; linarith [min_le_left (r/2) (1/2:ℝ)]
  have st : St (min (r / 2) (1 / 2)) (fun y => G0 (y + iv (p - q))) H1 :=
    ⟨P1, fun y hy => (hr (hm y hy)).1, fun y hy => (hr (hm y hy)).2, by linarith⟩
  have z1 := balance hn (by positivity) ((min_le_right _ _).trans_lt (by norm_num)) st
  have z2 := z1.translate (- iv (p - q))
  simp only [neg_add_cancel_right] at z2
  have z3 := (Rz.swap hn0 P0 z2).translate (-q)
  simpa [g] using z3

end JS

end PartF1

section PartF2

namespace JS
open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open OMA.S_mo_115427

/-- The determinant is a fixed combination of the determinants of `1 + t A`. -/
lemma det_comb {n : ℕ} (hn : 0 < n) {v : ℕ → ℝ} (hv : Function.Injective v) :
    ∃ l : ℕ → ℝ, ∑ i ∈ Finset.range (n+1), l i = 0 ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, A.det = ∑ i ∈ Finset.range (n+1), l i * (1 + v i • A).det := by
  let s := Finset.range (n+1)
  have cs : s.card - 1 = n := by simp [s]
  have inj : Set.InjOn v s := hv.injOn
  refine ⟨fun i => (∏ j ∈ s.erase i, (v i - v j))⁻¹, ?_, fun A => ?_⟩
  · have h := Lagrange.coeff_eq_sum inj (P := (1 : Polynomial ℝ)) (by
      rw [Polynomial.degree_one]; simp [s]; exact_mod_cast Nat.succ_pos n)
    rw [cs, Polynomial.coeff_one, if_neg hn.ne'] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by simp
  · let P : Polynomial ℝ := Matrix.det ((Polynomial.X : Polynomial ℝ) • A.map Polynomial.C + (1 : Matrix (Fin n) (Fin n) ℝ).map Polynomial.C)
    have h1 : P.natDegree ≤ n := by
      have := Polynomial.natDegree_det_X_add_C_le A 1
      rwa [Fintype.card_fin] at this
    have h2 : P.coeff n = A.det := by
      have := Polynomial.coeff_det_X_add_C_card A 1
      rwa [Fintype.card_fin] at this
    have h3 : ∀ t : ℝ, P.eval t = (1 + t • A).det := fun t => by
      simp only [P]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    have h := Lagrange.coeff_eq_sum inj (P := P) (by
      refine (Polynomial.degree_le_of_natDegree_le h1).trans_lt ?_
      rw [Finset.card_range]; exact_mod_cast Nat.lt_succ_self n)
    rw [cs, h2] at h
    rw [h]
    exact Finset.sum_congr rfl fun i _ => by rw [h3]; ring

variable {n : ℕ}

lemma jac_supp {u : Space n → Space n} (hn : 0 < n) {x : Space n} (hx : x ∉ tsupport u) : jac u x = 0 := by
  have h : u =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport u).isOpen_compl.mem_nhds hx] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  rw [jac_congr h]; unfold jac
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp [LinearMap.det_zero, hn.ne']

/-- The Jacobian of a compactly supported map has integral zero. -/
lemma jac_int (hn : 0 < n) {u : Space n → Space n} (su : ContDiff ℝ ∞ u) (hu : tsupport u ⊆ ball 0 1) :
    ∫ x, jac u x = 0 := by
  have cK : IsCompact (tsupport u) :=
    (isCompact_closedBall (0 : Space n) 1).of_isClosed_subset (isClosed_tsupport u) (hu.trans ball_subset_closedBall)
  have ev := small_family (P := fun t y => y + t • u y) cK hu (by fun_prop) (by simp)
    (fun t y hy => by rw [image_eq_zero_of_notMem_tsupport hy]; simp)
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ev
  let v : ℕ → ℝ := fun i => r / (i + 2)
  have vp : ∀ i : ℕ, (0:ℝ) < i + 2 := fun i => by positivity
  have hv : Function.Injective v := fun i j h => by
    simp only [v] at h
    rw [div_eq_div_iff (vp i).ne' (vp j).ne'] at h
    have := mul_left_cancel₀ r0.ne' h
    have h2 : (i:ℝ) = j := by linarith
    exact_mod_cast h2
  have vs : ∀ i, dist (v i) 0 < r := fun i => by
    rw [Real.dist_eq, sub_zero, abs_of_pos (div_pos r0 (vp i)), div_lt_iff₀ (vp i)]
    nlinarith [vp i, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  obtain ⟨l, l0, hl⟩ := det_comb hn hv
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have du := su.differentiable (by simp)
  have pt : ∀ x, jac u x = ∑ i ∈ Finset.range (n+1), l i * jac (fun y => y + v i • u y) x := by
    intro x
    unfold jac
    rw [← LinearMap.det_toMatrix b, hl]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : fderiv ℝ (fun y => y + v i • u y) x = ContinuousLinearMap.id ℝ (Space n) + v i • fderiv ℝ u x :=
      ((hasFDerivAt_id x).add ((du x).hasFDerivAt.const_smul (v i))).fderiv
    rw [h1, ← LinearMap.det_toMatrix b]
    congr 2
    have h2 : (ContinuousLinearMap.id ℝ (Space n) + v i • fderiv ℝ u x).toLinearMap
        = LinearMap.id + v i • (fderiv ℝ u x).toLinearMap := rfl
    rw [h2, map_add, map_smul, LinearMap.toMatrix_id]
  have iv' : ∀ i, ∫ x in ball 0 1, jac (fun y => y + v i • u y) x = volume.real (ball (0 : Space n) 1) := by
    intro i
    obtain ⟨g, d⟩ := hr (vs i)
    have h := integral_push d.symm (fun _ => (1:ℝ)) (S := ball 0 1) measurableSet_ball
    have pre : g ⁻¹' ball 0 1 = ball 0 1 := by ext x; exact d.symm.mem_iff x
    rw [pre] at h
    simpa using h
  have ci : ∀ i, IntegrableOn (fun x => l i * jac (fun y => y + v i • u y) x) (ball 0 1) := fun i =>
    cont_int (F := fun x => l i * jac (fun y => y + v i • u y) x)
      (continuous_const.mul (continuous_jac (by fun_prop))) ball_subset_closedBall
  have e : ∫ x, jac u x = ∫ x in ball 0 1, jac u x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => jac_supp hn fun h => hx (hu h)).symm
  rw [e]
  simp_rw [pt]
  rw [integral_finsetSum _ fun i _ => ci i]
  simp_rw [integral_const_mul, iv']
  rw [← Finset.sum_mul, l0, zero_mul]

theorem step : OMA.R_mo_115427_R2.H1 := by
  intro n hn u v su hu sv hv
  have hn0 : 0 < n := by omega
  have cs : ∀ w : Space n → Space n, tsupport w ⊆ ball 0 1 → HasCompactSupport (jac w) := fun w hw =>
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Space n) 1).of_isClosed_subset (isClosed_tsupport w)
        (hw.trans ball_subset_closedBall)) fun x hx => by
      by_contra hc; exact hx (jac_supp hn0 hc)
  have i1 : Integrable (jac u) := (continuous_jac su).integrable_of_hasCompactSupport (cs u hu)
  have i2 : Integrable (jac v) := (continuous_jac sv).integrable_of_hasCompactSupport (cs v hv)
  obtain ⟨W, V, sW, sV, h1, h2⟩ := sphere_main hn (f := fun x => jac u x + jac v x)
    ((smooth_jac su).add (smooth_jac sv)) ((cs u hu).add (cs v hv))
    (by rw [integral_add i1 i2, jac_int hn0 su hu, jac_int hn0 sv hv, add_zero])
  exact ⟨W, V, sW, sV, fun y hy => by rw [iv_eq]; exact h1 y hy, h2⟩

end JS

end PartF2

theorem OMA.solution : OMA.R_mo_115427_R2.H1 := JS.step
