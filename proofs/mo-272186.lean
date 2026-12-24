import OMAStatements.S_mo_272186

/-!
# Proof of MO 272186: Infinite and Uncountable Brunnian Links in 3-Dimensional Euclidean Space

We construct an explicit uncountable compact family of pairwise disjoint geometric circles in
`E3 = EuclideanSpace ℝ (Fin 3)` indexed by `Option Circle`:
- `none` indexes the core circle `C₀ = {(2 cos θ, 2 sin θ, 0) : θ ∈ Circle}`.
- `some φ` indexes the longitudinal circle
  `C_φ = {((2 + cos ϕ) cos θ, (2 + cos ϕ) sin θ, sin ϕ)}` lying on the standard torus of
  revolution `T` of major radius `2` and minor radius `1` around `C₀`.

Key ingredients:
1. Uncountability of `Option Circle` via stereographic projection `ℝ ↪ Circle`.
2. Compactness of `C₀ ∪ T` as the union of continuous images of `Circle` and `Circle × Circle`.
3. Elementary 2D Brouwer no-retraction (`ClosedDisk → Circle`) via uniform continuity on `[0, 1]²`,
   a continuous Riemann-sum winding-number function `W : [0, 1] → ℝ` using `Complex.arg` on
   `Complex.slitPlane`, and the Intermediate Value Theorem.
4. Genuine topological linkedness (`IsLinked`): any continuous disk `F : ClosedDisk → E3` bounding
   `C₀` and missing `T` must stay inside the open solid torus `(cylR - 2)² + z² < 1`, where radial
   projection to `Circle` yields a continuous retraction `ClosedDisk → Circle`, contradiction.
5. Simultaneous disk-unlinking upon removing any single ring: explicit pairwise disjoint curves
   `torusCurve φ : [0, 1] → ℝ × ℝ` in the `(r, z)` half-plane outside the meridional disk of `T`
   revolve into pairwise disjoint embedded closed 2-disks bounding every `C_φ`. Removing `C₀`
   leaves `{D_φ}`, and removing any `C_{φ₀}` frees `torusCurve φ₀` to be extended radially inside
   the meridional disk to `(2, 0)`, yielding an embedded disk `D₀` disjoint from all `D_φ`
   (`φ ≠ φ₀`).
-/

namespace OMA.S_mo_272186.Proof

open OMA.S_mo_272186

/-! ### Section 1: Basic `E3`, `Circle`, and `ClosedDisk` utilities -/

noncomputable def mkE3 (x y z : ℝ) : E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![x, y, z]

lemma mkE3_zero (x y z : ℝ) : mkE3 x y z 0 = x := by
  simp [mkE3]

lemma mkE3_one (x y z : ℝ) : mkE3 x y z 1 = y := by
  simp [mkE3]

lemma mkE3_two (x y z : ℝ) : mkE3 x y z 2 = z := by
  simp [mkE3]

lemma mkE3_eta (p : E3) : mkE3 (p 0) (p 1) (p 2) = p := by
  ext i
  fin_cases i <;> simp [mkE3]

lemma mkE3_inj {x₁ y₁ z₁ x₂ y₂ z₂ : ℝ} :
    mkE3 x₁ y₁ z₁ = mkE3 x₂ y₂ z₂ ↔ x₁ = x₂ ∧ y₁ = y₂ ∧ z₁ = z₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · simpa [mkE3_zero] using congrArg (fun p : E3 => p 0) h
    · simpa [mkE3_one] using congrArg (fun p : E3 => p 1) h
    · simpa [mkE3_two] using congrArg (fun p : E3 => p 2) h
  · rintro ⟨rfl, rfl, rfl⟩; rfl

lemma continuous_mkE3 {α : Type*} [TopologicalSpace α] {fx fy fz : α → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) (hz : Continuous fz) :
    Continuous (fun a => mkE3 (fx a) (fy a) (fz a)) := by
  unfold mkE3
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp ?_
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using hx
  · simpa using hy
  · simpa using hz

lemma continuous_e3_coord (i : Fin 3) : Continuous (fun p : E3 => p i) :=
  (continuous_apply i).comp (EuclideanSpace.equiv (Fin 3) ℝ).continuous

noncomputable def cylR (p : E3) : ℝ :=
  Real.sqrt (p 0 ^ 2 + p 1 ^ 2)

lemma continuous_cylR : Continuous cylR := by
  unfold cylR
  exact Real.continuous_sqrt.comp
    (((continuous_e3_coord 0).pow 2).add ((continuous_e3_coord 1).pow 2))

lemma mkCircle_mem {z : ℂ} (hz : ‖z‖ = 1) : z ∈ Submonoid.unitSphere ℂ :=
  mem_sphere_zero_iff_norm.mpr hz

lemma mkCircle_of_sq {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    (⟨x, y⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
  apply mkCircle_mem
  have hsq : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; dsimp; linarith
  nlinarith [norm_nonneg (⟨x, y⟩ : ℂ)]

lemma circle_norm (z : Circle) : ‖(z : ℂ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp z.2

lemma circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h1 : ‖(z : ℂ)‖ ^ 2 = 1 := by rw [circle_norm, one_pow]
  have h2 : ‖(z : ℂ)‖ ^ 2 = (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  linarith

lemma circle_re_ge_neg_one (z : Circle) : -1 ≤ (z : ℂ).re := by
  have h := Complex.abs_re_le_norm (z : ℂ)
  rw [circle_norm] at h
  exact (abs_le.mp h).1

lemma circle_two_add_re_pos (z : Circle) : 0 < 2 + (z : ℂ).re := by
  linarith [circle_re_ge_neg_one z]

lemma circle_cos_arg (z : Circle) : Real.cos (Complex.arg (z : ℂ)) = (z : ℂ).re := by
  have h := Complex.cos_arg (x := (z : ℂ))
  have hne : (z : ℂ) ≠ 0 := by
    intro h0
    have := circle_norm z
    rw [h0, norm_zero] at this
    norm_num at this
  simpa [circle_norm] using h hne

lemma circle_sin_arg (z : Circle) : Real.sin (Complex.arg (z : ℂ)) = (z : ℂ).im := by
  simpa [circle_norm] using Complex.sin_arg (z : ℂ)

lemma circle_eq_of_arg_eq {z₁ z₂ : Circle}
    (h : Complex.arg (z₁ : ℂ) = Complex.arg (z₂ : ℂ)) : z₁ = z₂ := by
  apply Subtype.ext
  apply Complex.ext
  · rw [← circle_cos_arg z₁, ← circle_cos_arg z₂, h]
  · rw [← circle_sin_arg z₁, ← circle_sin_arg z₂, h]

lemma circleToDisk_isEmbedding : Topology.IsEmbedding circleToDisk := by
  have hcont : Continuous circleToDisk :=
    continuous_subtype_val.subtype_mk _
  have hinj : Function.Injective circleToDisk := by
    intro a b hab
    exact Subtype.ext (congrArg (fun w : ClosedDisk => (w : ℂ)) hab)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma closedDisk_norm_le (w : ClosedDisk) : ‖(w : ℂ)‖ ≤ 1 := by
  have h := Metric.mem_closedBall.mp w.2
  rwa [dist_zero_right] at h

lemma continuous_complex_mk {α : Type*} [TopologicalSpace α] {fx fy : α → ℝ}
    (hx : Continuous fx) (hy : Continuous fy) :
    Continuous (fun a => (⟨fx a, fy a⟩ : ℂ)) := by
  have heq : (fun a => (⟨fx a, fy a⟩ : ℂ)) =
      fun a => (fx a : ℂ) + (fy a : ℂ) * Complex.I := by
    funext a
    apply Complex.ext <;> simp
  rw [heq]
  exact (Complex.continuous_ofReal.comp hx).add
    ((Complex.continuous_ofReal.comp hy).mul continuous_const)

/-! ### Section 2: Uncountability of `Option Circle` -/

noncomputable def stereoCircle (t : ℝ) : Circle :=
  ⟨⟨(1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2)⟩, by
    apply mkCircle_of_sq
    have hden : (0 : ℝ) < 1 + t ^ 2 := by positivity
    field_simp [hden.ne']
    ring⟩

lemma stereoCircle_injective : Function.Injective stereoCircle := by
  intro t₁ t₂ h
  have hre : (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = (1 - t₂ ^ 2) / (1 + t₂ ^ 2) := by
    simpa [stereoCircle] using congrArg (fun z : Circle => (z : ℂ).re) h
  have him : (2 * t₁) / (1 + t₁ ^ 2) = (2 * t₂) / (1 + t₂ ^ 2) := by
    simpa [stereoCircle] using congrArg (fun z : Circle => (z : ℂ).im) h
  have hd1 : (0 : ℝ) < 1 + t₁ ^ 2 := by positivity
  have hd2 : (0 : ℝ) < 1 + t₂ ^ 2 := by positivity
  have h1 : 1 + (1 - t₁ ^ 2) / (1 + t₁ ^ 2) = 2 / (1 + t₁ ^ 2) := by
    field_simp [hd1.ne']; ring
  have h2 : 1 + (1 - t₂ ^ 2) / (1 + t₂ ^ 2) = 2 / (1 + t₂ ^ 2) := by
    field_simp [hd2.ne']; ring
  have hinv1 : ((2 * t₁) / (1 + t₁ ^ 2)) / (1 + (1 - t₁ ^ 2) / (1 + t₁ ^ 2)) = t₁ := by
    rw [h1]; field_simp [hd1.ne']
  have hinv2 : ((2 * t₂) / (1 + t₂ ^ 2)) / (1 + (1 - t₂ ^ 2) / (1 + t₂ ^ 2)) = t₂ := by
    rw [h2]; field_simp [hd2.ne']
  rw [← hinv1, ← hinv2, hre, him]

lemma uncountable_option_circle : Uncountable (Option Circle) := by
  rw [← not_countable_iff]
  intro hc
  have hinj : Function.Injective (fun t : ℝ => some (stereoCircle t)) :=
    (Option.some_injective Circle).comp stereoCircle_injective
  have hcr : Countable ℝ := hinj.countable
  exact (not_countable_iff.mpr inferInstance) hcr

/-! ### Section 3: The Compact Torus Brunnian Link -/

noncomputable def corePt (θ : Circle) : E3 :=
  mkE3 (2 * (θ : ℂ).re) (2 * (θ : ℂ).im) 0

noncomputable def torusPt (φ θ : Circle) : E3 :=
  mkE3 ((2 + (φ : ℂ).re) * (θ : ℂ).re) ((2 + (φ : ℂ).re) * (θ : ℂ).im) (φ : ℂ).im

noncomputable def ringCurve : Option Circle → Circle → E3
  | none => corePt
  | some φ => torusPt φ

noncomputable def brunnianFamily (i : Option Circle) : Set E3 :=
  Set.range (ringCurve i)

lemma cylR_corePt (θ : Circle) : cylR (corePt θ) = 2 := by
  unfold cylR corePt
  rw [mkE3_zero, mkE3_one]
  have h : (2 * (θ : ℂ).re) ^ 2 + (2 * (θ : ℂ).im) ^ 2 = 2 ^ 2 := by
    have hs := circle_re_sq_add_im_sq θ
    nlinarith
  rw [h, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

lemma cylR_torusPt (φ θ : Circle) : cylR (torusPt φ θ) = 2 + (φ : ℂ).re := by
  unfold cylR torusPt
  rw [mkE3_zero, mkE3_one]
  have hpos : 0 ≤ 2 + (φ : ℂ).re := le_of_lt (circle_two_add_re_pos φ)
  have h : ((2 + (φ : ℂ).re) * (θ : ℂ).re) ^ 2 + ((2 + (φ : ℂ).re) * (θ : ℂ).im) ^ 2 =
      (2 + (φ : ℂ).re) ^ 2 := by
    have hs := circle_re_sq_add_im_sq θ
    nlinarith
  rw [h, Real.sqrt_sq hpos]

lemma torus_eq_of_mem {φ θ : Circle} :
    (cylR (torusPt φ θ) - 2) ^ 2 + (torusPt φ θ 2) ^ 2 = 1 := by
  rw [cylR_torusPt, torusPt, mkE3_two]
  have hs := circle_re_sq_add_im_sq φ
  linarith

lemma core_torus_val (θ : Circle) :
    (cylR (corePt θ) - 2) ^ 2 + (corePt θ 2) ^ 2 = 0 := by
  rw [cylR_corePt, corePt, mkE3_two]
  norm_num

lemma mem_torus_of_eq_one {p : E3}
    (hp : (cylR p - 2) ^ 2 + (p 2) ^ 2 = 1) :
    ∃ φ : Circle, p ∈ brunnianFamily (some φ) := by
  have hr_ge : 1 ≤ cylR p := by nlinarith
  have hr_pos : 0 < cylR p := by linarith
  let φ : Circle := ⟨⟨cylR p - 2, p 2⟩, mkCircle_of_sq hp⟩
  let θ : Circle := ⟨⟨p 0 / cylR p, p 1 / cylR p⟩, by
    apply mkCircle_of_sq
    have hsq0 : p 0 ^ 2 + p 1 ^ 2 = cylR p ^ 2 := by
      unfold cylR
      exact (Real.sq_sqrt (by positivity)).symm
    field_simp [hr_pos.ne']
    linarith⟩
  refine ⟨φ, θ, ?_⟩
  change torusPt φ θ = p
  unfold torusPt
  have h0 : (2 + (cylR p - 2)) * (p 0 / cylR p) = p 0 := by
    field_simp [hr_pos.ne']; ring
  have h1 : (2 + (cylR p - 2)) * (p 1 / cylR p) = p 1 := by
    field_simp [hr_pos.ne']; ring
  dsimp [φ, θ]
  rw [h0, h1, mkE3_eta]

lemma continuous_corePt : Continuous corePt := by
  unfold corePt
  exact continuous_mkE3
    (continuous_const.mul (Complex.continuous_re.comp continuous_subtype_val))
    (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val))
    continuous_const

lemma continuous_torusPt_uncurry : Continuous (fun p : Circle × Circle => torusPt p.1 p.2) := by
  unfold torusPt
  have hφre : Continuous (fun p : Circle × Circle => (p.1 : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  have hφim : Continuous (fun p : Circle × Circle => (p.1 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
  have hθre : Continuous (fun p : Circle × Circle => (p.2 : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_snd)
  have hθim : Continuous (fun p : Circle × Circle => (p.2 : ℂ).im) :=
    Complex.continuous_im.comp (continuous_subtype_val.comp continuous_snd)
  exact continuous_mkE3 ((continuous_const.add hφre).mul hθre)
    ((continuous_const.add hφre).mul hθim) hφim

lemma brunnianFamily_isSimpleClosedCurve (i : Option Circle) :
    IsSimpleClosedCurve (brunnianFamily i) := by
  refine ⟨ringCurve i, ?_, rfl⟩
  cases i with
  | none =>
    have hinj : Function.Injective corePt := by
      intro θ₁ θ₂ h
      rw [corePt, corePt, mkE3_inj] at h
      apply Subtype.ext; apply Complex.ext <;> linarith
    exact (continuous_corePt.isClosedEmbedding hinj).isEmbedding
  | some φ =>
    have hcont : Continuous (torusPt φ) :=
      continuous_torusPt_uncurry.comp (continuous_const.prodMk continuous_id)
    have hinj : Function.Injective (torusPt φ) := by
      intro θ₁ θ₂ h
      rw [torusPt, torusPt, mkE3_inj] at h
      have hpos : (2 + (φ : ℂ).re) ≠ 0 := (circle_two_add_re_pos φ).ne'
      apply Subtype.ext; apply Complex.ext
      · exact mul_left_cancel₀ hpos h.1
      · exact mul_left_cancel₀ hpos h.2.1
    exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma brunnianFamily_pairwise_disjoint :
    Pairwise (fun i j => Disjoint (brunnianFamily i) (brunnianFamily j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro p ⟨θ₁, rfl⟩ ⟨θ₂, hp⟩
  cases i with
  | none =>
    cases j with
    | none => exact hij rfl
    | some φ =>
      have h1 := core_torus_val θ₁
      have h2 := torus_eq_of_mem (φ := φ) (θ := θ₂)
      change torusPt φ θ₂ = corePt θ₁ at hp
      rw [hp] at h2
      linarith
  | some φ₁ =>
    cases j with
    | none =>
      have h1 := torus_eq_of_mem (φ := φ₁) (θ := θ₁)
      have h2 := core_torus_val θ₂
      change corePt θ₂ = torusPt φ₁ θ₁ at hp
      rw [hp] at h2
      linarith
    | some φ₂ =>
      change torusPt φ₂ θ₂ = torusPt φ₁ θ₁ at hp
      have hre : 2 + (φ₂ : ℂ).re = 2 + (φ₁ : ℂ).re := by
        rw [← cylR_torusPt φ₂ θ₂, ← cylR_torusPt φ₁ θ₁, hp]
      have him : (φ₂ : ℂ).im = (φ₁ : ℂ).im := by
        have := congrArg (fun q : E3 => q 2) hp
        simpa [torusPt, mkE3_two] using this
      have hφ : φ₁ = φ₂ := by
        apply Subtype.ext; apply Complex.ext <;> linarith
      exact hij (congrArg some hφ)

lemma brunnianFamily_isCompact_iUnion :
    IsCompact (⋃ i : Option Circle, brunnianFamily i) := by
  have hunion : (⋃ i : Option Circle, brunnianFamily i) =
      Set.range corePt ∪ Set.range (fun p : Circle × Circle => torusPt p.1 p.2) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_range, brunnianFamily]
    constructor
    · rintro ⟨i, θ, rfl⟩
      cases i with
      | none => exact Or.inl ⟨θ, rfl⟩
      | some φ => exact Or.inr ⟨⟨φ, θ⟩, rfl⟩
    · rintro (⟨θ, rfl⟩ | ⟨⟨φ, θ⟩, rfl⟩)
      · exact ⟨none, θ, rfl⟩
      · exact ⟨some φ, θ, rfl⟩
  rw [hunion]
  exact (isCompact_range continuous_corePt).union (isCompact_range continuous_torusPt_uncurry)

/-! ### Section 4: 2D Brouwer No-Retraction via Winding Number and IVT -/

noncomputable def clamp01 (s : ℝ) : ℝ :=
  max 0 (min 1 s)

lemma clamp01_nonneg (s : ℝ) : 0 ≤ clamp01 s :=
  le_max_left _ _

lemma clamp01_le_one (s : ℝ) : clamp01 s ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

noncomputable def polarDisk (s t : ℝ) : ClosedDisk :=
  ⟨(clamp01 s : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I), by
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (clamp01_nonneg s)]
    exact clamp01_le_one s⟩

lemma continuous_polarDisk : Continuous (fun p : ℝ × ℝ => polarDisk p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine (Complex.continuous_ofReal.comp (continuous_clamp01.comp continuous_fst)).mul ?_
  refine Complex.continuous_exp.comp ?_
  exact (Complex.continuous_ofReal.comp (continuous_const.mul continuous_snd)).mul continuous_const

lemma telescoping_prod_div {α : Type*} [CommGroupWithZero α] (f : ℕ → α)
    (hf : ∀ k, f k ≠ 0) (n : ℕ) :
    (∏ k ∈ Finset.range n, f (k + 1) / f k) = f n / f 0 := by
  induction n with
  | zero => simp [hf 0]
  | succ m ih =>
    rw [Finset.prod_range_succ, ih]
    field_simp [hf 0, hf m]

lemma arg_exp_ofReal_mul_I_eq {θ : ℝ} (hgt : -Real.pi < θ) (hle : θ ≤ Real.pi) :
    Complex.arg (Complex.exp ((θ : ℂ) * Complex.I)) = θ := by
  set φ := Complex.arg (Complex.exp ((θ : ℂ) * Complex.I))
  have hφ := Complex.arg_mem_Ioc (Complex.exp ((θ : ℂ) * Complex.I))
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I (Complex.exp ((θ : ℂ) * Complex.I))
    rw [Complex.norm_exp_ofReal_mul_I] at h
    simpa [φ] using h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : φ = θ + (n : ℝ) * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hlt1 : -1 < (n : ℝ) := by
    have : -(2 * Real.pi) < (n : ℝ) * (2 * Real.pi) := by linarith [hφ.1, hle]
    nlinarith [Real.pi_pos]
  have hlt2 : (n : ℝ) < 1 := by
    have : (n : ℝ) * (2 * Real.pi) < 2 * Real.pi := by linarith [hφ.2, hgt]
    nlinarith [Real.pi_pos]
  have hn0 : n = 0 := by
    have h1 : (-1 : ℤ) < n := by exact_mod_cast hlt1
    have h2 : n < (1 : ℤ) := by exact_mod_cast hlt2
    omega
  rw [hn0, Int.cast_zero, zero_mul, add_zero] at him
  exact him

lemma no_retraction_closedDisk :
    ¬ ∃ r : ClosedDisk → Circle, Continuous r ∧ ∀ z : Circle, r (circleToDisk z) = z := by
  rintro ⟨r, hr, hret⟩
  let H : ℝ × ℝ → ℂ := fun p => (r (polarDisk p.1 p.2) : ℂ)
  have hH_cont : Continuous H :=
    continuous_subtype_val.comp (hr.comp continuous_polarDisk)
  have hH_norm : ∀ p, ‖H p‖ = 1 := fun p => circle_norm (r (polarDisk p.1 p.2))
  have hH_ne : ∀ p, H p ≠ 0 := by
    intro p h0
    have := hH_norm p
    rw [h0, norm_zero] at this
    norm_num at this
  have hH_zero : ∀ t, H (0, t) = (r ⟨0, Metric.mem_closedBall_self zero_le_one⟩ : ℂ) := by
    intro t
    have : polarDisk 0 t = ⟨0, Metric.mem_closedBall_self zero_le_one⟩ := by
      apply Subtype.ext
      simp [polarDisk, clamp01]
    simp [H, this]
  have hH_one : ∀ t, H (1, t) = Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := by
    intro t
    let z : Circle := ⟨Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I),
      mkCircle_mem (Complex.norm_exp_ofReal_mul_I _)⟩
    have hpd : polarDisk 1 t = circleToDisk z := by
      apply Subtype.ext
      simp [polarDisk, clamp01, circleToDisk, z]
    change (r (polarDisk 1 t) : ℂ) = _
    rw [hpd, hret z]
  have hH_per : ∀ s, H (s, 1) = H (s, 0) := by
    intro s
    have hpd : polarDisk s 1 = polarDisk s 0 := by
      apply Subtype.ext
      simp [polarDisk]
    simp [H, hpd]
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn H (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    hK.uniformContinuousOn_of_continuous hH_cont.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc 1 zero_lt_one
  let N : ℕ := max 3 (Nat.floor (1 / δ) + 1)
  have hN3 : 3 ≤ N := le_max_left _ _
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 3) hN3)
  have hinv_lt : 1 / (N : ℝ) < δ := by
    have h1 : 1 / δ < (Nat.floor (1 / δ) + 1 : ℝ) := Nat.lt_floor_add_one (1 / δ)
    have h2 : (Nat.floor (1 / δ) + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right 3 _
    have h3 : 1 / δ < (N : ℝ) := lt_of_lt_of_le h1 h2
    exact (div_lt_iff₀ hN_pos).mpr (by
      have := (div_lt_iff₀ hδ_pos).mp h3
      linarith)
  let ratio : ℝ → ℕ → ℂ := fun s k => H (s, ((k + 1 : ℕ) : ℝ) / N) / H (s, (k : ℝ) / N)
  have hratio_norm : ∀ s k, ‖ratio s k‖ = 1 := by
    intro s k
    simp [ratio, hH_norm]
  have hratio_slit : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k < N, ratio s k ∈ Complex.slitPlane := by
    intro s hs k hk
    have hk0 : (k : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hN_pos).mpr ?_⟩
      exact_mod_cast le_of_lt hk
    have hk1 : ((k + 1 : ℕ) : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨by positivity, (div_le_one hN_pos).mpr ?_⟩
      exact_mod_cast Nat.succ_le_of_lt hk
    have hdist : dist (s, ((k + 1 : ℕ) : ℝ) / N) (s, (k : ℝ) / N) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq]
      have hdiff : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) := by
        push_cast; field_simp [hN_pos.ne']; ring
      rw [hdiff, abs_of_pos (by positivity)]
      exact hinv_lt
    have hHdist : ‖H (s, ((k + 1 : ℕ) : ℝ) / N) - H (s, (k : ℝ) / N)‖ < 1 := by
      simpa [dist_eq_norm] using
        hδ (s, ((k + 1 : ℕ) : ℝ) / N) ⟨hs, hk1⟩ (s, (k : ℝ) / N) ⟨hs, hk0⟩ hdist
    have hrdist : ‖ratio s k - 1‖ < 1 := by
      have hne := hH_ne (s, (k : ℝ) / N)
      have heq : ratio s k - 1 =
          (H (s, ((k + 1 : ℕ) : ℝ) / N) - H (s, (k : ℝ) / N)) / H (s, (k : ℝ) / N) := by
        unfold ratio; field_simp [hne]
      rw [heq, norm_div, hH_norm, div_one]
      exact hHdist
    have hre : 0 < (ratio s k).re := by
      have habs : |(ratio s k - 1).re| ≤ ‖ratio s k - 1‖ := Complex.abs_re_le_norm _
      have hsub : (ratio s k - 1).re = (ratio s k).re - 1 := by simp
      rw [hsub] at habs
      have hlt : |(ratio s k).re - 1| < 1 := lt_of_le_of_lt habs hrdist
      linarith [(abs_lt.mp hlt).1]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl hre)
  let W : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, Complex.arg (ratio s k)
  have hW_cont : ContinuousOn W (Set.Icc (0 : ℝ) 1) := by
    refine continuousOn_finsetSum (Finset.range N) fun k hk => ?_
    have hkn : k < N := Finset.mem_range.mp hk
    have hrc : Continuous (fun s : ℝ => ratio s k) := by
      refine Continuous.div ?_ ?_ (fun s => hH_ne _)
      · exact hH_cont.comp (continuous_id.prodMk continuous_const)
      · exact hH_cont.comp (continuous_id.prodMk continuous_const)
    intro s hs
    have hca : ContinuousAt (fun x : ℝ => Complex.arg (ratio x k)) s :=
      (Complex.continuousAt_arg (hratio_slit s hs k hkn)).comp (f := fun x : ℝ => ratio x k)
        hrc.continuousAt
    exact hca.continuousWithinAt
  have hW_exp : ∀ s, Complex.exp ((W s : ℂ) * Complex.I) = 1 := by
    intro s
    have hsum : ((W s : ℂ) * Complex.I) =
        ∑ k ∈ Finset.range N, ((Complex.arg (ratio s k) : ℂ) * Complex.I) := by
      simp [W, Finset.sum_mul]
    rw [hsum, Complex.exp_sum]
    have hterm : ∀ k ∈ Finset.range N,
        Complex.exp ((Complex.arg (ratio s k) : ℂ) * Complex.I) = ratio s k := by
      intro k _
      have h := Complex.norm_mul_exp_arg_mul_I (ratio s k)
      rw [hratio_norm s k] at h
      simpa using h
    rw [Finset.prod_congr rfl hterm]
    have htel := telescoping_prod_div (fun k => H (s, (k : ℝ) / N)) (fun k => hH_ne _) N
    change (∏ k ∈ Finset.range N, H (s, ((k + 1 : ℕ) : ℝ) / N) / H (s, (k : ℝ) / N)) = 1
    rw [htel, div_self hN_pos.ne', Nat.cast_zero, zero_div, hH_per s, div_self (hH_ne _)]
  have hW0 : W 0 = 0 := by
    have h0 : ∀ k ∈ Finset.range N, Complex.arg (ratio 0 k) = 0 := by
      intro k _
      have : ratio 0 k = 1 := by
        unfold ratio
        rw [hH_zero, hH_zero, div_self]
        intro hc
        have := circle_norm (r ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
        rw [hc, norm_zero] at this
        norm_num at this
      rw [this, Complex.arg_one]
    simp [W, Finset.sum_eq_zero h0]
  have hW1 : W 1 = 2 * Real.pi := by
    have h1 : ∀ k ∈ Finset.range N, Complex.arg (ratio 1 k) = 2 * Real.pi / N := by
      intro k _
      have hrat : ratio 1 k = Complex.exp (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by
        unfold ratio
        rw [hH_one, hH_one, ← Complex.exp_sub]
        congr 1
        have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hN_pos.ne'
        push_cast
        field_simp [hNne]
        ring
      rw [hrat]
      have hgt : -Real.pi < 2 * Real.pi / (N : ℝ) := by
        have : 0 < 2 * Real.pi / (N : ℝ) := by positivity
        linarith [Real.pi_pos]
      have hle : 2 * Real.pi / (N : ℝ) ≤ Real.pi := by
        have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
        have : 2 * Real.pi / (N : ℝ) ≤ 2 * Real.pi / 3 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) h3
        linarith [Real.pi_pos]
      exact arg_exp_ofReal_mul_I_eq hgt hle
    rw [show W 1 = ∑ k ∈ Finset.range N, Complex.arg (ratio 1 k) from rfl,
      Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hpi_mem : Real.pi ∈ Set.Icc (W 0) (W 1) := by
    rw [hW0, hW1]
    exact ⟨le_of_lt Real.pi_pos, by linarith [Real.pi_pos]⟩
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hW_cont hpi_mem
  have hexp := hW_exp s
  rw [hs, Complex.exp_pi_mul_I] at hexp
  norm_num at hexp

/-! ### Section 5: `brunnianFamily` is Linked -/

lemma core_not_nullhomotopic :
    ∀ γ : Circle → E3, Topology.IsEmbedding γ → Set.range γ = brunnianFamily none →
      ¬ ∃ F : ClosedDisk → E3,
        Continuous F ∧
        (∀ z : Circle, F (circleToDisk z) = γ z) ∧
        (∀ (w : ClosedDisk) (i : Option Circle), i ≠ none → F w ∉ brunnianFamily i) := by
  intro γ hγ_emb hγ_range
  rintro ⟨F, hF_cont, hF_bdry, hF_avoid⟩
  let g : ClosedDisk → ℝ := fun w => (cylR (F w) - 2) ^ 2 + (F w 2) ^ 2
  have hg_cont : Continuous g :=
    (((continuous_cylR.comp hF_cont).sub continuous_const).pow 2).add
      (((continuous_e3_coord 2).comp hF_cont).pow 2)
  have hg_ne_one : ∀ w : ClosedDisk, g w ≠ 1 := by
    intro w hw
    obtain ⟨φ, hφ⟩ := mem_torus_of_eq_one hw
    exact hF_avoid w (some φ) (by simp) hφ
  have hg_at_one : g (circleToDisk 1) = 0 := by
    have hmem : F (circleToDisk 1) ∈ brunnianFamily none := by
      rw [hF_bdry 1, ← hγ_range]
      exact ⟨1, rfl⟩
    obtain ⟨θ, hθ⟩ := hmem
    change (cylR (F (circleToDisk 1)) - 2) ^ 2 + (F (circleToDisk 1) 2) ^ 2 = 0
    rw [← hθ]
    exact core_torus_val θ
  have hconn : IsPreconnected (Set.univ : Set ClosedDisk) := by
    have hc : IsConnected (Metric.closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).isConnected (Metric.nonempty_closedBall.mpr zero_le_one)
    have : ConnectedSpace ClosedDisk := Subtype.connectedSpace hc
    exact isPreconnected_univ
  have hg_lt_one : ∀ w : ClosedDisk, g w < 1 := by
    intro w
    by_contra hge
    push Not at hge
    have h1mem : (1 : ℝ) ∈ Set.Icc (g (circleToDisk 1)) (g w) := by
      rw [hg_at_one]
      exact ⟨zero_le_one, hge⟩
    obtain ⟨w', _, hw'⟩ :=
      hconn.intermediate_value (Set.mem_univ (circleToDisk 1)) (Set.mem_univ w)
        hg_cont.continuousOn h1mem
    exact hg_ne_one w' hw'
  have hcyl_pos : ∀ w : ClosedDisk, 0 < cylR (F w) := by
    intro w
    have hlt : (cylR (F w) - 2) ^ 2 + (F w 2) ^ 2 < 1 := hg_lt_one w
    nlinarith
  let projF : ClosedDisk → Circle := fun w =>
    ⟨⟨F w 0 / cylR (F w), F w 1 / cylR (F w)⟩, by
      apply mkCircle_of_sq
      have hr : 0 < cylR (F w) := hcyl_pos w
      have hsq0 : F w 0 ^ 2 + F w 1 ^ 2 = cylR (F w) ^ 2 := by
        unfold cylR; exact (Real.sq_sqrt (by positivity)).symm
      field_simp [hr.ne']; linarith⟩
  have hprojF_cont : Continuous projF := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_complex_mk ?_ ?_
    · exact ((continuous_e3_coord 0).comp hF_cont).div
        (continuous_cylR.comp hF_cont) (fun w => (hcyl_pos w).ne')
    · exact ((continuous_e3_coord 1).comp hF_cont).div
        (continuous_cylR.comp hF_cont) (fun w => (hcyl_pos w).ne')
  let h : Circle → Circle := fun z => projF (circleToDisk z)
  have hh_cont : Continuous h := hprojF_cont.comp circleToDisk_isEmbedding.continuous
  have hproj_core : ∀ z : Circle, ∀ θ : Circle, F (circleToDisk z) = corePt θ → h z = θ := by
    intro z θ hθ
    apply Subtype.ext
    apply Complex.ext
    · change F (circleToDisk z) 0 / cylR (F (circleToDisk z)) = (θ : ℂ).re
      rw [hθ, cylR_corePt, corePt, mkE3_zero]; ring
    · change F (circleToDisk z) 1 / cylR (F (circleToDisk z)) = (θ : ℂ).im
      rw [hθ, cylR_corePt, corePt, mkE3_one]; ring
  have hh_bij : Function.Bijective h := by
    constructor
    · intro z₁ z₂ hz
      have hm1 : γ z₁ ∈ brunnianFamily none := by rw [← hγ_range]; exact ⟨z₁, rfl⟩
      have hm2 : γ z₂ ∈ brunnianFamily none := by rw [← hγ_range]; exact ⟨z₂, rfl⟩
      obtain ⟨θ₁, hθ₁⟩ := hm1
      obtain ⟨θ₂, hθ₂⟩ := hm2
      change corePt θ₁ = γ z₁ at hθ₁
      change corePt θ₂ = γ z₂ at hθ₂
      have he1 : h z₁ = θ₁ := hproj_core z₁ θ₁ (by rw [hF_bdry, ← hθ₁])
      have he2 : h z₂ = θ₂ := hproj_core z₂ θ₂ (by rw [hF_bdry, ← hθ₂])
      have hθ : θ₁ = θ₂ := by rw [← he1, ← he2, hz]
      apply hγ_emb.injective
      rw [← hθ₁, ← hθ₂, hθ]
    · intro θ
      have hm : corePt θ ∈ Set.range γ := by
        rw [hγ_range]; exact ⟨θ, rfl⟩
      obtain ⟨z, hz⟩ := hm
      refine ⟨z, hproj_core z θ ?_⟩
      rw [hF_bdry, hz]
  let hHomeo : Circle ≃ₜ Circle :=
    hh_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hh_bij)
  apply no_retraction_closedDisk
  refine ⟨fun w => hHomeo.symm (projF w), hHomeo.symm.continuous.comp hprojF_cont, ?_⟩
  intro z
  change hHomeo.symm (hHomeo z) = z
  exact hHomeo.symm_apply_apply z

lemma brunnianFamily_isLinked : IsLinked brunnianFamily := by
  refine ⟨?_, none, core_not_nullhomotopic⟩
  rintro ⟨D, hD, hdisj⟩
  obtain ⟨e, he_emb, he_range, he_bdry⟩ := hD none
  have hγ_emb : Topology.IsEmbedding (e ∘ circleToDisk) :=
    he_emb.comp circleToDisk_isEmbedding
  refine core_not_nullhomotopic (e ∘ circleToDisk) hγ_emb he_bdry
    ⟨e, he_emb.continuous, fun _ => rfl, ?_⟩
  intro w i hi hmem
  obtain ⟨ei, _, hei_range, hei_bdry⟩ := hD i
  have hsub : brunnianFamily i ⊆ D i := by
    rw [← hei_bdry, ← hei_range]
    rintro x ⟨z, rfl⟩
    exact ⟨circleToDisk z, rfl⟩
  have h1 : e w ∈ D none := by rw [← he_range]; exact ⟨w, rfl⟩
  have h2 : e w ∈ D i := hsub hmem
  exact Set.disjoint_left.mp (hdisj hi.symm) h1 h2

/-! ### Section 6: Half-Plane Curves and Revolution Disk Embeddings -/

noncomputable def revolve (γ : ℝ → ℝ × ℝ) (w : ClosedDisk) : E3 :=
  if (w : ℂ) = 0 then
    mkE3 0 0 (γ 0).2
  else
    mkE3 ((γ ‖(w : ℂ)‖).1 * ((w : ℂ).re / ‖(w : ℂ)‖))
      ((γ ‖(w : ℂ)‖).1 * ((w : ℂ).im / ‖(w : ℂ)‖))
      (γ ‖(w : ℂ)‖).2

lemma continuous_revolve {γ : ℝ → ℝ × ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1)) (hR0 : (γ 0).1 = 0) :
    Continuous (revolve γ) := by
  have hnorm_mem : ∀ w : ClosedDisk, ‖(w : ℂ)‖ ∈ Set.Icc (0 : ℝ) 1 :=
    fun w => ⟨norm_nonneg _, closedDisk_norm_le w⟩
  have hnorm_cont : Continuous (fun w : ClosedDisk => ‖(w : ℂ)‖) :=
    continuous_norm.comp continuous_subtype_val
  have hγ_comp : Continuous (fun w : ClosedDisk => γ ‖(w : ℂ)‖) :=
    hγ_cont.comp_continuous hnorm_cont hnorm_mem
  have hR_cont : Continuous (fun w : ClosedDisk => (γ ‖(w : ℂ)‖).1) :=
    continuous_fst.comp hγ_comp
  have hZ_cont : Continuous (fun w : ClosedDisk => (γ ‖(w : ℂ)‖).2) :=
    continuous_snd.comp hγ_comp
  have hfx_cont : Continuous (fun w : ClosedDisk =>
      if (w : ℂ) = 0 then (0 : ℝ) else (γ ‖(w : ℂ)‖).1 * ((w : ℂ).re / ‖(w : ℂ)‖)) := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : (w : ℂ) = 0
    · rw [ContinuousAt, if_pos hw, Metric.tendsto_nhds]
      intro ε hε
      have hR0' : (γ ‖(w : ℂ)‖).1 = 0 := by rw [hw, norm_zero, hR0]
      have hRt : Filter.Tendsto (fun u : ClosedDisk => (γ ‖(u : ℂ)‖).1) (nhds w) (nhds 0) := by
        have h := hR_cont.continuousAt (x := w)
        rw [ContinuousAt, hR0'] at h
        exact h
      filter_upwards [Metric.tendsto_nhds.mp hRt ε hε] with u hu
      by_cases hu0 : (u : ℂ) = 0
      · simp [hu0, hε]
      · simp only [if_neg hu0, Real.dist_eq, sub_zero]
        rw [abs_mul]
        have hle1 : |(u : ℂ).re / ‖(u : ℂ)‖| ≤ 1 := by
          rw [abs_div, abs_of_pos (norm_pos_iff.mpr hu0)]
          exact (div_le_one (norm_pos_iff.mpr hu0)).mpr (Complex.abs_re_le_norm _)
        have hRu : |(γ ‖(u : ℂ)‖).1| < ε := by simpa [Real.dist_eq] using hu
        nlinarith [abs_nonneg (γ ‖(u : ℂ)‖).1]
    · have hne_ev : ∀ᶠ u : ClosedDisk in nhds w, (u : ℂ) ≠ 0 :=
        (isOpen_ne.preimage continuous_subtype_val).mem_nhds hw
      have hloc : ContinuousAt
          (fun u : ClosedDisk => (γ ‖(u : ℂ)‖).1 * ((u : ℂ).re / ‖(u : ℂ)‖)) w := by
        refine hR_cont.continuousAt.mul ?_
        exact (Complex.continuous_re.comp continuous_subtype_val).continuousAt.div
          hnorm_cont.continuousAt (norm_ne_zero_iff.mpr hw)
      exact hloc.congr (hne_ev.mono fun u hu => by simp [hu])
  have hfy_cont : Continuous (fun w : ClosedDisk =>
      if (w : ℂ) = 0 then (0 : ℝ) else (γ ‖(w : ℂ)‖).1 * ((w : ℂ).im / ‖(w : ℂ)‖)) := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : (w : ℂ) = 0
    · rw [ContinuousAt, if_pos hw, Metric.tendsto_nhds]
      intro ε hε
      have hR0' : (γ ‖(w : ℂ)‖).1 = 0 := by rw [hw, norm_zero, hR0]
      have hRt : Filter.Tendsto (fun u : ClosedDisk => (γ ‖(u : ℂ)‖).1) (nhds w) (nhds 0) := by
        have h := hR_cont.continuousAt (x := w)
        rw [ContinuousAt, hR0'] at h
        exact h
      filter_upwards [Metric.tendsto_nhds.mp hRt ε hε] with u hu
      by_cases hu0 : (u : ℂ) = 0
      · simp [hu0, hε]
      · simp only [if_neg hu0, Real.dist_eq, sub_zero]
        rw [abs_mul]
        have hle1 : |(u : ℂ).im / ‖(u : ℂ)‖| ≤ 1 := by
          rw [abs_div, abs_of_pos (norm_pos_iff.mpr hu0)]
          exact (div_le_one (norm_pos_iff.mpr hu0)).mpr (Complex.abs_im_le_norm _)
        have hRu : |(γ ‖(u : ℂ)‖).1| < ε := by simpa [Real.dist_eq] using hu
        nlinarith [abs_nonneg (γ ‖(u : ℂ)‖).1]
    · have hne_ev : ∀ᶠ u : ClosedDisk in nhds w, (u : ℂ) ≠ 0 :=
        (isOpen_ne.preimage continuous_subtype_val).mem_nhds hw
      have hloc : ContinuousAt
          (fun u : ClosedDisk => (γ ‖(u : ℂ)‖).1 * ((u : ℂ).im / ‖(u : ℂ)‖)) w := by
        refine hR_cont.continuousAt.mul ?_
        exact (Complex.continuous_im.comp continuous_subtype_val).continuousAt.div
          hnorm_cont.continuousAt (norm_ne_zero_iff.mpr hw)
      exact hloc.congr (hne_ev.mono fun u hu => by simp [hu])
  have heq : revolve γ = fun w : ClosedDisk =>
      mkE3 (if (w : ℂ) = 0 then 0 else (γ ‖(w : ℂ)‖).1 * ((w : ℂ).re / ‖(w : ℂ)‖))
        (if (w : ℂ) = 0 then 0 else (γ ‖(w : ℂ)‖).1 * ((w : ℂ).im / ‖(w : ℂ)‖))
        (γ ‖(w : ℂ)‖).2 := by
    funext w
    unfold revolve
    by_cases hw : (w : ℂ) = 0 <;> simp [hw]
  rw [heq]
  exact continuous_mkE3 hfx_cont hfy_cont hZ_cont

lemma cylR_revolve {γ : ℝ → ℝ × ℝ} (hR0 : (γ 0).1 = 0)
    (hRpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < (γ t).1) (w : ClosedDisk) :
    cylR (revolve γ w) = (γ ‖(w : ℂ)‖).1 := by
  unfold revolve cylR
  by_cases hw : (w : ℂ) = 0
  · simp [hw, mkE3_zero, mkE3_one, hR0]
  · simp only [if_neg hw, mkE3_zero, mkE3_one]
    have hnpos : 0 < ‖(w : ℂ)‖ := norm_pos_iff.mpr hw
    have hRnn : 0 ≤ (γ ‖(w : ℂ)‖).1 := le_of_lt (hRpos _ ⟨hnpos, closedDisk_norm_le w⟩)
    have hsq : ((w : ℂ).re / ‖(w : ℂ)‖) ^ 2 + ((w : ℂ).im / ‖(w : ℂ)‖) ^ 2 = 1 := by
      have h1 : (w : ℂ).re ^ 2 + (w : ℂ).im ^ 2 = ‖(w : ℂ)‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      field_simp [hnpos.ne']; linarith
    have hsum : ((γ ‖(w : ℂ)‖).1 * ((w : ℂ).re / ‖(w : ℂ)‖)) ^ 2 +
        ((γ ‖(w : ℂ)‖).1 * ((w : ℂ).im / ‖(w : ℂ)‖)) ^ 2 = (γ ‖(w : ℂ)‖).1 ^ 2 := by
      nlinarith
    rw [hsum, Real.sqrt_sq hRnn]

lemma revolve_two (γ : ℝ → ℝ × ℝ) (w : ClosedDisk) :
    revolve γ w 2 = (γ ‖(w : ℂ)‖).2 := by
  unfold revolve
  by_cases hw : (w : ℂ) = 0 <;> simp [hw, mkE3_two]

lemma revolve_isEmbedding {γ : ℝ → ℝ × ℝ}
    (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ_inj : Set.InjOn γ (Set.Icc 0 1))
    (hR0 : (γ 0).1 = 0)
    (hRpos : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < (γ t).1) :
    Topology.IsEmbedding (revolve γ) := by
  have hcont := continuous_revolve hγ_cont hR0
  have hinj : Function.Injective (revolve γ) := by
    intro w₁ w₂ h
    have hR : (γ ‖(w₁ : ℂ)‖).1 = (γ ‖(w₂ : ℂ)‖).1 := by
      rw [← cylR_revolve hR0 hRpos w₁, ← cylR_revolve hR0 hRpos w₂, h]
    have hZ : (γ ‖(w₁ : ℂ)‖).2 = (γ ‖(w₂ : ℂ)‖).2 := by
      rw [← revolve_two γ w₁, ← revolve_two γ w₂, h]
    have hγeq : γ ‖(w₁ : ℂ)‖ = γ ‖(w₂ : ℂ)‖ := Prod.ext hR hZ
    have hneq : ‖(w₁ : ℂ)‖ = ‖(w₂ : ℂ)‖ :=
      hγ_inj ⟨norm_nonneg _, closedDisk_norm_le w₁⟩ ⟨norm_nonneg _, closedDisk_norm_le w₂⟩ hγeq
    by_cases hw1 : (w₁ : ℂ) = 0
    · have hw2 : (w₂ : ℂ) = 0 := by
        rw [hw1, norm_zero] at hneq
        exact norm_eq_zero.mp hneq.symm
      exact Subtype.ext (hw1.trans hw2.symm)
    · have hw2 : (w₂ : ℂ) ≠ 0 := by
        intro hc
        rw [hc, norm_zero] at hneq
        exact hw1 (norm_eq_zero.mp hneq)
      have hnpos : 0 < ‖(w₁ : ℂ)‖ := norm_pos_iff.mpr hw1
      have hRp : 0 < (γ ‖(w₁ : ℂ)‖).1 := hRpos _ ⟨hnpos, closedDisk_norm_le w₁⟩
      have h0 := congrArg (fun p : E3 => p 0) h
      have h1 := congrArg (fun p : E3 => p 1) h
      simp only [revolve, if_neg hw1, if_neg hw2, mkE3_zero, mkE3_one, hneq] at h0 h1
      have hRp2 : (γ ‖(w₂ : ℂ)‖).1 ≠ 0 := by rw [← hneq]; exact hRp.ne'
      have hnpos2 : ‖(w₂ : ℂ)‖ ≠ 0 := by rw [← hneq]; exact hnpos.ne'
      have hre : (w₁ : ℂ).re = (w₂ : ℂ).re := by
        have := mul_left_cancel₀ hRp2 h0
        exact (div_left_inj' hnpos2).mp this
      have him : (w₁ : ℂ).im = (w₂ : ℂ).im := by
        have := mul_left_cancel₀ hRp2 h1
        exact (div_left_inj' hnpos2).mp this
      exact Subtype.ext (Complex.ext hre him)
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma revolve_disjoint {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hR0₁ : (γ₁ 0).1 = 0) (hRpos₁ : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < (γ₁ t).1)
    (hR0₂ : (γ₂ 0).1 = 0) (hRpos₂ : ∀ t ∈ Set.Ioc (0 : ℝ) 1, 0 < (γ₂ t).1)
    (hdisj : ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1, γ₁ t₁ ≠ γ₂ t₂) :
    Disjoint (Set.range (revolve γ₁)) (Set.range (revolve γ₂)) := by
  rw [Set.disjoint_left]
  rintro p ⟨w₁, rfl⟩ ⟨w₂, hw⟩
  have hR : (γ₁ ‖(w₁ : ℂ)‖).1 = (γ₂ ‖(w₂ : ℂ)‖).1 := by
    rw [← cylR_revolve hR0₁ hRpos₁ w₁, ← cylR_revolve hR0₂ hRpos₂ w₂, hw]
  have hZ : (γ₁ ‖(w₁ : ℂ)‖).2 = (γ₂ ‖(w₂ : ℂ)‖).2 := by
    rw [← revolve_two γ₁ w₁, ← revolve_two γ₂ w₂, hw]
  exact hdisj _ ⟨norm_nonneg _, closedDisk_norm_le w₁⟩
    _ ⟨norm_nonneg _, closedDisk_norm_le w₂⟩ (Prod.ext hR hZ)

lemma revolve_bdry_circle {γ : ℝ → ℝ × ℝ} {r z : ℝ} (h1 : γ 1 = (r, z)) :
    Set.range (revolve γ ∘ circleToDisk) =
      Set.range (fun θ : Circle => mkE3 (r * (θ : ℂ).re) (r * (θ : ℂ).im) z) := by
  congr 1
  funext θ
  have hne : (θ : ℂ) ≠ 0 := by
    intro h0; have := circle_norm θ; rw [h0, norm_zero] at this; norm_num at this
  simp [Function.comp, revolve, circleToDisk, hne, circle_norm, h1]

/-! ### Section 7: Explicit Pairwise-Disjoint Half-Plane Curves for the Torus -/

lemma Icc_zero_one_eq_union :
    Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
  ext x
  simp only [Set.mem_Icc, Set.mem_union]
  constructor
  · intro h
    by_cases hx : x ≤ 1 / 2
    · exact Or.inl ⟨h.1, hx⟩
    · exact Or.inr ⟨by linarith, h.2⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith

noncomputable def arcAlpha (ϕ t : ℝ) : ℝ :=
  Real.pi / 2 - (2 * t - 1) * (Real.pi / 2 - ϕ)

noncomputable def arcRho (ϕ t : ℝ) : ℝ :=
  1 + (arcAlpha ϕ t - ϕ)

lemma arcAlpha_bounds {ϕ t : ℝ} (hϕ : ϕ < Real.pi / 2) (ht1 : 1 / 2 < t) (ht2 : t ≤ 1) :
    ϕ ≤ arcAlpha ϕ t ∧ arcAlpha ϕ t < Real.pi / 2 := by
  unfold arcAlpha
  constructor <;> nlinarith

lemma arcRho_ge_one {ϕ t : ℝ} (hϕ : ϕ < Real.pi / 2) (ht1 : 1 / 2 < t) (ht2 : t ≤ 1) :
    1 ≤ arcRho ϕ t := by
  unfold arcRho
  linarith [(arcAlpha_bounds hϕ ht1 ht2).1]

noncomputable def curvePos (ϕ t : ℝ) : ℝ × ℝ :=
  if Real.pi / 2 ≤ ϕ then
    (t * (2 + Real.cos ϕ), Real.sin ϕ)
  else if t ≤ 1 / 2 then
    (4 * t, 1 + (Real.pi / 2 - ϕ))
  else
    (2 + arcRho ϕ t * Real.cos (arcAlpha ϕ t), arcRho ϕ t * Real.sin (arcAlpha ϕ t))

lemma curvePos_continuousOn (ϕ : ℝ) : ContinuousOn (curvePos ϕ) (Set.Icc 0 1) := by
  unfold curvePos
  split_ifs with hϕ
  · exact ((continuous_id.mul continuous_const).prodMk continuous_const).continuousOn
  · have hf : ContinuousOn (fun t : ℝ => (4 * t, 1 + (Real.pi / 2 - ϕ))) (Set.Icc 0 (1 / 2)) :=
      ((continuous_const.mul continuous_id).prodMk continuous_const).continuousOn
    have hg : ContinuousOn
        (fun t : ℝ => (2 + arcRho ϕ t * Real.cos (arcAlpha ϕ t),
          arcRho ϕ t * Real.sin (arcAlpha ϕ t))) (Set.Icc (1 / 2) 1) := by
      have hα : Continuous (arcAlpha ϕ) := by
        unfold arcAlpha
        exact continuous_const.sub
          (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const)
      have hρ : Continuous (arcRho ϕ) :=
        continuous_const.add (hα.sub continuous_const)
      exact ((continuous_const.add (hρ.mul (Real.continuous_cos.comp hα))).prodMk
        (hρ.mul (Real.continuous_sin.comp hα))).continuousOn
    rw [Icc_zero_one_eq_union]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · refine hf.congr fun t ht => ?_
      rw [if_pos ht.2]
    · refine hg.congr fun t ht => ?_
      by_cases hle : t ≤ 1 / 2
      · have heq : t = 1 / 2 := le_antisymm hle ht.1
        subst heq
        rw [if_pos le_rfl]
        dsimp only
        have hα : arcAlpha ϕ (1 / 2) = Real.pi / 2 := by unfold arcAlpha; ring
        have hρ : arcRho ϕ (1 / 2) = 1 + (Real.pi / 2 - ϕ) := by unfold arcRho; rw [hα]
        rw [hα, hρ, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ext <;> dsimp <;> ring
      · rw [if_neg hle]

lemma curvePos_zero_fst (ϕ : ℝ) : (curvePos ϕ 0).1 = 0 := by
  unfold curvePos
  split_ifs with h1 h2
  · simp
  · simp
  · exfalso; linarith

lemma curvePos_one {ϕ : ℝ} : curvePos ϕ 1 = (2 + Real.cos ϕ, Real.sin ϕ) := by
  unfold curvePos
  split_ifs with h1 h2
  · simp
  · exfalso; linarith
  · have hα : arcAlpha ϕ 1 = ϕ := by unfold arcAlpha; ring
    have hρ : arcRho ϕ 1 = 1 := by unfold arcRho; rw [hα]; ring
    rw [hα, hρ, one_mul, one_mul]

lemma curvePos_fst_pos {ϕ t : ℝ} (hϕ0 : 0 ≤ ϕ) (_hϕpi : ϕ ≤ Real.pi)
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) : 0 < (curvePos ϕ t).1 := by
  unfold curvePos
  split_ifs with h1 h2
  · have hcos : -1 ≤ Real.cos ϕ := Real.neg_one_le_cos ϕ
    have : 0 < 2 + Real.cos ϕ := by linarith
    exact mul_pos ht.1 this
  · linarith [ht.1]
  · push Not at h1 h2
    have hα := arcAlpha_bounds h1 h2 ht.2
    have hρ := arcRho_ge_one h1 h2 ht.2
    have hcos_nn : 0 ≤ Real.cos (arcAlpha ϕ t) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], le_of_lt hα.2⟩
    nlinarith

lemma curvePos_snd_nonneg {ϕ t : ℝ} (hϕ0 : 0 ≤ ϕ) (hϕpi : ϕ ≤ Real.pi)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ (curvePos ϕ t).2 := by
  unfold curvePos
  split_ifs with h1 h2
  · exact Real.sin_nonneg_of_nonneg_of_le_pi hϕ0 hϕpi
  · linarith
  · push Not at h1 h2
    have hα := arcAlpha_bounds h1 h2 ht.2
    have hρ := arcRho_ge_one h1 h2 ht.2
    have hsin_nn : 0 ≤ Real.sin (arcAlpha ϕ t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    exact mul_nonneg (by linarith) hsin_nn

lemma curvePos_snd_pos {ϕ t : ℝ} (hϕ0 : 0 < ϕ) (hϕpi : ϕ < Real.pi)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < (curvePos ϕ t).2 := by
  unfold curvePos
  split_ifs with h1 h2
  · exact Real.sin_pos_of_pos_of_lt_pi hϕ0 hϕpi
  · linarith
  · push Not at h1 h2
    have hα := arcAlpha_bounds h1 h2 ht.2
    have hρ := arcRho_ge_one h1 h2 ht.2
    have hsin_pos : 0 < Real.sin (arcAlpha ϕ t) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
    exact mul_pos (by linarith) hsin_pos

lemma curvePos_dist_ge_one {ϕ t : ℝ} (_hϕ0 : 0 ≤ ϕ) (hϕpi : ϕ ≤ Real.pi)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ((curvePos ϕ t).1 - 2) ^ 2 + (curvePos ϕ t).2 ^ 2 := by
  unfold curvePos
  split_ifs with h1 h2
  · have hcos_le : Real.cos ϕ ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
    have h2c : 0 ≤ 2 + Real.cos ϕ := by linarith [Real.neg_one_le_cos ϕ]
    have hrt : t * (2 + Real.cos ϕ) ≤ 2 + Real.cos ϕ := by nlinarith [ht.2]
    have hsub : -Real.cos ϕ ≤ 2 - t * (2 + Real.cos ϕ) := by linarith
    have hsq : Real.cos ϕ ^ 2 ≤ (t * (2 + Real.cos ϕ) - 2) ^ 2 := by nlinarith
    have hcs := Real.cos_sq_add_sin_sq ϕ
    linarith
  · push Not at h1
    have hz : 1 < 1 + (Real.pi / 2 - ϕ) := by linarith
    nlinarith
  · push Not at h1 h2
    have hρ := arcRho_ge_one h1 h2 ht.2
    have hcs := Real.cos_sq_add_sin_sq (arcAlpha ϕ t)
    dsimp only
    have hval : (2 + arcRho ϕ t * Real.cos (arcAlpha ϕ t) - 2) ^ 2 +
        (arcRho ϕ t * Real.sin (arcAlpha ϕ t)) ^ 2 = arcRho ϕ t ^ 2 := by
      calc (2 + arcRho ϕ t * Real.cos (arcAlpha ϕ t) - 2) ^ 2 +
            (arcRho ϕ t * Real.sin (arcAlpha ϕ t)) ^ 2
          = arcRho ϕ t ^ 2 *
              (Real.cos (arcAlpha ϕ t) ^ 2 + Real.sin (arcAlpha ϕ t) ^ 2) := by ring
        _ = arcRho ϕ t ^ 2 := by rw [hcs, mul_one]
    nlinarith

lemma curvePos_eq_imp {ϕ₁ ϕ₂ t₁ t₂ : ℝ}
    (hϕ10 : 0 ≤ ϕ₁) (hϕ1pi : ϕ₁ ≤ Real.pi)
    (hϕ20 : 0 ≤ ϕ₂) (hϕ2pi : ϕ₂ ≤ Real.pi)
    (ht1 : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht2 : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (heq : curvePos ϕ₁ t₁ = curvePos ϕ₂ t₂) :
    ϕ₁ = ϕ₂ ∧ t₁ = t₂ := by
  have hfst := congrArg Prod.fst heq
  have hsnd := congrArg Prod.snd heq
  by_cases h1 : Real.pi / 2 ≤ ϕ₁ <;> by_cases h2 : Real.pi / 2 ≤ ϕ₂
  · simp only [curvePos, if_pos h1, if_pos h2] at hfst hsnd
    have hsin_inj : ϕ₁ = ϕ₂ := by
      have hs : Real.sin (Real.pi - ϕ₁) = Real.sin (Real.pi - ϕ₂) := by
        simpa [Real.sin_pi_sub] using hsnd
      have hsub : Real.pi - ϕ₁ = Real.pi - ϕ₂ :=
        Real.injOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
          ⟨by linarith [Real.pi_pos], by linarith⟩ hs
      linarith
    subst hsin_inj
    have hpos : (2 + Real.cos ϕ₁) ≠ 0 := by linarith [Real.neg_one_le_cos ϕ₁]
    exact ⟨rfl, mul_right_cancel₀ hpos hfst⟩
  · push Not at h2
    by_cases ht2' : t₂ ≤ 1 / 2
    · simp only [curvePos, if_pos h1, if_neg (not_le.mpr h2), if_pos ht2'] at hsnd
      have : Real.sin ϕ₁ ≤ 1 := Real.sin_le_one ϕ₁
      linarith
    · push Not at ht2'
      simp only [curvePos, if_pos h1, if_neg (not_le.mpr h2),
        if_neg (not_le.mpr ht2')] at hfst
      have hcos1 : Real.cos ϕ₁ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le h1 (by linarith [Real.pi_pos])
      have hr1 : t₁ * (2 + Real.cos ϕ₁) ≤ 2 := by nlinarith [ht1.2, Real.neg_one_le_cos ϕ₁]
      have hα2 := arcAlpha_bounds h2 ht2' ht2.2
      have hρ2 := arcRho_ge_one h2 ht2' ht2.2
      have hcos2 : 0 < Real.cos (arcAlpha ϕ₂ t₂) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2.2⟩
      nlinarith
  · push Not at h1
    by_cases ht1' : t₁ ≤ 1 / 2
    · simp only [curvePos, if_neg (not_le.mpr h1), if_pos ht1', if_pos h2] at hsnd
      have : Real.sin ϕ₂ ≤ 1 := Real.sin_le_one ϕ₂
      linarith
    · push Not at ht1'
      simp only [curvePos, if_neg (not_le.mpr h1),
        if_neg (not_le.mpr ht1'), if_pos h2] at hfst
      have hcos2 : Real.cos ϕ₂ ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le h2 (by linarith [Real.pi_pos])
      have hr2 : t₂ * (2 + Real.cos ϕ₂) ≤ 2 := by nlinarith [ht2.2, Real.neg_one_le_cos ϕ₂]
      have hα1 := arcAlpha_bounds h1 ht1' ht1.2
      have hρ1 := arcRho_ge_one h1 ht1' ht1.2
      have hcos1 : 0 < Real.cos (arcAlpha ϕ₁ t₁) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1.2⟩
      nlinarith
  · push Not at h1 h2
    by_cases ht1' : t₁ ≤ 1 / 2 <;> by_cases ht2' : t₂ ≤ 1 / 2
    · simp only [curvePos, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2),
        if_pos ht1', if_pos ht2'] at hfst hsnd
      exact ⟨by linarith, by linarith⟩
    · push Not at ht2'
      simp only [curvePos, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2),
        if_pos ht1', if_neg (not_le.mpr ht2')] at hfst
      have hα2 := arcAlpha_bounds h2 ht2' ht2.2
      have hρ2 := arcRho_ge_one h2 ht2' ht2.2
      have hcos2 : 0 < Real.cos (arcAlpha ϕ₂ t₂) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα2.2⟩
      nlinarith
    · push Not at ht1'
      simp only [curvePos, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2),
        if_neg (not_le.mpr ht1'), if_pos ht2'] at hfst
      have hα1 := arcAlpha_bounds h1 ht1' ht1.2
      have hρ1 := arcRho_ge_one h1 ht1' ht1.2
      have hcos1 : 0 < Real.cos (arcAlpha ϕ₁ t₁) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα1.2⟩
      nlinarith
    · push Not at ht1' ht2'
      simp only [curvePos, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2),
        if_neg (not_le.mpr ht1'), if_neg (not_le.mpr ht2')] at hfst hsnd
      have hα1 := arcAlpha_bounds h1 ht1' ht1.2
      have hρ1 := arcRho_ge_one h1 ht1' ht1.2
      have hα2 := arcAlpha_bounds h2 ht2' ht2.2
      have hρ2 := arcRho_ge_one h2 ht2' ht2.2
      have hrc : arcRho ϕ₁ t₁ * Real.cos (arcAlpha ϕ₁ t₁) =
          arcRho ϕ₂ t₂ * Real.cos (arcAlpha ϕ₂ t₂) := by linarith
      have hsq : arcRho ϕ₁ t₁ ^ 2 = arcRho ϕ₂ t₂ ^ 2 := by
        have hc1 := Real.cos_sq_add_sin_sq (arcAlpha ϕ₁ t₁)
        have hc2 := Real.cos_sq_add_sin_sq (arcAlpha ϕ₂ t₂)
        calc arcRho ϕ₁ t₁ ^ 2
            = arcRho ϕ₁ t₁ ^ 2 *
                (Real.cos (arcAlpha ϕ₁ t₁) ^ 2 + Real.sin (arcAlpha ϕ₁ t₁) ^ 2) := by
                rw [hc1, mul_one]
          _ = (arcRho ϕ₁ t₁ * Real.cos (arcAlpha ϕ₁ t₁)) ^ 2 +
              (arcRho ϕ₁ t₁ * Real.sin (arcAlpha ϕ₁ t₁)) ^ 2 := by ring
          _ = (arcRho ϕ₂ t₂ * Real.cos (arcAlpha ϕ₂ t₂)) ^ 2 +
              (arcRho ϕ₂ t₂ * Real.sin (arcAlpha ϕ₂ t₂)) ^ 2 := by rw [hrc, hsnd]
          _ = arcRho ϕ₂ t₂ ^ 2 *
                (Real.cos (arcAlpha ϕ₂ t₂) ^ 2 + Real.sin (arcAlpha ϕ₂ t₂) ^ 2) := by ring
          _ = arcRho ϕ₂ t₂ ^ 2 := by rw [hc2, mul_one]
      have hρeq : arcRho ϕ₁ t₁ = arcRho ϕ₂ t₂ := by nlinarith
      have hρ2_pos : 0 < arcRho ϕ₂ t₂ := by linarith
      have hcoseq : Real.cos (arcAlpha ϕ₁ t₁) = Real.cos (arcAlpha ϕ₂ t₂) := by
        rw [hρeq] at hrc
        exact mul_left_cancel₀ hρ2_pos.ne' hrc
      have hαeq : arcAlpha ϕ₁ t₁ = arcAlpha ϕ₂ t₂ :=
        Real.injOn_cos ⟨by linarith, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith [Real.pi_pos]⟩ hcoseq
      have hϕeq : ϕ₁ = ϕ₂ := by
        unfold arcRho at hρeq
        linarith
      subst hϕeq
      have hteq : t₁ = t₂ := by
        unfold arcAlpha at hαeq
        have hpos : 0 < Real.pi / 2 - ϕ₁ := by linarith
        have hmul : (2 * t₁ - 1) * (Real.pi / 2 - ϕ₁) = (2 * t₂ - 1) * (Real.pi / 2 - ϕ₁) := by
          linarith
        have h2t := mul_right_cancel₀ hpos.ne' hmul
        linarith
      exact ⟨rfl, hteq⟩

noncomputable def torusCurve (φ : Circle) (t : ℝ) : ℝ × ℝ :=
  let ϕ := Complex.arg (φ : ℂ)
  if 0 ≤ ϕ then
    curvePos ϕ t
  else
    let p := curvePos (-ϕ) t
    (p.1, -p.2)

lemma torusCurve_continuousOn (φ : Circle) : ContinuousOn (torusCurve φ) (Set.Icc 0 1) := by
  unfold torusCurve
  dsimp only
  split_ifs
  · exact curvePos_continuousOn _
  · exact (continuous_fst.comp_continuousOn (curvePos_continuousOn _)).prodMk
      (continuous_neg.comp_continuousOn
        (continuous_snd.comp_continuousOn (curvePos_continuousOn _)))

lemma torusCurve_zero_fst (φ : Circle) : (torusCurve φ 0).1 = 0 := by
  unfold torusCurve
  dsimp only
  split_ifs <;> exact curvePos_zero_fst _

lemma torusCurve_one (φ : Circle) :
    torusCurve φ 1 = (2 + (φ : ℂ).re, (φ : ℂ).im) := by
  unfold torusCurve
  dsimp only
  split_ifs
  · rw [curvePos_one, circle_cos_arg, circle_sin_arg]
  · rw [curvePos_one, Real.cos_neg, Real.sin_neg, neg_neg, circle_cos_arg, circle_sin_arg]

lemma torusCurve_fst_pos (φ : Circle) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    0 < (torusCurve φ t).1 := by
  unfold torusCurve
  dsimp only
  have harg := Complex.arg_mem_Ioc (φ : ℂ)
  split_ifs with h0
  · exact curvePos_fst_pos h0 harg.2 ht
  · push Not at h0
    exact curvePos_fst_pos (by linarith) (by linarith [harg.1]) ht

lemma torusCurve_dist_ge_one (φ : Circle) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ ((torusCurve φ t).1 - 2) ^ 2 + (torusCurve φ t).2 ^ 2 := by
  unfold torusCurve
  dsimp only
  have harg := Complex.arg_mem_Ioc (φ : ℂ)
  split_ifs with h0
  · exact curvePos_dist_ge_one (ϕ := Complex.arg (φ : ℂ)) h0 harg.2 ht
  · push Not at h0
    have h := curvePos_dist_ge_one (ϕ := -Complex.arg (φ : ℂ))
      (by linarith) (by linarith [harg.1]) ht
    simpa [neg_sq] using h

lemma torusCurve_eq_imp {φ₁ φ₂ : Circle} {t₁ t₂ : ℝ}
    (ht1 : t₁ ∈ Set.Icc (0 : ℝ) 1) (ht2 : t₂ ∈ Set.Icc (0 : ℝ) 1)
    (heq : torusCurve φ₁ t₁ = torusCurve φ₂ t₂) :
    φ₁ = φ₂ ∧ t₁ = t₂ := by
  have ha1 := Complex.arg_mem_Ioc (φ₁ : ℂ)
  have ha2 := Complex.arg_mem_Ioc (φ₂ : ℂ)
  unfold torusCurve at heq
  dsimp only at heq
  split_ifs at heq with h1 h2 h3
  · obtain ⟨hϕ, ht⟩ := curvePos_eq_imp h1 ha1.2 h2 ha2.2 ht1 ht2 heq
    exact ⟨circle_eq_of_arg_eq hϕ, ht⟩
  · push Not at h2
    have hnn : 0 ≤ (curvePos (Complex.arg (φ₁ : ℂ)) t₁).2 := curvePos_snd_nonneg h1 ha1.2 ht1
    have hpos : 0 < (curvePos (-Complex.arg (φ₂ : ℂ)) t₂).2 :=
      curvePos_snd_pos (by linarith) (by linarith [ha2.1]) ht2
    have hsnd := congrArg Prod.snd heq
    dsimp at hsnd
    linarith
  · push Not at h1
    have hpos : 0 < (curvePos (-Complex.arg (φ₁ : ℂ)) t₁).2 :=
      curvePos_snd_pos (by linarith) (by linarith [ha1.1]) ht1
    have hnn : 0 ≤ (curvePos (Complex.arg (φ₂ : ℂ)) t₂).2 := curvePos_snd_nonneg h3 ha2.2 ht2
    have hsnd := congrArg Prod.snd heq
    dsimp at hsnd
    linarith
  · push Not at h1 h3
    have heq' : curvePos (-Complex.arg (φ₁ : ℂ)) t₁ = curvePos (-Complex.arg (φ₂ : ℂ)) t₂ := by
      apply Prod.ext
      · have hfst := congrArg Prod.fst heq; dsimp at hfst; exact hfst
      · have hsnd := congrArg Prod.snd heq; dsimp at hsnd; linarith
    obtain ⟨hϕ, ht⟩ := curvePos_eq_imp (by linarith) (by linarith [ha1.1])
      (by linarith) (by linarith [ha2.1]) ht1 ht2 heq'
    exact ⟨circle_eq_of_arg_eq (by linarith), ht⟩

noncomputable def coreCurve (φ₀ : Circle) (t : ℝ) : ℝ × ℝ :=
  if t ≤ 1 / 2 then
    torusCurve φ₀ (2 * t)
  else
    (2 + (2 - 2 * t) * (φ₀ : ℂ).re, (2 - 2 * t) * (φ₀ : ℂ).im)

lemma coreCurve_continuousOn (φ₀ : Circle) : ContinuousOn (coreCurve φ₀) (Set.Icc 0 1) := by
  unfold coreCurve
  have hf : ContinuousOn (fun t : ℝ => torusCurve φ₀ (2 * t)) (Set.Icc 0 (1 / 2)) := by
    refine (torusCurve_continuousOn φ₀).comp (continuous_const.mul continuous_id).continuousOn ?_
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hg : ContinuousOn
      (fun t : ℝ => (2 + (2 - 2 * t) * (φ₀ : ℂ).re, (2 - 2 * t) * (φ₀ : ℂ).im))
      (Set.Icc (1 / 2) 1) := by
    have hlin : Continuous (fun t : ℝ => 2 - 2 * t) :=
      continuous_const.sub (continuous_const.mul continuous_id)
    exact ((continuous_const.add (hlin.mul continuous_const)).prodMk
      (hlin.mul continuous_const)).continuousOn
  rw [Icc_zero_one_eq_union]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · refine hf.congr fun t ht => ?_
    rw [if_pos ht.2]
  · refine hg.congr fun t ht => ?_
    by_cases hle : t ≤ 1 / 2
    · have heq : t = 1 / 2 := le_antisymm hle ht.1
      subst heq
      rw [if_pos le_rfl]
      dsimp only
      have h21 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
      rw [h21, torusCurve_one]
      ext <;> dsimp <;> ring
    · rw [if_neg hle]

lemma coreCurve_zero_fst (φ₀ : Circle) : (coreCurve φ₀ 0).1 = 0 := by
  unfold coreCurve
  simp [torusCurve_zero_fst]

lemma coreCurve_one (φ₀ : Circle) : coreCurve φ₀ 1 = (2, 0) := by
  unfold coreCurve
  norm_num

lemma coreCurve_fst_pos (φ₀ : Circle) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    0 < (coreCurve φ₀ t).1 := by
  unfold coreCurve
  split_ifs with hle
  · exact torusCurve_fst_pos φ₀ ⟨by linarith [ht.1], by linarith⟩
  · push Not at hle
    have hre : -1 ≤ (φ₀ : ℂ).re := circle_re_ge_neg_one φ₀
    have h2t_nn : 0 ≤ 2 - 2 * t := by linarith [ht.2]
    have h2t_lt : 2 - 2 * t < 1 := by linarith
    nlinarith

lemma coreSegment_dist_lt_one (φ₀ : Circle) {t : ℝ} (ht1 : 1 / 2 < t) (ht2 : t ≤ 1) :
    ((2 + (2 - 2 * t) * (φ₀ : ℂ).re) - 2) ^ 2 + ((2 - 2 * t) * (φ₀ : ℂ).im) ^ 2 < 1 := by
  have hc := circle_re_sq_add_im_sq φ₀
  have hval : ((2 + (2 - 2 * t) * (φ₀ : ℂ).re) - 2) ^ 2 + ((2 - 2 * t) * (φ₀ : ℂ).im) ^ 2 =
      (2 - 2 * t) ^ 2 := by
    calc ((2 + (2 - 2 * t) * (φ₀ : ℂ).re) - 2) ^ 2 + ((2 - 2 * t) * (φ₀ : ℂ).im) ^ 2
        = (2 - 2 * t) ^ 2 * ((φ₀ : ℂ).re ^ 2 + (φ₀ : ℂ).im ^ 2) := by ring
      _ = (2 - 2 * t) ^ 2 := by rw [hc, mul_one]
  rw [hval]
  nlinarith

lemma coreCurve_injOn (φ₀ : Circle) : Set.InjOn (coreCurve φ₀) (Set.Icc 0 1) := by
  intro t₁ ht1 t₂ ht2 heq
  by_cases h1 : t₁ ≤ 1 / 2 <;> by_cases h2 : t₂ ≤ 1 / 2
  · simp only [coreCurve, if_pos h1, if_pos h2] at heq
    have := (torusCurve_eq_imp ⟨by linarith [ht1.1], by linarith⟩
      ⟨by linarith [ht2.1], by linarith⟩ heq).2
    linarith
  · push Not at h2
    simp only [coreCurve, if_pos h1, if_neg (not_le.mpr h2)] at heq
    have hge := torusCurve_dist_ge_one φ₀ (t := 2 * t₁) ⟨by linarith [ht1.1], by linarith⟩
    have hlt := coreSegment_dist_lt_one φ₀ h2 ht2.2
    rw [heq] at hge
    dsimp only at hge
    linarith
  · push Not at h1
    simp only [coreCurve, if_neg (not_le.mpr h1), if_pos h2] at heq
    have hge := torusCurve_dist_ge_one φ₀ (t := 2 * t₂) ⟨by linarith [ht2.1], by linarith⟩
    have hlt := coreSegment_dist_lt_one φ₀ h1 ht1.2
    rw [← heq] at hge
    dsimp only at hge
    linarith
  · push Not at h1 h2
    simp only [coreCurve, if_neg (not_le.mpr h1), if_neg (not_le.mpr h2)] at heq
    have hfst := congrArg Prod.fst heq
    have hsnd := congrArg Prod.snd heq
    dsimp at hfst hsnd
    have h1' : (2 - 2 * t₁) * (φ₀ : ℂ).re = (2 - 2 * t₂) * (φ₀ : ℂ).re := by linarith
    have hc := circle_re_sq_add_im_sq φ₀
    have hsq : (2 - 2 * t₁) ^ 2 = (2 - 2 * t₂) ^ 2 := by
      calc (2 - 2 * t₁) ^ 2
          = (2 - 2 * t₁) ^ 2 * ((φ₀ : ℂ).re ^ 2 + (φ₀ : ℂ).im ^ 2) := by rw [hc, mul_one]
        _ = ((2 - 2 * t₁) * (φ₀ : ℂ).re) ^ 2 + ((2 - 2 * t₁) * (φ₀ : ℂ).im) ^ 2 := by ring
        _ = ((2 - 2 * t₂) * (φ₀ : ℂ).re) ^ 2 + ((2 - 2 * t₂) * (φ₀ : ℂ).im) ^ 2 := by
              rw [h1', hsnd]
        _ = (2 - 2 * t₂) ^ 2 * ((φ₀ : ℂ).re ^ 2 + (φ₀ : ℂ).im ^ 2) := by ring
        _ = (2 - 2 * t₂) ^ 2 := by rw [hc, mul_one]
    nlinarith [ht1.2, ht2.2]

lemma coreCurve_disjoint_torusCurve {φ₀ φ : Circle} (hne : φ ≠ φ₀) :
    ∀ t₁ ∈ Set.Icc (0 : ℝ) 1, ∀ t₂ ∈ Set.Icc (0 : ℝ) 1,
      coreCurve φ₀ t₁ ≠ torusCurve φ t₂ := by
  intro t₁ ht1 t₂ ht2 heq
  by_cases h1 : t₁ ≤ 1 / 2
  · simp only [coreCurve, if_pos h1] at heq
    have hφ := (torusCurve_eq_imp ⟨by linarith [ht1.1], by linarith⟩ ht2 heq).1
    exact hne hφ.symm
  · push Not at h1
    simp only [coreCurve, if_neg (not_le.mpr h1)] at heq
    have hge := torusCurve_dist_ge_one φ ht2
    have hlt := coreSegment_dist_lt_one φ₀ h1 ht1.2
    rw [← heq] at hge
    dsimp only at hge
    linarith

/-! ### Section 8: Removing Any Single Ring Leaves a Simultaneously Unlinked Family -/

lemma isEmbeddedDisk_torusCurve (φ : Circle) :
    IsEmbeddedDisk (Set.range (revolve (torusCurve φ))) (brunnianFamily (some φ)) := by
  refine ⟨revolve (torusCurve φ), ?_, rfl, ?_⟩
  · refine revolve_isEmbedding (torusCurve_continuousOn φ) ?_ (torusCurve_zero_fst φ)
      (fun _ ht => torusCurve_fst_pos φ ht)
    intro t₁ ht1 t₂ ht2 h
    exact (torusCurve_eq_imp ht1 ht2 h).2
  · rw [revolve_bdry_circle (torusCurve_one φ)]
    rfl

lemma isEmbeddedDisk_coreCurve (φ₀ : Circle) :
    IsEmbeddedDisk (Set.range (revolve (coreCurve φ₀))) (brunnianFamily none) := by
  refine ⟨revolve (coreCurve φ₀), ?_, rfl, ?_⟩
  · exact revolve_isEmbedding (coreCurve_continuousOn φ₀) (coreCurve_injOn φ₀)
      (coreCurve_zero_fst φ₀) (fun _ ht => coreCurve_fst_pos φ₀ ht)
  · rw [revolve_bdry_circle (coreCurve_one φ₀)]
    rfl

lemma brunnianFamily_remove_unlinked (j : Option Circle) :
    IsSimultaneouslyUnlinked (fun i : {i : Option Circle // i ≠ j} => brunnianFamily i.1) := by
  cases j with
  | none =>
    refine ⟨fun i => match i.1 with
      | none => ∅
      | some φ => Set.range (revolve (torusCurve φ)), ?_, ?_⟩
    · intro ⟨i, hi⟩
      cases i with
      | none => exact (hi rfl).elim
      | some φ => exact isEmbeddedDisk_torusCurve φ
    · intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hne
      cases i₁ with
      | none => exact (hi₁ rfl).elim
      | some φ₁ =>
        cases i₂ with
        | none => exact (hi₂ rfl).elim
        | some φ₂ =>
          have hφ : φ₁ ≠ φ₂ := fun h => hne (Subtype.ext (congrArg some h))
          exact revolve_disjoint (torusCurve_zero_fst φ₁) (fun _ ht => torusCurve_fst_pos φ₁ ht)
            (torusCurve_zero_fst φ₂) (fun _ ht => torusCurve_fst_pos φ₂ ht)
            (fun t₁ ht1 t₂ ht2 h => hφ (torusCurve_eq_imp ht1 ht2 h).1)
  | some φ₀ =>
    refine ⟨fun i => match i.1 with
      | none => Set.range (revolve (coreCurve φ₀))
      | some φ => Set.range (revolve (torusCurve φ)), ?_, ?_⟩
    · intro ⟨i, _⟩
      cases i with
      | none => exact isEmbeddedDisk_coreCurve φ₀
      | some φ => exact isEmbeddedDisk_torusCurve φ
    · intro ⟨i₁, hi₁⟩ ⟨i₂, hi₂⟩ hne
      cases i₁ with
      | none =>
        cases i₂ with
        | none => exact (hne (Subtype.ext rfl)).elim
        | some φ₂ =>
          have hφ : φ₂ ≠ φ₀ := fun h => hi₂ (congrArg some h)
          exact revolve_disjoint (coreCurve_zero_fst φ₀) (fun _ ht => coreCurve_fst_pos φ₀ ht)
            (torusCurve_zero_fst φ₂) (fun _ ht => torusCurve_fst_pos φ₂ ht)
            (coreCurve_disjoint_torusCurve hφ)
      | some φ₁ =>
        cases i₂ with
        | none =>
          have hφ : φ₁ ≠ φ₀ := fun h => hi₁ (congrArg some h)
          exact (revolve_disjoint (coreCurve_zero_fst φ₀) (fun _ ht => coreCurve_fst_pos φ₀ ht)
            (torusCurve_zero_fst φ₁) (fun _ ht => torusCurve_fst_pos φ₁ ht)
            (coreCurve_disjoint_torusCurve hφ)).symm
        | some φ₂ =>
          have hφ : φ₁ ≠ φ₂ := fun h => hne (Subtype.ext (congrArg some h))
          exact revolve_disjoint (torusCurve_zero_fst φ₁) (fun _ ht => torusCurve_fst_pos φ₁ ht)
            (torusCurve_zero_fst φ₂) (fun _ ht => torusCurve_fst_pos φ₂ ht)
            (fun t₁ ht1 t₂ ht2 h => hφ (torusCurve_eq_imp ht1 ht2 h).1)

theorem main_proof :
    ∃ (ι : Type) (C : ι → Set E3),
      Uncountable ι ∧
      (∀ i, IsSimpleClosedCurve (C i)) ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      IsCompact (⋃ i, C i) ∧
      IsLinked C ∧
      ∀ j : ι, IsSimultaneouslyUnlinked (fun i : {i : ι // i ≠ j} => C i.1) :=
  ⟨Option Circle, brunnianFamily, uncountable_option_circle,
    brunnianFamily_isSimpleClosedCurve, brunnianFamily_pairwise_disjoint,
    brunnianFamily_isCompact_iUnion, brunnianFamily_isLinked,
    brunnianFamily_remove_unlinked⟩

end OMA.S_mo_272186.Proof

theorem OMA.solution : type_of% @OMA.S_mo_272186.main :=
  OMA.S_mo_272186.Proof.main_proof
