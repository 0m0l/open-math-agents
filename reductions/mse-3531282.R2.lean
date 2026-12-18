import OMAStatements.S_mse_3531282

/-!
# Prescribed singular values on the disk and the critical polar scale

Credit: @vick33 (Codex, GPT-6 and GPT-6.2 Sol). Dmitri Panov gave the polar construction
for s < 1/2 in MathOverflow 352982. @perturbedmuffin (PR #118610) reported numerical
evidence for a translated target up to 0.55. Here a rational interval certificate and
the singular-value calculation prove existence for every 0 < s ≤ 56067/100000, including
the boundary. The remaining subproblems follow the original injectivity threshold.

For 1/2 ≤ s ≤ 56067/100000 place the source origin at (-10000001/10000000,0) and translate
the target by (-753/5000,0). The source disk gives r ≤ 2a cos(t). Along a target ray
the squared norm is quadratic in the radius. The two bounding cosine polynomials
come from successive derivative inequalities; the 981 terminal intervals at the upper endpoint in
the angular subdivision are checked by the Lean kernel.

The obstruction also applies to variable-angle compressive chord frames. The scalar
comparison bounds the vertical extent below by the maximum radial reference height.
Separate lemmas identify the relation of the input and output angles in regular coordinates.

The sharp endpoint of the full translated polar family is formalized at the end of the file.
The same threshold classifies all normalized smooth regular fields of complete straight
compressive chords, including impossibility at equality.
It is the unique critical scale at which the continuous strictly increasing first-quadrant
height equals one. Equality already prevents every positive exterior source shift.

The critical value lies strictly between 0.5606799478209215303605 and
0.5606799478209215303606. The estimate uses a unique stationary angle, concavity and
rational bounds for the sine and cosine series. Arbitrary radial changes of phase and
pointwise radial dilations cannot extend the range of the translated polar construction.

The same sharp cutoff classifies all smooth exterior equivariant maps with positive radial
profile, arbitrary radial twist and positive angular multiplier, including noninjective maps.
The main statements are OMA.Equivariant.all_polar_threshold and
OMA.PolarCutoff.critical_value_bounds. A smooth injective, area-preserving map would have
to cover the target disk and preserve its boundary. Reflected boundary pairs would then
force the radial phase to be constant. The two singular values would force a linear
radial profile, and the equal disk widths would force its scale to be one.

A noninjective map must wrap around the polar origin. The Jacobian supplies a first
integral for the squared radial profile, and the angular stretch bounds constrain the
location of the source center. At the stationary angle of the critical translated map,
a symmetric pair of source boundary points has image separation strictly greater than
the target diameter at every scale at or above the cutoff. The translated construction
itself supplies the converse below the cutoff.

The classification extends to every polar center distance and every real angular multiplier.
Negative multipliers force the smaller singular value below 1/√8 by the area equation,
angular stretch at the nearest radius and full winding. If the polar origin is inside the
disk or on its boundary, even radial dependence of the output norm alone forces the map
to be conformal at that origin. Three explicit inward unit directions give this local
obstruction using only first derivatives.

Finally, radial dependence of the output norm alone forces the affine angular law on an
exterior disk. Nondegeneracy excludes collapsed interior circles; a smooth angle lift
exists on the disk interior. Area fixes its angular derivative at each radius. Energy at
three angles shows that this derivative is constant across radii. Continuity and a uniform
lower bound on the angular stretch extend the representation to the boundary. The theorem
OMA.Concentric.concentric_threshold gives the same sharp range under this geometric
hypothesis without any angular ansatz.

Source: https://mathoverflow.net/questions/352982/
Earlier reduction: https://github.com/lefttosolve2/open-math-agents/pull/118610
-/

namespace OMA.DiskConstruction

open S_mse_3531282
open scoped ContDiff

/-- Open half-plane on which the translated first coordinate is positive. -/
private def domain (a : ℝ) : Set R2 := {x | 0 < a + x 0}

/-- Distance from the shifted polar origin. -/
private noncomputable def radius (a : ℝ) (x : R2) : ℝ :=
  Real.sqrt ((a + x 0)^2 + (x 1)^2)

/-- The polar angle after the reciprocal-square angular scaling. -/
private noncomputable def angle (a s : ℝ) (x : R2) : ℝ :=
  Real.arctan (x 1 / (a + x 0)) / s^2

/-- Radially stretch by `s`, scale the angle, and translate the image. -/
private noncomputable def diskMap (a c s : ℝ) (x : R2) : R2 :=
  WithLp.toLp 2 ![s * radius a x * Real.cos (angle a s x) - c,
    s * radius a x * Real.sin (angle a s x)]

@[simp] theorem diskMap_zero (a c s : ℝ) (x : R2) :
    diskMap a c s x 0 = s * radius a x * Real.cos (angle a s x) - c := rfl

@[simp] theorem diskMap_one (a c s : ℝ) (x : R2) :
    diskMap a c s x 1 = s * radius a x * Real.sin (angle a s x) := rfl

private noncomputable def coord (i : Fin 2) : R2 →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 => ℝ) i

@[simp] private theorem coord_apply (i : Fin 2) (x : R2) : coord i x = x i := rfl

theorem domain_open (a : ℝ) : IsOpen (domain a) := by
  refine isOpen_lt continuous_const ?_
  exact continuous_const.add (coord 0).continuous

theorem disk_subset_domain {a : ℝ} (ha : 1 < a) : closedDisk ⊆ domain a := by
  intro x hx
  have hnorm : ‖x‖ ≤ 1 := by
    simpa only [closedDisk, Metric.mem_closedBall, dist_zero_right] using hx
  have hcoord : |x 0| ≤ 1 :=
    (Real.norm_eq_abs (x 0) ▸ PiLp.norm_apply_le x (0 : Fin 2)).trans hnorm
  change 0 < a + x 0
  linarith [(abs_le.mp hcoord).1]

private theorem squared_radius_pos {a : ℝ} {x : R2} (hx : x ∈ domain a) :
    0 < (a + x 0)^2 + (x 1)^2 := by
  exact add_pos_of_pos_of_nonneg (sq_pos_of_pos hx) (sq_nonneg _)

theorem diskMap_smooth (a c s : ℝ) :
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (diskMap a c s) (domain a) := by
  have hc (i : Fin 2) :
      ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : R2 => v i) (domain a) :=
    (coord i).contDiff.contDiffOn
  have hw : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun v : R2 => a + v 0) (domain a) :=
    contDiffOn_const.add (hc 0)
  have hr : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (radius a) (domain a) :=
    ((hw.pow 2).add ((hc 1).pow 2)).sqrt (fun _ hx => (squared_radius_pos hx).ne')
  have ht : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (angle a s) (domain a) :=
    (((hc 1).div hw (fun _ hx => (show 0 < a + _ from hx).ne')).arctan).div_const (s^2)
  apply (contDiffOn_piLp 2).2
  intro i
  fin_cases i
  · change ContDiffOn ℝ _ (fun v : R2 => s * radius a v * Real.cos (angle a s v) - c) _
    exact ((contDiffOn_const.mul hr).mul ht.cos).sub contDiffOn_const
  · change ContDiffOn ℝ _ (fun v : R2 => s * radius a v * Real.sin (angle a s v)) _
    exact (contDiffOn_const.mul hr).mul ht.sin


theorem radius_pos {a : ℝ} {x : R2} (hx : x ∈ domain a) :
    0 < radius a x :=
  Real.sqrt_pos.2 (squared_radius_pos hx)

theorem radius_sq (a : ℝ) (x : R2) :
    (radius a x)^2 = (a + x 0)^2 + (x 1)^2 :=
  Real.sq_sqrt (by positivity)

private theorem hasFDerivAt_w (a : ℝ) (x : R2) :
    HasFDerivAt (fun v : R2 => a + v 0) (coord 0) x :=
  (coord 0).hasFDerivAt.const_add a

private theorem hasFDerivAt_y (x : R2) :
    HasFDerivAt (fun v : R2 => v 1) (coord 1) x :=
  (coord 1).hasFDerivAt

private theorem hasFDerivAt_radius {a : ℝ} {x : R2} (hx : x ∈ domain a) :
    HasFDerivAt (radius a)
      (((a + x 0) / radius a x) • coord 0 + (x 1 / radius a x) • coord 1) x := by
  have h := (((hasFDerivAt_w a x).pow 2).add ((hasFDerivAt_y x).pow 2)).sqrt
    (squared_radius_pos hx).ne'
  change HasFDerivAt (radius a) _ x at h
  apply h.congr_fderiv
  ext v
  simp [radius, nsmul_eq_mul]
  field_simp [(Real.sqrt_pos.2 (squared_radius_pos hx)).ne']

private theorem hasFDerivAt_angle {a s : ℝ} {x : R2} (hx : x ∈ domain a) (hs : 0 < s) :
    HasFDerivAt (angle a s)
      ((-(x 1) / (s^2 * (radius a x)^2)) • coord 0 +
        ((a + x 0) / (s^2 * (radius a x)^2)) • coord 1) x := by
  have hw : 0 < a + x 0 := hx
  have hinv := (hasDerivAt_inv hw.ne').comp_hasFDerivAt x (hasFDerivAt_w a x)
  have h := ((hasFDerivAt_y x).mul hinv).arctan.mul_const (s^2)⁻¹
  change HasFDerivAt (angle a s) _ x at h
  apply h.congr_fderiv
  ext v
  simp [radius_sq, div_eq_mul_inv]
  field_simp [hw.ne', hs.ne', (squared_radius_pos hx).ne']


private theorem diskMap_components {a c s : ℝ} {x : R2} (hx : x ∈ domain a) (hs : 0 < s) :
    let u := (a + x 0) / radius a x
    let v := x 1 / radius a x
    let C := Real.cos (angle a s x)
    let S := Real.sin (angle a s x)
    ∀ z : R2, (fderiv ℝ (diskMap a c s) x z) 0 =
      (s*C*u+s⁻¹*S*v)*z 0 + (s*C*v-s⁻¹*S*u)*z 1 ∧
      (fderiv ℝ (diskMap a c s) x z) 1 =
      (s*S*u-s⁻¹*C*v)*z 0 + (s*S*v+s⁻¹*C*u)*z 1 := by
  let u := (a + x 0) / radius a x
  let v := x 1 / radius a x
  let C := Real.cos (angle a s x)
  let S := Real.sin (angle a s x)
  have hr := radius_pos hx
  have hf : DifferentiableAt ℝ (diskMap a c s) x :=
    ((diskMap_smooth a c s).differentiableOn (by simp) x hx).differentiableAt
      ((domain_open a).mem_nhds hx)
  have p0 := (coord 0).hasFDerivAt.comp x hf.hasFDerivAt
  change HasFDerivAt (fun z => s * radius a z * Real.cos (angle a s z) - c)
    ((coord 0).comp (fderiv ℝ (diskMap a c s) x)) x at p0
  have p1 := (coord 1).hasFDerivAt.comp x hf.hasFDerivAt
  change HasFDerivAt (fun z => s * radius a z * Real.sin (angle a s z))
    ((coord 1).comp (fderiv ℝ (diskMap a c s) x)) x at p1
  have hR := hasFDerivAt_radius hx
  have hT := hasFDerivAt_angle hx hs
  have hg0 := (((hR.const_mul s).mul hT.cos).sub_const c)
  have hg1 := (hR.const_mul s).mul hT.sin
  have h0 (z : R2) : (fderiv ℝ (diskMap a c s) x z) 0 =
      (s*C*u+s⁻¹*S*v) * z 0 + (s*C*v-s⁻¹*S*u) * z 1 := by
    have e := congrArg (fun f : R2 →L[ℝ] ℝ => f z) (p0.unique hg0)
    simp at e
    rw [e]
    dsimp [C,S,u,v]
    field_simp [hs.ne', hr.ne']
    ring
  have h1 (z : R2) : (fderiv ℝ (diskMap a c s) x z) 1 =
      (s*S*u-s⁻¹*C*v) * z 0 + (s*S*v+s⁻¹*C*u) * z 1 := by
    have e := congrArg (fun f : R2 →L[ℝ] ℝ => f z) (p1.unique hg1)
    simp at e
    rw [e]
    dsimp [C,S,u,v]
    field_simp [hs.ne', hr.ne']
    ring
  exact fun z => ⟨h0 z,h1 z⟩

/-- The differential in radial and angular orthonormal frames is
`diag(s, s⁻¹)`. Its Cartesian matrix has determinant one and the stated
sum of squared entries. -/
theorem diskMap_jacobian {a c s : ℝ} {x : R2} (hx : x ∈ domain a) (hs : 0 < s) :
    let M := matrixOfCLM (fderiv ℝ (diskMap a c s) x)
    M.det = 1 ∧
      (∑ i : Fin 2, ∑ j : Fin 2, (M i j)^2) = s^2 + 1/s^2 := by
  let u := (a + x 0) / radius a x
  let v := x 1 / radius a x
  let C := Real.cos (angle a s x)
  let S := Real.sin (angle a s x)
  have hr := radius_pos hx
  have huv : u^2 + v^2 = 1 := by
    dsimp [u,v]
    field_simp [hr.ne']
    exact (radius_sq a x).symm
  have hCS : C^2 + S^2 = 1 := Real.cos_sq_add_sin_sq _
  have h0 (z : R2) := (diskMap_components (c:=c) hx hs z).1
  have h1 (z : R2) := (diskMap_components (c:=c) hx hs z).2
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![s*C*u+s⁻¹*S*v, s*C*v-s⁻¹*S*u; s*S*u-s⁻¹*C*v, s*S*v+s⁻¹*C*u]
  have hA : matrixOfCLM (fderiv ℝ (diskMap a c s) x) = A := by
    ext i j
    fin_cases i <;> fin_cases j
    · change (fderiv ℝ (diskMap a c s) x (EuclideanSpace.single 0 1)) 0 = s*C*u+s⁻¹*S*v
      simpa [EuclideanSpace.single, PiLp.single_apply] using h0 (EuclideanSpace.single 0 1)
    · change (fderiv ℝ (diskMap a c s) x (EuclideanSpace.single 1 1)) 0 = s*C*v-s⁻¹*S*u
      simpa [EuclideanSpace.single, PiLp.single_apply] using h0 (EuclideanSpace.single 1 1)
    · change (fderiv ℝ (diskMap a c s) x (EuclideanSpace.single 0 1)) 1 = s*S*u-s⁻¹*C*v
      simpa [EuclideanSpace.single, PiLp.single_apply] using h1 (EuclideanSpace.single 0 1)
    · change (fderiv ℝ (diskMap a c s) x (EuclideanSpace.single 1 1)) 1 = s*S*v+s⁻¹*C*u
      simpa [EuclideanSpace.single, PiLp.single_apply] using h1 (EuclideanSpace.single 1 1)
  dsimp only
  rw [hA]
  constructor
  · rw [Matrix.det_fin_two]
    change (s*C*u+s⁻¹*S*v)*(s*S*v+s⁻¹*C*u)-(s*C*v-s⁻¹*S*u)*(s*S*u-s⁻¹*C*v) = 1
    calc
      _ = (s*s⁻¹)*(C^2+S^2)*(u^2+v^2) := by ring
      _ = _ := by simp [hCS, huv, hs.ne']
  · simp only [Fin.sum_univ_two]
    change (s*C*u+s⁻¹*S*v)^2+(s*C*v-s⁻¹*S*u)^2+
      ((s*S*u-s⁻¹*C*v)^2+(s*S*v+s⁻¹*C*u)^2) = s^2+1/s^2
    calc
      _ = (s^2+(s⁻¹)^2)*(C^2+S^2)*(u^2+v^2) := by ring
      _ = _ := by simp [hCS, huv, inv_pow, one_div]

end OMA.DiskConstruction



namespace OMA.DiskBounds
private def upper {α : Type*} [Field α] (t : α) : α := 1 - t^2/2 + t^4/24
private def lower {α : Type*} [Field α] (t : α) : α := 1 - t^2/2 + t^4/24 - t^6/720
private def p7 {K : Type*} [Field K] (t : K) : K := t - t^3/6 + t^5/120 - t^7/5040
private def p8 {K : Type*} [Field K] (t : K) : K := 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320
private def p9 {K : Type*} [Field K] (t : K) : K := t - t^3/6 + t^5/120 - t^7/5040 + t^9/362880
private def p10 {K : Type*} [Field K] (t : K) : K := 1 - t^2/2 + t^4/24 - t^6/720 + t^8/40320 - t^10/3628800


private def checkBox (l h v w : ℚ) : Bool :=
  let z := v/h^2
  let Z := w/l^2
  let u := 2*(10000001/10000000:ℚ)*h*p8 v
  decide (u^2 - 2*(753/5000)*u*(p10 ((z+Z)/2) - (Z-z)/2) + (753/5000)^2 ≤ 1)
private def cert : ℕ → ℚ → ℚ → ℚ → ℚ → Bool
  | 0, l,h,v,w => checkBox l h v w
  | n+1, l,h,v,w =>
    if checkBox l h v w then true
    else if 8*(h-l)>w-v then
      cert n l ((l+h)/2) v w && cert n ((l+h)/2) h v w
    else
      cert n l h v ((v+w)/2) && cert n l h ((v+w)/2) w
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem cert_all : cert 24 (56067/100000) (56067/100000) 0 (18/25) = true := by decide +kernel
private theorem cos_upper {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ upper t := by
  let f := fun t : ℝ => upper t - Real.cos t
  have der (z : ℝ) : deriv f z = Real.sin z - (z-z^3/6) := by
    dsimp [f, upper]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f,upper]; fun_prop) (by dsimp [f,upper]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (by simpa using (interior_subset hz : z ∈ Set.Ici (0:ℝ))))
  have hh := mono (by simp) ht ht
  dsimp [f, upper] at hh ⊢
  simpa using hh
private theorem sin_upper {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ t-t^3/6+t^5/120 := by
  let f := fun t : ℝ => t-t^3/6+t^5/120-Real.sin t
  have der (z : ℝ) : deriv f z = upper z - Real.cos z := by
    dsimp [f, upper]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f]; fun_prop) (by dsimp [f]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (cos_upper (interior_subset hz))
  have hh := mono (by simp) ht ht
  dsimp [f] at hh
  simpa using hh
private theorem cos_lower {t : ℝ} (ht : 0 ≤ t) : lower t ≤ Real.cos t := by
  let f := fun t : ℝ => Real.cos t - lower t
  have der (z : ℝ) : deriv f z = (z-z^3/6+z^5/120) - Real.sin z := by
    dsimp [f, lower]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f,lower]; fun_prop) (by dsimp [f,lower]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (sin_upper (interior_subset hz))
  have hh := mono (by simp) ht ht
  dsimp [f,lower] at hh ⊢
  simpa using hh
private theorem bound7 {t : ℝ} (ht : 0 ≤ t) : p7 t ≤ Real.sin t := by
  let f := fun t : ℝ => Real.sin t - p7 t
  have der (z : ℝ) : deriv f z = Real.cos z - lower z := by
    dsimp [f, p7, lower]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f, p7]; fun_prop)
      (by dsimp [f, p7]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (cos_lower (interior_subset hz))
  have hh := mono (by simp) ht ht
  simpa [f, p7] using hh

private theorem bound8 {t : ℝ} (ht : 0 ≤ t) : Real.cos t ≤ p8 t := by
  let f := fun t : ℝ => p8 t - Real.cos t
  have der (z : ℝ) : deriv f z = Real.sin z - p7 z := by
    dsimp [f, p8, p7]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f, p8]; fun_prop)
      (by dsimp [f, p8]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (bound7 (interior_subset hz))
  have hh := mono (by simp) ht ht
  simpa [f, p8] using hh

private theorem bound9 {t : ℝ} (ht : 0 ≤ t) : Real.sin t ≤ p9 t := by
  let f := fun t : ℝ => p9 t - Real.sin t
  have der (z : ℝ) : deriv f z = p8 z - Real.cos z := by
    dsimp [f, p9, p8]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f, p9]; fun_prop)
      (by dsimp [f, p9]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (bound8 (interior_subset hz))
  have hh := mono (by simp) ht ht
  simpa [f, p9] using hh

private theorem bound10 {t : ℝ} (ht : 0 ≤ t) : p10 t ≤ Real.cos t := by
  let f := fun t : ℝ => Real.cos t - p10 t
  have der (z : ℝ) : deriv f z = p9 z - Real.sin z := by
    dsimp [f, p10, p9]
    simp (disch := fun_prop)
    ring
  have mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by dsimp [f, p10]; fun_prop)
      (by dsimp [f, p10]; fun_prop)
    intro z hz
    rw [der]
    exact sub_nonneg.mpr (bound9 (interior_subset hz))
  have hh := mono (by simp) ht ht
  simpa [f, p10] using hh


private theorem quadratic_enclosure {u U m b : ℝ} (h0 : 0 ≤ u) (hu : u ≤ U) (hm : m ≤ b)
    (hb : U^2 - 2*(753/5000)*U*m + (753/5000)^2 ≤ 1) :
    u^2 - 2*(753/5000)*u*b + (753/5000)^2 ≤ 1 := by
  have hUb : u*(u-2*(753/5000)*b) ≤ u*(u-2*(753/5000)*m) :=
    mul_le_mul_of_nonneg_left (by linarith) h0
  by_cases ha : u - 2*(753/5000)*m ≤ 0
  · have hh := mul_nonpos_of_nonneg_of_nonpos h0 ha
    nlinarith
  · have hprod := mul_le_mul hu (show u-2*(753/5000)*m ≤ U-2*(753/5000)*m by linarith)
                    (le_of_not_ge ha) (h0.trans hu)
    nlinarith

private def InBox (l h v w : ℚ) (s t : ℝ) : Prop :=
  l ≤ s ∧ s ≤ h ∧ v ≤ t ∧ t ≤ w

private theorem box_sound {l h v w : ℚ} {s t u : ℝ}
    (ok : checkBox l h v w = true) (hl : 0 < l) (hv : 0 ≤ v)
    (inside : InBox l h v w s t) (ht : t ≤ Real.pi / 2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(10000001/10000000)*s*Real.cos t) :
    u^2 - 2*(753/5000)*u*Real.cos (t/s^2) + (753/5000)^2 ≤ 1 := by
  rcases inside with ⟨hls,hsh,hvt,htw⟩
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hv' : 0 ≤ (v:ℝ) := by exact_mod_cast hv
  have hs := hl'.trans_le hls
  have hh := hs.trans_le hsh
  have ht0 := hv'.trans hvt
  have hw := ht0.trans htw
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi hv' (by linarith [Real.pi_pos]) hvt
  have hup := bound8 hv'
  have hcos0 := Real.cos_nonneg_of_mem_Icc (show t ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) from ⟨by linarith [Real.pi_pos],ht⟩)
  have hU' : u ≤ 2*(10000001/10000000)*(h:ℝ)*p8 (v:ℝ) := by
    calc
      u ≤ 2*(10000001/10000000)*s*Real.cos t := hU
      _ ≤ 2*(10000001/10000000)*(h:ℝ)*p8 (v:ℝ) :=
        mul_le_mul (by linarith) (hcos.trans hup) hcos0 (by positivity)
  let z : ℝ := (v:ℝ)/(h:ℝ)^2
  let Z : ℝ := (w:ℝ)/(l:ℝ)^2
  have he1 : z ≤ t/s^2 := by
    dsimp [z]
    exact div_le_div₀ ht0 hvt (by positivity) (by gcongr)
  have he2 : t/s^2 ≤ Z := by
    dsimp [Z]
    exact div_le_div₀ hw htw (by positivity) (by gcongr)
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hm : 0 ≤ (z+Z)/2 := by linarith
  have hL := bound10 hm
  have hLip := Real.abs_cos_sub_cos_le ((z+Z)/2) (t/s^2)
  have hdist : |(z+Z)/2 - t/s^2| ≤ (Z-z)/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hlow : p10 ((z+Z)/2) - (Z-z)/2 ≤ Real.cos (t/s^2) := by
    linarith [le_abs_self (Real.cos ((z+Z)/2) - Real.cos (t/s^2))]
  apply quadratic_enclosure hu hU' hlow
  simp only [checkBox, decide_eq_true_eq] at ok
  dsimp [p8,p10,z,Z] at ok ⊢
  have hc := (Rat.cast_le (K := ℝ)).2 ok
  push_cast at hc
  exact hc
private theorem cert_sound (n : ℕ) {l h v w : ℚ} {s t u : ℝ}
    (ok : cert n l h v w = true) (hl : 0 < l) (hv : 0 ≤ v)
    (inside : InBox l h v w s t) (ht : t ≤ Real.pi / 2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(10000001/10000000)*s*Real.cos t) :
    u^2 - 2*(753/5000)*u*Real.cos (t/s^2) + (753/5000)^2 ≤ 1 := by
  induction n generalizing l h v w with
  | zero => exact box_sound ok hl hv inside ht hu hU
  | succ n ih =>
    simp only [cert] at ok
    split at ok
    · rename_i good
      exact box_sound good hl hv inside ht hu hU
    · rcases inside with ⟨hls,hsh,hvt,htw⟩
      have hlh : l ≤ h := by exact_mod_cast hls.trans hsh
      have hvw : v ≤ w := by exact_mod_cast hvt.trans htw
      split at ok
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hs : s ≤ ↑((l+h)/2 : ℚ)
        · exact ih left hl hv ⟨hls,hs,hvt,htw⟩
        · exact ih right (by linarith) hv ⟨le_of_not_ge hs,hsh,hvt,htw⟩
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
        by_cases hz : t ≤ ↑((v+w)/2 : ℚ)
        · exact ih left hl hv ⟨hls,hsh,hvt,hz⟩
        · exact ih right hl (by linarith) ⟨hls,hsh,le_of_not_ge hz,htw⟩

open Set
private theorem derivative_factor {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 3) :
    Real.cos z + 2*z*Real.sin z ≤ 23/5 := by
  have hs := mul_le_mul_of_nonneg_left (Real.sin_le_one z) (by linarith : 0 ≤ 2*z)
  by_cases h : z ≤ 7/4
  · linarith [Real.cos_le_one z]
  have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (x := z)
    (by linarith [Real.pi_lt_d2]) (by linarith [Real.pi_gt_three])
  by_cases h' : z ≤ 23/10
  · linarith
  have hs' : Real.sin z ≤ Real.pi-z := by
    rw [← Real.sin_pi_sub z]
    exact Real.sin_le (by linarith [Real.pi_gt_three])
  have hprod := mul_le_mul_of_nonneg_left hs' (by linarith : 0 ≤ 2*z)
  have hn := mul_nonneg (by linarith : 0 ≤ z-2) (by linarith [Real.pi_lt_d2] : 0 ≤ z+2-Real.pi)
  nlinarith [Real.pi_lt_d2]
private theorem profile_mono {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 18/25) :
    MonotoneOn (fun s : ℝ =>
      (2*(10000001/10000000)*s*Real.cos t)^2 -
        2*(753/5000)*(2*(10000001/10000000)*s*Real.cos t)*Real.cos (t/s^2) + (753/5000)^2)
      (Icc (1/2) (56067/100000)) := by
  let A : ℝ := 2*(10000001/10000000)*Real.cos t
  let c : ℝ := 753/5000
  change MonotoneOn _ _
  have coslo : (74/100:ℝ) ≤ Real.cos t := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=t),
      mul_nonneg (by linarith : 0 ≤ 18/25-t) (by linarith : 0 ≤ 18/25+t)]
  have hA : 148/100 ≤ A := by dsimp [A]; linarith
  have hats (s : ℝ) (hs : 0 < s) : HasDerivAt (fun x : ℝ => (A*x)^2 -
      2*c*(A*x)*Real.cos (t/x^2) + c^2)
      (2*A*(A*s - c*(Real.cos (t/s^2) + 2*(t/s^2)*Real.sin (t/s^2)))) s := by
    have hl := (hasDerivAt_id s).const_mul A
    have hi := ((hasDerivAt_const s t).div ((hasDerivAt_id s).pow 2) (by change s^2 ≠ 0; positivity)).cos
    apply ((((hl.pow 2).sub ((hl.const_mul (2*c)).mul hi)).add_const (c^2))).congr_deriv
    dsimp
    field_simp [hs.ne']
    ring
  have mono : MonotoneOn (fun x : ℝ => (A*x)^2 - 2*c*(A*x)*Real.cos (t/x^2) + c^2)
      (Icc (1/2) (56067/100000)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · intro s hs
      exact (hats s (by linarith [hs.1])).continuousAt.continuousWithinAt
    · intro s hs
      exact (hats s (by linarith [(interior_subset hs : s ∈ Icc (1/2:ℝ) (56067/100000)).1])).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := (interior_subset hs : s ∈ Icc (1/2:ℝ) (56067/100000)).1
      have hp : 0 < s := by linarith
      rw [(hats s hp).deriv]
      have hz : t/s^2 ≤ 3 := (div_le_iff₀ (sq_pos_of_pos hp)).2 (by nlinarith [sq_nonneg (s-1/2)])
      have bd := derivative_factor (div_nonneg ht (sq_nonneg _)) hz
      have prod := mul_le_mul hA hs' (by norm_num) (by linarith : 0 ≤ A)
      apply mul_nonneg (by linarith)
      dsimp [c]
      linarith
  convert mono using 1
  dsimp [A,c]
  funext s
  ring

/-- Uniform radial containment for the translated polar map, including the endpoint 56067/100000. -/
theorem radial_enclosure {s t u : ℝ}
    (hs : 1/2 ≤ s) (hS : s ≤ 56067/100000) (ht : |t| ≤ Real.pi/2)
    (hu : 0 ≤ u) (hU : u ≤ 2*(10000001/10000000)*s*Real.cos t) :
    u^2 - 2*(753/5000)*u*Real.cos (t/s^2) + (753/5000)^2 ≤ 1 := by
  have hca : Real.cos |t| = Real.cos t := by rcases le_total 0 t with h|h <;> simp [abs_of_nonneg,abs_of_nonpos,h]
  have hcb : Real.cos (|t|/s^2) = Real.cos (t/s^2) := by
    rcases le_total 0 t with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, neg_div, Real.cos_neg]
  rw [← hcb]
  rw [← hca] at hU
  by_cases small : |t| ≤ 18/25
  · let T : ℝ := 56067/100000
    let V : ℝ := 2*(10000001/10000000)*T*Real.cos |t|
    have hcos : 0 ≤ Real.cos |t| :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [abs_nonneg t,Real.pi_pos],ht⟩
    have hv : 0 ≤ V := by dsimp [V,T]; positivity
    have htop := cert_sound 24 cert_all (by norm_num) (by norm_num)
      (s := T) (t := |t|) (u := V) (by dsimp [InBox,T]; push_cast; exact ⟨by norm_num,by norm_num, by simpa using abs_nonneg t,by simpa using small⟩)
      ht hv (by rfl)
    have m := profile_mono (abs_nonneg t) small (a := s) (b := T)
      ⟨hs,hS⟩ ⟨by norm_num [T],le_rfl⟩ hS
    apply quadratic_enclosure hu hU le_rfl
    exact m.trans htop
  · have ht0 := abs_nonneg t
    have hangle := Real.cos_le_cos_of_nonneg_of_le_pi (show (0:ℝ) ≤ 18/25 by norm_num) (by linarith [Real.pi_pos] : |t| ≤ Real.pi) (le_of_not_ge small)
    have hup := bound8 (show (0:ℝ) ≤ 18/25 by norm_num)
    have hcos0 : 0 ≤ Real.cos |t| := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],ht⟩
    have hrad : u ≤ 2*(10000001/10000000)*(56067/100000)*p8 (18/25) :=
      hU.trans (mul_le_mul (by linarith) (hangle.trans hup) hcos0 (by norm_num))
    apply quadratic_enclosure hu hrad (Real.neg_one_le_cos _)
    norm_num [p8]
end OMA.DiskBounds

namespace OMA.DiskConstruction

open S_mse_3531282

private lemma disk_char {x : R2} : x ∈ closedDisk ↔ (x 0)^2 + (x 1)^2 ≤ 1 := by
  change x ∈ Metric.closedBall 0 1 ↔ _
  rw [Metric.mem_closedBall, dist_zero_right]
  have he := EuclideanSpace.norm_sq_eq x
  simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] at he
  rw [← he]
  exact (sq_le_sq₀ (norm_nonneg _) (show (0:ℝ) ≤ 1 by norm_num)).symm.trans (by norm_num)

private lemma norm_diskMap {a c s : ℝ} {x : R2} :
    diskMap a c s x ∈ closedDisk ↔
    (s*radius a x)^2-2*c*(s*radius a x)*Real.cos (angle a s x)+c^2 ≤ 1 := by
  rw [disk_char, diskMap_zero, diskMap_one]
  have h := Real.cos_sq_add_sin_sq (angle a s x)
  have he : (s*radius a x*Real.cos (angle a s x)-c)^2
             + (s*radius a x*Real.sin (angle a s x))^2
       = (s*radius a x)^2-2*c*(s*radius a x)*Real.cos (angle a s x)+c^2 := by
    linear_combination (s*radius a x)^2 * h
  rw [he]

private lemma radial_upper {a : ℝ} {x : R2} (ha : 1 < a) (hx : x ∈ closedDisk) :
    radius a x ≤ 2*a*Real.cos (Real.arctan (x 1/(a+x 0))) := by
  have hw : 0 < a+x 0 := disk_subset_domain ha hx
  have hr := radius_pos (disk_subset_domain ha hx)
  have hr2 := radius_sq a x
  have hd := disk_char.mp hx
  have he : Real.sqrt (1+(x 1/(a+x 0))^2) = radius a x / (a+x 0) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    field_simp [hw.ne']
    nlinarith
  rw [Real.cos_arctan, he, one_div, inv_div]
  rw [← mul_div_assoc, le_div_iff₀ hr]
  nlinarith [sq_nonneg (a-1)]

/-- Every disk point stays inside after translation for the certified middle interval. -/
theorem translated_mapsTo {s : ℝ} (hs : 1/2 ≤ s) (hS : s ≤ 56067/100000) :
    Set.MapsTo (diskMap (10000001/10000000) (753/5000) s) closedDisk closedDisk := by
  intro x hx
  rw [norm_diskMap]
  let a : ℝ := 10000001/10000000
  let t := Real.arctan (x 1/(a+x 0))
  have ha : 1 < a := by norm_num [a]
  have htheta : |t| ≤ Real.pi/2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  have hs0 : 0 ≤ s := by linarith
  have hr := radius_pos (disk_subset_domain ha hx)
  have htop := mul_le_mul_of_nonneg_left (radial_upper ha hx) hs0
  apply OMA.DiskBounds.radial_enclosure hs hS htheta (mul_nonneg hs0 hr.le)
  dsimp [t,a] at *
  linarith

/-- Panov's unshifted target for s below one half. -/
theorem unshifted_mapsTo {s : ℝ} (hs : 0 < s) (hS : s < 1/2) :
    Set.MapsTo (diskMap (1/s-1) 0 s) closedDisk closedDisk := by
  let a : ℝ := 1/s-1
  have ha : 1 < a := by dsimp [a]; rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]; linarith
  intro x hx
  have hx0 : x 0 ≤ 1 := by
    have hd := disk_char.mp hx
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 0-1)]
  have hR := radius_pos (disk_subset_domain ha hx)
  have hr2 := radius_sq a x
  have hd := disk_char.mp hx
  have hbound : radius a x ≤ a+1 := by
    apply (sq_le_sq₀ hR.le (by linarith : 0 ≤ a+1)).mp
    nlinarith [mul_nonneg (by linarith : 0 ≤ a) (sub_nonneg.mpr hx0)]
  have e : s*(a+1) = 1 := by dsimp [a]; field_simp; ring
  have h1 : s*radius a x ≤ 1 := e ▸ mul_le_mul_of_nonneg_left hbound hs.le
  apply norm_diskMap.mpr
  change (s*radius a x)^2-2*0*(s*radius a x)*Real.cos (angle a s x)+0^2 ≤ 1
  simp only [mul_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0), add_zero]
  simpa only [one_pow] using (sq_le_sq₀ (mul_nonneg hs.le hR.le) (show (0:ℝ) ≤ 1 by norm_num)).2 h1
end OMA.DiskConstruction

namespace OMA.R_mse_3531282_R2
open S_mse_3531282 DiskConstruction
/-- The exact existence property in the original statement. -/
private def Admits (s S : ℝ) : Prop :=
  ∃ (U : Set R2) (f : R2 → R2), IsOpen U ∧ closedDisk ⊆ U ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U ∧ Set.MapsTo f closedDisk closedDisk ∧
    ∀ x ∈ closedDisk,
      let M := matrixOfCLM (fderiv ℝ f x)
      M.det = 1 ∧ (∑ i : Fin 2, ∑ j : Fin 2, (M i j)^2) = s^2+S^2

private lemma from_diskMap {a c s S : ℝ} (ha : 1 < a) (hs : 0 < s) (hprod : s*S = 1)
    (hinto : Set.MapsTo (diskMap a c s) closedDisk closedDisk) : Admits s S := by
  refine ⟨domain a, diskMap a c s, domain_open _, disk_subset_domain ha, diskMap_smooth _ _ _, hinto, ?_⟩
  intro x hx
  have j := diskMap_jacobian (c := c) (disk_subset_domain ha hx) hs
  dsimp only at *
  convert j using 2
  rw [show S = 1/s by field_simp; linarith]
  ring

/-- Panov's construction and a translated target certify all smaller singular values up to 0.56. -/
theorem up_to_56067 {s S : ℝ} (hs : 0 < s) (hp : s*S=1) (hmax : s ≤ 56067/100000) :
    Admits s S := by
  by_cases h : s < 1/2
  · exact from_diskMap (by rw [lt_sub_iff_add_lt, lt_div_iff₀ hs]; linarith) hs hp (unshifted_mapsTo hs h)
  · exact from_diskMap (by norm_num) hs hp (translated_mapsTo (le_of_not_gt h) hmax)

theorem up_to_fourteen_twentyfifths {s S : ℝ} (hs : 0 < s) (hp : s*S=1) (hmax : s ≤ 14/25) :
    Admits s S := up_to_56067 hs hp (by linarith)

/-- Unsettled middle range above the certified threshold, up to the injectivity transition. -/
def H1 : Prop := ∀ s S : ℝ, 0 < s → s < S → s*S=1 → 14/25 < s → 2*s^2 ≤ 1 → Admits s S

/-- The range where Panov's injectivity argument applies. -/
def H2 : Prop := ∀ s S : ℝ, 0 < s → s < S → s*S=1 → 1 < 2*s^2 → Admits s S

theorem main : H1 → H2 → type_of% @OMA.S_mse_3531282.main := by
  intro h1 h2 s S hs hlt hp
  by_cases low : s ≤ 14/25
  · exact up_to_fourteen_twentyfifths hs hp low
  by_cases mid : 2*s^2 ≤ 1
  · exact h1 s S hs hlt hp (lt_of_not_ge low) mid
  · exact h2 s S hs hlt hp (lt_of_not_ge mid)
end OMA.R_mse_3531282_R2

namespace OMA.PolarCutoff
open Real Set

private noncomputable def sample (s w : ℝ) : ℝ := 2*s*cos (s^2*w)*sin w

/-- The maximum upward extent of Panov's limiting polar construction in its first quadrant. -/
private noncomputable def height (s : ℝ) : ℝ := sSup (sample s '' Icc 0 (π/2))

theorem height_attained (s : ℝ) :
    ∃ w ∈ Icc 0 (π/2), height s = sample s w ∧ ∀ u ∈ Icc 0 (π/2), sample s u ≤ sample s w :=
  isCompact_Icc.exists_sSup_image_eq_and_ge ⟨0,⟨le_rfl,by linarith [Real.pi_pos]⟩⟩
    (by unfold sample; fun_prop)

theorem sample_le_height (s : ℝ) {w : ℝ} (hw : w∈Icc 0 (π/2)) : sample s w ≤ height s := by
  obtain ⟨_,_,e,hm⟩ := height_attained s
  rw [e]
  exact hm w hw

theorem height_continuous : Continuous height := by
  apply isCompact_Icc.continuous_sSup (f := sample)
  unfold sample
  fun_prop

theorem height_pos {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000) : 0 < height s := by
  have sm : s^2 < 1 := by nlinarith [sq_le_sq₀ (by linarith : 0 ≤ s) (by norm_num : (0:ℝ)≤561/1000) |>.mpr hi]
  have hsc : 0 < cos (s^2*(π/2)) := by
    apply cos_pos_of_mem_Ioo
    constructor
    · nlinarith [mul_nonneg (sq_nonneg s) pi_pos.le,pi_pos]
    · nlinarith [mul_pos (sub_pos.mpr sm) pi_pos]
  have h := sample_le_height s (w:=π/2) ⟨by linarith [pi_pos],le_rfl⟩
  rw [sample, sin_pi_div_two,mul_one] at h
  exact lt_of_lt_of_le (mul_pos (by linarith) hsc) h

theorem height_strictMono : StrictMonoOn height (Icc (14/25) (561/1000)) := by
  intro a ha b hb hab
  obtain ⟨w,hw,e,hm⟩ := height_attained a
  have hp := height_pos ha.1 ha.2
  have hwpos : 0<w := lt_of_le_of_ne hw.1 (by rintro rfl; simp [sample] at e; linarith)
  have sw : 0<sin w := sin_pos_of_pos_of_lt_pi hwpos (by linarith [hw.2,pi_pos])
  have mono : StrictMonoOn (fun s => sample s w) (Icc (14/25) (561/1000)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold sample; fun_prop)
    intro s h
    rw [interior_Icc] at h
    have hs : 0<s := by linarith [h.1]
    have wlo : 0 ≤ s^2*w := mul_nonneg (sq_nonneg _) hw.1
    have wup : s^2*w ≤ 1/2 := by
      have hh := mul_le_mul ((sq_le_sq₀ hs.le (by norm_num : (0:ℝ)≤561/1000)).2 h.2.le)
        (hw.2.trans (show π/2 ≤ 315/200 by linarith [pi_lt_d2])) hw.1 (by norm_num)
      linarith
    have d : deriv (fun s => sample s w) s =
        2*sin w*(cos (s^2*w) - 2*(s^2*w)*sin (s^2*w)) := by
      unfold sample
      simp (disch := fun_prop)
      ring
    rw [d]
    apply mul_pos (by positivity)
    have hsq := (sq_le_sq₀ wlo (by norm_num : (0:ℝ)≤1/2)).2 wup
    have hmul := mul_le_mul_of_nonneg_left (Real.sin_le wlo) wlo
    nlinarith [one_sub_sq_div_two_le_cos (x:=s^2*w)]
  exact e.trans_lt ((mono ha hb hab).trans_le (sample_le_height b hw))

/-- The same height dominates every sample before the first zero of the angular sine. -/
theorem first_halfwave {s t : ℝ} (hs : 0<s) (ht : 0≤t) (ht' : t≤π/2) (hw : t/s^2≤π) :
    2*s*cos t*sin (t/s^2) ≤ height s := by
  let w := t/s^2
  have hw0 : 0≤w := div_nonneg ht (sq_nonneg _)
  have eq : s^2*w=t := by dsimp [w]; field_simp
  by_cases h : w≤π/2
  · have hh := sample_le_height s (w:=w) ⟨hw0,h⟩
    simpa only [sample,eq] using hh
  · have h' : π-w ∈ Icc 0 (π/2) := ⟨by change 0 ≤ π-(t/s^2); linarith, by linarith⟩
    have low := mul_nonneg (sq_nonneg s) h'.1
    have cmp : s^2*(π-w) ≤ t := eq ▸ mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have cm := cos_le_cos_of_nonneg_of_le_pi low (by linarith [pi_pos] : t≤π) cmp
    have sn := sin_nonneg_of_nonneg_of_le_pi hw0 hw
    have hh := sample_le_height s h'
    rw [sample,sin_pi_sub] at hh
    change 2*s*cos t*sin w ≤ height s
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cm (by linarith)) sn).trans hh

end OMA.PolarCutoff

namespace OMA.ChordBarrier
open Real Set
private noncomputable def rootNorm (s v : ℝ) := √(cos v^2+s^4*sin v^2)
private noncomputable def cutoff (s v : ℝ) := s^2*sin v / rootNorm s v
private noncomputable def envelope (s v : ℝ) := s*rootNorm s v
private noncomputable def polarCenter (s v : ℝ) :=
  s*cos v*sin (v/s^2)-s^3*sin v*cos (v/s^2)

private lemma norm_pos {s : ℝ} (hs : 0<s) (v : ℝ) : 0 < rootNorm s v := by
  apply sqrt_pos.mpr
  rcases eq_or_ne (cos v) 0 with h|h
  · have e := cos_sq_add_sin_sq v
    rw [h] at e ⊢
    have : sin v^2=1 := by linarith
    rw [this]
    positivity
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (by positivity)

private lemma norm_sq (s v : ℝ) : rootNorm s v^2 = cos v^2+s^4*sin v^2 :=
  Real.sq_sqrt (by positivity)

private lemma root_der {s : ℝ} (hs : 0<s) (v : ℝ) : HasDerivAt (rootNorm s)
    (((s^4-1)*sin v*cos v)/rootNorm s v) v := by
  have hh := (((hasDerivAt_cos v).pow 2).add (((hasDerivAt_sin v).pow 2).const_mul (s^4))).sqrt
      (Real.sqrt_pos.mp (norm_pos hs v)).ne'
  change HasDerivAt (rootNorm s) _ v at hh
  convert hh using 1
  simp only [Nat.reduceSub,pow_one,Nat.cast_ofNat,Pi.add_apply,Pi.pow_apply]
  change (s^4-1)*sin v*cos v/rootNorm s v = ((2:ℝ)*cos v*(-sin v)+s^4*(2*sin v*cos v))/(2*rootNorm s v)
  field_simp [(norm_pos hs v).ne']
  ring

private lemma cut_der {s : ℝ} (hs : 0<s) (v : ℝ) : HasDerivAt (cutoff s)
    (s^2*cos v/(rootNorm s v)^3) v := by
  have hR := norm_pos hs v
  have hh := (((hasDerivAt_sin v).const_mul (s^2)).div (root_der hs v) hR.ne')
  change HasDerivAt (cutoff s) _ v at hh
  convert hh using 1
  field_simp [hR.ne']
  rw [norm_sq]
  linear_combination -cos v*(Real.cos_sq_add_sin_sq v)

private lemma env_der {s : ℝ} (hs : 0<s) (v : ℝ) : HasDerivAt (envelope s)
    (- (1/s-s^3)*cos v*cutoff s v) v := by
  have h := (root_der hs v).const_mul s
  change HasDerivAt (envelope s) _ v at h
  convert h using 1
  unfold cutoff
  field_simp
  ring

private lemma center_der {s : ℝ} (hs : 0<s) (v : ℝ) : HasDerivAt (polarCenter s)
    ((1/s-s^3)*cos v*cos (v/s^2)) v := by
  let w := (hasDerivAt_id v).div_const (s^2)
  have hh := ((((hasDerivAt_cos v).const_mul s).mul w.sin).sub
       (((hasDerivAt_sin v).const_mul (s^3)).mul w.cos))
  change HasDerivAt (polarCenter s) _ v at hh
  convert hh using 1
  dsimp
  field_simp
  ring

private lemma cos_nonneg_J {v : ℝ} (h : v ∈ Icc 0 (π/2)) : 0 ≤ cos v :=
  cos_nonneg_of_mem_Icc ⟨by linarith [h.1,pi_pos],h.2⟩

private lemma continuous_cut {s : ℝ} (hs : 0<s) : Continuous (cutoff s) :=
  continuous_iff_continuousAt.mpr (fun v => (cut_der hs v).continuousAt)
private lemma continuous_env {s : ℝ} (hs : 0<s) : Continuous (envelope s) :=
  continuous_iff_continuousAt.mpr (fun v => (env_der hs v).continuousAt)
private lemma continuous_center {s : ℝ} (hs : 0<s) : Continuous (polarCenter s) :=
  continuous_iff_continuousAt.mpr (fun v => (center_der hs v).continuousAt)

private lemma cutoff_mono {s : ℝ} (hs : 0<s) : MonotoneOn (cutoff s) (Icc 0 (π/2)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (continuous_cut hs).continuousOn
    (fun v _ => (cut_der hs v).differentiableAt.differentiableWithinAt)
  intro v hv
  rw [(cut_der hs v).deriv]
  exact div_nonneg (mul_nonneg (sq_nonneg s) (cos_nonneg_J (interior_subset hv))) (by positivity [norm_pos hs v])

private lemma end_cut {s : ℝ} (hs : 0<s) : cutoff s (π/2)=1 := by
  have hR : rootNorm s (π/2)=s^2 := by
    unfold rootNorm
    rw [cos_pi_div_two,sin_pi_div_two]
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (sq_nonneg _)).2
    ring
  simp [cutoff,hR,hs.ne']

private lemma first_contact {f : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (h₀ : 0 ≤ f 0) (h₁ : f T ≤ 0) :
    ∃ b ∈ Icc 0 T, f b=0 ∧ ∀ v ∈ Icc 0 b, 0 ≤ f v := by
  let S := {v | v ∈ Icc 0 T ∧ f v=0}
  have sc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hf continuousOn_const) (fun _ h => h.1)
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc' hT hf (show (0:ℝ)∈Icc (f T) (f 0) from ⟨h₁,h₀⟩)
  obtain ⟨b,hb⟩ := sc.exists_isLeast ⟨u,hu,he⟩
  refine ⟨b,hb.1.1,hb.1.2,?_⟩
  intro v hv
  by_contra! neg
  have sub := Icc_subset_Icc (le_refl (0:ℝ)) (hv.2.trans hb.1.1.2)
  obtain ⟨x,hx,zero⟩ := intermediate_value_Icc' hv.1 (hf.mono sub)
    (show (0:ℝ) ∈ Icc (f v) (f 0) from ⟨neg.le,h₀⟩)
  have hbx := hb.2 (show x∈S from ⟨sub hx,zero⟩)
  have e : v=b := le_antisymm hv.2 (hbx.trans hx.2)
  rw [e,hb.1.2] at neg
  exact (lt_irrefl _ neg)

private lemma projection_le {s : ℝ} (hs : 0<s) (v z : ℝ) :
    s^3*sin v*cos z+s*cos v*sin z ≤ envelope s v := by
  let A := s^3*sin v
  let B := s*cos v
  have ident : (A*cos z+B*sin z)^2+(A*sin z-B*cos z)^2 = (envelope s v)^2 := by
    calc
      _ = (A^2+B^2)*(cos z^2+sin z^2) := by ring
      _ = _ := by
        rw [cos_sq_add_sin_sq,mul_one]
        unfold A B envelope
        rw [mul_pow s (rootNorm s v),norm_sq]
        ring
  have right : 0 ≤ envelope s v := mul_nonneg hs.le (norm_pos hs v).le
  exact (le_abs_self (A*cos z+B*sin z)).trans
    ((sq_le_sq.mp (by nlinarith only [ident,sq_nonneg (A*sin z-B*cos z)])).trans_eq (abs_of_nonneg right))

private lemma projection_contact {s v z : ℝ} (hs : 0<s) (hv : v∈Icc 0 (π/2))
    (he : cos z=cutoff s v) :
    s^3*sin v*cos z+s*cos v*|sin z|=envelope s v := by
  have R := norm_pos hs v
  have cr : cos z*rootNorm s v=s^2*sin v := (eq_div_iff R.ne').mp he
  have sr : |sin z| *rootNorm s v=cos v := by
    apply (sq_eq_sq₀ (mul_nonneg (abs_nonneg _) R.le) (cos_nonneg_J hv)).mp
    rw [mul_pow,sq_abs]
    have cs := congrArg (fun t : ℝ => t^2) cr
    linear_combination (rootNorm s v)^2*(cos_sq_add_sin_sq z) - cs + (norm_sq s v)
  apply (mul_left_inj' R.ne').mp
  unfold envelope
  linear_combination s^3*sin v*cr + s*cos v*sr - s*(norm_sq s v)

private lemma incr {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Icc a b)) (hd : ∀ x∈Ioo a b, ∃ d, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  have mono : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hc
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,h,_⟩ := hd x hx
      exact h.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      obtain ⟨d,h,nn⟩ := hd x hx
      simpa only [h.deriv] using nn
  exact mono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

/-- A straight-chord field on one half-disk incurs at least the vertical height of
the radial construction at any test angle t. -/
theorem one_side_sharp {s t : ℝ} (hs : 0<s) (h1 : s<1) (ht : t∈Icc 0 (π/2))
    (hk : t/s^2 ≤ π) {θ F : ℝ→ℝ} (hc : ContinuousOn θ (Icc 0 (π/2)))
    (bound : ∀ v∈Icc 0 (π/2), |θ v|≤v) (fc : ContinuousOn F (Icc 0 (π/2))) (zero : F 0=0)
    (der : ∀ v∈Ioo 0 (π/2), HasDerivAt F ((1/s-s^3)*cos v*cos (θ v/s^2)) v) :
    ∃ b∈Icc 0 (π/2), (2*s*cos t*sin (t/s^2) ≤ F b + s^3*sin b*cos (θ b/s^2) + s*cos b*|sin (θ b/s^2)|) ∧
      (0 < t → (∀ x∈Ioo 0 (π/2), |θ x|<x) → 2*s*cos t*sin (t/s^2) < F b + s^3*sin b*cos (θ b/s^2) + s*cos b*|sin (θ b/s^2)|) := by
  let J := Icc (0:ℝ) (π/2)
  have zJ : (0:ℝ)∈J := ⟨le_rfl,by linarith [pi_pos]⟩
  have t0 : θ 0=0 := abs_nonpos_iff.mp (bound 0 zJ)
  have coef : 0 ≤ 1/s-s^3 := by
    have p : s^4 ≤ 1^4 := pow_le_pow_left₀ hs.le h1.le 4
    apply sub_nonneg.mpr; apply (le_div_iff₀ hs).mpr
    nlinarith
  let g := fun v => cos (θ v/s^2)-cutoff s v
  have gc : ContinuousOn g J := (Real.continuous_cos.comp_continuousOn (hc.div_const _)).sub (continuous_cut hs).continuousOn
  have init : 0 ≤ g 0 := by simp [g,cutoff,t0]
  have last : g (π/2) ≤ 0 := by dsimp only [g]; rw [end_cut hs]; linarith [cos_le_one (θ (π/2)/s^2)]
  obtain ⟨b,hb,eqb,upto⟩ := first_contact zJ.2 gc init last
  have contact : cos (θ b/s^2)=cutoff s b := sub_eq_zero.mp eqb
  refine ⟨b,hb,?_⟩
  rw [add_assoc,projection_contact hs hb contact]
  have order_cos {v : ℝ} (hv : v∈Icc 0 t) : cos (v/s^2) ≤ cos (θ v/s^2) := by
    rw [←cos_abs (θ v/s^2)]
    apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ((div_le_div_of_nonneg_right hv.2 (sq_nonneg s)).trans hk)
    rw [abs_div,abs_of_pos (sq_pos_of_pos hs)]
    exact div_le_div_of_nonneg_right (bound v ⟨hv.1,hv.2.trans ht.2⟩) (sq_nonneg s)
  have compare {u : ℝ} (hu : u∈Icc 0 t) : polarCenter s u ≤ F u := by
    have d : 0 ≤ F u-polarCenter s u := by
      have result := incr (f:=fun x => F x-polarCenter s x) hu.1
        ((fc.mono (Icc_subset_Icc le_rfl (hu.2.trans ht.2))).sub (continuous_center hs).continuousOn)
        (by
          intro x hx
          have H := der x ⟨hx.1,hx.2.trans_le (hu.2.trans ht.2)⟩
          refine ⟨_, H.sub (center_der hs x), ?_⟩
          apply sub_nonneg.mpr
          exact mul_le_mul_of_nonneg_left (order_cos ⟨hx.1.le,hx.2.le.trans hu.2⟩)
            (mul_nonneg coef (cos_nonneg_J ⟨hx.1.le,hx.2.le.trans (hu.2.trans ht.2)⟩)))
      simpa [zero,polarCenter] using result
    linarith
  have strict_compare {u : ℝ} (hu : 0 < u) (hut : u ≤ t)
      (strict : ∀ x∈Ioo 0 (π/2), |θ x| < x) : polarCenter s u < F u := by
    have cp : 0 < 1/s-s^3 := by
      have hh := pow_lt_pow_left₀ h1 hs.le (by decide : 4 ≠ 0)
      rw [sub_pos,lt_div_iff₀ hs]
      nlinarith
    have mono : StrictMonoOn (fun x => F x-polarCenter s x) (Icc 0 u) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
        ((fc.mono (Icc_subset_Icc le_rfl (hut.trans ht.2))).sub (continuous_center hs).continuousOn)
      intro x hx
      rw [interior_Icc] at hx
      have hh : x∈Ioo 0 (π/2) := ⟨hx.1,hx.2.trans_le (hut.trans ht.2)⟩
      rw [((der x hh).sub (center_der hs x)).deriv]
      apply sub_pos.mpr
      apply mul_lt_mul_of_pos_left _ (mul_pos cp (cos_pos_of_mem_Ioo ⟨by linarith [hh.1,pi_pos],hh.2⟩))
      rw [←cos_abs (θ x/s^2)]
      apply cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
        ((div_le_div_of_nonneg_right (hx.2.le.trans hut) (sq_nonneg s)).trans hk)
      rw [abs_div,abs_of_pos (sq_pos_of_pos hs)]
      exact div_lt_div_of_pos_right (strict x hh) (sq_pos_of_pos hs)
    have hh := mono (a:=0) (b:=u) ⟨le_rfl,hu.le⟩ ⟨hu.le,le_rfl⟩ hu
    simpa [zero,polarCenter] using hh
  have bpos : 0 < b := lt_of_le_of_ne hb.1 (by
    rintro rfl
    simp [t0,cutoff] at contact)

  have polar_height : 2*s*cos t*sin (t/s^2) ≤ polarCenter s t+envelope s t := by
    have h := projection_le hs t (t/s^2)
    dsimp [polarCenter]
    linarith
  rcases le_total t b with tb|bt
  · have inc := incr (f:=fun x => F x+envelope s x) tb
      ((fc.mono (Icc_subset_Icc ht.1 hb.2)).add (continuous_env hs).continuousOn)
      (by
        intro x hx
        have df := der x ⟨ht.1.trans_lt hx.1,hx.2.trans_le hb.2⟩
        refine ⟨_,df.add (env_der hs x),?_⟩
        have before := upto x ⟨ht.1.trans hx.1.le,hx.2.le⟩
        change 0 ≤ cos (θ x/s^2)-cutoff s x at before
        have p := mul_nonneg (mul_nonneg coef (cos_nonneg_J ⟨ht.1.trans hx.1.le,hx.2.le.trans hb.2⟩)) before
        linarith)
    constructor
    · linarith [compare (u:=t) ⟨ht.1,le_rfl⟩]
    · intro tp strict
      linarith [strict_compare tp le_rfl strict]
  · have dec := incr (f:=fun x => -(polarCenter s x + envelope s x)) bt
      (((continuous_center hs).add (continuous_env hs)).neg.continuousOn)
      (by
        intro x hx
        refine ⟨_, ((center_der hs x).add (env_der hs x)).neg, ?_⟩
        have xb : b/s^2 ≤ x/s^2 := by gcongr; exact hx.1.le
        have xt : x/s^2 ≤ t/s^2 := by gcongr; exact hx.2.le
        have part := cos_le_cos_of_nonneg_of_le_pi (div_nonneg hb.1 (sq_nonneg _)) (xt.trans hk) xb
        have cmp := order_cos (v:=b) ⟨hb.1,bt⟩
        rw [contact] at cmp
        have jx : x∈J := ⟨hb.1.trans hx.1.le,hx.2.le.trans ht.2⟩
        have mid := cutoff_mono hs hb jx hx.1.le
        have nn := mul_nonneg (mul_nonneg coef (cos_nonneg_J jx)) (sub_nonneg.mpr (part.trans (cmp.trans mid)))
        linarith)
    constructor
    · linarith [compare (u:=b) ⟨hb.1,bt⟩]
    · intro _ strict
      linarith [strict_compare bpos bt strict]
theorem one_side_barrier {s t : ℝ} (hs : 0<s) (h1 : s<1) (ht : t∈Icc 0 (π/2))
    (hk : t/s^2 ≤ π) {θ F : ℝ→ℝ} (hc : ContinuousOn θ (Icc 0 (π/2)))
    (bound : ∀ v∈Icc 0 (π/2), |θ v|≤v) (fc : ContinuousOn F (Icc 0 (π/2))) (zero : F 0=0)
    (der : ∀ v∈Ioo 0 (π/2), HasDerivAt F ((1/s-s^3)*cos v*cos (θ v/s^2)) v) :
    ∃ b∈Icc 0 (π/2), 2*s*cos t*sin (t/s^2) ≤
      F b + s^3*sin b*cos (θ b/s^2) + s*cos b*|sin (θ b/s^2)| := by
  obtain ⟨b,hb,h,_⟩ := one_side_sharp hs h1 ht hk hc bound fc zero der
  exact ⟨b,hb,h⟩

end OMA.ChordBarrier

namespace OMA.ChordRegularity
open Real Set

/-- Nonvanishing of the chord-coordinate Jacobian throughout a chord bounds the turning rate. -/
theorem slope_of_regular (p : ℝ) (reg : ∀ t ∈ Ioo (-1:ℝ) 1, 1+t*p ≠ 0) : |p| ≤ 1 := by
  by_contra! h
  have hp : p ≠ 0 := by intro e; norm_num [e] at h
  have hinv : |-(1/p)| < 1 := by
    rw [abs_neg,abs_div,abs_one,div_lt_one (abs_pos.mpr hp)]
    exact h
  apply reg (-(1/p)) (abs_lt.mp hinv)
  field_simp
  norm_num

/-- Cartesian chord coordinates. The normalized chord coordinate t ranges between -1 and 1. -/
private noncomputable def chordX (a v t : ℝ) := -sin v*sin a + t*cos v*cos a
private noncomputable def chordY (a v t : ℝ) :=  sin v*cos a + t*cos v*sin a

/-- The Cartesian determinant is cos²(v) (1+t θ'(v)), in parameter order (t,v). -/
theorem chord_det {θ : ℝ → ℝ} {v p : ℝ} (d : HasDerivAt θ p v) (t : ℝ) :
    (deriv (fun z => chordX (θ v) v z) t) * (deriv (fun u => chordY (θ u) u t) v) -
    (deriv (fun z => chordY (θ v) v z) t) * (deriv (fun u => chordX (θ u) u t) v) =
    cos v ^ 2 * (1+t*p) := by
  have dx : HasDerivAt (fun u => chordX (θ u) u t) _ v :=
    (((hasDerivAt_sin v).neg.mul d.sin).add (((hasDerivAt_cos v).const_mul t).mul d.cos))
  have dy : HasDerivAt (fun u => chordY (θ u) u t) _ v :=
    (((hasDerivAt_sin v).mul d.cos).add (((hasDerivAt_cos v).const_mul t).mul d.sin))
  have ex : HasDerivAt (fun z => chordX (θ v) v z) ((1*cos v)*cos (θ v)) t :=
    (((hasDerivAt_id t).mul_const (cos v)).mul_const (cos (θ v))).const_add _
  have ey : HasDerivAt (fun z => chordY (θ v) v z) ((1*cos v)*sin (θ v)) t :=
    (((hasDerivAt_id t).mul_const (cos v)).mul_const (sin (θ v))).const_add _
  rw [dx.deriv,dy.deriv,ex.deriv,ey.deriv]
  simp only [Pi.neg_apply]
  linear_combination (cos v^2*(1+t*p))*(cos_sq_add_sin_sq (θ v))

/-- A regular chord coordinate system automatically satisfies the pointwise turning-rate bound. -/
theorem slope_of_cartesian_regular {θ : ℝ → ℝ} {v p : ℝ} (d : HasDerivAt θ p v)
    (reg : ∀ t∈Ioo (-1:ℝ) 1,
      (deriv (fun z => chordX (θ v) v z) t) * (deriv (fun u => chordY (θ u) u t) v) -
      (deriv (fun z => chordY (θ v) v z) t) * (deriv (fun u => chordX (θ u) u t) v) ≠ 0) :
    |p| ≤ 1 := by
  apply slope_of_regular
  intro t ht hzero
  apply reg t ht
  rw [chord_det d t,hzero,mul_zero]
end OMA.ChordRegularity

open Set


open Set

namespace OMA.NearThresholdSample

private noncomputable def cos4 (x : ℝ) : ℝ := 1-x^2/2+x^4/24
private noncomputable def sin5 (x : ℝ) : ℝ := x-x^3/6+x^5/120
private noncomputable def cos6 (x : ℝ) : ℝ := cos4 x-x^6/720
private noncomputable def sin7 (x : ℝ) : ℝ := sin5 x-x^7/5040
private noncomputable def cos8 (x : ℝ) : ℝ := cos6 x+x^8/40320
private noncomputable def sin9 (x : ℝ) : ℝ := sin7 x+x^9/362880
private noncomputable def cos10 (x : ℝ) : ℝ := cos8 x-x^10/3628800
private noncomputable def sin11 (x : ℝ) : ℝ := sin9 x-x^11/39916800

private theorem nonneg_from_deriv {f : ℝ → ℝ} (h0 : f 0 = 0) (hc : Continuous f)
    (hd : Differentiable ℝ f) (hder : ∀ t ≥ 0, 0 ≤ deriv f t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  rw [← h0]
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    hc.continuousOn hd.differentiableOn (fun t ht => hder t (interior_subset ht))
  exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

private theorem cos4_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cos4 x := by
  let f := fun t : ℝ => cos4 t - Real.cos t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4])
    (by dsimp [f, cos4]; fun_prop)
    (by dsimp [f, cos4]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = Real.sin t - (t-t^3/6) := by
    dsimp [f, cos4]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (Real.sin_ge_sub_cube ht)

private theorem sin5_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sin5 x := by
  let f := fun t : ℝ => sin5 t - Real.sin t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, sin5])
    (by dsimp [f, cos4, sin5]; fun_prop)
    (by dsimp [f, cos4, sin5]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = cos4 t - Real.cos t := by
    dsimp [f, cos4, sin5]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (cos4_upper ht)

private theorem cos6_lower {x : ℝ} (hx : 0 ≤ x) : cos6 x ≤ Real.cos x := by
  let f := fun t : ℝ => Real.cos t - cos6 t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, sin5])
    (by dsimp [f, cos4, cos6, sin5]; fun_prop)
    (by dsimp [f, cos4, cos6, sin5]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = sin5 t - Real.sin t := by
    dsimp [f, cos4, cos6, sin5]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (sin5_upper ht)

private theorem sin7_lower {x : ℝ} (hx : 0 ≤ x) : sin7 x ≤ Real.sin x := by
  let f := fun t : ℝ => Real.sin t - sin7 t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, sin5, sin7])
    (by dsimp [f, cos4, cos6, sin5, sin7]; fun_prop)
    (by dsimp [f, cos4, cos6, sin5, sin7]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = Real.cos t - cos6 t := by
    dsimp [f, cos4, cos6, sin5, sin7]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (cos6_lower ht)

private theorem cos8_upper {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ cos8 x := by
  let f := fun t : ℝ => cos8 t - Real.cos t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, cos8, sin5, sin7])
    (by dsimp [f, cos4, cos6, cos8, sin5, sin7]; fun_prop)
    (by dsimp [f, cos4, cos6, cos8, sin5, sin7]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = Real.sin t - sin7 t := by
    dsimp [f, cos4, cos6, cos8, sin5, sin7]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (sin7_lower ht)

private theorem sin9_upper {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sin9 x := by
  let f := fun t : ℝ => sin9 t - Real.sin t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, cos8, sin5, sin7, sin9])
    (by dsimp [f, cos4, cos6, cos8, sin5, sin7, sin9]; fun_prop)
    (by dsimp [f, cos4, cos6, cos8, sin5, sin7, sin9]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = cos8 t - Real.cos t := by
    dsimp [f, cos4, cos6, cos8, sin5, sin7, sin9]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (cos8_upper ht)

private theorem cos10_lower {x : ℝ} (hx : 0 ≤ x) : cos10 x ≤ Real.cos x := by
  let f := fun t : ℝ => Real.cos t - cos10 t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9])
    (by dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9]; fun_prop)
    (by dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = sin9 t - Real.sin t := by
    dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (sin9_upper ht)

private theorem sin11_lower {x : ℝ} (hx : 0 ≤ x) : sin11 x ≤ Real.sin x := by
  let f := fun t : ℝ => Real.sin t - sin11 t
  refine sub_nonneg.mp (nonneg_from_deriv (f := f) (by norm_num [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9, sin11])
    (by dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9, sin11]; fun_prop)
    (by dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9, sin11]; fun_prop) (fun t ht => ?_) hx)
  have h : deriv f t = Real.cos t - cos10 t := by
    dsimp [f, cos4, cos6, cos8, cos10, sin5, sin7, sin9, sin11]
    simp (disch := fun_prop)
    ring
  rw [h]
  exact sub_nonneg.mpr (cos10_lower ht)


private noncomputable def left : ℝ := 56068/100000
private noncomputable def right : ℝ := 561/1000
private noncomputable def w : ℝ := 14213/10000

private theorem height_left : 1 < 2*left*Real.cos (w*left^2)*Real.sin w := by
  have hT : 0 ≤ w*left^2 := by norm_num [w, left]
  have hw : 0 ≤ w := by norm_num [w]
  have hsin : 0 ≤ sin11 w := by norm_num [w, sin11, sin9, sin7, sin5]
  have hcos : 0 ≤ cos10 (w*left^2) := by norm_num [w, left, cos10, cos8, cos6, cos4]
  have hc : cos10 (w*left^2) ≤ Real.cos (w*left^2) := cos10_lower hT
  have hs : sin11 w ≤ Real.sin w := sin11_lower hw
  have h2 : 0 ≤ 2*left := by norm_num [left]
  calc
    1 < 2*left*cos10 (w*left^2)*sin11 w := by
      norm_num [left, w, cos10, cos8, cos6, cos4, sin11, sin9, sin7, sin5]
    _ ≤ 2*left*Real.cos (w*left^2)*sin11 w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc h2) hsin
    _ ≤ _ := mul_le_mul_of_nonneg_left hs (mul_nonneg h2 (hcos.trans hc))

private theorem t_bounds {s : ℝ} (hs : s ∈ Icc left right) : 0 ≤ w*s^2 ∧ w*s^2 ≤ 1/2 := by
  have hw : 0 ≤ w := by norm_num [w]
  constructor
  · exact mul_nonneg hw (sq_nonneg _)
  · have hlo : 0 ≤ s := (by norm_num [left] : 0 ≤ left).trans hs.1
    have hhi : 0 ≤ right := by norm_num [right]
    have h := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hlo hhi).2 hs.2) hw
    exact h.trans (by norm_num [w, right])

private theorem g_mono : MonotoneOn (fun s : ℝ => s*Real.cos (w*s^2)) (Icc left right) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc left right) (by fun_prop) (by fun_prop)
  intro s hs
  have hd : deriv (fun s : ℝ => s*Real.cos (w*s^2)) s =
      Real.cos (w*s^2)-(2*(w*s^2))*Real.sin (w*s^2) := by
    simp (disch := fun_prop)
    ring
  rw [hd]
  let t := w*s^2
  have ht := t_bounds (interior_subset hs)
  change 0 ≤ t ∧ t ≤ 1/2 at ht
  change 0 ≤ Real.cos t-2*t*Real.sin t
  have hc0 : 1-t^2/2 ≤ Real.cos t := Real.one_sub_sq_div_two_le_cos
  have hsin : 2*t*Real.sin t ≤ 2*t*t :=
    mul_le_mul_of_nonneg_left (Real.sin_le ht.1) (mul_nonneg (by norm_num) ht.1)
  have hsq : t^2 ≤ (1/2:ℝ)^2 := (sq_le_sq₀ ht.1 (by norm_num)).2 ht.2
  nlinarith

/-- The rational sample t = 1.4213 s² has strict height above one throughout
the interval from 0.56068 to 0.561. -/
theorem strict_sample_height_near_threshold {s : ℝ}
    (hs : 56068/100000 ≤ s) (hs' : s ≤ 561/1000) :
    ∃ t ∈ Icc 0 (Real.pi/2), t/s^2 ≤ Real.pi ∧
      1 < 2*s*Real.cos t*Real.sin (t/s^2) := by
  have hm : s ∈ Icc left right := ⟨hs, hs'⟩
  have hsp : 0 < s := lt_of_lt_of_le (by norm_num [left] : 0 < left) hm.1
  have ht := t_bounds hm
  have he : w*s^2/s^2 = w := by field_simp [hsp.ne']
  refine ⟨w*s^2, ⟨ht.1, by linarith [ht.2, Real.pi_gt_three]⟩, ?_, ?_⟩
  · rw [he]
    have hw : w ≤ 3 := by norm_num [w]
    linarith [Real.pi_gt_three]
  · rw [he]
    have hL : left ∈ Icc left right := ⟨le_rfl, by norm_num [left,right]⟩
    have h := g_mono hL hm hm.1
    have hsin : 0 ≤ Real.sin w := Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num [w])
      (by
        have hw : w ≤ 3 := by norm_num [w]
        linarith [Real.pi_gt_three])
    exact height_left.trans_le (by
      have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 2*Real.sin w by positivity)
      linarith [hh])

end OMA.NearThresholdSample



namespace OMA.ChordBridge

private def upperCos {F : Type*} [Field F] (z : F) : F := 1 - z^2/2 + z^4/24
private def upperSin {F : Type*} [Field F] (z : F) : F := z - z^3/6 + z^5/120
private def lowerCos {F : Type*} [Field F] (z : F) : F := upperCos z - z^6/720
private def lowerSin {F : Type*} [Field F] (z : F) : F := upperSin z - z^7/5040

private theorem upper_cos_bound {z : ℝ} (hz : 0 ≤ z) : Real.cos z ≤ upperCos z := by
  let f := fun t : ℝ => upperCos t - Real.cos t
  have hd (x : ℝ) : deriv f x = Real.sin x - (x - x^3/6) := by
    dsimp [f, upperCos]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f, upperCos]; fun_prop) (by dsimp [f, upperCos]; fun_prop)
    intro x hx
    rw [hd]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hx))
  simpa [f, upperCos] using hm (a := 0) (by simp) hz hz

private theorem upper_sin_bound {z : ℝ} (hz : 0 ≤ z) : Real.sin z ≤ upperSin z := by
  let f := fun t : ℝ => upperSin t - Real.sin t
  have hd (x : ℝ) : deriv f x = upperCos x - Real.cos x := by
    dsimp [f, upperSin, upperCos]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f, upperSin]; fun_prop) (by dsimp [f, upperSin]; fun_prop)
    intro x hx
    rw [hd]
    exact sub_nonneg.mpr (upper_cos_bound (interior_subset hx))
  simpa [f, upperSin] using hm (a := 0) (by simp) hz hz

private theorem lower_cos_bound {z : ℝ} (hz : 0 ≤ z) : lowerCos z ≤ Real.cos z := by
  let f := fun t : ℝ => Real.cos t - lowerCos t
  have hd (x : ℝ) : deriv f x = upperSin x - Real.sin x := by
    dsimp [f, lowerCos, upperCos, upperSin]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f, lowerCos, upperCos]; fun_prop) (by dsimp [f, lowerCos, upperCos]; fun_prop)
    intro x hx
    rw [hd]
    exact sub_nonneg.mpr (upper_sin_bound (interior_subset hx))
  simpa [f, lowerCos, upperCos] using hm (a := 0) (by simp) hz hz

private theorem lower_sin_bound {z : ℝ} (hz : 0 ≤ z) : lowerSin z ≤ Real.sin z := by
  let f := fun t : ℝ => Real.sin t - lowerSin t
  have hd (x : ℝ) : deriv f x = Real.cos x - lowerCos x := by
    dsimp [f, lowerCos, upperCos, lowerSin, upperSin]
    simp (disch := fun_prop)
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by dsimp [f, lowerSin, upperSin]; fun_prop) (by dsimp [f, lowerSin, upperSin]; fun_prop)
    intro x hx
    rw [hd]
    exact sub_nonneg.mpr (lower_cos_bound (interior_subset hx))
  simpa [f, lowerSin, upperSin] using hm (a := 0) (by simp) hz hz

private def check (θ l h : ℚ) : Bool :=
  decide (1 < 2*l*lowerCos θ*lowerSin (θ/h^2))

private def certify (θ : ℚ) : ℕ → ℚ → ℚ → Bool
  | 0, l, h => check θ l h
  | n+1, l, h => check θ l h ||
      (certify θ n l ((l+h)/2) && certify θ n ((l+h)/2) h)

private theorem check_sound {θ l h : ℚ} {s : ℝ}
    (hθ : 0 ≤ (θ:ℝ)) (hc : 0 ≤ lowerCos (θ:ℝ)) (hl : 0 ≤ (l:ℝ))
    (hls : (l:ℝ) ≤ s) (hsh : s ≤ (h:ℝ)) (hs : 0 < s)
    (hθs : (θ:ℝ)/s^2 ≤ Real.pi/2) (hcheck : check θ l h = true) :
    1 < 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
  have hq : 1 < 2*l*lowerCos θ*lowerSin (θ/h^2) := of_decide_eq_true hcheck
  have hr : 1 < 2*(l:ℝ)*lowerCos (θ:ℝ)*lowerSin ((θ:ℝ)/(h:ℝ)^2) := by
    unfold lowerCos upperCos lowerSin upperSin at hq ⊢
    exact_mod_cast hq
  have hh : 0 < (h:ℝ) := hs.trans_le hsh
  have hz : 0 ≤ (θ:ℝ)/(h:ℝ)^2 := by positivity
  have hsq : s^2 ≤ (h:ℝ)^2 := by gcongr
  have hratio : (θ:ℝ)/(h:ℝ)^2 ≤ (θ:ℝ)/s^2 :=
    div_le_div_of_nonneg_left hθ (sq_pos_of_pos hs) hsq
  have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := (θ:ℝ)/(h:ℝ)^2) (by linarith [Real.pi_pos]) hθs hratio
  have hb := (lower_sin_bound hz).trans hsin
  have hc' := lower_cos_bound hθ
  have hsinn : 0 ≤ Real.sin ((θ:ℝ)/s^2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
  calc
    1 < 2*(l:ℝ)*lowerCos (θ:ℝ)*lowerSin ((θ:ℝ)/(h:ℝ)^2) := hr
    _ ≤ 2*(l:ℝ)*lowerCos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
      gcongr

private theorem certify_sound {θ : ℚ} {s : ℝ}
    (hθ : 0 ≤ (θ:ℝ)) (hc : 0 ≤ lowerCos (θ:ℝ)) (hs : 0 < s)
    (hθs : (θ:ℝ)/s^2 ≤ Real.pi/2) (n : ℕ) {l h : ℚ}
    (hl : 0 ≤ (l:ℝ)) (hls : (l:ℝ) ≤ s) (hsh : s ≤ (h:ℝ))
    (hcert : certify θ n l h = true) :
    1 < 2*s*Real.cos (θ:ℝ)*Real.sin ((θ:ℝ)/s^2) := by
  induction n generalizing l h with
  | zero => exact check_sound hθ hc hl hls hsh hs hθs hcert
  | succ n ih =>
    rw [certify, Bool.or_eq_true, Bool.and_eq_true] at hcert
    rcases hcert with hgood | ⟨hlgood, hrgood⟩
    · exact check_sound hθ hc hl hls hsh hs hθs hgood
    · let m := (l+h)/2
      by_cases hm : s ≤ (m:ℝ)
      · exact ih hl hls hm hlgood
      · have hm' : 0 ≤ (m:ℝ) := by dsimp [m]; push_cast; linarith
        exact ih hm' (le_of_not_ge hm) hsh hrgood

private theorem angle_lo_height {s : ℝ} (hl : 561/1000 ≤ s) (hh : s ≤ 7/10) :
    1 < 2*s*Real.cos (9/20)*Real.sin ((9/20)/s^2) := by
  have hs : 0 < s := by linarith
  have h : (9/20 : ℝ) / s^2 ≤ Real.pi/2 := by
    have hs2 : (561/1000:ℝ)^2 ≤ s^2 := by gcongr
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    have ht := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ Real.pi/2 by positivity)
    have ht' := mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (561/1000:ℝ)^2 by norm_num)
    nlinarith
  have hcheck : certify (9/20) 14 (561/1000) (7/10) = true := by decide +kernel
  have hbound := certify_sound (θ := (9/20 : ℚ)) (s := s) (by norm_num)
    (by norm_num [lowerCos, upperCos]) hs (by norm_num; exact h) 14
    (by norm_num : 0 ≤ ((561/1000:ℚ):ℝ)) (by norm_num; exact hl) (by norm_num; exact hh) hcheck
  norm_num at hbound ⊢
  exact hbound

private theorem angle_mid_height {s : ℝ} (hl : 7/10 ≤ s) (hh : s ≤ 71/100) :
    1 < 2*s*Real.cos (1/2)*Real.sin ((1/2)/s^2) := by
  have hs : 0 < s := by linarith
  have h : (1/2 : ℝ) / s^2 ≤ Real.pi/2 := by
    have hs2 : (7/10:ℝ)^2 ≤ s^2 := by gcongr
    apply (div_le_iff₀ (sq_pos_of_pos hs)).2
    have ht := mul_le_mul_of_nonneg_left hs2 (show 0 ≤ Real.pi/2 by positivity)
    have ht' := mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (7/10:ℝ)^2 by norm_num)
    nlinarith
  have hcheck : certify (1/2) 0 (7/10) (71/100) = true := by decide +kernel
  have hbound := certify_sound (θ := (1/2 : ℚ)) (s := s) (by norm_num)
    (by norm_num [lowerCos, upperCos]) hs (by norm_num; exact h) 0
    (by norm_num : 0 ≤ ((7/10:ℚ):ℝ)) (by norm_num; exact hl) (by norm_num; exact hh) hcheck
  norm_num at hbound ⊢
  exact hbound

private theorem angle_hi_height {s : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hs₂ : 1/2 < s^2) :
    1 < 2*s*Real.cos (Real.pi/4)*Real.sin ((Real.pi/4)/s^2) := by
  let z := (Real.pi/4)/s^2
  have hsp : 0 < s^2 := sq_pos_of_pos hs
  have hs' : s^2 < 1 := by nlinarith [mul_pos hs (sub_pos.mpr hs₁)]
  have hzl : Real.pi/4 < z := (lt_div_iff₀ hsp).2 <|
    by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hs')]
  have hzu : z < Real.pi/2 := (div_lt_iff₀ hsp).2 <|
    by nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hs₂)]
  have hz : 0 ≤ z := by linarith [Real.pi_pos]
  have hb := Real.mul_lt_sin (x := 2*z-Real.pi/2) (by linarith) (by linarith)
  rw [Real.sin_sub_pi_div_two, Real.cos_two_mul] at hb
  have hratio : 2/Real.pi*(2*z-Real.pi/2) = 1/s^2-1 := by
    dsimp [z]
    field_simp [hs.ne', Real.pi_ne_zero]
    ring
  rw [hratio] at hb
  have htrig := Real.sin_sq_add_cos_sq z
  have hr : 1/s^2 < 2*(Real.sin z)^2 := by linarith
  have hr' := (div_lt_iff₀ hsp).1 hr
  have hc : (Real.cos (Real.pi/4))^2 = 1/2 := by
    rw [Real.cos_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change 1 < 2*s*Real.cos (Real.pi/4)*Real.sin z
  have hn : 0 ≤ 2*s*Real.cos (Real.pi/4)*Real.sin z := by
    have hcos : 0 ≤ Real.cos (Real.pi/4) := by rw [Real.cos_pi_div_four]; positivity
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi hz (by linarith [Real.pi_pos])
    positivity
  apply (sq_lt_sq₀ (by norm_num : (0:ℝ) ≤ 1) hn).mp
  calc
    1^2 = (1:ℝ) := by norm_num
    _ < 2*(Real.sin z)^2 * s^2 := hr'
    _ = (2*s*Real.cos (Real.pi/4)*Real.sin z)^2 := by
      rw [mul_pow, mul_pow, mul_pow, hc]
      ring


/-- A sample with strict obstruction height for every s in the upper range. -/
private theorem strict_sample_height_coarse {s : ℝ} (hlo : 561/1000 ≤ s) (hhi : s < 1) :
    ∃ t ∈ Icc 0 (Real.pi/2), t/s^2 ≤ Real.pi ∧
      1 < 2*s*Real.cos t*Real.sin (t/s^2) := by
  have hs : 0 < s := by linarith
  have hp : 0 < s^2 := sq_pos_of_pos hs
  by_cases h : s ≤ 7/10
  · refine ⟨9/20, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩,
      ?_, angle_lo_height hlo h⟩
    have hsq : (561/1000:ℝ)^2 ≤ s^2 := by gcongr
    apply (div_le_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le,
      mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (561/1000:ℝ)^2 by norm_num)]
  · by_cases h' : s ≤ 71/100
    · refine ⟨1/2, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩,
        ?_, angle_mid_height (le_of_not_ge h) h'⟩
      have hl : (7/10:ℝ) ≤ s := le_of_not_ge h
      have hsq : (7/10:ℝ)^2 ≤ s^2 := by gcongr
      apply (div_le_iff₀ hp).2
      nlinarith [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le,
        mul_lt_mul_of_pos_right Real.pi_gt_three (show 0 < (7/10:ℝ)^2 by norm_num)]
    · have hl : (71/100:ℝ) ≤ s := le_of_not_ge h'
      have hsq : (71/100:ℝ)^2 ≤ s^2 := by gcongr
      have h₂ : 1/2 < s^2 := by linarith
      refine ⟨Real.pi/4, ⟨by positivity, by linarith [Real.pi_pos]⟩,
        ?_, angle_hi_height hs hhi h₂⟩
      apply (div_le_iff₀ hp).2
      nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h₂.le)]

theorem strict_sample_height {s : ℝ} (hlo : 56068/100000 ≤ s) (hhi : s < 1) :
    ∃ t ∈ Icc 0 (Real.pi/2), t/s^2 ≤ Real.pi ∧ 1 < 2*s*Real.cos t*Real.sin (t/s^2) := by
  by_cases h : s ≤ 561/1000
  · exact OMA.NearThresholdSample.strict_sample_height_near_threshold hlo h
  · exact strict_sample_height_coarse (le_of_not_ge h) hhi

end OMA.ChordBridge


namespace OMA.ChordBridge

/-- The signed midpoint derivative induced by scaling the tangential and normal
directions by s and 1/s, respectively. -/
private noncomputable def midpointSlope (s v θ q : ℝ) : ℝ :=
  (1 / s) * Real.cos v * Real.cos (θ / s^2) -
    s * Real.sin v * q * Real.sin (θ / s^2)

/-- Derivative of the midpoint height after subtracting its explicit boundary term. -/
theorem hasDerivAt_primitive {s v q : ℝ} {θ m : ℝ → ℝ} (hs : 0 < s)
    (hθ : HasDerivAt θ q v) (hm : HasDerivAt m (midpointSlope s v (θ v) q) v) :
    HasDerivAt
      (fun v => m v - m 0 - s^3 * (Real.sin v * Real.cos (θ v / s^2)))
      ((1/s-s^3)*Real.cos v*Real.cos (θ v/s^2)) v := by
  have hc := (hθ.div_const (s^2)).cos
  have hterm := ((Real.hasDerivAt_sin v).mul hc).const_mul (s^3)
  have hsub := (hm.sub_const (m 0)).sub hterm
  change HasDerivAt
    (fun v => m v - m 0 - s^3 * (Real.sin v * Real.cos (θ v / s^2))) _ v at hsub
  apply hsub.congr_deriv
  unfold midpointSlope
  field_simp [hs.ne']
  ring

/-- A chord angle starting at zero and turning at speed at most one has
absolute angle bounded by absolute signed foot parameter. -/
theorem angle_bound_of_slope {θ q : ℝ → ℝ} (hz : θ 0 = 0)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1) :
    ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |θ v| ≤ |v| := by
  intro v hv
  have hzmem : (0 : ℝ) ∈ Icc (-(Real.pi/2)) (Real.pi/2) :=
    ⟨by linarith [Real.pi_pos], by positivity⟩
  have h := (convex_Icc (-(Real.pi/2)) (Real.pi/2)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt)
    (fun x hx => by simpa only [Real.norm_eq_abs] using hq x hx) hzmem hv
  simpa only [hz, sub_zero, one_mul, Real.norm_eq_abs] using h

/-- The analytic barrier applied to one half of the chord family. -/
private def OneSideBarrier : Prop :=
  ∀ {s t : ℝ}, 0 < s → s < 1 → t ∈ Icc 0 (Real.pi/2) → t/s^2 ≤ Real.pi →
    ∀ {θ F : ℝ → ℝ}, ContinuousOn θ (Icc 0 (Real.pi/2)) →
      (∀ v ∈ Icc 0 (Real.pi/2), |θ v| ≤ v) →
      ContinuousOn F (Icc 0 (Real.pi/2)) → F 0 = 0 →
      (∀ v ∈ Ioo 0 (Real.pi/2),
        HasDerivAt F ((1/s-s^3)*Real.cos v*Real.cos (θ v/s^2)) v) →
      ∃ b ∈ Icc 0 (Real.pi/2),
        2*s*Real.cos t*Real.sin (t/s^2) ≤
          F b + s^3*Real.sin b*Real.cos (θ b/s^2) +
            s*Real.cos b*|Real.sin (θ b/s^2)|

private theorem one_side_endpoint_excess (hb : OneSideBarrier)
    {s t : ℝ} {θ q m : ℝ → ℝ} (hs : 0 < s) (h1 : s < 1)
    (ht : t ∈ Icc 0 (Real.pi/2)) (hk : t/s^2 ≤ Real.pi)
    (hθ : ContinuousOn θ (Icc 0 (Real.pi/2)))
    (bound : ∀ v ∈ Icc 0 (Real.pi/2), |θ v| ≤ v)
    (hm : ContinuousOn m (Icc 0 (Real.pi/2)))
    (hθ' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt θ (q v) v)
    (hm' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt m (midpointSlope s v (θ v) (q v)) v) :
    ∃ b ∈ Icc 0 (Real.pi/2),
      2*s*Real.cos t*Real.sin (t/s^2) ≤
        m b - m 0 + s*Real.cos b*|Real.sin (θ b/s^2)| := by
  let F : ℝ → ℝ := fun v => m v - m 0 - s^3 * (Real.sin v * Real.cos (θ v / s^2))
  have hF : ContinuousOn F (Icc 0 (Real.pi/2)) := by
    dsimp [F]
    fun_prop
  obtain ⟨b, hbi, hval⟩ :=
    hb hs h1 ht hk hθ bound hF (by simp [F])
      (fun v hv => hasDerivAt_primitive hs (hθ' v hv) (hm' v hv))
  refine ⟨b, hbi, hval.trans_eq ?_⟩
  dsimp [F]
  ring

private theorem signed_endpoint_strict
    {s t : ℝ} {θ q m : ℝ → ℝ} (hs : 0 < s) (h1 : s < 1)
    (ht : t ∈ Icc 0 (Real.pi/2)) (hk : t/s^2 ≤ Real.pi)
    (hθ : ContinuousOn θ (Icc 0 (Real.pi/2)))
    (bound : ∀ v ∈ Icc 0 (Real.pi/2), |θ v| ≤ v)
    (tp : 0<t) (strict : ∀ x∈Ioo 0 (Real.pi/2), |θ x|<x)
    (hm : ContinuousOn m (Icc 0 (Real.pi/2)))
    (hθ' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt θ (q v) v)
    (hm' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt m (midpointSlope s v (θ v) (q v)) v) :
    ∃ b ∈ Icc 0 (Real.pi/2),
      2*s*Real.cos t*Real.sin (t/s^2) <
        m b - m 0 + s*Real.cos b*|Real.sin (θ b/s^2)| := by
  let F : ℝ → ℝ := fun v => m v - m 0 - s^3 * (Real.sin v * Real.cos (θ v / s^2))
  have hF : ContinuousOn F (Icc 0 (Real.pi/2)) := by
    dsimp [F]
    fun_prop
  obtain ⟨b, hbi, _, hval⟩ :=
    OMA.ChordBarrier.one_side_sharp hs h1 ht hk hθ bound hF (by simp [F])
      (fun v hv => hasDerivAt_primitive hs (hθ' v hv) (hm' v hv))
  refine ⟨b, hbi, (hval tp strict).trans_eq ?_⟩
  dsimp [F]
  ring

theorem no_contained_vertical_at_test (hb : OneSideBarrier)
    {s t : ℝ} {θ q m : ℝ → ℝ} (hs : 0<s) (h1 : s < 1)
    (ht : t∈Icc 0 (Real.pi/2)) (hk : t/s^2≤Real.pi) (hheight : 1≤2*s*Real.cos t*Real.sin (t/s^2))
    (equality : 1=2*s*Real.cos t*Real.sin (t/s^2) → ∀ x∈Ioo 0 (Real.pi/2), |θ x|<x)
    (hθ : ContinuousOn θ (Icc (-(Real.pi/2)) (Real.pi/2)))
    (hm : ContinuousOn m (Icc (-(Real.pi/2)) (Real.pi/2)))
    (bound : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |θ v| ≤ |v|)
    (hθ' : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hm' : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2),
      HasDerivAt m (midpointSlope s v (θ v) (q v)) v)
    (endpoints : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2),
      |m v + s*Real.cos v*Real.sin (θ v/s^2)| ≤ 1 ∧
      |m v - s*Real.cos v*Real.sin (θ v/s^2)| ≤ 1) : False := by
  let I := Icc (-(Real.pi/2)) (Real.pi/2)
  let J := Icc 0 (Real.pi/2)
  have hsub : J ⊆ I := fun v hv => ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
  have hsubo : Ioo 0 (Real.pi/2) ⊆ Ioo (-(Real.pi/2)) (Real.pi/2) :=
    fun v hv => ⟨by linarith [hv.1, Real.pi_pos], hv.2⟩
  have href : MapsTo (fun v : ℝ => -v) J I := by
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1, Real.pi_pos]⟩
  have hrefo : MapsTo (fun v : ℝ => -v) (Ioo 0 (Real.pi/2))
      (Ioo (-(Real.pi/2)) (Real.pi/2)) := by
    intro v hv
    exact ⟨by linarith [hv.2], by linarith [hv.1, Real.pi_pos]⟩
  have hbound : ∀ v ∈ J, |θ v| ≤ v := by
    intro v hv
    simpa only [abs_of_nonneg hv.1] using bound v (hsub hv)
  have pos : ∃ v∈J, 1 < m v-m 0+s*Real.cos v*|Real.sin (θ v/s^2)| := by
    rcases hheight.lt_or_eq with hh | e
    · obtain ⟨v,hv,hvb⟩ := one_side_endpoint_excess hb hs h1 ht hk
        (hθ.mono hsub) hbound (hm.mono hsub)
        (fun v hv => hθ' v (hsubo hv)) (fun v hv => hm' v (hsubo hv))
      exact ⟨v,hv,hh.trans_le hvb⟩
    · have tp : 0<t := lt_of_le_of_ne ht.1 (by rintro rfl; norm_num at e)
      obtain ⟨v,hv,hvb⟩ := signed_endpoint_strict hs h1 ht hk (hθ.mono hsub) hbound tp
        (equality e) (hm.mono hsub) (fun v hv => hθ' v (hsubo hv)) (fun v hv => hm' v (hsubo hv))
      exact ⟨v,hv,e.trans_lt hvb⟩
  obtain ⟨v,hv,hvb⟩ := pos
  let θr := fun v : ℝ => -θ (-v)
  let mr := fun v : ℝ => -m (-v)
  have hθr : ContinuousOn θr J := (hθ.comp (continuous_neg.continuousOn) href).neg
  have hmr : ContinuousOn mr J := (hm.comp (continuous_neg.continuousOn) href).neg
  have hbr : ∀ v ∈ J, |θr v| ≤ v := by
    intro v hv
    simpa only [θr, abs_neg, abs_of_nonneg hv.1] using bound (-v) (href hv)
  have hθr' : ∀ v ∈ Ioo 0 (Real.pi/2), HasDerivAt θr (q (-v)) v := by
    intro v hv
    have hd := ((hθ' (-v) (hrefo hv)).comp v (hasDerivAt_id v).neg).neg
    change HasDerivAt (fun x => -θ (-x)) _ v at hd
    simpa only [θr, Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using hd
  have hmr' : ∀ v ∈ Ioo 0 (Real.pi/2),
      HasDerivAt mr (midpointSlope s v (θr v) (q (-v))) v := by
    intro v hv
    have hd := ((hm' (-v) (hrefo hv)).comp v (hasDerivAt_id v).neg).neg
    change HasDerivAt (fun x => -m (-x)) _ v at hd
    simpa only [mr, θr, Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg,
      midpointSlope, Real.cos_neg, Real.sin_neg, neg_div] using hd
  obtain ⟨w, hw, hwb⟩ := one_side_endpoint_excess hb hs h1 ht hk hθr hbr hmr hθr' hmr'
  have calc_v :
      m v + s*Real.cos v*|Real.sin (θ v/s^2)| ≤ 1 := by
    obtain ⟨hp, hq⟩ := endpoints v (hsub hv)
    rw [abs_le] at hp hq
    -- Split on the sign of the sine so the larger endpoint is explicit.
    by_cases h : 0 ≤ Real.sin (θ v/s^2)
    · simpa [abs_of_nonneg h] using hp.2
    · rw [abs_of_nonpos (le_of_not_ge h)]
      linarith [hq.2]
  have calc_w :
      -m (-w) + s*Real.cos w*|Real.sin (θr w/s^2)| ≤ 1 := by
    obtain ⟨hp, hq⟩ := endpoints (-w) (href hw)
    rw [abs_le] at hp hq
    simp only [θr, neg_div, Real.sin_neg, abs_neg]
    rw [Real.cos_neg] at hp hq
    by_cases h : 0 ≤ Real.sin (θ (-w)/s^2)
    · rw [abs_of_nonneg h]
      linarith [hq.1]
    · rw [abs_of_nonpos (le_of_not_ge h)]
      linarith [hp.1]
  dsimp only [mr] at hwb
  rw [neg_zero] at hwb
  linarith



/-- The two ends of a chord have vertical coordinates m(v) plus or minus
s cos(v) sin(θ(v)/s²). If all these ends lie in the vertical projection of
the unit disk, no such family exists in the certified upper range. -/
theorem no_contained_vertical_chords (hb : OneSideBarrier)
    {s : ℝ} {θ q m : ℝ → ℝ} (hlo : 56068/100000 ≤ s) (h1 : s < 1)
    (hθ : ContinuousOn θ (Icc (-(Real.pi/2)) (Real.pi/2)))
    (hm : ContinuousOn m (Icc (-(Real.pi/2)) (Real.pi/2)))
    (bound : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |θ v| ≤ |v|)
    (hθ' : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hm' : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2),
      HasDerivAt m (midpointSlope s v (θ v) (q v)) v)
    (endpoints : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2),
      |m v + s*Real.cos v*Real.sin (θ v/s^2)| ≤ 1 ∧
      |m v - s*Real.cos v*Real.sin (θ v/s^2)| ≤ 1) : False := by
  have hs : 0 < s := by linarith
  obtain ⟨t,ht,hk,h⟩ := strict_sample_height hlo h1
  exact no_contained_vertical_at_test hb hs h1 ht hk h.le (fun eq => False.elim (by linarith))
    hθ hm bound hθ' hm' endpoints

end OMA.ChordBridge



namespace OMA.ChordBridge

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private noncomputable def axisX : Plane := WithLp.toLp 2 ![1, 0]
private noncomputable def axisY : Plane := WithLp.toLp 2 ![0, 1]

/-- Unit direction along a chord. -/
private noncomputable def tangent (φ : ℝ) : Plane :=
  Real.cos φ • axisX + Real.sin φ • axisY

/-- Unit direction obtained by rotating the tangent by a positive right angle. -/
private noncomputable def normal (φ : ℝ) : Plane :=
  (-Real.sin φ) • axisX + Real.cos φ • axisY

/-- Location at signed distance r from the midpoint of the v-th chord. -/
private noncomputable def chord (θ : ℝ → ℝ) (v r : ℝ) : Plane :=
  Real.sin v • normal (θ v) + r • tangent (θ v)

private noncomputable def height : Plane →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 => ℝ) 1

@[simp] private theorem height_tangent (φ : ℝ) : height (tangent φ) = Real.sin φ := by
  change Real.cos φ * 0 + Real.sin φ * 1 = _
  ring

@[simp] private theorem height_normal (φ : ℝ) : height (normal φ) = Real.cos φ := by
  change (-Real.sin φ) * 0 + Real.cos φ * 1 = _
  ring

private theorem chord_norm_sq (θ : ℝ → ℝ) (v r : ℝ) :
    ‖chord θ v r‖^2 = Real.sin v^2 + r^2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (Real.sin v * (-Real.sin (θ v) * 1 + Real.cos (θ v) * 0) +
      r * (Real.cos (θ v) * 1 + Real.sin (θ v) * 0))^2 +
    (Real.sin v * (-Real.sin (θ v) * 0 + Real.cos (θ v) * 1) +
      r * (Real.cos (θ v) * 0 + Real.sin (θ v) * 1))^2 = _
  calc
    _ = (Real.sin v^2 + r^2) * (Real.cos (θ v)^2 + Real.sin (θ v)^2) := by ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one]

private theorem chord_mem_disk {θ : ℝ → ℝ} {v r : ℝ} (hr : |r| ≤ Real.cos v) :
    chord θ v r ∈ Metric.closedBall (0 : Plane) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hc : 0 ≤ Real.cos v := (abs_nonneg r).trans hr
  have hrsq : r^2 ≤ Real.cos v^2 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg r) hc).2 hr
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).1
  rw [chord_norm_sq]
  nlinarith [Real.sin_sq_add_cos_sq v]

private theorem hasDerivAt_normal {θ : ℝ → ℝ} {v q : ℝ} (hθ : HasDerivAt θ q v) :
    HasDerivAt (fun u => normal (θ u)) ((-q) • tangent (θ v)) v := by
  have hn := (hθ.sin.neg.smul_const axisX).add (hθ.cos.smul_const axisY)
  apply hn.congr_deriv
  simp [tangent, smul_add, smul_smul]
  module

private theorem hasDerivAt_midpoint {θ : ℝ → ℝ} {v q : ℝ} (hθ : HasDerivAt θ q v) :
    HasDerivAt (fun u => chord θ u 0)
      (Real.cos v • normal (θ v) + (-Real.sin v * q) • tangent (θ v)) v := by
  have h := (Real.hasDerivAt_sin v).smul (hasDerivAt_normal hθ)
  change HasDerivAt (fun u => Real.sin u • normal (θ u)) _ v at h
  have h' : HasDerivAt (fun u => chord θ u 0)
      (Real.sin v • (-q) • tangent (θ v) + Real.cos v • normal (θ v)) v := by
    simpa [chord] using h
  apply h'.congr_deriv
  rw [smul_smul, add_comm]
  module

private theorem hasDerivAt_chord {θ : ℝ → ℝ} (v r : ℝ) :
    HasDerivAt (chord θ v) (tangent (θ v)) r := by
  have h := (hasDerivAt_const r (Real.sin v • normal (θ v))).add
    ((hasDerivAt_id r).smul_const (tangent (θ v)))
  change HasDerivAt (chord θ v) (0 + (1 : ℝ) • tangent (θ v)) r at h
  simpa only [one_smul, zero_add] using h

private theorem vertical_affine {a : ℝ} {f : ℝ → ℝ} {b r : ℝ}
    (hb : 0 ≤ b) (hr : r ∈ Icc (-b) b)
    (h : ∀ x ∈ Icc (-b) b, HasDerivAt f a x) :
    f r = f 0 + r * a := by
  let H : ℝ → ℝ := fun x => f x - x*a
  have hd (x : ℝ) (hx : x ∈ Icc (-b) b) :
      HasDerivWithinAt H 0 (Icc (-b) b) x := by
    have hd' := (h x hx).fun_sub ((hasDerivAt_id x).mul_const a)
    simpa [H] using hd'.hasDerivWithinAt
  have h0 : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith, hb⟩
  have hh := (convex_Icc (-b) b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (fun _ _ => le_rfl : ∀ x ∈ Icc (-b) b, ‖(0:ℝ)‖ ≤ ‖(0:ℝ)‖) h0 hr
  have he : H r = H 0 := sub_eq_zero.mp (norm_eq_zero.mp (by simpa using hh))
  dsimp [H] at he
  linarith

open Real Set
/-- At a point whose differential already contracts the horizontal axis and expands
the vertical axis, every other contracting direction has zero vertical component. -/
private theorem unique_contracting_line {s θ φ : ℝ} (hs : 0<s) (h1 : s<1)
    {D : Plane →L[ℝ] Plane}
    (hx : D axisX = s • axisX) (hy : D axisY = (1/s) • axisY)
    (ht : D (tangent θ) = s • tangent φ) : sin θ = 0 := by
  have e : s • tangent φ = cos θ • s • axisX + sin θ • (1/s) • axisY := by
    rw [←ht,tangent,D.map_add,D.map_smul,D.map_smul,hx,hy]
  have x := congrArg (fun z : Plane => z 0) e
  have y := congrArg (fun z : Plane => z 1) e
  change s*(cos φ*1+sin φ*0) = cos θ*(s*1)+sin θ*((1/s)*0) at x
  change s*(cos φ*0+sin φ*1) = cos θ*(s*0)+sin θ*((1/s)*1) at y
  simp only [mul_zero,mul_one,add_zero,zero_add] at x y
  have hx2 := congrArg (fun z : ℝ => z^2) x
  have hy2 := congrArg (fun z : ℝ => z^2) y
  have eq : ((1/s)^2-s^2)*sin θ^2=0 := by
    linear_combination -hx2-hy2 + s^2*(Real.cos_sq_add_sin_sq φ) - s^2*(Real.cos_sq_add_sin_sq θ)
  have hi : 1<(1/s) := (one_lt_div hs).2 h1
  have gap : 0<(1/s)^2-s^2 := by nlinarith [mul_pos (by linarith : 0<1/s-s) (by linarith : 0<1/s+s)]
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left gap.ne')

/-- Extremal turning makes the chord share an endpoint with the central diameter.
Smoothness there would give two distinct compressed principal directions. -/
theorem strict_turning {s : ℝ} {θ : ℝ→ℝ} {F : Plane→Plane} (hs : 0<s) (h1 : s<1)
    (h0 : θ 0=0)
    (hF : ∀ v ∈ Icc (-(π/2)) (π/2), ∀ r ∈ Icc (-(cos v)) (cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (θ v/s^2) ∧
        D (normal (θ v)) = (1/s) • normal (θ v/s^2))
    {v : ℝ} (hv : v∈Ioo 0 (π/2)) (bound : |θ v|≤v) : |θ v|<v := by
  apply lt_of_le_of_ne bound
  intro eq
  have vc := Real.cos_pos_of_mem_Ioo (show v∈Ioo (-(π/2)) (π/2) from ⟨by linarith [hv.1,pi_pos],hv.2⟩)
  have basis : tangent 0=axisX ∧ normal 0=axisY := by simp [tangent,normal]
  have impossible {r r₀ : ℝ} (hr : r∈Icc (-cos v) (cos v)) (hr₀ : r₀∈Icc (-1:ℝ) 1)
      (collide : chord θ v r=chord θ 0 r₀) : sin (θ v)=0 := by
    obtain ⟨D,hD,ht,_⟩ := hF v ⟨by linarith [hv.1,pi_pos],hv.2.le⟩ r hr
    obtain ⟨E,hE,hx,hy⟩ := hF 0 ⟨by linarith [pi_pos],by linarith [pi_pos]⟩ r₀ (by simpa using hr₀)
    rw [collide] at hD
    have same := hD.unique hE
    rw [same] at ht
    simp only [h0,zero_div,basis.1,basis.2] at hx hy
    exact unique_contracting_line hs h1 hx hy ht
  have sv := sin_pos_of_pos_of_lt_pi hv.1 (by linarith [hv.2,pi_pos])
  rcases le_total 0 (θ v) with e|e
  · rw [abs_of_nonneg e] at eq
    have coll : chord θ v (-cos v)=chord θ 0 (-1) := by
      ext i
      fin_cases i <;> simp [chord,tangent,normal,axisX,axisY,eq,h0] <;> nlinarith [cos_sq_add_sin_sq v]
    have bad := impossible (show -cos v ∈ Icc (-cos v) (cos v) from ⟨le_rfl,by linarith⟩)
      (show (-1:ℝ)∈Icc (-1) 1 from ⟨le_rfl,by norm_num⟩) coll
    rw [eq] at bad
    linarith
  · rw [abs_of_nonpos e] at eq
    have ev : θ v = -v := by linarith
    have coll : chord θ v (cos v)=chord θ 0 1 := by
      ext i
      fin_cases i <;> simp [chord,tangent,normal,axisX,axisY,ev,h0] <;> nlinarith [cos_sq_add_sin_sq v]
    have bad := impossible (show cos v ∈ Icc (-cos v) (cos v) from ⟨by linarith,le_rfl⟩)
      (show (1:ℝ)∈Icc (-1) 1 from ⟨by norm_num,le_rfl⟩) coll
    rw [ev,sin_neg] at bad
    linarith

theorem no_contained_chord_at_height
    {s : ℝ} {θ q : ℝ → ℝ} {F : Plane → Plane}
    (hs : 0<s) (h1 : s < 1) (threshold : 1 ≤ PolarCutoff.height s)
    (h0 : θ 0 = 0)
    (hθ : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (θ v/s^2) ∧
        D (normal (θ v)) = (1/s) • normal (θ v/s^2)) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have barrier : OneSideBarrier := @OMA.ChordBarrier.one_side_barrier
  intro hmap
  let I := Icc (-(Real.pi/2)) (Real.pi/2)
  let m : ℝ → ℝ := fun v => height (F (chord θ v 0))
  have hcos (v : ℝ) (hv : v ∈ I) : 0 ≤ Real.cos v :=
    Real.cos_nonneg_of_mem_Icc hv
  have hmd (v : ℝ) (hv : v ∈ I) : HasDerivAt m (midpointSlope s v (θ v) (q v)) v := by
    obtain ⟨D, hD, ht, hn⟩ := hF v hv 0 ⟨by linarith [hcos v hv], hcos v hv⟩
    have hh := height.hasFDerivAt.comp_hasDerivAt v
      (hD.comp_hasDerivAt v (hasDerivAt_midpoint (hθ v hv)))
    apply hh.congr_deriv
    rw [D.map_add, D.map_smul, D.map_smul, hn, ht]
    simp [midpointSlope, smul_eq_mul]
    ring
  obtain ⟨w,hw,atw,_⟩ := PolarCutoff.height_attained s
  let t := s^2*w
  have eqw : t/s^2=w := by dsimp [t]; field_simp
  have ts : t∈Icc 0 (Real.pi/2) := by
    refine ⟨mul_nonneg (sq_nonneg _) hw.1,?_⟩
    have sm : s^2≤1 := by nlinarith [mul_pos (sub_pos.mpr h1) (by linarith : 0<s+1)]
    exact (mul_le_of_le_one_left hw.1 sm).trans hw.2
  have strictTurn : ∀ x∈Ioo 0 (Real.pi/2), |θ x|<x := by
    intro x h
    apply strict_turning hs h1 h0 hF h
    have b := angle_bound_of_slope h0 hθ hq x ⟨by linarith [h.1,Real.pi_pos],h.2.le⟩
    simpa [abs_of_pos h.1] using b
  apply no_contained_vertical_at_test barrier hs h1 ts (by rw [eqw]; linarith [hw.2,Real.pi_pos])
      (by rw [eqw]; simpa [atw,PolarCutoff.sample,t] using threshold) (fun _ => strictTurn)
      (fun v hv => (hθ v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hmd v hv).continuousAt.continuousWithinAt)
      (angle_bound_of_slope h0 hθ hq)
      (fun v hv => hθ v ⟨hv.1.le, hv.2.le⟩)
      (fun v hv => hmd v ⟨hv.1.le, hv.2.le⟩)
  intro v hv
  have hc := hcos v hv
  let f : ℝ → ℝ := fun r => height (F (chord θ v r))
  have hd (r : ℝ) (hr : r ∈ Icc (-(Real.cos v)) (Real.cos v)) :
      HasDerivAt f (s * Real.sin (θ v/s^2)) r := by
    obtain ⟨D, hD, ht, _⟩ := hF v hv r hr
    have hh := height.hasFDerivAt.comp_hasDerivAt r (hD.comp_hasDerivAt r (hasDerivAt_chord v r))
    apply hh.congr_deriv
    rw [ht]
    simp [smul_eq_mul]
  have hbound (r : ℝ) (hr : r ∈ Icc (-(Real.cos v)) (Real.cos v)) :
      |m v + r * (s * Real.sin (θ v/s^2))| ≤ 1 := by
    have he := vertical_affine hc hr hd
    have hnorm := hmap (chord_mem_disk (θ := θ) (abs_le.mpr hr))
    have hle : ‖F (chord θ v r)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hnorm
    have hheight : |f r| ≤ 1 := by
      exact (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (F (chord θ v r)) (1 : Fin 2)).trans hle
    rwa [he] at hheight
  constructor
  · have h := hbound (Real.cos v) ⟨by linarith, le_rfl⟩
    convert h using 3
    ring
  · have h := hbound (-Real.cos v) ⟨le_rfl, by linarith⟩
    convert h using 3
    ring



/-- A map that scales the chord tangent and oriented normal by s and 1/s,
with turned angle θ/s², fails to map the whole disk into itself in the upper
range. It suffices to know the differential along the parameterized chords. -/
theorem no_contained_chord_map
    {s : ℝ} {θ q : ℝ → ℝ} {F : Plane → Plane}
    (hlo : 56068/100000 ≤ s) (h1 : s < 1)
    (h0 : θ 0 = 0)
    (hθ : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (θ v/s^2) ∧
        D (normal (θ v)) = (1/s) • normal (θ v/s^2)) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have hs : 0 < s := by linarith
  obtain ⟨t,ht,hk,h⟩ := strict_sample_height hlo h1
  have hh := h.trans_le (PolarCutoff.first_halfwave hs ht.1 ht.2 hk)
  exact no_contained_chord_at_height hs h1 hh.le h0 hθ hq hF

end OMA.ChordBridge



namespace OMA.ChordBridge

private theorem hasDerivAt_tangent {φ : ℝ → ℝ} {x p : ℝ} (hφ : HasDerivAt φ p x) :
    HasDerivAt (fun x => tangent (φ x)) (p • normal (φ x)) x := by
  have ht := (hφ.cos.smul_const axisX).add (hφ.sin.smul_const axisY)
  apply ht.congr_deriv
  simp [normal, smul_add, smul_smul]
  module

private theorem frame_coeffs {φ a b c d : ℝ}
    (h : a • tangent φ + b • normal φ = c • tangent φ + d • normal φ) :
    a = c ∧ b = d := by
  have hx := congrArg (fun z : Plane => z 0) h
  have hy := congrArg (fun z : Plane => z 1) h
  change a*(Real.cos φ*1 + Real.sin φ*0) + b*(-Real.sin φ*1 + Real.cos φ*0) =
    c*(Real.cos φ*1 + Real.sin φ*0) + d*(-Real.sin φ*1 + Real.cos φ*0) at hx
  change a*(Real.cos φ*0 + Real.sin φ*1) + b*(-Real.sin φ*0 + Real.cos φ*1) =
    c*(Real.cos φ*0 + Real.sin φ*1) + d*(-Real.sin φ*0 + Real.cos φ*1) at hy
  have hs := Real.cos_sq_add_sin_sq φ
  constructor
  · linear_combination Real.cos φ*hx + Real.sin φ*hy + (c-a)*hs
  · linear_combination -Real.sin φ*hx + Real.cos φ*hy + (d-b)*hs

private theorem mixed_derivatives {G : ℝ × ℝ → Plane} {v r : ℝ} {U V : Plane}
    (hG : ContDiffAt ℝ 2 G (v,r))
    (hU : HasDerivAt (fun u => fderiv ℝ G (u,r) (0,1)) U v)
    (hV : HasDerivAt (fun x => fderiv ℝ G (v,x) (1,0)) V r) : U = V := by
  let D := fderiv ℝ (fderiv ℝ G) (v,r)
  have hD : HasFDerivAt (fderiv ℝ G) D (v,r) :=
    (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.hasFDerivAt
  have hu := ((ContinuousLinearMap.apply ℝ Plane (0,1)).hasFDerivAt.comp (v,r) hD)
    |>.comp_hasDerivAt v ((hasDerivAt_id v).prodMk (hasDerivAt_const v r))
  have hv := ((ContinuousLinearMap.apply ℝ Plane (1,0)).hasFDerivAt.comp (v,r) hD)
    |>.comp_hasDerivAt r ((hasDerivAt_const r v).prodMk (hasDerivAt_id r))
  change HasDerivAt (fun u => fderiv ℝ G (u,r) (0,1)) (D (1,0) (0,1)) v at hu
  change HasDerivAt (fun x => fderiv ℝ G (v,x) (1,0)) (D (0,1) (1,0)) r at hv
  calc
    U = D (1,0) (0,1) := hU.unique hu
    _ = D (0,1) (1,0) := (hG.isSymmSndFDerivAt (by simp)).eq (1,0) (0,1)
    _ = V := hv.unique hV

/-- At a regular point of the chord chart, symmetry of the second differential
forces the output angle to be independent of the chord coordinate and to turn
at the input angle speed divided by s² in the transverse coordinate. -/
theorem output_angle_partials {G : ℝ × ℝ → Plane} {φ : ℝ × ℝ → ℝ}
    {s v r q pV pR : ℝ} (hs : 0 < s) (hreg : Real.cos v + r*q ≠ 0)
    (hG : ContDiffAt ℝ 2 G (v,r))
    (hφv : HasDerivAt (fun u => φ (u,r)) pV v)
    (hφr : HasDerivAt (fun x => φ (v,x)) pR r)
    (hr : (fun u => fderiv ℝ G (u,r) (0,1)) =ᶠ[nhds v]
      (fun u => s • tangent (φ (u,r))))
    (hv : (fun x => fderiv ℝ G (v,x) (1,0)) =ᶠ[nhds r]
      (fun x => (-s*Real.sin v*q) • tangent (φ (v,x)) +
        ((Real.cos v+x*q)/s) • normal (φ (v,x)))) :
    pR = 0 ∧ pV = q / s^2 := by
  let A := -s*Real.sin v*q
  let B := (Real.cos v+r*q)/s
  let φ₀ := φ (v,r)
  have hu := (hasDerivAt_const v s).smul (hasDerivAt_tangent hφv)
  change HasDerivAt (fun u => s • tangent (φ (u,r))) _ v at hu
  have hu' : HasDerivAt (fun u => s • tangent (φ (u,r))) ((s*pV) • normal φ₀) v :=
    hu.congr_deriv (by simp [φ₀, smul_smul])
  have hBc : HasDerivAt (fun x => (Real.cos v+x*q)/s) (q/s) r := by
    simpa only [one_mul, zero_add, id_eq] using
      ((hasDerivAt_const r (Real.cos v)).fun_add ((hasDerivAt_id r).mul_const q)).div_const s
  have he := ((hasDerivAt_const r A).smul (hasDerivAt_tangent hφr)).add
    (hBc.smul (hasDerivAt_normal hφr))
  change HasDerivAt (fun x => A • tangent (φ (v,x)) +
    ((Real.cos v+x*q)/s) • normal (φ (v,x))) _ r at he
  have he' : HasDerivAt (fun x => A • tangent (φ (v,x)) +
      ((Real.cos v+x*q)/s) • normal (φ (v,x)))
      ((-B*pR) • tangent φ₀ + (A*pR+q/s) • normal φ₀) r := by
    apply he.congr_deriv
    change A • pR • normal φ₀ + 0 • tangent φ₀ +
      (B • (-pR) • tangent φ₀ + (q/s) • normal φ₀) = _
    module
  have heq := mixed_derivatives hG (hu'.congr_of_eventuallyEq hr)
    (he'.congr_of_eventuallyEq hv)
  have hframe := frame_coeffs (φ := φ₀) (a := 0) (b := s*pV) (c := -B*pR)
    (d := A*pR+q/s) (by simpa using heq)
  have hB : B ≠ 0 := div_ne_zero hreg hs.ne'
  have hR : pR = 0 := (mul_eq_zero.mp hframe.1.symm).resolve_left (neg_ne_zero.mpr hB)
  refine ⟨hR, ?_⟩
  have hV : s*pV = q/s := by simpa [hR] using hframe.2
  calc
    pV = (s*pV)/s := by field_simp
    _ = (q/s)/s := by rw [hV]
    _ = q/s^2 := by rw [div_div, pow_two]

end OMA.ChordBridge



namespace OMA.ChordBridge

private theorem hasDerivAt_chord_index {θ : ℝ → ℝ} {v r q : ℝ}
    (hθ : HasDerivAt θ q v) :
    HasDerivAt (fun u => chord θ u r)
      (((-Real.sin v)*q) • tangent (θ v) +
        (Real.cos v+r*q) • normal (θ v)) v := by
  have hn := (Real.hasDerivAt_sin v).smul (hasDerivAt_normal hθ)
  have ht := (hasDerivAt_const v r).smul (hasDerivAt_tangent hθ)
  have hh := hn.add ht
  change HasDerivAt (fun u => chord θ u r) _ v at hh
  apply hh.congr_deriv
  module

private theorem transport_closed
    {φ : ℝ × ℝ → ℝ} {θ q : ℝ → ℝ} {s : ℝ}
    (hφ : ContDiff ℝ 1 φ) (hθ : ContDiff ℝ 2 θ)
    (hφ₀ : φ (0,0) = 0) (hθ₀ : θ 0 = 0)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hpartials : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      deriv (fun x => φ (v,x)) r = 0 ∧ deriv (fun u => φ (u,r)) v = q v/s^2) :
    ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      φ (v,r) = θ v/s^2 := by
  let a := -(Real.pi/2)
  let b := Real.pi/2
  have h0 : (0 : ℝ) ∈ Ioo a b := ⟨by dsimp [a]; linarith [Real.pi_pos], by dsimp [b]; positivity⟩
  have hvcont : Continuous (fun v : ℝ => φ (v,0)) := by fun_prop
  have hvdiff : Differentiable ℝ (fun v : ℝ => φ (v,0)) := by fun_prop
  have hcont : Continuous (fun v : ℝ => θ v/s^2) := by fun_prop
  have hdiff : Differentiable ℝ (fun v : ℝ => θ v/s^2) := by
    exact (hθ.differentiable (by norm_num)).div_const _
  have hcenter : EqOn (fun v : ℝ => φ (v,0)) (fun v : ℝ => θ v/s^2) (Ioo a b) := by
    refine isOpen_Ioo.eqOn_of_deriv_eq (convex_Ioo a b).isPreconnected
      hvdiff.differentiableOn hdiff.differentiableOn ?_ h0 ?_
    · intro v hv
      have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo hv
      rw [(hpartials v hv 0 (by simpa using hc)).2]
      exact ((hd v ⟨hv.1.le, hv.2.le⟩).div_const (s^2)).deriv.symm
    · simp [hφ₀, hθ₀]
  have hcenter' := hcenter.closure hvcont hcont
  rw [closure_Ioo (by linarith [h0.1, h0.2])] at hcenter'
  intro v hv r hr
  suffices hh : φ (v,r) = φ (v,0) by exact hh.trans (hcenter' hv)
  by_cases hvi : v ∈ Ioo a b
  · have hc : 0 < Real.cos v := Real.cos_pos_of_mem_Ioo hvi
    have hrd : Differentiable ℝ (fun x : ℝ => φ (v,x)) := by fun_prop
    have hrc : Continuous (fun x : ℝ => φ (v,x)) := by fun_prop
    have he : EqOn (fun x : ℝ => φ (v,x)) (fun _ => φ (v,0))
        (Ioo (-(Real.cos v)) (Real.cos v)) := by
      intro x hx
      apply isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
        hrd.differentiableOn _ hx ⟨by linarith, hc⟩
      intro y hy
      exact (hpartials v hvi y (abs_lt.mpr hy)).1
    have hcl := he.closure hrc continuous_const
    rw [closure_Ioo (by linarith)] at hcl
    exact hcl hr
  · have hends : v = a ∨ v = b := by
      by_contra! hh
      exact hvi ⟨lt_of_le_of_ne hv.1 hh.1.symm, lt_of_le_of_ne hv.2 hh.2⟩
    have hcos : Real.cos v = 0 := by
      rcases hends with h | h <;> simp [h, a, b]
    have hr0 : r = 0 := by have h := abs_le.mpr hr; rw [hcos] at h; simpa using h
    rw [hr0]

/-- A normalized smooth oriented chord chart determines the image frame
from its source angle. The argument uses the derivatives in the interior and
continuous extension to the boundary endpoints. -/
theorem angle_transport {F : Plane → Plane} {θ q : ℝ → ℝ} {φ : ℝ × ℝ → ℝ}
    {s : ℝ} (hs : 0 < s) (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      (fderiv ℝ F (chord θ v r)) (tangent (θ v)) = s • tangent (φ (v,r)) ∧
      (fderiv ℝ F (chord θ v r)) (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      φ (v,r) = θ v/s^2 := by
  apply transport_closed hφ hθ hφ₀ hθ₀ hd
  let J := Ioo (-(Real.pi/2)) (Real.pi/2)
  let C : Set (ℝ × ℝ) := {z | z.1 ∈ J ∧ |z.2| < Real.cos z.1}
  let γ : ℝ × ℝ → Plane := fun z => chord θ z.1 z.2
  let G : ℝ × ℝ → Plane := F ∘ γ
  have hC : IsOpen C := by
    exact (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt continuous_snd.abs (Real.continuous_cos.comp continuous_fst))
  have hγ : ContDiff ℝ 2 γ := by
    dsimp [γ, chord, normal, tangent]
    fun_prop
  have hG (v r : ℝ) (hp : (v,r) ∈ C) : ContDiffAt ℝ 2 G (v,r) :=
    (hF₂ v hp.1 r hp.2).comp (v,r) hγ.contDiffAt
  have derivative (v r : ℝ) (hp : (v,r) ∈ C) :
      (fderiv ℝ G (v,r) (0,1) = s • tangent (φ (v,r))) ∧
      (fderiv ℝ G (v,r) (1,0) = (-s*Real.sin v*q v) • tangent (φ (v,r)) +
        ((Real.cos v+r*q v)/s) • normal (φ (v,r))) := by
    let D := fderiv ℝ F (chord θ v r)
    have hdf : HasFDerivAt F D (chord θ v r) :=
      ((hF₂ v hp.1 r hp.2).differentiableAt (by norm_num)).hasFDerivAt
    have hdg := ((hG v r hp).differentiableAt (by norm_num)).hasFDerivAt
    have hcr := hdg.comp_hasDerivAt r ((hasDerivAt_const r v).prodMk (hasDerivAt_id r))
    have hcv := hdg.comp_hasDerivAt v ((hasDerivAt_id v).prodMk (hasDerivAt_const v r))
    have htr := hdf.comp_hasDerivAt r (hasDerivAt_chord v r (θ := θ))
    have htv := hdf.comp_hasDerivAt v
      (hasDerivAt_chord_index (hd v ⟨hp.1.1.le, hp.1.2.le⟩) (r := r))
    have hD := hF v hp.1 r hp.2
    constructor
    · exact (hcr.unique htr).trans hD.1
    · rw [hcv.unique htv]
      change D (_ + _) = _
      rw [D.map_add, D.map_smul, D.map_smul, hD.1, hD.2, smul_smul, smul_smul]
      congr 2 <;> ring
  intro v hv r hr
  have hp : (v,r) ∈ C := ⟨hv, hr⟩
  have hrC : IsOpen ((fun u : ℝ => (u,r)) ⁻¹' C) := hC.preimage (by fun_prop)
  have hvC : IsOpen ((fun x : ℝ => (v,x)) ⁻¹' C) := hC.preimage (by fun_prop)
  have hR : (fun u => fderiv ℝ G (u,r) (0,1)) =ᶠ[nhds v]
      (fun u => s • tangent (φ (u,r))) := by
    filter_upwards [hrC.mem_nhds hp] with u hu using (derivative u r hu).1
  have hV : (fun x => fderiv ℝ G (v,x) (1,0)) =ᶠ[nhds r]
      (fun x => (-s*Real.sin v*q v) • tangent (φ (v,x)) +
        ((Real.cos v+x*q v)/s) • normal (φ (v,x))) := by
    filter_upwards [hvC.mem_nhds hp] with x hx using (derivative v x hx).2
  have hφd := hφ.differentiable (by norm_num)
  have hpr : DifferentiableAt ℝ (fun x : ℝ => φ (v,x)) r :=
    hφd.differentiableAt.comp r
      (((hasDerivAt_const r v).prodMk (hasDerivAt_id r)).differentiableAt)
  have hpv : DifferentiableAt ℝ (fun u : ℝ => φ (u,r)) v :=
    hφd.differentiableAt.comp v
      (((hasDerivAt_id v).prodMk (hasDerivAt_const v r)).differentiableAt)
  have hreg : Real.cos v + r*q v ≠ 0 := by
    have habs : |r*q v| < Real.cos v := by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg r)
        (hq v ⟨hv.1.le, hv.2.le⟩)) hr
    linarith [(abs_lt.mp habs).1]
  exact output_angle_partials hs hreg (hG v r hp) hpv.hasDerivAt hpr.hasDerivAt hR hV

theorem no_contained_smooth_at_height
    {s : ℝ} {θ q : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {F : Plane → Plane}
    (hs : 0<s) (h1 : s < 1) (threshold : 1 ≤ PolarCutoff.height s)
    (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have hφeq := angle_transport hs hθ₀ hφ₀ hθ hφ hd hq hF₂ (F := F)
    (fun v hv r hr => by
      obtain ⟨D, hD, ht, hn⟩ := hF v ⟨hv.1.le, hv.2.le⟩ r (abs_le.mp hr.le)
      simpa only [hD.fderiv] using (show D (tangent (θ v)) = _ ∧ D (normal (θ v)) = _ from ⟨ht, hn⟩))
  apply no_contained_chord_at_height hs h1 threshold hθ₀ hd hq
  intro v hv r hr
  obtain ⟨D, hD, ht, hn⟩ := hF v hv r hr
  rw [hφeq v hv r hr] at ht hn
  exact ⟨D, hD, ht, hn⟩



/-- With a smooth choice of the normalized oriented output angle, the
Jacobian's singular-vector frame along the straight chords is sufficient.
The transport law is derived from the symmetry of the second derivative. -/
theorem no_contained_smooth_chord_map
    {s : ℝ} {θ q : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {F : Plane → Plane}
    (hlo : 56068/100000 ≤ s) (h1 : s < 1)
    (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hd : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), HasDerivAt θ (q v) v)
    (hq : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), |q v| ≤ 1)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have hs : 0 < s := by linarith
  obtain ⟨t,ht,hk,h⟩ := strict_sample_height hlo h1
  have hh := h.trans_le (PolarCutoff.first_halfwave hs ht.1 ht.2 hk)
  exact no_contained_smooth_at_height hs h1 hh.le hθ₀ hφ₀ hθ hφ hd hq hF₂ hF

end OMA.ChordBridge


namespace OMA.ChordBridge
open Set

theorem no_contained_regular_at_height {s : ℝ} {θ : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {F : Plane → Plane}
    (hs : 0<s) (h1 : s < 1) (threshold : 1 ≤ PolarCutoff.height s)
    (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hreg : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ t ∈ Ioo (-1:ℝ) 1,
      Real.cos v ^ 2 * (1+t*deriv θ v) ≠ 0)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  apply no_contained_smooth_at_height hs h1 threshold hθ₀ hφ₀ hθ hφ (q := deriv θ)
    (fun v _ => (hθ.differentiable (by norm_num) v).hasDerivAt) _ hF₂ hF
  have hcont : Continuous (fun v => |deriv θ v|) := (hθ.continuous_deriv (by norm_num)).abs
  have hsub : Ioo (-(Real.pi/2)) (Real.pi/2) ⊆ {v | |deriv θ v| ≤ 1} := by
    intro v hv
    apply OMA.ChordRegularity.slope_of_regular
    intro t ht hz
    exact hreg v hv t ht (by rw [hz,mul_zero])
  have cl := closure_minimal hsub (isClosed_le hcont continuous_const)
  rw [closure_Ioo (by linarith [Real.pi_pos])] at cl
  exact fun _ hv => cl hv

/-- The open chord Jacobian is sufficient. Continuous differentiability of the
source angle extends its turning-rate estimate to the two collapsed endpoint chords. -/
theorem no_contained_regular_map {s : ℝ} {θ : ℝ → ℝ} {φ : ℝ × ℝ → ℝ} {F : Plane → Plane}
    (hlo : 56068/100000 ≤ s) (h1 : s < 1)
    (hθ₀ : θ 0 = 0) (hφ₀ : φ (0,0) = 0)
    (hθ : ContDiff ℝ 2 θ) (hφ : ContDiff ℝ 1 φ)
    (hreg : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ t ∈ Ioo (-1:ℝ) 1,
      Real.cos v ^ 2 * (1+t*deriv θ v) ≠ 0)
    (hF₂ : ∀ v ∈ Ioo (-(Real.pi/2)) (Real.pi/2), ∀ r, |r| < Real.cos v →
      ContDiffAt ℝ 2 F (chord θ v r))
    (hF : ∀ v ∈ Icc (-(Real.pi/2)) (Real.pi/2), ∀ r ∈ Icc (-(Real.cos v)) (Real.cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) :
    ¬ MapsTo F (Metric.closedBall (0 : Plane) 1) (Metric.closedBall (0 : Plane) 1) := by
  have hs : 0 < s := by linarith
  obtain ⟨t,ht,hk,h⟩ := strict_sample_height hlo h1
  have hh := h.trans_le (PolarCutoff.first_halfwave hs ht.1 ht.2 hk)
  exact no_contained_regular_at_height hs h1 hh.le hθ₀ hφ₀ hθ hφ hreg hF₂ hF

end OMA.ChordBridge

namespace OMA.DiskObstruction

open S_mse_3531282 DiskConstruction
open Set

/-- The angular expansion increases the sine ratio as the input angle gets smaller. -/
private theorem sine_ratio_strict {k t₀ t₁ : ℝ} (hk : 1 < k)
    (ht₀ : 0 < t₀) (ht : t₀ < t₁) (ht₁ : t₁ < Real.pi) (hk₁ : k * t₁ ≤ Real.pi) :
    Real.sin (k * t₁) / Real.sin t₁ < Real.sin (k * t₀) / Real.sin t₀ := by
  let B := fun z : ℝ => Real.cos z * Real.sin (k*z) - k * Real.sin z * Real.cos (k*z)
  have hBder (z : ℝ) : deriv B z = (k^2-1) * Real.sin z * Real.sin (k*z) := by
    dsimp [B]
    simp (disch := fun_prop)
    ring
  have hBmono : StrictMonoOn B (Icc 0 t₁) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (by dsimp [B]; fun_prop)
    intro z hz
    rw [interior_Icc] at hz
    rw [hBder]
    have hk₀ : 0 < k := by linarith
    exact mul_pos (mul_pos (by nlinarith) (Real.sin_pos_of_pos_of_lt_pi hz.1 (hz.2.trans ht₁)))
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hk₀ hz.1)
        ((mul_lt_mul_of_pos_left hz.2 hk₀).trans_le hk₁))
  have hBpos {z : ℝ} (hz : 0 < z) (hzt : z ≤ t₁) : 0 < B z := by
    simpa [B] using hBmono (a := 0) ⟨le_rfl, hz.le.trans hzt⟩ ⟨hz.le, hzt⟩ hz
  let G := fun z : ℝ => Real.sin (k * z) / Real.sin z
  have hContinuous : ContinuousOn G (Icc t₀ t₁) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro z hz
    exact (Real.sin_pos_of_pos_of_lt_pi (ht₀.trans_le hz.1) (hz.2.trans_lt ht₁)).ne'
  have hAnti : StrictAntiOn G (Icc t₀ t₁) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hContinuous
    intro z hz
    rw [interior_Icc] at hz
    have hzp : 0 < z := ht₀.trans hz.1
    have hsin := Real.sin_pos_of_pos_of_lt_pi hzp (hz.2.trans ht₁)
    have hGder : deriv G z = - (B z) / (Real.sin z)^2 := by
      dsimp [G, B]
      rw [deriv_fun_div (by fun_prop) (by fun_prop) hsin.ne']
      simp (disch := fun_prop)
      ring
    rw [hGder]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (hBpos hzp hz.2.le)) (sq_pos_of_pos hsin)
  exact hAnti ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht

private noncomputable def point (t : ℝ) : R2 :=
  WithLp.toLp 2 ![Real.cos (2*t), Real.sin (2*t)]

@[simp] private theorem point_zero (t : ℝ) : point t 0 = Real.cos (2*t) := rfl
@[simp] private theorem point_one (t : ℝ) : point t 1 = Real.sin (2*t) := rfl

private theorem point_in_disk (t : ℝ) : point t ∈ closedDisk := by
  change dist (point t) 0 ≤ 1
  rw [dist_zero_right]
  have h := EuclideanSpace.real_norm_sq_eq (point t)
  rw [Fin.sum_univ_two, point_zero, point_one, Real.cos_sq_add_sin_sq] at h
  nlinarith [norm_nonneg (point t)]

private theorem arctan_sin_radius (w y : ℝ) (hw : 0 < w) :
    Real.sqrt (w^2 + y^2) * Real.sin (Real.arctan (y/w)) = y := by
  have he : 1 + (y/w)^2 = (w^2+y^2)/w^2 := by
    field_simp [hw.ne']
  have hR : 0 < Real.sqrt (w^2+y^2) :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (sq_pos_of_pos hw) (sq_nonneg _))
  rw [Real.sin_arctan, he, Real.sqrt_div (by positivity), Real.sqrt_sq hw.le]
  field_simp [hR.ne', hw.ne']

private theorem vertical_reflection (a s t : ℝ) :
    diskMap a 0 s (point (-t)) 1 = -diskMap a 0 s (point t) 1 := by
  have e : 2 * -t = -(2*t) := by ring
  simp [diskMap_one, radius, angle, e, Real.arctan_neg, neg_div]

/-- One symmetric pair on the source circle rules out every translation of the image. -/
private theorem height_of_angle {a s t : ℝ} (ha : 1 < a) (hs : 0 < s) (hs₁ : s < 1)
    (ht : 0 < t) (htπ : t < Real.pi / 2) (hkt : t / s^2 ≤ Real.pi)
    (height : 1 ≤ 2*s*Real.cos t*Real.sin (t/s^2)) :
    1 < diskMap a 0 s (point t) 1 := by
  let y := Real.sin (2*t)
  let w := a + Real.cos (2*t)
  let w₀ := 1 + Real.cos (2*t)
  let k := (s^2)⁻¹
  let τ := Real.arctan (y/w)
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htπ⟩
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht (by linarith [Real.pi_pos])
  have hy : 0 < y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hw₀ : 0 < w₀ := by
    dsimp [w₀]
    rw [Real.cos_two_mul]
    nlinarith [sq_pos_of_pos hcos]
  have hwlt : w₀ < w := by dsimp [w₀,w]; linarith
  have hw : 0 < w := hw₀.trans hwlt
  have hratio : y/w₀ = Real.tan t := by
    dsimp [y,w₀]
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul]
    field_simp [hcos.ne', show 1 + (2 * Real.cos t^2 - 1) ≠ 0 by linarith [sq_pos_of_pos hcos]]
    ring
  have hτp : 0 < τ := Real.arctan_pos.2 (div_pos hy hw)
  have hτ : τ < t := by
    rw [← Real.arctan_tan (by linarith [Real.pi_pos]) htπ, ← hratio]
    exact Real.arctan_strictMono (div_lt_div_of_pos_left hy hw₀ hwlt)
  have hk : 1 < k := one_lt_inv₀ (by positivity) |>.2 (by nlinarith)
  have hkt' : k*t ≤ Real.pi := by simpa [k, div_eq_mul_inv, mul_comm] using hkt
  have hτsin : 0 < Real.sin τ := Real.sin_pos_of_pos_of_lt_pi hτp (by linarith)
  have hcomp := sine_ratio_strict hk hτp hτ (by linarith [Real.pi_pos]) hkt'
  have hhigh : 1 < diskMap a 0 s (point t) 1 := by
    refine height.trans_lt ?_
    rw [diskMap_one]
    change 2*s*Real.cos t*Real.sin (t/s^2) <
      s * Real.sqrt (w^2+y^2) * Real.sin (τ/s^2)
    calc
      _ = s * y * (Real.sin (k*t) / Real.sin t) := by
        dsimp [k,y]
        rw [Real.sin_two_mul, show t / s^2 = (s^2)⁻¹ * t by ring]
        field_simp [hsin.ne']
      _ < s * y * (Real.sin (k*τ) / Real.sin τ) :=
        mul_lt_mul_of_pos_left hcomp (mul_pos hs hy)
      _ = s * (Real.sqrt (w^2+y^2) * Real.sin τ) * (Real.sin (k * τ) / Real.sin τ) :=
        congrArg (fun r => s * r * (Real.sin (k*τ) / Real.sin τ))
          (arctan_sin_radius w y hw).symm
      _ = _ := by
        rw [show k * τ = τ/s^2 by dsimp [k]; ring]
        field_simp [hτsin.ne']
  exact hhigh

private theorem high_pair {a s : ℝ} (ha : 1 < a)
    (hs₀ : 56068/100000 ≤ s) (hs₁ : s < 1) : ∃ t, 1 < diskMap a 0 s (point t) 1 := by
  obtain ⟨t,ht,hk,height⟩ := ChordBridge.strict_sample_height hs₀ hs₁
  have low : 0 < t := by
    rcases ht.1.eq_or_lt with e|e
    · subst t; norm_num at height
    · exact e
  have high : t < Real.pi/2 := by
    rcases ht.2.eq_or_lt with e|e
    · rw [e,Real.cos_pi_div_two] at height; norm_num at height
    · exact e
  exact ⟨t, height_of_angle ha (by linarith) hs₁ low high hk height.le⟩

private noncomputable def rotateImage (u : ℝ) (x : R2) : R2 :=
  WithLp.toLp 2 ![Real.cos u*x 0 - Real.sin u*x 1, Real.sin u*x 0 + Real.cos u*x 1]

private theorem rotate_norm (u : ℝ) (x : R2) : ‖rotateImage u x‖ = ‖x‖ := by
  have he : ‖rotateImage u x‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      Fin.sum_univ_two]
    change (_ - _)^2 + (_ + _)^2 = _
    dsimp [rotateImage]
    linear_combination ((x 0)^2+(x 1)^2) * (Real.cos_sq_add_sin_sq u)
  nlinarith [norm_nonneg (rotateImage u x),norm_nonneg x]

private theorem rotate_dist (u : ℝ) (x y : R2) :
    dist (rotateImage u x) (rotateImage u y) = dist x y := by
  have h : rotateImage u x - rotateImage u y = rotateImage u (x-y) := by
    ext i
    fin_cases i <;> simp [rotateImage] <;> ring
  simpa only [dist_eq_norm,h] using rotate_norm u (x-y)

private theorem diameter {x y : R2} (hx : x ∈ closedDisk) (hy : y ∈ closedDisk) :
    dist x y ≤ 2 := by
  change dist x 0 ≤ 1 at hx
  change dist y 0 ≤ 1 at hy
  linarith [dist_triangle x 0 y,dist_comm y 0]

private theorem reflected_radius (a t : ℝ) : radius a (point (-t)) = radius a (point t) := by
  simp [radius,show 2*(-t) = -(2*t) by ring]

/-- Arbitrary rotations depending on the polar radius preserve the distance of every
symmetric boundary pair. This includes logarithmic spirals with curved principal directions. -/
theorem no_translated_radial_twist {a s : ℝ} (ha : 1 < a)
    (hs₀ : 56068/100000 ≤ s) (hs₁ : s < 1) (ψ : ℝ → ℝ) (d : R2) :
    ¬ MapsTo (fun x => rotateImage (ψ (radius a x)) (diskMap a 0 s x) + d) closedDisk closedDisk := by
  intro h
  obtain ⟨t,ht⟩ := high_pair ha hs₀ hs₁
  have hd := diameter (h (point_in_disk t)) (h (point_in_disk (-t)))
  change dist (rotateImage (ψ (radius a (point t))) (diskMap a 0 s (point t)) + d)
    (rotateImage (ψ (radius a (point (-t)))) (diskMap a 0 s (point (-t))) + d) ≤ 2 at hd
  rw [dist_add_right,reflected_radius,rotate_dist, dist_eq_norm] at hd
  have hc := PiLp.norm_apply_le (diskMap a 0 s (point t) - diskMap a 0 s (point (-t))) (1 : Fin 2)
  change ‖diskMap a 0 s (point t) 1 - diskMap a 0 s (point (-t)) 1‖ ≤ _ at hc
  rw [Real.norm_eq_abs, vertical_reflection] at hc
  linarith [(abs_le.mp (hc.trans hd)).2]

theorem no_translated_polar_disk {a s : ℝ} (ha : 1 < a)
    (hs₀ : 56068/100000 ≤ s) (hs₁ : s < 1) (d : R2) :
    ¬ MapsTo (fun x => diskMap a 0 s x + d) closedDisk closedDisk := by
  have rot (x : R2) : rotateImage 0 x = x := by ext i; fin_cases i <;> simp [rotateImage]
  simpa only [rot] using no_translated_radial_twist ha hs₀ hs₁ (fun _ => 0) d

private theorem polar_norm {s : ℝ} (hs : 0 ≤ s) (a : ℝ) (x : R2) :
    ‖diskMap a 0 s x‖ = s*radius a x := by
  have hsq := EuclideanSpace.real_norm_sq_eq (diskMap a 0 s x)
  rw [Fin.sum_univ_two,diskMap_one,diskMap_zero] at hsq
  have e := Real.cos_sq_add_sin_sq (angle a s x)
  have hp : 0 ≤ s*radius a x := mul_nonneg hs (Real.sqrt_nonneg _)
  have h : ‖diskMap a 0 s x‖^2 = (s*radius a x)^2 := by
    rw [hsq, sub_zero]
    linear_combination (s*radius a x)^2 * e
  nlinarith [norm_nonneg (diskMap a 0 s x)]

/-- Radial expansion alone obstructs containment, regardless of the choice of phase. -/
theorem no_translated_radial_expansion {a s : ℝ} (ha : 1 < a) (hs : 1 < s)
    (ψ : ℝ → ℝ) (d : R2) :
    ¬ MapsTo (fun x => rotateImage (ψ (radius a x)) (diskMap a 0 s x) + d) closedDisk closedDisk := by
  intro h
  have hd := diameter (h (point_in_disk 0)) (h (point_in_disk (Real.pi/2)))
  let f := fun x : R2 => rotateImage (ψ (radius a x)) (diskMap a 0 s x)
  change dist (f (point 0)+d) (f (point (Real.pi/2))+d) ≤ 2 at hd
  rw [dist_add_right,dist_eq_norm] at hd
  have hp := norm_sub_norm_le (f (point 0)) (f (point (Real.pi/2)))
  have rad (x : R2) : ‖f x‖ = s*radius a x := (rotate_norm _ _).trans (polar_norm (by linarith) _ _)
  rw [rad,rad] at hp
  have h0 : radius a (point 0) = a+1 := by simp [radius, Real.sqrt_sq (by linarith : 0 ≤ a+1)]
  have hπ : radius a (point (Real.pi/2)) = a-1 := by
    simp [radius,show 2*(Real.pi/2)=Real.pi by ring,sub_eq_add_neg,Real.sqrt_sq (by linarith : 0 ≤ a+ -1)]
  rw [h0,hπ] at hp
  linarith [hp.trans hd]

/-- In a logarithmic spiral with constant singular values s,1/s the Frobenius equation
forces the radial scale to be at least s. -/
theorem spiral_radial_scale {s k b : ℝ} (hs : 0 < s) (hs₁ : s < 1) (hk : 0 < k)
    (frob : k^2+(k*b)^2+1/k^2 = s^2+1/s^2) : s ≤ k := by
  by_contra! h
  have hi : 1 < 1/s := by rw [one_lt_div hs]; exact hs₁
  have hprod : 0 < (s^2-k^2)*((1/s)^2-k^2) :=
    mul_pos (by nlinarith) (by nlinarith)
  field_simp at frob hprod
  nlinarith [sq_nonneg (k^2*b*s)]
end OMA.DiskObstruction



open Set

namespace OMA.RadialTwist

/-- Unit rotation at distance r from the origin. -/
private noncomputable def spin (b r : ℝ) : ℂ :=
  Complex.exp ((b : ℂ) * Complex.I * (Real.log r : ℂ))

/-- The logarithmic rotation at unit radial scale. -/
private noncomputable def twist (b : ℝ) (z : ℂ) : ℂ := z * spin b ‖z‖

@[simp] theorem norm_spin (b r : ℝ) : ‖spin b r‖ = 1 := by
  rw [spin, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

@[simp] theorem norm_twist (b : ℝ) (z : ℂ) : ‖twist b z‖ = ‖z‖ := by
  simp [twist]

private theorem norm_between_centers {a b : ℝ} {C : ℂ} (ha : 1 < a)
    (h : MapsTo (twist b) (Metric.closedBall (a:ℂ) 1) (Metric.closedBall C 1)) :
    ‖C‖ = a := by
  let zPlus := ((a+1:ℝ):ℂ)
  let zMinus := ((a-1:ℝ):ℂ)
  have hmPlus : zPlus ∈ Metric.closedBall (a:ℂ) 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have he : zPlus - (a:ℂ) = 1 := by dsimp [zPlus]; push_cast; ring
    rw [he, norm_one]
  have hmMinus : zMinus ∈ Metric.closedBall (a:ℂ) 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have he : zMinus - (a:ℂ) = -1 := by dsimp [zMinus]; push_cast; ring
    rw [he, norm_neg, norm_one]
  have hp : ‖twist b zPlus - C‖ ≤ 1 := by simpa only [Metric.mem_closedBall, Complex.dist_eq] using h hmPlus
  have hm : ‖twist b zMinus - C‖ ≤ 1 := by simpa only [Metric.mem_closedBall, Complex.dist_eq] using h hmMinus
  have hnPlus : ‖twist b zPlus‖ = a+1 := by
    rw [norm_twist, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hnMinus : ‖twist b zMinus‖ = a-1 := by
    rw [norm_twist, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have hlo := (norm_sub_norm_le (twist b zPlus) C).trans hp
  have hhi := norm_sub_norm_le C (twist b zMinus)
  rw [norm_sub_rev] at hhi
  linarith

private theorem choose_boundary_pair {a r : ℝ} (ha : 1 < a)
    (hr : r ∈ Ioo (a-1) (a+1)) :
    ∃ x y : ℝ, 0 < x ∧ x^2+y^2 = r^2 ∧ x^2+y^2-2*a*x+a^2 = 1 := by
  let x := (r^2+a^2-1)/(2*a)
  have hx : 0 < x := by
    dsimp [x]
    apply div_pos (by nlinarith [sq_nonneg r]) (by positivity)
  have hrp : 0 < r := by linarith [hr.1]
  have hd : |r-a| ≤ 1 := abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hds : (r-a)^2 ≤ 1 := by
    simpa [sq_abs] using (sq_le_sq₀ (abs_nonneg (r-a)) (by norm_num : (0:ℝ) ≤ 1)).2 hd
  have hxle : x ≤ r := (div_le_iff₀ (by positivity : 0 < 2*a)).2 (by nlinarith)
  have hdiff : 0 ≤ r^2-x^2 := sub_nonneg.mpr ((sq_le_sq₀ hx.le hrp.le).2 hxle)
  refine ⟨x, Real.sqrt (r^2-x^2), hx, ?_, ?_⟩
  · rw [Real.sq_sqrt hdiff]
    ring
  · rw [Real.sq_sqrt hdiff]
    dsimp [x]
    field_simp [show a ≠ 0 by linarith]
    ring

private theorem norm_mk_sq (x y : ℝ) : ‖(⟨x,y⟩ : ℂ)‖^2 = x^2+y^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change x*x+y*y = _
  ring

private theorem norm_sub_mk_sq (x y : ℝ) (U : ℂ) :
    ‖(⟨x,y⟩ : ℂ)-U‖^2 = (x-U.re)^2+(y-U.im)^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  change (x-U.re)*(x-U.re)+(y-U.im)*(y-U.im) = _
  ring

private theorem spin_fixed {a b : ℝ} {C : ℂ} (ha : 1 < a)
    (h : MapsTo (twist b) (Metric.closedBall (a:ℂ) 1) (Metric.closedBall C 1)) :
    ∀ r ∈ Ioo (a-1) (a+1), spin b r = C/(a:ℂ) := by
  intro r hr
  have hrp : 0 < r := by linarith [hr.1]
  obtain ⟨x,y,hx,hrxy,hxy⟩ := choose_boundary_pair ha hr
  let w := spin b r
  let U := C * (starRingEnd ℂ) w
  have hw : ‖w‖ = 1 := norm_spin _ _
  have hwstar : (starRingEnd ℂ) w * w = 1 := by
    have hwq : Complex.normSq w = 1 := by rw [Complex.normSq_eq_norm_sq, hw]; norm_num
    rw [mul_comm, Complex.mul_conj, hwq, Complex.ofReal_one]
  have hU : U*w=C := by dsimp [U]; rw [mul_assoc, hwstar, mul_one]
  have hU_norm : ‖U‖ = a := by
    simp [U, hw, norm_between_centers ha h]
  have hnorm_z (e : ℝ) (he : e^2 = y^2) : ‖(⟨x,e⟩ : ℂ)‖ = r := by
    have heq : ‖(⟨x,e⟩ : ℂ)‖^2 = r^2 := by rw [norm_mk_sq, he, hrxy]
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) hrp.le).1 heq.le)
      ((sq_le_sq₀ hrp.le (norm_nonneg _)).1 heq.ge)
  have hboundary (e : ℝ) (he : e^2 = y^2) :
      (⟨x,e⟩ : ℂ) ∈ Metric.closedBall (a:ℂ) 1 := by
    rw [Metric.mem_closedBall, Complex.dist_eq]
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).1
    rw [norm_sub_mk_sq, Complex.ofReal_re, Complex.ofReal_im, sub_zero, he]
    nlinarith
  have hdis (e : ℝ) (he : e^2 = y^2) :
      (x-U.re)^2 + (e-U.im)^2 ≤ 1 := by
    let z : ℂ := ⟨x,e⟩
    have hz := h (hboundary e he)
    have hz' : ‖z*w-C‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, Complex.dist_eq, twist, hnorm_z e he] using hz
    have heq : (z-U)*w = z*w-C := by rw [sub_mul, hU]
    rw [← heq, Complex.norm_mul, hw, mul_one] at hz'
    have hsq := (sq_le_sq₀ (norm_nonneg (z-U)) (by norm_num : (0:ℝ) ≤ 1)).2 hz'
    rw [norm_sub_mk_sq] at hsq
    linarith
  have hPlus := hdis y rfl
  have hMinus := hdis (-y) (neg_sq _)
  have hUsq : U.re^2+U.im^2 = a^2 := by
    have e := Complex.sq_norm U
    rw [hU_norm, Complex.normSq_apply] at e
    linarith [pow_two U.re, pow_two U.im]
  have hprod : 0 ≤ x * (U.re-a) := by nlinarith [hPlus,hMinus,hUsq,hxy]
  have hre : a ≤ U.re := sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hx)
  have hre' : U.re ≤ a := by
    have hUa : 0 ≤ U.re := by linarith
    apply (sq_le_sq₀ hUa (by linarith : 0 ≤ a)).1
    nlinarith [sq_nonneg U.im]
  have hreq := le_antisymm hre' hre
  have hie : U.im = 0 := by
    rw [hreq] at hUsq
    have hsquare : U.im^2 = 0 := by linarith
    exact (mul_eq_zero.mp (show U.im * U.im = 0 by simpa [pow_two] using hsquare)).elim id id
  have heq : U = (a:ℂ) := by
    apply Complex.ext
    · simpa using hreq
    · simpa using hie
  rw [heq] at hU
  apply (eq_div_iff (show (a:ℂ) ≠ 0 by exact_mod_cast (show a ≠ 0 by linarith))).2
  change w*(a:ℂ) = C
  rwa [mul_comm]

/-- An offset unit disk can be contained in a unit disk after a logarithmic
rotation of unit radial scale only at zero angular twist. -/
theorem twist_eq_zero_of_mapsTo {a b : ℝ} {C : ℂ} (ha : 1 < a)
    (h : MapsTo (twist b) (Metric.closedBall (a:ℂ) 1) (Metric.closedBall C 1)) :
    b = 0 := by
  have hab : a ∈ Ioo (a-1) (a+1) := ⟨by linarith, by linarith⟩
  have hfix : spin b =ᶠ[nhds a] fun _ => C/(a:ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hab] with r hr using spin_fixed ha h r hr
  have hc := (hasDerivAt_const a (C/(a:ℂ))).congr_of_eventuallyEq hfix
  have hapos : a ≠ 0 := by linarith
  have hl := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a (Real.hasDerivAt_log hapos)
  change HasDerivAt (fun x : ℝ => (Real.log x:ℂ)) ((a⁻¹:ℝ):ℂ) a at hl
  have hd := (hl.const_mul ((b:ℂ)*Complex.I)).cexp
  change HasDerivAt (spin b) (spin b a * ((b:ℂ)*Complex.I*((a⁻¹:ℝ):ℂ))) a at hd
  have hz := hd.unique hc
  by_contra hbn
  exact (mul_ne_zero (Complex.exp_ne_zero _)
    (mul_ne_zero (mul_ne_zero (by exact_mod_cast hbn) Complex.I_ne_zero)
       (by exact_mod_cast inv_ne_zero hapos))) hz

end OMA.RadialTwist




open Set Real

namespace OMA.PolarCutoff

/-- Squared distance of the limiting polar boundary from the center c. -/
private noncomputable def boundarySq (s k c t : ℝ) : ℝ :=
  (2*s*cos t)^2 - 2*c*(2*s*cos t)*cos (k*t) + c^2

private theorem cos_ratio {k a b : ℝ} (hk : 1 < k) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b < π/2) (hkb : k*b ≤ π) :
    cos (k*b)/cos b ≤ cos (k*a)/cos a := by
  let f := fun x : ℝ => cos (k*x)/cos x
  have pos (x : ℝ) (hx : x ∈ Icc a b) : 0 < cos x :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans_lt hb⟩
  have con : ContinuousOn f (Icc a b) := ContinuousOn.div (by fun_prop) (by fun_prop)
    (fun x hx => (pos x hx).ne')
  have anti : AntitoneOn f (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) con
    · intro x hx
      apply DifferentiableAt.differentiableWithinAt
      exact DifferentiableAt.div (by fun_prop) (by fun_prop) (pos x (interior_subset hx)).ne'
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 := ha.trans_lt hx.1
      have hc := pos x ⟨hx.1.le,hx.2.le⟩
      have hkp : 0 < k := by linarith
      have hkd := (mul_le_mul_of_nonneg_left hx.2.le hkp.le).trans hkb
      have hxx : x ≤ k*x := by nlinarith
      have hsp := sin_nonneg_of_nonneg_of_le_pi hx0.le (by linarith [hx.2,pi_pos])
      have hsk := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hkp.le hx0.le) hkd
      have der : deriv f x = (-(k*sin (k*x))*cos x + cos (k*x)*sin x)/(cos x)^2 := by
        dsimp [f]
        rw [deriv_fun_div (by fun_prop) (by fun_prop) hc.ne']
        simp (disch := fun_prop)
        ring
      rw [der]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
      by_cases h : k*x ≤ π/2
      · have si := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) h hxx
        have co := cos_le_cos_of_nonneg_of_le_pi hx0.le hkd hxx
        have hprod := mul_le_mul co si hsp hc.le
        nlinarith [mul_nonneg (sub_nonneg.mpr hk.le) (mul_nonneg hsk hc.le)]
      · have hn := cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge h) (by linarith [pi_pos])
        linarith [mul_nonpos_of_nonpos_of_nonneg hn hsp,
          mul_nonneg (mul_nonneg hkp.le hsk) hc.le]
  exact anti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab

private noncomputable def turning (k t : ℝ) := k*cos t*cos (k*t)-sin t*sin (k*t)

/-- An angle maximizing the vertical coordinate in the first quadrant. -/
theorem critical_exists {k : ℝ} (hk : 2 < k) :
    ∃ z, 0 < z ∧ k*z < π/2 ∧ turning k z = 0 := by
  let u := (π/2)/k
  have hkp : 0 < k := by linarith
  have hu : 0 < u := by dsimp [u]; positivity
  have hku : k*u = π/2 := by dsimp [u]; field_simp
  have hup : u < π/2 := by
    rw [show u = (π/2)/k by rfl,div_lt_iff₀ hkp]
    nlinarith [mul_pos (by linarith : 0 < k-1) Real.pi_pos]
  have h0 : 0 < turning k 0 := by simpa [turning] using hkp
  have hneg : turning k u < 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_pos])
    simpa [turning,hku] using this
  have con : Continuous (turning k) := by unfold turning; fun_prop
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc' hu.le con.continuousOn (show 0 ∈ Icc (turning k u)
    (turning k 0) from ⟨hneg.le,h0.le⟩)
  have hzlo : 0 < z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have hzhi : z < u := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  exact ⟨z,hzlo,(mul_lt_mul_of_pos_left hzhi hkp).trans_eq hku,he⟩

private theorem curve_derivative (s k c x : ℝ) :
    HasDerivAt (boundarySq s k c) (4*s*(c*(sin x*cos (k*x)+k*cos x*sin (k*x))-
      2*s*sin x*cos x)) x := by
  have hr := (Real.hasDerivAt_cos x).const_mul (2*s)
  have hθ := ((hasDerivAt_id x).const_mul k).cos
  apply ((((hr.pow 2).sub ((hr.const_mul (2*c)).mul hθ)).add_const (c^2))).congr_deriv
  dsimp
  ring

/-- The first lobe of the polar curve is enclosed by the circle whose vertical diameter
passes through the two symmetric stationary-height points. -/
theorem first_lobe {s k z : ℝ} (hs : 0 < s) (hk : 2 < k) (hz : 0 < z)
    (hkz : k*z < π/2) (crit : turning k z = 0)
    {t : ℝ} (ht : 0 ≤ t) (hkt : k*t ≤ π) :
    boundarySq s k (2*s*cos z*cos (k*z)) t ≤ (2*s*cos z*sin (k*z))^2 := by
  let c := 2*s*cos z*cos (k*z)
  let A := fun x : ℝ => cos (k*x)/cos x + k*(sin (k*x)/sin x)
  let U := π/k
  have hkp : 0 < k := by linarith
  have hU : 0 < U := by dsimp [U]; positivity
  have hUπ : U < π/2 := by
    dsimp [U]; rw [div_lt_iff₀ hkp]; nlinarith [mul_pos (by linarith : 0<k-2) pi_pos]
  have zU : z < U := (lt_div_iff₀ hkp).mpr (by nlinarith [pi_pos])
  have tU : t ≤ U := (le_div_iff₀ hkp).mpr (by linarith)
  have hzcos : 0 < cos z := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],zU.trans hUπ⟩
  have hzsin : 0 < sin z := sin_pos_of_pos_of_lt_pi hz (by linarith [pi_pos])
  have hzkcos : 0 < cos (k*z) := cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos,mul_pos hkp hz],hkz⟩
  have hc : 0<c := by dsimp [c]; positivity
  have hcrit : k*cos z*cos (k*z) = sin z*sin (k*z) := sub_eq_zero.mp crit
  have eqA : c*A z = 2*s := by
    dsimp [c,A]
    field_simp [hzsin.ne',hzcos.ne']
    linear_combination sin (k*z)*hcrit + sin z*(Real.cos_sq_add_sin_sq (k*z))
  have ant {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ U) : A y ≤ A x := by
    rcases hxy.eq_or_lt with rfl | hxy
    · rfl
    have hky : k*y ≤ π := by have := (le_div_iff₀ hkp).mp hy; linarith
    have hcy := cos_ratio (by linarith : 1<k) hx.le hxy.le (hy.trans_lt hUπ) hky
    have hsy := DiskObstruction.sine_ratio_strict (by linarith : 1<k) hx hxy
      (by linarith [pi_pos]) hky
    exact add_le_add hcy (mul_le_mul_of_nonneg_left hsy.le hkp.le)
  have deriv' {x : ℝ} (hx : 0<x) (hxU : x≤U) :
      deriv (boundarySq s k c) x = 4*s*sin x*cos x * (c*A x-2*s) := by
    have hsc : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
    have hcc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hxU.trans_lt hUπ⟩
    rw [(curve_derivative s k c x).deriv]
    dsimp [A]; field_simp [hsc.ne',hcc.ne']
  have nn {x : ℝ} (hx : 0 ≤ x) (hU' : x ≤ U) : 0 ≤ 4*s*sin x*cos x := by
    have hsin := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
    have hcos := cos_nonneg_of_mem_Icc (show x ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],hU'.trans hUπ.le⟩)
    positivity
  have smooth (a b : ℝ) : DifferentiableOn ℝ (boundarySq s k c) (Ioo a b) :=
    fun x _ => (curve_derivative s k c x).differentiableAt.differentiableWithinAt
  have con : Continuous (boundarySq s k c) := by unfold boundarySq; fun_prop
  have peak : boundarySq s k c t ≤ boundarySq s k c z := by
    rcases le_total t z with h|h
    · have hmon : MonotoneOn (boundarySq s k c) (Icc 0 z) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) con.continuousOn
        · simpa only [interior_Icc] using smooth 0 z
        · intro x hx
          rw [interior_Icc] at hx
          rw [deriv' hx.1 (hx.2.le.trans zU.le)]
          exact mul_nonneg (nn hx.1.le (hx.2.le.trans zU.le)) (sub_nonneg.mpr
            (eqA ▸ mul_le_mul_of_nonneg_left (ant hx.1 hx.2.le zU.le) hc.le))
      exact hmon ⟨ht,h⟩ ⟨hz.le,le_rfl⟩ h
    · have hanti : AntitoneOn (boundarySq s k c) (Icc z U) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) con.continuousOn
        · simpa only [interior_Icc] using smooth z U
        · intro x hx
          rw [interior_Icc] at hx
          rw [deriv' (hz.trans hx.1) hx.2.le]
          exact mul_nonpos_of_nonneg_of_nonpos (nn (hz.trans hx.1).le hx.2.le) (sub_nonpos.mpr
            (eqA ▸ mul_le_mul_of_nonneg_left (ant hz hx.1.le hx.2.le) hc.le))
      exact hanti ⟨le_rfl,zU.le⟩ ⟨h,tU⟩ h
  have e : boundarySq s k c z = (2*s*cos z*sin (k*z))^2 := by
    dsimp [boundarySq,c]
    linear_combination -(2*s*cos z)^2 * (cos_sq_add_sin_sq (k*z))
  exact peak.trans_eq e

end OMA.PolarCutoff



open Real Set
namespace OMA.PolarCutoff

private theorem cos_ninetyeight : Real.cos (98/100 : ℝ) ≤ 57/100 := by
  have h := Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 49/100)
  have he : (98/100 : ℝ) = 2*(49/100) := by norm_num
  rw [he, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq (49/100), sq_nonneg (Real.sin (49/100)-(47/100)),
    mul_nonneg (show 0 ≤ Real.sin (49/100)-47/100 by linarith)
      (show 0 ≤ Real.sin (49/100)+47/100 by linarith)]

/-- Tail estimates in the transition interval. The two outermost imaginary points are
more than 0.92 units above and below their midpoint, while the returning lobe is shorter. -/
theorem critical_bounds {s k z : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (ek : k = 1/s^2) (hz : 0 < z) (hkz : k*z < π/2) (crit : turning k z = 0) :
    0 < 2*s*cos z*cos (k*z) ∧ 2*s*cos z*cos (k*z) < 24/100 ∧
      92/100 < 2*s*cos z*sin (k*z) := by
  have hs : 0 < s := by linarith
  have hk : 3 < k := by rw [ek,lt_div_iff₀ (sq_pos_of_pos hs)]; nlinarith [sq_le_sq₀ hs.le (by norm_num : (0:ℝ) ≤ 561/1000) |>.mpr hi]
  have low : 0 < k*z := mul_pos (by linarith) hz
  have zs : z < 53/100 := by nlinarith [pi_lt_d2, mul_pos (by linarith : 0 < k-3) hz]
  have zpi : z < π/2 := by linarith [pi_gt_three]
  have hcz : 85/100 < cos z := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x:=z),
      mul_pos (by linarith : 0 < 53/100-z) (by linarith : 0 < 53/100+z)]
  have hsiz : 0 ≤ sin z := sin_nonneg_of_nonneg_of_le_pi hz.le (by linarith [pi_pos])
  have hsiz' : sin z < 53/100 := (Real.sin_le hz.le).trans_lt zs
  have hck : 0 < cos (k*z) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hkz⟩
  have hsk : 0 ≤ sin (k*z) := sin_nonneg_of_nonneg_of_le_pi low.le (by linarith [pi_pos])
  have H := sub_eq_zero.mp crit
  change k*cos z*cos (k*z) = sin z*sin (k*z) at H
  have hlprod : (3:ℝ)*(85/100) ≤ k*cos z := mul_le_mul hk.le hcz.le (by norm_num) (by linarith)
  have hcc : cos (k*z) < 21/100 := by
    nlinarith [mul_le_mul_of_nonneg_right hlprod hck.le,
      mul_le_mul_of_nonneg_left (sin_le_one (k*z)) hsiz]
  have hsk' : 97/100 < sin (k*z) := by
    by_contra! h
    have e₁ := (sq_le_sq₀ hsk (by norm_num : (0:ℝ) ≤ 97/100)).2 h
    have e₂ := (sq_le_sq₀ hck.le (by norm_num : (0:ℝ) ≤ 21/100)).2 hcc.le
    nlinarith [sin_sq_add_cos_sq (k*z)]
  have cap := mul_le_mul hi (cos_le_one z) (by linarith : 0 ≤ cos z) (by norm_num)
  have floor := mul_le_mul lo hcz.le (by norm_num) hs.le
  exact ⟨by positivity,by nlinarith [mul_le_mul cap hcc.le hck.le (by norm_num)],
    by nlinarith [mul_le_mul floor hsk'.le (by norm_num) (mul_nonneg hs.le (by linarith : 0 ≤ cos z))]⟩

theorem boundary_enclosure {s k z : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (ek : k = 1/s^2) (hz : 0 < z) (hkz : k*z < π/2) (crit : turning k z = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ π/2) :
    boundarySq s k (2*s*cos z*cos (k*z)) t ≤ (2*s*cos z*sin (k*z))^2 := by
  have hs : 0 < s := by linarith
  have hsq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤14/25) hs.le).2 lo
  have hk : 2 < k := by rw [ek,lt_div_iff₀ (sq_pos_of_pos hs)]; nlinarith [(sq_le_sq₀ hs.le (by norm_num : (0:ℝ) ≤ 561/1000)).2 hi]
  by_cases first : k*t ≤ π
  · exact first_lobe hs hk hz hkz crit ht first
  obtain ⟨hc,cap,floor⟩ := critical_bounds lo hi ek hz hkz crit
  let c := 2*s*cos z*cos (k*z)
  let H := 2*s*cos z*sin (k*z)
  change 0<c at hc
  change c < 24/100 at cap
  change 92/100<H at floor
  have tlo : (98/100:ℝ) ≤ t := by
    have h : π < t/s^2 := by
      have he := lt_of_not_ge first
      rw [ek] at he
      simpa only [one_div,div_eq_mul_inv,mul_comm,mul_one,one_mul] using he
    have hπ := (lt_div_iff₀ (sq_pos_of_pos hs)).mp h
    have hh := mul_le_mul (le_of_lt Real.pi_gt_d2) hsq (by norm_num) Real.pi_pos.le
    nlinarith
  have hctp := cos_nonneg_of_mem_Icc (show t ∈ Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],ht'⟩)
  have hct := (cos_le_cos_of_nonneg_of_le_pi (by norm_num : (0:ℝ)≤98/100)
    (by linarith [pi_pos] : t ≤ π) tlo).trans cos_ninetyeight
  let R := 2*s*cos t
  have hr : 0 ≤ R := by dsimp [R]; positivity
  have hrc : R+c ≤ H := by
    have e := mul_le_mul hi hct hctp (by norm_num)
    dsimp [R]; linarith
  have hq := (sq_le_sq₀ (add_nonneg hr hc.le) (by linarith : 0 ≤ H)).2 hrc
  have htail := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (k*t)) (mul_nonneg (by linarith : 0 ≤ 2*c) hr)
  change R^2-2*c*R*cos (k*t)+c^2 ≤ H^2
  nlinarith

/-- All points on every radial segment lie in the same optimal circle. -/
theorem radial_enclosure {s k z : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (ek : k=1/s^2) (hz : 0<z) (hkz : k*z<π/2) (crit : turning k z=0)
    {t u : ℝ} (ht : |t|≤π/2) (hu : 0≤u) (hub : u≤2*s*cos t) :
    u^2-2*(2*s*cos z*cos (k*z))*u*cos (k*t)+(2*s*cos z*cos (k*z))^2 ≤
      (2*s*cos z*sin (k*z))^2 := by
  let c := 2*s*cos z*cos (k*z)
  let H := 2*s*cos z*sin (k*z)
  let R := 2*s*cos t
  have hb := boundary_enclosure lo hi ek hz hkz crit (abs_nonneg t) ht
  have ha : cos |t| = cos t := by rw [Real.cos_abs]
  have ha' : cos (k*|t|)=cos (k*t) := by
    rcases le_total 0 t with hh|hh
    · simp [abs_of_nonneg hh]
    · simp [abs_of_nonpos hh]
  unfold boundarySq at hb
  rw [ha,ha'] at hb
  change R^2-2*c*R*cos (k*t)+c^2 ≤ H^2 at hb
  obtain ⟨hc,hc',hH⟩ := critical_bounds lo hi ek hz hkz crit
  have c2 : c^2 ≤ H^2 := (sq_le_sq₀ hc.le (by dsimp [H]; linarith)).2 (by dsimp [c,H]; linarith)
  change u^2-2*c*u*cos (k*t)+c^2 ≤ H^2
  by_cases low : u-2*c*cos (k*t) ≤ 0
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hu low]
  · have hh : u-2*c*cos (k*t) ≤ R-2*c*cos (k*t) := by dsimp [R]; linarith
    have pp := mul_le_mul hub hh (le_of_not_ge low) (hu.trans hub)
    dsimp [R] at hb pp
    nlinarith

end OMA.PolarCutoff


open Real Set




open Real Set
namespace OMA.PolarCutoff
open S_mse_3531282 DiskConstruction

/-- Some exterior source center and an arbitrary target translation fit in the unit disk. -/
private def PolarFits (s : ℝ) : Prop := ∃ a : ℝ, 1 < a ∧ ∃ d : R2,
  MapsTo (fun x => diskMap a 0 s x + d) closedDisk closedDisk

private theorem fits_of_map {s a c : ℝ} (ha : 1<a)
    (h : MapsTo (diskMap a c s) closedDisk closedDisk) : PolarFits s := by
  let d : R2 := WithLp.toLp 2 ![-c,0]
  have e (x : R2) : diskMap a 0 s x + d = diskMap a c s x := by
    ext i
    fin_cases i <;> simp [diskMap,d] <;> ring
  exact ⟨a,ha,d,fun x hx => by change diskMap a 0 s x + d ∈ closedDisk; rw [e x]; exact h hx⟩

private theorem fits_below {s : ℝ} (hs : 0 < s) (hmax : s ≤ 56067/100000) : PolarFits s := by
  by_cases sm : s < 1/2
  · apply fits_of_map _ (unshifted_mapsTo hs sm)
    rw [lt_sub_iff_add_lt,lt_div_iff₀ hs]
    linarith
  · exact fits_of_map (by norm_num) (translated_mapsTo (le_of_not_gt sm) hmax)

theorem necessary {s : ℝ} (hs : 0<s) (hs1 : s<1) (hf : PolarFits s) : height s < 1 := by
  by_contra! h
  obtain ⟨a,ha,d,contained⟩ := hf
  obtain ⟨w,hw,atw,_⟩ := height_attained s
  have hwpos : 0<w := lt_of_le_of_ne hw.1 (by rintro rfl; simp [sample] at atw; linarith)
  let t := s^2*w
  have ht : 0<t := mul_pos (sq_pos_of_pos hs) hwpos
  have hh : s^2<1 := by nlinarith [mul_pos (sub_pos.mpr hs1) (by linarith : 0<s+1)]
  have ht' : t<π/2 := (mul_lt_of_lt_one_left hwpos hh).trans_le hw.2
  have ew : t/s^2=w := by dsimp [t]; field_simp
  have high := DiskObstruction.height_of_angle ha hs hs1 ht ht' (by rw [ew]; linarith [hw.2,pi_pos])
    (by rw [ew]; simpa [atw,sample,t] using h)
  let p := DiskObstruction.point t
  let m := DiskObstruction.point (-t)
  have diam := DiskObstruction.diameter (contained (DiskObstruction.point_in_disk t))
    (contained (DiskObstruction.point_in_disk (-t)))
  change dist (diskMap a 0 s p + d) (diskMap a 0 s m + d) ≤ 2 at diam
  rw [dist_add_right,dist_eq_norm] at diam
  have hc := PiLp.norm_apply_le (diskMap a 0 s p - diskMap a 0 s m) (1 : Fin 2)
  change ‖diskMap a 0 s p 1-diskMap a 0 s m 1‖ ≤ _ at hc
  dsimp only [m,p] at hc
  rw [Real.norm_eq_abs,DiskObstruction.vertical_reflection] at hc
  linarith [(abs_le.mp (hc.trans diam)).2]

/-- Every sample below one suffices. The construction dilates a circle about the optimal
horizontal center by a factor a greater than one, preserving smoothness on the source disk. -/
theorem positive_construction {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000)
    (small : height s < 1) : ∃ a c : ℝ, 1 < a ∧ MapsTo (diskMap a c s) closedDisk closedDisk := by
  have hs : 0<s := by linarith
  let k := 1/s^2
  have hk : 2<k := by
    dsimp [k]; rw [lt_div_iff₀ (sq_pos_of_pos hs)]
    nlinarith [(sq_le_sq₀ hs.le (by norm_num : (0:ℝ)≤561/1000)).2 hi]
  obtain ⟨z,hz,hkz,crit⟩ := critical_exists hk
  let c := 2*s*cos z*cos (k*z)
  let H := 2*s*cos z*sin (k*z)
  have hz' : s^2*(k*z)=z := by dsimp [k]; field_simp
  have wt : k*z ∈ Icc 0 (π/2) := ⟨mul_nonneg (by linarith) hz.le,hkz.le⟩
  have hH : H<1 := by
    have hh := (sample_le_height s wt).trans_lt small
    simpa [sample,hz',H] using hh
  have hH0 : 0<H := by
    have q := (critical_bounds lo hi (k:=k) rfl hz hkz crit).2.2
    dsimp [H]; linarith
  let a := (1+1/H)/2
  have ha : 1<a := by dsimp [a]; have := (one_lt_div hH0).mpr hH; linarith
  have hap : 0<a := by linarith
  have ah : a*H<1 := by dsimp [a]; field_simp; linarith
  refine ⟨a,a*c,ha,?_⟩
  intro x hx
  let t := arctan (x 1/(a+x 0))
  let u := s*radius a x/a
  have hu : 0≤u := div_nonneg (mul_nonneg hs.le (radius_pos (disk_subset_domain ha hx)).le) hap.le
  have hub : u ≤ 2*s*cos t := (div_le_iff₀ hap).mpr (by
    have h := mul_le_mul_of_nonneg_left (radial_upper ha hx) hs.le
    dsimp [t]; linarith)
  have ta : |t| ≤ π/2 := abs_le.mpr ⟨(neg_pi_div_two_lt_arctan _).le,(arctan_lt_pi_div_two _).le⟩
  have encl := radial_enclosure lo hi (k:=k) rfl hz hkz crit ta hu hub
  change u^2-2*c*u*cos (k*t)+c^2 ≤ H^2 at encl
  have scaled := mul_le_mul_of_nonneg_left encl (sq_nonneg a)
  have eu : a*u = s*radius a x := by dsimp [u]; field_simp
  have eθ : angle a s x = k*t := by dsimp [angle,k,t]; ring
  apply norm_diskMap.mpr
  rw [eθ,← eu]
  have hsq := (sq_le_sq₀ (mul_nonneg hap.le hH0.le) (by norm_num : (0:ℝ) ≤ 1)).2 ah.le
  nlinarith

theorem fits_iff_height {s : ℝ} (lo : 14/25 ≤ s) (hi : s ≤ 561/1000) :
    PolarFits s ↔ height s < 1 := by
  refine ⟨necessary (by linarith) (by linarith), fun h => ?_⟩
  obtain ⟨a,c,ha,hmap⟩ := positive_construction lo hi h
  exact fits_of_map ha hmap

/-- One critical singular value separates existence from impossibility for all translated
polar maps, including the endpoint where no exterior source shift works. -/
theorem unique_threshold :
    ∃! v : ℝ, (56067/100000 < v ∧ v < 56068/100000 ∧ height v=1) ∧
      ∀ s : ℝ, 0<s → s<1 → (PolarFits s ↔ s<v) := by
  let l : ℝ := 56067/100000
  let h : ℝ := 56068/100000
  have lo : height l < 1 := necessary (by norm_num [l]) (by norm_num [l])
    (fits_below (by norm_num [l]) (by rfl))
  have hi : 1<height h := by
    obtain ⟨t,ht,hw,hh⟩ := NearThresholdSample.strict_sample_height_near_threshold
      (s := h) (by rfl) (by norm_num [h])
    exact hh.trans_le (first_halfwave (by norm_num [h]) ht.1 ht.2 hw)
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc (show l≤h by norm_num [l,h]) height_continuous.continuousOn
    (show 1∈Icc (height l) (height h) from ⟨lo.le,hi.le⟩)
  have lv : l<v := lt_of_le_of_ne hv.1 (by rintro rfl; linarith)
  have vh : v<h := lt_of_le_of_ne hv.2 (by rintro rfl; linarith)
  have inc : Icc l h ⊆ Icc (14/25:ℝ) (561/1000) := by
    intro x h'
    exact ⟨(by norm_num [l] : 14/25 ≤ l).trans h'.1, h'.2.trans (by norm_num [h])⟩
  have vJ := inc hv
  refine ⟨v,⟨⟨lv,vh,eq⟩,?_⟩,?_⟩
  · intro s hs hs'
    by_cases low : s≤l
    · exact ⟨fun _ => low.trans_lt lv, fun _ => fits_below hs low⟩
    by_cases high : h ≤ s
    · refine ⟨fun hfit => ?_, fun hvs => False.elim (by linarith)⟩
      obtain ⟨a,ha,d,hm⟩ := hfit
      exact False.elim (DiskObstruction.no_translated_polar_disk ha high hs' d hm)
    have sJ := inc ⟨(le_of_not_ge low),(le_of_not_ge high)⟩
    rw [fits_iff_height sJ.1 sJ.2,← eq]
    exact height_strictMono.lt_iff_lt sJ vJ
  · intro y hy
    exact height_strictMono.injOn (inc ⟨hy.1.1.le,hy.1.2.1.le⟩) vJ (hy.1.2.2.trans eq.symm)

end OMA.PolarCutoff


open Real Set
namespace OMA.PolarCutoff
open S_mse_3531282 DiskConstruction ChordBridge

private noncomputable def sourceAngle (a v : ℝ) := arcsin (sin v/a)

private theorem inner_angle {a : ℝ} (ha : 1<a) (v : ℝ) :
    -(1:ℝ)<sin v/a ∧ sin v/a<1 := by
  have hp : 0<a := by linarith
  constructor
  · rw [lt_div_iff₀ hp]; linarith [neg_one_le_sin v]
  · rw [div_lt_iff₀ hp]; linarith [sin_le_one v]

private theorem angle_data {a : ℝ} (ha : 1<a) (v : ℝ) :
    sin (sourceAngle a v) = sin v/a ∧ sourceAngle a v ∈ Ioo (-(π/2)) (π/2) := by
  obtain ⟨hl,hu⟩ := inner_angle ha v
  exact ⟨sin_arcsin hl.le hu.le,
    lt_of_not_ge (fun h => (not_le_of_gt hl) (arcsin_le_neg_pi_div_two.mp h)),
    lt_of_not_ge (fun h => (not_le_of_gt hu) (pi_div_two_le_arcsin.mp h))⟩

theorem angle_smooth {a : ℝ} (ha : 1<a) : ContDiff ℝ 2 (sourceAngle a) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  obtain ⟨hl,hu⟩ := inner_angle ha v
  exact (contDiffAt_arcsin hl.ne' hu.ne).comp v (contDiff_sin.div_const a).contDiffAt

private theorem radial_margin {a : ℝ} (ha : 1<a) (v : ℝ) :
    |cos v| < a*cos (sourceAngle a v) := by
  obtain ⟨h,hh⟩ := angle_data ha v
  have ca := cos_pos_of_mem_Ioo hh
  have hp : 0<a := by linarith
  have e : sin (sourceAngle a v)*a=sin v := (eq_div_iff (by linarith)).mp h
  have sq : (a*cos (sourceAngle a v))^2 - (cos v)^2 = a^2-1 := by
    have e' := congrArg (fun x : ℝ => x^2) e
    linear_combination a^2*(Real.cos_sq_add_sin_sq (sourceAngle a v)) -
      (Real.cos_sq_add_sin_sq v) - e'
  apply (sq_lt_sq₀ (abs_nonneg _) (mul_nonneg hp.le ca.le)).mp
  rw [sq_abs]
  nlinarith [mul_pos (by linarith : 0 < a-1) (by linarith : 0 < a+1)]

theorem chart_regular {a : ℝ} (ha : 1<a) :
    ∀ v ∈ Ioo (-(π/2)) (π/2), ∀ r ∈ Ioo (-1:ℝ) 1,
      cos v^2 * (1+r*deriv (sourceAngle a) v) ≠ 0 := by
  intro v hv r hr
  have hd := ((angle_smooth ha).differentiable (by norm_num) v).hasDerivAt
  have hd' := hd.sin
  have eq : (fun x => sin (sourceAngle a x)) = (fun x => sin x/a) :=
    funext fun x => (angle_data ha x).1
  change HasDerivAt (fun x => sin (sourceAngle a x)) _ v at hd'
  rw [eq] at hd'
  have d := hd'.unique ((hasDerivAt_sin v).div_const a)
  have hc := cos_pos_of_mem_Ioo (angle_data ha v).2
  have hp : 0<a := by linarith
  have dv : deriv (sourceAngle a) v = cos v/(a*cos (sourceAngle a v)) := by
    apply (eq_div_iff (mul_pos hp hc).ne').mpr
    have e := (eq_div_iff hp.ne').mp d
    linarith
  have db : |deriv (sourceAngle a) v|<1 := by
    rw [dv,abs_div,abs_of_pos (mul_pos hp hc),div_lt_one (mul_pos hp hc)]
    exact radial_margin ha v
  have er : |r*deriv (sourceAngle a) v| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_lt.mpr hr).le).trans_lt db
  exact mul_ne_zero (pow_ne_zero 2 (cos_pos_of_mem_Ioo hv).ne')
    (by linarith [(abs_lt.mp er).1])

private theorem polar_frame {s θ φ : ℝ} {D : Plane →L[ℝ] Plane}
    (comp : ∀ z : Plane, (D z) 0 =
      (s*cos φ*cos θ+s⁻¹*sin φ*sin θ)*z 0 + (s*cos φ*sin θ-s⁻¹*sin φ*cos θ)*z 1 ∧
      (D z) 1 =
      (s*sin φ*cos θ-s⁻¹*cos φ*sin θ)*z 0 + (s*sin φ*sin θ+s⁻¹*cos φ*cos θ)*z 1) :
    D (tangent θ)=s • tangent φ ∧ D (normal θ)=(1/s) • normal φ := by
  have t0 : tangent θ 0=cos θ := by simp [tangent,axisX,axisY]
  have t1 : tangent θ 1=sin θ := by simp [tangent,axisX,axisY]
  have n0 : normal θ 0= -sin θ := by simp [normal,axisX,axisY]
  have n1 : normal θ 1=cos θ := by simp [normal,axisX,axisY]
  have e0 := (comp (tangent θ)).1
  have e1 := (comp (tangent θ)).2
  have f0 := (comp (normal θ)).1
  have f1 := (comp (normal θ)).2
  rw [t0,t1] at e0 e1
  rw [n0,n1] at f0 f1
  constructor
  · ext i
    fin_cases i
    · change (D (tangent θ)) 0 = s*(cos φ*1+sin φ*0)
      linear_combination e0 + s*cos φ*(Real.cos_sq_add_sin_sq θ)
    · change (D (tangent θ)) 1 = s*(cos φ*0+sin φ*1)
      linear_combination e1 + s*sin φ*(Real.cos_sq_add_sin_sq θ)
  · ext i
    fin_cases i
    · change (D (normal θ)) 0 = (1/s)*(-sin φ*1+cos φ*0)
      rw [one_div]; linear_combination f0 - s⁻¹*sin φ*(Real.cos_sq_add_sin_sq θ)
    · change (D (normal θ)) 1 = (1/s)*(-sin φ*0+cos φ*1)
      rw [one_div]; linear_combination f1 + s⁻¹*cos φ*(Real.cos_sq_add_sin_sq θ)

theorem polar_chart_frame {a s c : ℝ} (ha : 1<a) (hs : 0<s) (v r : ℝ)
    (hr : -(cos v) ≤ r) :
    let θ := sourceAngle a
    let x := chord θ v r
    ∃ D : Plane →L[ℝ] Plane, HasFDerivAt (diskMap a c s) D x ∧
      D (tangent (θ v)) = s • tangent (θ v/s^2) ∧
      D (normal (θ v)) = (1/s) • normal (θ v/s^2) := by
  let θ := sourceAngle a v
  let x := chord (sourceAngle a) v r
  let R := a*cos θ+r
  have m := radial_margin ha v
  have hR : 0<R := by dsimp [R,θ]; linarith [le_abs_self (cos v)]
  obtain ⟨si,ang⟩ := angle_data ha v
  change sin θ=sin v/a at si
  have ya : sin v=sin θ*a := ((eq_div_iff (by linarith)).mp si).symm
  have hc : 0<cos θ := cos_pos_of_mem_Ioo ang
  have ex : a+x 0 = R*cos θ := by
    change a + (sin v*(-sin θ*1+cos θ*0)+r*(cos θ*1+sin θ*0))=_
    rw [ya]; dsimp [R]
    linear_combination -a*(Real.cos_sq_add_sin_sq θ)
  have ey : x 1 = R*sin θ := by
    change sin v*(-sin θ*0+cos θ*1)+r*(cos θ*0+sin θ*1)=_
    rw [ya]; dsimp [R]; ring
  have hx : x∈domain a := show 0<a+x 0 from ex ▸ mul_pos hR hc
  have er : radius a x=R := by
    apply (sq_eq_sq₀ (radius_pos hx).le hR.le).mp
    rw [radius_sq,ex,ey]
    linear_combination R^2*(Real.cos_sq_add_sin_sq θ)
  have ea : angle a s x=θ/s^2 := by
    unfold angle
    rw [ey,ex,mul_div_mul_left _ _ hR.ne',← Real.tan_eq_sin_div_cos,Real.arctan_tan ang.1 ang.2]
  have hf := ((diskMap_smooth a c s).differentiableOn (by simp) x hx).differentiableAt
    ((domain_open a).mem_nhds hx)
  refine ⟨fderiv ℝ (diskMap a c s) x,hf.hasFDerivAt,?_⟩
  apply polar_frame
  intro z
  have H := diskMap_components (c:=c) hx hs z
  dsimp only at H
  rw [er,ex,ey,ea] at H
  simpa only [mul_div_cancel_left₀ _ hR.ne'] using H

end OMA.PolarCutoff



open Real Set
namespace OMA.PolarCutoff
open S_mse_3531282 DiskConstruction ChordBridge

/-- A disk map with normalized regular coordinates by full straight compressive chords
and a smooth oriented choice of angle for their images. -/
private def RegularChordFits (s : ℝ) : Prop :=
  ∃ (θ : ℝ→ℝ) (φ : ℝ×ℝ→ℝ) (F : Plane→Plane),
    θ 0=0 ∧ φ (0,0)=0 ∧ ContDiff ℝ 2 θ ∧ ContDiff ℝ 1 φ ∧
    (∀ v ∈ Ioo (-(π/2)) (π/2), ∀ r ∈ Ioo (-1:ℝ) 1, cos v^2*(1+r*deriv θ v) ≠ 0) ∧
    (∀ v ∈ Ioo (-(π/2)) (π/2), ∀ r, |r|<cos v → ContDiffAt ℝ 2 F (chord θ v r)) ∧
    (∀ v ∈ Icc (-(π/2)) (π/2), ∀ r ∈ Icc (-cos v) (cos v),
      ∃ D : Plane →L[ℝ] Plane, HasFDerivAt F D (chord θ v r) ∧
        D (tangent (θ v)) = s • tangent (φ (v,r)) ∧
        D (normal (θ v)) = (1/s) • normal (φ (v,r))) ∧
    MapsTo F (Metric.closedBall (0:Plane) 1) (Metric.closedBall (0:Plane) 1)

/-- The exterior source point produces straight chords with angle arcsin(sin v/a).
Positive distance of the source point from the disk makes the coordinates regular. -/
theorem regular_of_translated {a s : ℝ} (ha : 1<a) (hs : 0<s) (d : Plane)
    (contained : MapsTo (fun x => diskMap a 0 s x+d) closedDisk closedDisk) :
    RegularChordFits s := by
  let θ := sourceAngle a
  let φ : ℝ×ℝ→ℝ := fun z => θ z.1/s^2
  let F : Plane→Plane := fun x => diskMap a 0 s x+d
  have sm : ContDiff ℝ 2 θ := angle_smooth ha
  have sm1 : ContDiff ℝ 1 θ := sm.of_le (by norm_num)
  refine ⟨θ,φ,F,by simp [θ,sourceAngle],by simp [φ,θ,sourceAngle],sm,?_,chart_regular ha,?_,?_,contained⟩
  · exact (sm1.comp contDiff_fst).div_const _
  · intro v hv r hr
    have mem := chord_mem_disk (θ:=θ) hr.le
    have hx := disk_subset_domain ha mem
    have sf := ((diskMap_smooth a 0 s).contDiffAt ((domain_open a).mem_nhds hx)).of_le
      (show (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))
    exact sf.add contDiffAt_const
  · intro v hv r hr
    obtain ⟨D,hD,ht,hn⟩ := polar_chart_frame (c:=0) ha hs v r hr.1
    exact ⟨D,hD.add_const d,ht,hn⟩

theorem regular_requires_height {s : ℝ} (hs : 0<s) (h1 : s<1) (fits : RegularChordFits s) :
    PolarCutoff.height s < 1 := by
  obtain ⟨θ,φ,F,h0,p0,smθ,smφ,reg,smF,hF,map⟩ := fits
  by_contra! h
  exact no_contained_regular_at_height hs h1 h h0 p0 smθ smφ reg smF hF map
end OMA.PolarCutoff


namespace OMA.PolarCutoff
open Real Set S_mse_3531282 DiskConstruction

/-- A global form of the polar height criterion for every nonisometric scale. -/
theorem global_iff_height {s : ℝ} (hs : 0<s) (h1 : s<1) : PolarFits s ↔ height s<1 := by
  refine ⟨necessary hs h1, fun h => ?_⟩
  by_cases low : s≤56067/100000
  · exact fits_below hs low
  by_cases mid : s≤561/1000
  · exact (fits_iff_height (by linarith) mid).mpr h
  obtain ⟨t,ht,hw,hh⟩ := ChordBridge.strict_sample_height (by linarith : 56068/100000 ≤ s) h1
  exact False.elim ((not_lt_of_ge ((first_halfwave hs ht.1 ht.2 hw).trans h.le)) hh)

/-- Arbitrary normalized smooth regular straight-chord fields and translated polar
fields have exactly the same admissible scales. -/
theorem regular_iff_polar {s : ℝ} (hs : 0<s) (h1 : s<1) : RegularChordFits s ↔ PolarFits s := by
  refine ⟨fun h => (global_iff_height hs h1).mpr (regular_requires_height hs h1 h),?_⟩
  rintro ⟨a,ha,d,hd⟩
  exact regular_of_translated ha hs d hd

/-- The polar threshold classifies the entire normalized smooth regular chord class,
including exclusion at the threshold. Unrestricted maps exist at every smaller scale. -/
theorem regular_threshold :
    ∃! v : ℝ, (56067/100000 < v ∧ v < 56068/100000 ∧ height v=1) ∧
      (∀ s : ℝ, 0<s → s<1 → (RegularChordFits s ↔ s<v)) ∧
      (∀ s S : ℝ, 0<s → s<v → s*S=1 → R_mse_3531282_R2.Admits s S) := by
  obtain ⟨v,hv,un⟩ := unique_threshold
  refine ⟨v,⟨hv.1,fun s hs h1 => (regular_iff_polar hs h1).trans (hv.2 s hs h1),?_⟩,?_⟩
  · intro s S hs sv hp
    by_cases small : s≤56067/100000
    · exact R_mse_3531282_R2.up_to_56067 hs hp small
    have mid : s ≤ 561/1000 := by linarith [hv.1.2.1]
    have fits := (hv.2 s hs (by linarith)).mpr sv
    obtain ⟨a,c,ha,hm⟩ := positive_construction (by linarith) mid (necessary hs (by linarith) fits)
    exact R_mse_3531282_R2.from_diskMap ha hs hp hm
  · intro y hy
    apply un y
    exact ⟨hy.1,fun s hs h1 => (regular_iff_polar hs h1).symm.trans (hy.2.1 s hs h1)⟩
end OMA.PolarCutoff


open Real Set
namespace OMA.PolarCutoff

private noncomputable def sampleSlope (s w : ℝ) : ℝ :=
  2*s*(cos (s^2*w)*cos w-s^2*sin (s^2*w)*sin w)

private theorem deriv_sample (s : ℝ) : deriv (sample s) = sampleSlope s := by
  funext w
  unfold sample sampleSlope
  simp (disch := fun_prop)
  ring

private theorem slope_deriv (s w : ℝ) : deriv (sampleSlope s) w =
    -(2*s*((1+s^4)*cos (s^2*w)*sin w+2*s^2*sin (s^2*w)*cos w)) := by
  unfold sampleSlope
  simp (disch := fun_prop)
  ring

private theorem slope_falls {s w : ℝ} (hs : 0<s) (hu : s<1) (hw : w∈Ioo 0 (π/2)) :
    deriv (sampleSlope s) w < 0 := by
  have sq : s^2 < 1 := by nlinarith [mul_pos hs (sub_pos.mpr hu)]
  have wx : 0<s^2*w := mul_pos (sq_pos_of_pos hs) hw.1
  have wx' : s^2*w<π/2 := by nlinarith [mul_pos (sub_pos.mpr sq) hw.1,hw.2]
  have h1 := cos_pos_of_mem_Ioo (show s^2*w∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],wx'⟩)
  have h2 := sin_pos_of_pos_of_lt_pi hw.1 (by linarith [hw.2,pi_pos])
  have h3 := sin_pos_of_pos_of_lt_pi wx (by linarith [pi_pos])
  have h4 := cos_pos_of_mem_Ioo (show w∈Ioo (-(π/2)) (π/2) from ⟨by linarith [hw.1,pi_pos],hw.2⟩)
  rw [slope_deriv,neg_lt_zero]
  positivity

private theorem sample_concave {s : ℝ} (hs : 0<s) (hu : s<1) :
    ConcaveOn ℝ (Icc 0 (π/2)) (sample s) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (by unfold sample; fun_prop)
    (by unfold sample; fun_prop) (by rw [deriv_sample]; unfold sampleSlope; fun_prop)
  intro w hw
  change deriv (deriv (sample s)) w ≤ 0
  rw [deriv_sample,interior_Icc] at *
  exact (slope_falls hs hu hw).le

theorem height_le_tangent_error {s z : ℝ} (hs : 0<s) (hu : s<1) (hz : z∈Icc 0 (π/2)) :
    height s ≤ sample s z + 2*|sampleSlope s z| := by
  obtain ⟨w,hw,e,_⟩ := height_attained s
  rw [e]
  have hc := sample_concave hs hu
  have hd : HasDerivAt (sample s) (sampleSlope s z) z := by
    rw [← deriv_sample]
    exact (show DifferentiableAt ℝ (sample s) z by unfold sample; fun_prop).hasDerivAt
  have hsupport : sample s w - sample s z ≤ sampleSlope s z*(w-z) := by
    rcases lt_trichotomy w z with h|rfl|h
    · have h' := hc.le_slope_of_hasDerivAt hw hz h hd
      rw [slope_def_field] at h'
      linarith [(le_div_iff₀ (sub_pos.mpr h)).mp h']
    · simp
    · have h' := hc.slope_le_of_hasDerivAt hz hw h hd
      rw [slope_def_field] at h'
      exact (div_le_iff₀ (sub_pos.mpr h)).mp h'
  have sep : |w-z|≤2 := abs_le.mpr ⟨by linarith [hw.1,hz.2,pi_lt_four],by linarith [hw.2,hz.1,pi_lt_four]⟩
  have ha := mul_le_mul_of_nonneg_left sep (abs_nonneg (sampleSlope s z))
  rw [← abs_mul] at ha
  linarith [(le_abs_self (sampleSlope s z*(w-z))).trans ha]

/-- Each scale has a unique stationary angle on the quadrant. It attains the defining maximum. -/
theorem unique_peak {s : ℝ} (hs : 0<s) (hu : s<1) :
    ∃! z : ℝ, z∈Ioo 0 (π/2) ∧ sampleSlope s z=0 ∧ height s=sample s z := by
  have hm : StrictAntiOn (sampleSlope s) (Icc 0 (π/2)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold sampleSlope; fun_prop)
    intro w hw
    rw [interior_Icc] at hw
    exact slope_falls hs hu hw
  have l : 0 < sampleSlope s 0 := by simpa [sampleSlope] using hs
  have hu' : s^2 < 1 := by nlinarith [mul_pos hs (sub_pos.mpr hu)]
  have t : 0 < s^2*(π/2) := by positivity
  have hsin := sin_pos_of_pos_of_lt_pi t (by nlinarith [mul_pos (sub_pos.mpr hu') pi_pos])
  have r : sampleSlope s (π/2)<0 := by
    simp only [sampleSlope,cos_pi_div_two,sin_pi_div_two,mul_zero,zero_sub,mul_one,mul_neg,neg_lt_zero]
    positivity
  obtain ⟨z,hz,eq⟩ := intermediate_value_Icc' (show (0:ℝ)≤π/2 by linarith [pi_pos])
    (show ContinuousOn (sampleSlope s) (Icc 0 (π/2)) by unfold sampleSlope; fun_prop)
    (show 0∈Icc (sampleSlope s (π/2)) (sampleSlope s 0) from ⟨r.le,l.le⟩)
  have hz0 : 0<z := lt_of_le_of_ne hz.1 (by rintro rfl; linarith)
  have hz1 : z<π/2 := lt_of_le_of_ne hz.2 (by rintro rfl; linarith)
  refine ⟨z,⟨⟨hz0,hz1⟩,eq,le_antisymm ?_ (sample_le_height s hz)⟩,?_⟩
  · simpa [eq] using height_le_tangent_error hs hu hz
  · intro y hy
    exact hm.injOn ⟨hy.1.1.le,hy.1.2.le⟩ hz (hy.2.1.trans eq.symm)

end OMA.PolarCutoff

open scoped BigOperators
open Finset
namespace OMA.PolarNumeric

/-- Rational real and imaginary parts of the next exponential series term and partial sum. -/
private def series (x : ℚ) : ℕ → (ℚ×ℚ)×(ℚ×ℚ)
  | 0 => ((1,0),(0,0))
  | n+1 =>
      let (t,T) := series x n
      (((-x*t.2)/(n+1), x*t.1/(n+1)), (T.1+t.1,T.2+t.2))

private def liftPair (p : ℚ×ℚ) : ℂ := ⟨p.1,p.2⟩

private theorem series_correct (x : ℚ) (n : ℕ) :
    liftPair (series x n).1 = ((x:ℂ)*Complex.I)^n / (n.factorial:ℂ) ∧
    liftPair (series x n).2 = ∑ m∈range n, ((x:ℂ)*Complex.I)^m/(m.factorial:ℂ) := by
  induction n with
  | zero => simp [series,liftPair]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    let t := (series x n).1
    let T := (series x n).2
    have split : series x n = (t,T) := rfl
    have step : liftPair (((-x*t.2)/(n+1)),x*t.1/(n+1)) =
        liftPair t * ((x:ℂ)*Complex.I) / ((n:ℂ)+1) := by
      have ez : (n:ℂ)+1 = ((n:ℝ)+1 : ℝ) := by norm_cast
      have ex : (x:ℂ) = ((x:ℝ):ℂ) := by norm_cast
      rw [ez,ex]
      apply Complex.ext
      · rw [Complex.div_ofReal_re,Complex.mul_re,Complex.mul_I_re,Complex.mul_I_im]
        simp [liftPair] <;> ring
      · rw [Complex.div_ofReal_im,Complex.mul_im,Complex.mul_I_re,Complex.mul_I_im]
        simp [liftPair] <;> ring
    have add : liftPair (T.1+t.1,T.2+t.2)=liftPair T+liftPair t := by
      apply Complex.ext <;> simp [liftPair]
    constructor
    · simp only [series,split,step]
      rw [show liftPair t = _ from ih.1,pow_succ,Nat.factorial_succ]
      push_cast
      simp only [div_eq_mul_inv,mul_inv_rev]
      ring
    · simp only [series,split,add]
      rw [show liftPair T = _ from ih.2,show liftPair t = _ from ih.1,Finset.sum_range_succ]

private theorem bounds (x : ℚ) (n : ℕ) (hx : 0 ≤ x) (h : x/(n+1) ≤ 1/2) :
    let T := (series x n).2
    let e := x^n/(n.factorial:ℚ)*2
    |Real.cos (x:ℝ) - (T.1:ℝ)| ≤ (e:ℝ) ∧ |Real.sin (x:ℝ) - (T.2:ℝ)| ≤ (e:ℝ) := by
  have ha : ‖(x:ℂ)*Complex.I‖ = (x:ℝ) := by
    rw [norm_mul,Complex.norm_I,mul_one]
    norm_cast
    simpa [abs_of_nonneg hx]
  have hb := Complex.exp_bound' (x := (x:ℂ)*Complex.I) (n:=n)
    (by rw [ha]; have h' : (↑(x / (n+1)) : ℝ) ≤ ((1/2:ℚ):ℝ) := Rat.cast_le.mpr h; push_cast at h' ⊢; exact h')
  rw [ha,←(series_correct x n).2] at hb
  have r := (Complex.abs_re_le_norm _).trans hb
  have i := (Complex.abs_im_le_norm _).trans hb
  have ex : (x:ℂ) = ((x:ℝ):ℂ) := by norm_cast
  rw [ex] at r i
  simp only [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.mul_I_re,Complex.mul_I_im,Complex.ofReal_re,Complex.ofReal_im,neg_zero,add_zero,zero_add] at r i
  simpa [liftPair] using And.intro r i

theorem trig_box (x a b c d : ℚ) (n : ℕ) (hx : 0≤x) (hn : x/(n+1)≤1/2)
    (h : let (C,S) := (series x n).2
         let e := x^n/(n.factorial:ℚ)*2
         a≤C-e ∧ C+e≤b ∧ c≤S-e ∧ S+e≤d) :
    (a:ℝ) ≤ Real.cos (x:ℝ) ∧ Real.cos (x:ℝ) ≤ (b:ℝ) ∧
    (c:ℝ) ≤ Real.sin (x:ℝ) ∧ Real.sin (x:ℝ) ≤ (d:ℝ) := by
  obtain ⟨hc,hs⟩ := bounds x n hx hn
  obtain ⟨L,R,l,r⟩ := h
  have C := abs_le.mp hc
  have S := abs_le.mp hs
  have L' := Rat.cast_le (K:=ℝ) |>.mpr L
  have R' := Rat.cast_le (K:=ℝ) |>.mpr R
  have l' := Rat.cast_le (K:=ℝ) |>.mpr l
  have r' := Rat.cast_le (K:=ℝ) |>.mpr r
  push_cast at L' R' l' r' C S
  exact ⟨by linarith [C.1],by linarith [C.2],by linarith [S.1],by linarith [S.2]⟩

end OMA.PolarNumeric

open Real Set
namespace OMA.PolarCutoff


set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem boxZ : (1489369405356536811847272182073/10000000000000000000000000000000) ≤ cos ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) ∧ cos ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) ≤ (744684702678268405923636091037/5000000000000000000000000000000) ∧ (2472116739435911984014186100693/2500000000000000000000000000000) ≤ sin ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) ∧ sin ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) ≤ (9888466957743647936056744402773/10000000000000000000000000000000) := by
  have h := OMA.PolarNumeric.trig_box (7106515955489378478141050348017/5000000000000000000000000000000) (1489369405356536811847272182073/10000000000000000000000000000000) (744684702678268405923636091037/5000000000000000000000000000000) (2472116739435911984014186100693/2500000000000000000000000000000) (9888466957743647936056744402773/10000000000000000000000000000000) 36 (by norm_num) (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at h
  exact h
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem boxL : (360733108943408240574462595127/400000000000000000000000000000) ≤ cos ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ) ∧ cos ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ) ≤ (281822741362037687948798902443/312500000000000000000000000000) ∧ (270053272160779505285163524967/625000000000000000000000000000) ≤ sin ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ) ∧ sin ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ) ≤ (4320852354572472084562616399473/10000000000000000000000000000000) := by
  have h := OMA.PolarNumeric.trig_box (8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000) (360733108943408240574462595127/400000000000000000000000000000) (281822741362037687948798902443/312500000000000000000000000000) (270053272160779505285163524967/625000000000000000000000000000) (4320852354572472084562616399473/10000000000000000000000000000000) 36 (by norm_num) (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at h
  exact h
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
private theorem boxU : (2254581930896301503590219056003/2500000000000000000000000000000) ≤ cos ((55850464910825881539406170752117315986142725069528646311686184974647095753/125000000000000000000000000000000000000000000000000000000000000000000000000):ℝ) ∧ cos ((55850464910825881539406170752117315986142725069528646311686184974647095753/125000000000000000000000000000000000000000000000000000000000000000000000000):ℝ) ≤ (9018327723585206014360876224013/10000000000000000000000000000000) ∧ (4320852354572472084564053733689/10000000000000000000000000000000) ≤ sin ((55850464910825881539406170752117315986142725069528646311686184974647095753/125000000000000000000000000000000000000000000000000000000000000000000000000):ℝ) ∧ sin ((55850464910825881539406170752117315986142725069528646311686184974647095753/125000000000000000000000000000000000000000000000000000000000000000000000000):ℝ) ≤ (432085235457247208456405373369/1000000000000000000000000000000) := by
  have h := OMA.PolarNumeric.trig_box (55850464910825881539406170752117315986142725069528646311686184974647095753/125000000000000000000000000000000000000000000000000000000000000000000000000) (2254581930896301503590219056003/2500000000000000000000000000000) (9018327723585206014360876224013/10000000000000000000000000000000) (4320852354572472084564053733689/10000000000000000000000000000000) (432085235457247208456405373369/1000000000000000000000000000000) 36 (by norm_num) (by norm_num) (by decide +kernel)
  norm_num only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] at h
  exact h
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 10000 in
/-- A rational enclosure of width 10⁻²² for the sharp threshold. -/
theorem threshold_decimal : height ((1121359895641843060721/2000000000000000000000):ℝ) < 1 ∧ 1 < height ((2803399739104607651803/5000000000000000000000):ℝ) := by
  obtain ⟨zcl,zcu,zsl,zsu⟩ := boxZ
  have hL : ((1121359895641843060721/2000000000000000000000):ℝ)^2*(7106515955489378478141050348017/5000000000000000000000000000000)=(8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num
  have hU : ((2803399739104607651803/5000000000000000000000):ℝ)^2*(7106515955489378478141050348017/5000000000000000000000000000000)=(55850464910825881539406170752117315986142725069528646311686184974647095753/125000000000000000000000000000000000000000000000000000000000000000000000000) := by norm_num
  obtain ⟨lcl,lcu,lsl,lsu⟩ := boxL
  obtain ⟨ucl,ucu,usl,usu⟩ := boxU
  have hz : ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ)∈Icc 0 (π/2) := ⟨by norm_num,by linarith [pi_gt_three]⟩
  have pl : (360733108943408240574462595127/400000000000000000000000000000)*(1489369405356536811847272182073/10000000000000000000000000000000) ≤ cos ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ)*cos ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) := mul_le_mul lcl zcl (by norm_num) (by linarith only [lcl])
  have pu : cos ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ)*cos ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) ≤ (281822741362037687948798902443/312500000000000000000000000000)*(744684702678268405923636091037/5000000000000000000000000000000) := mul_le_mul lcu zcu (by linarith only [zcl]) (by norm_num)
  have ql : (270053272160779505285163524967/625000000000000000000000000000)*(2472116739435911984014186100693/2500000000000000000000000000000) ≤ sin ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ)*sin ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) := mul_le_mul lsl zsl (by norm_num) (by linarith only [lsl])
  have qu : sin ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ)*sin ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) ≤ (4320852354572472084562616399473/10000000000000000000000000000000)*(9888466957743647936056744402773/10000000000000000000000000000000) := mul_le_mul lsu zsu (by linarith only [zsl]) (by norm_num)
  have fl : (360733108943408240574462595127/400000000000000000000000000000)*(2472116739435911984014186100693/2500000000000000000000000000000) ≤ cos ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ)*sin ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) := mul_le_mul lcl zsl (by norm_num) (by linarith only [lcl])
  have fu : cos ((8936074385732141046301799735542680692952516753865041952963474472896345297/20000000000000000000000000000000000000000000000000000000000000000000000000):ℝ)*sin ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) ≤ (281822741362037687948798902443/312500000000000000000000000000)*(9888466957743647936056744402773/10000000000000000000000000000000) := mul_le_mul lcu zsu (by linarith only [zsl]) (by norm_num)
  have gl : (2254581930896301503590219056003/2500000000000000000000000000000)*(2472116739435911984014186100693/2500000000000000000000000000000) ≤ cos ((55850464910825881539406170752117315986142725069528646311686184974647095753/125000000000000000000000000000000000000000000000000000000000000000000000000):ℝ)*sin ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) := mul_le_mul ucl zsl (by norm_num) (by linarith only [ucl])
  have gu : cos ((55850464910825881539406170752117315986142725069528646311686184974647095753/125000000000000000000000000000000000000000000000000000000000000000000000000):ℝ)*sin ((7106515955489378478141050348017/5000000000000000000000000000000):ℝ) ≤ (9018327723585206014360876224013/10000000000000000000000000000000)*(9888466957743647936056744402773/10000000000000000000000000000000) := mul_le_mul ucu zsu (by linarith only [zsl]) (by norm_num)
  have da : |sampleSlope ((1121359895641843060721/2000000000000000000000):ℝ) (7106515955489378478141050348017/5000000000000000000000000000000)| ≤ 1/(10:ℝ)^28 := by
    rw [sampleSlope,hL]
    apply abs_le.mpr
    constructor <;> linarith only [pl,pu,ql,qu]
  constructor
  · have hh := height_le_tangent_error (s:=((1121359895641843060721/2000000000000000000000):ℝ)) (by norm_num) (by norm_num) hz
    rw [sample,hL] at hh
    linarith only [hh,da,fu]
  · have hh := sample_le_height ((2803399739104607651803/5000000000000000000000):ℝ) hz
    rw [sample,hU] at hh
    linarith only [hh,gl]
end OMA.PolarCutoff

open Real Set
namespace OMA.PolarCutoff
open S_mse_3531282 DiskConstruction DiskObstruction

/-- Every disk containing an image whose reflected boundary distances dominate the polar ones
forces the polar scale to lie below the exact threshold. -/
theorem fits_of_reflected_distances {s a : ℝ} {F : R2 → R2} (hs : 0<s) (hu : s<1) (ha : 1<a)
    (hd : ∀ t : ℝ, dist (diskMap a 0 s (point t)) (diskMap a 0 s (point (-t))) ≤
      dist (F (point t)) (F (point (-t))))
    (hm : MapsTo F closedDisk closedDisk) : PolarFits s := by
  apply (global_iff_height hs hu).mpr
  by_contra! h
  obtain ⟨w,hw,atw,_⟩ := height_attained s
  have hwpos : 0<w := lt_of_le_of_ne hw.1 (by rintro rfl; simp [sample] at atw; linarith)
  let t := s^2*w
  have ht : 0<t := mul_pos (sq_pos_of_pos hs) hwpos
  have hh : s^2<1 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<s+1)]
  have ht' : t<π/2 := (mul_lt_of_lt_one_left hwpos hh).trans_le hw.2
  have ew : t/s^2=w := by dsimp [t]; field_simp
  have high := height_of_angle ha hs hu ht ht' (by rw [ew]; linarith [hw.2,pi_pos])
    (by rw [ew]; simpa [atw,sample,t] using h)
  have hc := PiLp.norm_apply_le (diskMap a 0 s (point t) - diskMap a 0 s (point (-t))) (1 : Fin 2)
  change ‖diskMap a 0 s (point t) 1-diskMap a 0 s (point (-t)) 1‖ ≤ _ at hc
  rw [Real.norm_eq_abs,vertical_reflection,← dist_eq_norm] at hc
  have diam := (hc.trans (hd t)).trans (diameter (hm (point_in_disk t)) (hm (point_in_disk (-t))))
  linarith [(abs_le.mp diam).2]

/-- An arbitrary radial change of phase and a pointwise radial expansion cannot extend the range
of scales. No differentiability or monotonicity of either radial function is needed. -/
theorem fits_of_radial_dilation {s a : ℝ} (hs : 0<s) (hu : s<1) (ha : 1<a)
    (dilate ψ : ℝ→ℝ) (d : R2) (hl : ∀ x∈closedDisk, 1≤dilate (radius a x))
    (hm : MapsTo (fun x => dilate (radius a x) • rotateImage (ψ (radius a x)) (diskMap a 0 s x) + d)
      closedDisk closedDisk) : PolarFits s := by
  apply fits_of_reflected_distances hs hu ha _ hm
  intro t
  rw [dist_add_right,reflected_radius,dist_eq_norm,dist_eq_norm,← smul_sub,norm_smul,
    ← dist_eq_norm,← dist_eq_norm,rotate_dist]
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [hl (point t) (point_in_disk t)] :
    0≤dilate (radius a (point t)))]
  exact le_mul_of_one_le_left (dist_nonneg) (hl _ (point_in_disk t))

end OMA.PolarCutoff

open Set Metric MeasureTheory Filter
open scoped Topology ENNReal
namespace OMA.DiskArea

/-- An injective area-preserving map of a closed disk into itself covers it. -/
theorem onto_of_injective {F : ℂ→ℂ} {a c : ℂ}
    {D : ℂ→ℂ→L[ℝ]ℂ} (hd : ∀ z∈closedBall a 1, HasFDerivAt F (D z) z)
    (hj : ∀ z∈closedBall a 1, |(D z).det|=1)
    (hi : InjOn F (closedBall a 1)) (hm : MapsTo F (closedBall a 1) (closedBall c 1)) :
    F '' closedBall a 1 = closedBall c 1 := by
  let S := F '' closedBall a 1
  have hc : ContinuousOn F (closedBall a 1) := fun z hz => (hd z hz).continuousAt.continuousWithinAt
  have hs : IsCompact S := (isCompact_closedBall a 1).image_of_continuousOn hc
  have ht : S ⊆ closedBall c 1 := hm.image_subset
  have eq := lintegral_abs_det_fderiv_eq_addHaar_image (μ:=volume) measurableSet_closedBall
    (fun z hz => (hd z hz).hasFDerivWithinAt) hi
  have inteq := setLIntegral_congr_fun (s:=closedBall a 1) (μ:=volume) measurableSet_closedBall
    (f:=fun z => ENNReal.ofReal |(D z).det|) (g:=fun _ => (1:ℝ≥0∞))
    (fun z hz => by simp [hj z hz])
  rw [inteq] at eq
  have vol : volume S = volume (closedBall c 1) := by
    change volume (F '' closedBall a 1) = _
    rw [← eq]
    simp
  have diff : volume (closedBall c 1 \ S)=0 := by
    rw [measure_sdiff ht hs.isClosed.measurableSet.nullMeasurableSet hs.measure_lt_top.ne,vol,tsub_self]
  have sub : ball c 1 ⊆ S := by
    intro z hz
    by_contra hn
    have hop : IsOpen (ball c 1 \ S) := isOpen_ball.sdiff hs.isClosed
    have p := hop.measure_pos (μ:=volume) (show (ball c 1 \ S).Nonempty from ⟨z,hz,hn⟩)
    have hsub : ball c 1 \ S ⊆ closedBall c 1 \ S := sdiff_subset_sdiff_left ball_subset_closedBall
    exact (not_lt_of_ge (measure_mono hsub)) (diff ▸ p)
  apply Subset.antisymm ht
  have cl := closure_minimal sub hs.isClosed
  rwa [closure_ball c (by norm_num : (1:ℝ)≠0)] at cl

/-- Near any source-boundary point, local injectivity and continuity send that point to the
target boundary when a compact disk is mapped bijectively onto a disk. -/
theorem boundary_of_onto {F : ℂ→ℂ} {a c z : ℂ} (hz : z∈sphere a 1)
    (hc : ContinuousOn F (closedBall a 1)) (hcz : ContinuousAt F z)
    (hi : InjOn F (closedBall a 1)) (hs : F '' closedBall a 1=closedBall c 1)
    {U : Set ℂ} (ho : IsOpen U) (hu : z∈U) (hl : InjOn F U) : F z∈sphere c 1 := by
  let K := closedBall a 1 \ U
  have hzD : z∈closedBall a 1 := sphere_subset_closedBall hz
  have hk : IsCompact K := (isCompact_closedBall a 1).of_isClosed_subset
    (isClosed_closedBall.sdiff ho) sdiff_subset
  have hFK := (hk.image_of_continuousOn (hc.mono (show K⊆closedBall a 1 from sdiff_subset))).isClosed
  have ex : F z ∉ F '' K := by
    rintro ⟨w,hw,eq⟩
    exact hw.2 ((hi hw.1 hzD eq).symm ▸ hu)
  have fz : F z∈closedBall c 1 := hs ▸ mem_image_of_mem F hzD
  rw [mem_sphere]
  apply le_antisymm fz
  by_contra! h
  have mem : ball c 1 \ (F '' K) ∈ 𝓝 (F z) := (isOpen_ball.sdiff hFK).mem_nhds ⟨h,ex⟩
  have pre := hcz.preimage_mem_nhds mem
  have nb : closedBall a 1 ∈ 𝓝 z := by
    filter_upwards [ho.mem_nhds hu,pre] with w hw hfw
    have inS : F w∈F '' closedBall a 1 := hs.symm ▸ ball_subset_closedBall hfw.1
    obtain ⟨u,hud,eu⟩ := inS
    have huu : u ∈ U := by
      by_contra hn
      exact hfw.2 ⟨u,⟨hud,hn⟩,eu⟩
    exact (hl huu hw eu) ▸ hud
  have int := mem_interior_iff_mem_nhds.mpr nb
  rw [interior_closedBall _ (by norm_num : (1:ℝ)≠0)] at int
  exact (ne_of_lt int) hz

/-- An injective smooth area-preserving map between unit disks takes every boundary point
to the target circle, including points where injectivity was only assumed on the closed disk. -/
theorem boundary_of_injective {F : ℂ→ℂ} {a c : ℂ} {D : ℂ→ℂ→L[ℝ]ℂ}
    (hd : ∀ z∈closedBall a 1, HasFDerivAt F (D z) z)
    (hj : ∀ z∈closedBall a 1, |(D z).det|=1)
    (hs : ∀ z∈sphere a 1, ContDiffAt ℝ 1 F z)
    (hi : InjOn F (closedBall a 1)) (hm : MapsTo F (closedBall a 1) (closedBall c 1)) :
    MapsTo F (sphere a 1) (sphere c 1) := by
  intro z hz
  have hzD := sphere_subset_closedBall hz
  have det : (D z).det ≠ 0 := by intro e; simpa [e] using hj z hzD
  have ker : (D z).ker=⊥ := by
    by_contra hn
    exact det (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have linj := LinearMap.ker_eq_bot.mp ker
  have surj := LinearMap.injective_iff_surjective.mp linj
  let e := ContinuousLinearEquiv.ofBijective (D z) ker (LinearMap.range_eq_top.mpr surj)
  have hd' : HasFDerivAt F (e : ℂ→L[ℝ]ℂ) z := hd z hzD
  let φ := (hs z hz).toOpenPartialHomeomorph F hd' (by norm_num)
  apply boundary_of_onto hz (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (hd z hzD).continuousAt hi (onto_of_injective hd hj hi hm) φ.open_source
    ((hs z hz).mem_toOpenPartialHomeomorph_source hd' (by norm_num))
  exact φ.injOn

end OMA.DiskArea

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant
private noncomputable def polar (r u : ℝ) : ℂ := ⟨r*cos u,r*sin u⟩

private theorem boundary_angle {a r : ℝ} (ha : 1<a) (hr : r∈Ioo (a-1) (a+1)) :
    ∃ u∈Ioo 0 (π/2), polar r u∈sphere (a:ℂ) 1 ∧ polar r (-u)∈sphere (a:ℂ) 1 ∧
      polar r u≠polar r (-u) := by
  have rp : 0<r := by linarith [hr.1]
  have ar : 0<2*a*r := mul_pos (by linarith) rp
  let v := (r^2+a^2-1)/(2*a*r)
  have vp : 0<v := div_pos (by nlinarith [sq_nonneg r,mul_pos (sub_pos.mpr ha) (by linarith : 0<a+1)]) ar
  have vl : v<1 := (div_lt_one ar).mpr (by nlinarith [mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)])
  let u := arccos v
  have eu : cos u=v := cos_arccos (by linarith) vl.le
  have eq : 2*a*r*cos u=r^2+a^2-1 := by rw [eu]; dsimp [v]; field_simp [rp.ne']
  have up : 0<u := arccos_pos.mpr vl
  have ul : u<π/2 := arccos_lt_pi_div_two.mpr vp
  have sph (t : ℝ) (et : cos t=cos u) : polar r t∈sphere (a:ℂ) 1 := by
    change dist (polar r t) (a:ℂ) = 1
    rw [Complex.dist_eq]
    have E := Complex.sq_norm (polar r t-(a:ℂ))
    simp [Complex.normSq_apply,polar] at E
    have q : ‖polar r t-(a:ℂ)‖^2=1 := by
      unfold polar
      rw [E]
      have eq' : 2*a*r*cos t=r^2+a^2-1 := et.symm ▸ eq
      linear_combination r^2*(cos_sq_add_sin_sq t) - eq'
    nlinarith [norm_nonneg (polar r t-(a:ℂ))]
  refine ⟨u,⟨up,ul⟩,sph u rfl,sph (-u) (cos_neg _),?_⟩
  intro h
  have e := congrArg Complex.im h
  have hsin := sin_pos_of_pos_of_lt_pi up (by linarith [pi_pos])
  simp [polar] at e
  nlinarith [mul_pos (show 0<r by linarith [hr.1]) hsin]

private theorem pair_axis {R p t : ℝ} {c : ℂ} (h : polar R (p+t) ≠ polar R (p-t))
    (h₁ : polar R (p+t)∈sphere c 1) (h₂ : polar R (p-t)∈sphere c 1) :
    c.re*sin p-c.im*cos p=0 := by
  have nt : sin t≠0 := by
    intro ht
    apply h
    apply Complex.ext <;> simp [polar,cos_add,cos_sub,sin_add,sin_sub,ht]
  have nr : R≠0 := by rintro rfl; apply h; simp [polar]
  have eq := congrArg (fun z : ℝ => z^2) (h₁.trans h₂.symm)
  change (dist _ _)^2=(dist _ _)^2 at eq
  simp only [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,
    Complex.sub_im,polar,cos_add,cos_sub,sin_add,sin_sub] at eq
  have ez : R*sin t*(c.re*sin p-c.im*cos p)=0 := by
    linear_combination eq/4
  exact (mul_eq_zero.mp ez).resolve_left (mul_ne_zero nr nt)

/-- A smooth injective area-preserving map of shifted disks with a radial twist and a fixed
angular multiplier has constant phase throughout the open radial interval. -/
theorem phase_is_constant {F : ℂ→ℂ} {a k : ℝ} {c : ℂ} {R ψ : ℝ→ℝ}
    (ha : 1<a) (hC : c≠0) (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1)))
    (hi : InjOn F (closedBall (a:ℂ) 1))
    (hb : MapsTo F (sphere (a:ℂ) 1) (sphere c 1))
    (hf : ∀ r∈Ioo (a-1) (a+1), ∀ u∈Ioo (-(π/2)) (π/2),
      polar r u∈sphere (a:ℂ) 1 → F (polar r u)=polar (R r) (ψ r+k*u)) :
    ∃ p, ∀ r∈Ioo (a-1) (a+1), ψ r=p := by
  have axis (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) : c.re*sin (ψ r)-c.im*cos (ψ r)=0 := by
    obtain ⟨u,hu,hu₁,hu₂,hn⟩ := boundary_angle ha hr
    have e₁ := hf r hr u ⟨by linarith [hu.1,pi_pos],hu.2⟩ hu₁
    have e₂ := hf r hr (-u) ⟨by linarith [hu.2],by linarith [hu.1,pi_pos]⟩ hu₂
    rw [mul_neg,← sub_eq_add_neg] at e₂
    apply pair_axis (R:=R r) (t:=k*u)
    · rw [← e₁,← e₂]
      exact fun he => hn (hi (sphere_subset_closedBall hu₁) (sphere_subset_closedBall hu₂) he)
    · rw [← e₁]; exact hb hu₁
    · rw [← e₂]; exact hb hu₂
  apply isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hψ
  intro r hr
  have ev : (fun x => c.re*sin (ψ x)-c.im*cos (ψ x)) =ᶠ[𝓝 r] (fun _ => 0) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) (fun x hx => axis x hx)
  have hψ' := (hψ.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
  have hd := ((hψ'.sin.const_mul c.re).sub (hψ'.cos.const_mul c.im)).deriv
  change deriv (fun x => c.re*sin (ψ x)-c.im*cos (ψ x)) r = _ at hd
  rw [ev.deriv_eq,deriv_const] at hd
  have dot : c.re*cos (ψ r)+c.im*sin (ψ r)≠0 := by
    intro h
    have c0 : c.re=0 := by
      linear_combination (sin (ψ r))*(axis r hr)+(cos (ψ r))*h-c.re*(cos_sq_add_sin_sq (ψ r))
    have c1 : c.im=0 := by
      linear_combination -(cos (ψ r))*(axis r hr)+(sin (ψ r))*h-c.im*(cos_sq_add_sin_sq (ψ r))
    exact hC (Complex.ext c0 c1)
  change deriv ψ r=0
  apply (mul_eq_zero.mp (show (c.re*cos (ψ r)+c.im*sin (ψ r))*deriv ψ r=0 by linarith [hd])).resolve_left dot

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant

private theorem radial_sample {c : ℂ} (hc : 1≤‖c‖) {t : ℝ} (ht : |t|≤1) :
    ∃ z∈closedBall c 1, ‖z‖=‖c‖+t := by
  let u := (‖c‖⁻¹:ℝ) • c
  have hp : 0 < ‖c‖ := by linarith
  have hu : ‖u‖=1 := by rw [show ‖u‖=‖(‖c‖⁻¹:ℝ)‖*‖c‖ from norm_smul _ _,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  have eq : ‖c‖ • u=c := by unfold u; rw [smul_smul,mul_inv_cancel₀ hp.ne',one_smul]
  refine ⟨(‖c‖+t) • u,?_,?_⟩
  · rw [mem_closedBall,dist_eq_norm,add_smul,eq,add_comm,add_sub_cancel_right,norm_smul,hu,mul_one,Real.norm_eq_abs]
    exact ht
  · rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg (by linarith [(abs_le.mp ht).1])]

/-- A bijection of shifted unit disks cannot multiply all distances to their polar origin
by a fixed factor other than one. -/
theorem radial_scale_eq_one {F : ℂ→ℂ} {a c : ℂ} {m : ℝ} (ha : 1 < ‖a‖) (hm : 0 < m)
    (onto : F '' closedBall a 1=closedBall c 1)
    (hr : ∀ z∈closedBall a 1, ‖F z‖=m*‖z‖) : m=1 := by
  have bounds {x d : ℂ} (hx : x∈closedBall d 1) : ‖d‖-1≤‖x‖ ∧ ‖x‖≤‖d‖+1 := by
    change dist x d≤1 at hx
    rw [dist_eq_norm] at hx
    constructor
    · linarith [norm_sub_norm_le d x, norm_sub_rev x d]
    · linarith [norm_sub_norm_le x d]
  have hc : 1 < ‖c‖ := by
    by_contra! h
    have hc0 : (0:ℂ)∈closedBall c 1 := by simpa using h
    rw [← onto] at hc0
    obtain ⟨z,hz,eq⟩ := hc0
    have pos := mul_pos hm (by linarith [(bounds hz).1] : 0 < ‖z‖)
    rw [← hr z hz,eq,norm_zero] at pos
    linarith
  have fwd {t : ℝ} (ht : |t|≤1) : ‖c‖-1≤ m*(‖a‖+t) ∧ m*(‖a‖+t)≤‖c‖+1 := by
    obtain ⟨z,hz,ez⟩ := radial_sample ha.le ht
    have b := bounds (show F z∈closedBall c 1 from onto ▸ mem_image_of_mem F hz)
    rwa [hr z hz,ez] at b
  have rev {t : ℝ} (ht : |t|≤1) : m*(‖a‖-1)≤‖c‖+t ∧ ‖c‖+t≤ m*(‖a‖+1) := by
    obtain ⟨w,hw,ew⟩ := radial_sample hc.le ht
    rw [← onto] at hw
    obtain ⟨z,hz,rfl⟩ := hw
    rw [hr z hz] at ew
    rw [← ew]
    exact ⟨mul_le_mul_of_nonneg_left (bounds hz).1 hm.le,mul_le_mul_of_nonneg_left (bounds hz).2 hm.le⟩
  linarith [(fwd (t:=1) (by norm_num)).2,(fwd (t:=-1) (by norm_num)).1,
    (rev (t:=-1) (by norm_num)).1,(rev (t:=1) (by norm_num)).2]

/-- The area and energy equations for a radial profile with constant angular phase
force it to be linear, with radial slope one of the two singular values. -/
theorem profile_is_linear {a k s : ℝ} {R : ℝ→ℝ} (ha : 1<a) (hk : 0<k) (hs : 0<s)
    (hp : ∀ r∈Ioo (a-1) (a+1), 0<R r) (hc : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hd : ∀ r∈Ioo (a-1) (a+1), deriv R r*(k*R r/r)=1)
    (he : ∀ r∈Ioo (a-1) (a+1), (deriv R r)^2+(k*R r/r)^2=s^2+(1/s)^2) :
    ∃ m : ℝ, (m=s ∨ m=1/s) ∧ ∀ r∈Ioo (a-1) (a+1), R r=m*r := by
  let I := Ioo (a-1) (a+1)
  let A := fun r => k*R r/r
  have haI : a∈I := ⟨by linarith,by linarith⟩
  have rp {r : ℝ} (hr : r∈I) : 0<r := by linarith [hr.1]
  have ap {r : ℝ} (hr : r∈I) : 0<A r := div_pos (mul_pos hk (hp r hr)) (rp hr)
  have dich (r : ℝ) (hr : r∈I) : A r=s ∨ A r=1/s := by
    have hh : deriv R r = 1/A r := (eq_div_iff (ap hr).ne').mpr (hd r hr)
    have ee := he r hr
    change (deriv R r)^2+(A r)^2=_ at ee
    rw [hh] at ee
    field_simp [hs.ne',(ap hr).ne'] at ee
    have ep : ((A r)^2-s^2)*((A r*s)^2-1)=0 := by linarith [ee]
    rcases mul_eq_zero.mp ep with e|e
    · left; nlinarith [ap hr]
    · right; apply (eq_div_iff hs.ne').mpr; nlinarith [mul_pos (ap hr) hs]
  have cont : ContinuousOn A I := (continuousOn_const.mul hc.continuousOn).div continuousOn_id (fun _ h => (rp h).ne')
  have sub : A '' I ⊆ {s,1/s} := by
    rintro _ ⟨r,hr,rfl⟩
    simpa using dich r hr
  have fin : (A '' I).Finite := ((Set.finite_singleton (1/s)).insert s).subset sub
  have sing := (isPreconnected_Ioo.image A cont).isDiscrete_iff_subsingleton.mp fin.isDiscrete
  have every (r : ℝ) (hr : r∈I) : A r=A a := sing (mem_image_of_mem A hr) (mem_image_of_mem A haI)
  let m := A a/k
  have eq (r : ℝ) (hr : r∈I) : R r=m*r := by
    have e := (div_eq_iff (rp hr).ne').mp (every r hr)
    dsimp [m]; field_simp [hk.ne']; linarith
  have near : R =ᶠ[𝓝 a] (fun r => m*r) := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds haI) eq
  have dm : deriv R a=m := by rw [near.deriv_eq]; simp
  have det := hd a haI
  change deriv R a*A a=1 at det
  rw [dm] at det
  refine ⟨m,?_,eq⟩
  rcases dich a haI with e|e
  · right; exact (eq_div_iff hs.ne').mpr (e ▸ det)
  · left; rw [e] at det; field_simp [hs.ne'] at det; linarith

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant

theorem norm_polar (r u : ℝ) : ‖polar r u‖=|r| := by
  have e : ‖polar r u‖^2=r^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    unfold polar
    linear_combination r^2*(cos_sq_add_sin_sq u)
  nlinarith [sq_abs r,norm_nonneg (polar r u),abs_nonneg r]

theorem arg_polar {r u : ℝ} (hr : 0<r) (hu : u∈Ioo (-(π/2)) (π/2)) :
    (polar r u).arg=u := by
  have E : polar r u=(r:ℂ)*(((Real.cos u:ℝ):ℂ)+((Real.sin u:ℝ):ℂ)*Complex.I) := by
    apply Complex.ext <;> simp [polar,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  rw [E]
  simpa only [← Complex.ofReal_cos,← Complex.ofReal_sin] using
    Complex.arg_mul_cos_add_sin_mul_I hr (show u∈Ioc (-π) π from ⟨by linarith [hu.1,pi_pos],by linarith [hu.2,pi_pos]⟩)

private theorem mk_deriv {f g : ℝ→ℝ} {a b x : ℝ} (hf : HasDerivAt f a x) (hg : HasDerivAt g b x) :
    HasDerivAt (fun t => (⟨f t,g t⟩:ℂ)) (⟨a,b⟩:ℂ) x := by
  simpa only [Complex.mk_eq_add_mul_I,Pi.add_def] using! hf.ofReal_comp.add (hg.ofReal_comp.mul_const Complex.I)

private theorem angular_deriv (r p k : ℝ) :
    HasDerivAt (fun t => polar r (p+k*t)) (Complex.I*polar (k*r) p) 0 := by
  have hu : HasDerivAt (fun t : ℝ => p+k*t) k 0 := by simpa using (hasDerivAt_id (0:ℝ)).const_mul k |>.const_add p
  have h := mk_deriv (hu.cos.const_mul r) (hu.sin.const_mul r)
  apply h.congr_deriv
  apply Complex.ext <;> simp [polar,Complex.mul_re,Complex.mul_im] <;> ring

private theorem polar_determinant (D : ℂ→L[ℝ]ℂ) :
    D.det = (D 1).re*(D Complex.I).im - (D Complex.I).re*(D 1).im := by
  change D.toLinearMap.det=_
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI,Complex.coe_basisOneI_repr]

/-- Differentiating radial and angular curves for a variable radial phase. -/
theorem variable_columns {F : ℂ→ℂ} {a k r : ℝ} {R ψ : ℝ→ℝ} {D : ℂ→L[ℝ]ℂ}
    (ha : 1<a) (hr : r∈Ioo (a-1) (a+1)) (hR : DifferentiableAt ℝ R r) (hψ : DifferentiableAt ℝ ψ r) (hD : HasFDerivAt F D (r:ℂ))
    (hf : ∀ t∈Ioo (a-1) (a+1), ∀ u∈Ioo (-(π/2)) (π/2),
      polar t u∈closedBall (a:ℂ) 1 → F (polar t u)=polar (R t) (ψ t+k*u)) :
    D 1=polar (deriv R r) (ψ r)+Complex.I*polar (R r*deriv ψ r) (ψ r) ∧ (r:ℝ) • D Complex.I=Complex.I*polar (k*R r) (ψ r) := by
  have h0 : (0:ℝ)∈Ioo (-(π/2)) (π/2) := ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  have po (t : ℝ) : polar t 0=(t:ℂ) := by apply Complex.ext <;> simp [polar]
  have axis {t : ℝ} (ht : t∈Ioo (a-1) (a+1)) : (t:ℂ)∈ball (a:ℂ) 1 := by
    rw [mem_ball,Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_lt.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have rad : (fun t : ℝ => F (t:ℂ)) =ᶠ[𝓝 r] (fun t => polar (R t) (ψ t)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    simpa [po] using hf t ht 0 h0 (by rw [po]; exact ball_subset_closedBall (axis ht))
  have hd := hD.comp_hasDerivAt r Complex.ofRealCLM.hasDerivAt
  have rd : HasDerivAt (fun t => polar (R t) (ψ t))
      (polar (deriv R r) (ψ r)+Complex.I*polar (R r*deriv ψ r) (ψ r)) r := by
    apply (mk_deriv (hR.hasDerivAt.mul hψ.hasDerivAt.cos) (hR.hasDerivAt.mul hψ.hasDerivAt.sin)).congr_deriv
    apply Complex.ext <;> simp [polar,Complex.mul_re,Complex.mul_im] <;> ring
  have hd' : HasDerivAt (fun t : ℝ => F (t:ℂ)) (D 1) r := hd
  refine ⟨hd'.unique (rd.congr_of_eventuallyEq rad),?_⟩
  have po' := (angular_deriv r 0 1)
  have circ : HasDerivAt (fun u => polar r u) (r • Complex.I) 0 := by
    simpa [po,Complex.real_smul,mul_comm] using po'
  have zin : polar r 0∈ball (a:ℂ) 1 := po r ▸ axis hr
  have nh := circ.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds zin)
  have ang : (fun u => F (polar r u)) =ᶠ[𝓝 0] (fun u => polar (R r) (ψ r+k*u)) := by
    filter_upwards [nh,isOpen_Ioo.mem_nhds h0] with u hu hi
    exact hf r hr u hi (ball_subset_closedBall hu)
  have hD' : HasFDerivAt F D (polar r 0) := po r ▸ hD
  have d₁ := hD'.comp_hasDerivAt 0 circ
  have eq := d₁.unique ((angular_deriv (R r) (ψ r) k).congr_of_eventuallyEq ang)
  rwa [map_smul] at eq


/-- The area equation determines the derivative of the positive radius independently of the twist. -/
theorem variable_area {D : ℂ→L[ℝ]ℂ} {r b A p v : ℝ} (hr : 0<r)
    (h₁ : D 1=polar b p+Complex.I*polar v p)
    (h₂ : (r:ℝ) • D Complex.I=Complex.I*polar (A*r) p) (hdet : D.det=1) :
    b*A=1 := by
  have e : D Complex.I=Complex.I*polar A p := by
    apply (smul_right_injective _ hr.ne')
    change r • D Complex.I=r • (Complex.I*polar A p)
    rw [h₂]
    apply Complex.ext <;> simp [polar,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring
  rw [polar_determinant,h₁,e] at hdet
  simp [polar,Complex.mul_re,Complex.mul_im] at hdet
  linear_combination hdet-b*A*(cos_sq_add_sin_sq p)

/-- At each point of the positive real axis, differentiating the radial and angular curves
gives both columns of the full real-linear differential. -/
theorem derivative_columns {F : ℂ→ℂ} {a k p r : ℝ} {R : ℝ→ℝ} {D : ℂ→L[ℝ]ℂ}
    (ha : 1<a) (hr : r∈Ioo (a-1) (a+1)) (hR : DifferentiableAt ℝ R r) (hD : HasFDerivAt F D (r:ℂ))
    (hf : ∀ t∈Ioo (a-1) (a+1), ∀ u∈Ioo (-(π/2)) (π/2),
      polar t u∈closedBall (a:ℂ) 1 → F (polar t u)=polar (R t) (p+k*u)) :
    D 1=polar (deriv R r) p ∧ (r:ℝ) • D Complex.I=Complex.I*polar (k*R r) p := by
  have hh := variable_columns (ψ:=fun _ => p) ha hr hR (differentiableAt_const p) hD hf
  have zero : polar 0 p=0 := by apply Complex.ext <;> simp [polar]
  simpa only [deriv_const,mul_zero,zero,add_zero] using hh

theorem equations_of_columns {D : ℂ→L[ℝ]ℂ} {r b A p s : ℝ} (hr : 0<r)
    (h₁ : D 1=polar b p) (h₂ : (r:ℝ) • D Complex.I=Complex.I*polar (A*r) p)
    (hdet : D.det=1) (hen : ‖D 1‖^2+‖D Complex.I‖^2=s^2+(1/s)^2) :
    b*A=1 ∧ b^2+A^2=s^2+(1/s)^2 := by
  have e : D Complex.I=Complex.I*polar A p := by
    apply (smul_right_injective _ hr.ne')
    change r • D Complex.I=r • (Complex.I*polar A p)
    rw [h₂]
    apply Complex.ext <;> simp [polar,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring
  rw [polar_determinant,h₁,e] at hdet
  simp [polar,Complex.mul_re,Complex.mul_im] at hdet
  rw [h₁,e,norm_mul,Complex.norm_I,one_mul,norm_polar,norm_polar,sq_abs,sq_abs] at hen
  exact ⟨by linear_combination hdet-b*A*(cos_sq_add_sin_sq p),hen⟩

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant

theorem all_radii {a : ℝ} (ha : 1<a) {z : ℂ} (hz : z∈closedBall (a:ℂ) 1) :
    ‖z‖∈Icc (a-1) (a+1) := by
  change dist z (a:ℂ) ≤ 1 at hz
  rw [dist_eq_norm] at hz
  have h := norm_sub_norm_le z (a:ℂ)
  have g := norm_sub_norm_le (a:ℂ) z
  rw [norm_sub_rev] at g
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<a)] at h g
  exact ⟨by linarith,by linarith⟩

/-- No smooth injective disk map with distinct constant singular values and determinant
one can have an equivariant polar expression about an exterior point. Both the radial
profile and the radial phase are arbitrary. -/
theorem no_injective_equivariant {F : ℂ→ℂ} {a k s : ℝ} {c : ℂ} {R ψ : ℝ→ℝ}
    {D : ℂ→ℂ→L[ℝ]ℂ} (ha : 1<a) (hk : 0<k) (hs : 0<s) (hu : s<1)
    (hR : ContinuousOn R (Icc (a-1) (a+1))) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1))) (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (hd : ∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z)
    (hdet : ∀ z∈closedBall (a:ℂ) 1, (D z).det=1)
    (hen : ∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2)
    (hsm : ∀ z∈sphere (a:ℂ) 1, ContDiffAt ℝ 1 F z)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg))
    (hm : MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)) :
    ¬ InjOn F (closedBall (a:ℂ) 1) := by
  intro hi
  have hj (z : ℂ) (hz : z∈closedBall (a:ℂ) 1) : |(D z).det|=1 := by rw [hdet z hz,abs_one]
  have onto := DiskArea.onto_of_injective hd hj hi hm
  have hb := DiskArea.boundary_of_injective hd hj hsm hi hm
  have normF (z : ℂ) (hz : z∈closedBall (a:ℂ) 1) : ‖F z‖=R ‖z‖ := by
    rw [hf z hz,norm_polar,abs_of_pos (hp _ (all_radii ha hz))]
  have hC : c≠0 := by
    rintro rfl
    have hz : (0:ℂ)∈F '' closedBall (a:ℂ) 1 := by rw [onto]; simp
    obtain ⟨z,hz,eq⟩ := hz
    have h := normF z hz
    rw [eq,norm_zero] at h
    linarith [hp _ (all_radii ha hz)]
  have repr (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) (u : ℝ) (hu : u∈Ioo (-(π/2)) (π/2))
      (hz : polar r u∈closedBall (a:ℂ) 1) :
      F (polar r u)=polar (R r) (ψ r+k*u) := by
    have rp : 0<r := by linarith [hr.1]
    rw [hf _ hz,norm_polar,abs_of_pos rp,arg_polar rp hu]
  obtain ⟨p,phase⟩ := phase_is_constant (R:=R) (k:=k) ha hC hψ hi hb
    (fun r hr u hu h => repr r hr u hu (sphere_subset_closedBall h))
  have jets (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) :
      deriv R r*(k*R r/r)=1 ∧ (deriv R r)^2+(k*R r/r)^2=s^2+(1/s)^2 := by
    have rp : 0<r := by linarith [hr.1]
    have hz : (r:ℂ)∈closedBall (a:ℂ) 1 := by
      rw [mem_closedBall,Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
    obtain ⟨j₁,j₂⟩ := derivative_columns ha hr (hR'.differentiableAt (isOpen_Ioo.mem_nhds hr))
      (hD:=hd (r:ℂ) hz) (k:=k) (p:=p) (fun t ht u hu hz => by rw [repr t ht u hu hz,phase t ht])
    apply equations_of_columns rp j₁ _ (hdet _ hz) (hen _ hz)
    rwa [div_mul_cancel₀ _ rp.ne']
  obtain ⟨m,hm',prof⟩ := profile_is_linear ha hk hs (fun t ht => hp t ⟨ht.1.le,ht.2.le⟩)
    hR' (fun t ht => (jets t ht).1) (fun t ht => (jets t ht).2)
  have eqon : EqOn R (fun t => m*t) (Ioo (a-1) (a+1)) := prof
  have ext : EqOn R (fun t => m*t) (Icc (a-1) (a+1)) := by
    apply eqon.of_subset_closure hR (by fun_prop) Ioo_subset_Icc_self
    rw [closure_Ioo (by linarith : a-1≠a+1)]
  have hapos : 1 < ‖(a:ℂ)‖ := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<a)] using ha
  have mp : 0 < m := by rcases hm' with h|h <;> rw [h] <;> positivity
  have one := radial_scale_eq_one hapos mp onto (fun z hz => (normF z hz).trans (ext (all_radii ha hz)))
  rcases hm' with h|h
  · linarith
  · rw [one] at h
    field_simp [hs.ne'] at h
    linarith
end OMA.Equivariant


namespace OMA.PolarCutoff

/-- The critical singular value lies in this open interval of width one part in 10²². -/
theorem critical_value_bounds {v : ℝ} (hv : v∈Set.Icc (14/25) (561/1000)) (eq : height v=1) :
    0.5606799478209215303605 < v ∧ v < 0.5606799478209215303606 := by
  obtain ⟨hl,hu⟩ := threshold_decimal
  have l : (0.5606799478209215303605:ℝ)∈Set.Icc (14/25) (561/1000) := ⟨by norm_num,by norm_num⟩
  have u : (0.5606799478209215303606:ℝ)∈Set.Icc (14/25) (561/1000) := ⟨by norm_num,by norm_num⟩
  constructor
  · apply (height_strictMono.lt_iff_lt l hv).mp
    rw [eq]
    rw [show (0.5606799478209215303605:ℝ)=1121359895641843060721/2000000000000000000000 by norm_num]
    exact hl
  · apply (height_strictMono.lt_iff_lt hv u).mp
    rw [eq]
    rw [show (0.5606799478209215303606:ℝ)=2803399739104607651803/5000000000000000000000 by norm_num]
    exact hu

end OMA.PolarCutoff

open Real Set Metric Filter
namespace OMA.Equivariant

private theorem as_polar (z : ℂ) : polar ‖z‖ z.arg=z := by
  apply Complex.ext
  · exact Complex.norm_mul_cos_arg z
  · exact Complex.norm_mul_sin_arg z

private theorem polar_arg_wide {v : ℝ} (hv : v∈Ioc (-π) π) : (polar 1 v).arg=v := by
  have E : polar 1 v = ((Real.cos v:ℝ):ℂ)+((Real.sin v:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [polar,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  rw [E]
  simpa only [← Complex.ofReal_cos,← Complex.ofReal_sin] using Complex.arg_cos_add_sin_mul_I hv

private theorem polar_add (r p t : ℝ) : polar r (p+t)=polar r p*polar 1 t := by
  apply Complex.ext <;> simp [polar,Complex.mul_re,Complex.mul_im,cos_add,sin_add] <;> ring

/-- The polar angles visible from an exterior origin form an interval of half-width arcsin(1/a). -/
theorem angle_aperture {a : ℝ} (ha : 1<a) {z : ℂ} (hz : z∈closedBall (a:ℂ) 1) :
    |z.arg|≤arcsin (1/a) := by
  have ap : 0<a := by linarith
  change dist z (a:ℂ)≤1 at hz
  rw [dist_eq_norm] at hz
  have hr := Complex.abs_re_le_norm (z-(a:ℂ))
  simp only [Complex.sub_re,Complex.ofReal_re] at hr
  have xpos : 0<z.re := by linarith [(abs_le.mp (hr.trans hz)).1]
  have angle := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl xpos))
  have b := (sq_le_sq₀ (norm_nonneg (z-(a:ℂ))) (by norm_num : (0:ℝ)≤1)).mpr hz
  rw [Complex.sq_norm,Complex.normSq_apply] at b
  simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,one_pow] at b
  rw [← Complex.norm_mul_cos_arg z,← Complex.norm_mul_sin_arg z] at b
  have small : (a*sin z.arg)^2 ≤ 1 := by
    have eq : (‖z‖*cos z.arg-a)^2+(‖z‖*sin z.arg)^2 = (‖z‖-a*cos z.arg)^2+(a*sin z.arg)^2 := by
      linear_combination (‖z‖^2-a^2)*(cos_sq_add_sin_sq z.arg)
    nlinarith only [b,eq,sq_nonneg (‖z‖-a*cos z.arg)]
  have smax : sin z.arg ≤ 1/a := (le_div_iff₀ ap).mpr (by nlinarith [sq_nonneg (a*sin z.arg-1)])
  have smin : -(1/a) ≤ sin z.arg := by
    rw [← neg_div,div_le_iff₀ ap]
    nlinarith [sq_nonneg (a*sin z.arg+1)]
  have l := arcsin_le_arcsin smin
  have u := arcsin_le_arcsin smax
  rw [arcsin_neg,arcsin_sin angle.1.le angle.2.le] at l
  rw [arcsin_sin angle.1.le angle.2.le] at u
  exact abs_le.mpr ⟨l,u⟩

/-- Before the image angular interval can wrap once around its polar origin, an increasing
positive radial profile makes the equivariant map injective. -/
theorem inj_of_narrow_signed {F : ℂ→ℂ} {a k : ℝ} {R ψ : ℝ→ℝ} (ha : 1<a) (hk : k≠0)
    (narrow : |k| * arcsin (1/a)<π) (hR : InjOn R (Icc (a-1) (a+1)))
    (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (radii : ∀ z∈closedBall (a:ℂ) 1, ‖z‖∈Icc (a-1) (a+1))
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg)) :
    InjOn F (closedBall (a:ℂ) 1) := by
  intro z hz w hw eq
  have e := congrArg norm eq
  rw [hf z hz,hf w hw,norm_polar,norm_polar,abs_of_pos (hp _ (radii _ hz)),abs_of_pos (hp _ (radii _ hw))] at e
  have er := hR (radii z hz) (radii w hw) e
  rw [hf z hz,hf w hw,er,polar_add,polar_add] at eq
  have nz : polar (R ‖w‖) (ψ ‖w‖)≠0 := by
    apply norm_pos_iff.mp
    rw [norm_polar,abs_of_pos (hp _ (radii _ hw))]
    exact hp _ (radii _ hw)
  have ea := mul_left_cancel₀ nz eq
  have wide {y : ℂ} (hy : y∈closedBall (a:ℂ) 1) : k*y.arg∈Ioc (-π) π := by
    have q := mul_le_mul_of_nonneg_left (angle_aperture ha hy) (abs_nonneg k)
    rw [← abs_mul] at q
    exact ⟨(abs_lt.mp (q.trans_lt narrow)).1,(abs_lt.mp (q.trans_lt narrow)).2.le⟩
  have ea' := congrArg Complex.arg ea
  rw [polar_arg_wide (wide hz),polar_arg_wide (wide hw)] at ea'
  have eqarg : z.arg=w.arg := mul_left_cancel₀ hk ea'
  rw [← as_polar z,er,eqarg,as_polar]
/-- Before the image angular interval can wrap once around its polar origin, an increasing
positive radial profile makes the equivariant map injective. -/
theorem inj_of_narrow_angles {F : ℂ→ℂ} {a k : ℝ} {R ψ : ℝ→ℝ} (ha : 1<a) (hk : 0<k)
    (narrow : k*arcsin (1/a)<π) (hR : StrictMonoOn R (Icc (a-1) (a+1)))
    (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (radii : ∀ z∈closedBall (a:ℂ) 1, ‖z‖∈Icc (a-1) (a+1))
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg)) :
    InjOn F (closedBall (a:ℂ) 1) := by
  apply inj_of_narrow_signed ha hk.ne' _ hR.injOn hp radii hf
  simpa only [abs_of_pos hk] using narrow

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant

private theorem angular_bounds {D : ℂ→L[ℝ]ℂ} {r b A p v s : ℝ} (hr : 0<r) (ha : 0<A) (hs : 0<s) (hu : s<1)
    (h₁ : D 1=polar b p+Complex.I*polar v p)
    (h₂ : (r:ℝ) • D Complex.I=Complex.I*polar (A*r) p) (hdet : D.det=1)
    (hen : ‖D 1‖^2+‖D Complex.I‖^2=s^2+(1/s)^2) :
    b*A=1 ∧ s≤A ∧ A≤1/s := by
  have det := variable_area hr h₁ h₂ hdet
  have e : D Complex.I=Complex.I*polar A p := by
    apply (smul_right_injective _ hr.ne')
    change r • D Complex.I=r • (Complex.I*polar A p)
    rw [h₂]
    apply Complex.ext <;> simp [polar,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring
  have normcol : ‖polar b p+Complex.I*polar v p‖^2=b^2+v^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [polar,Complex.mul_re,Complex.mul_im]
    linear_combination (b^2+v^2)*(cos_sq_add_sin_sq p)
  rw [h₁,normcol,e,norm_mul,Complex.norm_I,one_mul,norm_polar,sq_abs] at hen
  have be : b=1/A := (eq_div_iff ha.ne').mpr det
  rw [be] at hen
  field_simp [hs.ne',ha.ne'] at hen
  have prod : ((A*s)^2-1)*(A^2-s^2) ≤ 0 := by
    nlinarith only [hen,sq_nonneg (A*s*v)]
  have sinv : s<1/s := (lt_div_iff₀ hs).mpr (by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<s+1)])
  refine ⟨det,?_,?_⟩
  · by_contra! h
    have mulsm : A*s<1 := (lt_div_iff₀ hs).mp (h.trans sinv)
    have z := mul_pos_of_neg_of_neg (show (A*s)^2-1<0 by nlinarith [mul_pos (sub_pos.mpr mulsm) (by positivity : 0<A*s+1)])
      (show A^2-s^2<0 by nlinarith [mul_pos (sub_pos.mpr h) (by positivity : 0<s+A)])
    linarith
  · by_contra! h
    have mulhi : 1<A*s := (div_lt_iff₀ hs).mp h
    have z := mul_pos (show 0<(A*s)^2-1 by nlinarith [mul_pos (sub_pos.mpr mulhi) (by positivity : 0<A*s+1)])
      (show 0<A^2-s^2 by nlinarith [mul_pos (sub_pos.mpr (sinv.trans h)) (by positivity : 0<A+s)])
    linarith

/-- The area and energy identities force a constant in R(r)^2-r^2/k and bound the
tangential stretch at both boundary radii. -/
theorem radial_invariant {F : ℂ→ℂ} {a k s : ℝ} {R ψ : ℝ→ℝ} {D : ℂ→ℂ→L[ℝ]ℂ}
    (ha : 1<a) (hk : 0<k) (hs : 0<s) (hu : s<1)
    (hR : ContinuousOn R (Icc (a-1) (a+1))) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1))) (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (hd : ∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z)
    (hdet : ∀ z∈closedBall (a:ℂ) 1, (D z).det=1)
    (hen : ∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg)) :
    ∃ B, ∀ r∈Icc (a-1) (a+1), (R r)^2=r^2/k+B ∧ s*r≤k*R r ∧ k*R r≤r/s := by
  have local_eq (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) :
      deriv R r*(k*R r/r)=1 ∧ s ≤ k*R r/r ∧ k*R r/r ≤ 1/s := by
    have rp : 0<r := by linarith [hr.1]
    have hz : (r:ℂ)∈closedBall (a:ℂ) 1 := by
      rw [mem_closedBall,Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
    obtain ⟨j₁,j₂⟩ := variable_columns ha hr (hR'.differentiableAt (isOpen_Ioo.mem_nhds hr))
      (hψ.differentiableAt (isOpen_Ioo.mem_nhds hr)) (hd (r:ℂ) hz) (k:=k)
      (fun t ht u hu hz => by
        have tp : 0<t := by linarith [ht.1]
        rw [hf _ hz,norm_polar,abs_of_pos tp,arg_polar tp hu])
    apply angular_bounds rp (div_pos (mul_pos hk (hp _ ⟨hr.1.le,hr.2.le⟩)) rp) hs hu j₁ _ (hdet _ hz) (hen _ hz)
    rwa [div_mul_cancel₀ _ rp.ne']
  let f := fun r => (R r)^2-r^2/k
  have zder (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) : deriv f r=0 := by
    have h := (local_eq r hr).1
    have rp : 0<r := by linarith [hr.1]
    field_simp [rp.ne'] at h
    have d := (((hR'.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.pow 2).sub (((hasDerivAt_id r).pow 2).div_const k)).deriv
    change deriv f r=_ at d
    rw [d]
    simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,id_eq]
    field_simp [hk.ne']
    linarith
  have hfd : DifferentiableOn ℝ f (Ioo (a-1) (a+1)) := by dsimp [f]; fun_prop
  obtain ⟨B,hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hfd zder
  have close : closure (Ioo (a-1) (a+1))=Icc (a-1) (a+1) := closure_Ioo (by linarith)
  have fconst : EqOn f (fun _ => B) (Icc (a-1) (a+1)) := by
    apply (show EqOn f (fun _ => B) (Ioo (a-1) (a+1)) from hB).of_subset_closure (by dsimp [f]; fun_prop) continuousOn_const Ioo_subset_Icc_self
    rw [close]
  have low : ∀ r∈Ioo (a-1) (a+1), s*r≤k*R r := by
    intro r hr
    exact (le_div_iff₀ (by linarith [hr.1])).mp (local_eq r hr).2.1
  have upper : ∀ r∈Ioo (a-1) (a+1), k*R r≤r/s := by
    intro r hr
    have x := (div_le_iff₀ (by linarith [hr.1])).mp (local_eq r hr).2.2
    simpa [div_eq_mul_inv,mul_comm] using x
  have extend {g h : ℝ→ℝ} (hg : ContinuousOn g (Icc (a-1) (a+1)))
      (hh : ContinuousOn h (Icc (a-1) (a+1))) (ineq : ∀ r∈Ioo (a-1) (a+1),g r≤h r) :
      ∀ r∈Icc (a-1) (a+1),g r≤h r := by
    have cl := closure_minimal (s:=(Ioo (a-1) (a+1))) (t:={r∈Icc (a-1) (a+1) | g r≤h r})
      (fun r hr => ⟨⟨hr.1.le,hr.2.le⟩,ineq r hr⟩) (isClosed_Icc.isClosed_le hg hh)
    rw [close] at cl
    exact fun r hr => (cl hr).2
  refine ⟨B,fun r hr => ⟨?_,extend (by fun_prop) (by fun_prop) low r hr,extend (by fun_prop) (by fun_prop) upper r hr⟩⟩
  have ee := fconst hr
  change (R r)^2-r^2/k=B at ee
  linarith

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant
/-- Every admissible equivariant map must turn through a complete circle. -/
theorem must_wrap {F : ℂ→ℂ} {a k s : ℝ} {c : ℂ} {R ψ : ℝ→ℝ}
    {D : ℂ→ℂ→L[ℝ]ℂ} (ha : 1<a) (hk : 0<k) (hs : 0<s) (hu : s<1)
    (hR : ContinuousOn R (Icc (a-1) (a+1))) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1))) (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (hd : ∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z)
    (hdet : ∀ z∈closedBall (a:ℂ) 1, (D z).det=1)
    (hen : ∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2)
    (hsm : ∀ z∈sphere (a:ℂ) 1, ContDiffAt ℝ 1 F z)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg))
    (hm : MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)) :
    π ≤ k*arcsin (1/a) ∧ 2<k := by
  obtain ⟨B,hB⟩ := radial_invariant ha hk hs hu hR hR' hψ hp hd hdet hen hf
  have mono : StrictMonoOn R (Icc (a-1) (a+1)) := by
    intro r hr t ht rt
    have rp : 0≤r := by linarith [hr.1]
    have inc := div_lt_div_of_pos_right ((sq_lt_sq₀ rp (rp.trans rt.le)).mpr rt) hk
    apply (sq_lt_sq₀ (hp r hr).le (hp t ht).le).mp
    rw [(hB _ hr).1,(hB _ ht).1]
    linarith
  have noinj := no_injective_equivariant ha hk hs hu hR hR' hψ hp hd hdet hen hsm hf hm
  have wind : π ≤ k*arcsin (1/a) := by
    by_contra! h
    exact noinj (inj_of_narrow_angles ha hk h mono hp (fun _ hz => all_radii ha hz) hf)
  have asin := arcsin_lt_pi_div_two.mpr ((div_lt_one (show 0<a by linarith)).mpr ha)
  have prod := mul_lt_mul_of_pos_left asin hk
  refine ⟨wind,?_⟩
  by_contra! small
  nlinarith [mul_le_mul_of_nonneg_right small pi_pos.le]

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant
/-- Every solution in the exterior equivariant class satisfies these restrictions on its
center, angular multiplier and smaller singular value. -/
theorem scale_range {F : ℂ→ℂ} {a k s : ℝ} {c : ℂ} {R ψ : ℝ→ℝ}
    {D : ℂ→ℂ→L[ℝ]ℂ} (ha : 1<a) (hk : 0<k) (hs : 0<s) (hu : s<1)
    (hR : ContinuousOn R (Icc (a-1) (a+1))) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1))) (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (hd : ∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z)
    (hdet : ∀ z∈closedBall (a:ℂ) 1, (D z).det=1)
    (hen : ∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2)
    (hsm : ∀ z∈sphere (a:ℂ) 1, ContDiffAt ℝ 1 F z)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg))
    (hm : MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)) :
    2*a≤k ∧ 4*a*k*s^2+s^4*(a-1)^2≤(a+1)^2 ∧ s^2<1/2 := by
  have ap : 0<a := by linarith
  have wind := (must_wrap ha hk hs hu hR hR' hψ hp hd hdet hen hsm hf hm).1
  obtain ⟨B,hB⟩ := radial_invariant ha hk hs hu hR hR' hψ hp hd hdet hen hf
  have ainv : (1:ℝ)/a≤1 := (div_le_one ap).mpr ha.le
  have anz : 0≤(1:ℝ)/a := by positivity
  have bound := mul_le_sin (arcsin_nonneg.mpr anz) (arcsin_le_pi_div_two (1/a))
  rw [sin_arcsin (by linarith) ainv] at bound
  field_simp [pi_pos.ne',ap.ne'] at bound
  have kaw : 2*a≤k := by
    have e₁ := mul_le_mul_of_nonneg_left wind (by positivity : 0≤2*a)
    have e₂ := mul_le_mul_of_nonneg_left bound hk.le
    apply (le_of_mul_le_mul_right (a:=π) _ pi_pos)
    linarith
  have lo : a-1∈Icc (a-1) (a+1) := ⟨le_rfl,by linarith⟩
  have hi : a+1∈Icc (a-1) (a+1) := ⟨by linarith,le_rfl⟩
  have E : ((R (a+1))^2-(R (a-1))^2)*k=4*a := by
    rw [(hB _ hi).1,(hB _ lo).1]
    field_simp [hk.ne']
    ring
  have L := (sq_le_sq₀ (mul_nonneg hs.le (by linarith : 0≤a-1)) (mul_nonneg hk.le (hp _ lo).le)).mpr (hB _ lo).2.1
  have U₁ := (le_div_iff₀ hs).mp (hB _ hi).2.2
  have U := (sq_le_sq₀ (mul_nonneg (mul_nonneg hk.le (hp _ hi).le) hs.le) (by linarith : 0≤a+1)).mpr U₁
  have exactB : 4*a*k*s^2+s^4*(a-1)^2≤(a+1)^2 := by
    calc
      _ ≤ 4*a*k*s^2+(k*R (a-1))^2*s^2 := by nlinarith only [mul_le_mul_of_nonneg_right L (sq_nonneg s)]
      _ = (k*R (a+1)*s)^2 := by linear_combination -k*s^2*E
      _ ≤ _ := U
  refine ⟨kaw,exactB,?_⟩
  by_contra! h
  have q₁ := mul_le_mul_of_nonneg_left kaw (by positivity : 0≤4*a*s^2)
  have q₂ := mul_le_mul_of_nonneg_left h (by positivity : 0≤8*a^2)
  nlinarith only [q₁,q₂,exactB,mul_nonneg (pow_nonneg hs.le 4) (sq_nonneg (a-1)),mul_pos (sub_pos.mpr ha) (by linarith : 0<3*a+1)]

end OMA.Equivariant

open Real Set
namespace OMA.PolarCutoff

/-- The stationary angle at the threshold lies strictly between 1.4 and 1.45 radians. -/
theorem peak_angle_bounds {v w : ℝ} (vl : 14/25≤v) (vh : v≤561/1000)
    (hw : w∈Ioo 0 (π/2)) (critical : sampleSlope v w=0) :
    7/5<w ∧ w<29/20 := by
  have vp : 0<v := by linarith
  have vq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤14/25) vp.le).mpr vl
  have vQ := (sq_le_sq₀ vp.le (by norm_num : (0:ℝ)≤561/1000)).mpr vh
  have wx := mul_pos (sq_pos_of_pos vp) hw.1
  have ur : w<315/200 := by linarith [hw.2,pi_lt_d2]
  have xh : v^2*w≤1/2 := by
    nlinarith only [mul_le_mul vQ ur.le hw.1.le (by norm_num)]
  have sx : 0≤ sin (v^2*w) := sin_nonneg_of_nonneg_of_le_pi wx.le (by linarith [pi_gt_three])
  have sw : 0≤ sin w := sin_nonneg_of_nonneg_of_le_pi hw.1.le (by linarith [pi_pos,hw.2])
  have cw : 0≤cos w := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos,hw.1],hw.2⟩).le
  have cx : 0≤cos (v^2*w) := (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩).le
  have eq : cos (v^2*w)*cos w = v^2*(sin (v^2*w)*sin w) := by
    unfold sampleSlope at critical
    rcases mul_eq_zero.mp critical with h|h
    · nlinarith
    · linarith
  constructor
  · by_contra! h
    have ub : v^2*w≤45/100 := by nlinarith only [mul_le_mul vQ h hw.1.le (by norm_num)]
    have cb : 89/100≤cos (v^2*w) := by
      nlinarith only [one_sub_sq_div_two_le_cos (x:=v^2*w),(sq_le_sq₀ wx.le (by norm_num : (0:ℝ)≤45/100)).mpr ub]
    have cc : 165/1000≤cos w := by
      have hh := cos_le_cos_of_nonneg_of_le_pi hw.1.le (by linarith [pi_gt_three] : (7/5:ℝ)≤π) h
      have e : (0:ℝ)≤π/2-7/5 := by linarith [pi_gt_d2]
      have f : π/2-7/5≤18/100 := by linarith [pi_lt_d2]
      have g := sin_ge_sub_cube e
      rw [sin_pi_div_two_sub] at g
      nlinarith [pow_le_pow_left₀ e f 3,pi_gt_d2]
    have rr := mul_le_mul vQ ((mul_le_mul (Real.sin_le wx.le |>.trans ub) (sin_le_one w) sw (by norm_num)))
      (mul_nonneg sx sw) (by norm_num)
    nlinarith only [eq,mul_le_mul cb cc (by norm_num) cx,rr]
  · by_contra! h
    have wc : cos w≤125/1000 := by
      have hh := Real.sin_le (x:=π/2-w) (by linarith [hw.2])
      rw [sin_pi_div_two_sub] at hh
      linarith [pi_lt_d2]
    have ws : 98/100≤ sin w := by
      have h := (sq_le_sq₀ cw (by norm_num : (0:ℝ)≤125/1000)).mpr wc
      by_contra! q
      nlinarith [sin_sq_add_cos_sq w,(sq_le_sq₀ sw (by norm_num : (0:ℝ)≤98/100)).mpr q.le]
    have xl : 45/100≤v^2*w := by
      nlinarith only [mul_le_mul vq h (by norm_num) (sq_nonneg v)]
    have sl : 42/100≤ sin (v^2*w) := by
      nlinarith only [xl,sin_ge_sub_cube wx.le,pow_le_pow_left₀ wx.le xh 3]
    have low := mul_le_mul vq (mul_le_mul sl ws (by norm_num) sx) (by norm_num) (sq_nonneg v)
    have top := mul_le_mul (cos_le_one (v^2*w)) wc cw (by norm_num)
    nlinarith only [eq,top,low]

end OMA.PolarCutoff

open Real Set
namespace OMA.Equivariant

theorem center_bound {a k s : ℝ} (ha : 1<a) (hs : 14/25 ≤ s) (hk : 2*a≤k)
    (energy : 4*a*k*s^2≤(a+1)^2) (wind : π≤k*arcsin (1/a)) : a<3/2 := by
  have ap : 0<a := by linarith
  have sp : 0<s := by linarith
  have sq := (sq_le_sq₀ (by norm_num : (0:ℝ)≤14/25) sp.le).mpr hs
  have b : a<7/4 := by
    by_contra! h
    have r := (sq_le_sq₀ (by linarith : 0≤a+1) (by positivity : 0≤(11/7:ℝ)*a)).mpr (by linarith)
    nlinarith only [energy,r,mul_le_mul_of_nonneg_left sq (by positivity : 0≤8*a^2),
      mul_le_mul_of_nonneg_left hk (by positivity : 0≤4*a*s^2),sq_pos_of_pos ap]
  have kp : 0<k := by linarith
  have cc : (a+1)^2≤(4+(3/4:ℝ)^2)*a := by
    have t := (sq_le_sq₀ (by linarith : 0≤a-1) (by norm_num : (0:ℝ)≤3/4)).mpr (show a-1≤3/4 by linarith)
    nlinarith
  have K : k<4 := by
    by_contra! h
    have kl := mul_le_mul h sq (sq_nonneg _) kp.le
    nlinarith only [energy,cc,mul_le_mul_of_nonneg_left kl (by positivity : 0≤4*a),ap]
  by_contra! big
  have ia : 1/a≤2/3 := (div_le_iff₀ ap).mpr (by linarith)
  have st : 2/3≤ sin (3/4:ℝ) := by linarith [sin_ge_sub_cube (by norm_num : (0:ℝ)≤3/4)]
  have arc := arcsin_le_arcsin (ia.trans st)
  rw [arcsin_sin (by linarith [pi_pos]) (by linarith [pi_gt_three])] at arc
  have asc := arcsin_nonneg.mpr (one_div_nonneg.mpr ap.le)
  nlinarith only [wind,pi_gt_three,mul_le_mul K.le arc asc (by norm_num)]

theorem peak_trig_bounds {w : ℝ} (wl : 7/5≤w) (wh : w≤29/20) :
    0≤cos w ∧ cos w≤18/100 ∧ 98/100 ≤ sin w := by
  have e : 0≤π/2-w := by linarith [pi_gt_three]
  have f : π/2-w≤18/100 := by linarith [pi_lt_d2]
  have c := Real.sin_le e
  have s := one_sub_sq_div_two_le_cos (x:=π/2-w)
  rw [sin_pi_div_two_sub] at c
  rw [cos_pi_div_two_sub] at s
  exact ⟨cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith⟩,by linarith,
    by nlinarith [(sq_le_sq₀ e (by norm_num : (0:ℝ)≤18/100)).mpr f]⟩

/-- The nonzero displacement of the exterior center increases the normalized reflected
height even after the corresponding loss in angle. -/
theorem angle_compensation {a k w : ℝ} (ha : 1<a) (hau : a<3/2) (hk : 2≤k)
    (wl : 7/5≤w) (wh : w≤29/20) :
    let b := (a-1)/(a+1); let t := w/k
    sin w < (1+b)*sin (w-k*arctan (b*tan t)) := by
  let b := (a-1)/(a+1)
  let t := w/k
  let y := k*arctan (b*tan t)
  change sin w < (1+b)*sin (w-y)
  have kp : 0<k := by linarith
  have ap : 0<a+1 := by linarith
  have bp : 0<b := div_pos (by linarith) ap
  have bu : b<1/5 := (div_lt_iff₀ ap).mpr (by linarith)
  have tp : 0<t := div_pos (by linarith) kp
  have tu : t≤29/40 := (div_le_iff₀ kp).mpr (by linarith)
  have eq : k*t=w := by dsimp [t]; field_simp
  have ct : 73/100 ≤ cos t := by
    nlinarith [one_sub_sq_div_two_le_cos (x:=t),(sq_le_sq₀ tp.le (by norm_num : (0:ℝ)≤29/40)).mpr tu]
  have tn : 0≤tan t := tan_nonneg_of_nonneg_of_le_pi_div_two tp.le (by linarith [pi_gt_three])
  have kt : k*tan t≤2 := by
    rw [tan_eq_sin_div_cos,← mul_div_assoc,div_le_iff₀ (by linarith : 0<cos t)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.sin_le tp.le) kp.le]
  have atan0 := arctan_nonneg.mpr (mul_nonneg bp.le tn)
  have atan := le_tan atan0 (arctan_lt_pi_div_two _)
  rw [tan_arctan] at atan
  have yp : 0≤y := mul_nonneg kp.le atan0
  have yu : y≤2*b := by
    have f := mul_le_mul_of_nonneg_left atan kp.le
    have g := mul_le_mul_of_nonneg_left kt bp.le
    dsimp [y]; nlinarith only [f,g]
  obtain ⟨c0,c1,s0⟩ := peak_trig_bounds wl wh
  have A := mul_le_mul_of_nonneg_left (one_sub_sq_div_two_le_cos (x:=y)) (by linarith : 0≤ sin w)
  have B := mul_le_mul c1 (Real.sin_le yp) (sin_nonneg_of_nonneg_of_le_pi yp (by linarith [pi_gt_three])) (by norm_num)
  have ys := (sq_le_sq₀ yp (by linarith : 0≤2*b)).mpr yu
  have e1 : sin w*(1-2*b^2)-(36/100)*b≤ sin (w-y) := by
    rw [sin_sub]
    nlinarith only [A,B,yu,mul_le_mul_of_nonneg_left ys (by linarith : 0≤ sin w)]
  have margin : 0 < (1-2*b-2*b^2)*sin w - 36/100*(1+b) := by
    have bs := (sq_le_sq₀ bp.le (by norm_num : (0:ℝ)≤1/5)).mpr bu.le
    have bb : (52/100:ℝ)≤1-2*b-2*b^2 := by linarith
    have hh := mul_le_mul bb s0 (by norm_num) (by linarith)
    linarith
  nlinarith only [mul_pos bp margin,mul_le_mul_of_nonneg_left e1 (by linarith : 0≤1+b)]

end OMA.Equivariant

open Real Set
namespace OMA.Equivariant
open PolarCutoff

private theorem scale_concave {L w : ℝ} (hL : 0<L) (eL : L^2=1/2) (wl : 7/5≤w) (wh : w≤29/20) :
    ConcaveOn ℝ (Icc 0 L) (fun u => sample u w) := by
  let d := fun u => 2*sin w*(cos (u^2*w)-2*u^2*w*sin (u^2*w))
  have de : deriv (fun u => sample u w)=d := by
    funext u; unfold sample; dsimp [d]; simp (disch := fun_prop); ring
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (by unfold sample; fun_prop) (by unfold sample; fun_prop)
    (by rw [de]; dsimp [d]; fun_prop)
  intro u hu
  rw [interior_Icc] at hu
  have up : 0<u := hu.1
  have wpos : 0<w := by linarith
  have wp := (peak_trig_bounds wl wh).2.2
  have ep : 0≤u^2*w := mul_nonneg (sq_nonneg _) wpos.le
  have eb : u^2*w ≤ 29/40 := by
    have uu := (sq_le_sq₀ up.le hL.le).mpr hu.2.le
    rw [eL] at uu
    nlinarith only [mul_le_mul uu wh wpos.le (by norm_num)]
  have cp := cos_nonneg_of_mem_Icc (show u^2*w∈Icc (-(π/2)) (π/2) from ⟨by linarith [pi_pos],by linarith [pi_gt_three]⟩)
  have ss := sin_nonneg_of_nonneg_of_le_pi ep (by linarith [pi_gt_three])
  change deriv (deriv (fun u => sample u w)) u ≤0
  rw [de]
  have dd : deriv d u = -(2*sin w*(6*u*w*sin (u^2*w)+4*u^3*w^2*cos (u^2*w))) := by
    dsimp [d]; simp (disch := fun_prop); ring
  rw [dd,neg_nonpos]
  have : 0≤ sin w := by linarith
  positivity

theorem amplitude {a k v s w : ℝ} (ha : 1<a) (hk : 2≤k) (vp : 0<v) (vs : v≤ s)
    (wl : 7/5≤w) (wh : w≤29/20) (crit : sample v w=1) (close : v≤561/1000)
    (energy : 4*a*k*s^2≤(a+1)^2) :
    let b := (a-1)/(a+1); let q := 1/sqrt k
    1+b ≤ 2*sqrt a*q*cos (w/k)*sin w := by
  let b := (a-1)/(a+1)
  let q := 1/sqrt k
  let L := 1/sqrt 2
  have ap : 0<a := by linarith
  have kp : 0<k := by linarith
  have qp : 0<q := by dsimp [q]; positivity
  have Lp : 0<L := by dsimp [L]; positivity
  have qk : q^2=1/k := by dsimp [q]; rw [div_pow,one_pow,sq_sqrt kp.le]
  have LS : L^2=1/2 := by dsimp [L]; rw [div_pow,one_pow,sq_sqrt (by norm_num)]
  have qL : q≤L := by
    have e := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) hk
    rwa [← qk,← LS,sq_le_sq₀ qp.le Lp.le] at e
  have bp : 0<b := div_pos (by linarith) (by linarith)
  have eqb : 1+b=2*a/(a+1) := by dsimp [b]; field_simp; ring
  have b0 : 0≤1+b := by linarith
  have wpos : 0<w := by linarith
  have trig := peak_trig_bounds wl wh
  have sw : 0 < sin w := by linarith [trig.2.2]
  have qt : q^2*w=w/k := by rw [qk]; ring
  change 1+b ≤ 2*sqrt a*q*cos (w/k)*sin w
  by_cases vq : v≤q
  · have oneL : 1≤ sample L w := by
      have c : 73/100 ≤ cos (L^2*w) := by
        rw [LS]
        have e : (0:ℝ)≤(1/2)*w := by linarith
        have f : (1/2:ℝ)*w≤29/40 := by linarith
        nlinarith [one_sub_sq_div_two_le_cos (x:=(1/2)*w),(sq_le_sq₀ e (by norm_num : (0:ℝ)≤29/40)).mpr f]
      have lg : 70/100≤L := by
        by_contra! h
        have e := (sq_lt_sq₀ Lp.le (by norm_num : (0:ℝ)≤70/100)).mpr h
        linarith
      unfold sample
      have H := mul_le_mul (mul_le_mul (show 2*(70/100:ℝ)≤2*L by linarith) c (by norm_num) (by positivity)) trig.2.2 (by norm_num) (by positivity)
      linarith
    have sec := (scale_concave Lp LS wl wh).min_le_of_mem_Icc
      (show v∈Icc 0 L from ⟨vp.le,vq.trans qL⟩) (show L∈Icc 0 L from ⟨Lp.le,le_rfl⟩) (show q∈Icc v L from ⟨vq,qL⟩)
    rw [crit,min_eq_left oneL] at sec
    have grow : 1+b≤ sqrt a := by
      rw [eqb,div_le_iff₀ (by linarith : 0<a+1)]
      have sa := sq_sqrt ap.le
      have e : 0≤ sqrt a*(sqrt a-1)^2 := mul_nonneg (sqrt_nonneg _) (sq_nonneg _)
      nlinarith [show sqrt a^3=a*sqrt a by rw [pow_succ,sa]]
    have h := mul_le_mul grow sec (by norm_num) (sqrt_nonneg a)
    unfold sample at h
    rw [qt] at h
    linarith
  · have vq' : q≤v := (le_of_not_ge vq)
    have cmp : q^2*w≤v^2*w := mul_le_mul_of_nonneg_right ((sq_le_sq₀ qp.le vp.le).mpr vq') wpos.le
    have high : v^2*w ≤ π := by
      have e := mul_le_mul ((sq_le_sq₀ vp.le (by norm_num : (0:ℝ)≤561/1000)).mpr close) wh wpos.le (by norm_num)
      nlinarith [pi_gt_three]
    have cs := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (sq_nonneg q) wpos.le) high cmp
    rw [qt] at cs
    have vc : 0≤cos (v^2*w) := by
      unfold sample at crit
      by_contra! h
      nlinarith only [crit,mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith : 0<2*v) h) sw]
    have grow : (1+b)*v≤ sqrt a*q := by
      rw [eqb,div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0<a+1)]
      have h := mul_le_mul_of_nonneg_left ((sq_le_sq₀ vp.le (vp.le.trans vs)).mpr vs) (by positivity : 0≤4*a*k)
      have ea : q^2*k=1 := by rw [qk]; field_simp
      have e₁ := mul_le_mul_of_nonneg_right (h.trans energy) (by positivity : 0≤a*q^2)
      have g : (2*a*v)^2≤(sqrt a*q*(a+1))^2 := by
        simp only [mul_pow,sq_sqrt ap.le]
        have id := congrArg (fun x : ℝ => 4*a^2*v^2*x) ea
        nlinarith only [e₁,id]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp g
    have h := mul_le_mul_of_nonneg_right (mul_le_mul grow cs vc (by positivity)) sw.le
    unfold sample at crit
    have e := congrArg (fun x : ℝ => (1+b)*x) crit
    nlinarith only [h,e]

end OMA.Equivariant

open Real Set Metric Filter
namespace OMA.Equivariant

private theorem reflected_coordinates {a t : ℝ} (ha : 1<a) (tp : 0<t) (tu : t<π/2) :
    let b := (a-1)/(a+1)
    let u := t-arctan (b*tan t)
    ∃ r : ℝ, 0<r ∧ u∈Ioo (-(π/2)) (π/2) ∧ r^2-(a-1)^2=4*a*(cos t)^2 ∧
      polar r u∈closedBall (a:ℂ) 1 ∧ polar r (-u)∈closedBall (a:ℂ) 1 := by
  let b := (a-1)/(a+1)
  let A := (a+1)*cos t
  let B := (a-1)*sin t
  let Z : ℂ := ⟨A,B⟩
  let h := arctan (b*tan t)
  let r := ‖Z‖
  have ct := cos_pos_of_mem_Ioo (show t∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],tu⟩)
  have st := sin_pos_of_pos_of_lt_pi tp (by linarith [pi_pos])
  have ap : 0<A := mul_pos (by linarith) ct
  have bp : 0<B := mul_pos (by linarith) st
  have rep : Z.re=A := rfl
  have imp : Z.im=B := rfl
  have harg : Z.arg=h := by
    have rr := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (rep ▸ ap)))
    rw [← arctan_tan rr.1 rr.2,Complex.tan_arg,rep,imp]
    unfold h
    congr 1
    unfold A B b
    rw [tan_eq_sin_div_cos]
    field_simp [ct.ne',show a+1≠0 by linarith]
  have c : r*cos h=A := by rw [←harg]; exact Complex.norm_mul_cos_arg Z
  have d : r*sin h=B := by rw [←harg]; exact Complex.norm_mul_sin_arg Z
  have rp : 0<r := norm_pos_iff.mpr (fun z => ap.ne' (rep.symm.trans (congrArg Complex.re z)))
  have ht0 : 0≤h := arctan_nonneg.mpr (mul_nonneg (div_nonneg (by linarith) (by linarith))
    (tan_nonneg_of_nonneg_of_le_pi_div_two tp.le tu.le))
  have ht1 : h<π/2 := arctan_lt_pi_div_two _
  have ru : polar r (t-h)=(a:ℂ)+polar 1 (2*t) := by
    apply Complex.ext
    · simp [polar,cos_sub,cos_two_mul]
      dsimp [A] at c
      dsimp [B] at d
      linear_combination cos t*c+sin t*d+(a-1)*(cos_sq_add_sin_sq t)
    · simp [polar,sin_sub,sin_two_mul]
      dsimp [A] at c
      dsimp [B] at d
      linear_combination sin t*c-cos t*d
  have refl (x y : ℝ) : starRingEnd ℂ (polar x y)=polar x (-y) := by
    apply Complex.ext <;> simp [polar]
  have rm := congrArg (starRingEnd ℂ) ru
  rw [map_add,Complex.conj_ofReal,refl,refl] at rm
  have inside {p : ℂ} {v : ℝ} (e : p=(a:ℂ)+polar 1 v) : p∈closedBall (a:ℂ) 1 := by
    rw [e,mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_polar]
    norm_num
  have rad : r^2=A^2+B^2 := by rw [show r^2=Complex.normSq Z from Complex.sq_norm Z,Complex.normSq_apply,rep,imp]; ring
  refine ⟨r,rp,⟨by linarith,by linarith⟩,?_,inside ru,inside rm⟩
  rw [rad]
  dsimp [A,B]
  linear_combination (a-1)^2*(cos_sq_add_sin_sq t)

private theorem pair_output {R p u : ℝ} {c : ℂ} (hR : 0<R)
    (h₁ : polar R (p+u)∈closedBall c 1) (h₂ : polar R (p-u)∈closedBall c 1) :
    R*sin u≤1 := by
  have diam : dist (polar R (p+u)) (polar R (p-u))≤2 := by
    change dist _ c≤1 at h₁ h₂
    linarith [dist_triangle (polar R (p+u)) c (polar R (p-u)),dist_comm c (polar R (p-u))]
  have eq : polar R (p+u)-polar R (p-u)=polar R p*((2*sin u:ℝ):ℂ)*Complex.I := by
    apply Complex.ext <;> simp [polar,cos_add,cos_sub,sin_add,sin_sub,Complex.mul_re,Complex.mul_im,← Complex.ofReal_sin] <;> ring
  rw [dist_eq_norm,eq,norm_mul,norm_mul,norm_polar,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,mul_one] at diam
  nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (2*sin u)) hR.le]

/-- Every exterior equivariant disk must satisfy this symmetric-pair inequality. -/
theorem symmetric_sample {F : ℂ→ℂ} {a k t : ℝ} {R ψ : ℝ→ℝ} {c : ℂ}
    (ha : 1<a) (tp : 0<t) (tu : t<π/2)
    (radii : ∀ z∈closedBall (a:ℂ) 1, ‖z‖∈Icc (a-1) (a+1))
    (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg))
    (hm : MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)) :
    let b := (a-1)/(a+1); let u := t-arctan (b*tan t)
    ∃ r∈Icc (a-1) (a+1), r^2-(a-1)^2=4*a*(cos t)^2 ∧ R r*sin (k*u)≤1 := by
  let u := t-arctan ((a-1)/(a+1)*tan t)
  obtain ⟨r,rp,hu,eq,hi,hj⟩ := reflected_coordinates ha tp tu
  have h0 := radii _ hi
  rw [norm_polar,abs_of_pos rp] at h0
  refine ⟨r,h0,eq,?_⟩
  change R r*sin (k*u)≤1
  apply pair_output (p:=ψ r) (c:=c) (hp r h0)
  · have hh := hm hi
    rw [hf _ hi,norm_polar,abs_of_pos rp,arg_polar rp hu] at hh
    exact hh
  · have hh := hm hj
    have nh : -u∈Ioo (-(π/2)) (π/2) := ⟨by linarith [hu.2],by linarith [hu.1]⟩
    rw [hf _ hj,norm_polar,abs_of_pos rp,arg_polar rp nh,mul_neg,← sub_eq_add_neg] at hh
    exact hh

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant
/-- The polar threshold obstructs every positive radial profile and radial phase for
an exterior equivariant disk map with the prescribed singular values, even if it is noninjective. -/
theorem requires_subcritical {F : ℂ→ℂ} {a k s : ℝ} {c : ℂ} {R ψ : ℝ→ℝ}
    {D : ℂ→ℂ→L[ℝ]ℂ} (ha : 1<a) (hk : 0<k) (hs : 0<s) (hu : s<1)
    (hR : ContinuousOn R (Icc (a-1) (a+1))) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1))) (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (hd : ∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z)
    (hdet : ∀ z∈closedBall (a:ℂ) 1, (D z).det=1)
    (hen : ∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2)
    (hsm : ∀ z∈sphere (a:ℂ) 1, ContDiffAt ℝ 1 F z)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg))
    (hm : MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1))
    {v : ℝ} (vl : 14/25 ≤ v) (vh : v≤561/1000) (critical : PolarCutoff.height v=1) : s<v := by
  by_contra! vs
  have vp : 0<v := by linarith
  have w' := PolarCutoff.unique_peak vp (by linarith : v<1)
  obtain ⟨w,⟨hw,zero,peak⟩,_⟩ := w'
  have sample : PolarCutoff.sample v w=1 := peak.symm.trans critical
  obtain ⟨wl,wh⟩ := PolarCutoff.peak_angle_bounds vl vh hw zero
  have wind := (must_wrap ha hk hs hu hR hR' hψ hp hd hdet hen hsm hf hm).1
  obtain ⟨kaw,E,_⟩ := scale_range ha hk hs hu hR hR' hψ hp hd hdet hen hsm hf hm
  have ener : 4*a*k*s^2≤(a+1)^2 := by nlinarith [mul_nonneg (pow_nonneg hs.le 4) (sq_nonneg (a-1))]
  have au := center_bound ha (vl.trans vs) kaw ener wind
  let b := (a-1)/(a+1)
  let t := w/k
  let q := 1/sqrt k
  have tk : k*t=w := by dsimp [t]; field_simp
  have tp : 0<t := div_pos hw.1 hk
  have tu : t<π/2 := (div_lt_iff₀ hk).mpr (by nlinarith [mul_pos (by linarith : 0<k-1) pi_pos,hw.2])
  have ct := cos_pos_of_mem_Ioo (show t∈Ioo (-(π/2)) (π/2) from ⟨by linarith [pi_pos],tu⟩)
  have sw := sin_pos_of_pos_of_lt_pi hw.1 (by linarith [pi_pos,hw.2])
  have bp : 0<b := div_pos (by linarith) (by linarith)
  have qp : 0<q := by dsimp [q]; positivity
  have qk : q^2=1/k := by dsimp [q]; rw [div_pow,one_pow,sq_sqrt hk.le]
  have A := amplitude ha (by linarith : 2≤k) vp vs wl.le wh.le sample vh ener
  change 1+b≤2*sqrt a*q*cos t*sin w at A
  have C := angle_compensation ha au (by linarith : 2≤k) wl.le wh.le
  change sin w < (1+b)*sin (w-k*arctan (b*tan t)) at C
  obtain ⟨r,hr,er,pair⟩ := symmetric_sample (t:=t) ha tp tu (fun _ hz => all_radii ha hz) hp hf hm
  change R r*sin (k*(t-arctan (b*tan t)))≤1 at pair
  rw [mul_sub,tk] at pair
  obtain ⟨B,hB⟩ := radial_invariant ha hk hs hu hR hR' hψ hp hd hdet hen hf
  have lo : a-1∈Icc (a-1) (a+1) := ⟨le_rfl,by linarith⟩
  have dr : (R r)^2-(R (a-1))^2 = (4*a*(cos t)^2)/k := by
    rw [(hB _ hr).1,(hB _ lo).1,← er]
    ring
  have low : 2*sqrt a*q*cos t ≤ R r := by
    apply (sq_le_sq₀ (by positivity) (hp r hr).le).mp
    simp only [mul_pow,sq_sqrt (by linarith : 0≤a),qk]
    simp only [div_eq_mul_inv,one_mul] at dr ⊢
    nlinarith only [dr,sq_nonneg (R (a-1))]
  have high := A.trans (mul_le_mul_of_nonneg_right low sw.le)
  have strict := mul_lt_mul_of_pos_left C (hp r hr)
  have enclosure := mul_le_mul_of_nonneg_left pair (by linarith : 0≤1+b)
  nlinarith only [high,strict,enclosure]

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Equivariant
open S_mse_3531282 DiskConstruction PolarCutoff

/-- Smooth equivariant maps about an exterior point. An arbitrary target translation is encoded
by its disk center. The determinant and two-column energy give singular values s and 1/s. -/
private def EquivariantFits (s : ℝ) : Prop :=
  ∃ (a k : ℝ) (c : ℂ) (R ψ : ℝ→ℝ) (F : ℂ→ℂ) (D : ℂ→ℂ→L[ℝ]ℂ), 1<a ∧ 0<k ∧
    ContinuousOn R (Icc (a-1) (a+1)) ∧ DifferentiableOn ℝ R (Ioo (a-1) (a+1)) ∧
    DifferentiableOn ℝ ψ (Ioo (a-1) (a+1)) ∧ (∀ r∈Icc (a-1) (a+1), 0<R r) ∧
    (∀ z∈closedBall (a:ℂ) 1, ContDiffAt ℝ ∞ F z) ∧
    (∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z) ∧
    (∀ z∈closedBall (a:ℂ) 1, (D z).det=1) ∧
    (∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2) ∧
    (∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg)) ∧
    MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)

private noncomputable abbrev planeIso := Complex.orthonormalBasisOneI.repr
private noncomputable def liftDifferential (L : R2→L[ℝ]R2) : ℂ→L[ℝ]ℂ :=
  planeIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (L.comp planeIso.toContinuousLinearEquiv.toContinuousLinearMap)

private theorem convert_jacobian (L : R2→L[ℝ]R2) : (liftDifferential L).det=(matrixOfCLM L).det ∧
    ‖liftDifferential L 1‖^2+‖liftDifferential L Complex.I‖^2=
      ∑ i : Fin 2,∑ j : Fin 2, (matrixOfCLM L i j)^2 := by
  let D := liftDifferential L
  have P (z : ℂ) : planeIso (D z)=L (planeIso z) := planeIso.apply_symm_apply _
  have E : planeIso (1:ℂ)=EuclideanSpace.single 0 1 := by
    ext i; fin_cases i <;> simp [planeIso,EuclideanSpace.single,PiLp.single_apply]
  have J : planeIso Complex.I=EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp [planeIso,EuclideanSpace.single,PiLp.single_apply]
  have h0 := P 1
  have h1 := P Complex.I
  rw [E] at h0
  rw [J] at h1
  have r₀ : (D 1).re=matrixOfCLM L 0 0 := congrArg (fun x : R2 => x 0) h0
  have i₀ : (D 1).im=matrixOfCLM L 1 0 := congrArg (fun x : R2 => x 1) h0
  have r₁ : (D Complex.I).re=matrixOfCLM L 0 1 := congrArg (fun x : R2 => x 0) h1
  have i₁ : (D Complex.I).im=matrixOfCLM L 1 1 := congrArg (fun x : R2 => x 1) h1
  change D.det=_ ∧ ‖D 1‖^2+‖D Complex.I‖^2=_
  constructor
  · rw [polar_determinant,Matrix.det_fin_two,r₀,i₀,r₁,i₁]
  · simp only [Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_two,r₀,i₀,r₁,i₁]
    ring

theorem equivariant_of_polar {s : ℝ} (hs : 0<s) (fit : PolarFits s) : EquivariantFits s := by
  obtain ⟨a,ha,d,hd⟩ := fit
  let x := fun z : ℂ => planeIso (z-(a:ℂ))
  let G := diskMap a 0 s
  let F := fun z : ℂ => planeIso.symm (G (x z))
  let D := fun z : ℂ => liftDifferential (fderiv ℝ G (x z))
  have inD {z : ℂ} (hz : z∈closedBall (a:ℂ) 1) : x z∈closedDisk := by
    change dist (planeIso (z-(a:ℂ))) 0 ≤ 1
    rw [dist_zero_right,planeIso.norm_map,←dist_eq_norm]
    exact hz
  have dom {z : ℂ} (hz : z∈closedBall (a:ℂ) 1) := disk_subset_domain ha (inD hz)
  have dx (z : ℂ) : HasFDerivAt x planeIso.toContinuousLinearEquiv.toContinuousLinearMap z := by
    have h := planeIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const (a:ℂ))
    apply h.congr_fderiv
    ext v; rfl
  have smooth {z : ℂ} (hz : z∈closedBall (a:ℂ) 1) : ContDiffAt ℝ ∞ G (x z) :=
    (diskMap_smooth a 0 s).contDiffAt ((domain_open a).mem_nhds (dom hz))
  have deriv {z : ℂ} (hz : z∈closedBall (a:ℂ) 1) : HasFDerivAt F (D z) z := by
    have dG := ((smooth hz).differentiableAt (by simp)).hasFDerivAt
    exact planeIso.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp z (dG.comp z (dx z))
  refine ⟨a,1/s^2,-planeIso.symm d,(fun r => s*r),(fun _ => 0),F,D,ha,by positivity,
    (by fun_prop),(by fun_prop),(by fun_prop),(fun r hr => mul_pos hs (by linarith [hr.1])),?_,
    (fun z hz => deriv hz),?_,?_,?_,?_⟩
  · intro z hz
    exact planeIso.symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      ((smooth hz).comp z (show ContDiffAt ℝ ∞ x z by dsimp [x]; fun_prop))
  · intro z hz
    exact (convert_jacobian _).1.trans (diskMap_jacobian (c:=0) (dom hz) hs).1
  · intro z hz
    have en := (convert_jacobian _).2.trans (diskMap_jacobian (c:=0) (dom hz) hs).2
    simpa [D,G,div_pow] using en
  · intro z hz
    have x0 : x z 0=z.re-a := rfl
    have x1 : x z 1=z.im-0 := rfl
    have zx : a+x z 0=z.re := by rw [x0]; ring
    have zpos : 0<z.re := zx ▸ dom hz
    have arg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl zpos))
    have ra : radius a (x z)=‖z‖ := by
      have hh := radius_sq a (x z)
      rw [zx,x1,sub_zero] at hh
      have eq := Complex.sq_norm z
      rw [Complex.normSq_apply] at eq
      nlinarith [radius_pos (dom hz),norm_nonneg z]
    have an : angle a s (x z)=z.arg/s^2 := by
      unfold angle
      rw [zx,x1,sub_zero,← Complex.tan_arg,arctan_tan arg.1 arg.2]
    have fac : 0+1/s^2*z.arg=z.arg/s^2 := by ring
    rw [fac]
    apply Complex.ext <;> simp [F,G,planeIso,diskMap,polar,ra,an,← Complex.ofReal_cos,← Complex.ofReal_sin]
  · intro z hz
    have dmem := hd (inD hz)
    change dist (G (x z)+d) 0≤1 at dmem
    change dist (planeIso.symm (G (x z))) (-planeIso.symm d) ≤ 1
    rwa [dist_eq_norm,sub_neg_eq_add,← map_add,planeIso.symm.norm_map,← dist_zero_right]

/-- The entire smooth exterior equivariant class has the same exact, unattained critical
singular value as the translated polar construction. This includes arbitrary radial twists
and nonlinear radius profiles, for either injective or noninjective candidate maps. -/
theorem equivariant_threshold :
    ∃! v : ℝ, (56067/100000 < v ∧ v < 56068/100000 ∧ height v=1) ∧
      ∀ s : ℝ, 0<s → s<1 → (EquivariantFits s ↔ s<v) := by
  obtain ⟨v,hv,un⟩ := unique_threshold
  refine ⟨v,⟨hv.1,?_⟩,?_⟩
  · intro s hs hu
    refine ⟨?_,fun h => equivariant_of_polar hs ((hv.2 s hs hu).mpr h)⟩
    rintro ⟨a,k,c,R,ψ,F,D,ha,hk,hR,hR',hψ,hp,hsm,hd,hdet,hen,hf,hm⟩
    exact requires_subcritical ha hk hs hu hR hR' hψ hp hd hdet hen
      (fun z hz => (hsm z (sphere_subset_closedBall hz)).of_le (by simp)) hf hm
      (by linarith [hv.1.1]) (by linarith [hv.1.2.1]) hv.1.2.2
  · intro y hy
    apply height_strictMono.injOn (x₁:=y) (x₂:=v) _ _ (hy.1.2.2.trans hv.1.2.2.symm)
    · exact ⟨by linarith [hy.1.1],by linarith [hy.1.2.1]⟩
    · exact ⟨by linarith [hv.1.1],by linarith [hv.1.2.1]⟩

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant

private theorem abs_angular_column {D : ℂ→L[ℝ]ℂ} {r A p : ℝ} (hr : 0<r)
    (h₂ : (r:ℝ) • D Complex.I=Complex.I*polar (A*r) p) : ‖D Complex.I‖^2=A^2 := by
  have n := congrArg norm h₂
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,norm_mul,Complex.norm_I,one_mul,norm_polar,abs_mul,abs_of_pos hr] at n
  have h : ‖D Complex.I‖=|A| := by
    apply (mul_left_cancel₀ hr.ne')
    simpa [mul_comm] using n
  rw [h,sq_abs]

private theorem maximum_column {D : ℂ→L[ℝ]ℂ} {s : ℝ} (hs : 0<s) (hu : s<1)
    (det : D.det=1) (en : ‖D 1‖^2+‖D Complex.I‖^2=s^2+(1/s)^2) : ‖D Complex.I‖^2 ≤ (1/s)^2 := by
  let X := D 1
  let Y := D Complex.I
  have H : 1≤‖X‖^2*‖Y‖^2 := by
    rw [polar_determinant] at det
    change X.re*Y.im - Y.re*X.im=1 at det
    have d := congrArg (fun t : ℝ => t^2) det
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    nlinarith only [d,sq_nonneg (X.re*Y.re+X.im*Y.im)]
  have fac : s^2*(1/s)^2=1 := by field_simp
  have prod : (‖Y‖^2-s^2)*(‖Y‖^2-(1/s)^2)≤0 := by
    change ‖X‖^2+‖Y‖^2=_ at en
    nlinarith only [H,fac,congrArg (fun t : ℝ => t*‖Y‖^2) en]
  have lt : s<1/s := (lt_div_iff₀ hs).mpr (by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<s+1)])
  have sq := (sq_lt_sq₀ hs.le (by positivity : 0≤1/s)).mpr lt
  by_contra! h
  exact (not_lt_of_ge prod) (mul_pos (sub_pos.mpr (sq.trans h)) (sub_pos.mpr h))

/-- At every sign of the angular multiplier, the area identity remains valid. -/
theorem signed_radial_law {F : ℂ→ℂ} {a k s : ℝ} {R ψ : ℝ→ℝ} {D : ℂ→ℂ→L[ℝ]ℂ}
    (ha : 1<a) (hs : 0<s) (hu : s<1) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1)))
    (hd : ∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z)
    (hdet : ∀ z∈closedBall (a:ℂ) 1, (D z).det=1)
    (hen : ∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg)) :
    ∀ r∈Ioo (a-1) (a+1), deriv R r*(k*R r/r)=1 ∧ (k*R r/r)^2≤(1/s)^2 := by
  intro r hr
  have rp : 0<r := by linarith [hr.1]
  have hz : (r:ℂ)∈closedBall (a:ℂ) 1 := by
    rw [mem_closedBall,Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  obtain ⟨j₁,j₂⟩ := variable_columns ha hr (hR'.differentiableAt (isOpen_Ioo.mem_nhds hr))
    (hψ.differentiableAt (isOpen_Ioo.mem_nhds hr)) (hd (r:ℂ) hz) (k:=k)
    (fun t ht u hu hz => by
      have tp : 0<t := by linarith [ht.1]
      rw [hf _ hz,norm_polar,abs_of_pos tp,arg_polar tp hu])
  have j₃ : (r:ℝ) • D (r:ℂ) Complex.I=Complex.I*polar ((k*R r/r)*r) (ψ r) := by
    rwa [div_mul_cancel₀ _ rp.ne']
  refine ⟨variable_area rp j₁ j₃ (hdet _ hz),?_⟩
  rw [← abs_angular_column rp j₃]
  exact maximum_column hs hu (hdet _ hz) (hen _ hz)

private theorem two_stretches {b u s : ℝ} (up : 0<u) (hs : 0<s)
    (det : b*u=1) (en : b^2+u^2=s^2+(1/s)^2) : u=s ∨ u=1/s := by
  have hh : b=1/u := (eq_div_iff up.ne').mpr det
  rw [hh] at en
  field_simp [hs.ne',up.ne'] at en
  have ep : (u^2-s^2)*((u*s)^2-1)=0 := by linarith [en]
  rcases mul_eq_zero.mp ep with e|e
  · left; nlinarith
  · right; apply (eq_div_iff hs.ne').mpr; nlinarith [mul_pos up hs]

/-- A decreasing radius and constant angular phase cannot have two fixed unequal positive
singular values. Its positive angular stretch decreases strictly, while the diagonal
energy and area identities permit it to take at most two values. -/
theorem no_decreasing_diagonal {a k s : ℝ} {R : ℝ→ℝ}
    (ha : 1<a) (hk : k<0) (hs : 0<s)
    (pos : ∀ r∈Ioo (a-1) (a+1), 0<R r) (anti : StrictAntiOn R (Ioo (a-1) (a+1)))
    (det : ∀ r∈Ioo (a-1) (a+1), deriv R r*(k*R r/r)=1)
    (en : ∀ r∈Ioo (a-1) (a+1), (deriv R r)^2+(k*R r/r)^2=s^2+(1/s)^2) : False := by
  let A := fun r => (-k)*R r/r
  have dich (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) : A r=s ∨ A r=1/s := by
    have rp : 0<r := by linarith [hr.1]
    have eq : A r= -(k*R r/r) := by dsimp [A]; ring
    apply two_stretches (b:= -(deriv R r)) (div_pos (mul_pos (neg_pos.mpr hk) (pos r hr)) rp) hs
    · change -deriv R r*A r=1
      rw [eq,neg_mul_neg]; exact det r hr
    · change (-deriv R r)^2+(A r)^2=_
      rw [eq,neg_sq,neg_sq]; exact en r hr
  have dec : StrictAntiOn A (Ioo (a-1) (a+1)) := by
    intro x hx y hy xy
    have xp : 0<x := by linarith [hx.1]
    exact (div_lt_div_of_pos_left (mul_pos (neg_pos.mpr hk) (pos y hy)) xp xy).trans
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (anti hx hy xy) (neg_pos.mpr hk)) xp)
  have a₁ : a-1/2∈Ioo (a-1) (a+1) := ⟨by linarith,by linarith⟩
  have a₂ : a∈Ioo (a-1) (a+1) := ⟨by linarith,by linarith⟩
  have a₃ : a+1/2∈Ioo (a-1) (a+1) := ⟨by linarith,by linarith⟩
  have c₁ := dec a₁ a₂ (by linarith)
  have c₂ := dec a₂ a₃ (by linarith)
  rcases dich _ a₁ with r|r <;> rcases dich _ a₂ with t|t <;> rcases dich _ a₃ with u|u <;> linarith
end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant

theorem signed_invariant_of_law {a k E : ℝ} {R : ℝ→ℝ} (ha : 1<a) (hk : k≠0)
    (hR : ContinuousOn R (Icc (a-1) (a+1))) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (law : ∀r∈Ioo (a-1) (a+1), deriv R r*(k*R r/r)=1 ∧ (k*R r/r)^2 ≤ E) :
    ∃ B, ∀r∈Icc (a-1) (a+1), (R r)^2=r^2/k+B ∧ (k*R r)^2 ≤ E*r^2 := by
  let f := fun r => (R r)^2-r^2/k
  have zder (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) : deriv f r=0 := by
    have h := (law r hr).1
    have rp : 0<r := by linarith [hr.1]
    field_simp [rp.ne'] at h
    have d := (((hR'.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt.pow 2).sub (((hasDerivAt_id r).pow 2).div_const k)).deriv
    change deriv f r=_ at d
    rw [d]
    simp only [Nat.cast_ofNat,Nat.add_one_sub_one,pow_one,id_eq]
    field_simp [hk]
    linarith
  have hfd : DifferentiableOn ℝ f (Ioo (a-1) (a+1)) := by dsimp [f]; fun_prop
  obtain ⟨B,hB⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hfd zder
  have close : closure (Ioo (a-1) (a+1))=Icc (a-1) (a+1) := closure_Ioo (by linarith)
  have fconst : EqOn f (fun _ => B) (Icc (a-1) (a+1)) := by
    apply (show EqOn f (fun _ => B) (Ioo (a-1) (a+1)) from hB).of_subset_closure (by dsimp [f]; fun_prop) continuousOn_const Ioo_subset_Icc_self
    rw [close]
  have u : ∀ r∈Ioo (a-1) (a+1), (k*R r)^2≤E*r^2 := by
    intro r hr
    have pp : 0<r := by linarith [hr.1]
    have b := (law r hr).2
    rwa [div_pow,div_le_iff₀ (sq_pos_of_pos pp)] at b
  have cl := closure_minimal (s:=(Ioo (a-1) (a+1))) (t:={r∈Icc (a-1) (a+1) | (k*R r)^2≤E*r^2})
    (fun r hr => ⟨⟨hr.1.le,hr.2.le⟩,u r hr⟩) (isClosed_Icc.isClosed_le (by fun_prop) (by fun_prop))
  rw [close] at cl
  refine ⟨B,fun r hr => ⟨?_,(cl hr).2⟩⟩
  have ee := fconst hr
  change (R r)^2-r^2/k=B at ee
  linarith
end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant
/-- Negative angular multipliers admit no injective disk maps with these area and energy data. -/
theorem no_injective_negative {F : ℂ→ℂ} {a k s : ℝ} {c : ℂ} {R ψ : ℝ→ℝ}
    {D : ℂ→ℂ→L[ℝ]ℂ} (ha : 1<a) (hk : k<0) (hs : 0<s) (hu : s<1)
    (hR : ContinuousOn R (Icc (a-1) (a+1))) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1))) (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (hd : ∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z)
    (hdet : ∀ z∈closedBall (a:ℂ) 1, (D z).det=1)
    (hen : ∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2)
    (hsm : ∀ z∈sphere (a:ℂ) 1, ContDiffAt ℝ 1 F z)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg))
    (hm : MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)) :
    ¬ InjOn F (closedBall (a:ℂ) 1) := by
  intro hi
  have hj (z : ℂ) (hz : z∈closedBall (a:ℂ) 1) : |(D z).det|=1 := by rw [hdet z hz,abs_one]
  have onto := DiskArea.onto_of_injective hd hj hi hm
  have hb := DiskArea.boundary_of_injective hd hj hsm hi hm
  have normF (z : ℂ) (hz : z∈closedBall (a:ℂ) 1) : ‖F z‖=R ‖z‖ := by
    rw [hf z hz,norm_polar,abs_of_pos (hp _ (all_radii ha hz))]
  have hC : c≠0 := by
    rintro rfl
    have hz : (0:ℂ)∈F '' closedBall (a:ℂ) 1 := by rw [onto]; simp
    obtain ⟨z,hz,eq⟩ := hz
    have h := normF z hz
    rw [eq,norm_zero] at h
    linarith [hp _ (all_radii ha hz)]
  have repr (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) (u : ℝ) (hu : u∈Ioo (-(π/2)) (π/2))
      (hz : polar r u∈closedBall (a:ℂ) 1) :
      F (polar r u)=polar (R r) (ψ r+k*u) := by
    have rp : 0<r := by linarith [hr.1]
    rw [hf _ hz,norm_polar,abs_of_pos rp,arg_polar rp hu]
  obtain ⟨p,phase⟩ := phase_is_constant (R:=R) (k:=k) ha hC hψ hi hb
    (fun r hr u hu h => repr r hr u hu (sphere_subset_closedBall h))
  have slaw := signed_radial_law ha hs hu hR' hψ hd hdet hen hf
  have anti : StrictAntiOn R (Ioo (a-1) (a+1)) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _) hR'.continuousOn
    intro r hr
    rw [isOpen_Ioo.interior_eq] at hr
    have rp : 0<r := by linarith [hr.1]
    have an := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hk (hp r ⟨hr.1.le,hr.2.le⟩)) rp
    by_contra! h
    linarith [(slaw r hr).1,mul_nonpos_of_nonneg_of_nonpos h an.le]
  apply no_decreasing_diagonal ha hk hs (fun r hr => hp r ⟨hr.1.le,hr.2.le⟩) anti (fun r hr => (slaw r hr).1)
  intro r hr
  have rp : 0<r := by linarith [hr.1]
  have hz : (r:ℂ)∈closedBall (a:ℂ) 1 := by
    rw [mem_closedBall,Complex.dist_eq,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩
  obtain ⟨j₁,j₂⟩ := derivative_columns ha hr (hR'.differentiableAt (isOpen_Ioo.mem_nhds hr))
    (hD:=hd (r:ℂ) hz) (k:=k) (p:=p) (fun t ht u hu hz => by rw [repr t ht u hu hz,phase t ht])
  exact (equations_of_columns (A:=k*R r/r) rp j₁ (by rwa [div_mul_cancel₀ _ rp.ne']) (hdet _ hz) (hen _ hz)).2

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant
/-- An orientation reversal in the angular coordinate forces the smaller singular value below 1/√8. -/
theorem negative_scale_bound {F : ℂ→ℂ} {a k s : ℝ} {c : ℂ} {R ψ : ℝ→ℝ}
    {D : ℂ→ℂ→L[ℝ]ℂ} (ha : 1<a) (hk : k<0) (hs : 0<s) (hu : s<1)
    (hR : ContinuousOn R (Icc (a-1) (a+1))) (hR' : DifferentiableOn ℝ R (Ioo (a-1) (a+1)))
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1))) (hp : ∀ r∈Icc (a-1) (a+1), 0<R r)
    (hd : ∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z)
    (hdet : ∀ z∈closedBall (a:ℂ) 1, (D z).det=1)
    (hen : ∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2)
    (hsm : ∀ z∈sphere (a:ℂ) 1, ContDiffAt ℝ 1 F z)
    (hf : ∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg))
    (hm : MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)) : s^2<1/8 := by
  have ap : 0<a := by linarith
  have law := signed_radial_law ha hs hu hR' hψ hd hdet hen hf
  obtain ⟨B,hB⟩ := signed_invariant_of_law ha hk.ne hR hR' law
  have dec : StrictAntiOn R (Icc (a-1) (a+1)) := by
    intro x hx y hy xy
    have xp : 0≤x := by linarith [hx.1]
    have low := div_lt_div_of_neg_of_lt hk ((sq_lt_sq₀ xp (xp.trans xy.le)).mpr xy)
    apply (sq_lt_sq₀ (hp y hy).le (hp x hx).le).mp
    rw [(hB _ hx).1,(hB _ hy).1]
    linarith
  have noinj := no_injective_negative ha hk hs hu hR hR' hψ hp hd hdet hen hsm hf hm
  have wind : π ≤ |k| * arcsin (1/a) := by
    by_contra! h
    exact noinj (inj_of_narrow_signed ha hk.ne h dec.injOn hp (fun _ hz => all_radii ha hz) hf)
  rw [abs_of_neg hk] at wind
  have ia : (1:ℝ)/a≤1 := (div_le_one ap).mpr ha.le
  have an : 0≤(1:ℝ)/a := by positivity
  have arc := mul_le_sin (arcsin_nonneg.mpr an) (arcsin_le_pi_div_two (1/a))
  rw [sin_arcsin (by linarith) ia] at arc
  field_simp [pi_pos.ne',ap.ne'] at arc
  have K : 2*a≤ -k := by
    have e₁ := mul_le_mul_of_nonneg_left wind (by positivity : 0≤2*a)
    have e₂ := mul_le_mul_of_nonneg_left arc (neg_nonneg.mpr hk.le)
    apply (le_of_mul_le_mul_right (a:=π) _ pi_pos)
    linarith
  have lo : a-1∈Icc (a-1) (a+1) := ⟨le_rfl,by linarith⟩
  have hi : a+1∈Icc (a-1) (a+1) := ⟨by linarith,le_rfl⟩
  have E : ((R (a-1))^2-(R (a+1))^2)*(-k)=4*a := by
    rw [(hB _ hi).1,(hB _ lo).1]
    field_simp [hk.ne]
    ring
  have U := (hB _ lo).2
  field_simp [hs.ne'] at U
  have e := congrArg (fun t : ℝ => (-k)*s^2*t) E
  have rpos := sq_pos_of_pos (hp _ hi)
  have lower := mul_le_mul_of_nonneg_left K (by positivity : 0≤4*a*s^2)
  have upper : 8*a^2*s^2 < (a-1)^2 := by
    nlinarith only [U,e,lower,mul_pos (sq_pos_of_ne_zero hk.ne) (mul_pos (sq_pos_of_pos hs) rpos)]
  by_contra! h
  nlinarith only [upper,mul_le_mul_of_nonneg_left h (by positivity : 0≤8*a^2),ha]

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology
namespace OMA.Equivariant

private theorem ray_deriv {F : ℂ→ℂ} {D : ℂ→L[ℝ]ℂ} (hd : HasFDerivAt F D 0) (u : ℂ) :
    HasDerivAt (fun t : ℝ => F (t • u)) (D u) 0 := by
  have ray : HasDerivAt (fun t : ℝ => t • u) u 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const u
  have dd : HasFDerivAt F D ((0:ℝ) • u) := by simpa using hd
  exact dd.comp_hasDerivAt 0 ray

private theorem squared_ray_deriv {F : ℂ→ℂ} {D : ℂ→L[ℝ]ℂ} (hd : HasFDerivAt F D 0) (u : ℂ) :
    HasDerivAt (fun t : ℝ => ‖F (t • u)‖^2)
      (2*((F 0).re*(D u).re+(F 0).im*(D u).im)) 0 := by
  have h := ray_deriv hd u
  have r := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have i := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 h
  have d := (r.pow 2).add (i.pow 2)
  have E : (fun t : ℝ => ‖F (t • u)‖^2) = (fun t : ℝ => (F (t • u)).re^2+(F (t • u)).im^2) := by
    funext t; rw [Complex.sq_norm,Complex.normSq_apply]; ring
  rw [E]
  apply d.congr_deriv
  simp
  ring

private theorem center_pair {F : ℂ→ℂ} {D : ℂ→L[ℝ]ℂ} (hd : HasFDerivAt F D 0) {u v : ℂ}
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖F (t • u)‖=‖F (t • v)‖) :
    (F 0).re*(D u).re+(F 0).im*(D u).im = (F 0).re*(D v).re+(F 0).im*(D v).im ∧
    (F 0=0 → ‖D u‖=‖D v‖) := by
  constructor
  · have l := (hasDerivAt_iff_tendsto_slope_left_right.mp (squared_ray_deriv hd u)).2
    have r := (hasDerivAt_iff_tendsto_slope_left_right.mp (squared_ray_deriv hd v)).2
    have e := tendsto_nhds_unique_of_eventuallyEq l r (by
      filter_upwards [h] with t ht
      simp only [slope_def_field,sub_zero,zero_smul,ht])
    linarith
  · intro h0
    have l := (ray_deriv hd u).tendsto_slope_zero_right.norm
    have r := (ray_deriv hd v).tendsto_slope_zero_right.norm
    apply tendsto_nhds_unique_of_eventuallyEq l r
    filter_upwards [h] with t ht
    simp only [zero_add,zero_smul,h0,sub_zero,norm_smul,ht]

private noncomputable def plusRay : ℂ := ⟨3/5,4/5⟩
private noncomputable def minusRay : ℂ := ⟨3/5,-(4/5)⟩

private theorem unit_rays : ‖plusRay‖=1 ∧ ‖minusRay‖=1 := by
  constructor
  · have e := Complex.sq_norm plusRay
    rw [Complex.normSq_apply] at e
    norm_num [plusRay] at e
    change ‖plusRay‖=1 ∨ ‖plusRay‖ = -1 at e
    rcases e with h|h <;> linarith [norm_nonneg plusRay]
  · have e := Complex.sq_norm minusRay
    rw [Complex.normSq_apply] at e
    norm_num [minusRay] at e
    change ‖minusRay‖=1 ∨ ‖minusRay‖ = -1 at e
    rcases e with h|h <;> linarith [norm_nonneg minusRay]

private theorem inward_rays {a : ℝ} (ha : 0≤a) (ha' : a≤1) {u : ℂ} (hu : ‖u‖=1) (hx : 3/5≤u.re) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, t • u ∈ closedBall (a:ℂ) 1 := by
  have small : Iio (1/2:ℝ)∈𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [small,self_mem_nhdsWithin] with t ht tp
  change t<1/2 at ht
  change 0<t at tp
  rw [mem_closedBall,Complex.dist_eq]
  by_cases lo : a<1/2
  · have triangle := norm_sub_le (t • u) (a:ℂ)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,hu,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at triangle
    linarith
  · have sq := Complex.sq_norm (t • u-(a:ℂ))
    simp [Complex.normSq_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im] at sq
    have un := Complex.sq_norm u
    rw [hu,Complex.normSq_apply] at un
    have prod : t≤2*a*u.re := by
      have e := mul_le_mul (show 1/2≤a by linarith) hx (by norm_num) ha
      linarith
    have max := (sq_le_sq₀ ha (by norm_num : (0:ℝ)≤1)).mpr ha'
    have h : ‖t • u-(a:ℂ)‖^2≤1 := by
      change ‖(t:ℂ)*u-(a:ℂ)‖^2≤1
      nlinarith only [sq,congrArg (fun y : ℝ => t^2*y) un,mul_le_mul_of_nonneg_left prod tp.le,max]
    nlinarith [norm_nonneg (t • u-(a:ℂ))]

/-- At a polar origin on or inside the source disk, a differentiable map with radial
output norm and determinant one has squared Frobenius norm two at that origin. -/
theorem center_conformal {a : ℝ} (ha : 0≤a) (ha' : a≤1) {F : ℂ→ℂ} {D : ℂ→L[ℝ]ℂ}
    (hd : HasFDerivAt F D 0) (hj : D.det=1) (R : ℝ→ℝ)
    (rad : ∀ z∈closedBall (a:ℂ) 1, ‖F z‖=R ‖z‖) :
    F 0=0 ∧ ‖D 1‖^2+‖D Complex.I‖^2=2 := by
  let X := D 1
  let Y := D Complex.I
  let C := F 0
  have pair (u : ℂ) (un : ‖u‖=1) (hx : 3/5≤u.re) :
      C.re*X.re+C.im*X.im=C.re*(D u).re+C.im*(D u).im ∧ (C=0 → ‖X‖=‖D u‖) := by
    apply center_pair hd
    filter_upwards [inward_rays ha ha' (norm_one (α:=ℂ)) (by norm_num) ,inward_rays ha ha' un hx] with t ht hu
    rw [rad _ ht,rad _ hu,norm_smul,norm_smul,norm_one,un]
  have P := pair plusRay unit_rays.1 (by norm_num [plusRay])
  have M := pair minusRay unit_rays.2 (by norm_num [minusRay])
  have vp : plusRay=(3/5:ℝ) • (1:ℂ) + (4/5:ℝ) • Complex.I := by apply Complex.ext <;> norm_num [plusRay,Complex.real_smul]
  have vm : minusRay=(3/5:ℝ) • (1:ℂ) - (4/5:ℝ) • Complex.I := by apply Complex.ext <;> norm_num [minusRay,Complex.real_smul]
  rw [vp,map_add,map_smul,map_smul] at P
  rw [vm,map_sub,map_smul,map_smul] at M
  change C.re*X.re+C.im*X.im=C.re*((3/5:ℝ) • X+(4/5:ℝ) • Y).re+C.im*((3/5:ℝ) • X+(4/5:ℝ) • Y).im ∧ _ at P
  change C.re*X.re+C.im*X.im=C.re*((3/5:ℝ) • X-(4/5:ℝ) • Y).re+C.im*((3/5:ℝ) • X-(4/5:ℝ) • Y).im ∧ _ at M
  have p := P.1
  have m := M.1
  simp [Complex.real_smul,Complex.mul_re,Complex.mul_im] at p m
  have A : C.re*X.re+C.im*X.im=0 := by linarith
  have B : C.re*Y.re+C.im*Y.im=0 := by linarith
  rw [polar_determinant] at hj
  change X.re*Y.im-Y.re*X.im=1 at hj
  have cz : C=0 := by
    apply Complex.ext
    · change C.re=0
      linear_combination Y.im*A-X.im*B-C.re*hj
    · change C.im=0
      linear_combination -Y.re*A+X.re*B-C.im*hj
  have p2 := congrArg (fun w : ℝ => w^2) (P.2 cz)
  have m2 := congrArg (fun w : ℝ => w^2) (M.2 cz)
  change ‖X‖^2=‖(3/5:ℝ) • X+(4/5:ℝ) • Y‖^2 at p2
  change ‖X‖^2=‖(3/5:ℝ) • X-(4/5:ℝ) • Y‖^2 at m2
  simp [Complex.sq_norm,Complex.normSq_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im] at p2 m2
  have eq : X.re^2+X.im^2=Y.re^2+Y.im^2 := by linarith
  have ortho : X.re*Y.re+X.im*Y.im=0 := by linarith
  have gram : (X.re^2+X.im^2)*(Y.re^2+Y.im^2)=1 := by
    calc
      _ = (X.re*Y.re+X.im*Y.im)^2+(X.re*Y.im-Y.re*X.im)^2 := by ring
      _ = _ := by rw [ortho,hj]; norm_num
  rw [← eq] at gram
  have unit : X.re^2+X.im^2=1 := by nlinarith [sq_nonneg X.re,sq_nonneg X.im]
  refine ⟨cz,?_⟩
  change ‖X‖^2+‖Y‖^2=2
  rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  nlinarith only [unit,eq]

end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Equivariant
open PolarCutoff

/-- An equivariant candidate in coordinates where the source disk center has nonnegative
real coordinate a. The polar origin may lie inside, on, or outside the source disk.
The angular multiplier can have either sign. -/
private def AllPolarFits (s : ℝ) : Prop :=
  ∃ (a k : ℝ) (c : ℂ) (R ψ : ℝ→ℝ) (F : ℂ→ℂ) (D : ℂ→ℂ→L[ℝ]ℂ), 0≤a ∧
    ContinuousOn R (Icc (max 0 (a-1)) (a+1)) ∧ DifferentiableOn ℝ R (Ioo (max 0 (a-1)) (a+1)) ∧
    DifferentiableOn ℝ ψ (Ioo (max 0 (a-1)) (a+1)) ∧
    (∀ r∈Icc (max 0 (a-1)) (a+1), 0<r → 0<R r) ∧
    (∀ z∈closedBall (a:ℂ) 1, ContDiffAt ℝ ∞ F z) ∧
    (∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z) ∧
    (∀ z∈closedBall (a:ℂ) 1, (D z).det=1) ∧
    (∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2) ∧
    (∀ z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (ψ ‖z‖+k*z.arg)) ∧
    MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)

private theorem all_of_polar {s : ℝ} (hs : 0<s) (fit : PolarFits s) : AllPolarFits s := by
  obtain ⟨a,k,c,R,ψ,F,D,ha,_,hR,hR',hψ,hp,rest⟩ := equivariant_of_polar hs fit
  refine ⟨a,k,c,R,ψ,F,D,by linarith,?_⟩
  rw [max_eq_right (by linarith : 0≤a-1)]
  exact ⟨hR,hR',hψ,(fun r hr _ => hp r hr),rest⟩

/-- A sharp iff statement for smooth polar-equivariant maps at every center distance
and for every real angular multiplier. Both injective and overlapping maps are included. -/
theorem all_polar_threshold :
    ∃! v : ℝ, (56067/100000 < v ∧ v < 56068/100000 ∧ height v=1) ∧
      ∀ s : ℝ, 0<s → s<1 → (AllPolarFits s ↔ s<v) := by
  obtain ⟨v,hv,un⟩ := unique_threshold
  refine ⟨v,⟨hv.1,?_⟩,?_⟩
  · intro s hs hu
    refine ⟨?_,fun h => all_of_polar hs ((hv.2 s hs hu).mpr h)⟩
    rintro ⟨a,k,c,R,ψ,F,D,ha,hR,hR',hψ,hp,hsm,hd,hdet,hen,hf,hm⟩
    by_cases inside : a≤1
    · have h0 : (0:ℂ)∈closedBall (a:ℂ) 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using inside
      have center := center_conformal ha inside (hd _ h0) (hdet _ h0) (fun r => |R r|)
        (fun z hz => by rw [hf z hz,norm_polar])
      have en := hen _ h0
      rw [center.2] at en
      field_simp [hs.ne'] at en
      have q : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<s+1)]
      exact False.elim (by nlinarith only [en,sq_pos_of_pos q])
    have ext := lt_of_not_ge inside
    rw [max_eq_right (by linarith : 0≤a-1)] at hR hR' hψ hp
    have pos (r : ℝ) (hr : r∈Icc (a-1) (a+1)) := hp r hr (by linarith [hr.1])
    have smooth (z : ℂ) (hz : z∈sphere (a:ℂ) 1) : ContDiffAt ℝ 1 F z :=
      (hsm z (sphere_subset_closedBall hz)).of_le (by simp)
    rcases lt_trichotomy k 0 with neg|zero|positive
    · have bound := negative_scale_bound ext neg hs hu hR hR' hψ pos hd hdet hen smooth hf hm
      by_contra! h
      have l : 14/25 ≤ s := by linarith [hv.1.1]
      nlinarith only [bound,(sq_le_sq₀ (by norm_num : (0:ℝ)≤14/25) hs.le).mpr l]
    · have law := (signed_radial_law ext hs hu hR' hψ hd hdet hen hf a ⟨by linarith,by linarith⟩).1
      rw [zero,zero_mul,zero_div,mul_zero] at law
      linarith
    · exact requires_subcritical ext positive hs hu hR hR' hψ pos hd hdet hen smooth hf hm
        (by linarith [hv.1.1]) (by linarith [hv.1.2.1]) hv.1.2.2
  · intro y hy
    apply height_strictMono.injOn (x₁:=y) (x₂:=v) _ _ (hy.1.2.2.trans hv.1.2.2.symm)
    · exact ⟨by linarith [hy.1.1],by linarith [hy.1.2.1]⟩
    · exact ⟨by linarith [hv.1.1],by linarith [hv.1.2.1]⟩
end OMA.Equivariant

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric
open Equivariant

private noncomputable def width (a r : ℝ) : ℝ := arccos ((r^2+a^2-1)/(2*a*r))
private def sector (a : ℝ) : Set (ℝ×ℝ) := {p | p.1∈Ioo (a-1) (a+1) ∧ |p.2|<width a p.1}

theorem width_bounds {a r : ℝ} (ha : 1<a) (hr : r∈Ioo (a-1) (a+1)) :
    0<width a r ∧ width a r<π/2 ∧ cos (width a r)=(r^2+a^2-1)/(2*a*r) := by
  have rp : 0<r := by linarith [hr.1]
  have dp : 0<2*a*r := by have ap : 0<a := by linarith
                          positivity
  have cp : 0<(r^2+a^2-1)/(2*a*r) := div_pos (by nlinarith [sq_nonneg r,mul_pos (sub_pos.mpr ha) (by linarith : 0<a+1)]) dp
  have cu : (r^2+a^2-1)/(2*a*r)<1 := (div_lt_one dp).mpr (by nlinarith [mul_pos (sub_pos.mpr hr.1) (sub_pos.mpr hr.2)])
  exact ⟨arccos_pos.mpr cu,arccos_lt_pi_div_two.mpr cp,cos_arccos (by linarith) cu.le⟩

theorem sector_open {a : ℝ} (ha : 1<a) : IsOpen (sector a) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  obtain ⟨hr,ht⟩ := hp
  have rp : 0<p.1 := by linarith [hr.1]
  have dp : 2*a*p.1≠0 := by positivity
  have wc : ContinuousAt (fun q : ℝ×ℝ => width a q.1) p := by unfold width; fun_prop (disch := assumption)
  have m₁ := continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hr)
  have m₂ := (continuous_snd.continuousAt.abs).eventually_lt wc ht
  exact Filter.mem_of_superset (Filter.inter_mem m₁ m₂) (fun _ x => x)

private theorem dist_polar_sq (a r t : ℝ) : dist (polar r t) (a:ℂ)^2=r^2+a^2-2*a*r*cos t := by
  rw [Complex.dist_eq,Complex.sq_norm,Complex.normSq_apply]
  simp [polar]
  linear_combination r^2*(cos_sq_add_sin_sq t)

theorem sector_inside {a r t : ℝ} (ha : 1<a) (hr : r∈Ioo (a-1) (a+1)) (ht : |t|<width a r) :
    polar r t∈ball (a:ℂ) 1 := by
  obtain ⟨wp,wu,ce⟩ := width_bounds ha hr
  have d : 0<2*a*r := mul_pos (by linarith) (by linarith [hr.1])
  have eq := (eq_div_iff d.ne').mp ce
  have co := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg t) (by linarith [pi_pos] : width a r≤π) ht
  rw [cos_abs] at co
  have sq := dist_polar_sq a r t
  change dist (polar r t) (a:ℂ)<1
  nlinarith only [sq,eq,mul_lt_mul_of_pos_left co d,(dist_nonneg : 0≤dist (polar r t) (a:ℂ))]

theorem sector_closed_angle {a r t : ℝ} (ha : 1<a) (hr : r∈Ioo (a-1) (a+1))
    (ang : |t|<π/2) (hz : polar r t∈closedBall (a:ℂ) 1) : |t|≤width a r := by
  obtain ⟨w0,w1,ce⟩ := width_bounds ha hr
  have d : 0<2*a*r := mul_pos (by linarith) (by linarith [hr.1])
  have eq := (eq_div_iff d.ne').mp ce
  by_contra! h
  have co := cos_lt_cos_of_nonneg_of_le_pi w0.le (by linarith [pi_pos] : |t|≤π) h
  rw [cos_abs] at co
  have sq := dist_polar_sq a r t
  have ub := (sq_le_sq₀ ((dist_nonneg : 0≤dist (polar r t) (a:ℂ))) (by norm_num : (0:ℝ)≤1)).mpr hz
  nlinarith only [sq,ub,eq,mul_lt_mul_of_pos_left co d]

theorem sector_axis {a r : ℝ} (ha : 1<a) (hr : r∈Ioo (a-1) (a+1)) : (r,0)∈sector a :=
  ⟨hr,by simpa using (width_bounds ha hr).1⟩

end OMA.Concentric

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric
open Equivariant

private theorem phase_lift_smooth {F l : ℂ→ℂ} {z : ℂ}
    (hF : ContDiffAt ℝ ∞ F z) (hl : ContinuousAt l z)
    (he : (fun x => Complex.exp (l x)) =ᶠ[𝓝 z] F) : ContDiffAt ℝ ∞ l z := by
  have ez := he.eq_of_nhds
  have nz : F z≠0 := ez ▸ Complex.exp_ne_zero _
  let g := fun x => F x/F z
  have one : g z=1 := div_self nz
  have sm : ContDiffAt ℝ ∞ (fun x => l z+Complex.log (g x)) z := by
    have sl : ContDiffAt ℝ ∞ Complex.log (g z) := (Complex.contDiffAt_log (one ▸ Complex.one_mem_slitPlane)).restrict_scalars ℝ
    have sg : ContDiffAt ℝ ∞ g z := hF.div_const _
    exact contDiffAt_const.add (sl.comp z sg)
  apply sm.congr_of_eventuallyEq
  have near : ∀ᶠ x in 𝓝 z, (l x-l z).im∈Ioo (-π) π :=
    (Complex.imCLM.continuous.continuousAt.comp (hl.sub continuousAt_const)).eventually_mem
      (isOpen_Ioo.mem_nhds (by simpa using (show (0:ℝ)∈Ioo (-π) π from ⟨neg_lt_zero.mpr pi_pos,pi_pos⟩)))
  filter_upwards [near,he] with x hx ex
  have e : g x=Complex.exp (l x-l z) := by rw [Complex.exp_sub,ex,ez]
  rw [e,Complex.log_exp hx.1 hx.2.le]
  abel

/-- A nonzero smooth complex-valued function on an open disk has a smooth real angle lift there. -/
theorem smooth_phase_on_ball {F : ℂ→ℂ} {a : ℂ}
    (hF : ∀ z∈ball a 1, ContDiffAt ℝ ∞ F z) (hn : ∀ z∈ball a 1,F z≠0) :
    ∃ φ : ℂ→ℝ, (∀ z∈ball a 1,ContDiffAt ℝ ∞ φ z) ∧
      ∀ z∈ball a 1,F z=polar ‖F z‖ (φ z) := by
  haveI : ContractibleSpace (ball a 1) := (convex_ball a 1).contractibleSpace ⟨a,by simp⟩
  have simply : IsSimplyConnected (ball a 1) := by unfold IsSimplyConnected; infer_instance
  obtain ⟨l,hl,e⟩ := Complex.exists_continuousOn_eqOn_exp_comp simply isOpen_ball
    (show ContinuousOn F (ball a 1) from fun z hz => (hF z hz).continuousAt.continuousWithinAt)
    (show (0:ℂ)∉F '' ball a 1 from fun ⟨z,hz,eq⟩ => hn z hz eq)
  refine ⟨fun z => (l z).im,?_,?_⟩
  · intro z hz
    apply Complex.imCLM.contDiff.contDiffAt.comp z
    apply phase_lift_smooth (hF z hz) (hl.continuousAt (isOpen_ball.mem_nhds hz))
    filter_upwards [isOpen_ball.mem_nhds hz] with x hx
    exact e hx
  · intro z hz
    have eq := e hz
    change Complex.exp (l z)=F z at eq
    rw [← eq,Complex.norm_exp]
    apply Complex.ext <;> simp [polar,Complex.exp_re,Complex.exp_im]

end OMA.Concentric

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric
open Equivariant

private theorem unit_frame (D : ℂ→L[ℝ]ℂ) (t : ℝ) :
    let U := D (polar 1 t); let V := D (Complex.I*polar 1 t)
    U.re*V.im - V.re*U.im=D.det ∧ ‖U‖^2+‖V‖^2=‖D 1‖^2+‖D Complex.I‖^2 := by
  let X := D 1
  let Y := D Complex.I
  have U : polar 1 t=cos t • (1:ℂ)+sin t • Complex.I := by
    apply Complex.ext <;> simp [polar,Complex.real_smul,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have V : Complex.I*polar 1 t=(-sin t) • (1:ℂ)+cos t • Complex.I := by
    apply Complex.ext <;> simp [polar,Complex.real_smul,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
  have u := congrArg D U
  have v := congrArg D V
  rw [map_add,map_smul,map_smul] at u v
  dsimp only
  rw [u,v,polar_determinant]
  constructor
  · simp [Complex.real_smul,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
    linear_combination ((D 1).re*(D Complex.I).im - (D Complex.I).re*(D 1).im)*(cos_sq_add_sin_sq t)
  · simp [Complex.sq_norm,Complex.normSq_apply,Complex.real_smul,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]
    linear_combination ((D 1).re^2+(D 1).im^2+(D Complex.I).re^2+(D Complex.I).im^2)*(cos_sq_add_sin_sq t)

theorem frame_laws {D : ℂ→L[ℝ]ℂ} {r b v A t p E : ℝ} (rp : 0<r)
    (det : D.det=1) (en : ‖D 1‖^2+‖D Complex.I‖^2=E)
    (h₁ : D (polar 1 t)=polar b p+Complex.I*polar v p)
    (h₂ : D (r • (Complex.I*polar 1 t))=Complex.I*polar (A*r) p) :
    b*A=1 ∧ b^2+v^2+A^2=E := by
  obtain ⟨de,ener⟩ := unit_frame D t
  have e : D (Complex.I*polar 1 t)=Complex.I*polar A p := by
    apply smul_right_injective _ rp.ne'
    change r • D (Complex.I*polar 1 t)=r • (Complex.I*polar A p)
    rw [← map_smul,h₂]
    apply Complex.ext <;> simp [polar,Complex.real_smul,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin] <;> ring
  rw [h₁,e,det] at de
  rw [h₁,e,en] at ener
  simp [polar,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin] at de
  simp [Complex.sq_norm,Complex.normSq_apply,polar,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin] at ener
  exact ⟨by linear_combination de-b*A*(cos_sq_add_sin_sq p),
    by linear_combination ener-(b^2+v^2+A^2)*(cos_sq_add_sin_sq p)⟩

theorem polar_curve_deriv {R φ : ℝ→ℝ} {r' p' x : ℝ} (hR : HasDerivAt R r' x) (hφ : HasDerivAt φ p' x) :
    HasDerivAt (fun t => polar (R t) (φ t))
      (polar r' (φ x)+Complex.I*polar (R x*p') (φ x)) x := by
  apply (Equivariant.mk_deriv (hR.mul hφ.cos) (hR.mul hφ.sin)).congr_deriv
  apply Complex.ext <;> simp [polar,Complex.mul_re,Complex.mul_im] <;> ring

end OMA.Concentric

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric
open Equivariant

theorem polar_smooth : ContDiff ℝ ∞ (fun p : ℝ×ℝ => polar p.1 p.2) := by
  have E : (fun p : ℝ×ℝ => polar p.1 p.2) = fun p =>
      (((p.1*cos p.2:ℝ):ℂ)+((p.1*sin p.2:ℝ):ℂ)*Complex.I) := by
    funext p; exact Complex.mk_eq_add_mul_I _ _
  rw [E]
  apply ContDiff.add
  · exact Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_snd.cos)
  · exact (Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_snd.sin)).mul contDiff_const

theorem angular_curve (r t : ℝ) : HasDerivAt (fun u => polar r u) (r • (Complex.I*polar 1 t)) t := by
  have h := polar_curve_deriv (hasDerivAt_const t r) (hasDerivAt_id' t)
  apply h.congr_deriv
  apply Complex.ext <;> simp [polar,Complex.real_smul,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin] <;> ring

private theorem radial_curve (r t : ℝ) : HasDerivAt (fun u => polar u t) (polar 1 t) r := by
  have h := polar_curve_deriv (hasDerivAt_id' r) (hasDerivAt_const r t)
  apply h.congr_deriv
  apply Complex.ext <;> simp [polar,Complex.mul_re,Complex.mul_im,← Complex.ofReal_cos,← Complex.ofReal_sin]

theorem chart_laws {F : ℂ→ℂ} {a E : ℝ} {D : ℂ→ℂ→L[ℝ]ℂ} {R : ℝ→ℝ} {φ : ℝ×ℝ→ℝ}
    (ha : 1<a) (hR : ∀ r∈Ioo (a-1) (a+1), ContDiffAt ℝ ∞ R r)
    (hφ : ∀ p∈sector a,ContDiffAt ℝ ∞ φ p)
    (value : ∀ r t, (r,t)∈sector a → F (polar r t)=polar (R r) (φ (r,t)))
    (hd : ∀ z∈ball (a:ℂ) 1, HasFDerivAt F (D z) z)
    (det : ∀ z∈ball (a:ℂ) 1,(D z).det=1)
    (en : ∀ z∈ball (a:ℂ) 1,‖D z 1‖^2+‖D z Complex.I‖^2=E) :
    ∀ r t, (r,t)∈sector a →
      deriv R r*(R r * deriv (fun u => φ (r,u)) t/r)=1 ∧
      (deriv R r)^2+(R r*deriv (fun u => φ (u,t)) r)^2+(R r*deriv (fun u => φ (r,u)) t/r)^2=E := by
  intro r t sec
  have rp : 0<r := by linarith [sec.1.1]
  have zmem := sector_inside ha sec.1 sec.2
  have R' := ((hR r sec.1).differentiableAt (by simp)).hasDerivAt
  have φr : DifferentiableAt ℝ (fun u => φ (u,t)) r :=
    ((hφ _ sec).differentiableAt (by simp)).comp r (differentiableAt_id.prodMk (differentiableAt_const t))
  have φt : DifferentiableAt ℝ (fun u => φ (r,u)) t :=
    ((hφ _ sec).differentiableAt (by simp)).comp t ((differentiableAt_const r).prodMk differentiableAt_id)
  have er : (fun u => F (polar u t)) =ᶠ[𝓝 r] (fun u => polar (R u) (φ (u,t))) := by
    have nb := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds ((sector_open ha).mem_nhds sec)
    filter_upwards [nb] with u hu; exact value u t hu
  have et : (fun u => F (polar r u)) =ᶠ[𝓝 t] (fun u => polar (R r) (φ (r,u))) := by
    have nb := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ((sector_open ha).mem_nhds sec)
    filter_upwards [nb] with u hu; exact value r u hu
  have r₁ := (hd _ zmem).comp_hasDerivAt r (radial_curve r t)
  have r₂ := polar_curve_deriv R' φr.hasDerivAt
  have t₁ := (hd _ zmem).comp_hasDerivAt t (angular_curve r t)
  have t₂ := polar_curve_deriv (hasDerivAt_const t (R r)) φt.hasDerivAt
  have je := t₁.unique (t₂.congr_of_eventuallyEq et)
  apply frame_laws rp (det _ zmem) (en _ zmem) (r₁.unique (r₂.congr_of_eventuallyEq er))
  have zero : polar 0 (φ (r,t))=0 := by apply Complex.ext <;> simp [polar]
  rw [div_mul_cancel₀ _ rp.ne']
  simpa only [zero,zero_add] using je
end OMA.Concentric

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric

/-- With radial output norm, the area equation fixes the angular derivative on each radius.
Constant energy then forces its slope to be independent of that radius. -/
theorem affine_phase {a E : ℝ} {R : ℝ→ℝ} {φ : ℝ×ℝ→ℝ} (ha : 1<a)
    (hp : ∀ r∈Ioo (a-1) (a+1), 0<R r)
    (hR : ∀ r∈Ioo (a-1) (a+1), ContDiffAt ℝ ∞ R r)
    (hφ : ∀ p∈sector a, ContDiffAt ℝ ∞ φ p)
    (laws : ∀ r t, (r,t)∈sector a →
      deriv R r*(R r * deriv (fun u => φ (r,u)) t/r)=1 ∧
      (deriv R r)^2+(R r*deriv (fun u => φ (u,t)) r)^2+(R r*deriv (fun u => φ (r,u)) t/r)^2=E) :
    ∃ (k : ℝ) (ψ : ℝ→ℝ), k≠0 ∧ DifferentiableOn ℝ ψ (Ioo (a-1) (a+1)) ∧
      ∀ r t, (r,t)∈sector a → φ (r,t)=ψ r+k*t := by
  let I := Ioo (a-1) (a+1)
  let K := fun r => r/(R r*deriv R r)
  let ψ := fun r => φ (r,0)
  have nonzero (r : ℝ) (hr : r∈I) : deriv R r≠0 := by
    intro e
    have d := (laws r 0 (sector_axis ha hr)).1
    rw [e,zero_mul] at d
    norm_num at d
  have kd (r : ℝ) (hr : r∈I) : DifferentiableAt ℝ K r := by
    apply differentiableAt_id.div
    · apply (hR _ hr).differentiableAt (by simp) |>.mul
      exact ((hR _ hr).derivWithin (m:=1) (by change ((2:ℕ∞):WithTop ℕ∞) ≤ ((⊤:ℕ∞):WithTop ℕ∞); exact WithTop.coe_le_coe.mpr le_top)).differentiableAt (by norm_num)
    · exact mul_ne_zero (hp r hr).ne' (nonzero r hr)
  have angleDiff {r t : ℝ} (h : (r,t)∈sector a) : DifferentiableAt ℝ (fun u => φ (r,u)) t :=
    (hφ _ h).differentiableAt (by simp) |>.comp t (differentiableAt_const r |>.prodMk differentiableAt_id)
  have radDiff {r t : ℝ} (h : (r,t)∈sector a) : DifferentiableAt ℝ (fun u => φ (u,t)) r :=
    (hφ _ h).differentiableAt (by simp) |>.comp r (differentiableAt_id.prodMk (differentiableAt_const t))
  have angle {r t : ℝ} (h : (r,t)∈sector a) : deriv (fun u => φ (r,u)) t=K r := by
    have rr : 0<r := by linarith [h.1.1]
    have d := (laws r t h).1
    field_simp [rr.ne'] at d
    apply (eq_div_iff (mul_ne_zero (hp r h.1).ne' (nonzero r h.1))).mpr
    linarith
  have affine {r t : ℝ} (h : (r,t)∈sector a) : φ (r,t)=ψ r+K r*t := by
    let W := width a r
    have zmem : (0:ℝ)∈Ioo (-W) W := abs_lt.mp (by simpa [W] using (width_bounds ha h.1).1)
    have hsec {u : ℝ} (hu : u∈Ioo (-W) W) : (r,u)∈sector a := ⟨h.1,abs_lt.mpr hu⟩
    have dif (u : ℝ) (hu : u∈Ioo (-W) W) : HasDerivAt (fun v => φ (r,v)-K r*v) 0 u := by
      have g := (angleDiff (hsec hu)).hasDerivAt
      rw [angle (hsec hu)] at g
      simpa [Pi.sub_def] using! g.sub ((hasDerivAt_id' u).const_mul (K r))
    have co := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (dif u hu).differentiableAt.differentiableWithinAt) (fun u hu => (dif u hu).deriv)
      (abs_lt.mp h.2) zmem
    dsimp [ψ] at *
    linarith
  have ψd (r : ℝ) (hr : r∈I) : DifferentiableAt ℝ ψ r := radDiff (sector_axis ha hr)
  have kr (r : ℝ) (hr : r∈I) : deriv K r=0 := by
    let u := width a r/2
    have wu : 0<width a r := (width_bounds ha hr).1
    have up : 0<u := by dsimp [u]; linarith
    have hp' : (r,u)∈sector a := ⟨hr,by rw [abs_of_pos up]; dsimp [u]; linarith⟩
    have hm' : (r,-u)∈sector a := ⟨hr,by rw [abs_neg]; exact hp'.2⟩
    have en (t : ℝ) (h : (r,t)∈sector a) :
        (deriv R r)^2+(R r*(deriv ψ r+deriv K r*t))^2+(R r*K r/r)^2=E := by
      have near : (fun x => φ (x,t)) =ᶠ[𝓝 r] (fun x => ψ x+K x*t) := by
        have nb := (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds ((sector_open ha).mem_nhds h)
        filter_upwards [nb] with x hx
        exact affine hx
      have dt := ((ψd r hr).hasDerivAt.add ((kd r hr).hasDerivAt.mul_const t)).deriv
      change deriv (fun x => ψ x+K x*t) r=_ at dt
      have et := (laws r t h).2
      rw [angle h,near.deriv_eq,dt] at et
      exact et
    have Eq : 2*(R r*u*deriv K r)^2=0 := by
      linear_combination (en u hp')+(en (-u) hm')-2*(en 0 (sector_axis ha hr))
    rcases mul_eq_zero.mp Eq with h|h
    · norm_num at h
    · exact (mul_eq_zero.mp (pow_eq_zero_iff (by norm_num : 2≠0) |>.mp h)).resolve_left (mul_ne_zero (hp r hr).ne' up.ne')
  obtain ⟨k,con⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr => (kd r hr).differentiableWithinAt) kr
  have haI : a∈I := ⟨by linarith,by linarith⟩
  refine ⟨k,ψ,?_,(fun r hr => (ψd r hr).differentiableWithinAt),?_⟩
  · rw [← con a haI]
    exact div_ne_zero (by linarith) (mul_ne_zero (hp a haI).ne' (nonzero a haI))
  · intro r t h
    rw [affine h,con r h.1]
end OMA.Concentric

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric
open Equivariant

theorem axis_in_ball {a r : ℝ} (hr : r∈Ioo (a-1) (a+1)) : (r:ℂ)∈ball (a:ℂ) 1 := by
  rw [mem_ball,Complex.dist_eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_lt.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem axis_in_closed {a r : ℝ} (hr : r∈Icc (a-1) (a+1)) : (r:ℂ)∈closedBall (a:ℂ) 1 := by
  rw [mem_closedBall,Complex.dist_eq,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [hr.1],by linarith [hr.2]⟩

theorem open_radii {a : ℝ} (ha : 1<a) {z : ℂ} (hz : z∈ball (a:ℂ) 1) :
    ‖z‖∈Ioo (a-1) (a+1) := by
  change dist z (a:ℂ)<1 at hz
  rw [dist_eq_norm] at hz
  have h := norm_sub_norm_le z (a:ℂ)
  have g := norm_sub_norm_le (a:ℂ) z
  rw [norm_sub_rev] at g
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<a)] at h g
  exact ⟨by linarith,by linarith⟩

/-- An invertible differential excludes a collapsed circle of positive radius in the disk
interior. The radial norm function is then automatically smooth at every interior radius. -/
theorem radial_regularity {a : ℝ} {F : ℂ→ℂ} {D : ℂ→ℂ→L[ℝ]ℂ} {R : ℝ→ℝ} (ha : 1<a)
    (smooth : ∀z∈closedBall (a:ℂ) 1,ContDiffAt ℝ ∞ F z)
    (hd : ∀z∈closedBall (a:ℂ) 1,HasFDerivAt F (D z) z)
    (hj : ∀z∈closedBall (a:ℂ) 1,(D z).det=1)
    (rad : ∀z∈closedBall (a:ℂ) 1, ‖F z‖=R ‖z‖) :
    ContinuousOn R (Icc (a-1) (a+1)) ∧ (∀r∈Ioo (a-1) (a+1),0<R r ∧ ContDiffAt ℝ ∞ R r) ∧
    ∀z∈ball (a:ℂ) 1,F z≠0 := by
  have eq (r : ℝ) (hr : r∈Icc (a-1) (a+1)) : ‖F (r:ℂ)‖=R r := by
    have e := rad _ (axis_in_closed hr)
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hr.1] : 0<r)] using e
  have nz (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) : 0<R r := by
    have rp : 0<r := by linarith [hr.1]
    have J := axis_in_closed (show r∈Icc (a-1) (a+1) from ⟨hr.1.le,hr.2.le⟩)
    have val := eq r ⟨hr.1.le,hr.2.le⟩
    rw [← val]
    by_contra! h
    have zero := le_antisymm h (norm_nonneg _)
    have pol : polar r 0=(r:ℂ) := by apply Complex.ext <;> simp [polar]
    have mem : polar r 0∈ball (a:ℂ) 1 := pol ▸ axis_in_ball hr
    have nb := (angular_curve r 0).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds mem)
    have ident : (fun t => F (polar r t)) =ᶠ[𝓝 0] (fun _ => 0) := by
      filter_upwards [nb] with t ht
      apply norm_eq_zero.mp
      rw [rad _ (ball_subset_closedBall ht),norm_polar,abs_of_pos rp,←val,zero]
    have hpol : HasFDerivAt F (D (r:ℂ)) (polar r 0) := by rw [pol]; exact hd _ J
    have jet := hpol.comp_hasDerivAt 0 (angular_curve r 0)
    have dr := jet.unique ((hasDerivAt_const (0:ℝ) (0:ℂ)).congr_of_eventuallyEq ident)
    have p1 : polar 1 0=(1:ℂ) := by apply Complex.ext <;> norm_num [polar]
    rw [p1,mul_one,map_smul] at dr
    have zeroI : D (r:ℂ) Complex.I=0 := (smul_eq_zero.mp dr).resolve_left rp.ne'
    have det := hj _ J
    rw [polar_determinant,zeroI] at det
    norm_num at det
  refine ⟨?_,?_,?_⟩
  · have c : ContinuousOn (fun r : ℝ => ‖F (r:ℂ)‖) (Icc (a-1) (a+1)) := fun r hr =>
      ((smooth _ (axis_in_closed hr)).continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
    exact c.congr (fun r hr => (eq r hr).symm)
  · intro r hr
    have val := nz r hr
    have zmem := axis_in_closed (show r∈Icc (a-1) (a+1) from ⟨hr.1.le,hr.2.le⟩)
    have nf : F (r:ℂ)≠0 := norm_pos_iff.mp ((eq r ⟨hr.1.le,hr.2.le⟩).symm ▸ val)
    refine ⟨val,?_⟩
    have c := ((smooth _ zmem).comp r Complex.ofRealCLM.contDiff.contDiffAt).norm ℝ nf
    apply c.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    exact (eq t ⟨ht.1.le,ht.2.le⟩).symm
  · intro z hz
    exact norm_pos_iff.mp ((rad _ (ball_subset_closedBall hz)).symm ▸ nz _ (open_radii ha hz))
end OMA.Concentric

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric

/-- Bounded energy and the area equation prevent collapse at either end radius. -/
theorem ends_positive {a E k : ℝ} {R ψ : ℝ→ℝ} {φ : ℝ×ℝ→ℝ} (ha : 1<a)
    (hc : ContinuousOn R (Icc (a-1) (a+1)))
    (hn : ∀r∈Icc (a-1) (a+1),0≤R r)
    (eq : ∀r t,(r,t)∈sector a → φ (r,t)=ψ r+k*t)
    (laws : ∀ r t, (r,t)∈sector a →
      deriv R r*(R r * deriv (fun u => φ (r,u)) t/r)=1 ∧
      (deriv R r)^2+(R r*deriv (fun u => φ (u,t)) r)^2+(R r*deriv (fun u => φ (r,u)) t/r)^2=E) :
    ∀r∈Icc (a-1) (a+1),0<R r := by
  have lower (r : ℝ) (hr : r∈Ioo (a-1) (a+1)) : r^2≤E*(k*R r)^2 := by
    have mem := sector_axis ha hr
    have near : (fun t => φ (r,t)) =ᶠ[𝓝 0] (fun t => ψ r+k*t) := by
      have nb := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds ((sector_open ha).mem_nhds mem)
      filter_upwards [nb] with t ht; exact eq r t ht
    have angle : deriv (fun t => φ (r,t)) 0=k := by
      rw [near.deriv_eq]
      simpa using ((hasDerivAt_const (0:ℝ) (ψ r)).add ((hasDerivAt_id' 0).const_mul k)).deriv
    obtain ⟨j,e⟩ := laws r 0 mem
    rw [angle] at j e
    have rp : r≠0 := by linarith [hr.1]
    field_simp [rp] at j
    have b : (deriv R r)^2≤E := by nlinarith only [e,sq_nonneg (R r*deriv (fun u => φ (u,0)) r),sq_nonneg (R r*k/r)]
    calc r^2 = (deriv R r)^2*(k*R r)^2 := by linear_combination -(r+deriv R r*R r*k)*j
         _ ≤ _ := mul_le_mul_of_nonneg_right b (sq_nonneg _)
  have cl := closure_minimal (s:=Ioo (a-1) (a+1)) (t:={r∈Icc (a-1) (a+1) | r^2≤E*(k*R r)^2})
    (fun r hr => ⟨⟨hr.1.le,hr.2.le⟩,lower r hr⟩) (isClosed_Icc.isClosed_le (by fun_prop) (by fun_prop))
  rw [closure_Ioo (by linarith : a-1≠a+1)] at cl
  intro r hr
  have p := (cl hr).2
  have rp : 0<r := by linarith [hr.1]
  by_contra! h
  rw [le_antisymm h (hn r hr)] at p
  nlinarith [sq_pos_of_pos rp]
end OMA.Concentric

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric
open Equivariant

private theorem from_angle (z : ℂ) : polar ‖z‖ z.arg=z :=
  Complex.ext (Complex.norm_mul_cos_arg z) (Complex.norm_mul_sin_arg z)

private theorem closed_radii {a : ℝ} (ha : 1<a) {z : ℂ} (hz : z∈closedBall (a:ℂ) 1) :
    ‖z‖∈Icc (a-1) (a+1) := by
  change dist z (a:ℂ)≤1 at hz
  rw [dist_eq_norm] at hz
  have h := norm_sub_norm_le z (a:ℂ)
  have g := norm_sub_norm_le (a:ℂ) z
  rw [norm_sub_rev] at g
  simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<a)] at h g
  exact ⟨by linarith,by linarith⟩

private theorem endpoint_axis {a : ℝ} (ha : 1<a) {z : ℂ} (hz : z∈closedBall (a:ℂ) 1)
    (endpt : ‖z‖=a-1 ∨ ‖z‖=a+1) : z=(‖z‖:ℂ) := by
  change dist z (a:ℂ)≤1 at hz
  rw [dist_eq_norm] at hz
  have ub := (sq_le_sq₀ (norm_nonneg (z-(a:ℂ))) (by norm_num : (0:ℝ)≤1)).mpr hz
  rw [Complex.sq_norm,Complex.normSq_apply] at ub
  simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero,one_pow] at ub
  have normsq := Complex.sq_norm z
  rw [Complex.normSq_apply] at normsq
  have reub := Complex.re_le_norm z
  have eq : z.re=‖z‖ := by
    apply le_antisymm reub
    by_contra! h
    have pos := mul_pos (show 0<a by linarith) (sub_pos.mpr h)
    rcases endpt with l|u
    · rw [l] at normsq pos
      nlinarith only [ub,normsq,pos]
    · rw [u] at normsq pos
      nlinarith only [ub,normsq,pos]
  apply Complex.ext
  · exact eq
  · change z.im=0
    rw [eq] at normsq
    nlinarith [sq_nonneg z.im]

/-- An affine angular formula on the open disk extends to its boundary. The two
end circles meet the disk only at a positive point of the real axis. -/
theorem extend_phase {a k : ℝ} {F : ℂ→ℂ} {R ψ : ℝ→ℝ} (ha : 1<a)
    (hs : ∀z∈closedBall (a:ℂ) 1, ContDiffAt ℝ ∞ F z)
    (rad : ∀z∈closedBall (a:ℂ) 1, ‖F z‖=R ‖z‖)
    (hψ : DifferentiableOn ℝ ψ (Ioo (a-1) (a+1)))
    (eq : ∀r t, (r,t)∈sector a → F (polar r t)=polar (R r) (ψ r+k*t)) :
    ∃ p : ℝ→ℝ, DifferentiableOn ℝ p (Ioo (a-1) (a+1)) ∧
      ∀z∈closedBall (a:ℂ) 1, F z=polar (R ‖z‖) (p ‖z‖+k*z.arg) := by
  let I := Ioo (a-1) (a+1)
  let p := fun r => if r∈I then ψ r else (F (r:ℂ)).arg
  refine ⟨p,hψ.congr (fun r hr => by change (if r∈I then ψ r else (F (r:ℂ)).arg)=ψ r; exact if_pos hr),?_⟩
  intro z hz
  let r := ‖z‖
  have rc : r∈Icc (a-1) (a+1) := closed_radii ha hz
  by_cases hr : r∈I
  · have zp : 0<z.re := by
      have t := Complex.abs_re_le_norm (z-(a:ℂ))
      have b : ‖z-(a:ℂ)‖≤1 := by simpa only [mem_closedBall,dist_eq_norm] using hz
      simp only [Complex.sub_re,Complex.ofReal_re] at t
      linarith [(abs_le.mp (t.trans b)).1]
    have w := (width_bounds ha hr).1
    have clos : closure (Ioo (-width a r) (width a r))=Icc (-width a r) (width a r) := closure_Ioo (by linarith)
    have polarcont : Continuous (fun t => polar r t) := continuous_iff_continuousAt.mpr (fun t => (angular_curve r t).continuousAt)
    have closedmem : ∀t∈Icc (-width a r) (width a r),polar r t∈closedBall (a:ℂ) 1 := by
      have c := closure_minimal (s:=Ioo (-width a r) (width a r)) (t:=(fun t => polar r t) ⁻¹' closedBall (a:ℂ) 1)
        (fun t ht => ball_subset_closedBall (sector_inside ha hr (abs_lt.mpr ht))) (isClosed_closedBall.preimage polarcont)
      rwa [clos] at c
    have E : EqOn (fun t => F (polar r t)) (fun t => polar (R r) (ψ r+k*t)) (Ioo (-width a r) (width a r)) :=
      fun t ht => eq r t ⟨hr,abs_lt.mpr ht⟩
    have EC : EqOn (fun t => F (polar r t)) (fun t => polar (R r) (ψ r+k*t)) (Icc (-width a r) (width a r)) := by
      apply E.of_subset_closure
      · intro t ht; exact ((hs _ (closedmem t ht)).continuousAt.comp polarcont.continuousAt).continuousWithinAt
      · exact (polar_smooth.continuous.comp (continuous_const.prodMk (continuous_const.add (continuous_const.mul continuous_id)))).continuousOn
      · exact Ioo_subset_Icc_self
      · rw [clos]
    have hangle := sector_closed_angle ha hr (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl zp))
      (show polar r z.arg∈closedBall (a:ℂ) 1 by rw [show polar r z.arg=z from from_angle z]; exact hz)
    have atz := EC (abs_le.mp hangle)
    change F (polar r z.arg)=polar (R r) (ψ r+k*z.arg) at atz
    rw [show polar r z.arg=z from from_angle z] at atz
    change F z=polar (R r) (p r+k*z.arg)
    simpa only [p,if_pos hr] using atz
  · have ep : r=a-1 ∨ r=a+1 := by
      by_cases l : r=a-1
      · exact Or.inl l
      · exact Or.inr (rc.2.eq_of_not_lt (fun u => hr ⟨lt_of_le_of_ne rc.1 (Ne.symm l),u⟩))
    have zx := endpoint_axis ha hz ep
    have rp : 0<r := by linarith [rc.1]
    have za : z.arg=0 := by
      calc z.arg = (r:ℂ).arg := congrArg Complex.arg zx
           _ = 0 := Complex.arg_ofReal_of_nonneg rp.le
    change F z=polar (R r) (p r+k*z.arg)
    rw [za,mul_zero,add_zero,show p r=(F (r:ℂ)).arg by simp [p,hr],← zx,←rad z hz]
    exact (from_angle (F z)).symm
end OMA.Concentric

open Real Set Metric Filter
open scoped Topology ContDiff
namespace OMA.Concentric
open Equivariant PolarCutoff

/-- Arcs about the source origin have constant distance from the target origin.
The source unit disk has center a≥0 after rotation; the target unit disk has
arbitrary center c after translation. There is no assumption on the phase. -/
private def ConcentricFits (s : ℝ) : Prop :=
  ∃ (a : ℝ) (c : ℂ) (R : ℝ→ℝ) (F : ℂ→ℂ) (D : ℂ→ℂ→L[ℝ]ℂ), 0≤a ∧
    (∀ z∈closedBall (a:ℂ) 1, ContDiffAt ℝ ∞ F z) ∧
    (∀ z∈closedBall (a:ℂ) 1, HasFDerivAt F (D z) z) ∧
    (∀ z∈closedBall (a:ℂ) 1, (D z).det=1) ∧
    (∀ z∈closedBall (a:ℂ) 1, ‖D z 1‖^2+‖D z Complex.I‖^2=s^2+(1/s)^2) ∧
    (∀ z∈closedBall (a:ℂ) 1, ‖F z‖=R ‖z‖) ∧
    MapsTo F (closedBall (a:ℂ) 1) (closedBall c 1)

private theorem all_of_concentric {s : ℝ} (hs : 0<s) (hu : s<1) (h : ConcentricFits s) : AllPolarFits s := by
  obtain ⟨a,c,R,F,D,ha,smooth,hd,det,en,rad,hm⟩ := h
  by_cases inside : a≤1
  · have h0 : (0:ℂ)∈closedBall (a:ℂ) 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] using inside
    have ctr := center_conformal ha inside (hd _ h0) (det _ h0) R rad
    have e := en _ h0
    rw [ctr.2] at e
    field_simp [hs.ne'] at e
    have q : 0<1-s^2 := by nlinarith [mul_pos (sub_pos.mpr hu) (by linarith : 0<s+1)]
    exact False.elim (by nlinarith only [e,sq_pos_of_pos q])
  have ext := lt_of_not_ge inside
  obtain ⟨hc,reg,nz⟩ := radial_regularity ext smooth hd det rad
  obtain ⟨l,ls,lv⟩ := smooth_phase_on_ball (fun z hz => smooth z (ball_subset_closedBall hz)) nz
  let φ := fun p : ℝ×ℝ => l (polar p.1 p.2)
  have ps (p : ℝ×ℝ) (hp : p∈sector a) : ContDiffAt ℝ ∞ φ p :=
    (ls _ (sector_inside ext hp.1 hp.2)).comp p polar_smooth.contDiffAt
  have pv (r t : ℝ) (sec : (r,t)∈sector a) : F (polar r t)=polar (R r) (φ (r,t)) := by
    have zz := sector_inside ext sec.1 sec.2
    have n := rad _ (ball_subset_closedBall zz)
    rw [norm_polar,abs_of_pos (by linarith [sec.1.1] : 0<r)] at n
    exact (lv _ zz).trans (congrArg (fun q => polar q (φ (r,t))) n)
  have law := chart_laws ext (fun r hr => (reg r hr).2) ps pv (fun z hz => hd z (ball_subset_closedBall hz))
    (fun z hz => det z (ball_subset_closedBall hz)) (fun z hz => en z (ball_subset_closedBall hz))
  obtain ⟨k,ψ,_,dψ,aff⟩ := affine_phase ext (fun r hr => (reg r hr).1) (fun r hr => (reg r hr).2) ps law
  obtain ⟨p,dp,rep⟩ := extend_phase ext smooth rad dψ (fun r t sec => by rw [pv r t sec,aff r t sec])
  have rn (r : ℝ) (hr : r∈Icc (a-1) (a+1)) : 0≤R r := by
    have z := rad _ (axis_in_closed hr)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hr.1] : 0<r)] at z
    exact z ▸ norm_nonneg _
  have rp := ends_positive ext hc rn aff law
  refine ⟨a,k,c,R,p,F,D,ha,?_⟩
  rw [max_eq_right (by linarith : 0≤a-1)]
  exact ⟨hc,(fun r hr => ((reg r hr).2.differentiableAt (by simp)).differentiableWithinAt),dp,
    (fun r hr _ => rp r hr),smooth,hd,det,en,rep,hm⟩

/-- The angular dependence is forced by the prescribed differential invariants.
The same strict critical parameter therefore classifies all candidates that carry
concentric source arcs into concentric target circles, regardless of winding. -/
theorem concentric_threshold :
    ∃! v : ℝ, (56067/100000 < v ∧ v < 56068/100000 ∧ height v=1) ∧
      ∀ s : ℝ, 0<s → s<1 → (ConcentricFits s ↔ s<v) := by
  obtain ⟨v,hv,_⟩ := all_polar_threshold
  refine ⟨v,⟨hv.1,?_⟩,?_⟩
  · intro s hs hu
    refine ⟨fun h => (hv.2 s hs hu).mp (all_of_concentric hs hu h),?_⟩
    intro sv
    obtain ⟨a,k,c,R,ψ,F,D,ha,_,_,_,_,sm,hd,hj,en,val,hm⟩ := (hv.2 s hs hu).mpr sv
    exact ⟨a,c,fun r => |R r|,F,D,ha,sm,hd,hj,en,(fun z hz => by rw [val _ hz,norm_polar]),hm⟩
  · intro y hy
    apply height_strictMono.injOn (x₁:=y) (x₂:=v) _ _ (hy.1.2.2.trans hv.1.2.2.symm)
    · exact ⟨by linarith [hy.1.1],by linarith [hy.1.2.1]⟩
    · exact ⟨by linarith [hv.1.1],by linarith [hv.1.2.1]⟩
end OMA.Concentric
