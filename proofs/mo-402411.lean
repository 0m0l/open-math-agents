import OMAStatements.S_mo_402411

-- Counterexample for squares in the triangle with vertices
-- (-1/2, 0), (1/2, 0), and (0, 1).

open OMA.S_mo_402411 MeasureTheory Set

namespace MalfattiFour

def pt (x y : ℝ) : ℂ := ⟨x, y⟩

def corners (z u : ℂ) : Set ℂ := {z+u, z+Complex.I*u, z-u, z-Complex.I*u}

def sq (z u : ℂ) : Set ℂ := convexHull ℝ (corners z u)

lemma square_exp (z : ℂ) (r a : ℝ) :
    regularPolygon 4 z r a = sq z ((r : ℂ) * Complex.exp ((a : ℂ) * Complex.I)) := by
  let u := (r : ℂ) * Complex.exp ((a : ℂ) * Complex.I)
  unfold regularPolygon sq corners
  congr 1
  have hv (j : Fin 4) :
      z + (r : ℂ) * Complex.exp (((a + 2 * Real.pi * (j.val : ℝ) / ↑(4 : ℕ) : ℝ) : ℂ) * Complex.I)
        = z + u * Complex.I ^ (j : ℕ) := by
    have e : (((a + 2 * Real.pi * (j.val : ℝ) / ↑(4 : ℕ) : ℝ) : ℂ) * Complex.I)
        = (a : ℂ) * Complex.I + (j.val : ℂ) * ((Real.pi : ℂ) / 2 * Complex.I) := by
      push_cast
      ring
    rw [e, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    unfold u
    ring
  simp only [hv]
  ext w
  simp [Fin.exists_fin_succ, pow_succ, Complex.I_mul_I]
  constructor <;> (intro h; rcases h with h | h | h | h <;> first | exact Or.inl (by linear_combination -h) | exact Or.inr (Or.inl (by linear_combination -h)) | exact Or.inr (Or.inr (Or.inl (by linear_combination -h))) | exact Or.inr (Or.inr (Or.inr (by linear_combination -h))))

lemma regular_iff_sq (S : Set ℂ) :
    IsRegularPolygon 4 S ↔ ∃ z u : ℂ, u ≠ 0 ∧ S = sq z u := by
  constructor
  · rintro ⟨z, r, a, hr, rfl⟩
    refine ⟨z, _, ?_, square_exp z r a⟩
    apply mul_ne_zero
    · exact_mod_cast hr.ne'
    · exact Complex.exp_ne_zero _
  · rintro ⟨z, u, hu, rfl⟩
    refine ⟨z, ‖u‖, Complex.arg u, norm_pos_iff.mpr hu, ?_⟩
    rw [square_exp, Complex.norm_mul_exp_arg_mul_I]

lemma half_le (f : ℂ →ₗ[ℝ] ℝ) (t : ℝ) :
    Convex ℝ {w | f w ≤ t} := (convex_Iic t).linear_preimage f

lemma half_ge (f : ℂ →ₗ[ℝ] ℝ) (t : ℝ) :
    Convex ℝ {w | t ≤ f w} := (convex_Ici t).linear_preimage f

noncomputable def X : ℂ →ₗ[ℝ] ℝ := Complex.reCLM.toLinearMap
noncomputable def Y : ℂ →ₗ[ℝ] ℝ := Complex.imCLM.toLinearMap
noncomputable def D (a b : ℝ) : ℂ →ₗ[ℝ] ℝ := a • X + b • Y

lemma d_apply (a b : ℝ) (z : ℂ) : D a b z = a*z.re + b*z.im := rfl

def rect (l r b t : ℝ) : Set ℂ :=
  {z | l ≤ z.re ∧ z.re ≤ r ∧ b ≤ z.im ∧ z.im ≤ t}

lemma rect_hull {l r b t : ℝ} (hl : l < r) (hb : b < t) :
    convexHull ℝ ({pt l b, pt r b, pt l t, pt r t} : Set ℂ) = rect l r b t := by
  let S := convexHull ℝ ({pt l b, pt r b, pt l t, pt r t} : Set ℂ)
  have hc : Convex ℝ S := convex_convexHull ℝ _
  apply Set.Subset.antisymm
  · apply convexHull_min
    · intro w hw
      simp only [mem_insert_iff, mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        simp [rect, pt, hl.le, hb.le]
    · exact (half_ge X l).inter ((half_le X r).inter ((half_ge Y b).inter (half_le Y t)))
  · intro w hw
    obtain ⟨hxl, hxr, hyb, hyt⟩ := hw
    let a := (w.re-l)/(r-l)
    let c := (w.im-b)/(t-b)
    have ha0 : 0 ≤ a := div_nonneg (sub_nonneg.mpr hxl) (sub_nonneg.mpr hl.le)
    have ha1 : a ≤ 1 := (div_le_one (sub_pos.mpr hl)).2 (by linarith)
    have hc0 : 0 ≤ c := div_nonneg (sub_nonneg.mpr hyb) (sub_nonneg.mpr hb.le)
    have hc1 : c ≤ 1 := (div_le_one (sub_pos.mpr hb)).2 (by linarith)
    have hax : a * (r-l) = w.re-l := div_mul_cancel₀ _ (sub_ne_zero.mpr hl.ne')
    have hcy : c * (t-b) = w.im-b := div_mul_cancel₀ _ (sub_ne_zero.mpr hb.ne')
    have hh (y : ℝ) (h1 : pt l y ∈ S) (h2 : pt r y ∈ S) : pt w.re y ∈ S := by
      have hh := hc h1 h2 (sub_nonneg.mpr ha1) ha0 (show (1-a)+a=1 by ring)
      convert hh using 1
      apply Complex.ext <;> simp [pt] <;> nlinarith
    have hb' : pt w.re b ∈ S := hh b (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
    have ht' : pt w.re t ∈ S := hh t (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp))
    have h := hc hb' ht' (sub_nonneg.mpr hc1) hc0 (show (1-c)+c=1 by ring)
    convert h using 1
    apply Complex.ext <;> simp [pt] <;> nlinarith

lemma axis_sq (y s : ℝ) (hs : 0 < s) :
    sq (pt 0 (y+s)) (pt s s) = rect (-s) s y (y+2*s) := by
  rw [← rect_hull (show -s < s by linarith) (show y < y+2*s by linarith)]
  unfold sq corners
  congr 1
  have a : pt 0 (y+s) + pt s s = pt s (y+2*s) := by
    apply Complex.ext <;> simp [pt] <;> ring
  have b : pt 0 (y+s) + Complex.I * pt s s = pt (-s) (y+2*s) := by
    apply Complex.ext <;> simp [pt, Complex.mul_re, Complex.mul_im] <;> ring
  have c : pt 0 (y+s) - pt s s = pt (-s) y := by
    apply Complex.ext <;> simp [pt]
  have d : pt 0 (y+s) - Complex.I * pt s s = pt s y := by
    apply Complex.ext <;> simp [pt, Complex.mul_re, Complex.mul_im]
  rw [a,b,c,d]
  ext w
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

def refBox : Set ℂ := rect (-1) 1 (-1) 1

lemma refBox_sq : refBox = sq 0 (pt 1 1) := by
  have h : pt 0 (-1+1) = 0 := by apply Complex.ext <;> norm_num [pt]
  rw [← h, axis_sq (-1) 1 (by norm_num)]
  norm_num [refBox]

lemma refBox_prod : refBox = Complex.equivRealProdCLM.toHomeomorph ⁻¹'
    (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) := by
  ext w
  change (_ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _) ∧ (_ ∧ _))
  tauto

lemma refBox_int : interior refBox =
    Complex.equivRealProdCLM ⁻¹' (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) := by
  rw [refBox_prod, ← Homeomorph.preimage_interior, interior_prod_eq, interior_Icc]
  rfl

lemma refBox_compact : IsCompact refBox := by
  rw [refBox_prod]
  exact Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr
    (isCompact_Icc.prod isCompact_Icc)

lemma refBox_pos : 0 < volume refBox := by
  apply lt_of_lt_of_le (isOpen_interior.measure_pos volume ?_) (measure_mono interior_subset)
  refine ⟨0, ?_⟩
  rw [refBox_int]
  change ((0 : ℝ), (0 : ℝ)) ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  norm_num [mem_prod, mem_Ioo]

lemma refBox_dense : closure (interior refBox) = refBox := by
  let e := Complex.equivRealProdCLM.toHomeomorph
  have eq (S : Set (ℝ × ℝ)) : e.symm '' S = e ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨v,hv,rfl⟩
      simpa using hv
    · intro hw
      exact ⟨e w, hw, e.symm_apply_apply w⟩
  rw [refBox_int, refBox_prod]
  change closure (e ⁻¹' _) = e ⁻¹' _
  rw [← eq, ← Homeomorph.image_closure, closure_prod_eq, closure_Ioo (by norm_num : (-1:ℝ) ≠ 1), eq]

noncomputable def affineSq (z c : ℂ) : ℂ →ᵃ[ℝ] ℂ where
  toFun w := z + c*w
  linear := LinearMap.mulLeft ℝ c
  map_vadd' p v := by
    change z + c*(v+p) = c*v + (z+c*p)
    ring

lemma square_image (z u : ℂ) :
    sq z u = (affineSq z (u / pt 1 1)) '' refBox := by
  rw [refBox_sq, sq, sq, AffineMap.image_convexHull, corners, corners]
  simp only [image_insert_eq, image_singleton]
  have h : (u / pt 1 1) * pt 1 1 = u := by
    apply div_mul_cancel₀
    intro hh
    have := congrArg Complex.re hh
    norm_num [pt] at this
  have hom (w : ℂ) : affineSq z (u / pt 1 1) w = z + (u / pt 1 1)*w := rfl
  simp only [hom, zero_add, zero_sub, mul_neg]
  have hi : (u / pt 1 1) * (Complex.I * pt 1 1) = Complex.I*u := by
    calc
      _ = Complex.I * ((u / pt 1 1) * pt 1 1) := by ring
      _ = _ := by rw [h]
  simp only [hi, h, ← sub_eq_add_neg]

noncomputable def mulCL (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (show ℂ ≃ₗ[ℝ] ℂ from
    { LinearMap.mulLeft ℝ c with
      invFun := fun w => c⁻¹*w
      left_inv := fun w => by
        change c⁻¹*(c*w) = w
        rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      right_inv := fun w => by
        change c*(c⁻¹*w) = w
        rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] }).toContinuousLinearEquiv

lemma mulCL_apply (c : ℂ) (hc : c ≠ 0) (w : ℂ) : mulCL c hc w = c*w := rfl

lemma square_dense {z u : ℂ} (hu : u ≠ 0) : closure (interior (sq z u)) = sq z u := by
  let c := u / pt 1 1
  have hc : c ≠ 0 := div_ne_zero hu (by
    intro hh
    have := congrArg Complex.re hh
    norm_num [pt] at this)
  let e := (mulCL c hc).toHomeomorph.trans (Homeomorph.addLeft z)
  have he : sq z u = e '' refBox := square_image z u
  rw [he, ← Homeomorph.image_interior, ← Homeomorph.image_closure, refBox_dense]

lemma det_mulCL (c : ℂ) (hc : c ≠ 0) :
    LinearMap.det (mulCL c hc).toLinearEquiv.toLinearMap = Complex.normSq c := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, mulCL_apply, Complex.basisOneI, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im]

lemma square_volume {z u : ℂ} (hu : u ≠ 0) :
    volume (sq z u) = ENNReal.ofReal (Complex.normSq u / 2) * volume refBox := by
  let c := u / pt 1 1
  have hc : c ≠ 0 := div_ne_zero hu (by
    intro hh
    have := congrArg Complex.re hh
    norm_num [pt] at this)
  rw [square_image]
  change volume (((fun w : ℂ => z+w) ∘ mulCL c hc) '' refBox) = _
  have him : ((fun w : ℂ => z+w) ∘ mulCL c hc) '' refBox =
      (fun w : ℂ => z+w) '' ((mulCL c hc) '' refBox) := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mulCL c hc x, ⟨x,hx,rfl⟩, rfl⟩
    · rintro ⟨v,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨x,hx,rfl⟩
  rw [him]
  have htr (S : Set ℂ) : (fun w : ℂ => z+w) '' S = (fun w => -z+w) ⁻¹' S := by
    ext w
    constructor
    · rintro ⟨x,hx,rfl⟩
      change -z+(z+x) ∈ S
      simpa using hx
    · intro hw
      exact ⟨-z+w, hw, by simp⟩
  rw [htr, measure_preimage_add, Measure.addHaar_image_continuousLinearEquiv, det_mulCL,
    abs_of_nonneg (Complex.normSq_nonneg _)]
  congr 2
  unfold c
  rw [Complex.normSq_div]
  norm_num [Complex.normSq_apply, pt]

end MalfattiFour

namespace MalfattiFour

def wedge (b t : ℝ) : Set ℂ :=
  {w | b ≤ w.im ∧ 2*w.re+w.im ≤ t ∧ -2*w.re+w.im ≤ t}

def rightCell (k b t : ℝ) : Set ℂ :=
  {w | k ≤ w.re ∧ b ≤ w.im ∧ 2*w.re+w.im ≤ t}

def leftCell (k b t : ℝ) : Set ℂ :=
  {w | w.re ≤ -k ∧ b ≤ w.im ∧ -2*w.re+w.im ≤ t}

lemma wedge_convex (b t : ℝ) : Convex ℝ (wedge b t) := by
  have hh : Convex ℝ ({w : ℂ | 2*w.re+w.im ≤ t} ∩ {w : ℂ | -2*w.re+w.im ≤ t}) := by
    simpa only [d_apply, one_mul] using (half_le (D 2 1) t).inter (half_le (D (-2) 1) t)
  exact (half_ge Y b).inter hh

lemma sq_corners {z u : ℂ} {S : Set ℂ} (h : sq z u ⊆ S) :
    z+u ∈ S ∧ z+Complex.I*u ∈ S ∧ z-u ∈ S ∧ z-Complex.I*u ∈ S := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply h <;> apply subset_convexHull ℝ <;> simp [corners]

lemma sq_rot (z u : ℂ) : sq z (Complex.I*u) = sq z u := by
  unfold sq corners
  have h : Complex.I*(Complex.I*u) = -u := by rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  rw [h, ← sub_eq_add_neg, sub_neg_eq_add]
  congr 1
  ext w
  simp only [mem_insert_iff, mem_singleton_iff]
  tauto

lemma sq_quadrant (z u : ℂ) :
    ∃ v : ℂ, 0 ≤ v.re ∧ 0 ≤ v.im ∧ sq z v = sq z u ∧ Complex.normSq v = Complex.normSq u := by
  have hn (w : ℂ) : Complex.normSq (Complex.I*w) = Complex.normSq w := by
    rw [Complex.normSq_mul]
    norm_num [Complex.normSq_apply]
  by_cases ha : 0 ≤ u.re <;> by_cases hb : 0 ≤ u.im
  · exact ⟨u, ha, hb, rfl, rfl⟩
  · refine ⟨Complex.I*u, ?_, ?_, sq_rot z u, hn _⟩ <;>
      simp [Complex.mul_re, Complex.mul_im] <;> linarith
  · refine ⟨Complex.I*(Complex.I*(Complex.I*u)), ?_, ?_, ?_, ?_⟩
    · simp [Complex.mul_re, Complex.mul_im, hb]
    · simp [Complex.mul_re, Complex.mul_im] <;> linarith
    · simp only [sq_rot]
    · simp only [hn]
  · refine ⟨Complex.I*(Complex.I*u), ?_, ?_, ?_, ?_⟩
    · simp [Complex.mul_re, Complex.mul_im] <;> linarith
    · simp [Complex.mul_re, Complex.mul_im] <;> linarith
    · simp only [sq_rot]
    · simp only [hn]

-- Quarter turns allow the diagonal to lie in the first quadrant.
-- These inequalities bound its squared length from the wall constraints.
lemma wedge_arith {A B H : ℝ} (hB : 0 ≤ B) (hAB : B ≤ A) (hH : 0 ≤ H)
    (h₁ : 5*A+3*B ≤ 2*H) (h₂ : 6*A ≤ 2*H) :
    A^2+B^2 ≤ H^2/8 := by
  let p := A+B
  let q := A-B
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have hqp : q ≤ p := by dsimp [p,q]; linarith
  have e : p^2+q^2 = 2*(A^2+B^2) := by dsimp [p,q]; ring
  by_cases hh : 2*q ≤ p
  · have hb : 4*p+q ≤ 2*H := by dsimp [p,q]; linarith
    have hs : (4*p+q)^2 ≤ (2*H)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*H+(4*p+q) by linarith)]
    have hk : 16*(p^2+q^2) ≤ (4*p+q)^2 := by
      nlinarith [mul_nonneg hq (show 0 ≤ 8*p-15*q by linarith)]
    linarith
  · have hb : 3*(p+q) ≤ 2*H := by dsimp [p,q]; linarith
    have hs : (3*(p+q))^2 ≤ (2*H)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ 2*H+3*(p+q) by linarith)]
    have hk : 9*(p^2+q^2) ≤ 5*(p+q)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2*q-p by linarith) (show 0 ≤ 2*p-q by linarith)]
    nlinarith [sq_nonneg H]

lemma side_arith {A B H : ℝ} (hB : 0 ≤ B) (hAB : B ≤ A) (hH : 0 ≤ H)
    (h₁ : 4*A+2*B ≤ H) (h₂ : 5*A-B ≤ H) :
    A^2+B^2 ≤ H^2/18 := by
  let p := A+B
  let q := A-B
  have hp : 0 ≤ p := by dsimp [p]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  have e : p^2+q^2 = 2*(A^2+B^2) := by dsimp [p,q]; ring
  by_cases hh : 2*q ≤ p
  · have hb : 3*p+q ≤ H := by dsimp [p,q]; linarith
    have hs : (3*p+q)^2 ≤ H^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ H+(3*p+q) by linarith)]
    have hk : 9*(p^2+q^2) ≤ (3*p+q)^2 := by
      nlinarith [mul_nonneg hq (show 0 ≤ 6*p-8*q by linarith)]
    linarith
  · have hb : 2*p+3*q ≤ H := by dsimp [p,q]; linarith
    have hs : (2*p+3*q)^2 ≤ H^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ H+(2*p+3*q) by linarith)]
    have hk : 9*(p^2+q^2) ≤ (2*p+3*q)^2 := by
      nlinarith [mul_nonneg hp (show 0 ≤ 12*q-5*p by linarith)]
    linarith

lemma wedge_bound {z u : ℂ} {b t : ℝ} (hbt : b ≤ t) (h : sq z u ⊆ wedge b t) :
    Complex.normSq u ≤ (t-b)^2/8 := by
  obtain ⟨v, ha, hb, he, hn⟩ := sq_quadrant z u
  rw [← hn, Complex.normSq_apply]
  have h' : sq z v ⊆ wedge b t := he ▸ h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sq_corners h'
  simp only [wedge, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add] at h₁ h₂ h₃ h₄
  by_cases hab : v.im ≤ v.re
  · have hA := wedge_arith hb hab (sub_nonneg.mpr hbt)
      (by linarith [h₄.1, h₁.2.1, h₂.2.2])
      (by linarith [h₄.1, h₁.2.1, h₃.2.2])
    simpa only [pow_two] using hA
  · have hA := wedge_arith ha (le_of_not_ge hab) (sub_nonneg.mpr hbt)
      (by linarith [h₃.1, h₁.2.1, h₂.2.2])
      (by linarith [h₃.1, h₄.2.1, h₂.2.2])
    simpa only [pow_two, add_comm] using hA

lemma right_bound {z u : ℂ} {k b t : ℝ} (hbt : 0 ≤ t-b-2*k)
    (h : sq z u ⊆ rightCell k b t) : Complex.normSq u ≤ (t-b-2*k)^2/18 := by
  obtain ⟨v, ha, hb, he, hn⟩ := sq_quadrant z u
  rw [← hn, Complex.normSq_apply]
  have h' : sq z v ⊆ rightCell k b t := he ▸ h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sq_corners h'
  simp only [rightCell, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add] at h₁ h₂ h₃ h₄
  by_cases hab : v.im ≤ v.re
  · have hA := side_arith hb hab hbt
      (by linarith [h₃.1, h₄.2.1, h₁.2.2])
      (by linarith [h₃.1, h₄.2.1, h₁.2.2])
    simpa only [pow_two] using hA
  · have hA := side_arith ha (le_of_not_ge hab) hbt
      (by linarith [h₂.1, h₃.2.1, h₁.2.2])
      (by linarith [h₂.1, h₃.2.1, h₄.2.2])
    simpa only [pow_two, add_comm] using hA

lemma left_bound {z u : ℂ} {k b t : ℝ} (hbt : 0 ≤ t-b-2*k)
    (h : sq z u ⊆ leftCell k b t) : Complex.normSq u ≤ (t-b-2*k)^2/18 := by
  obtain ⟨v, ha, hb, he, hn⟩ := sq_quadrant z u
  rw [← hn, Complex.normSq_apply]
  have h' : sq z v ⊆ leftCell k b t := he ▸ h
  obtain ⟨h₁,h₂,h₃,h₄⟩ := sq_corners h'
  simp only [leftCell, mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul,
    zero_sub, zero_add] at h₁ h₂ h₃ h₄
  by_cases hab : v.im ≤ v.re
  · have hA := side_arith hb hab hbt
      (by linarith [h₁.1, h₄.2.1, h₂.2.2])
      (by linarith [h₁.1, h₄.2.1, h₃.2.2])
    simpa only [pow_two] using hA
  · have hA := side_arith ha (le_of_not_ge hab) hbt
      (by linarith [h₄.1, h₃.2.1, h₂.2.2])
      (by linarith [h₄.1, h₃.2.1, h₂.2.2])
    simpa only [pow_two, add_comm] using hA

end MalfattiFour

namespace MalfattiFour

lemma connected_re_side {S : Set ℂ} (hc : IsPreconnected S) (a : ℝ)
    (hne : ∀ w ∈ S, w.re ≠ a) :
    (∀ w ∈ S, w.re < a) ∨ ∀ w ∈ S, a < w.re := by
  by_cases h : ∃ v ∈ S, v.re < a
  · obtain ⟨v,hv,hva⟩ := h
    left
    intro w hw
    by_contra! hwa
    obtain ⟨x,hx,hxa⟩ := hc.intermediate_value hv hw Complex.continuous_re.continuousOn
      (show a ∈ Icc v.re w.re from ⟨hva.le,hwa⟩)
    exact hne x hx hxa
  · right
    push Not at h
    exact fun w hw => lt_of_le_of_ne (h w hw) (hne w hw).symm

-- The central square touches all three walls. A disjoint square lies
-- in one side cell or in the smaller triangle above the central square.
lemma square_split {z u : ℂ} {b k : ℝ} (hu : u ≠ 0) (hk : 0 < k)
    (h : sq z u ⊆ wedge b (b+4*k))
    (hd : Disjoint (interior (sq (pt 0 (b+k)) (pt k k))) (interior (sq z u))) :
    sq z u ⊆ leftCell k b (b+4*k) ∨ sq z u ⊆ rightCell k b (b+4*k) ∨
      sq z u ⊆ wedge (b+2*k) (b+4*k) := by
  have hn : pt k k ≠ 0 := by
    intro eh
    have hh := congrArg Complex.re eh
    exact hk.ne' hh
  have hdis : interior (sq z u) ⊆ (rect (-k) k b (b+2*k))ᶜ := by
    have hc : closure (interior (sq (pt 0 (b+k)) (pt k k))) ⊆ (interior (sq z u))ᶜ :=
      closure_minimal (fun _ hw hw' => Set.disjoint_left.mp hd hw hw') isOpen_interior.isClosed_compl
    rw [square_dense hn, axis_sq b k hk] at hc
    exact fun _ hw hw' => hc hw' hw
  have hin (w : ℂ) (hw : w ∈ interior (sq z u)) :
      b ≤ w.im ∧ 2*w.re+w.im ≤ b+4*k ∧ -2*w.re+w.im ≤ b+4*k :=
    h (interior_subset hw)
  have hc : IsPreconnected (interior (sq z u)) := (convex_convexHull ℝ _).interior.isPreconnected
  have hneL (w : ℂ) (hw : w ∈ interior (sq z u)) : w.re ≠ -k := by
    intro he
    obtain ⟨hy,_,hn⟩ := hin w hw
    exact hdis hw ⟨he.ge, by linarith, hy, by linarith⟩
  have hneR (w : ℂ) (hw : w ∈ interior (sq z u)) : w.re ≠ k := by
    intro he
    obtain ⟨hy,hn,_⟩ := hin w hw
    exact hdis hw ⟨by linarith, he.le, hy, by linarith⟩
  rcases connected_re_side hc (-k) hneL with hL | hNL
  · left
    have hcl : sq z u ⊆ {w | w.re ≤ -k} := by
      rw [← square_dense hu]
      exact closure_minimal (fun w hw => (hL w hw).le) (isClosed_le Complex.continuous_re continuous_const)
    exact fun w hw => ⟨hcl hw, (h hw).1, (h hw).2.2⟩
  rcases connected_re_side hc k hneR with hNR | hR
  · right
    right
    have hcl : sq z u ⊆ {w | b+2*k ≤ w.im} := by
      rw [← square_dense hu]
      apply closure_minimal _ (isClosed_le continuous_const Complex.continuous_im)
      intro w hw
      change b+2*k ≤ w.im
      by_contra! hh
      exact hdis hw ⟨(hNL w hw).le, (hNR w hw).le, (hin w hw).1, hh.le⟩
    exact fun w hw => ⟨hcl hw, (h hw).2⟩
  · right
    left
    have hcl : sq z u ⊆ {w | k ≤ w.re} := by
      rw [← square_dense hu]
      exact closure_minimal (fun w hw => (hR w hw).le) (isClosed_le continuous_const Complex.continuous_re)
    exact fun w hw => ⟨hcl hw, (h hw).1, (h hw).2.1⟩

lemma triangle_wedge :
    convexHull ℝ ({pt (-1/2) 0, pt (1/2) 0, pt 0 1} : Set ℂ) = wedge 0 1 := by
  let T := convexHull ℝ ({pt (-1/2) 0, pt (1/2) 0, pt 0 1} : Set ℂ)
  have hc : Convex ℝ T := convex_convexHull ℝ _
  apply Set.Subset.antisymm
  · apply convexHull_min _ (wedge_convex _ _)
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl <;> norm_num [wedge, pt]
  · intro w hw
    obtain ⟨hy,hr,hl⟩ := hw
    have hle : w.im ≤ 1 := by linarith
    have htop : pt 0 1 ∈ T := subset_convexHull ℝ _ (by simp)
    by_cases h : w.im = 1
    · convert htop using 1
      apply Complex.ext
      · change w.re = 0
        linarith
      · exact h
    have hy' : 0 < 1-w.im := by linarith [lt_of_le_of_ne hle h]
    let x := w.re / (1-w.im)
    have hxl : -1/2 ≤ x := (le_div_iff₀ hy').mpr (by linarith)
    have hxr : x ≤ 1/2 := (div_le_iff₀ hy').mpr (by linarith)
    have hp : pt x 0 ∈ T := by
      have hh := hc (subset_convexHull ℝ ({pt (-1/2) 0, pt (1/2) 0, pt 0 1} : Set ℂ)
          (show pt (-1/2) 0 ∈ _ by simp))
        (subset_convexHull ℝ _ (show pt (1/2) 0 ∈ _ by simp))
        (show 0 ≤ 1/2-x by linarith) (show 0 ≤ 1/2+x by linarith)
        (show (1/2-x)+(1/2+x)=1 by ring)
      convert hh using 1
      apply Complex.ext <;> simp [pt] <;> ring
    have hh := hc hp htop hy'.le hy (show (1-w.im)+w.im=1 by ring)
    have he : x * (1-w.im) = w.re := div_mul_cancel₀ _ hy'.ne'
    convert hh using 1
    apply Complex.ext <;> simp [pt] <;> nlinarith

lemma triangle_int : (interior (wedge 0 1)).Nonempty := by
  let U : Set ℂ := {w | 0 < w.im ∧ 2*w.re+w.im < 1 ∧ -2*w.re+w.im < 1}
  have ho : IsOpen U := by
    exact (isOpen_lt continuous_const Complex.continuous_im).inter
      ((isOpen_lt ((continuous_const.mul Complex.continuous_re).add Complex.continuous_im) continuous_const).inter
       (isOpen_lt ((continuous_const.mul Complex.continuous_re).add Complex.continuous_im) continuous_const))
  have hs : U ⊆ wedge 0 1 := fun _ h => ⟨h.1.le, h.2.1.le, h.2.2.le⟩
  exact ⟨pt 0 (1/2), interior_maximal hs ho (by norm_num [U,pt])⟩

lemma sq_subset {z u : ℂ} {S : Set ℂ} (hc : Convex ℝ S)
    (h₁ : z+u ∈ S) (h₂ : z+Complex.I*u ∈ S) (h₃ : z-u ∈ S) (h₄ : z-Complex.I*u ∈ S) :
    sq z u ⊆ S := by
  apply convexHull_min _ hc
  intro w hw
  simp only [corners, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> assumption

lemma separated {S T : Set ℂ} (a b t : ℝ) (hn : a ≠ 0 ∨ b ≠ 0)
    (hS : S ⊆ {w | D a b w ≤ t}) (hT : T ⊆ {w | t ≤ D a b w}) :
    Disjoint (interior S) (interior T) := by
  let f : ℂ →L[ℝ] ℝ := a • Complex.reCLM + b • Complex.imCLM
  have hf (w : ℂ) : f w = D a b w := rfl
  have surj : Function.Surjective f := by
    intro x
    rcases hn with ha | hb
    · exact ⟨pt (x/a) 0, by rw [hf, d_apply]; simp [pt, mul_div_cancel₀, ha]⟩
    · exact ⟨pt 0 (x/b), by rw [hf, d_apply]; simp [pt, mul_div_cancel₀, hb]⟩
  apply Set.disjoint_left.mpr
  intro w hwS hwT
  have h₁ := interior_mono hS hwS
  have h₂ := interior_mono hT hwT
  change w ∈ interior (f ⁻¹' Iic t) at h₁
  change w ∈ interior (f ⁻¹' Ici t) at h₂
  rw [← (f.isOpenMap surj).preimage_interior_eq_interior_preimage f.continuous, interior_Iic] at h₁
  rw [← (f.isOpenMap surj).preimage_interior_eq_interior_preimage f.continuous, interior_Ici] at h₂
  exact (show f w < t from h₁).not_ge (show t ≤ f w from (show t < f w from h₂).le)

end MalfattiFour

namespace MalfattiFour

@[local simp] lemma vec_three_two {α : Type*} (a b c : α) : ![a,b,c] (2 : Fin 3) = c := rfl

noncomputable def gc : Fin 3 → ℂ := ![pt 0 (1/4), pt 0 (5/8), pt (1/3) (1/12)]
noncomputable def gu : Fin 3 → ℂ := ![pt (1/4) (1/4), pt (1/8) (1/8), pt (1/12) (1/12)]
noncomputable def qc : Fin 3 → ℂ := ![pt (1/18) (1/3), pt (-5/18) (1/9), pt (1/42) (5/7)]
noncomputable def qu : Fin 3 → ℂ := ![pt (-1/3) (1/9), pt (1/9) (1/9), pt (1/21) (1/7)]

def G (i : Fin 3) : Set ℂ := sq (gc i) (gu i)
def Q (i : Fin 3) : Set ℂ := sq (qc i) (qu i)

lemma gu_ne (i : Fin 3) : gu i ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  fin_cases i <;> norm_num [gu, pt] at hh

lemma qu_ne (i : Fin 3) : qu i ≠ 0 := by
  intro h
  have hh := congrArg Complex.re h
  fin_cases i <;> norm_num [qu, pt] at hh

lemma g_contained (i : Fin 3) : G i ⊆ wedge 0 1 := by
  fin_cases i <;> apply sq_subset (wedge_convex _ _) <;>
    norm_num [G, gc, gu, wedge, pt, Complex.mul_re, Complex.mul_im]

lemma q_contained (i : Fin 3) : Q i ⊆ wedge 0 1 := by
  fin_cases i <;> apply sq_subset (wedge_convex _ _) <;>
    norm_num [Q, qc, qu, wedge, pt, Complex.mul_re, Complex.mul_im]

lemma g01 : Disjoint (interior (G 0)) (interior (G 1)) := by
  apply separated 0 1 (1/2) (by norm_num)
  · apply sq_subset (half_le _ _)
    all_goals norm_num [G, gc, gu, d_apply, pt, Complex.mul_re, Complex.mul_im]
  · apply sq_subset (half_ge _ _)
    all_goals norm_num [G, gc, gu, d_apply, pt, Complex.mul_re, Complex.mul_im]

lemma g02 : Disjoint (interior (G 0)) (interior (G 2)) := by
  apply separated 1 0 (1/4) (by norm_num)
  · apply sq_subset (half_le _ _)
    all_goals norm_num [G, gc, gu, d_apply, pt, Complex.mul_re, Complex.mul_im]
  · apply sq_subset (half_ge _ _)
    all_goals norm_num [G, gc, gu, d_apply, pt, Complex.mul_re, Complex.mul_im]

lemma g12 : Disjoint (interior (G 1)) (interior (G 2)) := by
  apply Disjoint.symm
  apply separated 0 1 (1/2) (by norm_num)
  · apply sq_subset (half_le _ _)
    all_goals norm_num [G, gc, gu, d_apply, pt, Complex.mul_re, Complex.mul_im]
  · apply sq_subset (half_ge _ _)
    all_goals norm_num [G, gc, gu, d_apply, pt, Complex.mul_re, Complex.mul_im]

lemma q01 : Disjoint (interior (Q 0)) (interior (Q 1)) := by
  apply Disjoint.symm
  apply separated 2 1 (-1/9) (by norm_num)
  · apply sq_subset (half_le _ _)
    all_goals norm_num [Q, qc, qu, d_apply, pt, Complex.mul_re, Complex.mul_im]
  · apply sq_subset (half_ge _ _)
    all_goals norm_num [Q, qc, qu, d_apply, pt, Complex.mul_re, Complex.mul_im]

lemma q02 : Disjoint (interior (Q 0)) (interior (Q 2)) := by
  apply separated (-1) 2 (7/6) (by norm_num)
  · apply sq_subset (half_le _ _)
    all_goals norm_num [Q, qc, qu, d_apply, pt, Complex.mul_re, Complex.mul_im]
  · apply sq_subset (half_ge _ _)
    all_goals norm_num [Q, qc, qu, d_apply, pt, Complex.mul_re, Complex.mul_im]

lemma q12 : Disjoint (interior (Q 1)) (interior (Q 2)) := by
  apply separated 0 1 (1/2) (by norm_num)
  · apply sq_subset (half_le _ _)
    all_goals norm_num [Q, qc, qu, d_apply, pt, Complex.mul_re, Complex.mul_im]
  · apply sq_subset (half_ge _ _)
    all_goals norm_num [Q, qc, qu, d_apply, pt, Complex.mul_re, Complex.mul_im]

lemma pack_three (c u : Fin 3 → ℂ) (T : Set ℂ) (hne : ∀ i, u i ≠ 0)
    (hsub : ∀ i, sq (c i) (u i) ⊆ T)
    (d01 : Disjoint (interior (sq (c 0) (u 0))) (interior (sq (c 1) (u 1))))
    (d02 : Disjoint (interior (sq (c 0) (u 0))) (interior (sq (c 2) (u 2))))
    (d12 : Disjoint (interior (sq (c 1) (u 1))) (interior (sq (c 2) (u 2)))) :
    IsPacking 4 T (fun i => sq (c i) (u i)) := by
  intro i
  refine ⟨(regular_iff_sq _).mpr ⟨_, _, hne i, rfl⟩, hsub i, ?_⟩
  intro j hj
  fin_cases i <;> fin_cases j <;> first | exact d01 | exact d02 | exact d12 | norm_num [Fin.lt_def] at hj

lemma after_first {z u : ℂ} (hu : u ≠ 0)
    (h : sq z u ⊆ wedge 0 1) (hd : Disjoint (interior (G 0)) (interior (sq z u))) :
    Complex.normSq u ≤ 1/72 ∨ sq z u ⊆ wedge (1/2) 1 := by
  have h' : sq z u ⊆ wedge 0 (0+4*(1/4)) := by norm_num; exact h
  have hd' : Disjoint (interior (sq (pt 0 (0+1/4)) (pt (1/4) (1/4)))) (interior (sq z u)) := by
    norm_num
    exact hd
  rcases square_split hu (by norm_num : (0:ℝ) < 1/4) h' hd' with hl | hr | ht
  · left
    have := left_bound (by norm_num :
      (0:ℝ)+4*(1/4)-0-2*(1/4) ≥ 0) hl
    norm_num at this ⊢
    exact this
  · left
    have := right_bound (by norm_num :
      (0:ℝ)+4*(1/4)-0-2*(1/4) ≥ 0) hr
    norm_num at this ⊢
    exact this
  · right
    norm_num at ht
    exact ht

lemma after_second {z u : ℂ} (hu : u ≠ 0)
    (h : sq z u ⊆ wedge (1/2) 1) (hd : Disjoint (interior (G 1)) (interior (sq z u))) :
    Complex.normSq u ≤ 1/72 := by
  have h' : sq z u ⊆ wedge (1/2) (1/2+4*(1/8)) := by norm_num; exact h
  have hd' : Disjoint (interior (sq (pt 0 (1/2+1/8)) (pt (1/8) (1/8)))) (interior (sq z u)) := by
    have he : (1/2+1/8 : ℝ) = 5/8 := by norm_num
    rw [he]
    exact hd
  rcases square_split hu (by norm_num : (0:ℝ) < 1/8) h' hd' with hl | hr | ht
  · have := left_bound (by norm_num :
      (1/2:ℝ)+4*(1/8)-1/2-2*(1/8) ≥ 0) hl
    norm_num at this
    linarith
  · have := right_bound (by norm_num :
      (1/2:ℝ)+4*(1/8)-1/2-2*(1/8) ≥ 0) hr
    norm_num at this
    linarith
  · have := wedge_bound (by norm_num :
      (1/2:ℝ)+2*(1/8) ≤ 1/2+4*(1/8)) ht
    norm_num at this
    linarith

lemma g_max (i : Fin 3) {z u : ℂ} (hu : u ≠ 0) (h : Fits (wedge 0 1) G i (sq z u)) :
    Complex.normSq u ≤ Complex.normSq (gu i) := by
  fin_cases i
  · have hn := wedge_bound (by norm_num : (0:ℝ) ≤ 1) h.1
    norm_num [gu, Complex.normSq_apply, pt] at hn ⊢
    exact hn
  · rcases after_first hu h.1 (h.2 0 (by decide)) with hn | ht
    · norm_num [gu, Complex.normSq_apply, pt] at hn ⊢
      linarith
    · have hcap := wedge_bound (by norm_num : (1/2:ℝ) ≤ 1) ht
      norm_num [gu, Complex.normSq_apply, pt] at hcap ⊢
      exact hcap
  · have hn : Complex.normSq u ≤ 1/72 := by
      rcases after_first hu h.1 (h.2 0 (by decide)) with hn | ht
      · exact hn
      · exact after_second hu ht (h.2 1 (by decide))
    norm_num [gu, Complex.normSq_apply, pt] at hn ⊢
    linarith

lemma g_greedy : IsGreedy 4 (wedge 0 1) G := by
  refine ⟨pack_three gc gu _ gu_ne g_contained g01 g02 g12, ?_⟩
  intro i S hr hs
  obtain ⟨z,u,hne,rfl⟩ := (regular_iff_sq _).mp hr
  have hnorm := g_max i hne hs
  change _ ≤ volume (sq (gc i) (gu i))
  rw [square_volume hne, square_volume (gu_ne i)]
  gcongr <;> linarith

lemma pack_volume (c u : Fin 3 → ℂ) (hne : ∀ i, u i ≠ 0) :
    (∑ i, volume (sq (c i) (u i))) =
      ENNReal.ofReal (Complex.normSq (u 0)/2 + Complex.normSq (u 1)/2 +
        Complex.normSq (u 2)/2) * volume refBox := by
  have hn (i) : 0 ≤ Complex.normSq (u i)/2 :=
    div_nonneg (Complex.normSq_nonneg _) (by norm_num)
  rw [Fin.sum_univ_three, square_volume (hne 0), square_volume (hne 1), square_volume (hne 2),
    ← add_mul, ← add_mul, ← ENNReal.ofReal_add (hn 0) (hn 1),
    ← ENNReal.ofReal_add (add_nonneg (hn 0) (hn 1)) (hn 2)]

lemma q_better : (∑ i, volume (G i)) < ∑ i, volume (Q i) := by
  change (∑ i, volume (sq (gc i) (gu i))) < ∑ i, volume (sq (qc i) (qu i))
  rw [pack_volume gc gu gu_ne, pack_volume qc qu qu_ne, mul_comm _ (volume refBox),
    mul_comm _ (volume refBox)]
  apply ENNReal.mul_lt_mul_right refBox_pos.ne' refBox_compact.measure_lt_top.ne
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num [qu, pt, Complex.normSq_apply])).2
  norm_num [gu, qu, pt, Complex.normSq_apply]

end MalfattiFour

open MalfattiFour in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402411.main) := by
  intro h
  have h' := h 4 (by norm_num) (pt (-1/2) 0) (pt (1/2) 0) (pt 0 1)
  dsimp only at h'
  rw [triangle_wedge] at h'
  exact q_better.not_ge (h' triangle_int G g_greedy Q
    (pack_three qc qu _ qu_ne q_contained q01 q02 q12))
