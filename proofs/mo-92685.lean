import OMAStatements.S_mo_92685

open OMA.S_mo_92685 MvPolynomial Metric

private def base : Set ℂ := {z | ‖z‖ ≤ 1 ∧ z.im = 0}
private def shape (t r : ℝ) : Set ℂ :=
  {z | ‖z‖ ≤ 1 ∧ (z.im = 0 ∨ (z.re-t)^2 + z.im^2 = r^2)}

private theorem baseFam : family base := by
  refine ⟨⟨0, by simp [base]⟩, X true, X_ne_zero _, by simp, ?_⟩
  ext z
  simp [base,locus,coords]

private noncomputable def poly (t r : ℝ) : MvPolynomial Bool ℝ :=
  X true * (((X false + C (-t))^2 + X true ^ 2) + C (-(r^2)))

private theorem value (t r : ℝ) (z : ℂ) : eval (coords z) (poly t r) =
    z.im * ((z.re - t)^2 + z.im^2 - r^2) := by simp [poly,coords,sub_eq_add_neg]

private theorem shapeFam (t r : ℝ) (hr : 0 < r) : family (shape t r) := by
  refine ⟨⟨0, by simp [shape]⟩, poly t r, ?_, ?_, ?_⟩
  · intro h
    have hv := value t r (⟨t,r+1⟩ : ℂ)
    rw [h,map_zero] at hv
    change 0 = (r+1)*((t-t)^2+(r+1)^2-r^2) at hv
    nlinarith [sq_nonneg r]
  · have h₀ : (X false + C (-t) : MvPolynomial Bool ℝ).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (by simp)
    have h₁ := totalDegree_pow (X false + C (-t) : MvPolynomial Bool ℝ) 2
    have h₂ := totalDegree_X_pow (R := ℝ) true 2
    unfold poly
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_X]
    have h₃ := totalDegree_add ((X false + C (-t) : MvPolynomial Bool ℝ)^2) (X true ^ 2)
    have h₄ := totalDegree_add (((X false + C (-t) : MvPolynomial Bool ℝ)^2) + X true ^ 2) (C (-(r^2)))
    simp only [totalDegree_C] at h₄
    omega
  · ext z
    simp only [shape,locus,Set.mem_ofPred_eq,value,mul_eq_zero,sub_eq_zero]

private theorem closeBase (t r : ℝ) (hr : 0 < r) :
    hausdorffDist (shape t r) base ≤ r := by
  apply hausdorffDist_le_of_mem_dist hr.le
  · intro z hz
    rcases hz with ⟨hn,h⟩
    refine ⟨(z.re : ℂ), ⟨?_,by simp⟩, ?_⟩
    · simpa using (Complex.abs_re_le_norm z).trans hn
    · rw [dist_eq_norm]
      have he := Complex.sq_norm (z-(z.re:ℂ))
      simp [Complex.normSq_apply] at he
      rcases h with h|h <;> nlinarith [sq_nonneg (z.re-t),norm_nonneg (z-(z.re:ℂ))]
  · intro z hz
    exact ⟨z,⟨hz.1,Or.inl hz.2⟩,by simpa using hr.le⟩

private theorem finiteH {s t : Set ℂ} (hs : family s) (ht : family t) :
    hausdorffEDist s t ≠ ⊤ := by
  apply hausdorffEDist_ne_top_of_nonempty_of_bounded hs.1 ht.1
  · obtain ⟨_,p,_,_,rfl⟩ := hs
    exact (isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset (fun z hz => by simpa using hz.1)
  · obtain ⟨_,p,_,_,rfl⟩ := ht
    exact (isBounded_closedBall (x := (0:ℂ)) (r := 1)).subset (fun z hz => by simpa using hz.1)

private theorem apart {t u r : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (htr : t+r ≤ 1)
    (hgap : 3*r ≤ |t-u|) : r ≤ hausdorffDist (shape t r) (shape u r) := by
  let z : ℂ := ⟨t,r⟩
  have hz : z ∈ shape t r := by
    constructor
    · have he := Complex.sq_norm z
      change ‖z‖^2 = t*t+r*r at he
      nlinarith [mul_nonneg ht hr.le, sq_nonneg (1-t-r),norm_nonneg z,
        mul_nonneg (by linarith : 0 ≤ 1-t-r) (by linarith : 0 ≤ 1+t+r)]
    · right
      change (t-t)^2 + r^2 = r^2
      ring
  refine le_trans ((le_infDist (shapeFam u r hr).1).2 ?_)
    (infDist_le_hausdorffDist_of_mem hz (finiteH (shapeFam t r hr) (shapeFam u r hr)))
  intro w hw
  rcases hw.2 with h|h
  · have H := Complex.im_le_norm (z-w)
    simpa [z,Complex.sub_im,h,dist_eq_norm] using H
  · have h₁ := Complex.abs_re_le_norm (z-w)
    change |t-w.re| ≤ ‖z-w‖ at h₁
    have h₂ : |w.re-u| ≤ r := by
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg w.im]
    have h₃ : |t-u| ≤ |t-w.re| + |w.re-u| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (t-w.re) (w.re-u)
    rw [dist_eq_norm]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_92685.main := by
  classical
  rintro ⟨N,hN⟩
  let M := N*N+1
  let r : ℝ := 1/(10*((M:ℝ)+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have hscale : 10*((M:ℝ)+1)*r = 1 := by dsimp [r]; field_simp
  let t (i : Fin M) := 5*r*(i.val:ℝ)
  have ht (i : Fin M) : 0 ≤ t i := by dsimp [t]; positivity
  have htr (i : Fin M) : t i+r ≤ 1 := by
    have hj : (i.val:ℝ) ≤ (M:ℝ) := by exact_mod_cast i.isLt.le
    dsimp [t]
    nlinarith [mul_le_mul_of_nonneg_left hj hr.le, mul_nonneg hr.le (Nat.cast_nonneg (α := ℝ) M)]
  obtain ⟨c,hc,hcover⟩ := hN base baseFam (r/2) (by positivity)
  have first (i : Fin M) := hcover (shape (t i) r) (shapeFam _ _ hr)
    (by linarith [closeBase (t i) r hr])
  choose f hf using first
  choose d hd hcover₂ using fun j => hN (c j) (hc j) (r/4) (by positivity)
  have second (i : Fin M) := hcover₂ (f i) (shape (t i) r) (shapeFam _ _ hr)
    (by linarith [hf i])
  choose g hg using second
  have hinj : Function.Injective (fun i : Fin M => (f i,g i)) := by
    intro i j hij
    by_contra hne
    have hgap : 3*r ≤ |t i - t j| := by
      have hn : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hn with h|h
      · have hu : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast h
        exact le_trans (by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left hu hr.le] : 3*r ≤ -(t i-t j)) (neg_le_abs _)
      · have hu : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast h
        exact le_trans (by dsimp [t]; nlinarith [mul_le_mul_of_nonneg_left hu hr.le] : 3*r ≤ t i-t j) (le_abs_self _)
    have hh := apart hr (ht i) (htr i) hgap
    have hi := hg i
    have hj := hg j
    have hfi : f i = f j := congrArg Prod.fst hij
    have hgi : g i = g j := congrArg Prod.snd hij
    rw [hfi,hgi] at hi
    have htri := hausdorffDist_triangle (u := shape (t j) r)
      (finiteH (shapeFam (t i) r hr) (hd (f j) (g j)))
    rw [hausdorffDist_comm (s := d (f j) (g j)) (t := shape (t j) r)] at htri
    linarith
  have hcard := Fintype.card_le_of_injective _ hinj
  simp [M] at hcard

