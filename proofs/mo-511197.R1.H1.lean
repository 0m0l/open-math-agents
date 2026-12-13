import OMAReductions.R_mo_511197_R1

/-! Fix a nonzero zero z. Its polar map has one-dimensional image.
If another zero pairs nontrivially with z, the two zeros split off a
hyperbolic plane. Projection of the remaining binary quadratic map gives
bounded lifts by the zero-fibre lemma in the parent reduction.

Otherwise, preimages of a generator of the polar image and its negative
belong to the polar kernel. Together with z they span that kernel.
In these coordinates the projected equations reduce to a product plus
a square and a product of two linear forms. -/

open Set Metric
namespace MO511
abbrev E := EuclideanSpace ℝ (Fin 4)
abbrev F := EuclideanSpace ℝ (Fin 3)

def Covers (Q : QuadraticMap ℝ E F) : Prop :=
  ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧ ball (0 : F) ε ⊆ Q '' closedBall (0 : E) R
end MO511

open Set Metric
open scoped Topology InnerProductSpace
open OMA.R_mo_511197_R1

private theorem caseHyperbolic
    (Q : QuadraticMap ℝ (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 3)))
    (hsur : Function.Surjective Q) {z p : EuclideanSpace ℝ (Fin 4)}
    (hz : Q z = 0) (hp : Q p = 0) (hne : QuadraticMap.associated Q z p ≠ 0)
    (hrz : Module.finrank ℝ (QuadraticMap.associated Q z).range ≤ 1)
    (hrp : Module.finrank ℝ (QuadraticMap.associated Q p).range ≤ 1) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧ ball (0 : EuclideanSpace ℝ (Fin 3)) ε ⊆
      Q '' closedBall (0 : EuclideanSpace ℝ (Fin 4)) R := by
  classical
  let E := EuclideanSpace ℝ (Fin 4)
  let F := EuclideanSpace ℝ (Fin 3)
  let B := QuadraticMap.associated Q
  let e : F := B z p
  let W : Submodule ℝ F := ℝ ∙ e
  have he : e ≠ 0 := hne
  have hdW : Module.finrank ℝ W = 1 := finrank_span_singleton he
  have hzp : B z p = e := rfl
  have hpz : B p z = e := Q.associated_isSymm ℝ p z
  have hm (L : E →ₗ[ℝ] F) (x : E) (hx : L x = e)
      (hd : Module.finrank ℝ L.range ≤ 1) : L.range = W := by
    apply Eq.symm
    apply Submodule.eq_of_le_of_finrank_le _ (hd.trans_eq hdW.symm)
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr ⟨x, hx⟩
  have hLz := hm (B z) p hzp hrz
  have hLp := hm (B p) z hpz hrp
  let A : F →ₗ[ℝ] ℝ := (LinearEquiv.coord ℝ F e he).toLinearMap.comp
    W.orthogonalProjectionOnto.toLinearMap
  have hA (v : F) (hv : v ∈ W) : A v • e = v := by
    let w : W := ⟨v,hv⟩
    change (LinearEquiv.coord ℝ F e he) (W.orthogonalProjectionOnto (w : F)) • e = w
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearEquiv.coord_apply_smul _ _ _ _ _
  have hAe : A e = 1 := by
    let w : W := ⟨e, Submodule.mem_span_singleton_self e⟩
    change (LinearEquiv.coord ℝ F e he) (W.orthogonalProjectionOnto (w : F)) = 1
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact LinearEquiv.coord_self _ _ _ _
  let f := A.comp (B z)
  let g := A.comp (B p)
  have hfx (x : E) : f x • e = B z x := hA _ (hLz ▸ (show B z x ∈ (B z).range from ⟨x,rfl⟩))
  have hgx (x : E) : g x • e = B p x := hA _ (hLp ▸ (show B p x ∈ (B p).range from ⟨x,rfl⟩))
  have hzz : B z z = 0 := (Q.associated_eq_self_apply ℝ z).trans hz
  have hpp : B p p = 0 := (Q.associated_eq_self_apply ℝ p).trans hp
  have hfz : f z = 0 := by change A (B z z) = 0; rw [hzz, map_zero]
  have hfp : f p = 1 := hAe
  have hgp : g p = 0 := by change A (B p p) = 0; rw [hpp, map_zero]
  have hgz : g z = 1 := by change A (B p z) = 1; rw [hpz, hAe]
  let T := f.prod g
  let D := T.ker
  have hT : Function.Surjective T := by
    rintro ⟨a,b⟩
    refine ⟨b • z + a • p, ?_⟩
    change (f (b • z + a • p),g (b • z + a • p)) = _
    simp [hfz, hfp, hgz, hgp]
  have hdD : Module.finrank ℝ D = 2 := by
    have h := T.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hT] at h
    change Module.finrank ℝ T.ker = 2
    simp [Module.finrank_prod] at h
    omega
  have hdV : Module.finrank ℝ Wᗮ = 2 := by
    apply Submodule.finrank_add_finrank_orthogonal'
    simp [hdW,F]
  have hform (w : D) (a b : ℝ) : Q ((w : E) + a • z + b • p) =
      Q w + (2 * a * b) • e := by
    have hw : (f w, g w) = (0,0) := w.property
    have hf : f w = 0 := congrArg Prod.fst hw
    have hg : g w = 0 := congrArg Prod.snd hw
    have hzw : B z w = 0 := by rw [← hfx, hf, zero_smul]
    have hpw : B p w = 0 := by rw [← hgx, hg, zero_smul]
    have hwz : B w z = 0 := (Q.associated_isSymm ℝ w z).trans hzw
    have hwp : B w p = 0 := (Q.associated_isSymm ℝ w p).trans hpw
    rw [← Q.associated_eq_self_apply ℝ ((w : E) + a • z + b • p)]
    change B _ _ = _
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hwz, hwp,
      hzw, hpw, hzz, hpp, hzp, hpz, smul_zero, zero_add, add_zero, smul_smul]
    rw [show B w w = Q w from Q.associated_eq_self_apply ℝ w]
    module
  have hdecomp (x : E) : ∃ (w : D) (a b : ℝ), (w : E) + a • z + b • p = x := by
    refine ⟨⟨x - g x • z - f x • p, ?_⟩, g x, f x, by dsimp; abel⟩
    change (f (x - g x • z - f x • p), g (x - g x • z - f x • p)) = (0,0)
    simp [hfz,hgp,hgz,hfp]
  let π := Wᗮ.orthogonalProjectionOnto
  let P := π.toLinearMap.compQuadraticMap (Q.comp D.subtype)
  have hπe : π e = 0 := Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr
    (W.le_orthogonal_orthogonal (Submodule.mem_span_singleton_self e))
  have hP : Function.Surjective P := by
    intro y
    obtain ⟨x,hx⟩ := hsur (y : F)
    obtain ⟨w,a,b,hw⟩ := hdecomp x
    refine ⟨w, ?_⟩
    change π (Q w) = y
    have h := congrArg π ((hform w a b).symm.trans ((congrArg Q hw).trans hx))
    simp only [map_add, map_smul, hπe, smul_zero, add_zero] at h
    exact h.trans (Wᗮ.orthogonalProjectionOnto_mem_subspace_eq_self y)
  obtain ⟨s,hs,hsb⟩ := selection_of_trivial_zero_fiber P
    (fun _ hh ↦ binary_surjection_zero_fiber P hdD hdV hP hh) hP
  let K := closedBall (0 : F) 1
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := isBounded_iff_forall_norm_le.mp
    (hsb (π '' K) (hK.image π.continuous).isBounded)
  let lift : F × D → E := fun yw ↦ (yw.2 : E) + z + (A (yw.1 - Q (yw.2 : E)) / 2) • p
  have hlift : Continuous lift := by
    have hQw := (continuous_quadratic Q).comp (continuous_subtype_val.comp (continuous_snd (X := F) (Y := D)))
    exact ((continuous_subtype_val.comp continuous_snd).add continuous_const).add
      (((A.continuous_of_finiteDimensional.comp (continuous_fst.sub hQw)).div_const 2).smul continuous_const)
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp
    (((hK.prod (isCompact_closedBall (0 : D) C)).image hlift).isBounded)
  refine ⟨1,max R 0,zero_lt_one,le_max_right _ _, ?_⟩
  intro y hy
  have hyK : y ∈ K := ball_subset_closedBall hy
  let w := s (π y)
  have hwC : w ∈ closedBall (0 : D) C := mem_closedBall_zero_iff.mpr
    (hC _ ⟨π y, ⟨y,hyK,rfl⟩,rfl⟩)
  have hwP : π (Q (w : E)) = π y := hs (π y)
  have hres : y - Q (w : E) ∈ W := by
    rw [← W.orthogonal_orthogonal]
    apply (Submodule.orthogonalProjectionOnto_eq_zero_iff).mp
    change π (y - Q (w : E)) = 0
    rw [map_sub, hwP, sub_self]
  refine ⟨lift (y,w), mem_closedBall_zero_iff.mpr ((hR _ ⟨(y,w),⟨hyK,hwC⟩,rfl⟩).trans (le_max_left _ _)), ?_⟩
  change Q ((w : E) + z + (A (y - Q (w : E)) / 2) • p) = y
  have hc : 2 * 1 * (A (y - Q (w : E)) / 2) = A (y - Q (w : E)) := by ring
  calc
    _ = Q w + A (y - Q (w : E)) • e := by
      simpa only [hc, one_smul] using hform w 1 (A (y - Q (w : E)) / 2)
    _ = y := by rw [hA _ hres]; abel
private theorem normal_fav (a b c d : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (hd : d ≠ 0) :
    ∃ A B : ℝ, 0 < A ∧ A * B = -d ∧ |c| + 1 < |a*A+b*B| := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := hab.resolve_left (by simp)
    let A := |b*d| / (|c|+2)
    have hA : 0 < A := div_pos (abs_pos.mpr (mul_ne_zero hb hd)) (by positivity)
    refine ⟨A, -d/A, hA, by field_simp, ?_⟩
    simp only [zero_mul, zero_add, ← mul_div_assoc, abs_div, abs_of_pos hA,
      mul_neg, abs_neg]
    apply (lt_div_iff₀ hA).mpr
    have h : A * (|c|+2) = |b*d| := by dsimp [A]; field_simp
    nlinarith
  · let A := (|c|+|b*d|+2)/|a|+1
    have haa := abs_pos.mpr ha
    have hA1 : 1 ≤ A := by dsimp [A]; linarith [show 0 ≤ (|c|+|b*d|+2)/|a| by positivity]
    have hA : 0 < A := by linarith
    refine ⟨A, -d/A,hA,by field_simp, ?_⟩
    have hB : |b*(-d/A)| ≤ |b*d| := by
      rw [← mul_div_assoc, mul_neg, abs_div, abs_neg, abs_of_pos hA, div_le_iff₀ hA]
      nlinarith [mul_nonneg (abs_nonneg (b*d)) (sub_nonneg.mpr hA1)]
    have hA' : |a| *A = |c|+|b*d|+2+|a| := by dsimp [A]; field_simp [haa.ne']
    have hh := abs_sub (a*A+b*(-d/A)) (b*(-d/A))
    rw [add_sub_cancel_right, abs_mul, abs_of_pos hA] at hh
    linarith


open Set Metric Filter
open scoped Topology

-- Twice the squared linear form on either square root of u + 2vi.
private noncomputable def linSquare (a b u v : ℝ) : ℝ :=
  (a^2+b^2)*Real.sqrt (u^2+4*v^2) + (a^2-b^2)*u+4*a*b*v

private theorem linSquare_eval (a b x y : ℝ) :
    linSquare a b (x^2-y^2) (x*y) = 2*(a*x+b*y)^2 := by
  have h : (x^2-y^2)^2+4*(x*y)^2 = (x^2+y^2)^2 := by ring
  rw [linSquare, h, Real.sqrt_sq (by positivity)]
  ring

set_option maxHeartbeats 700000 in
private theorem short_lift (a b c d A B : ℝ) (hAB : A*B = -d)
    (hf : |c|+1 < |a*A+b*B|) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧ ∀ p q k : ℝ, |p| < ε → |q| < ε → |k| < ε →
    ∃ t x y s : ℝ, |t| ≤ R ∧ |x| ≤ R ∧ |y| ≤ R ∧ |s| ≤ R ∧
      t*s+x^2-y^2=p ∧ x*y+d*s^2=q ∧ s*(a*x+b*y+c*s)=k := by
  let m := A^2-B^2
  -- Write T = s² and choose t = -m s. The first two equations prescribe
  -- a complex square. Squaring the last equation removes the choice of sign.
  let g (u : ℝ × ℝ × ℝ) (T : ℝ) :=
    T * linSquare a b (u.1+m*T) (u.2.1-d*T) - 2*(u.2.2-c*T)^2
  have h0 : 0 < g 0 1 := by
    have hf' : c^2 < (a*A+b*B)^2 := sq_lt_sq.mpr (by linarith)
    simpa [g,m,← hAB,linSquare_eval] using (show 0 < 2*(a*A+b*B)^2-2*c^2 by linarith)
  -- At T = 1 the expression stays positive throughout a target neighborhood.
  have hgc : Continuous (fun u ↦ g u 1) := by dsimp [g,linSquare]; fun_prop
  have hn := hgc.continuousAt (x := 0) (Ioi_mem_nhds h0)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hn
  let R := 4+|m|+2*|d|
  refine ⟨min 1 δ,R,lt_min zero_lt_one hδ,by dsimp [R]; positivity,?_⟩
  intro p q k hp hq hk
  let u : ℝ × ℝ × ℝ := (p,q,k)
  have h1 : 0 ≤ g u 1 := le_of_lt (hball (show u ∈ Metric.ball 0 δ from by
    simpa [u, mem_ball_zero_iff, Prod.norm_def, Real.norm_eq_abs] using
      (max_lt ((lt_min_iff.mp hp).2) (max_lt ((lt_min_iff.mp hq).2) ((lt_min_iff.mp hk).2)))))
  have hcont : Continuous (g u) := by dsimp [g,linSquare]; fun_prop
  have hzero : g u 0 ≤ 0 := by simp [g]; positivity
  obtain ⟨T, hT, hroot⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1)
    hcont.continuousOn (show (0:ℝ) ∈ Icc (g u 0) (g u 1) from ⟨hzero,h1⟩)
  let U := p+m*T
  let V := q-d*T
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (Complex.mk U (2*V)) (n := 2) (by decide)
  let x := z.re
  let y := z.im
  have hx := congrArg Complex.re hz
  have hy := congrArg Complex.im hz
  simp only [pow_two,Complex.mul_re,Complex.mul_im] at hx hy
  have hxy : x^2-y^2 = U := by dsimp [x,y]; nlinarith
  have hprod : x*y = V := by dsimp [x,y]; nlinarith
  let s := Real.sqrt T
  have hs : s^2 = T := Real.sq_sqrt hT.1
  have hss : |s| ≤ 1 := by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_one.mpr hT.2
  change T*linSquare a b U V - 2*(k-c*T)^2 = 0 at hroot
  rw [← hxy, ← hprod, linSquare_eval] at hroot
  have he : (s*(a*x+b*y))^2 = (k-c*T)^2 := by rw [mul_pow, hs]; linarith
  have habs (f : ℝ) : |f*T| ≤ |f| := by
    rw [abs_mul,abs_of_nonneg hT.1]
    exact mul_le_of_le_one_right (abs_nonneg _) hT.2
  have hU : |U| ≤ 1+|m| := (abs_add_le _ _).trans
    (add_le_add (lt_min_iff.mp hp).1.le (habs _))
  have hV : |V| ≤ 1+|d| := (abs_sub _ _).trans
    (add_le_add (lt_min_iff.mp hq).1.le (habs _))
  have hnorm : x^2+y^2 ≤ |U|+2*|V| := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have hh : (x^2+y^2)^2 = U^2+4*V^2 := by rw [← hxy, ← hprod]; ring
    rw [hh]
    nlinarith [sq_abs U,sq_abs V,mul_nonneg (abs_nonneg U) (abs_nonneg V)]
  have hxR : |x| ≤ R := by dsimp [R]; nlinarith only [hnorm,hU,hV,sq_abs x,sq_nonneg (|x|-1),sq_nonneg y,sq_nonneg x]
  have hyR : |y| ≤ R := by dsimp [R]; nlinarith only [hnorm,hU,hV,sq_abs y,sq_nonneg (|y|-1),sq_nonneg x,sq_nonneg y]
  have ht : |(-m)*s| ≤ R := by
    rw [abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) hss).trans (by dsimp [R]; linarith [abs_nonneg d])
  have hsR : |s| ≤ R := hss.trans (by dsimp [R]; linarith [abs_nonneg m, abs_nonneg d])
  -- The two complex square roots have opposite linear terms.
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · refine ⟨-m*s,x,y,s,ht,hxR,hyR,hsR,?_,?_,?_⟩
    · dsimp [U] at hxy; linear_combination hxy - m*hs
    · dsimp [V] at hprod; linear_combination hprod + d*hs
    · linear_combination he + c*hs
  · refine ⟨-m*s,-x,-y,s,ht,by simpa using hxR,by simpa using hyR,hsR,?_,?_,?_⟩
    · dsimp [U] at hxy; linear_combination hxy - m*hs
    · dsimp [V] at hprod; linear_combination hprod + d*hs
    · linear_combination -he + c*hs

private theorem scalar_normal_bound (a b c d : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (hd : d ≠ 0) :
    ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧ ∀ p q k : ℝ, |p| < ε → |q| < ε → |k| < ε →
    ∃ t x y s : ℝ, |t| ≤ R ∧ |x| ≤ R ∧ |y| ≤ R ∧ |s| ≤ R ∧
      t*s+x^2-y^2=p ∧ x*y+d*s^2=q ∧ s*(a*x+b*y+c*s)=k := by
  obtain ⟨A,B,_,hAB,hf⟩ := normal_fav a b c d hab hd
  exact short_lift a b c d A B hAB hf

open Set Metric Filter
open scoped Topology InnerProductSpace
namespace MO511

private theorem lift_cube (Q : QuadraticMap ℝ E F) (B : Module.Basis (Fin 3) ℝ F)
    (z p n v : E) {ε R : ℝ} (hε : 0 < ε) (hR : 0 ≤ R)
    (h : ∀ A C D : ℝ, |A| < ε → |C| < ε → |D| < ε →
      ∃ t x y s : ℝ, |t| ≤ R ∧ |x| ≤ R ∧ |y| ≤ R ∧ |s| ≤ R ∧
        Q (t • z + x • p + y • n + s • v) = D • B 0 + C • B 1 + A • B 2) :
    Covers Q := by
  let S := R * ‖z‖ + R * ‖p‖ + R * ‖n‖ + R * ‖v‖
  have hc (i : Fin 3) : ∀ᶠ u : F in 𝓝 0, |B.repr u i| < ε := by
    have hc := (B.coord i).continuous_of_finiteDimensional.continuousAt (x := (0 : F))
    have hpre := hc (Metric.ball_mem_nhds ((B.coord i) 0) hε)
    filter_upwards [hpre] with y hy
    change (B.coord i) y ∈ ball ((B.coord i) 0) ε at hy
    rw [map_zero, mem_ball_zero_iff, Real.norm_eq_abs] at hy
    exact hy
  have hall : Q '' closedBall (0 : E) S ∈ 𝓝 (0 : F) := by
    filter_upwards [hc 2, hc 1, hc 0] with u hu2 hu1 hu0
    obtain ⟨t, x, y, s, ht, hx, hy, hs, heq⟩ := h _ _ _ hu2 hu1 hu0
    refine ⟨_, mem_closedBall_zero_iff.mpr ?_, heq.trans ?_⟩
    · dsimp [S]
      calc
        _ ≤ ‖t • z‖ + ‖x • p‖ + ‖y • n‖ + ‖s • v‖ := by
          grw [norm_add_le, norm_add_le, norm_add_le]
        _ ≤ _ := by
          simp only [norm_smul, Real.norm_eq_abs]
          gcongr
    · simpa only [Fin.sum_univ_three] using B.sum_repr u
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hall
  exact ⟨r, S, hr, by dsimp [S]; positivity, hsub⟩

theorem casePlane
    (scalarForm : ∀ a b c d : ℝ, (a ≠ 0 ∨ b ≠ 0) → d ≠ 0 →
      ∃ ε R : ℝ, 0 < ε ∧ 0 ≤ R ∧ ∀ A C D : ℝ, |A| < ε → |C| < ε → |D| < ε →
        ∃ t x y s : ℝ, |t| ≤ R ∧ |x| ≤ R ∧ |y| ≤ R ∧ |s| ≤ R ∧
          t*s+x^2-y^2=A ∧ x*y+d*s^2=C ∧ s*(a*x+b*y+c*s)=D)
    (Q : QuadraticMap ℝ E F) (z p n v : E) (e h i j k : F) (he : e ≠ 0)
    (hsur : Function.Surjective Q)
    (hspan : ∀ a : E, ∃ t x y s : ℝ, a = t • z + x • p + y • n + s • v)
    (hform : ∀ t x y s : ℝ, Q (t • z + x • p + y • n + s • v) =
      (x*x-y*y+t*s) • e + (x*y) • h + (x*s) • i + (y*s) • j + (s*s) • k)
    (hoff : ∀ t x y s : ℝ, Q (t • z + x • p + y • n + s • v) = 0 → s = 0) :
    Covers Q := by
  classical
  by_cases hcol : ∃ c : ℝ, c • e = h
  · obtain ⟨c, rfl⟩ := hcol
    obtain ⟨w, hw⟩ := hsur (-k)
    obtain ⟨t,x,y,s,rfl⟩ := hspan w
    rw [hform] at hw
    let m := 1+s*s
    have hm : 0 < m := by dsimp [m]; nlinarith [sq_nonneg s]
    let T := m*(x*x-y*y+t*s+c*x*y) - s*s*(x*x-y*y+c*x*y)
    have hzero : Q (T • z + (x*s*m) • p + (y*s*m) • n + (m*m) • v) = 0 := by
      rw [hform]
      dsimp [T,m]
      linear_combination (norm := module) (1+s*s)^3 • hw
    exact False.elim ((mul_pos hm hm).ne' (hoff _ _ _ _ hzero))
  have hli : LinearIndependent ℝ ![h,e] := linearIndependent_fin2.mpr
    ⟨he, fun a ha ↦ hcol ⟨a,ha⟩⟩
  obtain ⟨w, hw⟩ := exists_linearIndependent_cons_of_lt_finrank hli (by simp [F])
  let B : Module.Basis (Fin 3) ℝ F := basisOfLinearIndependentOfCardEqFinrank hw (by simp [F])
  have hB0 : B 0 = w := by simp [B]
  have hB1 : B 1 = h := by simp [B]
  have hB2 : B 2 = e := by simp [B]
  let I := B.repr i
  let J := B.repr j
  let K := B.repr k
  have hi : i = I 0 • w + I 1 • h + I 2 • e := by
    have hh := (B.sum_repr i).symm
    rw [Fin.sum_univ_three] at hh
    simpa only [I,hB0,hB1,hB2] using hh
  have hj : j = J 0 • w + J 1 • h + J 2 • e := by
    have hh := (B.sum_repr j).symm
    rw [Fin.sum_univ_three] at hh
    simpa only [J,hB0,hB1,hB2] using hh
  have hk : k = K 0 • w + K 1 • h + K 2 • e := by
    have hh := (B.sum_repr k).symm
    rw [Fin.sum_univ_three] at hh
    simpa only [K,hB0,hB1,hB2] using hh
  let a := I 0
  let b := J 0
  let c := K 0 - I 0*J 1 - J 0*I 1
  let d := K 1 - I 1*J 1
  let A := I 2-2*J 1
  let C := J 2+2*I 1
  let D := (J 1)^2-(I 1)^2-I 2*J 1-J 2*I 1+K 2
  let P := p - A • z
  let N := n - C • z
  let V := v - J 1 • p - I 1 • n - D • z
  have changeInput (t x y s : ℝ) :
      t • z + x • P + y • N + s • V =
      (t-A*x-C*y-D*s) • z + (x-J 1*s) • p + (y-I 1*s) • n + s • v := by
    dsimp [P,N,V]
    module
  have canonical (t x y s : ℝ) : Q (t • z + x • P + y • N + s • V) =
      (s*(a*x+b*y+c*s)) • w + (x*y+d*s^2) • h + (t*s+x^2-y^2) • e := by
    rw [changeInput, hform, hi, hj, hk]
    dsimp [a,b,c,d,A,C,D]
    module
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! hz
    have range0 (r : ℝ) : ∃ s : ℝ, s*s*K 0 = r := by
      obtain ⟨v', hv'⟩ := hsur (r • w)
      obtain ⟨t,x,y,s,rfl⟩ := hspan v'
      rw [hform] at hv'
      have hcoord := congrArg (fun u ↦ B.repr u 0) hv'
      have hzI : (B.repr i) 0 = 0 := hz.1
      have hzJ : (B.repr j) 0 = 0 := hz.2
      refine ⟨s, ?_⟩
      simpa [← hB0, ← hB1, ← hB2, hzI,hzJ,K] using hcoord
    by_cases hK : 0 ≤ K 0
    · obtain ⟨s, hs⟩ := range0 (-1)
      nlinarith [mul_nonneg (mul_self_nonneg s) hK]
    · obtain ⟨s, hs⟩ := range0 1
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_self_nonneg s) (le_of_not_ge hK)]
  have hd : d ≠ 0 := by
    intro hd0
    obtain ⟨x,y,hxy,hw⟩ : ∃ x y : ℝ, x*y = 0 ∧ a*x+b*y+c = 0 := by
      rcases hab with ha | hb
      · exact ⟨-c/a, 0, by simp, by field_simp [ha]; ring⟩
      · exact ⟨0, -c/b, by simp, by field_simp [hb]; ring⟩
    have hh := canonical (y^2-x^2) x y 1
    simp [hd0,hw,hxy] at hh
    have hQzero : Q ((y^2-x^2) • z + x • P + y • N + (1:ℝ) • V) = 0 := by
      simpa only [one_smul, show y^2-x^2+x^2-y^2=0 by ring, zero_smul] using hh
    rw [changeInput] at hQzero
    exact one_ne_zero (hoff _ _ _ _ hQzero)
  obtain ⟨ε,R,hε,hR,hlift⟩ := scalarForm a b c d hab hd
  apply lift_cube Q B z P N V hε hR
  intro u v' w' hu hv' hw'
  obtain ⟨t,x,y,s,ht,hx,hy,hs,h₁,h₂,h₃⟩ := hlift u v' w' hu hv' hw'
  exact ⟨t,x,y,s,ht,hx,hy,hs, by rw [canonical,h₁,h₂,h₃,hB0,hB1,hB2]⟩
end MO511

open Set Metric
open OMA.R_mo_511197_R1
namespace MO511

private theorem polar_double (Q : QuadraticMap ℝ E F) (z x : E) :
    Q.polarBilin z x = (2 : ℝ) • QuadraticMap.associated Q z x := by
  have h := DFunLike.congr_fun (DFunLike.congr_fun (QuadraticMap.two_nsmul_associated ℝ Q) z) x
  simpa [two_smul] using h.symm

set_option maxHeartbeats 800000 in
theorem adapted (Q : QuadraticMap ℝ E F) (hsur : Function.Surjective Q)
    (z : E) (hz : Q z = 0) (hz' : z ≠ 0)
    (hnz : QuadraticMap.associated Q z ≠ 0)
    (hrank : Module.finrank ℝ (QuadraticMap.associated Q z).range ≤ 1)
    (hnopair : ∀ a, Q a = 0 → QuadraticMap.associated Q z a = 0) :
    ∃ (p n v : E) (e h i j k : F), e ≠ 0 ∧
      (∀ a : E, ∃ t x y s : ℝ, a = t • z + x • p + y • n + s • v) ∧
      (∀ t x y s : ℝ, Q (t • z + x • p + y • n + s • v) =
        (x*x-y*y+t*s) • e + (x*y) • h + (x*s) • i + (y*s) • j + (s*s) • k) ∧
      (∀ t x y s : ℝ, Q (t • z + x • p + y • n + s • v) = 0 → s = 0) := by
  classical
  let B := QuadraticMap.associated Q z
  obtain ⟨v, hv⟩ : ∃ v, B v ≠ 0 := by
    by_contra! hh
    exact hnz (LinearMap.ext hh)
  let D := Q.polarBilin z
  let e := D v
  have he : e ≠ 0 := by
    change Q.polarBilin z v ≠ 0
    rw [polar_double]
    exact smul_ne_zero (by norm_num) hv
  have hev : e ∈ B.range := by
    refine ⟨(2:ℝ) • v, ?_⟩
    rw [map_smul]
    exact (polar_double Q z v).symm
  have hline : ℝ ∙ e = B.range := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem ..).mpr hev) (by rwa [finrank_span_singleton he])
  have hDz : D z = 0 := by simp [D, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_self, hz]
  have hoffline (a : E) (c : ℝ) (h : Q a = c • e) : D a = 0 := by
    have hm : D a ∈ ℝ ∙ e := by
      rw [hline]
      exact ⟨(2:ℝ) • a, (B.map_smul _ _).trans (polar_double Q z a).symm⟩
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hm
    by_contra hne
    have hb' : b ≠ 0 := by rintro rfl; simp_all
    have hh : Q (a + (-c/b) • z) = 0 := by
      rw [quadratic_add_smul_of_zero Q hz]
      change Q a + _ • D a = 0
      rw [h, ← hb, smul_smul, ← add_smul]
      have : c + -c / b * b = 0 := by field_simp; ring
      rw [this, zero_smul]
    have ha : D (a + (-c/b) • z) = 0 := by
      rw [show D (a + (-c/b) • z) = _ from polar_double Q z _, hnopair _ hh, smul_zero]
    apply hne
    simpa [map_add, map_smul, hDz] using ha
  obtain ⟨p, hp⟩ := hsur e
  obtain ⟨n, hn⟩ := hsur (-e)
  have hDp : D p = 0 := hoffline p 1 (by simpa using hp)
  have hDn : D n = 0 := hoffline n (-1) (by simpa using hn)
  have hD (t x y s : ℝ) : D (t • z + x • p + y • n + s • v) = s • e := by
    simp [map_add, map_smul, hDz, hDp, hDn, e]
  have hpolar (a b : E) : QuadraticMap.polar Q a b = Q.polarBilin a b :=
    (Q.polarBilin_apply_apply a b).symm
  have hsum (a b : E) : Q (a+b) = Q a + Q b + Q.polarBilin a b := by
    rw [QuadraticMap.map_add (Q : E → F), hpolar]
  have htz (t x : ℝ) : Q (t • z + x • p) = (x*x) • e := by
    simp only [hsum, Q.map_smul, map_smul, LinearMap.smul_apply, hp, hz,
      show Q.polarBilin z p = 0 from hDp, smul_zero, zero_add, add_zero]
  have hi : LinearIndependent ℝ ![z,p,n,v] := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg l
    simp [Fin.sum_univ_four] at hg
    have hd := congrArg D hg
    rw [hD, map_zero] at hd
    have hs := (smul_eq_zero.mp hd).resolve_right he
    rw [hs, zero_smul, add_zero] at hg
    have hh : g 0 • z + g 1 • p = (-g 2) • n := by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left hg
    have hq := congrArg Q hh
    rw [htz, Q.map_smul, hn, smul_neg, ← neg_smul] at hq
    have heq := smul_left_injective ℝ he hq
    have hx : g 1 = 0 := by nlinarith [sq_nonneg (g 2)]
    have hy : g 2 = 0 := by nlinarith [sq_nonneg (g 1)]
    rw [hx, hy, zero_smul, zero_smul, add_zero, add_zero] at hg
    have ht := (smul_eq_zero.mp hg).resolve_right hz'
    fin_cases l <;> assumption
  let basis := basisOfLinearIndependentOfCardEqFinrank hi (by simp [E])
  have hspan (a : E) : ∃ t x y s : ℝ, a = t • z + x • p + y • n + s • v := by
    refine ⟨basis.repr a 0, basis.repr a 1, basis.repr a 2, basis.repr a 3, ?_⟩
    have harr := basis.sum_repr a
    rw [Fin.sum_univ_four] at harr
    simpa [basis] using harr.symm
  refine ⟨p,n,v,e,Q.polarBilin p n,Q.polarBilin p v,Q.polarBilin n v,Q v,he,hspan,?_,?_⟩
  · intro t x y s
    simp only [hsum, Q.map_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      hz, hp, hn, show Q.polarBilin z p = 0 from hDp,
      show Q.polarBilin z n = 0 from hDn, show Q.polarBilin z v = e from rfl,
      smul_zero, add_zero, zero_add]
    module
  · intro t x y s hra
    have hh := hnopair _ hra
    have hd : D (t • z + x • p + y • n + s • v) = 0 := by
      rw [show D _ = _ from polar_double Q z _, hh, smul_zero]
    rw [hD] at hd
    exact (smul_eq_zero.mp hd).resolve_right he

end MO511

theorem OMA.solution : OMA.R_mo_511197_R1.H1 := by
  classical
  intro Q hsur hzero hnr hsmall
  obtain ⟨z,hz',hz⟩ := hzero
  by_cases hpair : ∃ p, Q p = 0 ∧ QuadraticMap.associated Q z p ≠ 0
  · obtain ⟨p,hp,hcross⟩ := hpair
    exact caseHyperbolic Q hsur hz hp hcross (hsmall z hz) (hsmall p hp)
  · have hzperp (a) (ha : Q a = 0) : QuadraticMap.associated Q z a = 0 :=
      not_ne_iff.mp (fun h ↦ hpair ⟨a,ha,h⟩)
    obtain ⟨p,n,v,e,h,i,j,k,he,hspan,hform,hoff⟩ :=
      MO511.adapted Q hsur z hz hz' (hnr z hz') (hsmall z hz) hzperp
    exact MO511.casePlane scalar_normal_bound Q z p n v e h i j k he hsur hspan hform hoff
