import OMAStatements.S_mo_56379

-- John Bentin, MathOverflow 56379. A universal volume bound.
open Set Metric MeasureTheory Filter Topology
open scoped RealInnerProductSpace Pointwise ENNReal
noncomputable section
namespace OMA.S_mo_56379
variable {K : Set Space}

private lemma firstMoment (b : Body K) (f : Space →L[ℝ] ℝ) :
    (∫ y in K, f y) = 0 := by
  have hi : IntegrableOn (fun x : Space => x) K volume :=
    ContinuousOn.integrableOn_compact b.compact continuous_id.continuousOn
  rw [f.integral_comp_comm hi, b.centered, map_zero]

private lemma posVol (b : Body K) : 0 < volume.real K :=
  ENNReal.toReal_pos (ne_of_gt ((isOpen_interior.measure_pos volume ⟨0, b.inside⟩).trans_le
    (measure_mono interior_subset))) b.compact.measure_lt_top.ne

-- Integrate a nonnegative affine function after contraction towards p.
private lemma contract (b : Body K) {p : Space} (hp : p ∈ K) (f : Space →L[ℝ] ℝ)
    {h : ℝ} (hh : ∀ x ∈ K, f x ≤ h) {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    -(t^3) * f p ≤ (1+t+t^2)*h := by
  let a := (1-t) • p
  let g : Space → ℝ := fun y => h - f y
  have hk : (fun y => a + y) '' (t • K) ⊆ K := by
    rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact b.convex hp hy (by linarith : 0 ≤ 1-t) ht.le (by ring)
  have ih : IntegrableOn f K volume :=
    ContinuousOn.integrableOn_compact b.compact f.continuous.continuousOn
  have hc : ∀ r : ℝ, IntegrableOn (fun _ => r) K volume :=
    fun r => ContinuousOn.integrableOn_compact b.compact continuous_const.continuousOn
  have ig : IntegrableOn g K volume := (hc h).sub ih
  have ip : 0 ≤ᵐ[volume.restrict K] g := by
    filter_upwards [ae_restrict_mem b.compact.measurableSet] with x hx
    exact sub_nonneg.mpr (hh x hx)
  have le := setIntegral_mono_set (s := (fun y => a + y) '' (t • K)) ig ip (Filter.Eventually.of_forall hk)
  rw [(measurePreserving_add_left volume a).setIntegral_image_emb
    (MeasurableEquiv.addLeft a).measurableEmbedding] at le
  have eq := Measure.setIntegral_comp_smul_of_pos volume (fun y => g (a + y)) K ht
  have val : (∫ y in K, g (a + t • y)) = volume.real K * (h - (1-t)*f p) := by
    have e : (fun y => g (a + t • y)) =
        fun y => (h - (1-t) * f p) - t * f y := by
      ext y
      simp only [g,a,map_add,map_smul,smul_eq_mul]
      ring
    rw [e, integral_sub (hc _) (ih.const_mul t), setIntegral_const, integral_const_mul,
      firstMoment b f, smul_eq_mul, mul_zero, sub_zero]
  have val' : (∫ y in K, g y) = volume.real K * h := by
    dsimp [g]
    rw [integral_sub (hc _) ih, setIntegral_const, firstMoment b f, smul_eq_mul, sub_zero]
  rw [val, finrank_euclideanSpace_fin, smul_eq_mul, ← div_eq_inv_mul] at eq
  rw [val', ← (eq_div_iff (by positivity : t^3 ≠ 0)).mp eq] at le
  have l : (h - (1-t)*f p)*t^3 ≤ h :=
    le_of_mul_le_mul_left (by rw [← mul_assoc]; exact le) (posVol b)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht')
  linarith

private lemma opposite (b : Body K) {p : Space} (hp : p ∈ K) :
    (-(1/3 : ℝ)) • p ∈ K := by
  by_contra hn
  obtain ⟨f,h,hf,hp'⟩ := geometric_hahn_banach_closed_point b.convex b.compact.isClosed hn
  rw [map_smul, smul_eq_mul] at hp'
  have lim : -(1:ℝ)^3 * f p ≤ (1+1+1^2)*h := by
    have H : ∀ᶠ t : ℝ in 𝓝[<] (1:ℝ), -(t^3)*f p ≤ (1+t+t^2)*h := by
      filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with t ht
      exact contract b hp f (fun y hy => (hf y hy).le) ht.1 ht.2
    exact le_of_tendsto_of_tendsto (f := fun t : ℝ => -(t^3)*f p) (g := fun t : ℝ => (1+t+t^2)*h) (Continuous.continuousWithinAt (by fun_prop :
      Continuous (fun t : ℝ => -(t^3)*f p))) (Continuous.continuousWithinAt (by fun_prop :
      Continuous (fun t : ℝ => (1+t+t^2)*h))) H
  linarith

private lemma bdy (b : Body K) : frontier K ⊆ K :=
  fun _ h => b.compact.isClosed.closure_eq.subset (frontier_subset_closure h)

private lemma bcompact (b : Body K) : IsCompact (frontier K) :=
  b.compact.of_isClosed_subset isClosed_frontier (bdy b)

private lemma ray (b : Body K) {u : Space} (hu : ‖u‖ = 1) :
    ∃ r : ℝ, 0 < r ∧ r • u ∈ frontier K ∧ ∀ t : ℝ, 0 ≤ t → t • u ∈ K → t ≤ r := by
  have hn := mem_interior_iff_mem_nhds.mp b.inside
  have hg : 0 < gauge K u :=
    (gauge_pos (absorbent_nhds_zero hn) (b.compact.isVonNBounded ℝ)).mpr
      (norm_pos_iff.mp (by rw [hu]; norm_num))
  refine ⟨_, inv_pos.mpr hg, ?_, ?_⟩
  · rw [← gauge_eq_one_iff_mem_frontier b.convex hn, gauge_smul_of_nonneg
      (inv_nonneg.mpr hg.le), smul_eq_mul, inv_mul_cancel₀ hg.ne']
  · intro t ht htK
    have hh := gauge_le_one_of_mem htK
    rw [gauge_smul_of_nonneg ht, smul_eq_mul] at hh
    rwa [← one_div, le_div_iff₀ hg]

private lemma crossMax (b : Body K) {u : Space} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) (hx : R • u ∈ frontier K)
    (hupp : ∀ p ∈ frontier K, ‖p‖ ≤ R) :
    ∃ y ∈ frontier K, ⟪u,y⟫ = 0 ∧ R/3 ≤ ‖y‖ := by
  obtain ⟨d,hd,hf,he⟩ := ray b (u := -u) (by rwa [norm_neg])
  have hd' : R/3 ≤ d := by
    apply he _ (by positivity)
    convert opposite b (bdy b hx) using 1
    module
  have hu' : ⟪u,u⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hu,one_pow]
  obtain ⟨y,⟨hy,huy⟩,hm⟩ := ((bcompact b).inter_right
    (isClosed_le (show Continuous (fun p : Space => ⟪u,p⟫) by fun_prop)
      (continuous_const (y := (0:ℝ))))).exists_isMaxOn
        ⟨_,hf,show ⟪u,d • -u⟫ ≤ 0 by rw [real_inner_smul_right,inner_neg_right,hu']; linarith⟩
        continuous_norm.continuousOn
  have low := hm (a := d • -u)
    ⟨hf,show ⟪u,d • -u⟫ ≤ 0 by rw [real_inner_smul_right,inner_neg_right,hu']; linarith⟩
  change ‖d • -u‖ ≤ ‖y‖ at low
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd,norm_neg,hu,mul_one] at low
  refine ⟨y,hy,le_antisymm huy ?_,hd'.trans low⟩
  change ⟪u,y⟫ ≤ 0 at huy
  by_contra! h
  have hl : IsLocalMaxOn norm (frontier K) y := by
    have ho : {p : Space | ⟪u,p⟫ < 0} ∈ 𝓝 y :=
      (isOpen_lt (by fun_prop : Continuous (fun p : Space => ⟪u,p⟫)) continuous_const).mem_nhds h
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ho] with p hp hp'
    exact hm ⟨hp,le_of_lt (show ⟪u,p⟫ < 0 from hp')⟩
  have hl' : IsLocalMaxOn norm (frontier K) (R • u) := by
    filter_upwards [self_mem_nhdsWithin] with p hp
    change ‖p‖ ≤ ‖R • u‖
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR,hu,mul_one]
    exact hupp p hp
  rw [b.unstable _ hy _ hx hl hl',real_inner_smul_right,hu'] at h
  linarith

private lemma smallSide (b : Body K) {n : Space} {a : ℝ}
    (cut : ∀ p ∈ frontier K, ⟪n,p⟫ = 0 → a ≤ ‖p‖)
    {p : Space} (hp : p ∈ frontier K) (hp' : 0 < ⟪n,p⟫) (hs : ‖p‖ < a) :
    ∃ y ∈ frontier K, 0 < ⟪n,y⟫ ∧ IsLocalMinOn norm (frontier K) y := by
  obtain ⟨y,⟨hy,hny⟩,hm⟩ := ((bcompact b).inter_right
    (isClosed_le (continuous_const (y := (0:ℝ)))
      (show Continuous (fun q : Space => ⟪n,q⟫) by fun_prop))).exists_isMinOn
        ⟨_,hp,hp'.le⟩ continuous_norm.continuousOn
  have hh : 0 < ⟪n,y⟫ := lt_of_le_of_ne hny fun he =>
    (not_lt.mpr (cut y hy he.symm)) (lt_of_le_of_lt (hm ⟨hp,hp'.le⟩) hs)
  refine ⟨y,hy,hh,?_⟩
  have ho : {q : Space | 0 < ⟪n,q⟫} ∈ 𝓝 y :=
    (isOpen_lt continuous_const (by fun_prop : Continuous (fun q : Space => ⟪n,q⟫))).mem_nhds hh
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ho] with q hq hq'
  exact hm ⟨hq,le_of_lt (show 0 < ⟪n,q⟫ from hq')⟩

private lemma pole (b : Body K) {n : Space} (hn : ‖n‖ = 1) {a : ℝ}
    (cut : ∀ p ∈ frontier K, ⟪n,p⟫ = 0 → a ≤ ‖p‖) :
    ∃ z : Space, ‖z‖ = 1 ∧ (z = n ∨ z = -n) ∧ ∃ c : ℝ, a ≤ c ∧ c • z ∈ K := by
  obtain ⟨e,he,hp,_⟩ := ray b hn
  obtain ⟨d,hd,hq,_⟩ := ray b (u := -n) (by rwa [norm_neg])
  by_cases h : a ≤ e
  · exact ⟨n,hn,.inl rfl,e,h,bdy b hp⟩
  by_cases h' : a ≤ d
  · exact ⟨-n,by rwa [norm_neg],.inr rfl,d,h',bdy b hq⟩
  have ho : ⟪n,n⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  obtain ⟨x,hx,hx',hmx⟩ := smallSide b cut hp
    (by rw [real_inner_smul_right,ho,mul_one]; exact he)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,hn,mul_one]; exact lt_of_not_ge h)
  have cut' : ∀ p ∈ frontier K, ⟪-n,p⟫ = 0 → a ≤ ‖p‖ := by
    simpa only [inner_neg_left,neg_eq_zero] using cut
  obtain ⟨y,hy,hy',hmy⟩ := smallSide b cut' hq
    (by rw [real_inner_smul_right,inner_neg_left,inner_neg_right,neg_neg,ho,mul_one]; exact hd)
    (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd,norm_neg,hn,mul_one]; exact lt_of_not_ge h')
  rw [← b.stable _ hx _ hy hmx hmy,inner_neg_left] at hy'
  linarith

private lemma unitDir {x : Space} (hx : x ≠ 0) : ∃ u : Space, ‖u‖ = 1 ∧ ‖x‖ • u = x := by
  have h := norm_pos_iff.mpr hx
  exact ⟨‖x‖⁻¹ • x,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),
    inv_mul_cancel₀ h.ne'],smul_inv_smul₀ h.ne' x⟩

private lemma perp (u v : Space) :
    ∃ n : Space, ‖n‖ = 1 ∧ ⟪u,n⟫ = 0 ∧ ⟪v,n⟫ = 0 := by
  let L := Submodule.span ℝ ({u,v} : Set Space)
  have hn : L ≠ ⊤ := by
    have hc : Module.finrank ℝ L ≤ 2 := by
      classical
      refine (finrank_span_le_card _).trans ?_
      simpa using (Finset.card_insert_le u ({v} : Finset Space))
    intro he
    rw [he] at hc
    simp [Space] at hc
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show Lᗮ ≠ ⊥ from mt Submodule.orthogonal_eq_bot_iff.mp hn)
  obtain ⟨n,hno,he⟩ := unitDir hne
  have hy : ∀ w ∈ L, ⟪w,n⟫ = 0 := by
    intro w hw
    have ho := (Submodule.mem_orthogonal L x).mp hx w hw
    nth_rw 1 [← he] at ho
    rw [real_inner_smul_right] at ho
    exact (mul_eq_zero.mp ho).resolve_left (norm_ne_zero_iff.mpr hne)
  exact ⟨n,hno,hy u (Submodule.subset_span (by simp)),hy v (Submodule.subset_span (by simp))⟩

private lemma frame {u v n : Space} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (huv : ⟪u,v⟫ = 0) (hun : ⟪u,n⟫ = 0) (hvn : ⟪v,n⟫ = 0) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ Space, B 0 = u ∧ B 1 = v ∧ B 2 = n := by
  let w : Fin 3 → Space := ![u,v,n]
  have hvu : ⟪v,u⟫ = 0 := (real_inner_comm _ _).trans huv
  have hnu : ⟪n,u⟫ = 0 := (real_inner_comm _ _).trans hun
  have hnv : ⟪n,v⟫ = 0 := (real_inner_comm _ _).trans hvn
  have ho : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [w,huv,hun,hvn,hvu,hnu,hnv,hu,hv,hn]
  have ht := ho.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [Space])
  refine ⟨OrthonormalBasis.mk ho ht.ge, ?_⟩
  rw [OrthonormalBasis.coe_mk]
  exact ⟨rfl,rfl,rfl⟩

private lemma axisGauge (b : Body K) {u : Space} {r : ℝ} (hr : 0 < r)
    (hp : r • u ∈ K) (a : ℝ) : r * gauge K (a • u) ≤ 3 * |a| := by
  have h : (r/3) • u ∈ K := by
    have H := b.convex (interior_subset b.inside) hp
      (show 0 ≤ (2/3:ℝ) by norm_num) (show 0 ≤ (1/3:ℝ) by norm_num) (by norm_num)
    convert H using 1
    module
  have h' : (r/3) • -u ∈ K := by
    convert opposite b hp using 1
    module
  have ht (w : Space) (hw : (r/3) • w ∈ K) (t : ℝ) (hp' : 0 ≤ t) :
      r * gauge K (t • w) ≤ 3 * t := by
    have hh := gauge_le_one_of_mem hw
    rw [gauge_smul_of_nonneg (by positivity : 0 ≤ r/3),smul_eq_mul] at hh
    rw [gauge_smul_of_nonneg hp',smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hh hp']
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
    exact ht u h a ha
  · simpa only [abs_of_nonpos ha,neg_smul,smul_neg,neg_neg] using ht (-u) h' (-a) (by linarith)

private lemma equator (b : Body K) {R S : ℝ} (hr : 0 < R) (hs : R/3 ≤ S)
    (B : OrthonormalBasis (Fin 3) ℝ Space) (hx : R • B 0 ∈ K) (hy : S • B 1 ∈ K)
    (p : Space) (hp : p ∈ frontier K) (hz : ⟪B 2,p⟫ = 0) : R / (3*Real.sqrt 10) ≤ ‖p‖ := by
  let a := ⟪B 0,p⟫
  let c := ⟪B 1,p⟫
  have eq : a • B 0 + c • B 1 = p := by
    simpa only [Fin.sum_univ_three,OrthonormalBasis.repr_apply_apply,hz,zero_smul,add_zero]
      using B.sum_repr p
  have sq : |a|^2 + |c|^2 = ‖p‖^2 := by
    simpa only [Fin.sum_univ_three,Real.norm_eq_abs,hz,abs_zero,zero_pow (by decide : 2 ≠ 0),
      add_zero] using B.sum_sq_norm_inner_right p
  have ha := axisGauge b hr hx a
  have hc := axisGauge b (show 0 < S by linarith) hy c
  have hc' := mul_le_mul_of_nonneg_right hs (gauge_nonneg (s := K) (x := c • B 1))
  have hg := gauge_add_le b.convex
    (absorbent_nhds_zero (mem_interior_iff_mem_nhds.mp b.inside)) (a • B 0) (c • B 1)
  rw [eq, (gauge_eq_one_iff_mem_frontier b.convex
    (mem_interior_iff_mem_nhds.mp b.inside)).mpr hp] at hg
  have h : R ≤ 3 * (|a| + 3*|c|) := by linarith [mul_le_mul_of_nonneg_left hg hr.le]
  have hq : |a| + 3*|c| ≤ ‖p‖ * Real.sqrt 10 := by
    have aux : (‖p‖ * Real.sqrt 10)^2 = ‖p‖^2 * 10 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq,aux,sq_nonneg (3*|a| - |c|)]
  rw [div_le_iff₀ (by positivity)]
  linarith

-- A right-angled frame rooted at the center of mass.
private lemma spikes (b : Body K) :
    ∃ (B : OrthonormalBasis (Fin 3) ℝ Space) (R S T : ℝ),
      0 < R ∧ K ⊆ closedBall 0 R ∧ R/3 ≤ S ∧ R/(3*Real.sqrt 10) ≤ T ∧
      R • B 0 ∈ K ∧ S • B 1 ∈ K ∧ T • B 2 ∈ K := by
  obtain ⟨x,hx,hxm⟩ := b.compact.exists_isMaxOn
    ⟨_,interior_subset b.inside⟩ continuous_norm.continuousOn
  have h0 : 0 < ‖x‖ := by
    obtain ⟨d,hd,hf,_⟩ := ray b (u := EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (by simp)
    exact lt_of_lt_of_le (by simpa [norm_smul,abs_of_pos hd] using hd :
      0 < ‖d • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : Space)‖) (hxm (bdy b hf))
  obtain ⟨u,hu,hu'⟩ := unitDir (norm_pos_iff.mp h0)
  have f : ‖x‖ • u ∈ frontier K := by
    obtain ⟨r,hr,hf,he⟩ := ray b hu
    have hh : ‖r • u‖ ≤ ‖x‖ := hxm (bdy b hf)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one] at hh
    rwa [le_antisymm (he _ h0.le (hu'.symm ▸ hx)) hh]
  obtain ⟨y,hy,huv',hs⟩ := crossMax b hu h0 f (fun p hp => hxm (bdy b hp))
  have hs' : 0 < ‖y‖ := by linarith
  obtain ⟨v,hv,hv'⟩ := unitDir (norm_pos_iff.mp hs')
  have huv : ⟪u,v⟫ = 0 := by
    have hh : ⟪u,‖y‖ • v⟫ = 0 := by rwa [hv']
    rw [real_inner_smul_right] at hh
    exact (mul_eq_zero.mp hh).resolve_left hs'.ne'
  obtain ⟨n,hn,hun,hvn⟩ := perp u v
  obtain ⟨B,hBu,hBv,hBn⟩ := frame hu hv hn huv hun hvn
  have hcut := equator b h0 hs B (by rwa [hBu,hu']) (by rw [hBv,hv']; exact bdy b hy)
  rw [hBn] at hcut
  obtain ⟨z,hz,hz',c,hc,hcz⟩ := pole b hn hcut
  have huz : ⟪u,z⟫ = 0 := by rcases hz' with rfl|rfl <;> simp [hun]
  have hvz : ⟪v,z⟫ = 0 := by rcases hz' with rfl|rfl <;> simp [hvn]
  obtain ⟨C,hCu,hCv,hCz⟩ := frame hu hv hz huv huz hvz
  refine ⟨C,‖x‖,‖y‖,c,h0,?_,hs,hc,?_,?_,?_⟩
  · intro p hp
    rw [mem_closedBall,dist_zero_right]
    exact hxm hp
  · rwa [hCu,hu']
  · rw [hCv,hv']
    exact bdy b hy
  · rwa [hCz]
private abbrev X := Fin 3 → ℝ
private def mass (v : X) := v 0 + v 1 + v 2
private def simplex : Set X := {v | (∀ i, 0 ≤ v i) ∧ mass v ≤ 1}

private lemma simplexCompact : IsCompact simplex := by
  have he : simplex = Icc (0:X) 1 ∩ {v | mass v ≤ 1} := by
    ext x
    refine ⟨fun h => ⟨⟨h.1,?_⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
    change x ≤ (1:X)
    have hh : x 0 + x 1 + x 2 ≤ 1 := h.2
    have h' : ∀ i, 0 ≤ x i := h.1
    intro i
    change x i ≤ 1
    fin_cases i <;> simp <;> linarith [h' 0,h' 1,h' 2]
  rw [he]
  exact isCompact_Icc.inter_right (isClosed_le (by unfold mass; fun_prop) continuous_const)

-- The eight sign images of the positive simplex cover the unit cross-polytope.
private lemma simplexVol : 1/6 ≤ volume.real simplex := by
  let L : Set X := {x | ∑ i, |x i| < 1}
  have vl : volume L = ENNReal.ofReal (4/3) := by
    have hh := volume_sum_rpow_lt_one (Fin 3) (le_refl (1:ℝ))
    have hg := Real.Gamma_nat_eq_factorial 3
    have hg' := Real.Gamma_nat_eq_factorial 1
    norm_num [Nat.factorial] at hg hg'
    norm_num [hg,hg'] at hh
    exact hh
  let M (s : Fin 3 → Bool) : X →ₗ[ℝ] X :=
    Matrix.toLin' (Matrix.diagonal (fun i => if s i then (1:ℝ) else -1))
  have vm (s : Fin 3 → Bool) : volume (M s '' simplex) = volume simplex := by
    rw [Measure.addHaar_image_linearMap]
    have det : |LinearMap.det (M s)| = 1 := by
      unfold M
      rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three,abs_mul,abs_mul]
      simp only [apply_ite abs, abs_neg, abs_one, ite_self, one_mul]
    rw [det, ENNReal.ofReal_one,one_mul]
  have sub : L ⊆ ⋃ s, M s '' simplex := by
    intro x hx
    classical
    refine mem_iUnion.mpr ⟨fun i => decide (0 ≤ x i),fun i => |x i|,⟨fun i => abs_nonneg _,?_⟩,?_⟩
    · change ∑ i, |x i| < 1 at hx
      rw [Fin.sum_univ_three] at hx
      exact hx.le
    · ext i
      simp only [M,Matrix.toLin'_apply,Matrix.mulVec_diagonal,decide_eq_true_eq]
      split
      · next h => simp [abs_of_nonneg h]
      · next h => simp [abs_of_neg (not_le.mp h)]
  have vv := (measure_mono (μ := volume) sub).trans
    (measure_iUnion_fintype_le volume (fun s => M s '' simplex))
  rw [vl] at vv
  simp only [vm,Finset.sum_const,Finset.card_univ,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul] at vv
  norm_num at vv
  have q := ENNReal.toReal_mono (by have hv : volume simplex ≠ ∞ := simplexCompact.measure_ne_top; finiteness) vv
  norm_num [ENNReal.toReal_ofReal,← measureReal_def] at q
  linarith

-- A shell of the tetrahedron. Its relative volume is 1-t^3.
private lemma layer {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    t*(1+t+t^2)*volume.real simplex ≤ (1+t+t^2+t^3)*(∫ v in simplex, mass v) := by
  have inc : t • simplex ⊆ simplex := by
    rintro _ ⟨v,hv,rfl⟩
    refine ⟨fun i => mul_nonneg ht.le (hv.1 i), ?_⟩
    change t*v 0 + t*v 1 + t*v 2 ≤ 1
    have hv' : v 0 + v 1 + v 2 ≤ 1 := hv.2
    nlinarith
  have hi : IntegrableOn mass simplex volume :=
    ContinuousOn.integrableOn_compact simplexCompact (by unfold mass; fun_prop)
  have hc := (simplexCompact.smul t).measurableSet
  have ine : (∫ _ : X in simplex \ (t • simplex), t) ≤
      ∫ v in simplex \ (t • simplex), mass v := by
    apply setIntegral_mono_on _ (hi.mono_set sdiff_subset) (simplexCompact.measurableSet.diff hc)
    · intro v hv
      by_contra! h
      apply hv.2
      refine ⟨t⁻¹ • v,⟨fun i => mul_nonneg (by positivity) (hv.1.1 i),?_⟩,smul_inv_smul₀ ht.ne' v⟩
      change mass v < t at h
      change t⁻¹*v 0 + t⁻¹*v 1 + t⁻¹*v 2 ≤ 1
      rw [← mul_add,← mul_add,inv_mul_le_iff₀ ht,mul_one]
      exact h.le
    · exact (ContinuousOn.integrableOn_compact (μ := volume) (f := fun _ => t)
        simplexCompact continuous_const.continuousOn).mono_set sdiff_subset
  have vs : volume.real (t • simplex) = t^3 * volume.real simplex := by
    rw [measureReal_def,Measure.addHaar_smul,show Module.finrank ℝ X = 3 by simp [X],
      abs_of_pos (by positivity : 0 < t^3), ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  have eq := Measure.setIntegral_comp_smul_of_pos volume mass simplex ht
  have lin : (fun v => mass (t • v)) = (fun v => t * mass v) := by
    ext v
    simp [mass,mul_add]
  rw [lin,integral_const_mul,show Module.finrank ℝ X = 3 by simp [X],
    smul_eq_mul,← div_eq_inv_mul] at eq
  rw [setIntegral_const,smul_eq_mul,measureReal_sdiff inc hc simplexCompact.measure_ne_top,
    vs,setIntegral_sdiff hc hi inc,← (eq_div_iff (by positivity : t^3 ≠ 0)).mp eq] at ine
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ht')
  linarith only [ine]

private lemma moment : 1/8 ≤ ∫ v in simplex, mass v := by
  let m := ∫ v in simplex, mass v
  have lim : (1:ℝ)*(1+1+1^2)*volume.real simplex ≤ (1+1+1^2+1^3)*m := by
    apply le_of_tendsto_of_tendsto (b := 𝓝[<] (1:ℝ))
      (f := fun t : ℝ => t*(1+t+t^2)*volume.real simplex)
      (g := fun t : ℝ => (1+t+t^2+t^3)*m)
    · exact Continuous.continuousWithinAt (by fun_prop)
    · exact Continuous.continuousWithinAt (by fun_prop)
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with t ht
    exact layer ht.1 ht.2
  change 1/8 ≤ m
  linarith [simplexVol]

-- Linear change of variables, then an orthogonal change of coordinates.
private def back (B : OrthonormalBasis (Fin 3) ℝ Space) (v : X) : Space :=
  B.repr.symm (WithLp.toLp 2 v)

private lemma coord (B : OrthonormalBasis (Fin 3) ℝ Space) (v : X) (i : Fin 3) :
    ⟪B i,back B v⟫ = v i := by
  rw [← B.repr_apply_apply, back, LinearIsometryEquiv.apply_symm_apply]

private lemma backRep (B : OrthonormalBasis (Fin 3) ℝ Space) (v : X) :
    back B v = v 0 • B 0 + v 1 • B 1 + v 2 • B 2 := by
  simpa only [Fin.sum_univ_three,OrthonormalBasis.repr_apply_apply,coord]
    using (B.sum_repr (back B v)).symm

private lemma linInt (g : X → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) (h : 0 < M.det) :
    (∫ x in Matrix.toLin' M '' simplex, g x) =
    M.det * (∫ v in simplex, g ((Matrix.toLin' M) v)) := by
  let L := Matrix.toLin' M
  have hd : LinearMap.det L = M.det := LinearMap.det_toLin' M
  have hn : LinearMap.det L ≠ 0 := by rw [hd]; exact h.ne'
  have he : MeasurableEmbedding L :=
    L.continuous_of_finiteDimensional.measurableEmbedding (L.equivOfDetNeZero hn).injective
  have eq := he.setIntegral_map (μ := volume) g (L '' simplex)
  rw [Set.preimage_image_eq _ he.injective, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,
    hd, abs_of_pos (inv_pos.mpr h),Measure.restrict_smul,integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity),smul_eq_mul] at eq
  change (∫ x in L '' simplex, g x) = M.det * (∫ v in simplex, g (L v))
  rw [← eq, mul_inv_cancel_left₀ h.ne']

private lemma transfer (g : Space → ℝ) (B : OrthonormalBasis (Fin 3) ℝ Space)
    (p : Space) (M : Matrix (Fin 3) (Fin 3) ℝ) (h : 0 < M.det) :
    (∫ y in (fun v => p + back B (M.mulVec v)) '' simplex, g y) =
      M.det * (∫ v in simplex, g (p + back B (M.mulVec v))) := by
  have hm : MeasurePreserving (back B) volume volume :=
    B.repr.symm.measurePreserving.comp (PiLp.volume_preserving_toLp (Fin 3))
  have he : MeasurableEmbedding (back B) :=
    B.repr.symm.toMeasurableEquiv.measurableEmbedding.comp
      (MeasurableEquiv.toLp 2 X).measurableEmbedding
  have eq : (fun v => p + back B (M.mulVec v)) '' simplex =
      (fun z => p + z) '' (back B '' (Matrix.toLin' M '' simplex)) := by
    rw [Set.image_image,Set.image_image]
    simp only [Matrix.toLin'_apply]
  rw [eq,(measurePreserving_add_left volume p).setIntegral_image_emb
    (MeasurableEquiv.addLeft p).measurableEmbedding,hm.setIntegral_image_emb he,linInt _ M h]
  simp only [Matrix.toLin'_apply]

private def weight (B : OrthonormalBasis (Fin 3) ℝ Space) (r s t : ℝ) : Space →L[ℝ] ℝ :=
  r⁻¹ • innerSL ℝ (B 0) + s⁻¹ • innerSL ℝ (B 1) + t⁻¹ • innerSL ℝ (B 2)

private lemma weightEq (B : OrthonormalBasis (Fin 3) ℝ Space) (r s t : ℝ) (p : Space) :
    weight B r s t p = ⟪B 0,p⟫ / r + ⟪B 1,p⟫ / s + ⟪B 2,p⟫ / t := by
  simp only [weight,add_apply,smul_apply,
    innerSL_apply_apply,smul_eq_mul,div_eq_inv_mul]

private def mat (r s t a b c : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![r-a,-a,-a; -b,s-b,-b; -c,-c,t-c]

private lemma matDet {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (a b c : ℝ) :
    (mat r s t a b c).det = r*s*t*(1-(a/r+b/s+c/t)) := by
  simp [mat,Matrix.det_fin_three]
  field_simp
  ring

private lemma matMap (r s t a b c : ℝ) (v : X) :
    (mat r s t a b c).mulVec v = ![r*v 0-a*mass v,s*v 1-b*mass v,t*v 2-c*mass v] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,mat,mass] <;> ring

private lemma tetInside (b : Body K) (B : OrthonormalBasis (Fin 3) ℝ Space)
    {r s t : ℝ} (hx : r • B 0 ∈ K) (hy : s • B 1 ∈ K) (hz : t • B 2 ∈ K)
    {p : Space} (hp : p ∈ K) :
    (fun v => p + back B ((mat r s t ⟪B 0,p⟫ ⟪B 1,p⟫ ⟪B 2,p⟫).mulVec v)) '' simplex ⊆ K := by
  rintro _ ⟨v,hv,rfl⟩
  let w : Fin 4 → ℝ := ![v 0,v 1,v 2,1-mass v]
  let P : Fin 4 → Space := ![r • B 0,s • B 1,t • B 2,p]
  have hw : ∀ i ∈ Finset.univ, 0 ≤ w i := by
    intro i _
    fin_cases i
    · exact hv.1 0
    · exact hv.1 1
    · exact hv.1 2
    · exact sub_nonneg.mpr hv.2
  have he : ∑ i, w i = 1 := by simp [Fin.sum_univ_four,w,mass]
  have hP : ∀ i ∈ Finset.univ, P i ∈ K := by
    intro i _
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact hp
  have h := b.convex.sum_mem hw he hP
  rw [Fin.sum_univ_four] at h
  have hp' : ⟪B 0,p⟫ • B 0 + ⟪B 1,p⟫ • B 1 + ⟪B 2,p⟫ • B 2 = p := by
    simpa only [Fin.sum_univ_three,OrthonormalBasis.repr_apply_apply] using B.sum_repr p
  convert h using 1
  simp [w,P,matMap,backRep]
  linear_combination (norm := module) -mass v • hp'

private lemma tetValue (B : OrthonormalBasis (Fin 3) ℝ Space)
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (p : Space) (v : X) :
    weight B r s t (back B ((mat r s t ⟪B 0,p⟫ ⟪B 1,p⟫ ⟪B 2,p⟫).mulVec v)) =
    (1-weight B r s t p)*mass v := by
  simp [weightEq,coord,matMap]
  unfold mass
  field_simp
  ring

-- Integrating height from a supporting plane gives more than the
-- volume of the tetrahedron spanned by the three tips and the origin.
private lemma volumeFrame (b : Body K) (B : OrthonormalBasis (Fin 3) ℝ Space)
    {r s t : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hx : r • B 0 ∈ K) (hy : s • B 1 ∈ K) (hz : t • B 2 ∈ K) :
    r*s*t ≤ 2 * volume.real K := by
  let f := weight B r s t
  obtain ⟨p,hp,hmin⟩ := b.compact.exists_isMinOn
    ⟨_, interior_subset b.inside⟩ f.continuous.continuousOn
  let l := -f p
  have hl : 0 ≤ l := neg_nonneg.mpr (le_trans (hmin (a := 0)
    (interior_subset b.inside)) (map_zero f).le)
  let g : Space → ℝ := fun x => f x + l
  let M := mat r s t ⟪B 0,p⟫ ⟪B 1,p⟫ ⟪B 2,p⟫
  have hd : M.det = r*s*t*(1+l) := by
    unfold M l f
    rw [matDet hr hs ht,weightEq,sub_eq_add_neg]
  have hpos : 0 < M.det := by rw [hd]; positivity
  have sub : (fun v => p + back B (M.mulVec v)) '' simplex ⊆ K :=
    tetInside b B hx hy hz hp
  have hf : IntegrableOn f K volume :=
    ContinuousOn.integrableOn_compact b.compact f.continuous.continuousOn
  have hc : IntegrableOn (fun _ => l) K volume :=
    ContinuousOn.integrableOn_compact b.compact continuous_const.continuousOn
  have hh : 0 ≤ᵐ[volume.restrict K] g := by
    filter_upwards [ae_restrict_mem b.compact.measurableSet] with x hx'
    exact sub_nonneg.mpr (show f p ≤ f x from hmin hx')
  have hi : IntegrableOn g K volume := hf.add hc
  have ine := setIntegral_mono_set (s := (fun v => p + back B (M.mulVec v)) '' simplex)
    hi hh (Filter.Eventually.of_forall sub)
  have eg : (∫ y in K, g y) = volume.real K*l := by
    unfold g
    rw [integral_add hf hc, firstMoment b, setIntegral_const,zero_add,smul_eq_mul]
  have es : (fun v => g (p + back B (M.mulVec v))) = (fun v => (1+l)*mass v) := by
    ext v
    unfold g l f M
    rw [map_add, tetValue B hr hs ht]
    ring
  rw [eg,transfer g B p M hpos,es,integral_const_mul,hd] at ine
  have hmul := mul_le_mul_of_nonneg_left moment
    (show 0 ≤ r*s*t*(1+l)*(1+l) by positivity)
  have h1 : r*s*t*(1+l)^2 ≤ 8*volume.real K*l := by linarith only [hmul,ine]
  have h2 := mul_nonneg (show 0 ≤ r*s*t by positivity) (sq_nonneg (1-l))
  have hl' : 0 < l := lt_of_le_of_ne hl fun h => by
    rw [← h] at h1
    nlinarith only [h1,show 0 < r*s*t by positivity]
  apply le_of_mul_le_mul_left _ hl'
  linarith only [h1,h2]
end OMA.S_mo_56379

open OMA.S_mo_56379

theorem OMA.solution : type_of% @OMA.S_mo_56379.main := by
  intro K b
  obtain ⟨B,R,S,T,hR,sub,hS,hT,hx,hy,hz⟩ := spikes b
  have hs : 0 < S := by linarith
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have vol := volumeFrame b B hR hs ht hx hy hz
  have est : R*(R/3)*(R/(3*Real.sqrt 10)) ≤ 2*volume.real K :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hS hR.le) hT (by positivity)
      (by positivity)).trans vol
  have aux : R^3 ≤ 18*Real.sqrt 10*volume.real K := by
    have hh : 0 < Real.sqrt 10 := by positivity
    field_simp at est
    linarith only [est]
  have bd (p : Space) (r : ℝ) (hr : 0 ≤ r) (hle : r ≤ R) :
      volume.real (closedBall p r) ≤ 24*Real.pi*Real.sqrt 10*volume.real K := by
    rw [measureReal_def,EuclideanSpace.volume_closedBall_fin_three,ENNReal.toReal_mul,
      ENNReal.toReal_pow,ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (by positivity)]
    have cub := (pow_le_pow_left₀ hr hle 3).trans aux
    linarith only [mul_le_mul_of_nonneg_right cub Real.pi_pos.le]
  refine ⟨⟨B,R,S,T,hR,sub,hS,hT,hx,hy,hz,bd 0 R hR.le le_rfl⟩,?_⟩
  intro c r hK hr
  exact bd c r (dist_nonneg.trans (mem_closedBall.mp (hK (interior_subset b.inside))))
    (hr 0 R sub)
