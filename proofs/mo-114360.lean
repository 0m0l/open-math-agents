import OMAStatements.S_mo_114360
namespace OMA.KernelDecay
open OMA.S_mo_114360 Set Finset MeasureTheory
open scoped InnerProductSpace NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def test (u : H) := (innerSL ℂ u).restrictScalars ℝ

private theorem width {ι : Type*} [Fintype ι] {m : ℕ} {F : ℝ → H} (hf : ContinuousOn F dom)
    (v : ι → H) (hm : Fintype.card ι ≤ m) {e : ℝ} (he : 0≤e)
    (h : ∀ u : H, ‖u‖≤1 → (∀ i, test u (v i)=0) → ∀ x ∈ dom, ‖test u (F x)‖≤e) :
    singular F m ≤ 2*e := by
  classical
  unfold singular
  refine csInf_le ?_ ?_
  · exact ⟨0,fun _ hx => hx.1⟩
  refine ⟨by positivity,univ.image v,(card_image_le.trans (by simpa using hm)),?_⟩
  intro u hu ho
  have hh := h u hu (fun i => ho _ (mem_image_of_mem _ (mem_univ i)))
  have cc : ContinuousOn (fun x => ‖test u (F x)‖^2) dom :=
    (((test u).continuous.comp_continuousOn hf).norm.pow 2)
  calc
    _ ≤ ∫ _ in dom, e^2 := by
      apply setIntegral_mono_on (cc.integrableOn_compact isCompact_Icc)
        (by simp [dom,integrableOn_const]) measurableSet_Icc
      intro x hx
      exact pow_le_pow_left₀ (norm_nonneg _) (hh x hx) 2
    _ = 2*e^2 := by norm_num [dom,Real.volume_real_Icc_of_le]
    _ ≤ (2*e)^2 := by nlinarith [sq_nonneg e]

private noncomputable def node (J j : ℕ) : ℝ := -1 + (j:ℝ)*(2/J)
private theorem geometry {J : ℕ} (hJ : 0<J) (i : Fin J) :
    node J i.val < node J (i.val+1) ∧ Icc (node J i.val) (node J (i.val+1)) ⊆ dom ∧
      node J (i.val+1)-node J i.val = 2/J := by
  have hp : 0<(2/(J:ℝ)) := by positivity
  have eq : (J:ℝ)*(2/J)=2 := by field_simp
  have hi : ((i.val:ℝ)+1)≤J := by exact_mod_cast i.isLt
  simp only [node,Nat.cast_add,Nat.cast_one]
  refine ⟨by nlinarith,Set.Icc_subset_Icc ?_ ?_,by ring⟩
  · nlinarith [mul_nonneg (by positivity : 0≤(i.val:ℝ)) hp.le]
  · nlinarith [mul_le_mul_of_nonneg_right hi hp.le]

private theorem cover {J : ℕ} (hJ : 0<J) {x : ℝ} (hx : x ∈ dom) :
    ∃ i : Fin J, x ∈ Icc (node J i.val) (node J (i.val+1)) := by
  have lo : node J 0 ≤ x := by simpa [node] using hx.1
  have hi : x≤node J J := by
    have e : (J:ℝ)*(2/J)=2 := by field_simp
    rw [node,e]; linarith [hx.2]
  have aux (k : ℕ) (hk : x≤node J (k+1)) : ∃ j≤k, node J j≤x ∧ x≤node J (j+1) := by
    induction k with
    | zero => exact ⟨0,le_rfl,lo,hk⟩
    | succ k ih =>
      by_cases h : x≤node J (k+1)
      · obtain ⟨j,hj,l,r⟩ := ih h
        exact ⟨j,by omega,l,r⟩
      · exact ⟨k+1,le_rfl,by linarith,hk⟩
  obtain ⟨j,hj,l,r⟩ := aux (J-1) (by rwa [Nat.sub_add_cancel hJ])
  exact ⟨⟨j,by omega⟩,l,r⟩

private theorem deriv_test {n j : ℕ} {F : ℝ → H} (hf : ContDiffOn ℝ n F dom) (hj : j≤n)
    (u : H) {s : Set ℝ} (hs : UniqueDiffOn ℝ s) (sub : s⊆dom) {x : ℝ} (hx : x∈s) :
    iteratedDerivWithin j (test u ∘ F) s x = test u (iteratedDerivWithin j F dom x) := by
  have hd : UniqueDiffOn ℝ dom := uniqueDiffOn_Icc (by norm_num)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,iteratedDerivWithin_eq_iteratedFDerivWithin,
    (test u).iteratedFDerivWithin_comp_left ((hf.mono sub) x hx) hs hx (by exact_mod_cast hj),
    iteratedFDerivWithin_subset sub hs hd (hf.of_le (by exact_mod_cast hj)) hx]
  rfl

private theorem test_le {u v : H} (hu : ‖u‖≤1) : ‖test u v‖ ≤ ‖v‖ := by
  exact (norm_inner_le_norm u v).trans (by simpa using mul_le_mul_of_nonneg_right hu (norm_nonneg v))

private theorem mesh {k J m : ℕ} (hJ : 0<J) {F : ℝ → H} (hf : ContDiffOn ℝ (k+1 : ℕ) F dom)
    (s : ℕ) (hk : k+1 ≤ s) (hm : J*s≤ m) {M : ℝ} (hM : 0≤M)
    (bound : ∀ (i : Fin J) (u : H), ‖u‖≤1 →
      (∀ j : Fin s, test u (iteratedDerivWithin j.val F dom (node J i.val))=0) →
      ∀ y ∈ Icc (node J i.val) (node J (i.val+1)), ‖test u (iteratedDerivWithin (k+1) F dom y)‖≤M) :
    singular F m ≤ 2*(M*(2/(J:ℝ))^(k+1)) := by
  let v (p : Fin J × Fin s) := iteratedDerivWithin p.2.val F dom (node J p.1.val)
  apply width hf.continuousOn v (by simpa using hm) (by positivity)
  intro u hu hv x hx
  obtain ⟨i,hi⟩ := cover hJ hx
  let a := node J i.val
  let b := node J (i.val+1)
  have geo := geometry hJ i
  have hab : a<b := geo.1
  have sub : Icc a b ⊆ dom := geo.2.1
  have hzero (j : Fin s) : test u (iteratedDerivWithin j.val F dom a)=0 := hv (i,j)
  have hd (j : ℕ) (hj : j≤k+1) {y : ℝ} (hy : y∈Icc a b) :=
    deriv_test hf hj u (uniqueDiffOn_Icc hab) sub hy
  have hz : taylorWithinEval (test u ∘ F) k (Icc a b) a x = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have h' := mem_range.mp hj
    rw [hd j (by omega) (left_mem_Icc.mpr hab.le),hzero ⟨j,by omega⟩,smul_zero]
  have ht := taylor_mean_remainder_bound hab.le ((hf.continuousLinearMap_comp (test u)).mono sub) hi
    (n := k) (C := M) (fun y hy => by rw [hd _ le_rfl hy]; exact bound i u hu hzero y hy)
  rw [hz,sub_zero] at ht
  apply ht.trans
  apply le_trans (div_le_self (by have := hi.1; positivity) (by exact_mod_cast Nat.factorial_pos k))
  apply mul_le_mul_of_nonneg_left _ hM
  apply pow_le_pow_left₀ (by have := hi.1; linarith)
  have e : b-a=2/J := geo.2.2
  have := hi.2
  linarith
end OMA.KernelDecay
namespace OMA.KernelDecay
open OMA.S_mo_114360 Set Finset MeasureTheory
open scoped InnerProductSpace NNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem alg (F : ℝ → H) (k : ℕ) (hf : ContDiffOn ℝ k F dom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J m : ℕ, 0<J → J*k ≤ m → singular F m ≤ C*(2/(J:ℝ))^k := by
  have hd : UniqueDiffOn ℝ dom := uniqueDiffOn_Icc (by norm_num)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn_iteratedDerivWithin (m := k) le_rfl hd)
  have hpos : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num [dom]))
  refine ⟨2*M,by positivity,?_⟩
  intro J m hJ hm
  cases k with
  | zero =>
    simp only [pow_zero,mul_one]
    apply width hf.continuousOn (fun i : Fin 0 => (0:H)) (by simp) hpos
    intro u hu _ x hx
    exact (test_le hu).trans (by simpa using hM x hx)
  | succ k =>
    rw [mul_assoc]
    exact mesh hJ hf (k+1) le_rfl hm hpos (fun i u hu _ y hy =>
      (test_le hu).trans (hM y ((geometry hJ i).2.1 hy)))

private theorem lip (F : ℝ → H) (k : ℕ) (hf : ContDiffOn ℝ k F dom) (L : NNReal)
    (hL : LipschitzOnWith L (iteratedDerivWithin k F dom) dom) (J m : ℕ) (hJ : 0<J) (hm : J*(k+1) ≤ m) :
    singular F m ≤ 2*(L:ℝ)*(2/(J:ℝ))^(k+1) := by
  have localBound (i : Fin J) {u : H} (hu : ‖u‖≤1)
      (hz : test u (iteratedDerivWithin k F dom (node J i.val))=0)
      (y : ℝ) (hy : y∈Icc (node J i.val) (node J (i.val+1))) :
      ‖test u (iteratedDerivWithin k F dom y)‖ ≤ L*(2/(J:ℝ)) := by
    have geo := geometry hJ i
    have hy' := hL.dist_le_mul y (geo.2.1 hy) (node J i.val) (geo.2.1 (left_mem_Icc.mpr geo.1.le))
    rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hy.1)] at hy'
    have et : test u (iteratedDerivWithin k F dom y) =
        test u (iteratedDerivWithin k F dom y-iteratedDerivWithin k F dom (node J i.val)) := by rw [map_sub,hz,sub_zero]
    rw [et]
    apply (test_le hu).trans (hy'.trans ?_)
    apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
    linarith [geo.2.2,hy.2]
  cases k with
  | zero =>
    simp only [zero_add,pow_one] at hm ⊢
    rw [mul_assoc]
    apply width hf.continuousOn (fun i : Fin J => F (node J i.val)) (by simpa using hm) (by positivity)
    intro u hu hv x hx
    obtain ⟨i,hi⟩ := cover hJ hx
    simpa using localBound i hu (by simpa using hv i) x hi
  | succ k =>
    calc
      _ ≤ 2*((L*(2/(J:ℝ)))*(2/(J:ℝ))^(k+1)) := by
        apply mesh hJ hf (k+1+1) (by omega) hm (by positivity)
        intro i u hu hv y hy
        exact localBound i hu (hv ⟨k+1,by omega⟩) y hy
      _ = _ := by ring

private theorem analyt (F : ℝ → H) (hf : AnalyticOnNhd ℝ F dom) :
    ∃ d : ℕ, 0<d ∧ ∃ C q : ℝ, 0<C ∧ 0<q ∧ q<1 ∧
      ∀ k m : ℕ, d*k ≤ m → singular F m ≤ C*q^k := by
  classical
  have localSeries (x : dom) : ∃ p : FormalMultilinearSeries ℝ ℝ H,
      ∃ r : ℝ≥0, 0<r ∧ ∃ q ∈ Ioo (0:ℝ) 1, ∃ C > 0, ∀ y ∈ Metric.ball (x:ℝ) r, ∀ k,
      ‖F y - p.partialSum k (y-x)‖ ≤ C*q^k := by
    obtain ⟨p,R,hp⟩ := hf x x.property
    obtain ⟨r,hr0,hr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    obtain ⟨q,hq,C,hC,hh⟩ := hp.uniform_geometric_approx hr
    refine ⟨p,r,by exact_mod_cast hr0,q,hq,C,hC,?_⟩
    intro y hy k
    simpa using hh (y-x) (by simpa [Metric.mem_ball,Real.dist_eq] using hy) k
  choose p r hr q hq C hC hbest using localSeries
  obtain ⟨s,hcover⟩ := isCompact_Icc.elim_finite_subcover (fun z : dom => Metric.ball (z:ℝ) (r z))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,Metric.mem_ball_self (by exact_mod_cast hr ⟨x,hx⟩)⟩)
  obtain ⟨z,hz,_⟩ := mem_iUnion₂.mp (hcover (show (0:ℝ) ∈ dom by norm_num [dom]))
  have hne : s.Nonempty := ⟨z,hz⟩
  obtain ⟨Q,hQ,hmq⟩ := s.exists_max_image q hne
  obtain ⟨A,hA,hmC⟩ := s.exists_max_image C hne
  refine ⟨s.card,Finset.card_pos.mpr hne,2*C A,q Q,by have := hC A; positivity,(hq Q).1,(hq Q).2,?_⟩
  intro k m hm
  let v (i : s × Fin k) := p i.1.val i.2.val (fun _ => (1:ℝ))
  rw [mul_assoc]
  apply width hf.continuousOn v (by simpa using hm) (by have := hC A; have := (hq Q).1; positivity)
  intro u hu hz x hx
  obtain ⟨z,hz',hball⟩ := mem_iUnion₂.mp (hcover hx)
  have annihil : test u ((p z).partialSum k (x-z)) = 0 := by
    rw [FormalMultilinearSeries.partialSum,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have ee : p z j (fun _ => x-z) = (x-z)^j • p z j (fun _ => (1:ℝ)) := by
      simpa using (p z j).map_smul_univ (fun _ => x-(z:ℝ)) (fun _ => (1:ℝ))
    rw [ee,map_smul,hz (⟨z,hz'⟩,⟨j,mem_range.mp hj⟩),smul_zero]
  have et : test u (F x) = test u (F x-(p z).partialSum k (x-z)) := by rw [map_sub,annihil,sub_zero]
  rw [et]
  apply (test_le hu).trans ((hbest z x hball k).trans ?_)
  exact mul_le_mul (hmC _ hz') (pow_le_pow_left₀ (hq z).1.le (hmq _ hz') _) (pow_nonneg (hq z).1.le _) (hC A).le
end OMA.KernelDecay


namespace OMA.KernelDecay
open OMA.S_mo_114360 Set Finset MeasureTheory
open scoped InnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem transfer (F : ℝ → H) (U : ℕ → H) (σ : ℕ → ℝ) (hF : ContinuousOn F dom)
    (hU : Orthonormal ℂ U) (hs : Antitone σ) (pos : ∀ j, 0 ≤ σ j)
    (energy : ∀ (d : ℕ) (c : Fin d → ℂ),
      (∫ x in dom, ‖inner ℂ (∑ i, c i • U i.val) (F x)‖^2) = ∑ i, (σ i.val)^2 * ‖c i‖^2)
    (m : ℕ) : σ m ≤ singular F m := by
  classical
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  have hnp : 0≤M := (norm_nonneg _).trans (hM 0 (by norm_num [dom]))
  unfold singular
  refine le_csInf ?_ ?_
  · refine ⟨2*M,by positivity,∅,by simp,?_⟩
    intro u hu _
    calc
      _ ≤ ∫ _ in dom, M^2 := by
        apply setIntegral_mono_on (((((test u).continuous.comp_continuousOn hF).norm).pow 2).integrableOn_compact isCompact_Icc)
          (by simp [dom]) measurableSet_Icc
        exact fun x hx => pow_le_pow_left₀ (norm_nonneg _) ((test_le hu).trans (hM x hx)) _
      _ ≤ _ := by norm_num [dom]; nlinarith [sq_nonneg M]
  rintro e ⟨he,s,hm,h⟩
  let V (i : Fin (m+1)) := U i.val
  have hV : Orthonormal ℂ V := hU.comp Fin.val Fin.val_injective
  let T := Fintype.linearCombination ℂ V
  let A : (Fin (m+1) → ℂ) →ₗ[ℂ] (s → ℂ) :=
    LinearMap.pi (fun z => ((innerSL ℂ z.val).toLinearMap).comp T)
  have hker : LinearMap.ker A ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using Nat.lt_succ_of_le hm)
  obtain ⟨c,hc,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hTc : T c ≠ 0 := by
    intro hz
    apply hn
    funext i
    have hh := hV.inner_right_fintype c i
    change inner ℂ (V i) (T c) = c i at hh
    simpa [hz] using hh.symm
  let α : ℂ := (‖T c‖⁻¹ : ℝ)
  let b := α • c
  have unit : ‖T b‖=1 := by simp [b,α,norm_smul,abs_of_nonneg,norm_ne_zero_iff.mpr hTc]
  have ortho (z : H) (hz : z∈s) : inner ℂ (T b) z = 0 := by
    have ha : A c = 0 := hc
    have eq := congrFun ha (⟨z,hz⟩ : s)
    change inner ℂ z (T c)=0 at eq
    rw [inner_eq_zero_symm] at eq
    simp [b,inner_smul_left,eq]
  have out := h (T b) unit.le ortho
  change (∫ x in dom, ‖inner ℂ (∑ i, b i • U i.val) (F x)‖^2) ≤ e^2 at out
  rw [energy] at out
  have py := congrArg Complex.re (hV.inner_sum b b Finset.univ)
  have total : (∑ i, ‖b i‖^2)=1 := by
    change (inner ℂ (T b) (T b)).re = _ at py
    rw [show (inner ℂ (T b) (T b)).re = ‖T b‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm,unit] at py
    simpa [Complex.re_sum,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply] using py.symm
  have le : σ m ^ 2 * (∑ i, ‖b i‖^2) ≤ ∑ i, σ i.val ^ 2 * ‖b i‖^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (pos m) (hs (by omega)) _) (sq_nonneg _)
  rw [total,mul_one] at le
  nlinarith [le.trans out]
end OMA.KernelDecay
open OMA.S_mo_114360 OMA.KernelDecay
theorem OMA.solution : type_of% @OMA.S_mo_114360.main := by
  intro H _ _ _ F
  exact ⟨analyt F,alg F,lip F,transfer F⟩
