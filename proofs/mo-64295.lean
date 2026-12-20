import OMAStatements.S_mo_64295
open OMA.S_mo_64295 Set Filter Topology
noncomputable section
namespace OMA_Helpers
lemma implicit_aux (f : ℂ × ℂ → ℂ) (a b d : ℂ)
    (an : AnalyticAt ℂ f (a,b)) (hd : HasDerivAt (fun z => f (a,z)) d b) (dn : d ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ v in 𝓝 (a,b), f v = f (a,b) → g v.1 = v.2 := by
  have cd : ContDiffAt ℂ ⊤ f (a,b) := an.contDiffAt
  have inv : ((fderiv ℂ f (a,b)).comp (ContinuousLinearMap.inr ℂ ℂ ℂ)).IsInvertible := by
    have e := (an.differentiableAt.hasFDerivAt.comp b
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) a b)).unique hd.hasFDerivAt
    rw [e]
    let L : ℂ ≃L[ℂ] ℂ :=
      { toFun := fun z => z * d
        invFun := fun z => z / d
        left_inv := fun z => mul_div_cancel_right₀ z dn
        right_inv := fun z => div_mul_cancel₀ z dn
        map_add' := fun x y => add_mul x y d
        map_smul' := fun x y => mul_assoc x y d
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact ⟨L,by ext; simp [L]⟩
  have nz : (⊤ : WithTop ℕ∞) ≠ 0 := by simp
  have df := cd.hasStrictFDerivAt nz
  let φ := df.implicitFunctionDataOfProdDomain inv
  refine ⟨df.implicitFunctionOfProdDomain inv, ?_, ?_⟩
  · have hh : ContDiffAt ℂ ⊤ (Function.uncurry φ.implicitFunction) (f (a,b),a) :=
      ImplicitFunctionData.contDiffAt_implicitFunction (φ := φ) cd contDiffAt_fst nz
    exact (hh.comp a (contDiffAt_const (c := f (a,b)) |>.prodMk contDiffAt_id)).snd.analyticAt
  · filter_upwards [df.eventually_apply_eq_iff_implicitFunctionOfProdDomain inv] with v hv
    exact hv.mp

open MvPolynomial
variable {n s : ℕ}

def MC (I : Ideal (Poly n)) : Prop :=
  (zeroLocus ℂ I).Infinite ∧ ∀ J : Ideal (Poly n), I < J → (zeroLocus ℂ J).Finite

lemma minimal_exists (I : Ideal (Poly n)) (h : (zeroLocus ℂ I).Infinite) :
    ∃ J ≥ I, MC J := by
  let U := {J : Ideal (Poly n) | I ≤ J ∧ (zeroLocus ℂ J).Infinite}
  have wf : WellFounded (fun x y : Ideal (Poly n) => x > y) := IsNoetherian.wf inferInstance
  obtain ⟨J,⟨ij,hj⟩,m⟩ := wf.has_min U ⟨I,le_rfl,h⟩
  refine ⟨J,ij,hj,fun K hk => ?_⟩
  by_contra hf
  exact m K ⟨ij.trans hk.le,hf⟩ hk

lemma cut {I : Ideal (Poly n)} (h : MC I) {p : Poly n} (hp : p ∉ I) :
    {x ∈ zeroLocus ℂ I | aeval x p = 0}.Finite := by
  let J := I ⊔ Ideal.span {p}
  have ij : I < J := lt_of_le_of_ne le_sup_left (fun e => hp (e.symm ▸
    (show p ∈ J from Ideal.mem_sup_right (Ideal.subset_span (by simp)))))
  apply (h.2 J ij).subset
  rintro x ⟨hx,hp'⟩
  have he : J ≤ RingHom.ker (aeval x : Poly n →ₐ[ℂ] ℂ).toRingHom :=
    sup_le (fun q hq => mem_zeroLocus_iff.mp hx q hq)
      (Ideal.span_le.mpr (singleton_subset_iff.mpr hp'))
  exact mem_zeroLocus_iff.mpr fun q hq => he hq

lemma prime {I : Ideal (Poly n)} (h : MC I) : I.IsPrime := by
  refine ⟨?_,?_⟩
  · obtain ⟨x,hx⟩ := h.1.nonempty
    exact fun e => one_ne_zero ((map_one (aeval x : Poly n →ₐ[ℂ] ℂ)).symm.trans
      (mem_zeroLocus_iff.mp hx 1 (by simp [e])))
  · intro p q hpq
    by_contra! hn
    apply h.1
    apply ((cut h hn.1).union (cut h hn.2)).subset
    intro x hx
    have e := mem_zeroLocus_iff.mp hx _ hpq
    rw [map_mul,mul_eq_zero] at e
    exact e.imp (fun a => ⟨hx,a⟩) (fun b => ⟨hx,b⟩)

lemma onto {I : Ideal (Poly n)} [I.IsPrime]
    (g : Poly s →ₐ[ℂ] (Poly n ⧸ I)) (gi : Function.Injective g) (ht : g.IsIntegral)
    (p : Fin s → Poly n) (hp : ∀ i, Ideal.Quotient.mkₐ ℂ I (p i) = g (X i))
    (y : E s) : ∃ x ∈ zeroLocus ℂ I, ∀ i, aeval x (p i) = y i := by
  let := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (Poly s) (Poly n ⧸ I) := ⟨ht⟩
  let P := RingHom.ker (aeval y : Poly s →ₐ[ℂ] ℂ).toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have ker : RingHom.ker (algebraMap (Poly s) (Poly n ⧸ I)) ≤ P := by
    intro q hq
    have e : g q = 0 := hq
    rw [gi (e.trans (map_zero g).symm)]
    exact P.zero_mem
  obtain ⟨Q,hQ,eQ⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P ker
  let J := Ideal.comap (Ideal.Quotient.mk I) Q
  have hj : J.IsPrime := hQ.comap _
  have ex : (zeroLocus ℂ J).Nonempty := by
    by_contra! h
    have e := vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J
    rw [h,vanishingIdeal_empty,hj.radical] at e
    exact hj.ne_top e.symm
  obtain ⟨x,hx⟩ := ex
  have sub : I ≤ J := fun q hq => show Ideal.Quotient.mk I q ∈ Q by
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
    exact Q.zero_mem
  refine ⟨x,zeroLocus_anti_mono sub hx,fun i => ?_⟩
  have mem : X i - C (y i) ∈ P := by
    change aeval y (X i - C (y i) : Poly s) = 0
    simp
  rw [← eQ] at mem
  change g (X i - C (y i)) ∈ Q at mem
  have e : p i - C (y i) ∈ J := by
    change Ideal.Quotient.mkₐ ℂ I (p i - C (y i)) ∈ Q
    rw [map_sub,hp]
    rw [map_sub] at mem
    simpa only [← algebraMap_eq, AlgHom.commutes] using mem
  have v := mem_zeroLocus_iff.mp hx _ e
  simpa [sub_eq_zero] using v

lemma small {I : Ideal (Poly n)} (h : MC I)
    (p : Fin s → Poly n)
    (sur : ∀ y : E s, ∃ x ∈ zeroLocus ℂ I, ∀ i, aeval x (p i) = y i) :
    Subsingleton (Fin s) := by
  constructor
  intro i j
  by_contra hn
  have pi : p i ∉ I := by
    obtain ⟨x,hx,e⟩ := sur (fun _ => 1)
    exact fun hi => one_ne_zero ((e i).symm.trans (mem_zeroLocus_iff.mp hx _ hi))
  apply Set.infinite_univ (α := ℂ)
  apply ((cut h pi).image (fun x => aeval x (p j))).subset
  intro z _
  obtain ⟨x,hx,e⟩ := sur (fun k => if k = i then 0 else z)
  exact ⟨x, ⟨hx,by simpa using e i⟩,by simpa [Ne.symm hn] using e j⟩

lemma dnonzero {B : Type} [CommRing B] [Nontrivial B] [Algebra (Poly s) B]
    {x : B} (hx : IsIntegral (Poly s) x) :
    Polynomial.aeval x (Polynomial.derivative (minpoly (Poly s) x)) ≠ 0 := by
  let P := minpoly (Poly s) x
  have pos : 0 < P.natDegree := minpoly.natDegree_pos hx
  let c : Poly s := C (P.natDegree : ℂ)⁻¹
  have mon : (Polynomial.derivative P * Polynomial.C c).Monic := by
    rw [Polynomial.Monic,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,
      Polynomial.leadingCoeff_derivative,show P.leadingCoeff = 1 from minpoly.monic hx,one_mul]
    unfold c
    rw [show (P.natDegree : Poly s) = C (P.natDegree : ℂ) by simp,← map_mul,
      mul_inv_cancel₀ (by exact_mod_cast pos.ne'),map_one]
  intro e
  have h := minpoly.min (Poly s) x mon (by rw [map_mul,e,zero_mul])
  exact (not_lt_of_ge h) (Polynomial.degree_lt_degree
    ((Polynomial.natDegree_mul_C_le _ _).trans_lt (by rw [Polynomial.natDegree_derivative]; exact Nat.sub_lt pos Nat.one_pos)))

def ev (I : Ideal (Poly n)) (x : zeroLocus ℂ I) : (Poly n ⧸ I) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ I (aeval x.val) (fun p hp => mem_zeroLocus_iff.mp x.property p hp)

lemma finite_bad {I : Ideal (Poly n)} (h : MC I) {b : Poly n ⧸ I} (hb : b ≠ 0) :
    {x : zeroLocus ℂ I | ev I x b = 0}.Finite := by
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I b
  have hp : p ∉ I := fun e => hb (Ideal.Quotient.eq_zero_iff_mem.mpr e)
  exact ((cut h hp).preimage (f := Subtype.val) Subtype.val_injective.injOn).subset
    (fun x hx => ⟨x.property,hx⟩)

def spec (P : Polynomial (Poly s)) (z : ℂ) : Polynomial ℂ :=
  P.map (aeval (fun _ => z) : Poly s →ₐ[ℂ] ℂ).toRingHom

lemma spec_an (P : Polynomial (Poly s)) (v : ℂ × ℂ) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => (spec P w.1).eval w.2) v := by
  simp only [spec,Polynomial.eval_map,Polynomial.eval₂_eq_sum_range,AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom]
  apply Finset.analyticAt_fun_sum
  intro i _
  exact (AnalyticAt.aeval_mvPolynomial (fun _ => analyticAt_fst) _).mul (analyticAt_snd.pow _)

lemma root_bd (P : Polynomial (Poly s)) (hm : P.Monic) (R : ℝ) :
    ∃ B : ℝ, ∀ z : ℂ, ‖z‖ ≤ R → ∀ w : ℂ, (spec P z).eval w = 0 → ‖w‖ ≤ B := by
  have ct (i : ℕ) : Continuous (fun z : ℂ => ‖aeval (fun _ => z) (P.coeff i)‖₊) := by
    apply Continuous.nnnorm
    exact continuous_iff_continuousAt.mpr fun z =>
      (AnalyticAt.aeval_mvPolynomial (𝕜 := ℂ) (f := fun z : ℂ => fun _ : Fin s => z) (fun _ => analyticAt_id) (P.coeff i)).continuousAt
  have ct' : Continuous (fun z : ℂ => (spec P z).cauchyBound) := by
    simp only [spec, Polynomial.cauchyBound,hm.natDegree_map,(hm.map _).leadingCoeff,
      Polynomial.coeff_map,nnnorm_one,div_one,AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom]
    exact (Continuous.finset_sup_apply (f := fun i z => ‖aeval (fun _ => z) (P.coeff i)‖₊) fun i _ => ct i).add continuous_const
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    ((NNReal.continuous_coe.comp ct').continuousOn)
  refine ⟨B,fun z hz w hw => ?_⟩
  have e : (spec P z).Monic := hm.map _
  have lt : ‖w‖₊ < (spec P z).cauchyBound := Polynomial.IsRoot.norm_lt_cauchyBound e.ne_zero hw
  exact le_trans (show ‖w‖ ≤ ((spec P z).cauchyBound : ℝ) from lt.le)
    ((le_abs_self _).trans (hB z (by simpa [Metric.mem_closedBall] using hz)))

lemma equations {I : Ideal (Poly n)} (h : MC I) :
    ∃ (s : ℕ) (p : Poly n) (P : Fin n → Polynomial (Poly s)),
      (∀ i, (P i).Monic) ∧
      (∀ x : zeroLocus ℂ I, ∀ i, (spec (P i) (aeval x.val p)).eval (x.val i) = 0) ∧
      (∀ i, {x : zeroLocus ℂ I | (spec (P i) (aeval x.val p)).derivative.eval (x.val i) = 0}.Finite) ∧
      ((∀ x : zeroLocus ℂ I, aeval x.val p = 0) ∨
        ∀ z : ℂ, ∃ x : zeroLocus ℂ I, aeval x.val p = z) := by
  classical
  have := prime h
  obtain ⟨s,g,gi,ht⟩ := exists_integral_inj_algHom_of_fg ℂ (Poly n ⧸ I)
  choose q hq using fun i : Fin s => Ideal.Quotient.mkₐ_surjective ℂ I (g (X i))
  have hs := onto g gi ht q hq
  have sub := small h q hs
  obtain ⟨p,hp,sp⟩ : ∃ p : Poly n, (∀ i, q i = p) ∧
      ((∀ x : zeroLocus ℂ I, aeval x.val p = 0) ∨
       ∀ z : ℂ, ∃ x : zeroLocus ℂ I, aeval x.val p = z) := by
    cases isEmpty_or_nonempty (Fin s) with
    | inl he => exact ⟨0,fun i => isEmptyElim i,Or.inl fun x => map_zero _⟩
    | inr he =>
      obtain ⟨i⟩ := he
      refine ⟨q i,fun j => congrArg q (sub.elim _ _),Or.inr fun z => ?_⟩
      obtain ⟨x,hx,e⟩ := hs (fun _ => z)
      exact ⟨⟨x,hx⟩,e i⟩
  let := g.toRingHom.toAlgebra
  let u := fun i : Fin n => Ideal.Quotient.mkₐ ℂ I (X i)
  have hu (i) : IsIntegral (Poly s) (u i) := ht _
  have eq (x : zeroLocus ℂ I) (i : Fin n) (P : Polynomial (Poly s)) :
      ev I x (Polynomial.aeval (u i) P) = (spec P (aeval x.val p)).eval (x.val i) := by
    have e : (ev I x).comp g = aeval (fun _ => aeval x.val p) := by
      ext j
      rw [AlgHom.comp_apply,← hq,hp,aeval_X]
      rfl
    have ex : ev I x (u i) = x.val i := aeval_X _ _
    rw [Polynomial.aeval_def,← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, spec,
      Polynomial.eval_map]
    change Polynomial.eval₂ ((ev I x).comp g).toRingHom (ev I x (u i)) P = _
    rw [e,ex]
  refine ⟨s,p,fun i => minpoly (Poly s) (u i),fun i => minpoly.monic (hu i),
    fun x i => ?_,fun i => ?_,sp⟩
  · rw [← eq, minpoly.aeval,map_zero]
  · apply (finite_bad h (dnonzero (hu i))).subset
    intro x hx
    rw [mem_ofPred_eq,eq]
    simpa [spec,Polynomial.derivative_map] using hx

def Arc (K : Set (E n)) (t : E n → ℂ) (x : E n) : Prop :=
  ∃ g : ℂ → E n, AnalyticAt ℂ g (t x) ∧ g (t x) = x ∧
    ∀ᶠ z in 𝓝 (t x), g z ∈ K ∧ t (g z) = z

lemma polyAn (p : Poly n) (x : E n) : AnalyticAt ℂ (fun y => aeval y p) x :=
  AnalyticAt.aeval_mvPolynomial (f := id) (fun i =>
    (ContinuousLinearMap.proj i : E n →L[ℂ] ℂ).analyticAt _) p

lemma curve_arc (I : Ideal (Poly n)) (p : Poly n) (P : Fin n → Polynomial (Poly s))
    (hr : ∀ x : zeroLocus ℂ I, ∀ i, (spec (P i) (aeval x.val p)).eval (x.val i) = 0)
    (x : E n) (hx : x ∈ zeroLocus ℂ I) (ha : x ∈ derivedSet (zeroLocus ℂ I))
    (hd : ∀ i, (spec (P i) (aeval x p)).derivative.eval (x i) ≠ 0) :
    Arc (derivedSet (zeroLocus ℂ I)) (fun y => aeval y p) x := by
  let t := fun y : E n => aeval y p
  have ct : Continuous t := continuous_iff_continuousAt.mpr fun y => (polyAn p y).continuousAt
  choose f hf he using fun i => implicit_aux _ (t x) (x i) _
    (spec_an (P i) _) (Polynomial.hasDerivAt (spec (P i) (t x)) _) (hd i)
  let g : ℂ → E n := fun z i => f i z
  have ag : AnalyticAt ℂ g (t x) := AnalyticAt.pi hf
  have back : ∀ᶠ y in 𝓝 x, y ∈ zeroLocus ℂ I → g (t y) = y := by
    have H : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ zeroLocus ℂ I → f i (t y) = y i := by
      rw [eventually_all]
      intro i
      have l : Tendsto (fun y => (t y,y i)) (𝓝 x) (𝓝 (t x,x i)) :=
        (ct.prodMk (continuous_apply i)).continuousAt
      filter_upwards [l.eventually (he i)] with y hy h
      exact hy ((hr ⟨y,h⟩ i).trans (hr ⟨x,hx⟩ i).symm)
    filter_upwards [H] with y hy h
    exact funext fun i => hy i h
  have gx := back.self_of_nhds hx
  have freq : ∃ᶠ z in 𝓝[≠] (t x), g z ∈ zeroLocus ℂ I ∧ t (g z) = z := by
    intro hn
    have hn' := eventually_nhdsWithin_iff.mp hn
    have fr := accPt_iff_frequently_nhdsNE.mp (mem_derivedSet.mp ha)
    obtain ⟨y,hy,⟨hb,hnn⟩,ny⟩ := (fr.and_eventually
      ((back.and (ct.continuousAt.eventually hn')).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (s := {x}ᶜ)))).exists
    have ne : t y ≠ t x := fun e => ny ((hb hy).symm.trans ((congrArg g e).trans gx))
    exact hnn ne (by dsimp only; rw [hb hy]; exact ⟨hy,rfl⟩)
  have tg : ∀ᶠ z in 𝓝 (t x), t (g z) = z :=
    (((polyAn p _).comp ag).frequently_eq_iff_eventually_eq analyticAt_id).mp
      (freq.mono fun _ h => h.2)
  have gs : ∀ᶠ z in 𝓝 (t x), g z ∈ zeroLocus ℂ I := by
    obtain ⟨F,hF⟩ := IsNoetherian.noetherian I
    rw [Ideal.submodule_span_eq] at hF
    rw [← hF,zeroLocus_span]
    apply F.finite_toSet.eventually_all.mpr
    intro q hq
    apply (((polyAn q _).comp ag).frequently_eq_iff_eventually_eq analyticAt_const).mp
    exact freq.mono fun z hz => mem_zeroLocus_iff.mp hz.1 _ (hF ▸ Ideal.subset_span hq)
  refine ⟨g,ag,gx,?_⟩
  filter_upwards [tg.eventually_nhds,gs.eventually_nhds,ag.eventually_analyticAt] with z ht hs az
  refine ⟨mem_derivedSet.mpr (accPt_iff_frequently_nhdsNE.mpr ?_),ht.self_of_nhds⟩
  have l : Tendsto g (𝓝[≠] z) (𝓝[≠] (g z)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨az.continuousAt.continuousWithinAt,?_⟩
    filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with w hw wn e
    exact wn (hw.symm.trans ((congrArg t e).trans ht.self_of_nhds))
  exact l.frequently (hs.filter_mono nhdsWithin_le_nhds).frequently

lemma curve {I : Ideal (Poly n)} (h : MC I) :
    ∃ (K : Set (E n)) (t : E n → ℂ) (B : Finset (E n)), K ⊆ zeroLocus ℂ I ∧
      K.Infinite ∧ Continuous t ∧ (∀ R : ℝ, IsCompact {x ∈ K | ‖t x‖ ≤ R}) ∧
      ∀ x ∈ K, x ∉ B → t x ≠ 0 ∧ Arc K t x := by
  classical
  obtain ⟨s,p,P,hm,hr,hd,hs⟩ := equations h
  let S := zeroLocus ℂ I
  let K := derivedSet S
  let t := fun y : E n => aeval y p
  have ct : Continuous t := continuous_iff_continuousAt.mpr fun y => (polyAn p y).continuousAt
  have cl : IsClosed S := by
    have e : S = ⋂ q ∈ I, {y : E n | aeval y q = 0} := by
      ext y
      simp only [S,mem_zeroLocus_iff,mem_iInter,mem_ofPred_eq]
    rw [e]
    exact isClosed_iInter fun q => isClosed_iInter fun _ =>
      isClosed_eq (continuous_iff_continuousAt.mpr fun y => (polyAn q y).continuousAt) continuous_const
  have ks : K ⊆ S := (isClosed_iff_derivedSet_subset S).mp cl
  have fz : {x ∈ S | t x = 0}.Finite := by
    have fin (i : Fin n) : {w : ℂ | (spec (P i) 0).eval w = 0}.Finite :=
      Polynomial.finite_setOfPred_isRoot ((show (spec (P i) 0).Monic from (hm i).map _).ne_zero)
    apply (Set.Finite.pi' fin).subset
    rintro x ⟨hx,ex⟩ i
    change (spec (P i) 0).eval (x i) = 0
    simpa only [ex] using (show (spec (P i) (t x)).eval (x i) = 0 from hr ⟨x,hx⟩ i)
  have unc : ¬ S.Countable := by
    rcases hs with hz|hs
    · exact (h.1 (fz.subset fun x hx => ⟨hx,hz ⟨x,hx⟩⟩)).elim
    intro hc
    have : Uncountable ℂ := Complex.ofReal_injective.uncountable
    apply Set.not_countable_univ (α := ℂ)
    apply (hc.image t).mono
    intro z _
    obtain ⟨x,hx⟩ := hs z
    exact ⟨x.val,x.property,hx⟩
  have ki : K.Infinite := by
    obtain ⟨V,D,hV,hD,e⟩ := exists_countable_union_perfect_of_isClosed cl
    have dk : D ⊆ K := fun x hx => derivedSet_mono D S (by rw [e]; exact subset_union_right)
      (mem_derivedSet.mpr (hD.acc x hx))
    intro hf
    apply unc
    rw [e]
    exact hV.union (hf.countable.mono dk)
  have bad := fz.union ((Set.finite_iUnion hd).image Subtype.val)
  refine ⟨K,t,bad.toFinset,ks,ki,ct,?_,?_⟩
  · intro R
    choose b hb using fun i => root_bd (P i) (hm i) R
    apply (isCompact_pi_infinite (fun i => isCompact_closedBall (0 : ℂ) (b i))).of_isClosed_subset
    · exact (isClosed_derivedSet S).inter (isClosed_le ct.norm continuous_const)
    · rintro x ⟨hx,ex⟩ i
      simpa [Metric.mem_closedBall] using hb i (t x) ex (x i) (hr ⟨x,ks hx⟩ i)
  · intro x hx hn
    rw [Set.Finite.mem_toFinset] at hn
    refine ⟨fun e => hn (Or.inl ⟨ks hx,e⟩),curve_arc I p P hr x (ks hx) hx ?_⟩
    exact fun i e => hn (Or.inr ⟨⟨x,ks hx⟩,mem_iUnion.mpr ⟨i,e⟩,rfl⟩)

lemma level {α : Type} [TopologicalSpace α] [T2Space α] {S : Set α} (hs : IsCompact S)
    {f : α → ℝ} (hf : ContinuousOn f S) (a : ℝ) :
    IsCompact {x ∈ S | a ≤ f x} :=
  hs.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hs.isClosed isClosed_Ici)
    (fun _ hx => hx.1)

lemma maximum (K : Set (E n)) (t F : E n → ℂ) (ct : Continuous t) (cf : ContinuousOn F K)
    (hp : ∀ R : ℝ, IsCompact {x ∈ K | ‖t x‖ ≤ R}) (M : ℝ) (bd : ∀ x ∈ K, ‖F x‖ ≤ M)
    (p : E n) (pk : p ∈ K) (pf : F p ≠ 0)
    (reg : ∀ x ∈ K, F x ≠ 0 → t x ≠ 0 ∧
      ∃ g : ℂ → E n, AnalyticAt ℂ (F ∘ g) (t x) ∧ g (t x) = x ∧
        ∀ᶠ z in 𝓝 (t x), g z ∈ K ∧ t (g z) = z) : False := by
  let a := ‖F p‖ / 2
  have pos := norm_pos_iff.mpr pf
  have ap : 0 < a := half_pos pos
  have al : a < ‖F p‖ := half_lt_self pos
  let S := {x ∈ K | a ≤ ‖F x‖}
  have ps : p ∈ S := ⟨pk,al.le⟩
  have nz (x) (hx : x ∈ S) : F x ≠ 0 := norm_pos_iff.mp (ap.trans_le hx.2)
  have nt (x) (hx : x ∈ S) : t x ≠ 0 := (reg x hx.1 (nz x hx)).1
  have cp (R : ℝ) : IsCompact {x ∈ S | ‖t x‖ ≤ R} := by
    have h := level (hp R) (cf.norm.mono fun _ hx => hx.1) a
    convert h using 1
    ext x
    simp only [S,mem_ofPred_eq,and_left_comm,and_comm]
  obtain ⟨u,hu,mu⟩ := (cp ‖t p‖).exists_isMinOn ⟨p,ps,le_rfl⟩ ct.norm.continuousOn
  have lo (x) (hx : x ∈ S) : ‖t u‖ ≤ ‖t x‖ := by
    rcases le_total ‖t x‖ ‖t p‖ with h|h
    · exact mu ⟨hx,h⟩
    exact hu.2.trans h
  have up := norm_pos_iff.mpr (nt u hu.1)
  have tp := norm_pos_iff.mpr (nt p ps)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos up tp) ((div_lt_one pos).mpr al)
  rw [div_pow,div_lt_div_iff₀ (pow_pos pos _) tp] at hk
  let H := fun x => F x ^ k / t x
  have hn (x) : ‖H x‖ = ‖F x‖ ^ k / ‖t x‖ := by simp [H]
  have hpos : 0 < ‖H p‖ := by rw [hn]; exact div_pos (pow_pos pos _) tp
  have hcont : ContinuousOn H S :=
    ((cf.mono (show S ⊆ K from fun _ hx => hx.1)).pow k).div ct.continuousOn nt
  let R := M ^ k / ‖H p‖
  have cutR (x) (hx : x ∈ S) (he : ‖H p‖ ≤ ‖H x‖) : ‖t x‖ ≤ R := by
    rw [hn x,le_div_iff₀ (norm_pos_iff.mpr (nt x hx)),mul_comm] at he
    exact (le_div_iff₀ hpos).mpr (he.trans (pow_le_pow_left₀ (norm_nonneg _) (bd x hx.1) _))
  have interior (x) (hx : x ∈ S) (he : ‖H p‖ ≤ ‖H x‖) : a < ‖F x‖ := by
    by_contra! h
    rw [hn p,hn x,div_le_div_iff₀ tp (norm_pos_iff.mpr (nt x hx))] at he
    exact hk.not_ge (by
      rw [mul_comm ‖t u‖]
      exact (mul_le_mul_of_nonneg_left (lo x hx) (pow_nonneg (norm_nonneg _) _)).trans
        (he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h _) tp.le)))
  have cc := hcont.norm.mono (show {x ∈ S | ‖t x‖ ≤ R} ⊆ S from fun _ hx => hx.1)
  have pr : p ∈ {x ∈ S | ‖t x‖ ≤ R} := ⟨ps,cutR p ps le_rfl⟩
  obtain ⟨b,hb,mb⟩ := (cp R).exists_isMaxOn ⟨p,pr⟩ cc
  have mx (y) (hy : y ∈ S) : ‖H y‖ ≤ ‖H b‖ := by
    rcases le_total ‖H y‖ ‖H p‖ with e|e
    · exact e.trans (mb pr)
    exact mb ⟨hy,cutR y hy e⟩
  obtain ⟨x,hx,m⟩ := (level (cp R) cc ‖H b‖).exists_isMaxOn ⟨b,hb,le_rfl⟩ ct.norm.continuousOn
  have xs := hx.1.1
  have ex := hx.2
  have hpx : ‖H p‖ ≤ ‖H x‖ := (mx p ps).trans ex
  obtain ⟨tn,g,ag,gx,ge⟩ := reg x xs.1 (nz x xs)
  have gl : ∀ᶠ z in 𝓝 (t x), g z ∈ S := by
    have e : a < ‖(F ∘ g) (t x)‖ := by simpa [gx] using interior x xs hpx
    filter_upwards [ge,ag.continuousAt.norm.eventually (lt_mem_nhds e)] with z hz hz'
    exact ⟨hz.1,le_of_lt hz'⟩
  have an : AnalyticAt ℂ (H ∘ g) (t x) := by
    apply ((ag.pow k).div analyticAt_id tn).congr
    filter_upwards [ge] with z hz
    simp [H,hz.2]
  have lm : IsLocalMax (norm ∘ (H ∘ g)) (t x) := by
    filter_upwards [gl] with z hz
    simpa [gx] using (mx _ hz).trans ex
  have ev := Complex.eventually_eq_of_isLocalMax_norm
    (an.eventually_analyticAt.mono fun _ hy => hy.differentiableAt) lm
  have lm' : IsLocalMax (norm ∘ id) (t x) := by
    filter_upwards [gl,ge,ev] with z hz ez he
    change H (g z) = H (g (t x)) at he
    rw [gx] at he
    change ‖z‖ ≤ ‖t x‖
    rw [← ez.2]
    exact m ⟨⟨hz,cutR _ hz (by rwa [he])⟩,by simpa only [he] using ex⟩
  have fin := Complex.eventually_eq_of_isLocalMax_norm
    (Eventually.of_forall fun _ => differentiableAt_id) lm'
  obtain ⟨z,hz,hne⟩ := ((fin.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := {t x}ᶜ))).exists
  exact hne hz

def D := Metric.ball (0 : E 2) 1

def BoundedEmbedding (S : Set (E n)) (f : E n → E 2) : Prop :=
  InjOn f S ∧ MapsTo f S D ∧ ∀ x ∈ S, ∃ u : E n → E 2,
    AnalyticAt ℂ u x ∧ f =ᶠ[𝓝[S] x] u

lemma obstruct {S : Set (E n)} {f : E n → E 2} (hf : BoundedEmbedding S f)
    {I : Ideal (Poly n)} (h : MC I) (sub : zeroLocus ℂ I ⊆ S) : False := by
  classical
  obtain ⟨K,t,B,ks,ki,ct,cp,reg⟩ := curve h
  have sk := ks.trans sub
  have cf : ContinuousOn f K := by
    intro x hx
    obtain ⟨u,hu,eu⟩ := hf.2.2 x (sk hx)
    change Tendsto f (𝓝[K] x) (𝓝 (f x))
    rw [eu.eq_of_nhdsWithin (sk hx)]
    exact (hu.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eu.symm.filter_mono (nhdsWithin_mono _ sk))
  have bd (x) (hx : x ∈ K) : ‖f x‖ < 1 := by
    simpa [D,Metric.mem_ball] using hf.2.1 (sk hx)
  obtain ⟨p,pk,pb⟩ := ki.exists_notMem_finset B
  let T := B.filter (· ∈ K)
  have sep (y) (hy : y ∈ T) : ∃ i, f p i ≠ f y i := by
    obtain ⟨by',ky⟩ := Finset.mem_filter.mp hy
    by_contra! e
    exact pb ((hf.1 (sk pk) (sk ky) (funext e)).symm ▸ by')
  choose! i hi using sep
  let H : E 2 → ℂ := fun z => ∏ y ∈ T, (z (i y) - f y (i y))
  have an (z : E 2) : AnalyticAt ℂ H z := by
    have e : H = ∏ y ∈ T, (fun w : E 2 => w (i y) - f y (i y)) := by
      ext w
      simp [H,Finset.prod_apply]
    rw [e]
    exact T.analyticAt_prod fun y _ =>
      ((ContinuousLinearMap.proj (i y) : E 2 →L[ℂ] ℂ).analyticAt _).sub analyticAt_const
  have ch : Continuous H := continuous_iff_continuousAt.mpr fun z => (an z).continuousAt
  refine maximum K t (H ∘ f) ct (ch.comp_continuousOn cf) cp (∏ _y ∈ T, (2 : ℝ))
    ?_ p pk ?_ ?_
  · intro x hx
    simp only [Function.comp_apply,H,norm_prod]
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_
    intro y hy
    have e := (norm_le_pi_norm (f x) (i y)).trans_lt (bd x hx)
    have e' := (norm_le_pi_norm (f y) (i y)).trans_lt (bd y (Finset.mem_filter.mp hy).2)
    exact (norm_sub_le _ _).trans (by linarith)
  · exact Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr (hi y hy)
  · intro x hx hn
    have xb : x ∉ B := fun hy =>
      hn (Finset.prod_eq_zero (show x ∈ T from Finset.mem_filter.mpr ⟨hy,hx⟩) (sub_self _))
    obtain ⟨tx,g,ga,gx,ge⟩ := reg x hx xb
    refine ⟨tx,g,?_,gx,ge⟩
    obtain ⟨u,hu,eu⟩ := hf.2.2 x (sk hx)
    have tv : Tendsto g (𝓝 (t x)) (𝓝[S] x) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa only [gx] using ga.continuousAt.tendsto, ge.mono fun _ e => sk e.1⟩
    have af : AnalyticAt ℂ (f ∘ g) (t x) :=
      (hu.comp_of_eq ga gx).congr (eu.symm.comp_tendsto tv)
    exact (an _).comp af

lemma finite_affine (F : Set (Poly n)) {f : E n → E 2}
    (hf : BoundedEmbedding {z | ∀ p ∈ F, eval z p = 0} f) :
    {z | ∀ p ∈ F, eval z p = 0}.Finite := by
  have e : zeroLocus ℂ (Ideal.span F) = {z | ∀ p ∈ F, eval z p = 0} := by
    rw [zeroLocus_span]
    simp only [aeval_eq_eval]
  rw [← e] at hf ⊢
  by_contra hi
  obtain ⟨I,le,h⟩ := minimal_exists _ hi
  exact obstruct hf h (zeroLocus_anti_mono le)

lemma dopen : IsOpen D := Metric.isOpen_ball

def chart : Chart D where
  n := 2
  dom := univ
  coord := Subtype.val
  emb := Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal

lemma chart_image : chart.coord '' chart.dom = D := by
  change (Subtype.val : D → E 2) '' univ = D
  simp

lemma chart_space : Space {chart} := by
  refine ⟨fun x => ⟨chart,rfl,mem_univ _⟩,?_⟩
  rintro a (rfl : a = chart)
  refine ⟨isOpen_univ,?_,?_⟩
  · intro x _
    rw [chart_image]
    exact ⟨D,dopen,x.property,∅,by simp,fun z hz => by simp [hz]⟩
  · rintro b (rfl : b = chart) x _
    exact ⟨id,analyticAt_id,univ,isOpen_univ,mem_univ _,fun _ _ => rfl⟩

lemma chart_dim : DimGTOne {chart} := by
  refine ⟨chart,rfl,D,dopen,⟨0,Metric.mem_ball_self one_pos⟩,id,
    fun _ _ => analyticAt_id,injOn_id D,?_⟩
  rw [chart_image]
  exact mapsTo_id _

lemma finite_chart (b : Chart D) (hol : Hol b chart)
    (F : Set (Poly b.n)) (eq : b.coord '' b.dom = {z | ∀ p ∈ F, eval z p = 0}) :
    b.dom.Finite := by
  classical
  by_cases hn : b.dom.Nonempty
  · let : Nonempty b.dom := hn.to_subtype
    let j := b.dom.domRestrict b.coord
    let v := Function.invFun j
    let f : E b.n → E 2 := fun z => (v z).val.val
    let S := b.coord '' b.dom
    have right (z) (hz : z ∈ S) : j (v z) = z :=
      Function.invFun_eq (by unfold j; rw [Set.range_domRestrict]; exact hz : z ∈ range j)
    have emb : BoundedEmbedding S f := by
      refine ⟨?_,fun z _ => (v z).val.property,?_⟩
      · intro z hz w hw he
        have h : v z = v w := Subtype.ext (Subtype.ext he)
        exact (right z hz).symm.trans ((congrArg j h).trans (right w hw))
      · intro z hz
        obtain ⟨u,hu,U,ho,hm,he⟩ := hol (v z).val ⟨(v z).property,mem_univ _⟩
        change AnalyticAt ℂ u (j (v z)) at hu
        rw [right z hz] at hu
        refine ⟨u,hu,?_⟩
        have tv : Tendsto v (𝓝[S] z) (𝓝 (v z)) := by
          apply b.emb.tendsto_nhds_iff.mpr
          change Tendsto (j ∘ v) _ (𝓝 (j (v z)))
          rw [right z hz]
          exact (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
            (eventually_mem_nhdsWithin.mono fun w hw => (right w hw).symm)
        filter_upwards [eventually_mem_nhdsWithin,
          (continuous_subtype_val.continuousAt.tendsto.comp tv) (ho.mem_nhds hm)] with w hw hw'
        have e := he (v w).val ⟨hw',(v w).property,mem_univ _⟩
        change u (j (v w)) = f w at e
        rw [right w hw] at e
        exact e.symm
    have fin : (b.coord '' b.dom).Finite := by
      rw [eq]
      exact finite_affine F (f := f) (eq ▸ emb)
    exact fin.of_finite_image fun x hx y hy e =>
      congrArg Subtype.val (b.emb.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) e)
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

lemma discrete (Y : Set D) (ha : Algebraic {chart} Y) : DiscreteTopology Y := by
  classical
  obtain ⟨B,hcov,hB⟩ := ha
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  obtain ⟨b,hb,hx⟩ := hcov x.val x.property
  obtain ⟨⟨U,hu,eu⟩,⟨F,e⟩,hol,_⟩ := hB b hb
  have fin := finite_chart b (hol chart rfl).2 F e
  rw [eu] at fin hx
  let V := U \ ((Y ∩ U) \ {x.val})
  have hv : IsOpen V := hu.sdiff (fin.sdiff.isClosed)
  have ex : (Subtype.val : Y → D) ⁻¹' V = {x} := by
    ext y
    constructor
    · intro hy
      exact Subtype.ext (by
        by_contra hn
        exact hy.2 ⟨⟨y.property,hy.1⟩,hn⟩)
    · rintro (rfl : y = x)
      exact ⟨hx.2,fun h => h.2 rfl⟩
  rw [← ex]
  exact hv.preimage continuous_subtype_val

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_64295.main := by
  intro _
  exact ⟨D,inferInstance,inferInstance,inferInstance,{chart},chart_space,chart_dim,
    fun Y _ => discrete Y⟩
