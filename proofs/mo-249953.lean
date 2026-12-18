import OMAStatements.S_mo_249953

open OMA.S_mo_249953

open Set Topology TopologicalSpace Polynomial Filter
open scoped NNReal
noncomputable section

namespace OMA.Mo249953Proof

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

private lemma algHom_surjective (q : A →ₐ[ℂ] ℂ) : Function.Surjective q :=
  fun x => ⟨algebraMap ℂ A x, by simp⟩

/-- Extend a complex point across an integral map by lying-over and the weak Nullstellensatz. -/
private lemma liftPoint [Algebra.FiniteType ℂ B]
    (g : A →ₐ[ℂ] B) (hg : g.toRingHom.IsIntegral)
    (q : A →ₐ[ℂ] ℂ) (hker : RingHom.ker g ≤ RingHom.ker q) :
    ∃ p : B →ₐ[ℂ] ℂ, p.comp g = q := by
  let : Algebra A B := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral A B := ⟨hg⟩
  let P := RingHom.ker q
  let : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (algHom_surjective q)
  obtain ⟨Q, hQm, hQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) P hker
  let : Q.IsMaximal := hQm
  let : Field (B ⧸ Q) := Ideal.Quotient.field Q
  let : Module.Finite ℂ (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing ℂ (B ⧸ Q)
  let e := RingEquiv.ofBijective (algebraMap ℂ (B ⧸ Q))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let p : B →ₐ[ℂ] ℂ :=
    { e.symm.toRingHom.comp (Ideal.Quotient.mk Q) with
      commutes' := fun x => e.symm_apply_apply x }
  refine ⟨p, AlgHom.ext fun a => e.injective ?_⟩
  change e (e.symm (Ideal.Quotient.mk Q (g a))) = Ideal.Quotient.mk Q (algebraMap ℂ B (q a))
  rw [e.apply_symm_apply, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, ← g.commutes, ← map_sub]
  change a - algebraMap ℂ A (q a) ∈ Q.comap (algebraMap A B)
  rw [hQ, RingHom.mem_ker, map_sub, q.commutes]
  simp

private lemma nonvanishing_dense {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (hf : f ≠ 0) :
    Dense {x : Fin n → ℂ | MvPolynomial.eval x f ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hn
  by_contra h
  have hz (x : Fin n → ℂ) (hx : x ∈ U) : MvPolynomial.eval x f = 0 := by
    by_contra hne
    exact h ⟨x, hx, hne⟩
  obtain ⟨x, hx⟩ := hn
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hx
  apply hf
  apply MvPolynomial.funext_set (fun i => Metric.ball (x i) ε)
  · intro i
    exact infinite_of_mem_nhds (x i) (Metric.ball_mem_nhds _ hε)
  · intro y hy
    simp only [map_zero]
    apply hz y (hball _)
    exact Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr (fun i => hy i (mem_univ i)))

local instance : TopologicalSpace (A →ₐ[ℂ] ℂ) := analyticAffine A

private lemma contEval (a : A) : Continuous (fun p : A →ₐ[ℂ] ℂ => p a) :=
  (continuous_apply a).comp continuous_induced_dom

private lemma closedFunctions : IsClosed (range (fun p : A →ₐ[ℂ] ℂ => (p : A → ℂ))) := by
  refine isClosed_of_closure_subset fun f hf => ?_
  have sub {S : Set (A → ℂ)} (hS : IsClosed S) (h : ∀ p : A →ₐ[ℂ] ℂ, (p : A → ℂ) ∈ S) :
      f ∈ S := (hS.closure_subset_iff.mpr (range_subset_iff.mpr h)) hf
  exact ⟨
    { toFun := f
      map_zero' := sub (isClosed_setOfPred_map_zero A ℂ) map_zero
      map_one' := sub (isClosed_setOfPred_map_one A ℂ) map_one
      map_add' := sub (isClosed_setOfPred_map_add A ℂ) map_add
      map_mul' := sub (isClosed_setOfPred_map_mul A ℂ) map_mul
      commutes' := fun c => sub (isClosed_eq (continuous_apply (algebraMap ℂ A c))
        continuous_const) (fun p => p.commutes c) }, rfl⟩

variable {n : ℕ}

private def proj (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (p : A →ₐ[ℂ] ℂ) : Fin n → ℂ :=
  fun i => p (g (MvPolynomial.X i))

private lemma proj_cont (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) :
    Continuous (proj g) :=
  continuous_pi fun _ => contEval _

private lemma eval_proj (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (p : A →ₐ[ℂ] ℂ)
    (a : MvPolynomial (Fin n) ℂ) : MvPolynomial.eval (proj g p) a = p (g a) := by
  have h : MvPolynomial.aeval (proj g p) = p.comp g := by
    ext i
    simp [proj]
  exact DFunLike.congr_fun h a

private lemma eq_root_on_proj (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (a : A) (P : (MvPolynomial (Fin n) ℂ)[X])
    (hP : P.eval₂ g.toRingHom a = 0) (p : A →ₐ[ℂ] ℂ) :
    (P.map (MvPolynomial.eval (proj g p))).IsRoot (p a) := by
  rw [Polynomial.IsRoot, Polynomial.eval_map]
  have h : (MvPolynomial.eval (proj g p)) = p.toRingHom.comp g.toRingHom :=
    RingHom.ext (eval_proj g p)
  rw [h]
  change P.eval₂ (p.toRingHom.comp g.toRingHom) (p.toRingHom a) = 0
  rw [← Polynomial.hom_eval₂, hP, map_zero]

/-- Integral coordinates satisfy uniform Cauchy bounds over a compact set of base points. -/
private lemma compact_over (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    (hg : g.toRingHom.IsIntegral) {K : Set (Fin n → ℂ)} (hK : IsCompact K) :
    IsCompact (proj g ⁻¹' K) := by
  let F := fun p : A →ₐ[ℂ] ℂ => (p : A → ℂ)
  let H := fun v : A → ℂ => fun i => v (g (MvPolynomial.X i))
  change IsCompact (F ⁻¹' (H ⁻¹' K))
  refine (IsInducing.induced F).isCompact_iff.mpr ?_
  rw [image_preimage_eq_inter_range]
  have hH : Continuous H := continuous_pi fun _ => continuous_apply _
  have hc : IsClosed (H ⁻¹' K ∩ range F) :=
    (hK.isClosed.preimage hH).inter closedFunctions
  choose P hPm hPr using hg
  have bound (a : A) : ∃ R : ℝ≥0, ∀ y ∈ K,
      (Polynomial.map (MvPolynomial.eval y) (P a)).cauchyBound ≤ R := by
    let b := fun y : Fin n → ℂ => (Polynomial.map (MvPolynomial.eval y) (P a)).cauchyBound
    have hcont : Continuous b := by
      simp only [b, Polynomial.cauchyBound, (hPm a).natDegree_map,
        Polynomial.coeff_map, (hPm a).map, Polynomial.Monic.leadingCoeff, nnnorm_one, div_one]
      exact (Continuous.finset_sup_apply fun i _ =>
        (MvPolynomial.continuous_eval (p := (P a).coeff i)).nnnorm).add continuous_const
    obtain ⟨R, hR⟩ := hK.bddAbove_image hcont.continuousOn
    exact ⟨R, fun y hy => hR (mem_image_of_mem b hy)⟩
  choose R hR using bound
  refine (isCompact_univ_pi fun a => isCompact_closedBall (0 : ℂ) (R a : ℝ)).of_isClosed_subset hc ?_
  rintro v ⟨hv, p, rfl⟩
  intro a _
  have hroot := (eq_root_on_proj g a (P a) (hPr a) p).norm_lt_cauchyBound ((hPm a).map _).ne_zero
  simpa [Metric.mem_closedBall, dist_zero_right] using
    NNReal.coe_le_coe.mpr (hroot.le.trans (hR a (proj g p) hv))

private lemma finite_fiber [Algebra.FiniteType ℂ A]
    (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hg : g.toRingHom.IsIntegral) (y : Fin n → ℂ) :
    {p | proj g p = y}.Finite := by
  classical
  obtain ⟨m, j, hj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℂ A)
  let S := {p | proj g p = y}
  let f := fun p : A →ₐ[ℂ] ℂ => proj j p
  have hi : Function.Injective f := by
    intro p q he
    ext a
    obtain ⟨b, rfl⟩ := hj a
    change proj j p = proj j q at he
    rw [← eval_proj, ← eval_proj, he]
  choose P hPm hPr using hg
  let T := fun i : Fin m =>
    ({z | (Polynomial.map (MvPolynomial.eval y) (P (j (MvPolynomial.X i)))).IsRoot z} : Set ℂ)
  have hT (i : Fin m) : (T i).Finite :=
    Polynomial.finite_setOfPred_isRoot ((hPm _).map _).ne_zero
  refine ((Set.Finite.pi hT).subset ?_).of_finite_image hi.injOn
  rintro _ ⟨p, hp, rfl⟩ i _
  change proj g p = y at hp
  have hroot := eq_root_on_proj g _ _ (hPr (j (MvPolynomial.X i))) p
  rw [hp] at hroot
  exact hroot

/-- A regular function isolates a specified point in its finite fiber. -/
private lemma separates_fiber [Algebra.FiniteType ℂ A]
    (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A) (hg : g.toRingHom.IsIntegral) (p : A →ₐ[ℂ] ℂ) :
    ∃ b : A, p b = 1 ∧ ∀ q : A →ₐ[ℂ] ℂ, proj g q = proj g p → q b = 1 → q = p := by
  classical
  let S := {q | proj g q = proj g p} \ {p}
  have hS : S.Finite := (finite_fiber g hg _).sdiff
  have sep (q : A →ₐ[ℂ] ℂ) (hq : q ∈ S) : ∃ a : A, p a = 1 ∧ q a = 0 := by
    have hqp : q ≠ p := hq.2
    have h := fun he : ∀ a, q a = p a => hqp (AlgHom.ext he)
    obtain ⟨a, ha⟩ := not_forall.mp h
    let d := p a - q a
    have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
    refine ⟨algebraMap ℂ A d⁻¹ * (a - algebraMap ℂ A (q a)), ?_, ?_⟩
    · simp only [map_mul, AlgHom.commutes, map_sub, Algebra.algebraMap_self_apply]
      exact inv_mul_cancel₀ hd
    · simp
  choose a ha using sep
  let b := ∏ q ∈ hS.toFinset.attach, a q.1 (hS.mem_toFinset.mp q.2)
  refine ⟨b, ?_, ?_⟩
  · simp [b, map_prod, ha]
  · intro q hq hqb
    by_contra h
    have hmem : q ∈ S := ⟨hq, h⟩
    have hq0 : q b = 0 := by
      dsimp only [b]
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨q, hS.mem_toFinset.mpr hmem⟩)
        (ha q _).2
    exact zero_ne_one (hq0.symm.trans hqb)

/-- Every root of the specialized minimal polynomial lifts to a complex point. -/
private lemma liftRoot (g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] A)
    [Algebra.FiniteType ℂ A] [IsDomain A] (hgi : Function.Injective g) (hg : g.toRingHom.IsIntegral)
    (b : A) (y : Fin n → ℂ) (z : ℂ)
    (hz : letI := g.toRingHom.toAlgebra
      ((minpoly (MvPolynomial (Fin n) ℂ) b).map (MvPolynomial.eval y)).IsRoot z) :
    ∃ p : A →ₐ[ℂ] ℂ, proj g p = y ∧ p b = z := by
  let R := MvPolynomial (Fin n) ℂ
  let : Algebra R A := g.toRingHom.toAlgebra
  let : IsScalarTower ℂ R A := IsScalarTower.of_algHom g
  let : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hgi
  let l : R[X] →ₐ[ℂ] A := (Polynomial.aeval b : R[X] →ₐ[R] A).restrictScalars ℂ
  let E := Polynomial.eval₂RingHom (MvPolynomial.eval y) z
  have hE (c : ℂ) : E (algebraMap ℂ R[X] c) = algebraMap ℂ ℂ c := by
    change Polynomial.eval₂ (MvPolynomial.eval y) z (Polynomial.C (MvPolynomial.C c)) = c
    simp
  let r : R[X] →ₐ[ℂ] ℂ := { toRingHom := E, commutes' := hE }
  have hker : RingHom.ker l.toRingHom ≤ RingHom.ker r.toRingHom := by
    have hb : IsIntegral R b := hg b
    change RingHom.ker (Polynomial.aeval b : R[X] →ₐ[R] A).toRingHom ≤ RingHom.ker r.toRingHom
    rw [minpoly.ker_eval hb, Ideal.span_le]
    intro t ht
    obtain rfl := ht
    simpa [r, E, Polynomial.IsRoot, Polynomial.eval_map] using hz
  have hg' : l.range.val.toRingHom.IsIntegral := by
    let j := l.rangeRestrict.comp ((Polynomial.CAlgHom : R →ₐ[R] R[X]).restrictScalars ℂ)
    apply RingHom.IsIntegral.tower_top j.toRingHom
    have he : l.range.val.toRingHom.comp j.toRingHom = g.toRingHom := by
      apply RingHom.ext
      intro a
      change Polynomial.aeval b (Polynomial.C a) = g a
      simp [RingHom.algebraMap_toAlgebra]
    rwa [he]
  have hker' : RingHom.ker l.rangeRestrict.toRingHom ≤ RingHom.ker r.toRingHom := by
    change RingHom.ker l.rangeRestrict ≤ RingHom.ker r
    rwa [AlgHom.ker_rangeRestrict]
  let v := l.rangeRestrict.liftOfSurjective l.rangeRestrict_surjective r hker'
  have hzero : RingHom.ker l.range.val = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot l.range.val.toRingHom).mp Subtype.val_injective
  obtain ⟨p, hp⟩ := liftPoint l.range.val hg' v (hzero.symm ▸ bot_le)
  have H (w : R[X]) : p (l w) = r w := by
    have h := DFunLike.congr_fun hp (l.rangeRestrict w)
    simpa [v] using h
  refine ⟨p, ?_, ?_⟩
  · funext i
    simpa [proj, l, r, E, RingHom.algebraMap_toAlgebra] using H (Polynomial.C (MvPolynomial.X i))
  · simpa [l, r, E] using H Polynomial.X

/-- The product formula for a monic polynomial gives a nearby root after specialization. -/
private lemma nearby_root (P : (MvPolynomial (Fin n) ℂ)[X]) (hm : P.Monic)
    (y : Fin n → ℂ) (z : ℂ) (hz : (P.map (MvPolynomial.eval y)).IsRoot z)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y' in 𝓝 y, ∃ z' ∈ Metric.ball z ε, (P.map (MvPolynomial.eval y')).IsRoot z' := by
  have hc : Continuous (fun y' : Fin n → ℂ => ‖(P.map (MvPolynomial.eval y')).eval z‖) := by
    convert (MvPolynomial.continuous_eval (p := P.eval (MvPolynomial.C z))).norm using 1
    ext v
    congr 1
    rw [Polynomial.eval_map]
    simpa [Polynomial.eval₂_id] using
      (Polynomial.hom_eval₂ P (RingHom.id _) (MvPolynomial.eval v) (MvPolynomial.C z)).symm
  have hh : ∀ᶠ y' in 𝓝 y, ‖(P.map (MvPolynomial.eval y')).eval z‖ < ε ^ P.natDegree :=
    hc.continuousAt.eventually_lt continuousAt_const (by simp [show (P.map (MvPolynomial.eval y)).eval z = 0 from hz, hε])
  filter_upwards [hh] with y' hy'
  let Q := P.map (MvPolynomial.eval y')
  have hQ : Q.Monic := hm.map _
  have hs : Q.Splits := IsAlgClosed.splits Q
  by_contra! hn
  have hle (t : ℂ) (ht : t ∈ Q.roots) : ε ≤ ‖z - t‖ := by
    by_contra! htε
    exact hn t (by simpa [Metric.mem_ball, dist_comm t z, dist_eq_norm] using htε)
      ((mem_roots hQ.ne_zero).mp ht)
  have hprod := Multiset.prod_map_le_prod_map₀ (s := Q.roots)
    (fun _ => ε) (fun t => ‖z - t‖) (fun _ _ => hε.le) hle
  have h₁ : Q.roots.card = P.natDegree := hs.natDegree_eq_card_roots.symm.trans (hm.natDegree_map _)
  rw [Multiset.map_const', Multiset.prod_replicate, h₁] at hprod
  have h₂ : (Q.roots.map fun t => ‖z - t‖).prod = ‖Q.eval z‖ := by
    rw [hs.eval_eq_prod_roots_of_monic hQ]
    exact Q.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun t : ℂ => z - t)
  exact (not_lt_of_ge (h₂ ▸ hprod)) hy'

/-- A nonzero function on an integral affine variety is nonvanishing on an analytically dense set. -/
private lemma domain_dense [Algebra.FiniteType ℂ A] [IsDomain A] {a : A} (ha : a ≠ 0) :
    Dense {p : A →ₐ[ℂ] ℂ | p a ≠ 0} := by
  classical
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨p, hp⟩ := hUne
  obtain ⟨n, g, hgi, hg⟩ := exists_integral_inj_algHom_of_fg ℂ A
  let R := MvPolynomial (Fin n) ℂ
  let : Algebra R A := g.toRingHom.toAlgebra
  let : Algebra.IsIntegral R A := ⟨hg⟩
  have hJ := Ideal.comap_ne_bot_of_integral_mem (I := Ideal.span {a}) ha
    (Ideal.subset_span (Set.mem_singleton a)) (Algebra.IsIntegral.isIntegral (R := R) a)
  obtain ⟨f, hf, hfn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hf' : a ∣ g f := Ideal.mem_span_singleton.mp hf
  obtain ⟨b, hb, hsep⟩ := separates_fiber g hg p
  let y := proj g p
  let w := fun q : A →ₐ[ℂ] ℂ => (proj g q, q b)
  let K := Metric.closedBall y 1
  let T := w '' (proj g ⁻¹' K ∩ Uᶜ)
  have hTc : IsClosed T := ((compact_over g hg (isCompact_closedBall y 1)).inter_right
    hU.isClosed_compl |>.image ((proj_cont g).prodMk (contEval b))).isClosed
  have hyT : (y, (1 : ℂ)) ∉ T := by
    rintro ⟨q, ⟨_, hq⟩, hw⟩
    exact hq (hsep q (congrArg Prod.fst hw) (congrArg Prod.snd hw) ▸ hp)
  obtain ⟨V, W, hV, hyV, hW, h1W, hvw⟩ :=
    mem_nhds_prod_iff'.mp (hTc.isOpen_compl.mem_nhds hyT)
  obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.mp hW _ h1W
  let P := minpoly R b
  have hP : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := R) b)
  have hz : (P.map (MvPolynomial.eval y)).IsRoot 1 := by
    rw [← hb]
    exact eq_root_on_proj g b P (minpoly.aeval R b) p
  have hN : {y' | ∃ z' ∈ Metric.ball (1 : ℂ) ε,
      (P.map (MvPolynomial.eval y')).IsRoot z'} ∈ 𝓝 y := nearby_root P hP y 1 hz hε
  have hk : Metric.ball y 1 ∈ 𝓝 y := Metric.ball_mem_nhds y zero_lt_one
  have hVn := hV.mem_nhds hyV
  have hDense := nonvanishing_dense f hfn
  obtain ⟨y', ⟨⟨⟨hz', hy'V⟩, hy'K⟩, hy'D⟩⟩ := (mem_closure_iff_nhds.mp (hDense y)) _
    (Filter.inter_mem (Filter.inter_mem hN hVn) hk)
  obtain ⟨z', hz'ε, hz'root⟩ := hz'
  obtain ⟨q, hq, hqb⟩ := liftRoot g hgi hg b y' z' hz'root
  have hqU : q ∈ U := by
    by_contra hn
    have hqK : proj g q ∈ K := by rw [hq]; exact Metric.ball_subset_closedBall hy'K
    have hh : w q ∈ T := ⟨q, ⟨hqK, hn⟩, rfl⟩
    have hw : w q ∈ V ×ˢ W := by
      change proj g q ∈ V ∧ q b ∈ W
      rw [hq, hqb]
      exact ⟨hy'V, hεW hz'ε⟩
    exact hvw hw hh
  have hqf : q (g f) ≠ 0 := by simpa [← eval_proj, hq] using hy'D
  refine ⟨q, hqU, ?_⟩
  intro hqa
  obtain ⟨d, hd⟩ := hf'
  exact hqf (by rw [hd, map_mul, hqa, zero_mul])

open AlgebraicGeometry CategoryTheory

private def kerPoint (p : A →ₐ[ℂ] ℂ) : PrimeSpectrum A :=
  ⟨RingHom.ker p, RingHom.ker_isPrime _⟩

private abbrev affineZariski (A : Type*) [CommRing A] [Algebra ℂ A] :
    TopologicalSpace (A →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced kerPoint inferInstance

private def vanish (I : Ideal A) : Set (A →ₐ[ℂ] ℂ) :=
  {p | I ≤ RingHom.ker p}

private lemma vanish_closedZ (I : Ideal A) : @IsClosed _ (affineZariski A) (vanish I) :=
  isClosed_induced_iff.mpr
    ⟨PrimeSpectrum.zeroLocus (I : Set A), PrimeSpectrum.isClosed_zeroLocus (I : Set A), rfl⟩

private lemma closedZ_vanish {Z : Set (A →ₐ[ℂ] ℂ)} (hZ : @IsClosed _ (affineZariski A) Z) :
    ∃ I : Ideal A, Z = vanish I := by
  obtain ⟨T, hT, rfl⟩ := isClosed_induced_iff.mp hZ
  obtain ⟨I, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).mp hT
  exact ⟨I, rfl⟩

private lemma vanish_closedA (I : Ideal A) : IsClosed (vanish I) := by
  have h : vanish I = ⋂ a : I, {p : A →ₐ[ℂ] ℂ | p a = 0} := by
    ext p
    simp only [vanish, mem_ofPred_eq, mem_iInter, Subtype.forall, SetLike.le_def, RingHom.mem_ker]
  rw [h]
  exact isClosed_iInter fun a => isClosed_eq (contEval _) continuous_const

private lemma exists_nonzero_open {U : Set (A →ₐ[ℂ] ℂ)} {p : A →ₐ[ℂ] ℂ}
    (hU : @IsOpen _ (affineZariski A) U) (hp : p ∈ U) :
    ∃ a : A, p a ≠ 0 ∧ {q : A →ₐ[ℂ] ℂ | q a ≠ 0} ⊆ U := by
  obtain ⟨T, hT, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨_, ⟨a, rfl⟩, ha, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp
    hT (kerPoint p) hp
  exact ⟨a, ha, fun _ hq => hsub hq⟩

private lemma dense_cover_of_prime [Algebra.FiniteType ℂ A] {P : Ideal A} [P.IsPrime]
    {U : Set (A →ₐ[ℂ] ℂ)} (hU : @IsOpen _ (affineZariski A) U)
    (hn : (U ∩ vanish P).Nonempty) :
    vanish P ⊆ closure (U ∩ vanish P) := by
  obtain ⟨p, hp, hpP⟩ := hn
  obtain ⟨a, ha, hs⟩ := exists_nonzero_open hU hp
  let m := Ideal.Quotient.mkₐ ℂ P
  let f := fun q : (A ⧸ P) →ₐ[ℂ] ℂ => q.comp m
  have hf : Continuous f := continuous_induced_rng.mpr (continuous_pi fun x => contEval (m x))
  have ha' : m a ≠ 0 := fun h =>
    ha (hpP (Ideal.Quotient.eq_zero_iff_mem.mp h))
  have hd := domain_dense ha'
  intro p' hp'
  let q := Ideal.Quotient.liftₐ P p' (fun _ haP => hp' haP)
  have hq : f q = p' := AlgHom.ext fun _ => rfl
  have hs' : f '' {q | q (m a) ≠ 0} ⊆ U ∩ vanish P := by
    rintro _ ⟨r, hr, rfl⟩
    refine ⟨hs hr, ?_⟩
    intro x hx
    change r (m x) = 0
    rw [show m x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
  exact (closure_mono hs') (image_closure_subset_closure_image hf ⟨q, hd q, hq⟩)

/-- The analytic closure is the union of the components of the closed part met by the open part. -/
private lemma locally_closed_closure [Algebra.FiniteType ℂ A] {U Z : Set (A →ₐ[ℂ] ℂ)}
    (hU : @IsOpen _ (affineZariski A) U) (hZ : @IsClosed _ (affineZariski A) Z) :
    @IsClosed _ (affineZariski A) (closure (U ∩ Z)) := by
  obtain ⟨I, rfl⟩ := closedZ_vanish hZ
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
  let M := {P ∈ I.minimalPrimes | (U ∩ vanish P).Nonempty}
  have hm : M.Finite := I.finite_minimalPrimes_of_isNoetherianRing.subset fun _ h => h.1
  have he : closure (U ∩ vanish I) = ⋃ P ∈ M, vanish P := by
    apply subset_antisymm
    · apply closure_minimal
      · rintro p ⟨hpU, hp⟩
        let : (RingHom.ker p).IsPrime := RingHom.ker_isPrime p.toRingHom
        obtain ⟨P, hP, hpP⟩ := Ideal.exists_minimalPrimes_le hp
        exact mem_iUnion₂.mpr ⟨P, ⟨hP, ⟨p, hpU, hpP⟩⟩, hpP⟩
      · exact hm.isClosed_biUnion fun P _ => vanish_closedA P
    · intro p hp
      obtain ⟨P, hP, hpP⟩ := mem_iUnion₂.mp hp
      let : P.IsPrime := hP.1.1.1
      apply (closure_mono (show U ∩ vanish P ⊆ U ∩ vanish I from
        fun _ h => ⟨h.1, hP.1.1.2.trans h.2⟩))
      exact dense_cover_of_prime hU hP.2 hpP
  rw [he]
  exact @Set.Finite.isClosed_biUnion _ _ (affineZariski A) _ _ hm (fun P _ => vanish_closedZ P)

private lemma affine_open [Algebra.FiniteType ℂ A] {U : Set (A →ₐ[ℂ] ℂ)}
    (hU : IsOpen U) (hc : @IsConstructible _ (affineZariski A) U) :
    @IsOpen _ (affineZariski A) U := by
  have key (S : Set (A →ₐ[ℂ] ℂ)) (hs : @IsConstructible _ (affineZariski A) S) :
      @IsClosed _ (affineZariski A) (closure S) := by
    let t := affineZariski A
    have hSep : @QuasiSeparatedSpace _ t := by
      let := t
      let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
      let : NoetherianSpace (A →ₐ[ℂ] ℂ) := (IsInducing.induced kerPoint).noetherianSpace
      infer_instance
    induction S, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
    | isSublattice =>
      exact ⟨fun s hs s' hs' => ⟨hs.1.union hs'.1, hs.2.union hs'.2⟩,
        fun s hs s' hs' => ⟨hs.1.inter hs'.1, hs.2.inter_isOpen hs'.2 hs'.1⟩⟩
    | bot_mem => exact ⟨@isOpen_empty _ t, @IsRetrocompact.empty _ t⟩
    | top_mem => exact ⟨@isOpen_univ _ t, @IsRetrocompact.univ _ t⟩
    | sdiff S hS T hT => exact locally_closed_closure hS.1 hT.1.isClosed_compl
    | sup S hS T hT ihS ihT =>
      have hUnion : @IsClosed _ t
          (@closure _ (analyticAffine A) S ∪ @closure _ (analyticAffine A) T) := by
        let := t
        exact ihS.union ihT
      simpa only [sup_eq_union, closure_union] using hUnion
  have hc' := @IsConstructible.compl _ (affineZariski A) _ hc
  have H := key Uᶜ hc'
  rw [hU.isClosed_compl.closure_eq] at H
  exact (@isClosed_compl_iff _ (affineZariski A) U).mp H

private lemma pointChartUnderlying {A : Type} [CommRing A] [Algebra ℂ A] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (j : Spec (CommRingCat.of A) ⟶ X)
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (q : A →ₐ[ℂ] ℂ) : underlyingPoint (chartPoint f j hj q) = j (kerPoint q) := by
  change j (PrimeSpectrum.comap q.toRingHom (IsLocalRing.closedPoint ℂ)) = j (kerPoint q)
  congr 1
  apply PrimeSpectrum.ext
  change Ideal.comap q.toRingHom (IsLocalRing.maximalIdeal ℂ) = RingHom.ker q
  rw [IsLocalRing.maximalIdeal_eq_bot, RingHom.ker_eq_comap_bot]
  ext a
  rfl

private lemma pointChartRange {A : Type} [CommRing A] [Algebra ℂ A] {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (p : ComplexPoints f) (hp : underlyingPoint p ∈ range j) :
    ∃ q, chartPoint f j hj q = p := by
  have hr : range p.1 ⊆ range j := by
    rintro _ ⟨x, rfl⟩
    simpa [Subsingleton.elim x (IsLocalRing.closedPoint ℂ), underlyingPoint] using hp
  let q' := IsOpenImmersion.lift j p.1 hr
  have hq' : q' ≫ j = p.1 := IsOpenImmersion.lift_fac _ _ _
  let h := Spec.preimage q'
  have hh : Spec.map h = q' := Spec.map_preimage q'
  have hc : (CommRingCat.ofHom (algebraMap ℂ A)) ≫ h = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hh, ← hj, ← Category.assoc, hq', p.2, Spec.map_id]
  have hcomm (c : ℂ) : h.hom (algebraMap ℂ A c) = c :=
    ConcreteCategory.congr_hom hc c
  let q : A →ₐ[ℂ] ℂ := { toRingHom := h.hom, commutes' := hcomm }
  refine ⟨q, Subtype.ext ?_⟩
  change Spec.map h ≫ j = p.1
  rw [hh, hq']

private lemma chartOpen_cover {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    [LocallyOfFiniteType f] (U : Set (ComplexPoints f))
    (hc : @IsConstructible _ (zariskiTopology f) U) (ha : IsAnalyticallyOpen f U) :
    @IsOpen _ (zariskiTopology f) U := by
  let := zariskiTopology f
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  obtain ⟨A, j, hjopen, x, hx⟩ := Scheme.exists_Spec_apply_eq (underlyingPoint p)
  let : IsOpenImmersion j := hjopen
  let g := Spec.preimage (j ≫ f)
  let : Algebra ℂ A := g.hom.toAlgebra
  have hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) :=
    (Spec.map_preimage (j ≫ f)).symm
  have hfin : LocallyOfFiniteType (j ≫ f) := inferInstance
  have hring : g.hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp (hj ▸ hfin)
  let : Algebra.FiniteType ℂ A := RingHom.finiteType_algebraMap.mp hring
  let Q := chartPoint f j hj
  have hqa : IsOpen (Q ⁻¹' U) := ha A j hj
  have hcont : @Continuous _ _ (affineZariski A) (zariskiTopology f) Q := by
    apply continuous_induced_rng.mpr
    have h : underlyingPoint ∘ Q = (fun x : Spec A => j x) ∘ kerPoint :=
      funext (pointChartUnderlying f j hj)
    rw [h]
    let := affineZariski A
    exact j.continuous.comp continuous_induced_dom
  have hqc : @IsConstructible _ (affineZariski A) (Q ⁻¹' U) := by
    have hNoeth : @NoetherianSpace _ (affineZariski A) := by
      let := affineZariski A
      let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing ℂ A
      exact (IsInducing.induced kerPoint).noetherianSpace
    exact @IsConstructible.preimage _ _ (affineZariski A) _ Q U hcont
      (fun S _ _ V _ _ => @NoetherianSpace.isCompact _ (affineZariski A) hNoeth _) hc
  have hqo := affine_open hqa hqc
  obtain ⟨V, hV, hEq⟩ := isOpen_induced_iff.mp hqo
  let W : Set (ComplexPoints f) := underlyingPoint ⁻¹' (j '' V)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨x', hx', hx'eq⟩ := hp'
    obtain ⟨q, hq⟩ := pointChartRange f j hj p' ⟨x', hx'eq⟩
    have hqx : kerPoint q = x' := j.isOpenEmbedding.injective
      ((pointChartUnderlying f j hj q).symm.trans (congrArg underlyingPoint hq |>.trans hx'eq.symm))
    have hpre : q ∈ kerPoint ⁻¹' V := by
      change kerPoint q ∈ V
      rwa [hqx]
    rw [hEq] at hpre
    change Q q ∈ U at hpre
    simpa only [Q, hq] using hpre
  · exact continuous_induced_dom.isOpen_preimage _ (j.isOpenEmbedding.isOpenMap V hV)
  · obtain ⟨q, hq⟩ := pointChartRange f j hj p ⟨x, hx⟩
    have hpre : q ∈ Q ⁻¹' U := by
      change chartPoint f j hj q ∈ U
      rwa [hq]
    rw [← hEq] at hpre
    exact ⟨kerPoint q, hpre,
      (pointChartUnderlying f j hj q).symm.trans (congrArg underlyingPoint hq)⟩

end OMA.Mo249953Proof

theorem OMA.solution : type_of% @OMA.S_mo_249953.main := by
  intro X f _ _ _ _ U hc ha
  exact OMA.Mo249953Proof.chartOpen_cover f U hc ha
