import OMAStatements.S_mo_304233

namespace OMA.MvN
open ContinuousLinearMap Filter
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
abbrev B (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H →L[ℂ] H
variable {M : VonNeumannAlgebra H}

lemma idp {p : B H} (h : IsStarProjection p) : p*p=p := h.isIdempotentElem.eq
lemma sa {p : B H} (h : IsStarProjection p) : star p=p := h.isSelfAdjoint.star_eq
lemma rightLe {p q : B H} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ≤ q) : q*p=p :=
  (hp.le_iff_mul_eq_right hq).mp h
lemma leftLe {p q : B H} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p ≤ q) : p*q=p :=
  (hp.le_iff_mul_eq_left hq).mp h
lemma adj0 {p q : B H} (hp : IsStarProjection p) (hq : IsStarProjection q) (h : p*q=0) : q*p=0 := by
  simpa only [star_mul,sa hp,sa hq,star_zero] using congrArg star h

lemma proper {a : B H} (h : star a*a=0) : a=0 := by
  have hh := CStarRing.norm_star_mul_self (x := a)
  rw [h,norm_zero] at hh
  exact norm_eq_zero.mp (mul_self_eq_zero.mp hh.symm)

lemma part_right {w p : B H} (hp : IsStarProjection p) (hw : star w*w=p) : w*p=w := by
  have h : star (w-w*p)*(w-w*p)=0 := by
    simp only [star_sub,star_mul,sa hp,sub_mul,mul_sub,← mul_assoc,hw]
    rw [mul_assoc p (star w) w,hw,idp hp,idp hp]
    abel
  exact (sub_eq_zero.mp (proper h)).symm

lemma part_left {w p : B H} (hp : IsStarProjection p) (hw : w*star w=p) : p*w=w := by
  have hh : star (star w)*star w=p := by simpa only [star_star] using hw
  simpa only [star_mul,star_star,sa hp] using congrArg star (part_right hp hh)

lemma maps_closure {a : B H} {s : Set H} (h : Set.MapsTo a s s) : Set.MapsTo a (closure s) (closure s) :=
  (h.mono_right subset_closure).closure_left a.continuous isClosed_closure

lemma proj_fix {p : B H} (hp : IsStarProjection p) {x : H} : x ∈ p.range ↔ p x=x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact congrArg (fun t : B H => t y) (idp hp)
  · intro h
    exact ⟨x,h⟩

lemma proj_closed {p : B H} (hp : IsStarProjection p) : IsClosed (p.range : Set H) := by
  convert isClosed_eq p.continuous continuous_id using 1
  ext x
  exact proj_fix hp

lemma proj_le_range {p q : B H} (hp : IsStarProjection p) (hq : IsStarProjection q) : p ≤ q ↔ p.range ≤ q.range := by
  rw [hp.le_iff_mul_eq_right hq]
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact (proj_fix hq).mpr (congrArg (fun t : B H => t x) h)
  · intro h
    ext x
    exact (proj_fix hq).mp (h ⟨x,rfl⟩)

noncomputable def supProj {ι : Type*} (p : ι → B H) : B H := (⨆ i, (p i).range).topologicalClosure.starProjection
lemma supProj_proj {ι : Type*} (p : ι → B H) : IsStarProjection (supProj p) := isStarProjection_starProjection

lemma supProj_invariant {ι : Type*} (p : ι → B H) (y : B H)
    (h : ∀ i, Set.MapsTo y (p i).range (⨆ j, (p j).range : Submodule ℂ H)) :
    (supProj p).range ∈ Module.End.invtSubmodule y.toLinearMap := by
  unfold supProj
  rw [Submodule.range_starProjection]
  apply maps_closure
  change (⨆ i, (p i).range) ≤ (⨆ i, (p i).range).comap y.toLinearMap
  exact iSup_le h

lemma supProj_mem {ι : Type*} (p : ι → B H) (h : ∀ i, p i ∈ M) : supProj p ∈ M := by
  rw [VonNeumannAlgebra.IsStarProjection.mem_iff (supProj_proj p)]
  intro y hy
  apply supProj_invariant
  intro i
  rintro _ ⟨z,rfl⟩
  apply le_iSup (fun i => (p i).range) i
  exact ⟨y z,congrArg (fun t : B H => t z) (VonNeumannAlgebra.mem_commutant_iff.mp hy _ (h i))⟩

lemma supProj_fixes {ι : Type*} (p : ι → B H) (i : ι) : supProj p*p i=p i := by
  ext x
  apply Submodule.starProjection_eq_self_iff.mpr
  exact Submodule.le_topologicalClosure _ (le_iSup (fun j => (p j).range) i ⟨x,rfl⟩)

lemma supProj_ann {ι : Type*} (p : ι → B H) (x : B H) (h : ∀ i, x*p i=0) : x*supProj p=0 := by
  have hk : (⨆ i, (p i).range) ≤ x.ker := by
    apply iSup_le
    intro i
    rintro _ ⟨z,rfl⟩
    exact congrArg (fun t : B H => t z) (h i)
  have hk' : (⨆ i, (p i).range).topologicalClosure ≤ x.ker := closure_minimal hk x.isClosed_ker
  ext y
  exact hk' (Submodule.starProjection_apply_mem _ _)

lemma le_supProj {ι : Type*} (p : ι → B H) (i : ι) (hp : IsStarProjection (p i)) : p i ≤ supProj p :=
  (hp.le_iff_mul_eq_right (supProj_proj p)).mpr (supProj_fixes p i)

lemma supProj_le {ι : Type*} {p : ι → B H} {q : B H} (hp : ∀ i, IsStarProjection (p i))
    (hq : IsStarProjection q) (h : ∀ i, p i ≤ q) : supProj p ≤ q := by
  apply (proj_le_range (supProj_proj _) hq).mpr
  unfold supProj
  rw [Submodule.range_starProjection]
  exact closure_minimal (iSup_le fun i => (proj_le_range (hp i) hq).mp (h i)) (proj_closed hq)

lemma proj_range_eq {p : B H} (hp : IsStarProjection p) [p.range.HasOrthogonalProjection] : p.range.starProjection=p := by
  apply le_antisymm
  · exact (proj_le_range isStarProjection_starProjection hp).mpr (by simp)
  · exact (proj_le_range hp isStarProjection_starProjection).mpr (by simp)

lemma supProj_lim {ι : Type*} [Preorder ι] (p : ι → B H) (hp : ∀ i, IsStarProjection (p i))
    (hm : Monotone p) (x : H) : Tendsto (fun i => p i x) atTop (𝓝 (supProj p x)) := by
  letI (i : ι) : CompleteSpace ((p i).range : Submodule ℂ H) := (proj_closed (hp i)).completeSpace_coe
  have he (i : ι) : (p i).range.starProjection=p i := proj_range_eq (hp i)
  unfold supProj
  simpa only [he] using Submodule.starProjection_tendsto_closure_iSup (fun i => (p i).range)
    (fun i j hij => (proj_le_range (hp i) (hp j)).mp (hm hij)) x

noncomputable def support (a : B H) : B H := a.range.topologicalClosure.starProjection
lemma support_proj (a : B H) : IsStarProjection (support a) := isStarProjection_starProjection
lemma support_mul (a : B H) : support a*a=a := by
  ext x
  apply Submodule.starProjection_eq_self_iff.mpr
  exact a.range.le_topologicalClosure ⟨x,rfl⟩

lemma support_mem {a : B H} (ha : a ∈ M) : support a ∈ M := by
  rw [VonNeumannAlgebra.IsStarProjection.mem_iff (support_proj a)]
  intro b hb
  unfold support
  rw [Submodule.range_starProjection]
  apply maps_closure
  rintro _ ⟨x,rfl⟩
  exact ⟨b x,congrArg (fun t : B H => t x) (VonNeumannAlgebra.mem_commutant_iff.mp hb a ha)⟩

lemma support_cancel (a x y : B H) (h : x*a=y*a) : x*support a=y*support a := by
  have hh : Set.EqOn x y (Set.range a) := by
    rintro _ ⟨z,rfl⟩
    exact congrArg (fun t : B H => t z) h
  ext z
  exact (hh.closure x.continuous y.continuous)
    (show support a z ∈ a.range.topologicalClosure from Submodule.starProjection_apply_mem _ _)

lemma support_cancel_left (a x y : B H) (ha : IsSelfAdjoint a) (h : a*x=a*y) : support a*x=support a*y := by
  have hh : star x*a=star y*a := by simpa only [star_mul,ha.star_eq] using congrArg star h
  simpa only [star_mul,star_star,sa (support_proj a)] using congrArg star (support_cancel a _ _ hh)

lemma sqrt_comm {a b : B H} (hab : Commute a b) : Commute (CFC.sqrt a) b := hab.cfcₙ_nnreal _
lemma sqrt_mem {a : B H} (ha : a ∈ M) : CFC.sqrt a ∈ M := by
  rw [← M.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
  intro b hb
  exact (sqrt_comm (VonNeumannAlgebra.mem_commutant_iff.mp hb a ha)).eq.symm

lemma mul_norm_sq (a : B H) (x : H) : ‖a x‖^2=RCLike.re (inner ℂ ((star a*a) x) x) :=
  apply_norm_sq_eq_inner_adjoint_left a x
lemma norm_same {a b : B H} (h : star a*a=star b*b) (x : H) : ‖a x‖=‖b x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [mul_norm_sq a,mul_norm_sq b,h]
lemma norm_same_rev {a b : B H} (h : ∀ x, ‖a x‖=‖b x‖) : star a*a=star b*b := by
  apply ContinuousLinearMap.coe_injective
  apply (ext_inner_map _ _).mp
  intro x
  change inner ℂ (adjoint a (a x)) x=inner ℂ (adjoint b (b x)) x
  simp only [adjoint_inner_left,inner_self_eq_norm_sq_to_K,h]

lemma polar_aux (a b : B H) (h : ∀ x, ‖a x‖=‖b x‖) : ∃ w : B H, w*b=a ∧ w*support b=w := by
  let K := b.range.topologicalClosure
  let j : H →ₗ[ℂ] K := b.toLinearMap.codRestrict K (fun x => b.range.le_topologicalClosure ⟨x,rfl⟩)
  have hj : DenseRange j := by
    intro x
    apply closure_subtype.mpr
    have hr : Subtype.val '' Set.range j=Set.range b := by
      ext y
      constructor
      · rintro ⟨_,⟨z,rfl⟩,rfl⟩
        exact ⟨z,rfl⟩
      · rintro ⟨z,rfl⟩
        exact ⟨j z,⟨z,rfl⟩,rfl⟩
    rw [hr]
    exact x.property
  let W := a.toLinearMap.extendOfNorm j
  have he : ∀ x, W (j x)=a x := LinearMap.extendOfNorm_eq hj ⟨1,fun x => by
    change ‖a x‖ ≤ 1*‖b x‖
    rw [h,one_mul]⟩
  refine ⟨W ∘L K.orthogonalProjectionOnto,?_,?_⟩
  · ext x
    change W (K.orthogonalProjectionOnto (b x))=a x
    have hh : K.orthogonalProjectionOnto (b x)=j x := by
      apply Subtype.ext
      exact Submodule.starProjection_eq_self_iff.mpr (j x).property
    rw [hh,he]
  · ext x
    change W (K.orthogonalProjectionOnto (K.starProjection x))=W (K.orthogonalProjectionOnto x)
    congr 1
    apply Subtype.ext
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)

lemma eq_support_of_ker {a b : B H} (h : (star a).ker=(star b).ker) : support a=support b := by
  unfold support
  have hh : a.range.topologicalClosure=b.range.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure,← Submodule.orthogonal_orthogonal_eq_closure,
      ContinuousLinearMap.orthogonal_range,ContinuousLinearMap.orthogonal_range]
    exact congrArg Submodule.orthogonal h
  congr 1

lemma polar {a : B H} (ha : a ∈ M) : ∃ w : B H, w ∈ M ∧ w*CFC.sqrt (star a*a)=a ∧
    star w*w=support (star a) ∧ w*star w=support a ∧ support (CFC.sqrt (star a*a))=support (star a) := by
  let b := CFC.sqrt (star a*a)
  have hb : b ∈ M := sqrt_mem (mul_mem (star_mem ha) ha)
  have hbs : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
  have hbb : b*b=star a*a := CFC.sqrt_mul_sqrt_self _ (star_mul_self_nonneg _)
  have hn : ∀ x, ‖a x‖=‖b x‖ := norm_same (by rw [hbs.star_eq,hbb])
  obtain ⟨w,hwb,hwp⟩ := polar_aux a b hn
  have hp := support_proj b
  have hw' : support b*star w=star w := by simpa only [star_mul,sa hp] using congrArg star hwp
  have hinit : star w*w=support b := by
    have hh : b*(star w*(w*b))=b*b := by rw [hwb,hbb,← hwb,star_mul,hbs.star_eq,mul_assoc]
    have hh' : b*(star w*w)*b=b*1*b := by simpa [mul_assoc] using hh
    have hh'' := support_cancel b _ _ hh'
    have hh''' := support_cancel_left b _ _ hbs (by simpa only [mul_assoc,one_mul] using hh'')
    simpa only [← mul_assoc,hw',mul_assoc (support b) (star w) w,
      mul_assoc (support b) (star w*w) (support b),mul_assoc (star w) w (support b),hwp,idp hp] using hh'''
  have hfin0 : support a*w=w := by
    have hh : support a*w*b=w*b := by rw [mul_assoc,hwb,support_mul]
    simpa [mul_assoc,hwp] using support_cancel b _ _ hh
  have hfin1 : w*star w*a=a := by rw [← hwb,← mul_assoc,mul_assoc w,hinit,hwp]
  have hfin : w*star w=support a := by
    have hh := support_cancel a (w*star w) 1 (by simpa using hfin1)
    have hh' : star w*support a=star w := by simpa only [star_mul,sa (support_proj a)] using congrArg star hfin0
    simpa [mul_assoc,hh'] using hh
  have hwM : w ∈ M := by
    rw [← M.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
    intro y hy
    have hyb := VonNeumannAlgebra.mem_commutant_iff.mp hy b hb
    have hyp := VonNeumannAlgebra.mem_commutant_iff.mp hy (support b) (support_mem hb)
    have hya := VonNeumannAlgebra.mem_commutant_iff.mp hy a ha
    have hh : (y*w)*b=(w*y)*b := by rw [mul_assoc,hwb,mul_assoc,← hyb,← mul_assoc,hwb,hya]
    simpa only [mul_assoc,← hyp,← mul_assoc w,hwp] using support_cancel b _ _ hh
  have hk : support b=support (star a) := by
    apply eq_support_of_ker
    rw [hbs.star_eq,star_star]
    ext x
    change b x=0 ↔ a x=0
    rw [← norm_eq_zero,← norm_eq_zero (a := a x),← hn]
  exact ⟨w,hwM,hwb,hinit.trans hk,hfin,hk⟩

lemma strong_glue {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (total : ∀ i j : ι, i ≤ j ∨ j ≤ i) (w p : ι → B H) (P : B H)
    (hw : ∀ i, w i ∈ M) (hp : ∀ i, IsStarProjection (p i)) (hwp : ∀ i, star (w i)*w i=p i)
    (hcoh : ∀ i j, i ≤ j → w j*p i=w i) (hpw : ∀ i j, i ≤ j → p j*p i=p i)
    (hpP : IsStarProjection P) (hP : ∀ x, Tendsto (fun i => p i x) atTop (𝓝 (P x))) :
    ∃ W : B H, W ∈ M ∧ star W*W=P ∧ (∀ i, W*p i=w i) ∧ ∀ x, Tendsto (fun i => w i x) atTop (𝓝 (W x)) := by
  have hn (i : ι) (x : H) : ‖w i x‖=‖p i x‖ := norm_same (by rw [hwp,sa (hp i),idp (hp i)]) x
  have hd (i j : ι) (hij : i ≤ j) (x : H) : dist (w j x) (w i x)=dist (p j x) (p i x) := by
    rw [dist_eq_norm,dist_eq_norm]
    have h₁ : w j (p j x)=w j x := congrArg (fun t : B H => t x) (hcoh j j le_rfl)
    have h₂ : w j (p i x)=w i x := congrArg (fun t : B H => t x) (hcoh i j hij)
    have h₃ : p j (p j x)=p j x := congrArg (fun t : B H => t x) (idp (hp j))
    have h₄ : p j (p i x)=p i x := congrArg (fun t : B H => t x) (hpw i j hij)
    simpa only [map_sub,h₁,h₂,h₃,h₄] using hn j (p j x-p i x)
  have hlim (x : H) : ∃ y, Tendsto (fun i => w i x) atTop (𝓝 y) := by
    apply cauchy_map_iff_exists_tendsto.mp
    refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
    intro ε hε
    obtain ⟨i,hi⟩ := eventually_atTop.mp ((hP x).eventually (Metric.ball_mem_nhds _ (half_pos hε)))
    refine ⟨(fun j => w j x) '' {j | i ≤ j},?_,?_⟩
    · exact Filter.mem_map.mpr (Filter.mem_of_superset (eventually_ge_atTop i) fun j hj => ⟨j,hj,rfl⟩)
    · rintro _ ⟨j,hj,rfl⟩ _ ⟨k,hk,rfl⟩
      have he : dist (w j x) (w k x)=dist (p j x) (p k x) := by
        rcases total j k with hh | hh
        · simpa only [dist_comm (w k x),dist_comm (p k x)] using hd j k hh x
        · exact hd k j hh x
      rw [he]
      have hj' := Metric.mem_ball.mp (hi j hj)
      have hk' := Metric.mem_ball.mp (hi k hk)
      linarith [dist_triangle_right (p j x) (p k x) (P x)]
  choose F hF using hlim
  let L : H →ₗ[ℂ] H :=
    { toFun := F
      map_add' := fun x y => tendsto_nhds_unique_of_eventuallyEq (hF (x+y)) ((hF x).add (hF y))
        (Eventually.of_forall fun i => (w i).map_add x y)
      map_smul' := fun c x => tendsto_nhds_unique_of_eventuallyEq (hF (c • x)) ((hF x).const_smul c)
        (Eventually.of_forall fun i => (w i).map_smul c x) }
  have hnorm (x : H) : ‖F x‖=‖P x‖ :=
    tendsto_nhds_unique_of_eventuallyEq (hF x).norm (hP x).norm (Eventually.of_forall fun i => hn i x)
  letI : CompleteSpace P.range := (proj_closed hpP).completeSpace_coe
  let W := L.mkContinuous 1 (by
    intro x
    change ‖F x‖ ≤ 1*‖x‖
    rw [hnorm,one_mul,← proj_range_eq hpP]
    exact Submodule.norm_starProjection_apply_le _ _)
  have hWt (x : H) : Tendsto (fun i => w i x) atTop (𝓝 (W x)) := hF x
  refine ⟨W,?_,?_,?_,hWt⟩
  · rw [← M.commutant_commutant,VonNeumannAlgebra.mem_commutant_iff]
    intro a ha
    ext x
    change a (W x)=W (a x)
    exact tendsto_nhds_unique_of_eventuallyEq (a.continuous.continuousAt.tendsto.comp (hWt x)) (hWt (a x))
      (Eventually.of_forall fun i => congrArg (fun t : B H => t x) (VonNeumannAlgebra.mem_commutant_iff.mp ha _ (hw i)).symm)
  · exact (norm_same_rev (a := W) (b := P) hnorm).trans (by rw [sa hpP,idp hpP])
  · intro i
    ext x
    exact tendsto_nhds_unique_of_eventuallyEq (hWt (p i x)) tendsto_const_nhds
      ((eventually_ge_atTop i).mono fun j hij => congrArg (fun t : B H => t x) (hcoh i j hij))

structure Part (M : VonNeumannAlgebra H) (p q : B H) where
  op : B H
  mem : op ∈ M
  ip : IsStarProjection (star op*op)
  il : star op*op ≤ p
  out : q*op=op

variable {p q : B H}
noncomputable abbrev Part.ini (w : Part M p q) := star w.op*w.op
noncomputable abbrev Part.fin (w : Part M p q) := w.op*star w.op

lemma Part.fp (w : Part M p q) : IsStarProjection w.fin := by
  have h := part_right w.ip rfl
  refine isStarProjection_iff'.mpr ⟨?_,by simp [star_mul]⟩
  change (w.op*star w.op)*(w.op*star w.op)=w.op*star w.op
  calc (w.op*star w.op)*(w.op*star w.op)=(w.op*(star w.op*w.op))*star w.op := by noncomm_ring
       _=_ := by rw [h]
lemma Part.fl (w : Part M p q) (hq : IsStarProjection q) : w.fin ≤ q :=
  (w.fp.le_iff_mul_eq_right hq).mpr (by rw [← mul_assoc,w.out])

instance : PartialOrder (Part M p q) where
  le a b := a.ini ≤ b.ini ∧ b.op*a.ini=a.op
  le_refl a := ⟨le_rfl,part_right a.ip rfl⟩
  le_trans a b c hab hbc := by
    change a.ini ≤ b.ini ∧ b.op*a.ini=a.op at hab
    change b.ini ≤ c.ini ∧ c.op*b.ini=b.op at hbc
    refine ⟨hab.1.trans hbc.1,?_⟩
    calc c.op*a.ini = c.op*(b.ini*a.ini) := by rw [rightLe a.ip b.ip hab.1]
         _ = a.op := by rw [← mul_assoc,hbc.2,hab.2]
  le_antisymm a b hab hba := by
    change a.ini ≤ b.ini ∧ b.op*a.ini=a.op at hab
    change b.ini ≤ a.ini ∧ a.op*b.ini=b.op at hba
    have he := le_antisymm hab.1 hba.1
    have hh : b.op=a.op := by rw [← hab.2,he,part_right b.ip rfl]
    cases a; cases b; cases hh; rfl

lemma Part.bdd (hp : IsStarProjection p) (c : Set (Part M p q)) (hc : IsChain (· ≤ ·) c) (hne : c.Nonempty) : BddAbove c := by
  letI : Nonempty c := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  have tc (i j : c) : i ≤ j ∨ j ≤ i := hc.total i.2 j.2
  letI : IsDirectedOrder c := ⟨fun i j => (tc i j).elim (fun h => ⟨j,h,le_rfl⟩) (fun h => ⟨i,le_rfl,h⟩)⟩
  let P := supProj (fun i : c => i.val.ini)
  have hP : IsStarProjection P := supProj_proj _
  have hmono : Monotone (fun i : c => i.val.ini) := fun i j hij => (show i.val ≤ j.val from hij).1
  obtain ⟨W,hW,hi,he,ht⟩ := strong_glue tc (fun i => i.val.op) (fun i => i.val.ini) P
    (fun i => i.val.mem) (fun i => i.val.ip) (fun _ => rfl)
    (fun i j hij => (show i.val ≤ j.val from hij).2)
    (fun i j hij => rightLe i.val.ip j.val.ip (hmono hij)) hP
    (supProj_lim _ (fun i => i.val.ip) hmono)
  have ho : q*W=W := by
    ext x
    exact tendsto_nhds_unique_of_eventuallyEq (q.continuous.continuousAt.tendsto.comp (ht x)) (ht x)
      (Eventually.of_forall fun i => congrArg (fun t : B H => t x) i.val.out)
  let Z : Part M p q := ⟨W,hW,hi.symm ▸ hP,hi.symm ▸ supProj_le (fun i => i.val.ip) hp (fun i => i.val.il),ho⟩
  refine ⟨Z,?_⟩
  intro i h
  change i.ini ≤ star W*W ∧ W*i.ini=i.op
  exact ⟨hi.symm ▸ le_supProj (fun j : c => j.val.ini) ⟨i,h⟩ i.ip,he ⟨i,h⟩⟩

set_option maxHeartbeats 600000 in
lemma Part.extendMax (hp : IsStarProjection p) (hq : IsStarProjection q) (hm : p ∈ M) (hn : q ∈ M) :
    ∃ w : Part M p q, ∀ x ∈ M, (q-w.fin)*x*(p-w.ini)=0 := by
  letI : Nonempty (Part M p q) := ⟨⟨0,zero_mem M,by simp,by simpa using hp.nonneg,by simp⟩⟩
  obtain ⟨w,hw⟩ := zorn_le_nonempty (Part.bdd (M := M) (q := q) hp)
  refine ⟨w,fun x hx => ?_⟩
  let a := p-w.ini
  let b := q-w.fin
  have ha : IsStarProjection a := w.ip.sub_of_mul_eq_right hp (rightLe w.ip hp w.il)
  have hb : IsStarProjection b := w.fp.sub_of_mul_eq_right hq (rightLe w.fp hq (w.fl hq))
  have hia : w.ini*a=0 := by unfold a; rw [mul_sub,leftLe w.ip hp w.il,idp w.ip,sub_self]
  have hfb : w.fin*b=0 := by unfold b; rw [mul_sub,leftLe w.fp hq (w.fl hq),idp w.fp,sub_self]
  have hpa : p*a=a := by unfold a; rw [mul_sub,idp hp,rightLe w.ip hp w.il]
  have hqb : q*b=b := by unfold b; rw [mul_sub,idp hq,rightLe w.fp hq (w.fl hq)]
  let y := b*x*a
  have hy : y ∈ M := mul_mem (mul_mem (sub_mem hn (mul_mem w.mem (star_mem w.mem))) hx)
    (sub_mem hm (mul_mem (star_mem w.mem) w.mem))
  obtain ⟨v,hv,hvy,hi,hf,_⟩ := polar hy
  have hiv : IsStarProjection (star v*v) := hi.symm ▸ support_proj (star y)
  have hfv : IsStarProjection (v*star v) := hf.symm ▸ support_proj y
  have hva : a*(star v*v)=star v*v := by
    rw [hi]
    have hy' : a*star y=1*star y := by simp only [y,star_mul,sa ha,sa hb,mul_assoc,← mul_assoc a a,idp ha,one_mul]
    simpa only [one_mul] using support_cancel (star y) a 1 hy'
  have hvb : b*(v*star v)=v*star v := by
    rw [hf]
    have hy' : b*y=1*y := by simp only [y,← mul_assoc,idp hb,one_mul]
    simpa only [one_mul] using support_cancel y b 1 hy'
  have hW : w.op*w.ini=w.op := part_right w.ip rfl
  have hW' : w.fin*w.op=w.op := part_left w.fp rfl
  have hV : (v*star v)*v=v := part_left hfv rfl
  have hV' : v*(star v*v)=v := part_right hiv rfl
  have hvib : b*v=v := by
    calc b*v=b*((v*star v)*v) := by rw [hV]
         _=v := by rw [← mul_assoc,hvb,hV]
  have hqv : q*v=v := by
    calc q*v=q*(b*v) := by rw [hvib]
         _=v := by rw [← mul_assoc,hqb,hvib]
  have hav : (star v*v)*a=star v*v := by simpa only [star_mul,sa hiv,sa ha,star_star] using congrArg star hva
  have hvi : v*w.ini=0 := by
    calc v*w.ini=v*((star v*v)*w.ini) := by rw [← mul_assoc v (star v*v) w.ini,hV']
         _=0 := by rw [← hav,mul_assoc (star v*v) a,adj0 w.ip ha hia,mul_zero,mul_zero]
  have hwv : star w.op*v=0 := by
    have hh : star w.op*w.fin=star w.op := by simpa only [star_mul,star_star,sa w.fp] using congrArg star hW'
    calc star w.op*v=(star w.op*w.fin)*(b*v) := by rw [hh,hvib]
         _=0 := by simp only [mul_assoc,← mul_assoc w.fin b,hfb,zero_mul,mul_zero]
  have hvw : star v*w.op=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star hwv
  have hii : w.ini*(star v*v)=0 := by rw [← hva,← mul_assoc,hia,zero_mul]
  have hn' : star (w.op+v)*(w.op+v)=w.ini+(star v*v) := by
    simp only [star_add,add_mul,mul_add,hwv,hvw,add_zero,zero_add]
  have hs := w.ip.add hiv hii
  have hsl : w.ini+(star v*v) ≤ p := by
    apply (hs.le_iff_mul_eq_right hp).mpr
    rw [mul_add,rightLe w.ip hp w.il]
    congr 1
    calc p*(star v*v)=p*(a*(star v*v)) := by rw [hva]
         _=star v*v := by rw [← mul_assoc,hpa,hva]
  let W : Part M p q := ⟨w.op+v,add_mem w.mem hv,hn'.symm ▸ hs,hn'.symm ▸ hsl,by rw [mul_add,w.out,hqv]⟩
  have hwW : w ≤ W := by
    change w.ini ≤ star (w.op+v)*(w.op+v) ∧ (w.op+v)*w.ini=w.op
    rw [hn']
    exact ⟨(w.ip.le_iff_mul_eq_left hs).mpr (by rw [mul_add,idp w.ip,hii,add_zero]),by rw [add_mul,hW,hvi,add_zero]⟩
  have he' := congrArg Part.op (le_antisymm hwW (hw hwW))
  change w.op=w.op+v at he'
  have hv0 : v=0 := add_left_cancel (he'.symm.trans (add_zero w.op).symm)
  rw [hv0,zero_mul] at hvy
  exact hvy.symm

lemma central_sep {a b : B H} (ha : a ∈ M) (h : ∀ x ∈ M, b*x*a=0) :
    ∃ z : B H, IsStarProjection z ∧ z ∈ M ∧ (∀ x ∈ M, z*x=x*z) ∧ z*a=a ∧ b*z=0 := by
  let g : ↥M.toStarSubalgebra → B H := fun x => (x : B H)*a
  let z := supProj g
  have hz : IsStarProjection z := supProj_proj _
  have hzm : z ∈ M := supProj_mem g (fun x => mul_mem x.property ha)
  have hzc : z ∈ M.commutant := by
    rw [VonNeumannAlgebra.IsStarProjection.mem_iff hz,M.commutant_commutant]
    intro x hx
    apply supProj_invariant
    intro i
    rintro _ ⟨y,rfl⟩
    apply le_iSup (fun i => (g i).range) ⟨x*(i : B H),mul_mem hx i.property⟩
    exact ⟨y,congrArg (fun t : B H => t y) (mul_assoc x (i : B H) a).symm⟩
  refine ⟨z,hz,hzm,fun x hx => (VonNeumannAlgebra.mem_commutant_iff.mp hzc x hx).symm,?_,supProj_ann g b (fun i => ?_)⟩
  · have h1 : g (1 : ↥M.toStarSubalgebra)=a := by change (1 : B H)*a=a; exact one_mul a
    simpa only [h1] using supProj_fixes g (1 : ↥M.toStarSubalgebra)
  · exact (mul_assoc b (i : B H) a).symm.trans (h i i.property)

noncomputable def ad (u x : B H) : B H := u*x*star u
lemma ad_mem {u x : B H} (hu : u ∈ M) (hx : x ∈ M) : ad u x ∈ M := mul_mem (mul_mem hu hx) (star_mem hu)
lemma ad_add (u x y : B H) : ad u (x+y)=ad u x+ad u y := by simp [ad,mul_add,add_mul]
lemma ad_mul {u x y : B H} (h : star u*u=1) : ad u x*ad u y=ad u (x*y) := by
  unfold ad
  simp only [mul_assoc,← mul_assoc (star u) u,h,one_mul]
lemma ad_proj {u p : B H} (h : star u*u=1) (hp : IsStarProjection p) : IsStarProjection (ad u p) := by
  refine isStarProjection_iff'.mpr ⟨by rw [ad_mul h,idp hp],?_⟩
  simp only [ad,star_mul,star_star,sa hp,mul_assoc]
lemma ad_le {u p q : B H} (h : star u*u=1) (hp : IsStarProjection p) (hq : IsStarProjection q) (hpq : p ≤ q) :
    ad u p ≤ ad u q := by
  apply ((ad_proj h hp).le_iff_mul_eq_left (ad_proj h hq)).mpr
  rw [ad_mul h,leftLe hp hq hpq]
lemma ad_comp (u v x : B H) : ad u (ad v x)=ad (u*v) x := by simp [ad,star_mul,mul_assoc]
lemma ad_cancel {u : B H} (hu : star u*u=1) (x : B H) : ad (star u) (ad u x)=x := by
  rw [ad_comp,hu]
  simp [ad]
lemma ad_cancel' {u : B H} (hu : u*star u=1) (x : B H) : ad u (ad (star u) x)=x := by
  rw [ad_comp,hu]
  simp [ad]

def U (M : VonNeumannAlgebra H) (u : B H) : Prop := u ∈ M ∧ star u*u=1 ∧ u*star u=1

def E (M : VonNeumannAlgebra H) (e f : B H) : Prop := ∃ w ∈ M, star w*w=e ∧ w*star w=f

def Sol (M : VonNeumannAlgebra H) (e f : B H) : Prop :=
  ∃ a b c d u v : B H, a ∈ M ∧ b ∈ M ∧ c ∈ M ∧ d ∈ M ∧ U M u ∧ U M v ∧
    IsStarProjection a ∧ IsStarProjection b ∧ IsStarProjection c ∧ IsStarProjection d ∧
    a*b=0 ∧ c*d=0 ∧ e=a+b ∧ f=c+d ∧ ad u a=c ∧ ad v b=d

lemma U.inv {u : B H} (hu : U M u) : U M (star u) := ⟨star_mem hu.1,by simpa only [star_star] using hu.2.2,by simpa only [star_star] using hu.2.1⟩
lemma U.prod {u v : B H} (hu : U M u) (hv : U M v) : U M (u*v) := by
  refine ⟨mul_mem hu.1 hv.1,?_,?_⟩
  · noncomm_ring [star_mul,← mul_assoc (star u) u,hu.2.1,hv.2.1]
  · noncomm_ring [star_mul,← mul_assoc v (star v),hv.2.2,hu.2.2]
lemma E.symm {e f : B H} (h : E M e f) : E M f e := by
  obtain ⟨w,hw,hi,hf⟩ := h
  exact ⟨star w,star_mem hw,by simpa only [star_star] using hf,by simpa only [star_star] using hi⟩
lemma E.move {e f u : B H} (h : E M e f) (hu : U M u) : E M (ad u e) f := by
  obtain ⟨w,hw,hi,hf⟩ := h
  refine ⟨w*star u,mul_mem hw (star_mem hu.1),?_,?_⟩
  · noncomm_ring [ad,star_mul,star_star,← mul_assoc (star w) w,hi]
  · noncomm_ring [star_mul,star_star,← mul_assoc (star u) u,hu.2.1,hf]

lemma Sol.symm {e f : B H} (hs : Sol M e f) : Sol M f e := by
  obtain ⟨a,b,c,d,u,v,ha,hb,hc,hd,hu,hv,pa,pb,pc,pd,hab,hcd,he,hf,hu',hv'⟩ := hs
  refine ⟨c,d,a,b,star u,star v,hc,hd,ha,hb,hu.inv,hv.inv,pc,pd,pa,pb,hcd,hab,hf,he,?_,?_⟩
  · rw [← hu',ad_cancel hu.2.1]
  · rw [← hv',ad_cancel hv.2.1]
lemma Sol.undo {e f u : B H} (hu : U M u) (hs : Sol M (ad u e) f) : Sol M e f := by
  obtain ⟨a,b,c,d,v,w,ha,hb,hc,hd,hv,hw,pa,pb,pc,pd,hab,hcd,he,hf,hv',hw'⟩ := hs
  refine ⟨ad (star u) a,ad (star u) b,c,d,v*u,w*u,ad_mem hu.inv.1 ha,ad_mem hu.inv.1 hb,hc,hd,
    hv.prod hu,hw.prod hu,ad_proj hu.inv.2.1 pa,ad_proj hu.inv.2.1 pb,pc,pd,?_,hcd,?_,hf,?_,?_⟩
  · rw [ad_mul hu.inv.2.1,hab]; simp [ad]
  · rw [← ad_add,← he,ad_cancel hu.2.1]
  · rw [← ad_comp,ad_cancel' hu.2.2]; exact hv'
  · rw [← ad_comp,ad_cancel' hu.2.2]; exact hw'

lemma extend_iso {w p q : B H} (hp : IsStarProjection p) (hq : IsStarProjection q) (hl : q ≤ p)
    (hi : star w*w=p) (hf : w*star w=q) :
    star (w+(1-p))*(w+(1-p))=1 ∧ (w+(1-p))*star (w+(1-p))=q+(1-p) ∧ ad (w+(1-p)) p=q := by
  let k := (1 : B H)-p
  have hk : IsStarProjection k := hp.one_sub
  have hwp := part_right hp hi
  have hqw := part_left hq hf
  have hpw : p*w=w := by
    calc p*w=p*(q*w) := by rw [hqw]
         _=w := by rw [← mul_assoc,rightLe hq hp hl,hqw]
  have hwk : w*k=0 := by unfold k; rw [mul_sub,mul_one,hwp,sub_self]
  have hkw : k*w=0 := by unfold k; rw [sub_mul,one_mul,hpw,sub_self]
  have hwsk : star w*k=0 := by simpa only [star_mul,sa hk,star_zero] using congrArg star hkw
  have hkws : k*star w=0 := by simpa only [star_mul,sa hk,star_zero] using congrArg star hwk
  have hsum : p+k=1 := by unfold k; abel
  change star (w+k)*(w+k)=1 ∧ (w+k)*star (w+k)=q+k ∧ ad (w+k) p=q
  refine ⟨?_,?_,?_⟩
  · rw [← hsum]
    noncomm_ring [star_add,sa hk,hi,hwsk,hkw,idp hk]
  · noncomm_ring [star_add,sa hk,hf,hwk,hkws,idp hk]
  · noncomm_ring [ad,star_add,sa hk,← mul_assoc w p,hwp,hf,hwk,show k*p=0 from hp.one_sub_mul_self,
      show p*k=0 from hp.mul_one_sub_self]

lemma swap {w p q : B H} (hw : w ∈ M) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (hpq : p*q=0) (hi : star w*w=p) (hf : w*star w=q) :
    ∃ u : B H, U M u ∧ ad u p=q ∧ ∀ r : B H, IsStarProjection r → p*r=0 → q*r=0 → ad u r=r := by
  let u := w+star w+(1-p-q)
  have hs : star u=u := by simp only [u,star_add,star_sub,star_one,star_star,sa hp,sa hq,add_comm w]
  have hwp : w*p=w := part_right hp hi
  have hqw : q*w=w := part_left hq hf
  have hps : p*star w=star w := by simpa only [star_mul,sa hp] using congrArg star hwp
  have hsq : star w*q=star w := by simpa only [star_mul,sa hq] using congrArg star hqw
  have hqp := adj0 hp hq hpq
  have hpw : p*w=0 := by rw [← hqw,← mul_assoc,hpq,zero_mul]
  have hws : w*q=0 := by rw [← hwp,mul_assoc,hpq,mul_zero]
  have hsp : star w*p=0 := by rw [← hsq,mul_assoc,hqp,mul_zero]
  have hqs : q*star w=0 := by rw [← hps,← mul_assoc,hqp,zero_mul]
  have hww : w*w=0 := by
    calc w*w=w*(q*w) := by rw [hqw]
         _=0 := by rw [← mul_assoc,hws,zero_mul]
  have hss : star w*star w=0 := by simpa only [star_mul,star_zero] using congrArg star hww
  have hunit : u*u=1 := by
    unfold u
    noncomm_ring [hi,hf,hwp,hqw,hps,hsq,hqp,hpq,hpw,hws,hsp,hqs,hww,hss,idp hp,idp hq]
  have hup : u*p=w := by unfold u; noncomm_ring [hwp,hsp,idp hp,hqp]
  refine ⟨u,⟨add_mem (add_mem hw (star_mem hw)) (sub_mem (sub_mem (one_mem M) ?_) ?_),hs.symm ▸ hunit,?_⟩,?_,?_⟩
  · exact hi ▸ mul_mem (star_mem hw) hw
  · exact hf ▸ mul_mem hw (star_mem hw)
  · rw [hs,hunit]
  · have hpu : p*star u=star w := by simpa only [star_mul,sa hp] using congrArg star hup
    calc ad u p=(u*p)*(p*star u) := by simp only [ad,← mul_assoc,mul_assoc u p p,idp hp]
         _=q := by rw [hup,hpu,hf]
  · intro r hr hpr hqr
    have hwr : w*r=0 := by
      calc w*r=w*(p*r) := by rw [← mul_assoc,hwp]
           _=0 := by rw [hpr,mul_zero]
    have hsr : star w*r=0 := by
      calc star w*r=star w*(q*r) := by rw [← mul_assoc,hsq]
           _=0 := by rw [hqr,mul_zero]
    have hur : u*r=r := by unfold u; noncomm_ring [hwr,hsr,hpr,hqr]
    have hru : r*star u=r := by simpa only [star_mul,sa hr] using congrArg star hur
    simp only [ad,hur,hru]

lemma supProj_ad {ι : Type*} (w : B H) (hw : star w*w=1) (p : ι → B H) (hp : ∀ n, IsStarProjection (p n)) :
    ad w (supProj p)=supProj (fun n => ad w (p n)) := by
  let s := supProj (fun n => ad w (p n))
  have hs : IsStarProjection s := supProj_proj _
  have hq' := ad_proj hw (supProj_proj p)
  apply le_antisymm
  · apply (hq'.le_iff_mul_eq_right hs).mpr
    have hh : (1-s)*w*supProj p=0 := by
      apply supProj_ann
      intro i
      have he : s*(w*p i*star w)=w*p i*star w := supProj_fixes (fun n => ad w (p n)) i
      have he' := congrArg (fun z : B H => z*w) he
      have he'' : s*(w*p i)=w*p i := by simpa only [mul_assoc,← mul_assoc (star w) w,hw,mul_one] using he'
      rw [sub_mul,one_mul,sub_mul,mul_assoc s,he'',sub_self]
    have hh' : (1-s)*ad w (supProj p)=0 := by unfold ad; rw [← mul_assoc,← mul_assoc,hh,zero_mul]
    rwa [sub_mul,one_mul,sub_eq_zero,eq_comm] at hh'
  · exact supProj_le (fun i => ad_proj hw (hp i)) hq' fun i => ad_le hw (hp i) (supProj_proj p) (le_supProj p i (hp i))

set_option maxHeartbeats 600000 in
lemma nested {q f : B H} (hq : IsStarProjection q) (hf : IsStarProjection f) (hfq : f ≤ q)
    (hqm : q ∈ M) (hfm : f ∈ M) (he : E M q f) : Sol M q f := by
  obtain ⟨v,hvm,hi,hf'⟩ := he
  let w := v+(1-q)
  have hwm : w ∈ M := add_mem hvm (sub_mem (one_mem M) hqm)
  obtain ⟨hw,hww,hwq⟩ := extend_iso hq hf hfq hi hf'
  change star w*w=1 at hw
  change w*star w=f+(1-q) at hww
  change ad w q=f at hwq
  let d := q-f
  have hd : IsStarProjection d := hf.sub_of_mul_eq_right hq (rightLe hf hq hfq)
  have hdm : d ∈ M := sub_mem hqm hfm
  have hdl : d ≤ q := sub_le_self _ hf.nonneg
  have hdw : d*w=0 := by
    have he : d=1-w*star w := by rw [hww]; unfold d; abel
    rw [he,sub_mul,one_mul,mul_assoc,hw,mul_one,sub_self]
  let t : ℕ → B H := fun n => (ad w)^[n] d
  have t0 : t 0=d := rfl
  have ts (n : ℕ) : t (n+1)=ad w (t n) := Function.iterate_succ_apply' (ad w) n d
  have tp (n : ℕ) : IsStarProjection (t n) := by
    induction n with
    | zero => exact hd
    | succ n ih => rw [ts]; exact ad_proj hw ih
  have tm (n : ℕ) : t n ∈ M := by
    induction n with
    | zero => exact hdm
    | succ n ih => rw [ts]; exact ad_mem hwm ih
  have tl (n : ℕ) : t n ≤ q := by
    induction n with
    | zero => exact hdl
    | succ n ih => rw [ts]; exact (ad_le hw (tp n) hq ih).trans (hwq ▸ hfq)
  have hzero (n : ℕ) : t 0*t (n+1)=0 := by
    rw [t0,ts]; unfold ad; rw [← mul_assoc,← mul_assoc,hdw,zero_mul,zero_mul]
  have hor (m n : ℕ) (h : m ≠ n) : t m*t n=0 := by
    induction m generalizing n with
    | zero =>
      cases n with
      | zero => exact (h rfl).elim
      | succ n => exact hzero n
    | succ m ih =>
      cases n with
      | zero => exact adj0 (tp 0) (tp _) (hzero m)
      | succ n => rw [ts m,ts n,ad_mul hw,ih n (fun h' => h (congrArg Nat.succ h'))]; simp [ad]
  let a := supProj (fun n => t (2*n))
  let b := supProj (fun n => t (2*n+1))
  let c := supProj (fun n => t (2*(n+1)))
  have ha : IsStarProjection a := supProj_proj _
  have hb : IsStarProjection b := supProj_proj _
  have hc : IsStarProjection c := supProj_proj _
  have ham : a ∈ M := supProj_mem _ fun _ => tm _
  have hbm : b ∈ M := supProj_mem _ fun _ => tm _
  have hcm : c ∈ M := supProj_mem _ fun _ => tm _
  have hal : a ≤ q := supProj_le (fun _ => tp _) hq fun _ => tl _
  have hbl : b ≤ q := supProj_le (fun _ => tp _) hq fun _ => tl _
  have acl : c ≤ a := supProj_le (fun _ => tp _) ha fun n => le_supProj _ (n+1) (tp _)
  have ab : a*b=0 := by
    apply supProj_ann
    intro j
    apply adj0 (tp _) ha
    apply supProj_ann
    intro i
    exact hor _ _ (by omega)
  have bc : b*c=0 := by
    calc b*c=b*(a*c) := by rw [rightLe hc ha acl]
         _=0 := by rw [← mul_assoc,adj0 ha hb ab,zero_mul]
  have dc : d*c=0 := by
    apply supProj_ann
    intro n
    exact hzero (2*n+1)
  have da : d ≤ a := le_supProj _ 0 hd
  have hae : a=d+c := by
    have hdc := hd.add hc dc
    apply le_antisymm
    · apply supProj_le (fun _ => tp _) hdc
      intro n
      cases n with
      | zero => exact le_add_of_nonneg_right hc.nonneg
      | succ n => exact (le_supProj (fun i => t (2*(i+1))) n (tp _)).trans (le_add_of_nonneg_left hd.nonneg)
    · apply (hdc.le_iff_mul_eq_right ha).mpr
      rw [mul_add,rightLe hd ha da,rightLe hc ha acl]
  have hab : ad w a=b := by
    unfold a b
    rw [supProj_ad w hw _ (fun _ => tp _)]
    congr 1
    funext n
    exact (ts _).symm
  have hbc : ad w b=c := by
    unfold b c
    rw [supProj_ad w hw _ (fun _ => tp _)]
    congr 1
    funext n
    exact (ts (2*n+1)).symm.trans (congrArg t (by omega))
  have habp := ha.add hb ab
  have habl : a+b ≤ q := (habp.le_iff_mul_eq_right hq).mpr (by rw [mul_add,rightLe ha hq hal,rightLe hb hq hbl])
  let r := q-(a+b)
  have hr : IsStarProjection r := habp.sub_of_mul_eq_right hq (rightLe habp hq habl)
  have hrm : r ∈ M := sub_mem hqm (add_mem ham hbm)
  have ar : a*r=0 := by unfold r; rw [mul_sub,mul_add,leftLe ha hq hal,idp ha,ab,add_zero,sub_self]
  have br : b*r=0 := by unfold r; rw [mul_sub,mul_add,leftLe hb hq hbl,idp hb,adj0 ha hb ab,zero_add,sub_self]
  have cr : c*r=0 := by
    calc c*r=c*a*r := by rw [leftLe hc ha acl]
         _=0 := by rw [mul_assoc,ar,mul_zero]
  have make (x y : B H) (hx : IsStarProjection x) (hy : IsStarProjection y) (hxm : x ∈ M)
      (hxy : x*y=0) (he : ad w x=y) : ∃ u, U M u ∧ ad u x=y ∧
        ∀ r, IsStarProjection r → x*r=0 → y*r=0 → ad u r=r := by
    apply swap (mul_mem hwm hxm) hx hy hxy
    · noncomm_ring [star_mul,sa hx,← mul_assoc (star w) w,hw,idp hx]
    · simpa only [ad,star_mul,sa hx,mul_assoc,← mul_assoc x x,idp hx] using he
  obtain ⟨u,hu,hu',_⟩ := make a b ha hb ham ab hab
  obtain ⟨u',hv,hv',hv''⟩ := make b c hb hc hbm bc hbc
  refine ⟨a,b+r,b,c+r,u,u',ham,add_mem hbm hrm,hbm,add_mem hcm hrm,hu,hv,
    ha,hb.add hr br,hb,hc.add hr cr,?_,?_,?_,?_,hu',?_⟩
  · rw [mul_add,ab,ar,add_zero]
  · rw [mul_add,bc,br,add_zero]
  · unfold r; abel
  · have hh : q=d+f := by unfold d; abel
    unfold r
    rw [hae,hh]
    abel
  · rw [ad_add,hv',hv'' r hr br cr]

lemma collect {z e a b : B H} (hz : IsStarProjection z) (ha : IsStarProjection a) (hb : IsStarProjection b)
    (hab : a*b=0) (he : z*e=a+b) : z*a=a ∧ z*b=b := by
  have h : z*(a+b)=a+b := by rw [← he,← mul_assoc,idp hz]
  have h₁ : (a+b)*a=a := by rw [add_mul,idp ha,adj0 ha hb hab,add_zero]
  have h₂ : (a+b)*b=b := by rw [add_mul,idp hb,hab,zero_add]
  exact ⟨by calc z*a=z*((a+b)*a) := by rw [h₁]
                 _=a := by rw [← mul_assoc,h,h₁],
         by calc z*b=z*((a+b)*b) := by rw [h₂]
                 _=b := by rw [← mul_assoc,h,h₂]⟩

lemma zip {z u v a a' c c' : B H} (hz : IsStarProjection z) (hzm : z ∈ M)
    (hzcomm : ∀ x ∈ M, z*x=x*z) (hu : U M u) (hv : U M v)
    (ha : z*a=a) (ha' : (1-z)*a'=a') (pa : IsStarProjection a) (pa' : IsStarProjection a')
    (hc : ad u a=c) (hc' : ad v a'=c') : ∃ w, U M w ∧ ad w (a+a')=c+c' := by
  let k := (1 : B H)-z
  let w := u*z+v*k
  have hk : IsStarProjection k := hz.one_sub
  have hzk : z*k=0 := hz.mul_one_sub_self
  have hkz : k*z=0 := hz.one_sub_mul_self
  have hkm : k ∈ M := sub_mem (one_mem M) hzm
  have cm (x : B H) (hx : x ∈ M) : k*x=x*k := by unfold k; noncomm_ring [hzcomm x hx]
  have hw : w ∈ M := add_mem (mul_mem hu.1 hzm) (mul_mem hv.1 hkm)
  have hws : star w=star u*z+star v*k := by
    unfold w
    simp only [star_add,star_mul,sa hz,sa hk,hzcomm (star u) (star_mem hu.1),cm (star v) (star_mem hv.1)]
  have hprod (x y j l : B H) (h : j*y=y*j) : (x*j)*(y*l)=(x*y)*(j*l) := by
    calc (x*j)*(y*l)=x*(j*y)*l := by noncomm_ring
         _=(x*y)*(j*l) := by rw [h]; noncomm_ring
  have hm (x y x' y' : B H) (hy : y ∈ M) (hy' : y' ∈ M) :
      (x*z+x'*k)*(y*z+y'*k)=(x*y)*z+(x'*y')*k := by
    rw [add_mul,mul_add,mul_add,hprod x y z z (hzcomm y hy),hprod x y' z k (hzcomm y' hy'),
      hprod x' y k z (cm y hy),hprod x' y' k k (cm y' hy')]
    simp only [hzk,hkz,idp hz,idp hk,mul_zero,add_zero,zero_add]
  have hsum : z+k=1 := by unfold k; abel
  have hleft : star w*w=1 := by
    rw [hws,show w=u*z+v*k from rfl,hm _ _ _ _ hu.1 hv.1,hu.2.1,hv.2.1,one_mul,one_mul,hsum]
  have hright : w*star w=1 := by
    rw [hws,show w=u*z+v*k from rfl,hm _ _ _ _ (star_mem hu.1) (star_mem hv.1),hu.2.2,hv.2.2,one_mul,one_mul,hsum]
  have ha₁ : k*a=0 := by unfold k; rw [sub_mul,one_mul,ha,sub_self]
  have ha₂ : z*a'=0 := by
    have h : a'-z*a'=a' := by simpa only [sub_mul,one_mul] using ha'
    exact sub_eq_self.mp h
  have h₁ : w*a=u*a := by unfold w; rw [add_mul,mul_assoc,ha,mul_assoc,ha₁,mul_zero,add_zero]
  have h₂ : w*a'=v*a' := by unfold w; rw [add_mul,mul_assoc,ha₂,mul_assoc,ha',mul_zero,zero_add]
  have h₃ : a*star w=a*star u := by simpa only [star_mul,sa pa] using congrArg star h₁
  have h₄ : a'*star w=a'*star v := by simpa only [star_mul,sa pa'] using congrArg star h₂
  refine ⟨w,⟨hw,hleft,hright⟩,?_⟩
  rw [ad_add,← hc,← hc']
  unfold ad
  rw [h₁,h₂]
  simp only [mul_assoc,h₃,h₄]

lemma patch {e f z : B H} (hz : IsStarProjection z) (hzm : z ∈ M)
    (hzcomm : ∀ x ∈ M, z*x=x*z) (s : Sol M (z*e) (z*f)) (t : Sol M ((1-z)*e) ((1-z)*f)) : Sol M e f := by
  obtain ⟨a,b,c,d,u,v,am,bm,cm,dm,hu,hv,pa,pb,pc,pd,ab,cd,he,hf,hua,hvb⟩ := s
  obtain ⟨A,B',C,D,U',V,Am,Bm,Cm,Dm,hU,hV,pA,pB,pC,pD,AB,CD,hE,hF,hUA,hVB⟩ := t
  obtain ⟨za,zb⟩ := collect hz pa pb ab he
  obtain ⟨zc,zd⟩ := collect hz pc pd cd hf
  obtain ⟨zA,zB⟩ := collect hz.one_sub pA pB AB hE
  obtain ⟨zC,zD⟩ := collect hz.one_sub pC pD CD hF
  obtain ⟨w,hw,hw'⟩ := zip hz hzm hzcomm hu hU za zA pa pA hua hUA
  obtain ⟨x,hx,hx'⟩ := zip hz hzm hzcomm hv hV zb zB pb pB hvb hVB
  have cross {a A : B H} (pa : IsStarProjection a) (za : z*a=a) (zA : (1-z)*A=A) : a*A=0 := by
    have h : a*z=a := by simpa only [star_mul,sa pa,sa hz] using congrArg star za
    calc a*A=(a*z)*((1-z)*A) := by rw [h,zA]
         _=0 := by rw [mul_assoc,← mul_assoc z,hz.mul_one_sub_self,zero_mul,mul_zero]
  refine ⟨a+A,b+B',c+C,d+D,w,x,add_mem am Am,add_mem bm Bm,add_mem cm Cm,add_mem dm Dm,hw,hx,
    pa.add pA (cross pa za zA),pb.add pB (cross pb zb zB),pc.add pC (cross pc zc zC),pd.add pD (cross pd zd zD),?_,?_,?_,?_,hw',hx'⟩
  · noncomm_ring [ab,AB,cross pa za zB,adj0 pb pA (cross pb zb zA)]
  · noncomm_ring [cd,CD,cross pc zc zD,adj0 pd pC (cross pd zd zC)]
  · calc e=z*e+(1-z)*e := by noncomm_ring
         _=a+A+(b+B') := by rw [he,hE]; abel
  · calc f=z*f+(1-z)*f := by noncomm_ring
         _=c+C+(d+D) := by rw [hf,hF]; abel

lemma corner_mul {z x y : B H} (hz : IsStarProjection z) (h : z*x=x*z) : (z*x)*(z*y)=z*(x*y) := by
  calc (z*x)*(z*y)=z*(x*z)*y := by noncomm_ring
       _=z*(z*x)*y := by rw [← h]
       _=z*(x*y) := by rw [← mul_assoc z z,idp hz,mul_assoc]
lemma E.cut {z e f : B H} (h : E M e f) (hz : IsStarProjection z) (hzm : z ∈ M) (hc : ∀ x ∈ M, z*x=x*z) :
    E M (z*e) (z*f) := by
  obtain ⟨w,hw,hi,hf⟩ := h
  have hs : star (z*w)=z*star w := by rw [star_mul,sa hz,← hc _ (star_mem hw)]
  exact ⟨z*w,mul_mem hzm hw,by rw [hs,corner_mul hz (hc _ (star_mem hw)),hi],by rw [hs,corner_mul hz (hc _ hw),hf]⟩

set_option maxHeartbeats 500000 in
lemma solve_commuting {e f : B H} (he : IsStarProjection e) (hf : IsStarProjection f)
    (hem : e ∈ M) (hfm : f ∈ M) (hef : e*f=f*e) (hE : E M e f) : Sol M e f := by
  let a := e*(1-f)
  let b := (1-e)*f
  have ha : IsStarProjection a := he.mul hf.one_sub (show e*(1-f)=(1-f)*e by noncomm_ring [hef])
  have hb : IsStarProjection b := he.one_sub.mul hf (show (1-e)*f=f*(1-e) by noncomm_ring [hef])
  have ham : a ∈ M := mul_mem hem (sub_mem (one_mem M) hfm)
  have hbm : b ∈ M := mul_mem (sub_mem (one_mem M) hem) hfm
  have hal : a ≤ e := (ha.le_iff_mul_eq_right he).mpr (by unfold a; rw [← mul_assoc,idp he])
  have hbe : b*e=0 := by unfold b; rw [mul_assoc,← hef,← mul_assoc,he.one_sub_mul_self,zero_mul]
  obtain ⟨v,hv⟩ := Part.extendMax ha hb ham hbm
  let p := v.ini
  let q := v.fin
  have hp := v.ip
  have hq := v.fp
  have ple : p ≤ e := v.il.trans hal
  have hqe : q*e=0 := by
    calc q*e=q*b*e := by rw [leftLe hq hb (v.fl hb)]
         _=0 := by rw [mul_assoc,hbe,mul_zero]
  have hqp : q*p=0 := by
    calc q*p=q*(e*p) := by rw [rightLe hp he ple]
         _=0 := by rw [← mul_assoc,hqe,zero_mul]
  obtain ⟨u,hu,hup,hfix⟩ := swap v.mem hp hq (adj0 hq hp hqp) rfl rfl
  have hr : IsStarProjection (e-p) := hp.sub_of_mul_eq_right he (rightLe hp he ple)
  have hfix' : ad u (e-p)=e-p := hfix _ hr (by rw [mul_sub,leftLe hp he ple,idp hp,sub_self])
    (by rw [mul_sub,hqe,hqp,sub_zero])
  let e' := ad u e
  have he'p : IsStarProjection e' := ad_proj hu.2.1 he
  have he'm : e' ∈ M := ad_mem hu.1 hem
  have hE' : E M e' f := hE.move hu
  have he'e : e'=e-p+q := by
    calc ad u e=ad u (p+(e-p)) := congrArg (ad u) (by abel)
         _=e-p+q := by rw [ad_add,hup,hfix']; abel
  have ham' : a-p ∈ M := sub_mem ham (mul_mem (star_mem v.mem) v.mem)
  have hb' : IsStarProjection (b-q) := hq.sub_of_mul_eq_right hb (rightLe hq hb (v.fl hb))
  have ha' : IsStarProjection (a-p) := hp.sub_of_mul_eq_right ha (rightLe hp ha v.il)
  obtain ⟨z,hz,hzm,hzc,hza,hbz⟩ := central_sep ham' hv
  have hzb := adj0 hb' hz hbz
  let k := (1 : B H)-z
  have hk : IsStarProjection k := hz.one_sub
  have hkm : k ∈ M := sub_mem (one_mem M) hzm
  have hkc (x : B H) (hx : x ∈ M) : k*x=x*k := by unfold k; noncomm_ring [hzc x hx]
  have hdiff : e'-f=(a-p)-(b-q) := by rw [he'e]; unfold a b; noncomm_ring [hef]
  have hed : z*f ≤ z*e' := by
    apply sub_nonneg.mp
    rw [← mul_sub,hdiff,mul_sub,hza,hzb,sub_zero]
    exact ha'.nonneg
  have hfd : k*e' ≤ k*f := by
    apply sub_nonneg.mp
    have ha0 : k*(a-p)=0 := by unfold k; rw [sub_mul,one_mul,hza,sub_self]
    have hb0 : k*(b-q)=b-q := by unfold k; rw [sub_mul,one_mul,hzb,sub_zero]
    rw [← mul_sub,← neg_sub e' f,mul_neg,hdiff,mul_sub,ha0,hb0,zero_sub,neg_neg]
    exact hb'.nonneg
  apply Sol.undo hu
  apply patch hz hzm hzc
  · exact nested (hz.mul he'p (hzc _ he'm)) (hz.mul hf (hzc _ hfm)) hed
      (mul_mem hzm he'm) (mul_mem hzm hfm) (hE'.cut hz hzm hzc)
  · exact (nested (hk.mul hf (hkc _ hfm)) (hk.mul he'p (hkc _ he'm)) hfd
      (mul_mem hkm hfm) (mul_mem hkm he'm) ((hE'.cut hk hkm hkc).symm)).symm

lemma support_comm {x r s : B H} (hr : IsStarProjection r) (h : r*x=x*s) : r*support x=support x*r := by
  have hh : r*x=(support x*r)*x := by rw [mul_assoc,h,← mul_assoc,support_mul]
  have hp := support_proj x
  have hh' := support_cancel x _ _ hh
  have hh'' : support x*r=(support x*r)*support x := by
    simpa only [star_mul,sa hp,sa hr,mul_assoc] using congrArg star hh'
  exact hh'.trans hh''.symm

set_option maxHeartbeats 500000 in
lemma commute_by_unitary {e f : B H} (he : IsStarProjection e) (hf : IsStarProjection f) (hem : e ∈ M) (hfm : f ∈ M) :
    ∃ u, U M u ∧ ad u e*f=f*ad u e := by
  let x := e+f-1
  have hxm : x ∈ M := sub_mem (add_mem hem hfm) (one_mem M)
  have sx : star x=x := by simp only [x,star_sub,star_add,sa he,sa hf,star_one]
  have xe : x*e=f*x := by unfold x; noncomm_ring [idp he,idp hf]
  have xf : x*f=e*x := by unfold x; noncomm_ring [idp he,idp hf]
  let p := support x
  have hp : IsStarProjection p := support_proj x
  have ep : e*p=p*e := support_comm he xf.symm
  have fp : f*p=p*f := support_comm hf xe.symm
  obtain ⟨w,hwm,hwb,hi,hfin,hsup⟩ := polar hxm
  rw [sx] at hwb hi hsup
  change star w*w=p at hi
  change w*star w=p at hfin
  let b := CFC.sqrt (x*x)
  have hbe : Commute b e := sqrt_comm (show Commute (x*x) e from by
    show (x*x)*e=e*(x*x)
    rw [mul_assoc,xe,← mul_assoc,xf,mul_assoc])
  have hwE : w*e=f*w := by
    have h : (w*e)*b=(f*w)*b := by rw [mul_assoc,← hbe.eq,← mul_assoc,hwb,xe,mul_assoc,hwb]
    have hh := support_cancel b _ _ h
    rw [hsup] at hh
    change (w*e)*p=(f*w)*p at hh
    simpa only [mul_assoc,ep,← mul_assoc w p,part_right hp hi] using hh
  let k := (1 : B H)-p
  let u := w+k
  have hk : IsStarProjection k := hp.one_sub
  have ek : e*k=k*e := by unfold k; noncomm_ring [ep]
  obtain ⟨hiu,hfu,_⟩ := extend_iso hp hp le_rfl hi hfin
  have hu : U M u := ⟨add_mem hwm (sub_mem (one_mem M) (support_mem hxm)),hiu,by
    change u*star u=p+k at hfu
    rw [hfu]; unfold k; abel⟩
  have hxk : x*k=0 := by
    have hh : x*p=x := by
      change x*support x=x
      simpa only [star_mul,sx,sa (support_proj x)] using congrArg star (support_mul x)
    unfold k; rw [mul_sub,mul_one,hh,sub_self]
  have hek : e*k=k-f*k := by
    change (e+f-1)*k=0 at hxk
    rw [sub_mul,add_mul,one_mul,sub_eq_zero] at hxk
    exact (eq_sub_iff_add_eq).mpr hxk
  have hfe : f*(e*k)=0 := by rw [hek,mul_sub,← mul_assoc,idp hf,sub_self]
  have hef : (e*k)*f=0 := by simpa only [star_mul,sa he,sa hf,sa hk,← ek,star_zero] using congrArg star hfe
  have wk : w*k=0 := by unfold k; rw [mul_sub,mul_one,part_right hp hi,sub_self]
  have kstar : k*star w=0 := by simpa only [star_mul,sa hk,star_zero] using congrArg star wk
  have hez : w*(e*k)=0 := by rw [ek,← mul_assoc,wk,zero_mul]
  have hze : k*(e*star w)=0 := by rw [← mul_assoc,← ek,mul_assoc,kstar,mul_zero]
  have hkk : k*(e*k)=e*k := by rw [← mul_assoc,← ek,mul_assoc,idp hk]
  have hwe : w*(e*star w)=f*p := by rw [← mul_assoc,hwE,mul_assoc,hfin]
  have hform : ad u e=f*p+e*k := by unfold ad u; noncomm_ring [star_add,sa hk,hwe,hez,hze,hkk]
  refine ⟨u,hu,?_⟩
  rw [hform,add_mul,mul_add,hef,hfe,add_zero,add_zero,mul_assoc,← fp]

end OMA.MvN

open OMA.MvN in
theorem OMA.solution : type_of% @OMA.S_mo_304233.main := by
  intro H _ _ _ M e f he hf hv
  let A := ↥M.toStarSubalgebra
  have he' : IsStarProjection (e : B H) := isStarProjection_iff'.mpr
    ⟨congrArg Subtype.val he.isIdempotentElem.eq,congrArg Subtype.val he.isSelfAdjoint.star_eq⟩
  have hf' : IsStarProjection (f : B H) := isStarProjection_iff'.mpr
    ⟨congrArg Subtype.val hf.isIdempotentElem.eq,congrArg Subtype.val hf.isSelfAdjoint.star_eq⟩
  have heq : E M (e : B H) (f : B H) := by
    obtain ⟨v,a,b⟩ := hv
    exact ⟨v,v.property,congrArg Subtype.val a,congrArg Subtype.val b⟩
  obtain ⟨u,hu,hcomm⟩ := commute_by_unitary he' hf' e.property f.property
  obtain ⟨a,b,c,d,v,w,ha,hb,hc,hd,hv,hw,pa,pb,pc,pd,hab,hcd,hea,hfd,hva,hwb⟩ :=
    Sol.undo hu (solve_commuting (ad_proj hu.2.1 he') hf' (ad_mem hu.1 e.property) f.property hcomm (heq.move hu))
  have liftU (v : B H) (hv : U M v) : ∃ V : unitary A, ((V : A) : B H)=star v := by
    refine ⟨⟨⟨star v,star_mem hv.1⟩,?_,?_⟩,rfl⟩
    · apply Subtype.ext
      change star (star v)*star v=1
      simpa only [star_star] using hv.2.2
    · apply Subtype.ext
      change star v*star (star v)=1
      simpa only [star_star] using hv.2.1
  obtain ⟨V,hV⟩ := liftU v hv
  obtain ⟨W,hW⟩ := liftU w hw
  have liftP (x : A) (hx : IsStarProjection (x : B H)) : IsStarProjection x :=
    isStarProjection_iff'.mpr ⟨Subtype.ext (idp hx),Subtype.ext (sa hx)⟩
  refine ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩,V,W,liftP _ pa,liftP _ pb,liftP _ pc,liftP _ pd,
    Subtype.ext hab,Subtype.ext hcd,Subtype.ext hea,Subtype.ext hfd,?_,?_⟩
  · apply Subtype.ext
    change star ((V : A) : B H)*a*((V : A) : B H)=c
    rw [hV,star_star]
    exact hva
  · apply Subtype.ext
    change star ((W : A) : B H)*b*((W : A) : B H)=d
    rw [hW,star_star]
    exact hwb