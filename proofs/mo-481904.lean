import OMAStatements.S_mo_481904

open OMA.S_mo_481904
open Set Function TopologicalSpace
open scoped Topology

namespace OMA.P_mo_481904

universe u v

lemma face_iff {A : Type*} (s : Finset A) (x : A → ℝ) :
    x ∈ faceSimplex s ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i ∈ s, x i) = 1 ∧ ∀ i ∉ s, x i = 0 := by
  classical
  unfold faceSimplex
  constructor
  · apply convexHull_min
    · rintro _ ⟨i, hi, rfl⟩
      simp only [Finset.mem_coe] at hi
      refine ⟨fun j => ?_, ?_, fun j hj => ?_⟩
      · by_cases h : i = j <;> simp [Pi.single_apply, h]
      · rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_apply, Ne.symm hj]
        · simp [hi]
      · have h : i ≠ j := fun e => hj (e ▸ hi)
        simp [Pi.single_apply, h]
    · intro x hx y hy a b ha hb hab
      refine ⟨fun i => add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
      · simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hx.2.1, hy.2.1, hab]
      · intro i hi
        simp [hx.2.2 i hi, hy.2.2 i hi]
  · rintro ⟨hn, hs, hz⟩
    have h := s.centerMass_mem_convexHull (w := x) (z := fun i => Pi.single i (1 : ℝ))
      (fun i _ => hn i) (by rw [hs]; norm_num)
      (fun i hi => mem_image_of_mem _ hi)
    rw [Finset.centerMass_eq_of_sum_1 _ _ hs] at h
    convert h using 1
    ext i
    rw [Finset.sum_apply]
    by_cases hi : i ∈ s
    · rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Pi.single_apply, Ne.symm hj]
      · simp [hi]
    · rw [hz i hi]
      symm
      apply Finset.sum_eq_zero
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      simp [Pi.single_apply, hji]

lemma all_faces_cont {A : Type*} {B : Type*} [TopologicalSpace B]
    (K : PreAbstractSimplicialComplex A) (g : ↥(realization K) → B) :
    @Continuous _ _ (realizationTopology K) _ g ↔
      ∀ s : ↥K.faces, Continuous (g ∘ Set.inclusion
        (Set.subset_iUnion (fun t : ↥K.faces => faceSimplex t.val) s)) := by
  unfold realizationTopology
  rw [continuous_iSup_dom]
  exact forall_congr' fun _ => continuous_coinduced_dom

noncomputable def height (t : ℝ) : ℝ := min t (min (max 0 (1 / 2 - t)) (1 - t))

lemma height_cont : Continuous height := by unfold height; fun_prop

lemma height_nonneg {t : ℝ} (h₀ : 0 ≤ t) (h₁ : t ≤ 1) : 0 ≤ height t := by
  unfold height
  positivity

lemma height_bounds {t : ℝ} (h : 0 ≤ height t) : t ∈ Icc (0 : ℝ) 1 := by
  unfold height at h
  simp only [le_min_iff] at h
  exact ⟨h.1, by linarith [h.2.2]⟩

noncomputable def point (t y : ℝ) (hy : 0 ≤ y) : EuclideanHalfSpace 2 :=
  ⟨WithLp.toLp 2 ![y, t], by simpa using hy⟩

lemma point_cont {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, 0 ≤ g t) : Continuous (fun t => point (f t) (g t) (h t)) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact hg
  · exact hf

end OMA.P_mo_481904

open OMA.P_mo_481904

universe u v

set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481904.main) := by
  classical
  intro H
  let A := ULift.{_} Bool
  let X := ULift.{_} (EuclideanHalfSpace 2)
  letI : T2Space (EuclideanHalfSpace 2) := inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  letI : SecondCountableTopology (EuclideanHalfSpace 2) := inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  letI : T2Space X := Homeomorph.ulift.symm.t2Space
  letI : SecondCountableTopology X := Homeomorph.ulift.secondCountableTopology
  letI : ConnectedSpace X := Homeomorph.ulift.connectedSpace_iff.mpr inferInstance
  letI : ChartedSpace (EuclideanHalfSpace 2) X := Homeomorph.ulift.symm.chartedSpace
  have H' := H X A
  let a : A := ⟨false⟩
  let b : A := ⟨true⟩
  have hab : a ≠ b := by
    intro h
    exact Bool.noConfusion (congrArg ULift.down h)
  have huniv : (Finset.univ : Finset A) = {a,b} := by
    ext i; rcases i with ⟨i⟩; cases i <;> simp [a,b]
  let K : PreAbstractSimplicialComplex A := ⊤
  have hu : (Finset.univ : Finset A) ∈ K.faces := by change Finset.univ.Nonempty; exact Finset.univ_nonempty
  have hr : realization K = faceSimplex Finset.univ := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨s, hs⟩ := mem_iUnion.mp hx
      exact convexHull_mono (image_mono (by simp)) hs
    · exact subset_iUnion (fun t : ↥K.faces => faceSimplex t.val) ⟨_, hu⟩
  have coords (x : ↥(realization K)) : 0 ≤ x.val a ∧ 0 ≤ x.val b ∧ x.val a + x.val b = 1 := by
    have h := (face_iff _ _).mp (hr.le x.property)
    refine ⟨h.1 a, h.1 b, ?_⟩
    simpa [huniv, hab] using h.2.1
  letI : TopologicalSpace ↥(realization K) := realizationTopology K
  let f : ↥(realization K) → X := fun x =>
    ⟨point (x.val b) (height (x.val b))
      (height_nonneg (coords x).2.1 (by linarith [(coords x).1, (coords x).2.2]))⟩
  have fc : Continuous f := by
    apply (all_faces_cont K f).mpr
    intro s
    apply Homeomorph.ulift.symm.continuous.comp
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp 2 _).comp
    apply continuous_pi
    intro i
    have hc : Continuous (fun x : ↥(faceSimplex s.val) => x.val b) :=
      (continuous_apply b).comp continuous_subtype_val
    fin_cases i
    · exact height_cont.comp hc
    · exact hc
  have fi : Injective f := by
    intro x y h
    have e : x.val b = y.val b := congrArg (fun z : X => z.down.val 1) h
    apply Subtype.ext
    funext i
    rcases i with ⟨i⟩
    cases i
    · change x.val a = y.val a
      linarith [(coords x).2.2, (coords y).2.2]
    · exact e
  have fk : IsCompact (realization K) := by
    rw [hr]
    exact (Set.Finite.image _ (Finset.finite_toSet _)).isCompact_convexHull ℝ
  haveI : CompactSpace ↥(realization K) := by
    have h : @Continuous _ _ (inferInstance : TopologicalSpace ↥(faceSimplex (Finset.univ : Finset A))) _ 
        (Set.inclusion (hr.ge)) := (all_faces_cont K id).mp continuous_id ⟨_, hu⟩
    haveI : CompactSpace ↥(faceSimplex (Finset.univ : Finset A)) := isCompact_iff_compactSpace.mp (by rw [← hr]; exact fk)
    refine Function.Surjective.compactSpace h ?_
    intro x
    exact ⟨⟨x.val, hr.le x.property⟩, rfl⟩
  obtain ⟨W, L, hl, F, he⟩ := H' K (Set.toFinite _) f ( (fc.isClosedEmbedding fi).isEmbedding )
  letI : TopologicalSpace ↥(realization L) := realizationTopology L
  let g : X → ℝ := fun z => z.down.val 0 - height (z.down.val 1)
  have gc : Continuous g := by
    have h : Continuous (fun z : X => z.down.val) := continuous_subtype_val.comp Homeomorph.ulift.continuous
    have h0 : Continuous (fun z : X => z.down.val 0) := by
      exact Continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0) h
    have h1 : Continuous (fun z : X => z.down.val 1) := by
      exact Continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1) h
    exact h0.sub (height_cont.comp h1)
  let mk (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ↥(realization K) :=
    ⟨fun i => if i = b then t else 1-t, by
      rw [hr, face_iff]
      refine ⟨fun i => ?_, ?_, by simp⟩
      · split <;> linarith [ht.1, ht.2]
      · simp [huniv, hab] <;> ring⟩
  have zero_range (z : X) (hz : g z = 0) : ∃ x, f x = z := by
    have hh : height (z.down.val 1) = z.down.val 0 := by dsimp [g] at hz; linarith
    refine ⟨mk _ (height_bounds (hh.symm ▸ z.down.property)), ?_⟩
    apply ULift.ext
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [f, mk, point, hh]
  let p := mk (1/4) (by norm_num)
  let q := mk (3/4) (by norm_num)
  obtain ⟨P, hP, hFP⟩ := he p
  obtain ⟨Q, hQ, hFQ⟩ := he q
  have coordc (i : A ⊕ W) : Continuous (fun x : ↥(realization L) => x.val i) :=
    (all_faces_cont L _).mpr fun _ => (continuous_apply i).comp continuous_subtype_val
  let O : Set X := {z | 0 < (F.symm z).val (.inl a) ∧ 0 < (F.symm z).val (.inl b)}
  have ho : IsOpen O := (isOpen_lt continuous_const ((coordc _).comp F.symm.continuous)).inter
    (isOpen_lt continuous_const ((coordc _).comp F.symm.continuous))
  have hpO : f p ∈ O := by
    simp only [O, mem_setOf_eq, ← hFP, F.symm_apply_apply, hP]
    norm_num [p, mk, hab]
  let path : ℝ → X := fun t => ⟨point (1/4) (max 0 t) (le_max_left _ _)⟩
  have hcpath : Continuous path := Homeomorph.ulift.symm.continuous.comp
    (point_cont continuous_const (continuous_const.max continuous_id) _)
  have hpath : path (1/4) = f p := by
    apply ULift.ext; apply Subtype.ext
    ext i; fin_cases i <;> norm_num [path, f, p, mk, point, height]
  have hn : (path ⁻¹' O) ∈ 𝓝 (1/4 : ℝ) := (ho.preimage hcpath).mem_nhds (by
    change path (1/4) ∈ O
    rw [hpath]
    exact hpO)
  have hclp : (1/4 : ℝ) ∈ closure (Iio (1/4 : ℝ)) := by simp [closure_Iio]
  obtain ⟨t, htO, ht⟩ := mem_closure_iff_nhds.mp hclp _ hn
  let Z := F.symm (path t)
  have hneg : g (F Z) < 0 := by
    simp only [Z, F.apply_symm_apply]
    change max 0 t - height (1/4) < 0
    have hval : height (1/4) = 1/4 := by norm_num [height]
    rw [hval]
    have ht' : t < (1/4 : ℝ) := ht
    have hm := max_lt (show (0:ℝ) < 1/4 by norm_num) ht'
    linarith only [hm]
  obtain ⟨s, hs⟩ := mem_iUnion.mp Z.property
  have hzs := (face_iff _ _).mp hs
  have hzO : 0 < Z.val (.inl a) ∧ 0 < Z.val (.inl b) := htO
  have ha : Sum.inl a ∈ s.val := by by_contra h; have := hzs.2.2 _ h; linarith [hzO.1]
  have hb : Sum.inl b ∈ s.val := by by_contra h; have := hzs.2.2 _ h; linarith [hzO.2]
  have hqs : Q.val ∈ faceSimplex s.val := by
    apply (face_iff _ _).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro i; rw [hQ]; cases i <;> simp [q,mk] <;> split <;> norm_num
    · rw [hQ]
      have hsub : ({Sum.inl a, Sum.inl b} : Finset (A ⊕ W)) ⊆ s.val := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      rw [← Finset.sum_subset hsub]
      · norm_num [q,mk,hab]
      · intro i _ hi
        rcases i with i|i
        · rcases i with ⟨i⟩; cases i
          · exact (hi (Finset.mem_insert_self _ _)).elim
          · exact (hi (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
        · rfl
    · intro i hi
      rw [hQ]
      rcases i with i|i
      · rcases i with ⟨i⟩; cases i <;> simp_all [a,b]
      · rfl
  have hex : ∃ w : W, Z.val (.inr w) ≠ 0 := by
    by_contra! hh
    have hsum : Z.val (.inl a) + Z.val (.inl b) = 1 := by
      rw [← hzs.2.1]
      have hsub : ({Sum.inl a, Sum.inl b} : Finset (A ⊕ W)) ⊆ s.val := Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
      rw [← Finset.sum_subset hsub]
      · simp [hab]
      · intro i _ hi
        rcases i with i|i
        · rcases i with ⟨i⟩; cases i
          · exact (hi (Finset.mem_insert_self _ _)).elim
          · exact (hi (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).elim
        · exact hh i
    let x := mk (Z.val (.inl b)) ⟨hzO.2.le, by linarith [hzO.1]⟩
    obtain ⟨Y,hY,hFY⟩ := he x
    have e : Y = Z := by
      apply Subtype.ext; rw [hY]; funext i
      rcases i with i|i
      · rcases i with ⟨i⟩; cases i
        · change (if a = b then Z.val (.inl b) else 1 - Z.val (.inl b)) = Z.val (.inl a)
          rw [if_neg hab]; linarith only [hsum]
        · change (if b = b then Z.val (.inl b) else 1 - Z.val (.inl b)) = Z.val (.inl b)
          rw [if_pos rfl]
      · exact (hh i).symm
    have : g (F Z) = 0 := by rw [← e, hFY]; simp [g,f,point]
    linarith
  obtain ⟨w, hw⟩ := hex
  let j : Icc (0 : ℝ) 1 → ↥(faceSimplex s.val) := fun t =>
    ⟨(1-t.val) • Q.val + t.val • Z.val, (convex_convexHull _ _) hqs hs
      (by linarith [t.property.2]) t.property.1 (by ring)⟩
  have jc : Continuous j := by
    apply Continuous.subtype_mk
    fun_prop
  let k : Icc (0 : ℝ) 1 → X := F ∘ Set.inclusion (subset_iUnion (fun t : ↥L.faces => faceSimplex t.val) s) ∘ j
  have kc : Continuous k := ((all_faces_cont L F).mp F.continuous s).comp jc
  let endp : Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  have hk0 : k endp = f q := by
    rw [← hFQ]
    unfold k
    simp only [Function.comp_apply]
    apply congrArg F
    apply Subtype.ext
    simp [j,endp]
  have hnear : {t | (k t).down.val 1 > 1/2} ∈ 𝓝 endp := by
    have h : Continuous (fun z : X => z.down.val) := continuous_subtype_val.comp Homeomorph.ulift.continuous
    have h1 : Continuous (fun z : X => z.down.val 1) := by
      exact Continuous.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1) h
    exact (isOpen_lt continuous_const (h1.comp kc)).mem_nhds (by
      change (1/2 : ℝ) < (k endp).down.val 1
      rw [hk0]; norm_num [f,q,mk,point])
  have hall (t : Icc (0 : ℝ) 1) (ht : t.val ≠ 0) : g (k t) ≠ 0 := by
    intro hz
    obtain ⟨x,hx⟩ := zero_range _ hz
    obtain ⟨Y,hY,hFY⟩ := he x
    have ee : Y = Set.inclusion (subset_iUnion (fun t : ↥L.faces => faceSimplex t.val) s) (j t) :=
      F.injective (hFY.trans hx)
    have := congrArg (fun z : ↥(realization L) => z.val (.inr w)) ee
    simp [hY,j,hQ,ht,hw] at this
  have hpos : ∃ t : Icc (0 : ℝ) 1, t.val ≠ 0 ∧ 0 < g (k t) := by
    have hcl : endp ∈ closure {t : Icc (0 : ℝ) 1 | t.val ≠ 0} := by
      rw [closure_subtype]
      have e : Subtype.val '' {t : Icc (0 : ℝ) 1 | t.val ≠ 0} = Ioc 0 1 := by
        ext x; constructor
        · rintro ⟨y,hy,rfl⟩
          exact ⟨lt_of_le_of_ne y.property.1 (Ne.symm hy),y.property.2⟩
        · rintro ⟨hy,hz⟩
          exact ⟨⟨x,hy.le,hz⟩,ne_of_gt hy,rfl⟩
      rw [e, closure_Ioc (by norm_num : (0:ℝ) ≠ 1)]
      simp [endp]
    obtain ⟨t,htn,ht⟩ := mem_closure_iff_nhds.mp hcl _ hnear
    change (1/2 : ℝ) < (k t).down.val 1 at htn
    refine ⟨t,ht,lt_of_le_of_ne ?_ (Ne.symm (hall t ht))⟩
    dsimp [g]
    have h := (k t).down.property
    have hh : height ((k t).down.val 1) ≤ 0 := by
      unfold height
      exact (min_le_right _ _).trans ((min_le_left _ _).trans (max_le (by norm_num) (by linarith)))
    linarith
  obtain ⟨t,ht,hgt⟩ := hpos
  let last : Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  have hk1 : k last = F Z := by
    unfold k
    simp only [Function.comp_apply]
    apply congrArg F
    apply Subtype.ext
    simp [j,last]
  have hcont : ContinuousOn (g ∘ k) (Icc t last) := (gc.comp kc).continuousOn
  obtain ⟨r,hr,hzr⟩ := intermediate_value_Icc'
    (show t ≤ last from t.property.2) hcont
    (show (0:ℝ) ∈ Icc (g (k last)) (g (k t)) from ⟨by rw [hk1]; exact hneg.le, hgt.le⟩)
  exact hall r (by have := hr.1; change t.val ≤ r.val at this; linarith [t.property.1, lt_of_le_of_ne t.property.1 (Ne.symm ht)]) hzr
