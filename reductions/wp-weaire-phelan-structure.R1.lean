import OMAStatements.S_wp_weaire_phelan_structure

/-! For finite interface cost the walls are volume-null. Period translations,
a cyclic permutation and a translated transposition reduce the volume checks
to two representatives. No smoothness of the deformation is assumed. -/
namespace OMA.R_wp_weaire_phelan_structure_R1
open OMA.S_wp_weaire_phelan_structure MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

theorem motifFinite : motif.Finite := by
  unfold motif
  simp

theorem siteFacts : sites.Countable ∧ IsClosed sites ∧ sites.Nonempty := by
  let T := fun (q : Space) (z : Fin 3 → ℤ) =>
    (WithLp.toLp 2 (fun i => q i + 2 * (z i : ℝ)) : Space)
  refine ⟨?_,?_,?_⟩
  · apply (motifFinite.countable.biUnion (fun q _ => countable_range (T q))).mono
    rintro x ⟨q,hq,z,h⟩
    exact mem_biUnion hq ⟨z,by ext i; exact (h i).symm⟩
  · have eq : sites = ⋃ q ∈ motif, ⋂ i : Fin 3,
        (fun x : Space => (x i - q i) / 2) ⁻¹' range ((↑) : ℤ → ℝ) := by
      ext x
      simp only [sites,mem_ofPred_eq,mem_iUnion,mem_iInter,mem_preimage,mem_range]
      constructor
      · rintro ⟨q,hq,z,h⟩
        exact ⟨q,hq,fun i => ⟨z i,by rw [h]; ring⟩⟩
      · rintro ⟨q,hq,h⟩
        choose z hz using h
        exact ⟨q,hq,z,fun i => by linarith [hz i]⟩
    rw [eq]
    exact motifFinite.isClosed_biUnion (fun q _ => isClosed_iInter fun i =>
      Real.isClosedEmbedding_intCast.isClosed_range.preimage (by fun_prop))
  · exact ⟨point 0 0 0,point 0 0 0,by simp [motif],fun _ => 0,by simp⟩

theorem chamberClosed (p : Space) : IsClosed (chamber p) := by
  simp only [chamber,ofPred_forall]
  exact isClosed_iInter (fun q => isClosed_iInter (fun _ => isClosed_le (by fun_prop) (by fun_prop)))

theorem boundary {p q x : Space} (hp : p ∈ sites) (hq : q ∈ sites) (hne : p ≠ q)
    (hx : x ∈ chamber p) (hy : x ∈ chamber q) : x ∈ frontier (chamber p) := by
  have le (y : Space) (h : y ∈ chamber p) :
      2 * inner ℝ y (q-p) ≤ ‖q‖^2 - ‖p‖^2 := by
    have hk := pow_le_pow_left₀ dist_nonneg (h q hq) 2
    rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real] at hk
    rw [inner_sub_right]
    linarith
  have rev := pow_le_pow_left₀ dist_nonneg (hy p hp) 2
  rw [dist_eq_norm,dist_eq_norm,norm_sub_sq_real,norm_sub_sq_real] at rev
  refine ⟨subset_closure hx,?_⟩
  intro hi
  have hc : Continuous (fun t : ℝ => x + t • (q-p)) := by fun_prop
  have H := hc.continuousAt (x := 0)
  have hu : ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • (q-p) ∈ chamber p :=
    (H.mono_left nhdsWithin_le_nhds).eventually (by simpa using mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨t,ht,h⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Ioi 0).and hu).exists
  have h' := le _ h
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,inner_sub_right] at h'
  have ht' : 0 < t := ht
  linarith [mul_pos ht' (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)))]

theorem wallNull {cells : Set (Set Space)} (hc : cost cells < ∞) :
    volume (⋃ C ∈ cells, frontier C) = 0 := by
  let W := ⋃ C ∈ cells, frontier C
  let B := fun n : ℕ => Metric.ball (0 : Space) (n+1 : ℝ)
  have he : ∀ᶠ n in atTop, Measure.hausdorffMeasure 2 (B n ∩ W) / volume (B n) < ∞ :=
    eventually_lt_of_limsup_lt hc
  have null (m : ℕ) : volume (Metric.ball (0 : Space) (m:ℝ) ∩ W) = 0 := by
    obtain ⟨n,h,hm⟩ := (he.and (eventually_ge_atTop m)).exists
    have hf : Measure.hausdorffMeasure 2 (B n ∩ W) ≠ ∞ := by
      intro ht
      rw [ht, ENNReal.top_div_of_ne_top measure_ball_lt_top.ne] at h
      exact lt_irrefl _ h
    have hdim : (2:ℝ) < (Module.finrank ℝ Space : ℝ) := by
      norm_num [Space]
    have hzero := (Measure.hausdorffMeasure_zero_or_top hdim (B n ∩ W)).resolve_right hf
    have hn := Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure Space) _ hzero
    exact measure_mono_null (inter_subset_inter (Metric.ball_subset_ball (by exact le_trans (Nat.cast_le.mpr hm) (by linarith : (n:ℝ) ≤ n+1))) (Subset.refl _)) hn
  have eq : W = ⋃ m : ℕ, Metric.ball (0 : Space) (m:ℝ) ∩ W := by
    rw [← iUnion_inter, Metric.iUnion_ball_nat, univ_inter]
  change volume W = 0
  rw [eq]
  exact measure_iUnion_null null

theorem shiftEqual (h : Space ≃ₜ Space)
    (sym : ∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, h (g x) = g (h x))
    (p q : Space) (z : Fin 3 → ℤ) (hz : ∀ i, p i = q i + 2 * (z i : ℝ)) :
    volume (h '' chamber p) = volume (h '' chamber q) := by
  let v : Space := WithLp.toLp 2 (fun i => 2 * (z i : ℝ))
  let g : Space ≃ᵢ Space := IsometryEquiv.constVAdd (X := Space) v
  have eval (x : Space) (i : Fin 3) : g x i = 2 * (z i : ℝ) + x i := rfl
  have perm : g '' sites = sites := by
    apply Subset.antisymm
    · rintro _ ⟨x,⟨a,ha,w,hw⟩,rfl⟩
      refine ⟨a,ha,fun i => w i + z i,fun i => ?_⟩
      rw [eval,hw,Int.cast_add]; ring
    · rintro x ⟨a,ha,w,hw⟩
      refine ⟨x-v,⟨a,ha,fun i => w i - z i,fun i => ?_⟩,?_⟩
      · change x i - 2 * (z i : ℝ) = _
        rw [hw,Int.cast_sub]; ring
      · change v + (x-v) = x
        abel
  have ep : p = g q := by ext i; rw [hz,eval,add_comm]
  have ch : chamber p = g '' chamber q := by
    rw [ep]
    ext y
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [g.injective.mem_set_image]
    constructor
    · intro hx r hr
      simpa only [g.dist_eq] using hx (g r) (perm ▸ mem_image_of_mem g hr)
    · intro hx r hr
      rw [← perm] at hr
      obtain ⟨s,hs,rfl⟩ := hr
      simpa only [g.dist_eq] using hx s hs
  have eq : h '' chamber p = (fun x => -v+x) ⁻¹' (h '' chamber q) := by
    rw [ch,image_image]
    ext x
    simp only [mem_image,mem_preimage,sym g perm]
    exact exists_congr fun y => and_congr_right fun _ =>
      (show v + h y = x ↔ h y = -v+x from eq_neg_add_iff_add_eq.symm)
  rw [eq,measure_preimage_add]

theorem symmetricVolume (h : Space ≃ₜ Space)
    (sym : ∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, h (g x) = g (h x))
    (r : Equiv.Perm (Fin 3)) (v : Space)
    (f : Space → Space) (eval : ∀ x i, f x i = v i + x (r i))
    (fw : ∀ q ∈ motif, f q ∈ sites)
    (bw : ∀ q ∈ motif, ∃ p ∈ motif, ∃ w : Fin 3 → ℤ, ∀ i, f p i = q i + 2 * (w i : ℝ))
    (q : Space) : volume (h '' chamber (f q)) = volume (h '' chamber q) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ r.symm
  let g : Space ≃ᵢ Space := L.toIsometryEquiv.trans (IsometryEquiv.constVAdd v)
  have eg : f = g := by funext x; ext i; exact eval x i
  subst f
  have perm : g '' sites = sites := by
    apply Subset.antisymm
    · rintro _ ⟨x,⟨a,ha,z,hz⟩,rfl⟩
      obtain ⟨b,hb,w,hw⟩ := fw a ha
      refine ⟨b,hb,fun i => w i + z (r i),fun i => ?_⟩
      rw [eval,hz,Int.cast_add]
      linarith [eval a i,hw i]
    · rintro y ⟨a,ha,z,hz⟩
      obtain ⟨b,hb,w,hw⟩ := bw a ha
      let u := fun j => z (r.symm j) - w (r.symm j)
      let x : Space := WithLp.toLp 2 (fun j => b j + 2*(u j : ℝ))
      refine ⟨x,⟨b,hb,u,fun _ => rfl⟩,?_⟩
      ext i
      rw [eval,hz]
      change v i + (b (r i) + 2 * (u (r i) : ℝ)) = _
      simp only [u,r.symm_apply_apply,Int.cast_sub]
      linarith [eval b i,hw i]
  have ch : chamber (g q) = g '' chamber q := by
    ext y
    obtain ⟨x,rfl⟩ := g.surjective y
    rw [g.injective.mem_set_image]
    constructor
    · intro hx a ha
      simpa only [g.dist_eq] using hx (g a) (perm ▸ mem_image_of_mem g ha)
    · intro hx a ha
      rw [← perm] at ha
      obtain ⟨s,hs,rfl⟩ := ha
      simpa only [g.dist_eq] using hx s hs
  have eq : h '' chamber (g q) = (fun x => -v+x) ⁻¹' (L '' (h '' chamber q)) := by
    rw [ch,image_image,image_image]
    ext x
    simp only [mem_image,mem_preimage,sym g perm]
    exact exists_congr fun y => and_congr_right fun _ =>
      (show v + L (h y) = x ↔ L (h y) = -v+x from eq_neg_add_iff_add_eq.symm)
  rw [eq,measure_preimage_add]
  rw [show L '' (h '' chamber q) = L.symm ⁻¹' (h '' chamber q) by
    ext y; obtain ⟨x,rfl⟩ := L.surjective y; rw [L.injective.mem_set_image,mem_preimage,L.symm_apply_apply]]
  exact L.symm.measurePreserving.measure_preimage
    (h.isClosedMap _ (chamberClosed q)).measurableSet.nullMeasurableSet

theorem twoVolumes (h : Space ≃ₜ Space)
    (sym : ∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, h (g x) = g (h x))
    (v0 : volume (h '' chamber (point 0 0 0)) = 1)
    (v1 : volume (h '' chamber (point 0 1 (1/2))) = 1) :
    ∀ p ∈ motif, volume (h '' chamber p) = 1 := by
  have last {α : Type} (a b c : α) : ![a,b,c] (2 : Fin 3) = c := rfl
  let V := fun p => volume (h '' chamber p)
  let R := fun x : Space => point (x 1) (x 2) (x 0)
  let F := fun x : Space => point (1+x 1) (1+x 0) (1+x 2)
  have rot (q) : V (R q) = V q := by
    apply symmetricVolume h sym (finRotate 3) (point 0 0 0) R _ _ _ q
    · intro x i; fin_cases i <;> simp [R,point,finRotate_apply] <;> rfl
    · intro x hx
      refine ⟨R x,?_,fun _ => 0,by simp⟩
      simp only [motif,mem_insert_iff,mem_singleton_iff] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [R,motif,point]
    · intro x hx
      refine ⟨R (R x),?_,fun _ => 0,?_⟩
      · simp only [motif,mem_insert_iff,mem_singleton_iff] at hx
        rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [R,motif,point]
      · intro i; fin_cases i <;> simp [R,point]
  have fw : ∀ q ∈ motif, F q ∈ sites := by
    intro x hx
    simp only [motif,mem_insert_iff,mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨point 1 1 1,by simp [motif],![0,0,0],by
        intro i; fin_cases i <;> norm_num [F,last,point]⟩
    · exact ⟨point 0 0 0,by simp [motif],![1,1,1],by
        intro i; fin_cases i <;> norm_num [F,last,point]⟩
    · exact ⟨point 0 1 (3/2),by simp [motif],![1,0,0],by
        intro i; fin_cases i <;> norm_num [F,last,point]⟩
    · exact ⟨point 0 1 (1/2),by simp [motif],![1,0,1],by
        intro i; fin_cases i <;> norm_num [F,last,point]⟩
    · exact ⟨point 1 (3/2) 0,by simp [motif],![0,0,1],by
        intro i; fin_cases i <;> norm_num [F,last,point]⟩
    · exact ⟨point 1 (1/2) 0,by simp [motif],![0,1,1],by
        intro i; fin_cases i <;> norm_num [F,last,point]⟩
    · exact ⟨point (3/2) 0 1,by simp [motif],![0,1,0],by
        intro i; fin_cases i <;> norm_num [F,last,point]⟩
    · exact ⟨point (1/2) 0 1,by simp [motif],![1,1,0],by
        intro i; fin_cases i <;> norm_num [F,last,point]⟩
  have flip (q) : V (F q) = V q := by
    apply symmetricVolume h sym (Equiv.swap 0 1) (point 1 1 1) F _ _ _ q
    · intro x i; fin_cases i <;> rfl
    · exact fw
    · intro x hx
      obtain ⟨a,ha,w,hw⟩ := fw x hx
      refine ⟨a,ha,fun i => 1-w (![1,0,2] i),?_⟩
      intro i
      have h0 := hw 0
      have h1 := hw 1
      have h2 := hw 2
      fin_cases i <;> norm_num [F,last,point] at h0 h1 h2 ⊢ <;> linarith! only [h0,h1,h2]
  have a : V (point 1 1 1) = 1 := by
    have eq : F (point 0 0 0) = point 1 1 1 := by ext i; fin_cases i <;> norm_num [F,last,point]
    rw [← eq,flip]; exact v0
  have b : V (point 0 1 (3/2)) = 1 := by
    have eq := shiftEqual h sym (F (point 0 1 (1/2))) (point 0 1 (3/2)) ![1,0,0]
      (by intro i; fin_cases i <;> norm_num [F,last,point])
    exact eq.symm.trans ((flip _).trans v1)
  intro p hp
  simp only [motif,mem_insert_iff,mem_singleton_iff] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact v0
  · exact a
  · exact v1
  · exact b
  · exact (rot (R (point 0 1 (1/2)))).trans ((rot _).trans v1)
  · exact (rot (R (point 0 1 (3/2)))).trans ((rot _).trans b)
  · exact (rot (point 0 1 (1/2))).trans v1
  · exact (rot (point 0 1 (3/2))).trans b

theorem partition (h : Space ≃ₜ Space)
    (sym : ∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, h (g x) = g (h x))
    (v0 : volume (h '' chamber (point 0 0 0)) = 1)
    (v1 : volume (h '' chamber (point 0 1 (1/2))) = 1)
    (cf : cost ((fun p => h '' chamber p) '' sites) < ∞) :
    unitPartition ((fun p => h '' chamber p) '' sites) := by
  refine ⟨siteFacts.1.image _,eq_univ_of_forall ?_,?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := h.surjective y
    obtain ⟨p,hp,he⟩ := siteFacts.2.1.exists_infDist_eq_dist siteFacts.2.2 x
    refine mem_sUnion.mpr ⟨h '' chamber p,mem_image_of_mem _ hp,mem_image_of_mem _ ?_⟩
    intro q hq
    rw [← he]
    exact Metric.infDist_le_dist_of_mem hq
  · rintro _ ⟨p,hp,rfl⟩
    exact ⟨h.isClosedMap _ (chamberClosed p),by
      obtain ⟨q,hq,z,hz⟩ := hp
      exact (shiftEqual h sym p q z hz).trans (twoVolumes h sym v0 v1 q hq)⟩
  · rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hne
    apply measure_mono_null _ (wallNull cf)
    rintro y ⟨⟨x,hx,rfl⟩,hy⟩
    have hxy := h.injective.mem_set_image.mp hy
    have bd := boundary hp hq (fun e => hne (by rw [e])) hx hxy
    apply mem_biUnion (mem_image_of_mem (fun p => h '' chamber p) hp)
    rw [← h.image_frontier]
    exact mem_image_of_mem h bd

/-- Attainment within the symmetric family, testing just two volumes. -/
def H1 : Prop := ∃ h : Space ≃ₜ Space,
  (∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, h (g x) = g (h x)) ∧
  volume (h '' chamber (point 0 0 0)) = 1 ∧
  volume (h '' chamber (point 0 1 (1/2))) = 1 ∧
  cost ((fun p => h '' chamber p) '' sites) < ∞ ∧
  ∀ f : Space ≃ₜ Space,
    (∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, f (g x) = g (f x)) →
    volume (f '' chamber (point 0 0 0)) = 1 →
    volume (f '' chamber (point 0 1 (1/2))) = 1 →
    cost ((fun p => h '' chamber p) '' sites) ≤ cost ((fun p => f '' chamber p) '' sites)

/-- Comparison at strict finite thresholds, without requiring attainment. -/
def H2 : Prop := ∀ cells, unitPartition cells → ∀ r : ℝ≥0, cost cells < r →
  ∃ f : Space ≃ₜ Space,
    (∀ g : Space ≃ᵢ Space, g '' sites = sites → ∀ x, f (g x) = g (f x)) ∧
    volume (f '' chamber (point 0 0 0)) = 1 ∧
    volume (f '' chamber (point 0 1 (1/2))) = 1 ∧
    cost ((fun p => f '' chamber p) '' sites) < r

theorem main : H1 → H2 → type_of% @OMA.S_wp_weaire_phelan_structure.main := by
  rintro ⟨h,sym,v0,v1,hf,hmin⟩ comp
  refine ⟨h,sym,partition h sym v0 v1 hf,?_⟩
  intro cells hc
  by_contra! lt
  obtain ⟨r,hr,hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp lt
  obtain ⟨f,hs,a,b,hcost⟩ := comp cells hc r hr
  exact (not_lt.mpr (hmin f hs a b)) (hcost.trans hlt)

end OMA.R_wp_weaire_phelan_structure_R1
