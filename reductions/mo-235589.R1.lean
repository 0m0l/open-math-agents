import OMAStatements.S_mo_235589

/-!
# MO 235589 reduces to two statements about plane domains

The proof uses the radial geodesic to take an inward point near a point of
the closed ball. Compactness then gives local paths in the closed ball.
A larger open ball supplies the plane chart, and the nested smaller open
disks show that the planar image of the closed ball has connected exterior.
-/

namespace OMA.R_mo_235589_R1


open Set Metric Filter Topology
open scoped unitInterval

variable {X : Type*} [MetricSpace X]

private theorem exists_normalizedPath (hg : OMA.S_mo_235589.IsGeodesicMetric X) (x y : X) :
    ∃ γ : Path x y, ∀ t : unitInterval,
      dist (γ t) x = (t : ℝ) * dist x y ∧
      dist (γ t) y = (1 - (t : ℝ)) * dist x y := by
  obtain ⟨g, hg₀, hg₁, hgisom⟩ := hg x y
  let D := dist x y
  have hD : 0 ≤ D := dist_nonneg
  have h0 : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, hD⟩
  have h1 : D ∈ Icc 0 D := ⟨hD, le_rfl⟩
  have hscale (t : unitInterval) : (t : ℝ) * D ∈ Icc 0 D :=
    ⟨mul_nonneg t.property.1 hD, mul_le_of_le_one_left hD t.property.2⟩
  have hlip : LipschitzOnWith 1 g (Icc 0 D) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    rw [hgisom s hs t ht, Real.dist_eq]
    simp
  let γ : Path x y :=
    { toFun := fun t => g ((t : ℝ) * D)
      continuous_toFun := hlip.continuousOn.comp_continuous
        (continuous_subtype_val.mul continuous_const) hscale
      source' := by simpa using hg₀
      target' := by simpa [D] using hg₁ }
  refine ⟨γ, fun t => ⟨?_, ?_⟩⟩
  · change dist (g ((t : ℝ) * D)) x = (t : ℝ) * D
    rw [← hg₀, hgisom _ (hscale t) _ h0, sub_zero, abs_of_nonneg (hscale t).1]
  · change dist (g ((t : ℝ) * D)) y = (1 - (t : ℝ)) * D
    rw [← hg₁, hgisom _ (hscale t) _ h1, abs_of_nonpos (sub_nonpos.mpr (hscale t).2)]
    ring

private theorem joinedIn_of_dist_add (hg : OMA.S_mo_235589.IsGeodesicMetric X)
    {a p x y : X} {r ε : ℝ} (hr : dist x a + dist x y ≤ r)
    (hε : dist x p + dist x y < ε) :
    JoinedIn (closedBall a r ∩ ball p ε) x y := by
  obtain ⟨γ, hγ⟩ := exists_normalizedPath hg x y
  refine ⟨γ, fun t => ?_⟩
  have hd : dist (γ t) x ≤ dist x y := by
    rw [(hγ t).1]
    exact mul_le_of_le_one_left dist_nonneg t.property.2
  exact ⟨(dist_triangle (γ t) x a).trans (by linarith),
    (dist_triangle (γ t) x p).trans_lt (by linarith)⟩

private theorem retreat (hg : OMA.S_mo_235589.IsGeodesicMetric X)
    {a q : X} {η : ℝ} (hη : 0 ≤ η) (hq : η ≤ dist a q) :
    ∃ z : X, dist z a = dist a q - η ∧ dist z q = η := by
  obtain ⟨g, hg₀, hg₁, hgisom⟩ := hg a q
  let d := dist a q
  have hd : 0 ≤ d := dist_nonneg
  have hmid : d - η ∈ Icc 0 d := ⟨sub_nonneg.mpr hq, sub_le_self _ hη⟩
  refine ⟨g (d - η), ?_, ?_⟩
  · conv_lhs => rw [← hg₀]
    rw [hgisom _ hmid 0 ⟨le_rfl, hd⟩, sub_zero, abs_of_nonneg hmid.1]
  · rw [← hg₁, hgisom _ hmid d ⟨hd, le_rfl⟩, abs_of_nonpos (sub_nonpos.mpr hmid.2)]
    ring

/-- In a compact geodesic metric space, every point of a closed ball has arbitrarily small
relative neighborhoods whose points can be joined to it inside the ball. -/
theorem exists_joinedIn_closedBall_inter_ball [CompactSpace X]
    (hg : OMA.S_mo_235589.IsGeodesicMetric X) {a p : X} {r : ℝ}
    (hp : p ∈ closedBall a r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ closedBall a r, dist q p < δ →
      JoinedIn (closedBall a r ∩ ball p ε) p q := by
  have hpr : dist p a ≤ r := hp
  by_cases hpi : dist p a < r
  · refine ⟨min (r - dist p a) ε, lt_min (sub_pos.mpr hpi) hε, ?_⟩
    intro q hq hd
    rw [lt_min_iff, dist_comm q p] at hd
    apply joinedIn_of_dist_add hg
    · linarith [hd.1]
    · simpa using hd.2
  have hpr_eq : dist p a = r := le_antisymm hpr (le_of_not_gt hpi)
  by_cases hr : 0 < r
  swap
  · refine ⟨ε, hε, fun q hq hdist => ?_⟩
    have hqa : dist q a ≤ r := hq
    have hpa : p = a := dist_eq_zero.mp (le_antisymm (hpr.trans (le_of_not_gt hr)) dist_nonneg)
    have hqa' : q = a := dist_eq_zero.mp (le_antisymm (hqa.trans (le_of_not_gt hr)) dist_nonneg)
    subst p
    subst q
    exact JoinedIn.refl ⟨hp, mem_ball_self hε⟩
  let η := min (r / 4) (ε / 8)
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηr : η ≤ r / 4 := min_le_left _ _
  have hηε : η ≤ ε / 8 := min_le_right _ _
  by_contra! hbad
  have hchoose (n : ℕ) : ∃ q ∈ closedBall a r,
      dist q p < min η (1 / ((n : ℝ) + 1)) ∧
      ¬ JoinedIn (closedBall a r ∩ ball p ε) p q :=
    hbad _ (lt_min hη (by positivity))
  choose q hq hqdist hqbad using hchoose
  have hqconv : Tendsto q atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => (lt_min_iff.mp (hqdist n)).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hret (n : ℕ) : ∃ z : X, dist z a = dist a (q n) - η ∧ dist z (q n) = η := by
    apply retreat hg hη.le
    have ht := dist_triangle p (q n) a
    rw [hpr_eq, dist_comm p (q n), dist_comm (q n) a] at ht
    linarith [(lt_min_iff.mp (hqdist n)).1]
  choose z hza hzq using hret
  obtain ⟨w, _, φ, hφ, hw⟩ :=
    isCompact_univ.isSeqCompact (fun n : ℕ => show z n ∈ (univ : Set X) from mem_univ _)
  have hwa : dist w a ≤ r - η := by
    apply le_of_tendsto' (hw.dist tendsto_const_nhds)
    intro n
    have hqa : dist (q (φ n)) a ≤ r := hq (φ n)
    change dist (z (φ n)) a ≤ r - η
    rw [hza (φ n), dist_comm a]
    linarith
  have hwp : dist w p = η := by
    have hlim := hw.dist (hqconv.comp hφ.tendsto_atTop)
    have heq : (fun n => dist ((z ∘ φ) n) ((q ∘ φ) n)) = fun _ => η :=
      funext fun n => hzq _
    rw [heq] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hw η hη
  have hnear : dist (z (φ n)) w < η := hn n le_rfl
  have hj₁ : JoinedIn (closedBall a r ∩ ball p ε) w p :=
    joinedIn_of_dist_add hg (by linarith [hwa, hwp]) (by linarith [hwp])
  have hj₂ : JoinedIn (closedBall a r ∩ ball p ε) w (z (φ n)) :=
    joinedIn_of_dist_add hg (by linarith [hwa, dist_comm w (z (φ n))])
      (by linarith [hwp, dist_comm w (z (φ n))])
  have hj₃ : JoinedIn (closedBall a r ∩ ball p ε) (z (φ n)) (q (φ n)) := by
    apply joinedIn_of_dist_add hg
    · have hqa : dist (q (φ n)) a ≤ r := hq (φ n)
      rw [hza, hzq, dist_comm a]
      linarith
    · have ht := dist_triangle (z (φ n)) (q (φ n)) p
      rw [hzq] at ht ⊢
      linarith [(lt_min_iff.mp (hqdist (φ n))).1]
  exact hqbad (φ n) (hj₁.symm.trans (hj₂.trans hj₃))

/-- The closure of a positive-radius open ball in a geodesic space is its closed ball. -/
theorem closure_ball_eq_closedBall (hg : OMA.S_mo_235589.IsGeodesicMetric X)
    (a : X) {r : ℝ} (hr : 0 < r) : closure (ball a r) = closedBall a r := by
  refine subset_antisymm closure_ball_subset_closedBall ?_
  intro p hp
  have hpr : dist p a ≤ r := hp
  rcases hpr.lt_or_eq with hi | hb
  · exact subset_closure (show p ∈ ball a r from hi)
  · apply Metric.mem_closure_iff.mpr
    intro ε hε
    let η := min (r / 2) (ε / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hηr : η ≤ r := (min_le_left _ _).trans (by linarith)
    obtain ⟨q, hqa, hqp⟩ := retreat hg hη.le (by rwa [dist_comm a p, hb])
    rw [dist_comm a p, hb] at hqa
    refine ⟨q, ?_, ?_⟩
    · show dist q a < r
      linarith
    · rw [dist_comm p q, hqp]
      exact (min_le_right _ _).trans_lt (by linarith)

/-- Closed balls in compact geodesic metric spaces are locally path connected. -/
theorem locallyPathConnectedSpace_closedBall [CompactSpace X]
    (hg : OMA.S_mo_235589.IsGeodesicMetric X) (a : X) (r : ℝ) :
    LocallyPathConnectedSpace (closedBall a r) := by
  apply locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mpr
  intro p U hU hpU
  obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  obtain ⟨δ, hδ, hpδ⟩ := exists_joinedIn_closedBall_inter_ball hg p.2 hε
  apply Metric.mem_nhds_iff.mpr
  refine ⟨δ, hδ, fun q hq => ?_⟩
  have hjoin := hpδ q q.2 hq
  change JoinedIn U p q
  refine ⟨{ toFun := fun t => ⟨hjoin.somePath t, (hjoin.somePath_mem t).1⟩
            continuous_toFun := hjoin.somePath.continuous.subtype_mk _
            source' := by simp
            target' := by simp }, fun t => hUε ?_⟩
  exact (hjoin.somePath_mem t).2

private theorem connected_punctured_openDisk {a p : X} {r : ℝ}
    (h : ball a r ≃ₜ (EuclideanSpace ℝ (Fin 2))) : IsConnected (ball a r \ {p}) := by
  let f : (EuclideanSpace ℝ (Fin 2)) → X := fun q => h.symm q
  have hf : Continuous f := continuous_subtype_val.comp h.symm.continuous
  by_cases hp : p ∈ ball a r
  · let p' := h ⟨p, hp⟩
    have hdim : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      norm_num
    have him : f '' ({p'}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) = ball a r \ {p} := by
      ext q
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨(h.symm z).2, fun hzp => ?_⟩
        apply hz
        show z = p'
        rw [← h.apply_symm_apply z]
        exact congrArg h (Subtype.ext hzp)
      · rintro ⟨hq, hqp⟩
        refine ⟨h ⟨q, hq⟩, fun hqp' => hqp ?_, ?_⟩
        · exact congrArg Subtype.val (h.injective (show h ⟨q, hq⟩ = p' from hqp'))
        · simp [f]
    rw [← him]
    exact (isPathConnected_compl_singleton_of_one_lt_rank hdim p').isConnected.image _ hf.continuousOn
  · have him : f '' (univ : Set (EuclideanSpace ℝ (Fin 2))) = ball a r \ {p} := by
      ext q
      constructor
      · rintro ⟨z, _, rfl⟩
        exact ⟨(h.symm z).2, fun hzp => hp (hzp ▸ (h.symm z).2)⟩
      · rintro ⟨hq, _⟩
        exact ⟨h ⟨q, hq⟩, mem_univ _, by simp [f]⟩
    rw [← him]
    exact isConnected_univ.image _ hf.continuousOn

/-- When the open ball is a plane, deleting any point from its closure leaves a connected set. -/
theorem connected_punctured_closedBall (hg : OMA.S_mo_235589.IsGeodesicMetric X)
    (a p : X) {r : ℝ} (hr : 0 < r) (h : ball a r ≃ₜ (EuclideanSpace ℝ (Fin 2))) :
    IsConnected (closedBall a r \ {p}) := by
  apply (connected_punctured_openDisk h).subset_closure
  · exact sdiff_subset_sdiff_left ball_subset_closedBall
  · intro q hq
    have hqcl : q ∈ closure (ball a r) := closure_ball_eq_closedBall hg a hr ▸ hq.1
    rw [_root_.mem_closure_iff] at hqcl ⊢
    intro V hV hqV
    obtain ⟨z, hz₁, hz₂⟩ := hqcl (V ∩ {p}ᶜ) (hV.inter isClosed_singleton.isOpen_compl)
      ⟨hqV, hq.2⟩
    exact ⟨z, hz₁.1, hz₂, hz₁.2⟩



private theorem exists_restrictChart {U : Set X} (e : U ≃ₜ (EuclideanSpace ℝ (Fin 2))) {S : Set X} (hS : S ⊆ U) :
    Nonempty (S ≃ₜ ((fun y : (EuclideanSpace ℝ (Fin 2)) => (e.symm y : X)) ⁻¹' S)) := by
  refine ⟨?_⟩
  let T := (fun y : (EuclideanSpace ℝ (Fin 2)) => (e.symm y : X)) ⁻¹' S
  let F : S → U := fun x => ⟨x, hS x.2⟩
  have hF : Continuous F := continuous_subtype_val.subtype_mk _
  let f : S → T := fun x => ⟨e (F x), by
    change (e.symm (e (F x))).1 ∈ S
    rw [e.symm_apply_apply]
    exact x.2⟩
  let g : T → S := fun y => ⟨e.symm y, y.2⟩
  refine
    { toFun := f
      invFun := g
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · intro x
    apply Subtype.ext
    change (e.symm (e (F x))).1 = x.1
    exact congrArg Subtype.val (e.symm_apply_apply (F x))
  · intro y
    apply Subtype.ext
    change e (F (g y)) = y.1
    have h : F (g y) = e.symm y := Subtype.ext rfl
    rw [h, e.apply_symm_apply]
  · exact (e.continuous.comp hF).subtype_mk _
  · exact (continuous_subtype_val.comp (e.symm.continuous.comp
      continuous_subtype_val)).subtype_mk _

/-- The complement of a bounded planar open disk is connected. -/
def H1 : Prop :=
  ∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U → Bornology.IsBounded U → Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 2)) → IsConnected Uᶜ

/-- The disk criterion from Torhorst's theorem and the Jordan–Schoenflies theorem. -/
def H2 : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K → IsConnected K → LocallyPathConnectedSpace K →
    IsConnected Kᶜ → (interior K).Nonempty → (∀ p ∈ K, IsConnected (K \ {p})) →
    Nonempty (K ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- The metric and topological transport part of MO 235589, with only the two planar facts
displayed as explicit assumptions. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_235589.main := by
  intro hcompl hdisk S _ _ _ x hg hopen r hr hr1
  obtain ⟨s, hrs, hs1⟩ := exists_between hr1
  obtain ⟨es⟩ := hopen s (hr.trans hrs) hs1
  let e := es.trans (Homeomorph.unitBall (E := (EuclideanSpace ℝ (Fin 2)))).symm
  let F : (EuclideanSpace ℝ (Fin 2)) → S := fun y => e.symm y
  have hF : Continuous F := continuous_subtype_val.comp e.symm.continuous
  let K : Set (EuclideanSpace ℝ (Fin 2)) := F ⁻¹' closedBall x r
  obtain ⟨eK : closedBall x r ≃ₜ K⟩ := exists_restrictChart e
    (fun z hz => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt hrs))
  have hKcompact : IsCompact K := by
    let _ : CompactSpace (closedBall x r) := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
    exact isCompact_iff_compactSpace.mpr (eK.surjective.compactSpace eK.continuous)
  have hKlocal : LocallyPathConnectedSpace K := by
    let _ := locallyPathConnectedSpace_closedBall hg x r
    exact eK.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨er⟩ := hopen r hr hr1
  let eR := er.trans (Homeomorph.unitBall (E := (EuclideanSpace ℝ (Fin 2)))).symm
  have hKconn : IsConnected K := by
    have hBall : IsConnected (ball x r) :=
      isConnected_iff_connectedSpace.mpr (eR.connectedSpace_iff.mpr inferInstance)
    have hClosed : IsConnected (closedBall x r) := by
      rw [← closure_ball_eq_closedBall hg x hr]
      exact hBall.closure
    exact isConnected_iff_connectedSpace.mpr
      (eK.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp hClosed))
  have hKint : (interior K).Nonempty := by
    have hsub : F ⁻¹' ball x r ⊆ interior K := (isOpen_ball.preimage hF).subset_interior_iff.mpr
      (preimage_mono ball_subset_closedBall)
    refine ⟨e ⟨x, mem_ball_self (hr.trans hrs)⟩, hsub ?_⟩
    simpa [F] using mem_ball_self (x := x) hr
  have hKnoCut (y : (EuclideanSpace ℝ (Fin 2))) (_hy : y ∈ K) : IsConnected (K \ {y}) := by
    have hsub : (closedBall x r \ {F y}) ⊆ ball x s :=
      fun z hz => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.1).trans_lt hrs)
    obtain ⟨ep⟩ := exists_restrictChart e hsub
    have hOrig := connected_punctured_closedBall hg x (F y) hr eR
    have hpre : IsConnected (F ⁻¹' (closedBall x r \ {F y})) :=
      isConnected_iff_connectedSpace.mpr
        (ep.connectedSpace_iff.mp (isConnected_iff_connectedSpace.mp hOrig))
    have hFinj : Function.Injective F := Subtype.val_injective.comp e.symm.injective
    have hsingleton : F ⁻¹' ({F y} : Set S) = {y} := by
      ext q
      exact hFinj.eq_iff
    rwa [preimage_sdiff, hsingleton] at hpre
  let V (t : Ioo r s) : Set (EuclideanSpace ℝ (Fin 2)) := F ⁻¹' ball x t.1
  have hVcompl (t : Ioo r s) : IsConnected (V t)ᶜ := by
    have ht : 0 < (t : ℝ) := hr.trans t.2.1
    obtain ⟨et⟩ := hopen t ht (t.2.2.trans hs1)
    obtain ⟨ev : ball x t.1 ≃ₜ V t⟩ := exists_restrictChart e (ball_subset_ball t.2.2.le)
    obtain ⟨ec : closedBall x t.1 ≃ₜ (F ⁻¹' closedBall x t.1)⟩ := exists_restrictChart e
      (fun z hz => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt t.2.2))
    let _ : CompactSpace (closedBall x t.1) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall x t.1)
    have hBound : Bornology.IsBounded (V t) :=
      (isCompact_iff_compactSpace.mpr (ec.surjective.compactSpace ec.continuous)).isBounded.subset
        (preimage_mono ball_subset_closedBall)
    exact hcompl (V t) (isOpen_ball.preimage hF) hBound
      ⟨ev.symm.trans (et.trans (Homeomorph.unitBall (E := (EuclideanSpace ℝ (Fin 2)))).symm)⟩
  have hKcompl : IsConnected Kᶜ := by
    obtain ⟨t₀, ht₀, ht₀'⟩ := exists_between hrs
    let _ : Nonempty (Ioo r s) := ⟨⟨t₀, ht₀, ht₀'⟩⟩
    have heq : Kᶜ = ⋃ t : Ioo r s, (V t)ᶜ := by
      ext y
      constructor
      · intro hy
        have hy' : r < dist (F y) x := lt_of_not_ge hy
        have hy'' : dist (F y) x < s := (e.symm y).2
        obtain ⟨t, ht, ht'⟩ := exists_between hy'
        exact mem_iUnion.mpr ⟨⟨t, ht, ht'.trans hy''⟩, not_lt.mpr ht'.le⟩
      · intro hy
        obtain ⟨t, ht⟩ := mem_iUnion.mp hy
        exact fun hyK => ht ((Metric.mem_closedBall.mp hyK).trans_lt t.2.1)
    rw [heq]
    apply IsConnected.iUnion_of_reflTransGen hVcompl
    intro i j
    apply Relation.ReflTransGen.single
    rcases le_total i.1 j.1 with hij | hji
    · obtain ⟨y, hy⟩ := (hVcompl j).nonempty
      exact ⟨y, (compl_subset_compl.mpr (preimage_mono (ball_subset_ball hij))) hy, hy⟩
    · obtain ⟨y, hy⟩ := (hVcompl i).nonempty
      exact ⟨y, hy, (compl_subset_compl.mpr (preimage_mono (ball_subset_ball hji))) hy⟩
  obtain ⟨h⟩ := hdisk K hKcompact hKconn hKlocal hKcompl hKint hKnoCut
  exact ⟨eK.trans h⟩

end OMA.R_mo_235589_R1
