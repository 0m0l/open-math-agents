import OMAStatements.S_mo_496669

/-! The counterexample consists of an edge and countably many closed disks
whose boundaries map to each of a sequence of distinct interior points. -/

open Filter Function Set Topology Metric
noncomputable section

namespace OMA.S_mo_496669.Counterexample

abbrev D (n : ℕ) := closedBall (0 : Fin n → ℝ) 1
abbrev B (n : ℕ) := ball (0 : Fin n → ℝ) 1

def X := D 1 ⊕ ((ℕ × ℕ) × B 2)

def root : D 1 := ⟨fun _ => -1, by
  rw [Metric.mem_closedBall, dist_zero_right]
  simp⟩

def tip (n : ℕ) : D 1 := ⟨fun _ => -1 + ((n : ℝ) + 2)⁻¹, by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_const, Real.norm_eq_abs, abs_le]
  have h : 0 < (n : ℝ) + 2 := by positivity
  have hn : 1 ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by linarith [inv_pos.mpr h], by linarith [inv_le_one_of_one_le₀ hn]⟩⟩

def stem (q : D 1) : X := Sum.inl q

def inner (i : ℕ × ℕ) (x : B 2) : X := Sum.inr (i, x)

def attachMap (i : ℕ × ℕ) (u : D 2) : X := by
  classical
  exact if h : (u : Fin 2 → ℝ) ∈ ball 0 1 then inner i ⟨u, h⟩ else stem (tip i.1)

instance : TopologicalSpace X :=
  TopologicalSpace.coinduced stem inferInstance ⊔
    ⨆ i, TopologicalSpace.coinduced (attachMap i) inferInstance

theorem open_iff {s : Set X} :
    IsOpen s ↔ IsOpen (stem ⁻¹' s) ∧ ∀ i, IsOpen (attachMap i ⁻¹' s) := by
  change IsOpen[TopologicalSpace.coinduced stem inferInstance ⊔
    ⨆ i, TopologicalSpace.coinduced (attachMap i) inferInstance] s ↔ _
  refine isOpen_sup.trans (and_congr isOpen_coinduced ?_)
  exact isOpen_iSup_iff.trans (forall_congr' fun i => isOpen_coinduced (f := attachMap i))

theorem closed_iff {s : Set X} :
    IsClosed s ↔ IsClosed (stem ⁻¹' s) ∧ ∀ i, IsClosed (attachMap i ⁻¹' s) := by
  rw [← isOpen_compl_iff, open_iff]
  simp only [preimage_compl, isOpen_compl_iff]

theorem continuous_stem : Continuous stem := by
  exact continuous_def.2 fun _ hs => (open_iff.1 hs).1

theorem continuous_attach (i : ℕ × ℕ) : Continuous (attachMap i) := by
  exact continuous_def.2 fun _ hs => (open_iff.1 hs).2 i

def ballInclusion : B 2 → D 2 := fun u => ⟨u, ball_subset_closedBall u.2⟩

theorem openEmbedding_ball : IsOpenEmbedding ballInclusion := by
  exact IsOpenEmbedding.inclusion ball_subset_closedBall (isOpen_ball.preimage continuous_subtype_val)

@[simp] theorem inner_eq {i j : ℕ × ℕ} {u v : B 2} :
    inner i u = inner j v ↔ i = j ∧ u = v := by
  constructor
  · intro h
    have h' := Sum.inr_injective h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  · rintro ⟨rfl,rfl⟩
    rfl

@[simp] theorem stem_ne_inner {i : ℕ × ℕ} {a : D 1} {u : B 2} :
    stem a ≠ inner i u := Sum.inl_ne_inr

@[simp] theorem inner_ne_stem {i : ℕ × ℕ} {a : D 1} {u : B 2} :
    inner i u ≠ stem a := Ne.symm stem_ne_inner

theorem mem_ballInclusion_image {s : Set (B 2)} {u : D 2} :
    u ∈ ballInclusion '' s ↔ ∃ h : (u : Fin 2 → ℝ) ∈ ball 0 1, (⟨u,h⟩ : B 2) ∈ s := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v.2, hv⟩
  · rintro ⟨h, hu⟩
    exact ⟨⟨u,h⟩, hu, Subtype.ext rfl⟩

theorem openEmbedding_inner (i : ℕ × ℕ) : IsOpenEmbedding (inner i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · have h : Continuous (attachMap i ∘ ballInclusion) :=
      (continuous_attach i).comp openEmbedding_ball.continuous
    convert h using 1
    ext ⟨u, hu⟩
    simp only [Function.comp_apply, attachMap, ballInclusion, hu, ↓reduceDIte]
  · intro u v h
    exact (inner_eq.1 h).2
  · intro s hs
    refine open_iff.2 ⟨?_, ?_⟩
    · have h : stem ⁻¹' (inner i '' s) = ∅ := by
        ext x
        simp only [mem_preimage, mem_image, inner_ne_stem, and_false, exists_false, mem_empty_iff_false]
      rw [h]
      exact isOpen_empty
    · intro j
      by_cases h : j = i
      · subst j
        have heq : attachMap i ⁻¹' (inner i '' s) = ballInclusion '' s := by
          ext u
          rw [mem_ballInclusion_image]
          by_cases hu : (u : Fin 2 → ℝ) ∈ ball 0 1
          · simp only [mem_preimage, attachMap, hu, ↓reduceDIte, mem_image, inner_eq, true_and]
            aesop
          · simp only [mem_preimage, attachMap, hu, ↓reduceDIte, mem_image, inner_ne_stem,
              and_false, exists_false, false_iff]
            rintro ⟨h, _⟩
            exact h
        rw [heq]
        exact openEmbedding_ball.isOpenMap _ hs
      · have heq : attachMap j ⁻¹' (inner i '' s) = ∅ := by
          ext u
          by_cases hu : (u : Fin 2 → ℝ) ∈ ball 0 1 <;>
            simp only [mem_preimage, attachMap, hu, ↓reduceDIte, mem_image, inner_ne_stem,
              inner_eq, Ne.symm h, false_and, and_false, exists_false, mem_empty_iff_false]
        rw [heq]
        exact isOpen_empty

theorem bad_tip (n : ℕ) : ¬ IsCountablyGenerated (𝓝 (stem (tip n))) := by
  intro hc
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 (stem (tip n)))
  have pick (k : ℕ) : ∃ u : B 2, inner (n,k) u ∈ U k := by
    let b : D 2 := ⟨fun _ => 1, by
      simp [Metric.mem_closedBall, dist_zero_right, pi_norm_const]⟩
    have hB : closure (Set.range ballInclusion) = univ := by
      rw [show Set.range ballInclusion = (Subtype.val : D 2 → (Fin 2 → ℝ)) ⁻¹' ball 0 1 by
        ext u
        constructor
        · rintro ⟨v, rfl⟩
          exact v.2
        · intro h
          exact ⟨⟨u, h⟩, Subtype.ext rfl⟩]
      rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
        image_preimage_eq_inter_range, Subtype.range_coe,
        inter_eq_self_of_subset_left ball_subset_closedBall, closure_ball _ one_ne_zero]
      exact Set.eq_univ_of_forall fun u => u.2
    have hnb : attachMap (n,k) ⁻¹' U k ∈ 𝓝 b := by
      have hb : (b : Fin 2 → ℝ) ∉ ball 0 1 := by
        simp [b, Metric.mem_ball, dist_zero_right, pi_norm_const]
      apply (continuous_attach (n,k)).continuousAt.preimage_mem_nhds
      rw [attachMap, dif_neg hb]
      exact hU.toHasBasis.mem_of_mem (i := k) trivial
    obtain ⟨_, hmem, ⟨u, rfl⟩⟩ := mem_closure_iff_nhds.1 (show b ∈ closure (Set.range ballInclusion) by
      simp [hB]) _ hnb
    refine ⟨u, ?_⟩
    change attachMap (n,k) (ballInclusion u) ∈ U k at hmem
    have hu : ((ballInclusion u : D 2) : Fin 2 → ℝ) ∈ ball 0 1 := u.2
    rwa [attachMap, dif_pos hu] at hmem
  choose v hv using pick
  let S : Set X := range fun k => inner (n,k) (v k)
  have hStem (x : D 1) : stem x ∉ S := by
    rintro ⟨k, hk⟩
    exact inner_ne_stem hk
  have hS : IsClosed S := by
    refine closed_iff.2 ⟨?_, ?_⟩
    · have h : stem ⁻¹' S = ∅ := Set.eq_empty_iff_forall_notMem.2 hStem
      rw [h]
      exact isClosed_empty
    · rintro ⟨m,j⟩
      by_cases hn : m = n
      · subst m
        have h : attachMap (n,j) ⁻¹' S = {ballInclusion (v j)} := by
          ext u
          by_cases hu : (u : Fin 2 → ℝ) ∈ ball 0 1
          · simp only [S, mem_preimage, attachMap, hu, ↓reduceDIte, mem_range, inner_eq, Prod.mk.injEq,
              true_and, mem_singleton_iff, ballInclusion, Subtype.ext_iff]
            constructor
            · rintro ⟨k, rfl, h⟩
              exact h.symm
            · intro h
              exact ⟨j, rfl, h.symm⟩
          · simp only [mem_preimage, attachMap, hu, ↓reduceDIte, hStem, mem_singleton_iff,
              ballInclusion, Subtype.ext_iff, false_iff]
            intro h
            exact hu (h.symm ▸ (v j).2)
        rw [h]
        exact isClosed_singleton
      · have h : attachMap (m,j) ⁻¹' S = ∅ := by
          ext u
          by_cases hu : (u : Fin 2 → ℝ) ∈ ball 0 1 <;>
            simp only [S, mem_preimage, attachMap, hu, ↓reduceDIte, mem_range, inner_eq,
              Prod.mk.injEq, Ne.symm hn, false_and, exists_false, mem_empty_iff_false, inner_ne_stem]
        rw [h]
        exact isClosed_empty
  have hComp : Sᶜ ∈ 𝓝 (stem (tip n)) := hS.isOpen_compl.mem_nhds (hStem _)
  obtain ⟨k, _, hk⟩ := hU.toHasBasis.mem_iff.1 hComp
  exact hk (hv k) ⟨k, rfl⟩

theorem tendsto_tip : Tendsto tip atTop (𝓝 root) := by
  rw [tendsto_subtype_rng, tendsto_pi_nhds]
  intro i
  have htop : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hc : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 (-1 : ℝ)) := tendsto_const_nhds
  have h := hc.add (tendsto_inv_atTop_zero.comp htop)
  simpa [tip, root, Function.comp_def] using h

theorem tip_ne_root (n : ℕ) : tip n ≠ root := by
  intro h
  have heq := congrArg (fun u : D 1 => u.val 0) h
  change -1 + ((n : ℝ) + 2)⁻¹ = -1 at heq
  linarith [show 0 < ((n : ℝ) + 2)⁻¹ by positivity]

theorem open_regular : IsOpen (insert root (range tip) : Set (D 1))ᶜ :=
  tendsto_tip.isCompact_insert_range.isClosed.isOpen_compl

def goodStem (u : ((insert root (range tip) : Set (D 1))ᶜ : Set (D 1))) : X :=
  stem u.1

theorem openEmbedding_goodStem : IsOpenEmbedding goodStem := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_stem.comp continuous_subtype_val
  · intro x y h
    exact Subtype.ext (Sum.inl.inj h)
  · intro s hs
    refine open_iff.2 ⟨?_,?_⟩
    · convert open_regular.isOpenEmbedding_subtypeVal.isOpenMap s hs using 1
      ext x
      constructor
      · rintro ⟨a, ha, hc⟩
        exact ⟨a, ha, Sum.inl.inj hc⟩
      · rintro ⟨a, ha, hc⟩
        exact ⟨a, ha, congrArg stem hc⟩
    · intro i
      have h : attachMap i ⁻¹' (goodStem '' s) = ∅ := by
        ext u
        refine iff_false_intro ?_
        rintro ⟨a, _, ha⟩
        by_cases hu : (u : Fin 2 → ℝ) ∈ ball 0 1
        · change stem a.1 = attachMap i u at ha
          rw [attachMap, dif_pos hu] at ha
          exact stem_ne_inner ha
        · change stem a.1 = attachMap i u at ha
          rw [attachMap, dif_neg hu] at ha
          exact a.2 (by rw [Sum.inl.inj ha]; exact mem_insert_of_mem _ (mem_range_self _))
      rw [h]
      exact isOpen_empty

theorem countable_bad (V : Set X) (hV : IsOpen V) (hroot : stem root ∉ V) :
    {v : V | ¬ IsCountablyGenerated (𝓝 v)}.Countable := by
  have hsub : IsOpenEmbedding (Subtype.val : V → X) := hV.isOpenEmbedding_subtypeVal
  let A : Set X := range fun n => stem (tip n)
  refine ((countable_range fun n => stem (tip n)).preimage hsub.injective).mono ?_
  intro v hv
  change v.val ∈ A
  by_contra h
  apply hv
  rw [hsub.isInducing.nhds_eq_comap]
  have hc : IsCountablyGenerated (𝓝 v.val) := by
    rcases v with ⟨⟨q⟩ | ⟨i,u⟩, hq⟩
    · have hq' : q ∈ (insert root (range tip) : Set (D 1))ᶜ := by
        rintro (hr | ⟨n, hn⟩)
        · exact hroot (hr ▸ hq)
        · exact h ⟨n, congrArg stem hn⟩
      change IsCountablyGenerated (𝓝 (goodStem ⟨q,hq'⟩))
      rw [← openEmbedding_goodStem.map_nhds_eq]
      infer_instance
    · change IsCountablyGenerated (𝓝 (inner i u))
      rw [← (openEmbedding_inner i).map_nhds_eq]
      infer_instance
  infer_instance

theorem nonempty_bad_puncture (U : Set X) (hU : IsOpen U) (hroot : stem root ∈ U)
    (hP : IsOpen (U \ {stem root})) :
    {v : (U \ {stem root} : Set X) | ¬ IsCountablyGenerated (𝓝 v)}.Nonempty := by
  have hconv : Tendsto (fun n => stem (tip n)) atTop (𝓝 (stem root)) :=
    continuous_stem.continuousAt.tendsto.comp tendsto_tip
  obtain ⟨n, hn⟩ := (hconv.eventually (hU.mem_nhds hroot)).exists
  have hm : stem (tip n) ∈ U \ {stem root} := ⟨hn, fun h => tip_ne_root n (Sum.inl.inj h)⟩
  refine ⟨⟨stem (tip n), hm⟩, fun h => bad_tip n ?_⟩
  rw [← hP.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨stem (tip n), hm⟩]
  infer_instance

end OMA.S_mo_496669.Counterexample

open Filter Function Set Topology Metric
noncomputable section

namespace OMA.S_mo_496669.Counterexample

def shortRetract : X → D 1 := Sum.elim id (fun q => tip q.1.1)

def weighted (u : Fin 2 → ℝ) : ℝ × (Fin 2 → ℝ) :=
  (1 - ‖u‖, (1 - ‖u‖) • u)

def coordinate (i : ℕ × ℕ) : X → ℝ × (Fin 2 → ℝ) :=
  Sum.elim (fun _ => 0) fun q => if q.1 = i then weighted q.2 else 0

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : X → Z} :
    Continuous f ↔ Continuous (f ∘ stem) ∧ ∀ i, Continuous (f ∘ attachMap i) := by
  simp only [continuous_def, open_iff, preimage_comp]
  aesop

private theorem shortRetract_continuous : Continuous shortRetract := by
  rw [continuous_iff]
  refine ⟨continuous_id, fun i => ?_⟩
  convert continuous_const (y := tip i.1) using 1
  funext u
  simp only [Function.comp_apply, attachMap]
  split <;> rfl

private theorem coord_continuous (i : ℕ × ℕ) : Continuous (coordinate i) := by
  rw [continuous_iff]
  refine ⟨continuous_const, fun j => ?_⟩
  by_cases h : j = i
  · subst j
    have hweight : Continuous weighted :=
      (continuous_const.sub continuous_norm).prodMk
        ((continuous_const.sub continuous_norm).smul continuous_id)
    convert hweight.comp continuous_subtype_val using 1
    funext u
    simp only [Function.comp_apply, attachMap]
    split
    · simp [coordinate, inner]
    · rename_i hu
      have hle := u.2
      rw [mem_closedBall, dist_zero_right] at hle
      have hu' : ‖(u : Fin 2 → ℝ)‖ = 1 := by
        rw [mem_ball, dist_zero_right, not_lt] at hu
        exact le_antisymm hle hu
      simp [stem, coordinate, weighted, hu', Prod.zero_eq_mk]
  · convert continuous_const (y := (0 : ℝ × (Fin 2 → ℝ))) using 1
    funext u
    simp only [Function.comp_apply, attachMap]
    split <;> simp [coordinate, stem, inner, h]

theorem weighted_fst_pos (u : B 2) : 0 < (weighted u).1 := by
  have h := u.2
  rw [mem_ball, dist_zero_right] at h
  exact sub_pos.2 h

theorem weighted_inj : Injective (fun u : B 2 => weighted u) := by
  intro u v h
  have hfst := congrArg Prod.fst h
  have hsnd := congrArg Prod.snd h
  change (1 - ‖(u : Fin 2 → ℝ)‖) • u.val = (1 - ‖(v : Fin 2 → ℝ)‖) • v.val at hsnd
  change (1 - ‖(u : Fin 2 → ℝ)‖) = (1 - ‖(v : Fin 2 → ℝ)‖) at hfst
  rw [← hfst] at hsnd
  exact Subtype.ext (smul_right_injective _ (ne_of_gt (weighted_fst_pos u)) hsnd)

private theorem weighted_ne_zero (u : B 2) : weighted u ≠ 0 :=
  fun h => (ne_of_gt (weighted_fst_pos u)) (congrArg Prod.fst h)

theorem t2Space_X_short : T2Space X := by
  let F : X → D 1 × ((ℕ × ℕ) → ℝ × (Fin 2 → ℝ)) := fun x =>
    (shortRetract x, fun i => coordinate i x)
  have hF : Continuous F := shortRetract_continuous.prodMk (continuous_pi coord_continuous)
  refine T2Space.of_injective_continuous ?_ hF
  intro x y h
  have hf : shortRetract x = shortRetract y := congrArg Prod.fst h
  have hc (i : ℕ × ℕ) : coordinate i x = coordinate i y := congrArg (fun p => p.2 i) h
  rcases x with p | ⟨i,u⟩ <;> rcases y with q | ⟨j,v⟩
  · exact congrArg stem hf
  · exact (weighted_ne_zero v (by simpa only [coordinate, Sum.elim_inl, Sum.elim_inr, ↓reduceIte]
      using (hc j).symm)).elim
  · exact (weighted_ne_zero u (by simpa only [coordinate, Sum.elim_inl, Sum.elim_inr, ↓reduceIte]
      using (hc i))).elim
  · by_cases hij : j = i
    · subst j
      exact congrArg (inner i) (weighted_inj (by simpa only
        [coordinate, Sum.elim_inr, ↓reduceIte] using (hc i)))
    · exact (weighted_ne_zero u (by simpa only [coordinate, Sum.elim_inr, ↓reduceIte, if_neg hij]
        using (hc i))).elim

end OMA.S_mo_496669.Counterexample

open Set Metric Topology
noncomputable section

namespace OMA.S_mo_496669.Counterexample

def rightEnd : D 1 := ⟨fun _ => 1, by simp [mem_closedBall, dist_zero_right, pi_norm_const]⟩
def endpoint (i : Bool) : D 1 := cond i rightEnd root

private theorem stem_inj : Function.Injective stem := Sum.inl_injective

private theorem endpoint_inj : Function.Injective endpoint := by
  intro i j h
  cases i <;> cases j <;> try rfl
  all_goals have he := congrArg (fun x : D 1 => x.val 0) h
            norm_num [endpoint, root, rightEnd] at he

def CellId : ℕ → Type
  | 0 => Bool
  | 1 => Unit
  | 2 => ℕ × ℕ
  | _ + 3 => Empty

def char : (n : ℕ) → CellId n → (Fin n → ℝ) → X := by
  classical
  exact fun
  | 0, i, _ => stem (endpoint i)
  | 1, _, x => if h : x ∈ D 1 then stem ⟨x, h⟩ else stem root
  | 2, i, x => if h : x ∈ D 2 then attachMap i ⟨x, h⟩ else stem (tip i.1)
  | _ + 3, i, _ => i.elim

private theorem char_one (x : D 1) : char 1 () x.val = stem x := by
  simp only [char, x.2, ↓reduceDIte]

private theorem char_two (i : CellId 2) (x : D 2) : char 2 i x.val = attachMap i x := by
  simp only [char, x.2, ↓reduceDIte]

private theorem char_two_ball (i : CellId 2) (x : B 2) : char 2 i x.val = inner i x := by
  change char 2 i (ballInclusion x).val = inner i x
  rw [char_two]
  simp [attachMap, ballInclusion, x.2]

def retraction : X → D 1 := Sum.elim id fun p => tip p.1.1

private theorem cont_retraction : Continuous retraction := by
  refine continuous_def.2 fun s hs => open_iff.2 ⟨hs, fun i => ?_⟩
  have he : retraction ∘ attachMap i = fun _ => tip i.1 := by
    funext x
    simp only [Function.comp_apply, attachMap]
    split <;> rfl
  rw [← preimage_comp, he]
  exact hs.preimage continuous_const

def inverse : (n : ℕ) → X → (Fin n → ℝ)
  | 0, _ => 0
  | 1, x => (retraction x).val
  | 2, .inl _ => 0
  | 2, .inr p => p.2.val
  | _ + 3, _ => 0

set_option maxHeartbeats 2000000 in
private theorem inverse_left (n : ℕ) (i : CellId n) :
    LeftInvOn (inverse n) (char n i) (B n) := by
  match n with
  | 0 => exact fun _ _ => Subsingleton.elim _ _
  | 1 =>
    intro x hx
    cases i
    exact congrArg (inverse 1) (char_one ⟨x, ball_subset_closedBall hx⟩)
  | 2 =>
    intro x hx
    exact congrArg (inverse 2) (char_two_ball i ⟨x, hx⟩)
  | n + 3 => exact i.elim

def part (n : ℕ) (i : CellId n) : PartialEquiv (Fin n → ℝ) X where
  toFun := char n i
  invFun := inverse n
  source := B n
  target := char n i '' B n
  map_source' := mapsTo_image _ _
  map_target' := by rintro _ ⟨z, hz, rfl⟩; simpa [inverse_left n i hz] using hz
  left_inv' := inverse_left n i
  right_inv' := by rintro _ ⟨z, hz, rfl⟩; rw [inverse_left n i hz]

private theorem char_cont (n : ℕ) (i : CellId n) : ContinuousOn (char n i) (D n) := by
  match n with
  | 0 => exact continuous_const.continuousOn
  | 1 =>
    cases i
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_stem.congr fun x => (char_one x).symm
  | 2 =>
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_attach i).congr fun x => (char_two i x).symm
  | n + 3 => exact i.elim

private theorem inv_cont (n : ℕ) (i : CellId n) :
    ContinuousOn (inverse n) (char n i '' B n) := by
  match n with
  | 0 => exact continuous_const.continuousOn
  | 1 => exact (continuous_subtype_val.comp cont_retraction).continuousOn
  | 2 =>
    apply IsOpenMap.continuousOn_image_of_leftInvOn _ (inverse_left 2 i)
    have he : (B 2).domRestrict (char 2 i) = inner i := funext (char_two_ball i)
    rw [he]
    exact (openEmbedding_inner i).isOpenMap
  | n + 3 => exact i.elim

private theorem in_closed_cell (n : ℕ) (i : CellId n) (x : D n) :
    char n i x.val ∈ char n i '' D n := mem_image_of_mem _ x.2

def label : X → Σ n, CellId n := by
  classical
  exact fun
  | .inr p => ⟨2, p.1⟩
  | .inl x => if x.val ∈ B 1 then ⟨1, ()⟩ else ⟨0, decide (x.val 0 = 1)⟩

private theorem endpoint_label (i : Bool) : label (stem (endpoint i)) = ⟨0, i⟩ := by
  cases i <;> norm_num [label, stem, endpoint, B, root, rightEnd, mem_ball, dist_zero_right,
    pi_norm_const]

set_option maxHeartbeats 2000000 in
private theorem label_char (n : ℕ) (i : CellId n) (x : B n) :
    label (char n i x.val) = ⟨n, i⟩ := by
  match n with
  | 0 => exact endpoint_label i
  | 1 =>
    cases i
    exact (congrArg label (char_one ⟨x.val, ball_subset_closedBall x.2⟩)).trans (by
      simp only [stem, label, x.2, ↓reduceIte])
  | 2 =>
    rw [char_two_ball]
    rfl
  | n + 3 => exact i.elim

private theorem disjoint_charts :
    (univ : Set (Σ n, CellId n)).PairwiseDisjoint (fun a => char a.1 a.2 '' B a.1) := by
  intro i _ j _ h
  refine Set.disjoint_left.2 ?_
  rintro x ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  exact h ((label_char i.1 i.2 ⟨u, hu⟩).symm.trans ((congrArg label he).symm.trans
    (label_char j.1 j.2 ⟨v, hv⟩)))

private def lowCells : (n : ℕ) → Finset (CellId n)
  | 0 => (Finset.univ : Finset Bool)
  | 1 => (Finset.univ : Finset Unit)
  | _ + 2 => ∅

set_option maxHeartbeats 2000000 in
private theorem boundary_charts (n : ℕ) (i : CellId n) :
    MapsTo (char n i) (sphere 0 1)
      (⋃ (m < n) (j ∈ lowCells m), char m j '' D m) := by
  intro z hz
  simp only [mem_iUnion]
  match n with
  | 0 =>
    have h : z = 0 := Subsingleton.elim _ _
    rw [mem_sphere, h, dist_self] at hz
    norm_num at hz
  | 1 =>
    cases i
    have he : |z 0| = 1 := by
      rw [mem_sphere, dist_zero_right] at hz
      have hn : ‖z‖ = ‖z 0‖ := by
        apply congrArg norm (show z = fun _ => z 0 from funext fun i => by fin_cases i; rfl)
          |>.trans (pi_norm_const _)
      simpa [hn, Real.norm_eq_abs] using hz
    have hD : z ∈ D 1 := (sphere_subset_closedBall hz)
    obtain he | he := eq_or_eq_neg_of_abs_eq he
    · refine ⟨0, by decide, true, (Finset.mem_univ true : true ∈ (Finset.univ : Finset Bool)), 0, by simp [D], ?_⟩
      refine (congrArg stem (Subtype.ext ?_)).trans (char_one ⟨z, hD⟩).symm
      funext i
      fin_cases i
      exact he.symm
    · refine ⟨0, by decide, false, (Finset.mem_univ false : false ∈ (Finset.univ : Finset Bool)), 0, by simp [D], ?_⟩
      refine (congrArg stem (Subtype.ext ?_)).trans (char_one ⟨z, hD⟩).symm
      funext i
      fin_cases i
      exact he.symm
  | 2 =>
    refine ⟨1, by decide, (), (Finset.mem_univ () : () ∈ (Finset.univ : Finset Unit)), (tip i.1).val, (tip i.1).2, ?_⟩
    rw [char_one (tip i.1), char_two i ⟨z, sphere_subset_closedBall hz⟩]
    have hb : z ∉ B 2 := fun h => sphere_disjoint_ball.le_bot ⟨hz, h⟩
    simp [attachMap, hb]
  | n + 3 => exact i.elim

private theorem closed_charts (U : Set X)
    (h : ∀ n i, IsClosed (U ∩ char n i '' D n)) : IsClosed U := by
  refine closed_iff.2 ⟨?_, fun i => ?_⟩
  · convert (h 1 ()).preimage continuous_stem using 1
    ext x
    exact ⟨fun hx => ⟨hx, ⟨x.val, x.2, char_one x⟩⟩, fun hx => hx.1⟩
  · convert (h 2 i).preimage (continuous_attach i) using 1
    ext x
    exact ⟨fun hx => ⟨hx, ⟨x.val, x.2, char_two i x⟩⟩, fun hx => hx.1⟩

private theorem covers_charts : ⋃ n, ⋃ i : CellId n, char n i '' D n = (univ : Set X) := by
  ext x
  simp only [mem_univ, iff_true, mem_iUnion]
  cases x with
  | inl z => exact ⟨1, (), z.val, z.2, char_one z⟩
  | inr p => exact ⟨2, p.1, p.2.val, ball_subset_closedBall p.2.2, char_two_ball p.1 p.2⟩

instance cw : CWComplex (univ : Set X) where
  cell := CellId
  map := part
  source_eq := fun _ _ => rfl
  continuousOn := char_cont
  continuousOn_symm := inv_cont
  pairwiseDisjoint' := disjoint_charts
  mapsTo' n i := ⟨lowCells, boundary_charts n i⟩
  closed' U _ := closed_charts U
  union' := covers_charts

private def vertexCells : (n : ℕ) → Set (CellId n)
  | 0 => {false}
  | _ + 1 => ∅

def vertex [T2Space X] : CWComplex.Subcomplex (univ : Set X) where
  carrier := {stem root}
  I := vertexCells
  closed' := isClosed_singleton
  union' := by
    rw [empty_union]
    ext x
    simp only [mem_iUnion, mem_singleton_iff]
    constructor
    · rintro ⟨n, ⟨i, hi⟩, z, _, rfl⟩
      cases n with
      | zero => have e : i = false := hi; subst i; rfl
      | succ n => exact False.elim hi
    · rintro rfl
      exact ⟨0, ⟨false, rfl⟩, 0, by simp [Metric.mem_ball], rfl⟩

end OMA.S_mo_496669.Counterexample

open Set Filter Topology

namespace OMA.S_mo_496669

def badPoints (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ¬ (𝓝 x).IsCountablyGenerated}

theorem countableAt_openEmbedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsOpenEmbedding f) (x : X) :
    (𝓝 x).IsCountablyGenerated ↔ (𝓝 (f x)).IsCountablyGenerated := by
  constructor
  · intro h
    rw [← hf.map_nhds_eq x]
    infer_instance
  · intro h
    rw [hf.isEmbedding.isInducing.nhds_eq_comap]
    infer_instance

theorem countableAt_prod {A T : Type*} [TopologicalSpace A] [TopologicalSpace T]
    [FirstCountableTopology T] (a : A) (t : T) :
    (𝓝 (a, t)).IsCountablyGenerated ↔ (𝓝 a).IsCountablyGenerated := by
  constructor
  · intro h
    rw [← map_fst_nhds (a, t)]
    infer_instance
  · intro h
    rw [nhds_prod_eq]
    infer_instance

theorem no_product_of_countable_badPoints {X A T : Type*} [TopologicalSpace X]
    [TopologicalSpace A] [TopologicalSpace T] [FirstCountableTopology T]
    (ht : ¬ Countable T) (hc : (badPoints X).Countable) (hn : (badPoints X).Nonempty) :
    IsEmpty (X ≃ₜ A × T) := by
  refine ⟨fun e => ?_⟩
  obtain ⟨x, hx⟩ := hn
  have hxa : ¬ (𝓝 (e x).1).IsCountablyGenerated := by
    intro h
    exact hx ((countableAt_openEmbedding e.isOpenEmbedding x).2
      ((countableAt_prod (e x).1 (e x).2).2 h))
  let j (t : T) : badPoints X := ⟨e.symm ((e x).1, t), by
    intro h
    apply hxa
    exact (countableAt_prod (e x).1 t).1
      ((countableAt_openEmbedding e.symm.isOpenEmbedding ((e x).1, t)).2 h)⟩
  let : Countable (badPoints X) := hc.to_subtype
  exact ht (Function.Injective.countable (f := j) fun t t' h => by
    simpa [j] using congrArg (fun u : badPoints X => (e u.val).2) h)

theorem no_interval_product {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    (hc : (badPoints X).Countable) (hn : (badPoints X).Nonempty) :
    IsEmpty (X ≃ₜ A × Ioo (0 : ℝ) 1) :=
  no_product_of_countable_badPoints
    (fun h => zero_lt_one.not_ge
      (Cardinal.Real.Ioo_countable_iff.1 (Set.countable_coe_iff.1 h))) hc hn

noncomputable section

abbrev OpenTime := Ioo (0 : ℝ) 1

variable {A B : Type*}

def cylinderPuncture (f : A → B) (p : A × OpenTime) : Cylinder f :=
  .inl (p.1, ⟨p.2.val, p.2.property.1.le, p.2.property.2⟩)

def timeInclusion (p : A × OpenTime) : A × ClosedTime :=
  (p.1, ⟨p.2.val, Ioo_subset_Icc_self p.2.property⟩)

theorem cylinderPuncture_eq (f : A → B) (p : A × OpenTime) :
    cylinderQ f (.inl (timeInclusion p)) = cylinderPuncture f p := by
  simp [cylinderQ, timeInclusion, cylinderPuncture, p.2.property.2]
  rfl

theorem range_cylinderPuncture (f : A → B) :
    range (cylinderPuncture f) = cylinderInterior f \ range (cylinderTarget f) := by
  ext z
  cases z with
  | inl p =>
    rcases p with ⟨a, t⟩
    constructor
    · rintro ⟨p, hp⟩
      have ht : p.2.val = t.val := congrArg (fun x : A × HalfTime => x.2.val) (Sum.inl.inj hp)
      refine ⟨?_, ?_⟩
      · change 0 < t.val
        simpa only [← ht] using p.2.property.1
      · rintro ⟨b, hb⟩
        cases hb
    · intro hz
      exact ⟨(a, ⟨t.val, hz.1, t.property.2⟩), rfl⟩
  | inr b =>
    constructor
    · rintro ⟨p, hp⟩
      cases hp
    · intro hb
      exact False.elim (hb.2 ⟨b, rfl⟩)

theorem cylinderPuncture_isOpenEmbedding [TopologicalSpace A] [TopologicalSpace B] (f : A → B) :
    IsOpenEmbedding (cylinderPuncture f) := by
  have hi : IsOpenEmbedding (timeInclusion : A × OpenTime → A × ClosedTime) := by
    have hs : IsOpen ((Subtype.val : ClosedTime → ℝ) ⁻¹' Ioo 0 1) :=
      isOpen_Ioo.preimage continuous_subtype_val
    exact (IsOpenEmbedding.id : IsOpenEmbedding (id : A → A)).prodMap
      (IsOpenEmbedding.inclusion Ioo_subset_Icc_self hs)
  have hq : Continuous (cylinderQ f) := continuous_coinduced_rng
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · have he : cylinderPuncture f = cylinderQ f ∘ Sum.inl ∘ timeInclusion :=
      funext fun p => (cylinderPuncture_eq f p).symm
    rw [he]
    exact hq.comp (continuous_inl.comp hi.continuous)
  · intro p q hpq
    have he := Sum.inl.inj hpq
    exact Prod.ext (congrArg (fun r : A × HalfTime => r.1) he)
      (Subtype.ext (congrArg (fun r : A × HalfTime => r.2.val) he))
  · intro s hs
    change @IsOpen _ (TopologicalSpace.coinduced (cylinderQ f) _) _
    rw [isOpen_coinduced, isOpen_sum_iff]
    have hpre : Sum.inl ⁻¹' (cylinderQ f) ⁻¹' (cylinderPuncture f '' s) =
        timeInclusion '' s := by
      ext p
      constructor
      · rintro ⟨z, hz, he⟩
        rcases p with ⟨a, t⟩
        by_cases ht : t.val < 1
        · have eq' : (z.1, (⟨z.2.val, z.2.property.1.le, z.2.property.2⟩ : HalfTime)) =
              (a, ⟨t.val, t.property.1, ht⟩) := by
            simp [cylinderPuncture, cylinderQ, ht] at he
            exact Sum.inl.inj he
          exact ⟨z, hz, Prod.ext (congrArg (fun r : A × HalfTime => r.1) eq')
            (Subtype.ext (congrArg (fun r : A × HalfTime => r.2.val) eq'))⟩
        · simp [cylinderPuncture, cylinderQ, ht] at he
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z, hz, (cylinderPuncture_eq f z).symm⟩
    have hpre' : Sum.inr ⁻¹' (cylinderQ f) ⁻¹' (cylinderPuncture f '' s) = ∅ := by
      ext y
      constructor
      · rintro ⟨z, _, he⟩
        cases he
      · simp
    exact ⟨hpre ▸ hi.isOpenMap s hs, hpre' ▸ isOpen_empty⟩

noncomputable def cylinderPunctureHomeomorph [TopologicalSpace A] [TopologicalSpace B]
    (f : A → B) : (A × OpenTime) ≃ₜ (cylinderInterior f \ range (cylinderTarget f) : Set (Cylinder f)) :=
  (cylinderPuncture_isOpenEmbedding f).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_cylinderPuncture f))

theorem openPuncture_of_cylinder {X : Type*} [TopologicalSpace X] [TopologicalSpace A]
    {Y N : Set X} (f : A → Y) (e : Cylinder f ≃ₜ N)
    (hY : ∀ y : Y, (e (cylinderTarget f y)).val = y.val)
    (hU : IsOpen ((Subtype.val ∘ e) '' cylinderInterior f)) :
    ∃ U : Set X, IsOpen U ∧ Y ⊆ U ∧ Nonempty ((A × OpenTime) ≃ₜ (U \ Y : Set X)) := by
  let g : Cylinder f → X := Subtype.val ∘ e
  let U : Set X := g '' cylinderInterior f
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hy : g '' range (cylinderTarget f) = Y := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      change (e (cylinderTarget f y)).val ∈ Y
      rw [hY y]
      exact y.property
    · intro hx
      exact ⟨cylinderTarget f ⟨x, hx⟩, mem_range_self _, hY ⟨x, hx⟩⟩
  have hYU : Y ⊆ U := by
    rw [← hy]
    exact image_mono (by rintro _ ⟨y, rfl⟩; trivial)
  have hr : range (g ∘ cylinderPuncture f) = U \ Y := by
    rw [range_comp, range_cylinderPuncture, image_sdiff hg.injective, hy]
  exact ⟨U, hU, hYU, ⟨(hg.comp (cylinderPuncture_isOpenEmbedding f).isEmbedding).toHomeomorph.trans
    (Homeomorph.setCongr hr)⟩⟩

end

end OMA.S_mo_496669

open OMA.S_mo_496669 OMA.S_mo_496669.Counterexample

theorem OMA.solution : type_of% @OMA.S_mo_496669.main := by
  let : T2Space X := t2Space_X_short
  refine ⟨X, inferInstance, inferInstance, cw, vertex, ?_⟩
  change ¬ HasMappingCylinderNeighborhood ({stem root} : Set X)
  rintro ⟨N, _, _, A, tA, f, _, e, he, hOpen⟩
  let : TopologicalSpace A := tA
  obtain ⟨U, hU, hYU, ⟨h⟩⟩ := openPuncture_of_cylinder f e he hOpen
  have hroot : stem root ∈ U := hYU (mem_singleton _)
  have hP : IsOpen (U \ {stem root}) := hU.sdiff isClosed_singleton
  have hNotRoot : stem root ∉ U \ {stem root} := fun hp => hp.2 (mem_singleton _)
  exact (no_interval_product (A := A) (countable_bad _ hP hNotRoot)
    (nonempty_bad_puncture U hU hroot hP)).false h.symm
