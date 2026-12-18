import OMAStatements.S_mo_495456

open Set Filter Function Topology Metric

noncomputable section

namespace OMA.S_mo_495456

theorem BoundaryLift.surj {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (f : C(E,X)) (hf : BoundaryLift f) : Surjective f := by
  have hempty (s : S 0) : False := by
    have hs := s.2
    have he : s.val = 0 := Subsingleton.elim _ _
    change dist s.val 0 = 1 at hs
    rw [he, dist_self] at hs
    norm_num at hs
  intro x
  let a : C(S 0,E) := ⟨fun s => (hempty s).elim, continuous_of_discreteTopology⟩
  obtain ⟨g,hg,_⟩ := hf 0 a (.const _ x) (fun s => (hempty s).elim)
  let z : D 0 := ⟨0, by simp [D]⟩
  exact ⟨g z, hg z⟩

abbrev CircleIndex := ℕ × ℝ

/-- A weak wedge of circles, one for each index. -/
def W := Option (CircleIndex × I 1)

def hub : W := none

def mark (n : CircleIndex) (x : I 1) : W := some (n,x)

def arm (n : CircleIndex) (x : D 1) : W := by
  classical
  exact if hx : (x : V 1) ∈ I 1 then mark n ⟨x,hx⟩ else hub

instance instTopology : TopologicalSpace W :=
  ⨆ n, TopologicalSpace.coinduced (arm n) inferInstance

theorem open_iff {A : Set W} : IsOpen A ↔ ∀ n, IsOpen (arm n ⁻¹' A) := by
  change @IsOpen W (⨆ n, TopologicalSpace.coinduced (arm n) _) A ↔ _
  exact isOpen_iSup_iff

theorem closed_iff {A : Set W} : IsClosed A ↔ ∀ n, IsClosed (arm n ⁻¹' A) := by
  simp only [← isOpen_compl_iff, open_iff, preimage_compl]

theorem arm_continuous (n : CircleIndex) : Continuous (arm n) :=
  continuous_def.2 fun _ h => open_iff.1 h n

def fold (n : CircleIndex) : C(D 1,W) := ⟨arm n, arm_continuous n⟩

theorem fold_boundary (n : CircleIndex) (x : S 1) : fold n (boundary 1 x) = hub := by
  have h : x.val ∉ I 1 := fun hx => sphere_disjoint_ball.le_bot ⟨x.2,hx⟩
  change arm n (boundary 1 x) = hub
  exact dif_neg h

def up (x : I 1) : D 1 := ⟨x, ball_subset_closedBall x.2⟩

theorem dense_up : DenseRange up := by
  have hr : range up = (Subtype.val : D 1 → V 1) ⁻¹' I 1 := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact z.2
    · intro h
      exact ⟨⟨x,h⟩, Subtype.ext rfl⟩
  intro x
  rw [hr, IsEmbedding.subtypeVal.closure_eq_preimage_closure_image,
    image_preimage_eq_inter_range, Subtype.range_coe,
    inter_eq_self_of_subset_left ball_subset_closedBall, closure_ball _ one_ne_zero]
  exact x.2

theorem any_subset_mark_closed (pts : ℕ → I 1) {U : Set W}
    (hU : U ⊆ range fun n => mark (n, 0) (pts n)) : IsClosed U := by
  refine closed_iff.2 fun n => ?_
  have hsub : arm n ⁻¹' U ⊆ {up (pts n.1)} := by
    intro x hx
    obtain ⟨m,hm⟩ := hU hx
    rw [arm] at hm
    split at hm
    · rename_i h
      have hpair := Option.some.inj hm
      have heq : m = n.1 := congrArg (fun a => a.1.1) hpair
      subst m
      exact Subtype.ext (congrArg Subtype.val (congrArg Prod.snd hpair)).symm
    · change some ((m,0),pts m) = none at hm
      cases hm
  exact (Set.subsingleton_singleton.anti hsub).isClosed

theorem no_lc_boundary_lift {E : Type*} [TopologicalSpace E] [LocallyCompactSpace E]
    (f : C(E,W)) : ¬ BoundaryLift f := by
  intro hf
  obtain ⟨y,hy⟩ := hf.surj f hub
  obtain ⟨K,hK,hKy⟩ := exists_compact_mem_nhds y
  have hits (n : ℕ) : ∃ w : I 1, mark (n, 0) w ∈ f '' K := by
    obtain ⟨g,hg,hbound⟩ := hf 1 (.const _ y) (fold (n, 0))
      (fun x => hy.trans (fold_boundary (n, 0) x).symm)
    let z : S 1 := ⟨fun _ => 1, by simp [S]⟩
    have hG : g ⁻¹' K ∈ 𝓝 (boundary 1 z) := by
      apply g.continuous.continuousAt.preimage_mem_nhds
      rw [hbound z]
      exact hKy
    obtain ⟨_, hwK, ⟨w,rfl⟩⟩ := mem_closure_iff_nhds.1 (dense_up (boundary 1 z)) _ hG
    refine ⟨w,g (up w), hwK, ?_⟩
    rw [hg]
    change arm (n, 0) (up w) = mark (n, 0) w
    exact dif_pos w.2
  choose pts hpts using hits
  let U : Set W := range fun n => mark (n, 0) (pts n)
  have hc : IsCompact U := (hK.image f.continuous).of_isClosed_subset
    (any_subset_mark_closed pts subset_rfl) (range_subset_iff.2 hpts)
  have hd : IsDiscrete U := isDiscrete_iff_forall_mem_exists_isClosed.2 (fun T hT =>
    ⟨T, any_subset_mark_closed pts hT, inter_eq_self_of_subset_left hT⟩)
  have hi : Injective (fun n => mark (n, 0) (pts n)) := fun _ _ h => congrArg (fun a => a.1.1) (Option.some.inj h)
  exact (infinite_range_of_injective hi).not_finite (hc.finite hd)

end OMA.S_mo_495456

open OMA.S_mo_495456

theorem OMA.solution : type_of% @OMA.S_mo_495456.main := by
  refine ⟨W, instTopology, ?_⟩
  rintro ⟨E, t, hLC, _, _, p, hp⟩
  let : TopologicalSpace E := t
  let : LocallyCompactSpace E := hLC
  exact no_lc_boundary_lift p hp
