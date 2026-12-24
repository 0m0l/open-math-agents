import OMAStatements.S_mo_72764

open OMA.S_mo_72764
open Set Filter Topology

namespace OMA.P_mo_72764

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]

lemma eventually_connected_slice {f : X → T} {o : T} {W D : Set X}
    (hf : Continuous f) (hclosed : IsClosedMap f) (harcs : LocalArcs f o)
    (hW : IsOpen W) (hD : IsOpen D) (hdis : Disjoint W D)
    (hcover : f ⁻¹' {o} ⊆ W ∪ D) (hcentral : IsConnected (slice f W o)) :
    ∀ᶠ t in 𝓝 o, IsConnected (slice f W t) := by
  classical
  obtain ⟨a, ha⟩ := hcentral.nonempty
  obtain ⟨A, hA, haA, hAW, hAconn⟩ := harcs a (mem_singleton_iff.mp ha.2) W hW ha.1
  let pick (t : T) : X :=
    if h : (slice f A t).Nonempty then h.some else a
  have hpick (t : T) (h : (slice f A t).Nonempty) : pick t ∈ slice f A t := by
    simpa only [pick, dif_pos h] using h.some_mem
  let C (t : T) := connectedComponentIn (slice f W t) (pick t)
  have anchor : ∀ᶠ t in 𝓝 o, slice f A t ⊆ C t :=
    hAconn.mono fun t ht =>
      ht.isPreconnected.subset_connectedComponentIn (hpick t ht.nonempty)
        (fun _ hy => ⟨hAW hy.1, hy.2⟩)
  let G : Set X := {x | ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ᶠ t in 𝓝 o, slice f U t ⊆ C t}
  have hopen : IsOpen G := isOpen_iff_mem_nhds.2 fun _ ⟨U, hU, hxU, hsub⟩ =>
    mem_of_superset (hU.mem_nhds hxU) fun _ hy => ⟨U, hU, hy, hsub⟩
  have hstable : closure (slice f W o ∩ G) ∩ slice f W o ⊆ G := by
    rintro x ⟨hxcl, hx⟩
    obtain ⟨V, hV, hxV, hVW, hVconn⟩ := harcs x (mem_singleton_iff.mp hx.2) W hW hx.1
    obtain ⟨z, hzV, hz, hzG⟩ := mem_closure_iff.1 hxcl V hV hxV
    obtain ⟨U, hU, hzU, hsub⟩ := hzG
    have hnear : ∀ᶠ t in 𝓝 o, (slice f (V ∩ U) t).Nonempty := by
      obtain ⟨E, _, _, hEsub, hEconn⟩ :=
        harcs z (mem_singleton_iff.mp hz.2) (V ∩ U) (hV.inter hU) ⟨hzV, hzU⟩
      exact hEconn.mono fun _ h => h.nonempty.mono fun _ hy => ⟨hEsub hy.1, hy.2⟩
    refine ⟨V, hV, hxV, ?_⟩
    filter_upwards [hVconn, hsub, hnear] with t ht htU ⟨y, hy, hyt⟩
    have hyC : y ∈ C t := htU ⟨hy.2, hyt⟩
    have hEq : C t = connectedComponentIn (slice f W t) y :=
      connectedComponentIn_eq hyC
    rw [hEq]
    exact ht.isPreconnected.subset_connectedComponentIn ⟨hy.1, hyt⟩
      (fun _ hv => ⟨hVW hv.1, hv.2⟩)
  have hG : slice f W o ⊆ G := by
    let H := (closure (slice f W o ∩ G))ᶜ
    have hH : IsOpen H := isClosed_closure.isOpen_compl
    have hcover' : slice f W o ⊆ G ∪ H := by
      intro x hx
      by_cases hxcl : x ∈ closure (slice f W o ∩ G)
      · exact Or.inl (hstable ⟨hxcl, hx⟩)
      · exact Or.inr hxcl
    intro x hx
    by_contra hxG
    have hxH : x ∈ H := fun hxcl => hxG (hstable ⟨hxcl, hx⟩)
    obtain ⟨y, hy, hyG, hyH⟩ := hcentral.isPreconnected G H hopen hH hcover'
      ⟨a, ha, A, hA, haA, anchor⟩ ⟨x, hx, hxH⟩
    exact hyH (subset_closure ⟨hy, hyG⟩)
  have hall := hclosed.eventually_nhds_fiber (p := fun x => x ∈ W → x ∈ C (f x)) o (by
    intro x hx
    rcases hcover hx with hxW | hxD
    · obtain ⟨U, hU, hxU, hsub⟩ := hG ⟨hxW, hx⟩
      have hlim : Tendsto f (𝓝 x) (𝓝 o) :=
        (mem_singleton_iff.mp hx) ▸ hf.continuousAt
      filter_upwards [hU.mem_nhds hxU, hlim.eventually hsub] with y hy hyt _
      exact hyt ⟨hy, rfl⟩
    · filter_upwards [hD.mem_nhds hxD] with y hy hyW
      exact (Set.disjoint_left.1 hdis hyW hy).elim)
  filter_upwards [hall, hAconn] with t ht htA
  have heq : C t = slice f W t := by
    refine (connectedComponentIn_subset _ _).antisymm ?_
    intro x hx
    have hxt := mem_singleton_iff.mp hx.2
    rw [← hxt]
    exact ht x hx.2 hx.1
  rw [← heq]
  exact isConnected_connectedComponentIn_iff.2
    ⟨hAW (hpick t htA.nonempty).1, (hpick t htA.nonempty).2⟩

end OMA.P_mo_72764

theorem OMA.solution : type_of% @OMA.S_mo_72764.main := by
  classical
  intro X T _ _ f o n W hf hclosed harcs hW hdis hcover hcentral
  let D (i : Fin n) : Set X := ⋃ j : {j : Fin n // j ≠ i}, W j.val
  have hD (i : Fin n) : IsOpen (D i) := isOpen_iUnion fun j => hW j.val
  have hsplit (i : Fin n) {t : T} (ht : ∀ x, f x = t → ∃ j, x ∈ W j) :
      f ⁻¹' {t} ⊆ W i ∪ D i := by
    intro x hx
    obtain ⟨j, hxj⟩ := ht x (mem_singleton_iff.mp hx)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hxj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hxj⟩)
  have hsep (i : Fin n) : Disjoint (W i) (D i) := by
    refine Set.disjoint_left.2 ?_
    intro x hxi hxD
    obtain ⟨j, hxj⟩ := mem_iUnion.1 hxD
    exact j.property (hdis j.val i x hxj hxi)
  have hnear := hclosed.eventually_nhds_fiber (p := fun x => ∃ i, x ∈ W i) o (by
    intro x hx
    obtain ⟨i, hxi⟩ := hcover x (mem_singleton_iff.mp hx)
    exact mem_of_superset ((hW i).mem_nhds hxi) fun _ hy => ⟨i, hy⟩)
  have hconn : ∀ᶠ t in 𝓝 o, ∀ i, IsConnected (slice f (W i) t) :=
    eventually_all.2 fun i => OMA.P_mo_72764.eventually_connected_slice hf hclosed harcs
      (hW i) (hD i) (hsep i) (hsplit i hcover) (hcentral i)
  filter_upwards [hnear, hconn] with t ht hc
  have hcov : ∀ x, f x = t → ∃ i, x ∈ W i := fun x hx => ht x (mem_singleton_iff.mpr hx)
  refine ⟨hcov, hc, ?_, ?_⟩
  · intro i x hx
    apply Set.Subset.antisymm
    · have hxs := mem_connectedComponentIn hx.2
      have hsub := connectedComponentIn_subset (f ⁻¹' {t}) x
      have hleft := isPreconnected_connectedComponentIn.subset_left_of_subset_union
        (hW i) (hD i) (hsep i) (hsub.trans (hsplit i hcov)) ⟨x, hxs, hx.1⟩
      exact fun _ hy => ⟨hleft hy, hsub hy⟩
    · exact (hc i).isPreconnected.subset_connectedComponentIn hx (fun _ hy => hy.2)
  · intro c g hcn hχ
    unfold chi at hχ ⊢
    by_cases he : c = n
    · by_cases hg : g = 0
      · exact Or.inl ⟨he, hg, by omega⟩
      · exact Or.inr (Or.inr ⟨he, by omega, by omega⟩)
    · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
