import OMAStatements.S_mo_72764
open Filter Topology OMA.S_mo_72764

namespace OMA_Helpers
variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]

lemma tube {f : X → T} {o : T} (hf : IsClosedMap f) (P : X → Prop)
    (h : ∀ x, f x = o → ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ t in 𝓝 o, ∀ x, f x = t → P x := by
  let U := interior {x | P x}
  have ho : o ∈ (f '' Uᶜ)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact hx (mem_interior_iff_mem_nhds.mpr (h x he))
  filter_upwards [((hf _ isOpen_interior.isClosed_compl).isOpen_compl.mem_nhds ho)]
    with t ht x he
  exact interior_subset (show x ∈ U from by
    by_contra hn
    exact ht ⟨x, hn, he⟩)

lemma reach {f : X → T} {o : T} (hf : Continuous f) (ha : LocalArcs f o)
    {W : Set X} (hw : IsOpen W) (hc : IsConnected (slice f W o)) :
    ∃ a : T → X, (∀ᶠ t in 𝓝 o, a t ∈ slice f W t) ∧
      ∀ x ∈ slice f W o, ∀ᶠ y in 𝓝 x,
        y ∈ connectedComponentIn (slice f W (f y)) (a (f y)) := by
  classical
  obtain ⟨b, hb⟩ := hc.1
  obtain ⟨B, hB, hbB, hBW, hBc⟩ := ha b hb.2 W hw hb.1
  let _ : Nonempty X := ⟨b⟩
  let a := fun t => Classical.epsilon (fun x => x ∈ slice f B t)
  have hab : ∀ᶠ t in 𝓝 o, a t ∈ slice f B t :=
    hBc.mono fun t ht => Classical.epsilon_spec ht.1
  refine ⟨a, hab.mono fun t ht => ⟨hBW ht.1, ht.2⟩, ?_⟩
  let C := fun t => connectedComponentIn (slice f W t) (a t)
  let G := {y | y ∈ C (f y)}
  let P := interior G
  have liftArc (U : Set X) (hu : IsOpen U) (x : X) (hx : f x = o) (hxu : x ∈ U)
      (hs : ∀ᶠ t in 𝓝 o, slice f U t ⊆ C t) : x ∈ P := by
    rw [← hx] at hs
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ y in 𝓝 x, y ∈ C (f y)
    filter_upwards [hu.mem_nhds hxu, (hf.tendsto x).eventually hs] with y hy hy'
    exact hy' ⟨hy, rfl⟩
  have hbp : b ∈ P := by
    apply liftArc B hB b hb.2 hbB
    filter_upwards [hBc, hab] with t ht hat
    exact ht.2.subset_connectedComponentIn hat (fun _ hz => ⟨hBW hz.1, hz.2⟩)
  let S := slice f W o
  let Q := interior (S ∩ P)ᶜ
  have cov : S ⊆ P ∪ Q := by
    intro x hx
    by_cases hp : x ∈ P
    · exact Or.inl hp
    obtain ⟨U, hu, hxu, huw, huc⟩ := ha x hx.2 W hw hx.1
    right
    refine interior_maximal (show U ⊆ (S ∩ P)ᶜ from ?_) hu hxu
    rintro y hy ⟨hys, hyp⟩
    apply hp
    apply liftArc U hu x hx.2 hxu
    obtain ⟨V, _, _, huv, hvc⟩ :=
      ha y hys.2 (U ∩ P) (hu.inter isOpen_interior) ⟨hy, hyp⟩
    filter_upwards [huc, hvc] with t ht hv
    obtain ⟨z, hz⟩ := hv.1
    have he : f z = t := hz.2
    have hzC : z ∈ G := interior_subset (huv hz.1).2
    change z ∈ C (f z) at hzC
    rw [he] at hzC
    unfold C at hzC ⊢
    rw [connectedComponentIn_eq hzC]
    exact ht.2.subset_connectedComponentIn ⟨(huv hz.1).1, hz.2⟩
      (fun _ hw' => ⟨huw hw'.1, hw'.2⟩)
  intro x hx
  change G ∈ 𝓝 x
  apply mem_interior_iff_mem_nhds.mp
  change x ∈ P
  by_contra hn
  obtain ⟨z, hz, hp, hq⟩ := hc.2 P Q isOpen_interior isOpen_interior cov
    ⟨b, hb, hbp⟩ ⟨x, hx, (cov hx).resolve_left hn⟩
  exact (interior_subset hq) ⟨hz, hp⟩

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_72764.main := by
  intro X T _ _ f o n W hf hfcl ha hw hd hcov hc
  have cover := tube (o := o) hfcl (fun x => ∃ i, x ∈ W i) (by
    intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    filter_upwards [(hw i).mem_nhds hi] with y hy
    exact ⟨i, hy⟩)
  have conn : ∀ᶠ t in 𝓝 o, ∀ i, IsConnected (slice f (W i) t) := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨a, hat, har⟩ := reach hf ha (hw i) (hc i)
    have h := tube (o := o) hfcl (fun y => y ∈ W i →
        y ∈ connectedComponentIn (slice f (W i) (f y)) (a (f y))) (by
      intro x hx
      obtain ⟨j, hj⟩ := hcov x hx
      by_cases he : j = i
      · subst j
        exact (har x ⟨hj, hx⟩).mono fun _ hy _ => hy
      filter_upwards [(hw j).mem_nhds hj] with y hy hi
      exact (he (hd j i y hy hi)).elim)
    filter_upwards [hat, h] with t ht ht'
    have eq : connectedComponentIn (slice f (W i) t) (a t) = slice f (W i) t := by
      refine Set.Subset.antisymm (connectedComponentIn_subset _ _) ?_
      intro y hy
      have he : f y = t := hy.2
      have hm := ht' y he hy.1
      rwa [he] at hm
    exact eq ▸ (isConnected_connectedComponentIn_iff.mpr ht :
      IsConnected (connectedComponentIn (slice f (W i) t) (a t)))
  filter_upwards [cover, conn] with t ht hconn
  refine ⟨ht, hconn, ?_, ?_⟩
  · intro i x hx
    let V := ⋃ j, ⋃ (_ : j ≠ i), W j
    have hv : IsOpen V := isOpen_iUnion fun j => isOpen_iUnion fun _ => hw j
    have hdv : Disjoint (W i) V := by
      apply Set.disjoint_left.mpr
      intro y hy hyv
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hyv
      obtain ⟨hne, hyj⟩ := Set.mem_iUnion.mp hj
      exact hne (hd j i y hyj hy)
    let F := f ⁻¹' {t}
    have hs := connectedComponentIn_subset F x
    have hu : connectedComponentIn F x ⊆ W i ∪ V := by
      intro y hy
      obtain ⟨j, hj⟩ := ht y (hs hy)
      by_cases he : j = i
      · exact Or.inl (he ▸ hj)
      exact Or.inr (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨he, hj⟩⟩)
    have hl := isPreconnected_connectedComponentIn.subset_left_of_subset_union
      (hw i) hv hdv hu ⟨x, mem_connectedComponentIn hx.2, hx.1⟩
    exact Set.Subset.antisymm (Set.subset_inter hl hs)
      ((hconn i).2.subset_connectedComponentIn hx Set.inter_subset_right)
  · intro c g hle hchi
    unfold chi at *
    omega
