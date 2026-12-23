import OMAStatements.S_mo_471912
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Topology.Algebra.Group.Pointwise

import Mathlib.GroupTheory.Schreier

open scoped Pointwise commutatorElement ContDiff Manifold
open Set Topology

namespace OMA.Mo471912

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]

private theorem finite_preimage (D : Subgroup G) [DiscreteTopology D]
    {K : Set G} (hK : IsCompact K) : {x : D | (x : G) ∈ K}.Finite :=
  (D.isClosed_of_discrete.isClosedEmbedding_subtypeVal.isCompact_preimage hK).finite_of_discrete

private theorem lattice_fg [ConnectedSpace G] [WeaklyLocallyCompactSpace G]
    (D : Subgroup G) [DiscreteTopology D] [CompactSpace (G ⧸ D)] : Group.FG D := by
  classical
  let q : G → G ⧸ D := QuotientGroup.mk
  have hq : IsOpenMap q := QuotientGroup.isOpenMap_coe
  choose C hC hCn using fun x : G => exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : G => q '' interior (C x)) (fun x => hq _ isOpen_interior) (by
      intro y _
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      exact mem_iUnion.mpr ⟨x, mem_image_of_mem q (mem_interior_iff_mem_nhds.mpr (hCn x))⟩)
  let U : Set G := ⋃ x ∈ t, interior (C x)
  let K : Set G := ⋃ x ∈ t, C x
  have hU : IsOpen U := isOpen_iUnion fun x => isOpen_iUnion fun _ => isOpen_interior
  have hK : IsCompact K := Set.Finite.isCompact_biUnion t.finite_toSet fun x _ => hC x
  have hUK : U ⊆ K := iUnion₂_mono fun _ _ => interior_subset
  have covered (x : G) : ∃ d : D, ∃ u ∈ U, u * (d : G) = x := by
    obtain ⟨y, hy, u, hu, he⟩ := mem_iUnion₂.mp (ht (mem_univ (q x)))
    have hd : u⁻¹ * x ∈ D := QuotientGroup.eq.mp he
    exact ⟨⟨_, hd⟩, u, mem_iUnion₂.mpr ⟨y, hy, hu⟩, by simp⟩
  let S : Set D := {d | (d : G) ∈ K⁻¹ * K}
  let H := Subgroup.closure S
  let V (d : D) : Set G := (fun u : G => u * (d : G)) '' U
  have hV (d : D) : IsOpen (V d) := isOpenMap_mul_right _ _ hU
  have overlap {a b : D} {x : G} (ha : x ∈ V a) (hb : x ∈ V b) :
      a * b⁻¹ ∈ H := by
    obtain ⟨u, hu, rfl⟩ := ha
    obtain ⟨v, hv, he⟩ := hb
    apply Subgroup.subset_closure
    change (↑(a * b⁻¹) : G) ∈ K⁻¹ * K
    refine ⟨u⁻¹, Set.inv_mem_inv.mpr (hUK hu), v, hUK hv, ?_⟩
    change u⁻¹ * v = (a : G) * (b : G)⁻¹
    change v * (b : G) = u * (a : G) at he
    calc
      u⁻¹ * v = u⁻¹ * ((v * (b : G)) * (b : G)⁻¹) := by simp
      _ = (a : G) * (b : G)⁻¹ := by rw [he]; group
  let W : Set G := ⋃ d ∈ H, V d
  have hw : IsClopen W := by
    refine ⟨?_, isOpen_iUnion fun d => isOpen_iUnion fun _ => hV d⟩
    apply isOpen_compl_iff.mp
    have hc : Wᶜ = ⋃ d ∈ (H : Set D)ᶜ, V d := by
      ext x
      constructor
      · intro hx
        obtain ⟨d,u,hu,rfl⟩ := covered x
        refine mem_iUnion₂.mpr ⟨d, ?_, ⟨u,hu,rfl⟩⟩
        exact fun hd => hx (mem_iUnion₂.mpr ⟨d, hd, u, hu, rfl⟩)
      · intro hx hx'
        obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp hx
        obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx'
        exact ha (by simpa using H.mul_mem (overlap hxa hxb) hb)
    rw [hc]
    exact isOpen_iUnion fun d => isOpen_iUnion fun _ => hV d
  obtain ⟨d,u,hu,_⟩ := covered 1
  have hWu : u ∈ W := mem_iUnion₂.mpr ⟨1,H.one_mem,u,hu,mul_one _⟩
  have hWall : W = univ := hw.eq_univ ⟨u,hWu⟩
  have hHt : H = ⊤ := by
    apply top_unique
    intro a _
    have hx : u * (a : G) ∈ W := hWall.symm ▸ mem_univ _
    obtain ⟨b,hb,hxb⟩ := mem_iUnion₂.mp hx
    simpa using H.mul_mem (overlap ⟨u,hu,rfl⟩ hxb) hb
  exact ⟨⟨(finite_preimage D (hK.inv.mul hK)).toFinset, by simpa [S, H] using hHt⟩⟩

end OMA.Mo471912

open Set Subgroup

namespace OMA.Mo471912

private theorem commutator_normal_generators {G : Type*} [Group G]
    {S T : Set G} (hS : closure S = ⊤) :
    ⁅normalClosure T, (⊤ : Subgroup G)⁆ =
      normalClosure (Set.image2 (fun t s : G => ⁅t, s⁆) T S) := by
  let B := normalClosure (Set.image2 (fun t s : G => ⁅t, s⁆) T S)
  let q := QuotientGroup.mk' B
  apply le_antisymm
  · have hc : normalClosure T ≤ (Subgroup.center (G ⧸ B)).comap q := by
      apply normalClosure_le_normal
      intro t ht
      change q t ∈ Subgroup.center (G ⧸ B)
      apply Subgroup.mem_center_iff.mpr
      have hh : closure S ≤ (Subgroup.centralizer ({q t} : Set (G ⧸ B))).comap q := by
        rw [Subgroup.closure_le]
        intro s hs
        have h : q ⁅t,s⁆ = 1 :=
          (QuotientGroup.eq_one_iff _).mpr (subset_normalClosure ⟨t, ht, s, hs, rfl⟩)
        rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm] at h
        exact Subgroup.mem_centralizer_iff.mpr (by simpa using h)
      intro y
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective B y
      have hg : g ∈ closure S := by rw [hS]; exact mem_top g
      have h := hh hg
      exact (Subgroup.mem_centralizer_iff.mp h _ (Set.mem_singleton _)).symm
    apply commutator_le.mpr
    intro t ht s _
    have h := Subgroup.mem_center_iff.mp (hc ht) (q s)
    exact (QuotientGroup.eq_one_iff _).mp (by
      change q ⁅t,s⁆ = 1
      rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact h.symm)
  · apply normalClosure_le_normal
    rintro _ ⟨t, ht, s, _, rfl⟩
    exact commutator_mem_commutator (subset_normalClosure ht) (mem_top s)

private theorem lower_normal_fg {G : Type*} [Group G] [Group.FG G] (n : ℕ) :
    ∃ T : Set G, T.Finite ∧ normalClosure T = (⊤ : Subgroup G).lowerCentralSeries n := by
  obtain ⟨S, hS, hf⟩ := Group.fg_iff.mp (inferInstance : Group.FG G)
  induction n with
  | zero =>
    exact ⟨S, hf, top_unique (hS ▸ closure_le_normalClosure)⟩
  | succ n ih =>
    obtain ⟨T, ht, he⟩ := ih
    refine ⟨Set.image2 (fun t s : G => ⁅t,s⁆) T S, ht.image2 _ hf, ?_⟩
    rw [Subgroup.lowerCentralSeries_succ, ← he, commutator_normal_generators hS]

private theorem central_normal {G : Type*} [Group G] {A : Subgroup G}
    (hA : A ≤ Subgroup.center G) : A.Normal :=
  ⟨fun a ha g => by
    rw [Subgroup.mem_center_iff.mp (hA ha) g, mul_assoc, mul_inv_cancel, mul_one]
    exact ha⟩

private theorem maximal_avoiding {G : Type*} [Group G] {x : G} (hx : x ≠ 1) :
    ∃ A : Subgroup G, ∃ _ : A.Normal, x ∉ A ∧
      ∀ B : Subgroup (G ⧸ A), B.Normal → B ≠ ⊥ → QuotientGroup.mk' A x ∈ B := by
  let s : Set (Subgroup G) := {A | A.Normal ∧ x ∉ A}
  obtain ⟨A, _, hm⟩ := zorn_le_nonempty₀ s (fun c hcs hc y hy => by
    refine ⟨sSup c, ⟨Subgroup.sSup_normal c (fun B hB => (hcs hB).1), ?_⟩,
      fun z hz => le_sSup hz⟩
    intro hx'
    obtain ⟨B,hB,hxB⟩ := (Subgroup.mem_sSup_of_directedOn ⟨y,hy⟩ hc.directedOn).mp hx'
    exact (hcs hB).2 hxB) ⊥ ⟨inferInstance, by simpa using hx⟩
  haveI : A.Normal := hm.prop.1
  refine ⟨A, inferInstance, hm.prop.2, ?_⟩
  intro B hB hn
  by_contra h
  haveI : B.Normal := hB
  have hle : A ≤ B.comap (QuotientGroup.mk' A) := by
    intro a ha
    change (a : G ⧸ A) ∈ B
    rw [(QuotientGroup.eq_one_iff a).mpr ha]
    exact B.one_mem
  have he : B.comap (QuotientGroup.mk' A) = A :=
    le_antisymm (hm.2 ⟨inferInstance, h⟩ hle) hle
  apply hn
  apply bot_unique
  intro b hb
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective A b
  exact mem_bot.mpr ((QuotientGroup.eq_one_iff a).mpr (he ▸ hb))

private theorem torsion_of_central {G : Type*} [Group G] {x : G} (hx : x ≠ 1)
    (h : ∀ B : Subgroup G, B.Normal → B ≠ ⊥ → x ∈ B)
    {z : G} (hz : z ∈ Subgroup.center G) : IsOfFinOrder z := by
  by_contra hn
  have hi := injective_zpow_iff_not_isOfFinOrder.mpr hn
  have hp (k : ℤ) (hk : k ≠ 0) : x ∈ zpowers (z ^ k) := by
    apply h _ (central_normal (zpowers_le.mpr ((Subgroup.center G).zpow_mem hz k)))
    intro he
    have hzk : z ^ k = 1 := mem_bot.mp (he ▸ mem_zpowers (z ^ k))
    exact hk (hi (hzk.trans (zpow_zero z).symm))
  obtain ⟨u, hu⟩ := mem_zpowers_iff.mp (by simpa using hp 1 one_ne_zero : x ∈ zpowers z)
  have hu₀ : u ≠ 0 := by
    intro hu'
    exact hx (by simpa [hu'] using hu.symm)
  obtain ⟨v,hv⟩ := mem_zpowers_iff.mp (hp (u * 2) (mul_ne_zero hu₀ (by decide)))
  have he : u * (2 * v) = u * 1 := by
    rw [← mul_assoc, mul_one]
    apply hi
    change z ^ (u * 2 * v) = z ^ u
    rw [zpow_mul, hv, hu]
  have hh : 2 * v = 1 := mul_left_cancel₀ hu₀ he
  omega


private theorem finite_last {G : Type*} [Group G] [Group.FG G] {x : G}
    (hx : x ≠ 1) (hm : ∀ B : Subgroup G, B.Normal → B ≠ ⊥ → x ∈ B)
    (n : ℕ) (h : (⊤ : Subgroup G).lowerCentralSeries (n + 1) = ⊥) :
    Finite ((⊤ : Subgroup G).lowerCentralSeries n) := by
  let L := (⊤ : Subgroup G).lowerCentralSeries n
  have hL : L ≤ Subgroup.center G :=
    commutator_top_right_eq_bot_iff_le_center.mp (by simpa only [Subgroup.lowerCentralSeries_succ] using h)
  obtain ⟨T, ht, he⟩ := lower_normal_fg (G := G) n
  have hT : T ⊆ Subgroup.center G := fun t ht => hL (show t ∈ L by
    change t ∈ (⊤ : Subgroup G).lowerCentralSeries n
    rw [← he]
    exact subset_normalClosure ht)
  have hc : Group.conjugatesOfSet T ⊆ T := by
    intro a ha
    obtain ⟨t, ht, ht'⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨g, rfl⟩ := isConj_iff.mp ht'
    rwa [Subgroup.mem_center_iff.mp (hT ht) g, mul_assoc, mul_inv_cancel, mul_one]
  haveI : Group.FG L := (Group.fg_iff_subgroup_fg L).mpr
    (Subgroup.fg_iff L |>.mpr ⟨T, le_antisymm
      (closure_le_normalClosure.trans he.le)
      (by change (⊤ : Subgroup G).lowerCentralSeries n ≤ closure T
          rw [← he]
          exact closure_mono hc), ht⟩)
  letI : CommGroup L := Group.commGroupOfCenterEqTop (by
    apply top_unique
    intro a _
    exact Subgroup.mem_center_iff.mpr fun b =>
      Subtype.ext (Subgroup.mem_center_iff.mp (hL a.property) b))
  apply CommGroup.finite_of_fg_isMulTorsion
  intro a
  obtain ⟨m, hm, ha⟩ := isOfFinOrder_iff_pow_eq_one.mp
    (torsion_of_central hx hm (hL a.property))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, Subtype.ext ha⟩

private theorem finite_index_lower_class {G : Type*} [Group G] [Group.FG G] (n : ℕ)
    (h : (⊤ : Subgroup G).lowerCentralSeries (n + 2) = ⊥)
    [Finite ((⊤ : Subgroup G).lowerCentralSeries (n + 1))] :
    ∃ H : Subgroup G, H.FiniteIndex ∧ (⊤ : Subgroup H).lowerCentralSeries (n + 1) = ⊥ := by
  let A := (⊤ : Subgroup G).lowerCentralSeries n
  let L := (⊤ : Subgroup G).lowerCentralSeries (n + 1)
  have hL : L ≤ Subgroup.center G :=
    commutator_top_right_eq_bot_iff_le_center.mp (by
      rw [← Subgroup.lowerCentralSeries_succ]
      exact h)
  obtain ⟨T, ht, hT⟩ := lower_normal_fg (G := G) n
  letI : Finite T := ht
  have hTA : T ⊆ A := by
    change T ⊆ ((⊤ : Subgroup G).lowerCentralSeries n : Set G)
    rw [← hT]
    exact subset_normalClosure
  have hc (g : G) {t : G} (ht : t ∈ A) : ⁅g,t⁆ ∈ L := by
    rw [← commutatorElement_inv]
    exact L.inv_mem (commutator_mem_commutator ht (mem_top g))
  let f : G →* (T → L) :=
    { toFun := fun g t => ⟨⁅g,(t : G)⁆, hc g (hTA t.property)⟩
      map_one' := by ext t; simp
      map_mul' := fun a b => by
        ext t
        change ⁅a * b,(t : G)⁆ = ⁅a,(t : G)⁆ * ⁅b,(t : G)⁆
        rw [commutatorElement_mul_left_eq_conj_mul,
          Subgroup.mem_center_iff.mp (hL (hc b (hTA t.property))) a]
        calc
          _ = ⁅b,(t : G)⁆ * ⁅a,(t : G)⁆ := by group
          _ = _ := Subgroup.mem_center_iff.mp (hL (hc a (hTA t.property))) _ }
  refine ⟨f.ker, inferInstance, ?_⟩
  have hcomm (g : G) (hg : g ∈ f.ker) : A ≤ Subgroup.centralizer ({g} : Set G) := by
    change (⊤ : Subgroup G).lowerCentralSeries n ≤ _
    rw [← hT]
    change closure (Group.conjugatesOfSet T) ≤ _
    rw [Subgroup.closure_le]
    intro a ha
    obtain ⟨t, ht, hta⟩ := Group.mem_conjugatesOfSet_iff.mp ha
    obtain ⟨b, rfl⟩ := isConj_iff.mp hta
    have hgt : g * t = t * g := commutatorElement_eq_one_iff_mul_comm.mp
      (congrArg Subtype.val (congrFun (MonoidHom.mem_ker.mp hg) (⟨t, ht⟩ : T)))
    apply Subgroup.mem_centralizer_iff.mpr
    intro k hk
    have hkg : k = g := Set.mem_singleton_iff.mp hk
    subst k
    calc
      g * (b * t * b⁻¹) = g * (⁅b,t⁆ * t) := by
        rw [commutatorElement_def]
        group
      _ = (⁅b,t⁆ * t) * g := by
        rw [← mul_assoc, Subgroup.mem_center_iff.mp (hL (hc b (hTA ht))) g,
          mul_assoc, hgt, ← mul_assoc]
      _ = (b * t * b⁻¹) * g := by
        rw [commutatorElement_def]
        group
  let j := f.ker.subtype
  have hj : MonoidHom.ker j = ⊥ := by
    ext a
    change (a : G) = 1 ↔ a = 1
    exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  apply le_antisymm _ bot_le
  rw [← hj]
  intro a ha
  have hh : ((⊤ : Subgroup f.ker).lowerCentralSeries (n + 1)).map j ≤ ⊥ := by
    rw [map_lowerCentralSeries, Subgroup.lowerCentralSeries_succ]
    apply commutator_le.mpr
    intro u hu v hv
    have huA : u ∈ A := lowerCentralSeries_mono n le_top hu
    obtain ⟨v, _, rfl⟩ := hv
    exact mem_bot.mpr (commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_centralizer_iff.mp (hcomm _ v.property huA) _ (mem_singleton _)).symm)
  exact hh (mem_map_of_mem j ha)


universe u

private theorem finite_index_map_subtype {G : Type*} [Group G]
    (H : Subgroup G) [H.FiniteIndex] (B : Subgroup H) [B.FiniteIndex] :
    (B.map H.subtype).FiniteIndex := by
  apply Subgroup.finiteIndex_iff.mpr
  rw [← Subgroup.relIndex_mul_index (Subgroup.map_subtype_le B)]
  have he : (B.map H.subtype).relIndex H = B.index := by
    unfold Subgroup.relIndex
    rw [← Subgroup.comap_subtype, Subgroup.comap_map_eq_self_of_injective Subtype.coe_injective]
  rw [he]
  exact mul_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := B))
    (Subgroup.FiniteIndex.index_ne_zero (H := H))

private theorem separate (c : ℕ) {G : Type u} [Group G] [Group.FG G]
    (hc : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (x : G) (hx : x ≠ 1) :
    ∃ B : Subgroup G, B.Normal ∧ B.FiniteIndex ∧ x ∉ B := by
  induction c generalizing G with
  | zero =>
    exact (hx (Subgroup.mem_bot.mp (hc ▸ Subgroup.mem_top x))).elim
  | succ c ih =>
    obtain ⟨A, hA, hxA, hm⟩ := maximal_avoiding hx
    let Q := G ⧸ A
    let q : G →* Q := QuotientGroup.mk' A
    have hq : Function.Surjective q := QuotientGroup.mk'_surjective A
    have hQ : (⊤ : Subgroup Q).lowerCentralSeries (c + 1) = ⊥ := by
      have hh := congrArg (Subgroup.map q) hc
      simpa only [Subgroup.map_lowerCentralSeries, Subgroup.map_top_of_surjective q hq,
        Subgroup.map_bot] using hh
    have hy : q x ≠ 1 := fun h => hxA ((QuotientGroup.eq_one_iff x).mp h)
    haveI : Group.FG Q := Group.fg_of_surjective hq
    haveI : Finite ((⊤ : Subgroup Q).lowerCentralSeries c) := finite_last hy hm c hQ
    suffices h : ∃ B : Subgroup Q, B.Normal ∧ B.FiniteIndex ∧ q x ∉ B by
      obtain ⟨B,hB,hBi,hxB⟩ := h
      let f := (QuotientGroup.mk' B).comp q
      haveI : Finite (Q ⧸ B) := inferInstance
      exact ⟨f.ker, inferInstance, inferInstance,
        fun hh => hxB ((QuotientGroup.eq_one_iff (q x)).mp (MonoidHom.mem_ker.mp hh))⟩
    cases c with
    | zero =>
      have htop : Finite (⊤ : Subgroup Q) := by
        simpa only [Subgroup.lowerCentralSeries_zero] using
          (show Finite ((⊤ : Subgroup Q).lowerCentralSeries 0) from inferInstance)
      exact ⟨⊥, inferInstance,
        @Subgroup.finiteIndex_of_finite Q _ ⊥ (@Finite.of_equiv _ _ htop Subgroup.topEquiv.toEquiv),
        fun h => hy (Subgroup.mem_bot.mp h)⟩
    | succ n =>
      obtain ⟨H, hHi, hH⟩ := finite_index_lower_class n hQ
      by_cases hmem : q x ∈ H
      · haveI : Group.FG H := H.fg_of_index_ne_zero
        obtain ⟨B, _, hBi, hxB⟩ := ih hH ⟨q x, hmem⟩
          (fun h => hy (congrArg Subtype.val h))
        let C := B.map H.subtype
        haveI : C.FiniteIndex := finite_index_map_subtype H B
        refine ⟨C.normalCore, inferInstance, inferInstance, fun h => hxB ?_⟩
        obtain ⟨b,hb,he⟩ := Subgroup.mem_map.mp (C.normalCore_le h)
        exact (Subtype.ext he : b = ⟨q x,hmem⟩) ▸ hb
      · exact ⟨H.normalCore, inferInstance, inferInstance, fun h => hmem (H.normalCore_le h)⟩

private theorem avoid_finite {G : Type*} [Group G] [Group.FG G] [Group.IsNilpotent G]
    (s : Finset G) :
    ∃ B : Subgroup G, B.Normal ∧ B.FiniteIndex ∧ ∀ x ∈ s, x ∈ B → x = 1 := by
  classical
  obtain ⟨c,hc⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent G)
  induction s using Finset.induction_on with
  | empty => exact ⟨⊤, inferInstance, inferInstance, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨B,hBn,hBi,hB⟩ := ih
    by_cases hx : x = 1
    · exact ⟨B,hBn,hBi,fun y hy hyB => by
        rcases Finset.mem_insert.mp hy with rfl | hs
        · exact hx
        · exact hB y hs hyB⟩
    · obtain ⟨C,hCn,hCi,hC⟩ := separate c hc x hx
      exact ⟨B ⊓ C, inferInstance, inferInstance, fun y hy hyBC => by
        rcases Finset.mem_insert.mp hy with rfl | hs
        · exact (hC hyBC.2).elim
        · exact hB y hs hyBC.1⟩

end OMA.Mo471912

theorem OMA.solution : type_of% @OMA.S_mo_471912.main := by
  intro n N _ _ _ _ _ _ _ _ D _ _ K hK
  letI : IsTopologicalGroup N := topologicalGroup_of_lieGroup (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞
  letI : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin n)) N
  letI : Group.FG D := OMA.Mo471912.lattice_fg D
  classical
  let S := (OMA.Mo471912.finite_preimage D hK).toFinset
  obtain ⟨B,hBn,hBi,hB⟩ := OMA.Mo471912.avoid_finite S
  exact ⟨B,hBn,hBi,fun x hx hk => hB x ((by simpa [S] using hk)) hx⟩
