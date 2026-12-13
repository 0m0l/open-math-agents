import OMAReductions.R_opg_drawing_disconnected_graphs_on_surfaces_R1
import Mathlib

open OMA.S_opg_drawing_disconnected_graphs_on_surfaces
open Set

private lemma vertex_part_of_mem_edge {n : ℕ} {G : SimpleGraph (Fin n)} {X : TopCat}
    (D : Drawing G X) (part : Fin n → Bool) (hp : ∀ u v, G.Adj u v → part u = part v)
    {v : Fin n} {e : Edge G} (hv : D.vertex v ∈ D.edgeImage e) : part v = part e.1.1 := by
  obtain ⟨t, ht⟩ := hv
  rcases D.vertex_on_arc v e t ht.symm with h | h
  · rw [h]
  · rw [h, hp _ _ e.2.2]

private lemma mixed_of_not_disjoint {n : ℕ} {G : SimpleGraph (Fin n)} {X : TopCat}
    (D : Drawing G X) (part : Fin n → Bool) (hp : ∀ u v, G.Adj u v → part u = part v)
    (h : ¬ Disjoint (D.partImage part false) (D.partImage part true)) (b : Bool) :
    ∃ x e f, part e.1.1 = b ∧ part f.1.1 ≠ b ∧ x ∉ range D.vertex ∧
      x ∈ D.edgeImage e ∧ x ∈ D.edgeImage f := by
  rw [Set.disjoint_left] at h
  push Not at h
  obtain ⟨x, hx, hy⟩ := h
  rcases hx with ⟨u, hu, rfl⟩ | ⟨e, he, hxe⟩
  · rcases hy with ⟨v, hv, huv⟩ | ⟨f, hf, huf⟩
    · have h := D.vertex.injective huv
      exact (Bool.false_ne_true (hu.symm.trans ((congrArg part h).symm.trans hv))).elim
    · exact (Bool.false_ne_true (hu.symm.trans ((vertex_part_of_mem_edge D part hp huf).trans hf))).elim
  · rcases hy with ⟨v, hv, rfl⟩ | ⟨f, hf, hxf⟩
    · exact (Bool.false_ne_true (he.symm.trans ((vertex_part_of_mem_edge D part hp hxe).symm.trans hv))).elim
    · have hnot : x ∉ range D.vertex := by
        rintro ⟨v, rfl⟩
        exact Bool.false_ne_true (he.symm.trans ((vertex_part_of_mem_edge D part hp hxe).symm.trans
          ((vertex_part_of_mem_edge D part hp hxf).trans hf)))
      cases b
      · exact ⟨x, e, f, he, by simp [hf], hnot, hxe, hxf⟩
      · exact ⟨x, f, e, hf, by simp [he], hnot, hxf, hxe⟩

private lemma disk_avoiding_kept {n : ℕ} {G : SimpleGraph (Fin n)} (S : Surface)
    (D : Drawing G S.space) (hd : D.IsProper) (part : Fin n → Bool) (b : Bool)
    {x : S.space} {e f : Edge G} (he : part e.1.1 = b) (hf : part f.1.1 ≠ b)
    (hx : x ∉ range D.vertex) (hxe : x ∈ D.edgeImage e) (hxf : x ∈ D.edgeImage f) :
    ∃ F : Plane → S.space, Continuous F ∧ Function.Injective F ∧
      (∀ y, F y ∉ range D.vertex) ∧
      (∀ (g : Edge G), part g.1.1 ≠ b → ∀ y, F y ∉ D.edgeImage g) := by
  classical
  letI : T2Space S.space := S.hausdorff
  have hef : e ≠ f := by rintro rfl; exact hf he
  obtain ⟨_, _, hone, h, hxs, hhx, _, hfaxis⟩ := hd.2 x e f hx hef hxe hxf
  let ClosedObstacles : Set S.space := range D.vertex ∪
    ⋃ g : {g : Edge G // g ≠ e ∧ g ≠ f}, D.edgeImage g.1
  have hClosed : IsClosed ClosedObstacles := by
    refine (Set.finite_range D.vertex).isClosed.union (isClosed_iUnion_of_finite fun g => ?_)
    exact (isCompact_range (D.arc g.1).continuous).isClosed
  have hxO : x ∉ ClosedObstacles := by
    rintro (hx' | hx')
    · exact hx hx'
    · obtain ⟨g,hg⟩ := mem_iUnion.mp hx'
      exact (hone g.1 hg).elim g.2.1 g.2.2
  let U : Set Plane := h '' (h.source \ ClosedObstacles)
  have hU : IsOpen U := h.isOpen_image_of_subset_source (h.open_source.sdiff hClosed) sdiff_subset
  have hU0 : (0 : Plane) ∈ U := ⟨x, ⟨hxs,hxO⟩, hhx⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 hU0
  let p : Plane := PiLp.single 2 (1 : Fin 2) (r/2)
  have hpcoord : p 1 = r/2 := by simp [p]
  have hpU : p ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, show ‖p‖ = ‖r/2‖ by exact PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) (1 : Fin 2) (r/2)]
    rw [Real.norm_of_nonneg (by positivity)]
    linarith)
  have hopen : IsOpen (U ∩ {p : Plane | p 1 ≠ 0}) := by
    have hc : Continuous (fun p : Plane => p 1) := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    exact hU.inter (isOpen_ne.preimage hc)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp hopen p ⟨hpU, by change p 1 ≠ 0; rw [hpcoord]; positivity⟩
  let B := OpenPartialHomeomorph.univBall p δ
  have hs : B.source = Set.univ := OpenPartialHomeomorph.univBall_source _ _
  have hB (y : Plane) : B y ∈ U ∩ {p : Plane | p 1 ≠ 0} := by
    apply hδsub
    rw [← OpenPartialHomeomorph.univBall_target _ hδ]
    exact B.map_source (by simp [hs])
  have hbt (y : Plane) : B y ∈ h.target := by
    obtain ⟨z, hz, heq⟩ := (hB y).1
    exact heq ▸ h.map_source hz.1
  have hbO (y : Plane) : h.symm (B y) ∉ ClosedObstacles := by
    obtain ⟨z, hz, heq⟩ := (hB y).1
    rw [← heq, h.left_inv hz.1]
    exact hz.2
  refine ⟨fun y => h.symm (B y), ?_, ?_, ?_, ?_⟩
  · apply continuousOn_univ.mp
    apply h.continuousOn_symm.comp
    · rw [← hs]; exact B.continuousOn
    · intro y _; exact hbt y
  · intro u v huv
    exact B.injOn (by simp [hs]) (by simp [hs]) (h.symm.injOn (hbt u) (hbt v) huv)
  · intro y hy
    exact hbO y (Or.inl hy)
  · intro g hg y hy
    by_cases hgf : g = f
    · subst g
      have hh : B y ∈ h '' (D.edgeImage f ∩ h.source) :=
        ⟨h.symm (B y), ⟨hy,h.symm.map_source (hbt y)⟩, h.right_inv (hbt y)⟩
      rw [hfaxis] at hh
      exact (hB y).2 hh.2
    · have hge : g ≠ e := by rintro rfl; exact hg he
      exact hbO y (Or.inr (mem_iUnion.mpr ⟨⟨g, hge, hgf⟩,hy⟩))

set_option maxHeartbeats 1000000 in
private lemma redraw_planar_side {n : ℕ} {G : SimpleGraph (Fin n)} (S : Surface)
    (D : Drawing G S.space) (hd : D.IsProper) (part : Fin n → Bool) (b : Bool)
    (hp : ∀ u v, G.Adj u v → part u = part v)
    (P : Drawing (G ⊓ SimpleGraph.fromRel (fun u v => part u = b ∧ part v = b))
      (TopCat.of Plane)) (hP : P.crossings = ∅)
    (F : Plane → S.space) (hFc : Continuous F) (hFi : Function.Injective F)
    (hFv : ∀ y, F y ∉ range D.vertex)
    (hFe : ∀ (g : Edge G), part g.1.1 ≠ b → ∀ y, F y ∉ D.edgeImage g) :
    ∃ D' : Drawing G S.space, D'.IsProper ∧
      ∀ x ∈ D'.crossings, ∃ e f : Edge G, part e.1.1 ≠ b ∧ part f.1.1 ≠ b ∧
        x ∈ D.crossings ∧ x ∈ D.edgeImage e ∧ x ∈ D.edgeImage f ∧ e ≠ f := by
  classical
  let move (e : Edge G) (he : part e.1.1 = b) :
      Edge (G ⊓ SimpleGraph.fromRel (fun u v => part u = b ∧ part v = b)) :=
    ⟨e.1, e.2.1, e.2.2, e.2.1.ne, Or.inl ⟨he, (hp _ _ e.2.2).symm.trans he⟩⟩
  let v (i : Fin n) : S.space := if part i = b then F (P.vertex i) else D.vertex i
  have vm (i : Fin n) (hi : part i = b) : v i = F (P.vertex i) := if_pos hi
  have vk (i : Fin n) (hi : part i ≠ b) : v i = D.vertex i := if_neg hi
  have vinj : Function.Injective v := by
    intro i j hij
    by_cases hi : part i = b <;> by_cases hj : part j = b
    · rw [vm i hi, vm j hj] at hij
      exact P.vertex.injective (hFi hij)
    · rw [vm i hi, vk j hj] at hij
      exact (hFv _ ⟨j, hij.symm⟩).elim
    · rw [vk i hi, vm j hj] at hij
      exact (hFv _ ⟨i, hij⟩).elim
    · rw [vk i hi, vk j hj] at hij
      exact D.vertex.injective hij
  let arc (e : Edge G) : Path (v e.1.1) (v e.1.2) :=
    if he : part e.1.1 = b then
      ((P.arc (move e he)).map hFc).cast (vm _ he) (vm _ ((hp _ _ e.2.2).symm.trans he))
    else
      (D.arc e).cast (vk _ he) (vk _ (fun h => he ((hp _ _ e.2.2).trans h)))
  have am (e : Edge G) (he : part e.1.1 = b) (t : unitInterval) :
      arc e t = F (P.arc (move e he) t) := by
    unfold arc
    rw [dif_pos he]
    rfl
  have ak (e : Edge G) (he : part e.1.1 ≠ b) (t : unitInterval) : arc e t = D.arc e t := by
    unfold arc
    rw [dif_neg he]
    rfl
  let D' : Drawing G S.space :=
    { vertex := ⟨v, vinj⟩
      arc := arc
      arc_injective := by
        intro e t u h
        by_cases he : part e.1.1 = b
        · rw [am e he, am e he] at h
          exact P.arc_injective _ (hFi h)
        · rw [ak e he, ak e he] at h
          exact D.arc_injective e h
      vertex_on_arc := by
        intro i e t h
        change v i = arc e t at h
        by_cases he : part e.1.1 = b <;> by_cases hi : part i = b
        · rw [vm i hi, am e he] at h
          exact P.vertex_on_arc i (move e he) t (hFi h)
        · rw [vk i hi, am e he] at h
          exact (hFv _ ⟨i,h⟩).elim
        · rw [vm i hi, ak e he] at h
          exact (hFe e he _ ⟨t,h.symm⟩).elim
        · rw [vk i hi, ak e he] at h
          exact D.vertex_on_arc i e t h }
  have ik (e : Edge G) (he : part e.1.1 ≠ b) : D'.edgeImage e = D.edgeImage e := by
    ext x
    change (∃ t : unitInterval, arc e t = x) ↔ ∃ t : unitInterval, D.arc e t = x
    simp_rw [ak e he]
  have noOldVertex (x : S.space) (e : Edge G) (he : part e.1.1 ≠ b)
      (hx : x ∉ range D'.vertex) (hxe : x ∈ D.edgeImage e) : x ∉ range D.vertex := by
    rintro ⟨i, rfl⟩
    have hi : part i ≠ b := fun h => he ((vertex_part_of_mem_edge D part hp hxe).symm.trans h)
    exact hx ⟨i, vk i hi⟩
  have bothKept (x : S.space) (e f : Edge G) (hx : x ∉ range D'.vertex) (hef : e ≠ f)
      (hxe : x ∈ D'.edgeImage e) (hxf : x ∈ D'.edgeImage f) :
      part e.1.1 ≠ b ∧ part f.1.1 ≠ b := by
    by_cases he : part e.1.1 = b <;> by_cases hf : part f.1.1 = b
    · exfalso
      obtain ⟨t, ht⟩ := hxe
      obtain ⟨u, hu⟩ := hxf
      change arc e t = x at ht
      change arc f u = x at hu
      rw [am e he] at ht
      rw [am f hf] at hu
      have hEq := hFi (ht.trans hu.symm)
      have hne : move e he ≠ move f hf := fun hh => hef (Subtype.ext (congrArg (fun g : Edge (G ⊓ SimpleGraph.fromRel (fun u v => part u = b ∧ part v = b)) => g.1) hh))
      by_cases hv : P.arc (move e he) t ∈ range P.vertex
      · obtain ⟨i, hi⟩ := hv
        have heP := P.vertex_on_arc i (move e he) t hi
        have hpart : part i = b := by
          rcases heP with rfl | rfl
          · exact he
          · exact (hp _ _ e.2.2).symm.trans he
        exact hx ⟨i, (vm i hpart).trans ((congrArg F hi).trans ht)⟩
      · have hcross : P.arc (move e he) t ∈ P.crossings :=
          ⟨hv, move e he, move f hf, hne, ⟨t, rfl⟩, ⟨u, hEq.symm⟩⟩
        rw [hP] at hcross
        exact hcross
    · obtain ⟨t, ht⟩ := hxe
      change arc e t = x at ht
      rw [am e he] at ht
      rw [ik f hf, ← ht] at hxf
      exact (hFe f hf _ hxf).elim
    · obtain ⟨t, ht⟩ := hxf
      change arc f t = x at ht
      rw [am f hf] at ht
      rw [ik e he, ← ht] at hxe
      exact (hFe e he _ hxe).elim
    · exact ⟨he, hf⟩
  have evidence (x : S.space) (hx : x ∈ D'.crossings) :
      ∃ e f : Edge G, part e.1.1 ≠ b ∧ part f.1.1 ≠ b ∧
        x ∈ D.crossings ∧ x ∈ D.edgeImage e ∧ x ∈ D.edgeImage f ∧ e ≠ f := by
    obtain ⟨hn, e, f, hef, he, hf⟩ := hx
    obtain ⟨hek, hfk⟩ := bothKept x e f hn hef he hf
    rw [ik e hek] at he
    rw [ik f hfk] at hf
    exact ⟨e, f, hek, hfk, ⟨noOldVertex x e hek hn he, e, f, hef, he, hf⟩, he, hf, hef⟩
  refine ⟨D', ⟨hd.1.subset (fun x hx => ?_), ?_⟩, evidence⟩
  · obtain ⟨_, _, _, _, h, _⟩ := evidence x hx
    exact h
  · intro x e f hx hef he hf
    obtain ⟨hek, hfk⟩ := bothKept x e f hx hef he hf
    rw [ik e hek] at he
    rw [ik f hfk] at hf
    obtain ⟨hdis, hunique, htwo, h, hsource, hzero, haxis₁, haxis₂⟩ :=
      hd.2 x e f (noOldVertex x e hek hx he) hef he hf
    refine ⟨hdis, ?_, ?_, h, hsource, hzero, ?_, ?_⟩
    · intro y hy hye hyf
      rw [ik e hek] at hye
      rw [ik f hfk] at hyf
      exact hunique y (noOldVertex y e hek hy hye) hye hyf
    · intro g hg
      have hgk : part g.1.1 ≠ b := by
        intro hgm
        obtain ⟨t, ht⟩ := hg
        change arc g t = x at ht
        rw [am g hgm] at ht
        exact hFe e hek _ (ht.symm ▸ he)
      exact htwo g ((ik g hgk) ▸ hg)
    · rw [ik e hek]; exact haxis₁
    · rw [ik f hfk]; exact haxis₂

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_opg_drawing_disconnected_graphs_on_surfaces_R1.H1 := by
  intro S n G part hp hplane D hd hmin
  obtain ⟨b, P, hP⟩ := hplane
  by_contra hnd
  obtain ⟨x, e, f, he, hf, hx, hxe, hxf⟩ := mixed_of_not_disjoint D part hp hnd b
  obtain ⟨F, hFc, hFi, hFv, hFe⟩ := disk_avoiding_kept S D hd part b he hf hx hxe hxf
  obtain ⟨D', hd', evidence⟩ := redraw_planar_side S D hd part b hp P hP F hFc hFi hFv hFe
  have hef : e ≠ f := fun h => hf (h ▸ he)
  have hsub : D'.crossings ⊆ D.crossings := by
    intro y hy
    obtain ⟨_,_,_,_,h,_⟩ := evidence y hy
    exact h
  have hxc : x ∈ D.crossings := ⟨hx,e,f,hef,hxe,hxf⟩
  have hx' : x ∉ D'.crossings := by
    intro hx'
    obtain ⟨g₁,g₂,hg₁,hg₂,_,hxg₁,hxg₂,hg⟩ := evidence x hx'
    have htwo := (hd.2 x e f hx hef hxe hxf).2.2.1
    have hh₁ : g₁ = f := (htwo g₁ hxg₁).resolve_left fun h => hg₁ (h.symm ▸ he)
    have hh₂ : g₂ = f := (htwo g₂ hxg₂).resolve_left fun h => hg₂ (h.symm ▸ he)
    exact hg (hh₁.trans hh₂.symm)
  exact (Nat.not_lt_of_ge (hmin D' hd')) (Set.ncard_lt_ncard ((ssubset_iff_of_subset hsub).2 ⟨x,hxc,hx'⟩) hd.1)
