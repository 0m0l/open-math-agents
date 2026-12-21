import OMAStatements.S_mo_244692

open OMA.S_mo_244692
open Set hiding center
open scoped Sym2

namespace OMA.P_mo_244692

lemma sq_zero : square 0 = Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
  simp [square, center]

lemma sq_closed (c : Cell) : IsClosed (square c) := isClosed_Icc.prod isClosed_Icc

lemma sq_int (c : Cell) : interior (square c) =
    Ioo ((center c).1 - 2) ((center c).1 + 2) ×ˢ
    Ioo ((center c).2 - 2) ((center c).2 + 2) := by
  rw [square, interior_prod_eq, interior_Icc, interior_Icc]

lemma sq_homeo : Nonempty (square 0 ≃ₜ Metric.closedBall (0 : ℂ) 1) := by
  let e := Complex.equivRealProdCLM
  let s := e.symm '' square 0
  have hc : Convex ℝ (square 0) := (convex_Icc ..).prod (convex_Icc ..)
  have hs : IsCompact (square 0) := isCompact_Icc.prod isCompact_Icc
  have hsc : IsCompact s := hs.image e.symm.continuous
  have hn : (interior (square 0)).Nonempty := by
    refine ⟨(0,0), ?_⟩
    rw [sq_int]
    norm_num [center]
  have hsn : (interior s).Nonempty := by
    change (interior (e.symm.toHomeomorph '' square 0)).Nonempty
    rw [← e.symm.toHomeomorph.image_interior]
    exact hn.image _
  obtain ⟨h, _, hh, _⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    (hc.linear_image e.symm.toLinearEquiv.toLinearMap) hsn hsc.isBounded
  change h '' closure s = Metric.closedBall (0 : ℂ) 1 at hh
  rw [hsc.isClosed.closure_eq] at hh
  exact ⟨(e.symm.toHomeomorph.image (square 0)).trans ((h.image s).trans (Homeomorph.setCongr hh))⟩

lemma interval_unique (a b : ℤ) (x : ℝ)
    (ha : x ∈ Ioo (4 * (a : ℝ) - 2) (4 * (a : ℝ) + 2))
    (hb : x ∈ Icc (4 * (b : ℝ) - 2) (4 * (b : ℝ) + 2)) : a = b := by
  rcases ha with ⟨ha₁, ha₂⟩
  rcases hb with ⟨hb₁, hb₂⟩
  have h₁ : (a : ℝ) < (b : ℝ) + 1 := by linarith
  have h₂ : (b : ℝ) < (a : ℝ) + 1 := by linarith
  have h₃ : a < b + 1 := by exact_mod_cast h₁
  have h₄ : b < a + 1 := by exact_mod_cast h₂
  omega

lemma interior_unique (c d : Cell) (p : ℝ × ℝ)
    (hc : p ∈ interior (square c)) (hd : p ∈ square d) : c = d := by
  rw [sq_int] at hc
  exact Prod.ext (interval_unique _ _ _ hc.1 hd.1) (interval_unique _ _ _ hc.2 hd.2)

lemma root_tip_ne (c : Cell) (k : Fin 6) : root c ≠ tip c k := by
  fin_cases k <;> simp [root, tip]

lemma tip_inj (c : Cell) : Function.Injective (tip c) := by
  rcases c with ⟨a,b⟩
  intro k l h
  fin_cases k <;> fin_cases l <;> simp_all [tip] <;> omega

lemma root_tip_adj (c : Cell) (k : Fin 6) : graph.Adj (root c) (tip c k) := by
  rw [graph, SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨(c,k), rfl⟩, root_tip_ne c k⟩

lemma rstep (a b : ℤ) : graph.Reachable (root (a,b)) (root (a+1,b)) := by
  have h := (root_tip_adj (a,b) 0).reachable
  have h' := (root_tip_adj (a+1,b) 1).reachable
  exact h.trans (by simpa [tip] using h'.symm)

lemma ustep (a b : ℤ) : graph.Reachable (root (a,b)) (root (a,b+1)) := by
  have h := (root_tip_adj (a,b) 2).reachable
  have h' := (root_tip_adj (a,b+1) 3).reachable
  exact h.trans (by simpa [tip] using h'.symm)

lemma graph_conn : graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨root 0, ?_⟩
  have hx (a : ℤ) : graph.Reachable (root 0) (root (a,0)) := by
    induction a using Int.induction_on with
    | zero => exact .refl _
    | succ i ih => exact ih.trans (rstep i 0)
    | pred i ih => exact ih.trans (by simpa using (rstep (-(i : ℤ)-1) 0).symm)
  have hy (a b : ℤ) : graph.Reachable (root (a,0)) (root (a,b)) := by
    induction b using Int.induction_on with
    | zero => exact .refl _
    | succ i ih => exact ih.trans (ustep a i)
    | pred i ih => exact ih.trans (by simpa using (ustep a (-(i : ℤ)-1)).symm)
  rintro ⟨⟨a,b⟩, k⟩
  apply (hx a).trans
  apply (hy a b).trans
  fin_cases k
  · exact .refl _
  · exact (root_tip_adj (a,b) 0).reachable
  · exact (root_tip_adj (a,b) 2).reachable
  · exact (root_tip_adj (a,b) 4).reachable
  · exact (root_tip_adj (a,b) 5).reachable

def motifFlip (v : Vertex) : Vertex :=
  (v.1, if v.1 = 0 then Equiv.swap (3 : Fin 5) 4 v.2 else v.2)

lemma flip_flip (v : Vertex) : motifFlip (motifFlip v) = v := by
  rcases v with ⟨c,k⟩
  by_cases h : c = 0 <;> simp [motifFlip, h, Equiv.swap_apply_self]

lemma flip_root (c : Cell) : motifFlip (root c) = root c := by
  simp [motifFlip, root, Equiv.swap_apply_def]

lemma flip_tip (c : Cell) (k : Fin 6) : ∃ l : Fin 6, motifFlip (tip c k) = tip c l := by
  fin_cases k
  · exact ⟨0, by simp [motifFlip, tip, Equiv.swap_apply_def]⟩
  · exact ⟨1, by simp [motifFlip, tip, Equiv.swap_apply_def]⟩
  · exact ⟨2, by simp [motifFlip, tip, Equiv.swap_apply_def]⟩
  · exact ⟨3, by simp [motifFlip, tip, Equiv.swap_apply_def]⟩
  · by_cases h : c = 0
    · exact ⟨5, by simp [motifFlip, tip, h, Equiv.swap_apply_def]⟩
    · exact ⟨4, by simp [motifFlip, tip, h]⟩
  · by_cases h : c = 0
    · exact ⟨4, by simp [motifFlip, tip, h, Equiv.swap_apply_def]⟩
    · exact ⟨5, by simp [motifFlip, tip, h]⟩

lemma flip_adj {v w : Vertex} (h : graph.Adj v w) : graph.Adj (motifFlip v) (motifFlip w) := by
  rw [graph, SimpleGraph.fromEdgeSet_adj] at h
  obtain ⟨⟨⟨c,k⟩, he⟩, _⟩ := h
  change s(root c, tip c k) = s(v,w) at he
  obtain ⟨l, hl⟩ := flip_tip c k
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [flip_root, hl]
    exact root_tip_adj c l
  · rw [flip_root, hl]
    exact (root_tip_adj c l).symm

def flipIso : graph ≃g graph where
  toEquiv := ⟨motifFlip, motifFlip, flip_flip, flip_flip⟩
  map_rel_iff' := by
    intro v w
    change graph.Adj (motifFlip v) (motifFlip w) ↔ graph.Adj v w
    exact ⟨fun h => by simpa only [flip_flip] using flip_adj h, flip_adj⟩

set_option maxHeartbeats 4000000 in
lemma rays_disjoint (c : Cell) (k l : Fin 6) (h : k ≠ l) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (he : ray c k t = ray c l u) :
    t = 0 ∧ u = 0 := by
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  rcases ht with ⟨ht1,ht2⟩
  rcases hu with ⟨hu1,hu2⟩
  fin_cases k <;> fin_cases l <;> norm_num at h <;>
    norm_num [ray, center, spokes] at h1 h2 <;> constructor <;> linarith

set_option maxHeartbeats 4000000 in
lemma pos_injective : Function.Injective position := by
  rintro ⟨⟨a,b⟩,k⟩ ⟨⟨d,e⟩,l⟩ h
  have h1 : 4*a + (offsets k).1 = 4*d + (offsets l).1 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact congrArg Prod.fst h
  have h2 : 4*b + (offsets k).2 = 4*e + (offsets l).2 := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact congrArg Prod.snd h
  fin_cases k <;> fin_cases l <;>
    norm_num [offsets] at h1 h2 <;> congr <;> omega

end OMA.P_mo_244692

open OMA.P_mo_244692

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_244692.main := by
  classical
  refine ⟨sq_homeo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, inferInstance, graph_conn, ?_, ?_, ?_⟩
  · intro c
    ext p
    constructor
    · intro hp
      refine ⟨p - center c, ?_, by abel⟩
      rcases hp with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      rw [sq_zero]
      change (-2 ≤ p.1 - (center c).1 ∧ p.1 - (center c).1 ≤ 2) ∧
        (-2 ≤ p.2 - (center c).2 ∧ p.2 - (center c).2 ≤ 2)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨p,hp,rfl⟩
      rw [sq_zero] at hp
      change (-2 ≤ p.1 ∧ p.1 ≤ 2) ∧ (-2 ≤ p.2 ∧ p.2 ≤ 2) at hp
      rcases hp with ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩
      change ((center c).1 - 2 ≤ (center c).1 + p.1 ∧ (center c).1 + p.1 ≤ (center c).1 + 2) ∧
        ((center c).2 - 2 ≤ (center c).2 + p.2 ∧ (center c).2 + p.2 ≤ (center c).2 + 2)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro p
    refine ⟨(⌊(p.1+2)/4⌋, ⌊(p.2+2)/4⌋), ?_⟩
    have h1 := Int.floor_le ((p.1+2)/4)
    have h2 := Int.lt_floor_add_one ((p.1+2)/4)
    have h3 := Int.floor_le ((p.2+2)/4)
    have h4 := Int.lt_floor_add_one ((p.2+2)/4)
    simp [square, center]
    constructor <;> constructor <;> linarith
  · intro c d h p hp
    rw [frontier, frontier, (sq_closed c).closure_eq, (sq_closed d).closure_eq]
    exact ⟨⟨hp.1, fun hi => h (interior_unique c d p hi hp.2)⟩,
      ⟨hp.2, fun hi => h (interior_unique d c p hi hp.1).symm⟩⟩
  · refine ⟨0, ?_⟩
    rw [frontier, (sq_closed 0).closure_eq, sq_int]
    norm_num [ray, spokes, square, center]
  · intro c k
    refine ⟨by unfold ray; fun_prop, ?_, ?_, ?_, ?_, ?_⟩
    · intro t u h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      fin_cases k <;> norm_num [ray, center, spokes] at h1 h2 <;> linarith
    · simp [ray, position, root, offsets]
    · fin_cases k <;> ext <;> simp [ray, center, spokes, position, tip, offsets] <;> norm_num <;> ring
    · intro t ht
      rcases ht with ⟨ht1,ht2⟩
      fin_cases k <;> norm_num [ray, center, spokes, square] <;> (repeat' apply And.intro) <;> linarith
    · intro t ht
      rcases ht with ⟨ht1,ht2⟩
      rw [sq_int]
      fin_cases k <;> norm_num [ray, center, spokes] <;> (repeat' apply And.intro) <;> linarith
  · intro c k l h t ht u hu he
    exact rays_disjoint c k l h t ht u hu he
  · exact pos_injective
  · rw [graph, SimpleGraph.edgeSet_fromEdgeSet]
    ext x
    simp only [mem_sdiff, mem_range]
    constructor
    · exact And.left
    · rintro ⟨⟨c,k⟩,rfl⟩
      exact ⟨⟨(c,k),rfl⟩, fun h => root_tip_ne c k (Sym2.mk_isDiag_iff.mp h)⟩
  · rintro ⟨c,k⟩ ⟨d,l⟩ h
    rcases Sym2.eq_iff.mp h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · have : c = d := congrArg Prod.fst h1
      subst d
      exact Prod.ext rfl (tip_inj c h2)
    · have h3 := congrArg Prod.snd h1
      fin_cases l <;> simp [root, tip] at h3
  · refine ⟨flipIso, ?_⟩
    rintro ⟨ρ,hρ⟩
    have h0 := hρ 0 0 4 5 (by change s(motifFlip (root 0), motifFlip (tip 0 4)) = edge (0,5); simp [motifFlip, root, tip, edge, Equiv.swap_apply_def])
    have h1 := hρ (1,0) (1,0) 4 4 (by change s(motifFlip (root (1,0)), motifFlip (tip (1,0) 4)) = edge ((1,0),4); simp [motifFlip, root, tip, edge] <;> decide)
    exact (by decide : (5 : Fin 6) ≠ 4) (h0.symm.trans h1)
