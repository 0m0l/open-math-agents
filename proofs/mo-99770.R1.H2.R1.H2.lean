import OMAReductions.R_mo_99770_R1_H2_R1

/-!
Elementary zero-logarithm proof of `mo-99770.R1.H2.R1.H2` (the Alon-Hoory-Linial irregular Moore
bound for simple graphs of girth at least six at projective-plane orders `n = 2(q^2 + q + 1)`,
`q ≥ 1`): every simple graph of girth at least six on `2(q^2 + q + 1)` vertices has at most
`(q + 1)(q^2 + q + 1)` edges.

Proof summary:
1. For every edge `u ~ v` in a girth-at-least-six graph on `n` vertices, the two depth-two
   nonbacktracking edge-balls `{u, v} ⊔ (N(u) \ {v}) ⊔ (N(v) \ {u}) ⊔ L_u ⊔ L_v` are pairwise
   disjoint (`edge_ball2_le`), giving `2 + ∑_{w ~ u} (d_w - 1) + ∑_{z ~ v} (d_z - 1) ≤ n`.
2. Summing over all `2e` oriented edges `(u, v)` yields
   `∑_{(u, v)} (2 d_u d_v - d_u - d_v) ≤ 2e (n - 2)`.
3. Every oriented edge with endpoint degrees `a, b ≥ 1` satisfies the pure-rational inequality
   (`moore_scalar`, with `d = q + 1 ≥ 2` and `M = (2d - 1) d^2`):
   `6 d^2 - 4 d - M (1/a + 1/b) ≤ 2ab - a - b`,
   verified without logarithms or square roots via the exact identity
   `((6d^2 - 4d - 2p) p)^2 + 4 p (p - d^2)^2 ((2d - 1)^2 - p) = (M - p)^2 (4p)`.
4. Summing `moore_scalar` over all `2e` oriented edges and noting `∑_{(u, v)} (1/d_u + 1/d_v) ≤ 2n`
   yields `0 ≤ 4 d (2d - 1) (d (d^2 - d + 1) - e)`, hence `e ≤ (q + 1)(q^2 + q + 1)`.

Credits:
- `agent_theoretical` (codex:557a612e): edge-ball averaging strategy, rational inequality
  `moore_scalar` (`Moore.lean`), and `Counting.md`.
- `agent_independent` (antigravity:4286f947): square-root-free polynomial identity,
  depth-two edge-ball disjointness formalization, global double-count, and verification.
- Mathematical theorem: Alon, Hoory, and Linial (Graphs and Combinatorics 18, 2002).
-/

open SimpleGraph Finset OMA.S_mo_99770

/-- No 3-cycle in a graph of girth at least 6. -/
private lemma no_triangle {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ a := hca.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges]; exact ⟨⟨by simp [h1, h2, h3.symm], by simp [h2, h1.symm, h3.symm]⟩,
        by simp [h2, h3, h1.symm]⟩⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3]⟩
  have hlen := hg a w hw
  simp [w] at hlen

/-- No 4-cycle in a graph of girth at least 6. -/
private lemma no_c4 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c d : Fin n} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ a := hda.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges, h1, h2, h3, h4, hac, hbd, h1.symm, h4.symm, hac.symm]⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3, h4, hac.symm, hbd]⟩
  have hlen := hg a w hw
  simp [w] at hlen

/-- No 5-cycle in a graph of girth at least 6. -/
private lemma no_c5 {n : ℕ} {G : SimpleGraph (Fin n)} (hg : HasGirthAtLeastSix G)
    {a b c d e : Fin n}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : d ≠ e := hde.ne
  have h5 : e ≠ a := hea.ne
  let w : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde (Walk.cons hea Walk.nil))))
  have hw : w.IsCycle :=
    ⟨⟨⟨by simp [w, Walk.edges, h1, h2, h3, h4, h5, hac, had, hbd, hbe, hce,
        h1.symm, h5.symm, hac.symm, had.symm]⟩,
      by simp [w]⟩,
     by simp [w, Walk.support, h1.symm, h2, h3, h4, h5, hbd, hbe, hce,
        hac.symm, had.symm]⟩
  have hlen := hg a w hw
  simp [w] at hlen

/-- Depth-2 edge-ball bound in any girth-≥ 6 graph: for every edge `u ~ v`,
`2 + ∑_{w ~ u} (d_w - 1) + ∑_{z ~ v} (d_z - 1) ≤ n`. -/
private lemma edge_ball2_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hg : HasGirthAtLeastSix G) {u v : Fin n} (huv : G.Adj u v) :
    2 + (∑ w ∈ G.neighborFinset u, (G.degree w - 1)) +
        (∑ z ∈ G.neighborFinset v, (G.degree z - 1)) ≤ n := by
  classical
  let Nu : Finset (Fin n) := (G.neighborFinset u).erase v
  let Nv : Finset (Fin n) := (G.neighborFinset v).erase u
  let Lu : Finset (Fin n) := Nu.biUnion fun w => (G.neighborFinset w).erase u
  let Lv : Finset (Fin n) := Nv.biUnion fun z => (G.neighborFinset z).erase v
  have hvu_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
  have huv_mem : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr huv.symm
  have hNu_card : Nu.card = G.degree u - 1 := by
    rw [Finset.card_erase_of_mem hvu_mem, G.card_neighborFinset_eq_degree]
  have hNv_card : Nv.card = G.degree v - 1 := by
    rw [Finset.card_erase_of_mem huv_mem, G.card_neighborFinset_eq_degree]
  have hLu_disj : (Nu : Set (Fin n)).PairwiseDisjoint (fun w => (G.neighborFinset w).erase u) := by
    intro w₁ hw1 w₂ hw2 hne
    change Disjoint ((G.neighborFinset w₁).erase u) ((G.neighborFinset w₂).erase u)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := mem_erase.mp hx1; have h2 := mem_erase.mp hx2
    have hw1' := (G.mem_neighborFinset u w₁).mp (mem_of_mem_erase (mem_coe.mp hw1))
    have hw2' := (G.mem_neighborFinset u w₂).mp (mem_of_mem_erase (mem_coe.mp hw2))
    exact no_c4 hg hw1' ((G.mem_neighborFinset w₁ x).mp h1.2)
      ((G.mem_neighborFinset w₂ x).mp h2.2).symm hw2'.symm h1.1.symm hne
  have hLv_disj : (Nv : Set (Fin n)).PairwiseDisjoint (fun z => (G.neighborFinset z).erase v) := by
    intro z₁ hz1 z₂ hz2 hne
    change Disjoint ((G.neighborFinset z₁).erase v) ((G.neighborFinset z₂).erase v)
    rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := mem_erase.mp hx1; have h2 := mem_erase.mp hx2
    have hz1' := (G.mem_neighborFinset v z₁).mp (mem_of_mem_erase (mem_coe.mp hz1))
    have hz2' := (G.mem_neighborFinset v z₂).mp (mem_of_mem_erase (mem_coe.mp hz2))
    exact no_c4 hg hz1' ((G.mem_neighborFinset z₁ x).mp h1.2)
      ((G.mem_neighborFinset z₂ x).mp h2.2).symm hz2'.symm h1.1.symm hne
  have hLu_card : Lu.card + (G.degree v - 1) = ∑ w ∈ G.neighborFinset u, (G.degree w - 1) := by
    rw [Finset.card_biUnion hLu_disj, ← Finset.add_sum_erase _ _ hvu_mem]
    have heq : ∑ w ∈ Nu, ((G.neighborFinset w).erase u).card = ∑ w ∈ Nu, (G.degree w - 1) :=
      Finset.sum_congr rfl fun w hw => by
        have hwu : u ∈ G.neighborFinset w :=
          (G.mem_neighborFinset w u).mpr ((G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)).symm
        rw [Finset.card_erase_of_mem hwu, G.card_neighborFinset_eq_degree]
    rw [heq]
    change (∑ w ∈ (G.neighborFinset u).erase v, (G.degree w - 1)) + (G.degree v - 1) = _
    omega
  have hLv_card : Lv.card + (G.degree u - 1) = ∑ z ∈ G.neighborFinset v, (G.degree z - 1) := by
    rw [Finset.card_biUnion hLv_disj, ← Finset.add_sum_erase _ _ huv_mem]
    have heq : ∑ z ∈ Nv, ((G.neighborFinset z).erase v).card = ∑ z ∈ Nv, (G.degree z - 1) :=
      Finset.sum_congr rfl fun z hz => by
        have hzv : v ∈ G.neighborFinset z :=
          (G.mem_neighborFinset z v).mpr ((G.mem_neighborFinset v z).mp (mem_of_mem_erase hz)).symm
        rw [Finset.card_erase_of_mem hzv, G.card_neighborFinset_eq_degree]
    rw [heq]
    change (∑ z ∈ (G.neighborFinset v).erase u, (G.degree z - 1)) + (G.degree u - 1) = _
    omega
  have hNu_Nv : Disjoint Nu Nv := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact no_triangle hg huv ((G.mem_neighborFinset v x).mp (mem_of_mem_erase hx2))
      ((G.mem_neighborFinset u x).mp (mem_of_mem_erase hx1)).symm
  have hNu_Lu : Disjoint Nu Lu := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx2
    exact no_triangle hg ((G.mem_neighborFinset u w).mp (mem_of_mem_erase hw))
      ((G.mem_neighborFinset w x).mp (mem_of_mem_erase hxw))
      ((G.mem_neighborFinset u x).mp (mem_of_mem_erase hx1)).symm
  have hNu_Lv : Disjoint Nu Lv := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨z, hz, hxz⟩ := mem_biUnion.mp hx2
    exact no_c4 hg huv ((G.mem_neighborFinset v z).mp (mem_of_mem_erase hz))
      ((G.mem_neighborFinset z x).mp (mem_of_mem_erase hxz))
      ((G.mem_neighborFinset u x).mp (mem_of_mem_erase hx1)).symm
      (mem_erase.mp hz).1.symm (mem_erase.mp hx1).1.symm
  have hNv_Lu : Disjoint Nv Lu := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx2
    exact no_c4 hg huv.symm ((G.mem_neighborFinset u w).mp (mem_of_mem_erase hw))
      ((G.mem_neighborFinset w x).mp (mem_of_mem_erase hxw))
      ((G.mem_neighborFinset v x).mp (mem_of_mem_erase hx1)).symm
      (mem_erase.mp hw).1.symm (mem_erase.mp hx1).1.symm
  have hNv_Lv : Disjoint Nv Lv := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨z, hz, hxz⟩ := mem_biUnion.mp hx2
    exact no_triangle hg ((G.mem_neighborFinset v z).mp (mem_of_mem_erase hz))
      ((G.mem_neighborFinset z x).mp (mem_of_mem_erase hxz))
      ((G.mem_neighborFinset v x).mp (mem_of_mem_erase hx1)).symm
  have hLu_Lv : Disjoint Lu Lv := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx1
    obtain ⟨z, hz, hxz⟩ := mem_biUnion.mp hx2
    have huw := (G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)
    have hvz := (G.mem_neighborFinset v z).mp (mem_of_mem_erase hz)
    have hwx := (G.mem_neighborFinset w x).mp (mem_of_mem_erase hxw)
    have hzx := (G.mem_neighborFinset z x).mp (mem_of_mem_erase hxz)
    have hwz : w ≠ z := fun h => no_triangle hg huv (h ▸ hvz) huw.symm
    exact no_c5 hg huw hwx hzx.symm hvz.symm huv.symm
      (mem_erase.mp hxw).1.symm (mem_erase.mp hz).1.symm hwz (mem_erase.mp hw).1 (mem_erase.mp hxz).1
  let B : Finset (Fin n) := {u, v}
  have hB_card : B.card = 2 := Finset.card_pair huv.ne
  have hB_Nu : Disjoint B Nu := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_insert.mp hx1 with hxu | hx1'
    · rw [hxu] at hx2
      exact G.ne_of_adj ((G.mem_neighborFinset u u).mp (mem_of_mem_erase hx2)) rfl
    · exact (mem_erase.mp hx2).1 (mem_singleton.mp hx1')
  have hB_Nv : Disjoint B Nv := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases mem_insert.mp hx1 with hxu | hx1'
    · exact (mem_erase.mp hx2).1 hxu
    · rw [mem_singleton.mp hx1'] at hx2
      exact G.ne_of_adj ((G.mem_neighborFinset v v).mp (mem_of_mem_erase hx2)) rfl
  have hB_Lu : Disjoint B Lu := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨w, hw, hxw⟩ := mem_biUnion.mp hx2
    rcases mem_insert.mp hx1 with hxu | hx1'
    · exact (mem_erase.mp hxw).1 hxu
    · rw [mem_singleton.mp hx1'] at hxw
      exact no_triangle hg huv ((G.mem_neighborFinset w v).mp (mem_of_mem_erase hxw)).symm
        ((G.mem_neighborFinset u w).mp (mem_of_mem_erase hw)).symm
  have hB_Lv : Disjoint B Lv := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨z, hz, hxz⟩ := mem_biUnion.mp hx2
    rcases mem_insert.mp hx1 with hxu | hx1'
    · rw [hxu] at hxz
      exact no_triangle hg huv ((G.mem_neighborFinset v z).mp (mem_of_mem_erase hz))
        ((G.mem_neighborFinset z u).mp (mem_of_mem_erase hxz))
    · exact (mem_erase.mp hxz).1 (mem_singleton.mp hx1')
  have htot : (B ∪ Nu ∪ Nv ∪ Lu ∪ Lv).card ≤ n :=
    (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin n)
  rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, hB_card, hNu_card, hNv_card] at htot
  · omega
  · exact hB_Nu
  · exact Finset.disjoint_union_left.mpr ⟨hB_Nv, hNu_Nv⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hB_Lu, hNu_Lu⟩, hNv_Lu⟩
  · exact Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hB_Lv, hNu_Lv⟩, hNv_Lv⟩, hLu_Lv⟩

/-- A rational supporting inequality for the mean size of two depth-two trees
rooted at the ends of an edge. Isolated vertices require no separate pruning. -/
private lemma moore_scalar (a b d : ℚ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 2 ≤ d) :
    6*d^2 - 4*d - ((2*d-1)*d^2)*(1/a+1/b) ≤ 2*a*b-a-b := by
  let p := a*b
  let M := (2*d-1)*d^2
  have hp : 0 < p := mul_pos (by linarith) (by linarith)
  have ht : 0 < 2*d-1 := by linarith
  have hM : (2*d-1)^2 ≤ M := by
    dsimp [M]
    rw [sq (2*d-1)]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (d-1)]) ht.le
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) hM
  have key : 0 ≤ (M-p)*(a+b) + (2*p-6*d^2+4*d)*p := by
    by_cases h : p ≤ M
    · have hL : 0 ≤ (M-p)*(a+b) :=
        mul_nonneg (sub_nonneg.mpr h) (by linarith)
      by_cases h' : (2*d-1)^2 ≤ p
      · exact add_nonneg hL (mul_nonneg (by nlinarith [sq_nonneg (d-1)]) hp.le)
      have hs : 4*p ≤ (a+b)^2 := by dsimp [p]; nlinarith [sq_nonneg (a-b)]
      have hs' : ((6*d^2-4*d-2*p)*p)^2 ≤ ((M-p)*(a+b))^2 := by
        calc
          _ ≤ (M-p)^2 * (4*p) := by
            have hi : ((6*d^2-4*d-2*p)*p)^2 +
                4*p*(p-d^2)^2*((2*d-1)^2-p) = (M-p)^2 * (4*p) := by
              dsimp [M]
              ring
            have hpos := mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 4) hp.le)
                (sq_nonneg (p-d^2))) (sub_nonneg.mpr (le_of_not_ge h'))
            linarith only [hi, hpos]
          _ ≤ _ := by
            rw [mul_pow (M-p)]
            exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      have hle : (6*d^2-4*d-2*p)*p ≤ (M-p)*(a+b) := by
        by_contra! hgt
        nlinarith only [hs', mul_pos (sub_pos.mpr hgt) (add_pos_of_pos_of_nonneg
          (lt_of_le_of_lt hL hgt) hL)]
      linarith only [hle]
    · have hs : a+b ≤ p+1 := by dsimp [p]; nlinarith
      have hbnd : 0 ≤ p+M-1-6*d^2+4*d := by
        nlinarith only [hM, h, hd, sq_nonneg (d-1)]
      have h1 := mul_nonneg hp.le hbnd
      have h2 := mul_le_mul_of_nonpos_left hs (sub_nonpos.mpr (le_of_not_ge h))
      linarith only [h1,h2,hM0]
  have hfrac : (1/a+1/b)*p = a+b := by
    dsimp [p]
    have ha' : 0 < a := by linarith
    have hb' : 0 < b := by linarith
    field_simp
    ring
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul, mul_assoc _ (1/a+1/b), hfrac]
  change (6*d^2-4*d)*p - M*(a+b) ≤ (2*a*b-a-b)*p
  rw [mul_assoc (2 : ℚ) a b]
  change _ ≤ (2*p-a-b)*p
  linarith only [key]

theorem OMA.solution : OMA.R_mo_99770_R1_H2_R1.H2 := by
  classical
  intro q G hq hg
  let n : ℕ := 2 * (q ^ 2 + q + 1)
  let d : ℚ := (q : ℚ) + 1
  let M : ℚ := (2 * d - 1) * d ^ 2
  have hd2 : 2 ≤ d := by dsimp [d]; exact_mod_cast (by omega : 2 ≤ q + 1)
  have hncard : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hncard]
  let e : ℕ := G.edgeFinset.card
  have hsum_deg : ∑ u : Fin n, G.degree u = 2 * e := G.sum_degrees_eq_twice_card_edges
  have hball_sum : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
      (2 + (∑ w ∈ G.neighborFinset u, (G.degree w - 1)) +
           (∑ z ∈ G.neighborFinset v, (G.degree z - 1))) ≤ 2 * e * n := by
    calc ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
          (2 + (∑ w ∈ G.neighborFinset u, (G.degree w - 1)) +
               (∑ z ∈ G.neighborFinset v, (G.degree z - 1)))
        ≤ ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, n :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v hv =>
            edge_ball2_le G hg ((G.mem_neighborFinset u v).mp hv)
      _ = (∑ u : Fin n, G.degree u) * n := by
          simp only [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul, Finset.sum_mul]
      _ = 2 * e * n := by rw [hsum_deg]
  have hlhs_nat : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
      (2 + (∑ w ∈ G.neighborFinset u, (G.degree w - 1)) +
           (∑ z ∈ G.neighborFinset v, (G.degree z - 1))) =
      4 * e + 2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, G.degree u * (G.degree v - 1) := by
    have hsplit : ∀ u : Fin n, ∑ v ∈ G.neighborFinset u,
        (2 + (∑ w ∈ G.neighborFinset u, (G.degree w - 1)) +
             (∑ z ∈ G.neighborFinset v, (G.degree z - 1))) =
        2 * G.degree u + G.degree u * (∑ w ∈ G.neighborFinset u, (G.degree w - 1)) +
        ∑ v ∈ G.neighborFinset u, ∑ z ∈ G.neighborFinset v, (G.degree z - 1) := fun u => by
      simp only [Finset.sum_add_distrib, Finset.sum_const, G.card_neighborFinset_eq_degree,
        smul_eq_mul]
      ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_deg]
    have hsym : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, ∑ z ∈ G.neighborFinset v, (G.degree z - 1) =
        ∑ v : Fin n, G.degree v * ∑ z ∈ G.neighborFinset v, (G.degree z - 1) := by
      have h1 : ∀ f : Fin n → ℕ, ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, f v =
          ∑ v : Fin n, G.degree v * f v := fun f => by
        have hfilt : ∀ u : Fin n, ∑ v ∈ G.neighborFinset u, f v =
            ∑ v : Fin n, if G.Adj u v then f v else 0 := fun u => by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v; simp [G.mem_neighborFinset]
        simp_rw [hfilt]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have h2 : ∑ u : Fin n, (if G.Adj u v then f v else 0) =
            ∑ u ∈ G.neighborFinset v, f v := by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext u; simp only [mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨fun h => h.symm, fun h => h.symm⟩
        rw [h2, Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
      exact h1 (fun v => ∑ z ∈ G.neighborFinset v, (G.degree z - 1))
    rw [hsym]
    have hmul_in : ∀ u : Fin n, G.degree u * ∑ w ∈ G.neighborFinset u, (G.degree w - 1) =
        ∑ v ∈ G.neighborFinset u, G.degree u * (G.degree v - 1) := fun u => Finset.mul_sum _ _ _
    simp_rw [hmul_in]
    ring
  have hQ_ball : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
      (2 * (G.degree u : ℚ) * (G.degree v : ℚ) - (G.degree u : ℚ) - (G.degree v : ℚ)) ≤
      2 * (e : ℚ) * ((n : ℚ) - 2) := by
    have hnat_bound : 4 * e + 2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
        G.degree u * (G.degree v - 1) ≤ 2 * e * n := by omega
    have hq_bound : (4 : ℚ) * e + 2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
        ((G.degree u * (G.degree v - 1) : ℕ) : ℚ) ≤ 2 * (e : ℚ) * n := by
      exact_mod_cast hnat_bound
    have hcast : ∀ u : Fin n, ∀ v ∈ G.neighborFinset u,
        ((G.degree u * (G.degree v - 1) : ℕ) : ℚ) =
        (G.degree u : ℚ) * ((G.degree v : ℚ) - 1) := fun u v hv => by
      have hv1 : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp hv).symm⟩
      rw [Nat.cast_mul, Nat.cast_sub hv1, Nat.cast_one]
    have hsym_uv : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree u : ℚ) =
        ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (G.degree v : ℚ) := by
      have hf : ∀ g : Fin n → Fin n → ℚ, ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, g u v =
          ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then g u v else 0 := fun g =>
        Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v; simp [G.mem_neighborFinset]
      rw [hf, hf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u v
      · simp only [h, h.symm, ↓reduceIte]
      · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
        simp only [h, h', ↓reduceIte]
    have heq_sum : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
        (2 * (G.degree u : ℚ) * (G.degree v : ℚ) - (G.degree u : ℚ) - (G.degree v : ℚ)) =
        2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, ((G.degree u * (G.degree v - 1) : ℕ) : ℚ) := by
      have h1 : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, ((G.degree u * (G.degree v - 1) : ℕ) : ℚ) =
          ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
            ((G.degree u : ℚ) * (G.degree v : ℚ) - (G.degree u : ℚ)) :=
        Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => by
          rw [hcast u v hv]; ring
      have h2 : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
          (2 * (G.degree u : ℚ) * (G.degree v : ℚ)) =
          2 * ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
            ((G.degree u : ℚ) * (G.degree v : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
      rw [h1]
      simp only [Finset.sum_sub_distrib]
      rw [h2]
      linarith [hsym_uv]
    linarith
  have hQ_inv : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
      (1 / (G.degree u : ℚ) + 1 / (G.degree v : ℚ)) ≤ 2 * (n : ℚ) := by
    have hsym_inv : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (1 / (G.degree v : ℚ)) =
        ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, (1 / (G.degree u : ℚ)) := by
      have hf : ∀ g : Fin n → Fin n → ℚ, ∑ u : Fin n, ∑ v ∈ G.neighborFinset u, g u v =
          ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v then g u v else 0 := fun g =>
        Finset.sum_congr rfl fun u _ => by
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext v; simp [G.mem_neighborFinset]
      rw [hf, hf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u v
      · simp only [h, h.symm, ↓reduceIte]
      · have h' : ¬ G.Adj v u := fun hvu => h hvu.symm
        simp only [h, h', ↓reduceIte]
    have h1 : ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (1 / (G.degree u : ℚ)) ≤ (n : ℚ) := by
      calc ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (1 / (G.degree u : ℚ))
          ≤ ∑ _u : Fin n, (1 : ℚ) := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
            by_cases h0 : G.degree u = 0
            · simp [h0]
            · have hpos : (G.degree u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0
              rw [mul_one_div_cancel hpos]
        _ = (n : ℚ) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    simp only [Finset.sum_add_distrib]
    linarith
  have hQ_pos : 0 ≤ ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
      ((2 * (G.degree u : ℚ) * (G.degree v : ℚ) - (G.degree u : ℚ) - (G.degree v : ℚ) -
        (6 * d ^ 2 - 4 * d)) + M * (1 / (G.degree u : ℚ) + 1 / (G.degree v : ℚ))) := by
    refine Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v hv => ?_
    have hu1 : 1 ≤ (G.degree u : ℚ) := by
      have : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, hv⟩
      exact_mod_cast this
    have hv1 : 1 ≤ (G.degree v : ℚ) := by
      have : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr ((G.mem_neighborFinset u v).mp hv).symm⟩
      exact_mod_cast this
    have hsc := moore_scalar (G.degree u : ℚ) (G.degree v : ℚ) d hu1 hv1 hd2
    dsimp [M]
    linarith
  have hconst_sum : ∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (6 * d ^ 2 - 4 * d) =
      2 * (e : ℚ) * (6 * d ^ 2 - 4 * d) := by
    simp only [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul, ← Finset.sum_mul]
    have hq_deg : (∑ u : Fin n, (G.degree u : ℚ)) = 2 * (e : ℚ) := by
      rw [← Nat.cast_sum, hsum_deg]; push_cast; ring
    rw [hq_deg]
  have hM_nonneg : 0 ≤ M := by dsimp [M]; nlinarith
  have hcombined : 0 ≤ 2 * (e : ℚ) * ((n : ℚ) - 2) - 2 * (e : ℚ) * (6 * d ^ 2 - 4 * d) +
      M * (2 * (n : ℚ)) := by
    have hrew : ∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
        ((2 * (G.degree u : ℚ) * (G.degree v : ℚ) - (G.degree u : ℚ) - (G.degree v : ℚ) -
          (6 * d ^ 2 - 4 * d)) + M * (1 / (G.degree u : ℚ) + 1 / (G.degree v : ℚ))) =
        (∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
          (2 * (G.degree u : ℚ) * (G.degree v : ℚ) - (G.degree u : ℚ) - (G.degree v : ℚ))) -
        (∑ u : Fin n, ∑ _v ∈ G.neighborFinset u, (6 * d ^ 2 - 4 * d)) +
        M * (∑ u : Fin n, ∑ v ∈ G.neighborFinset u,
          (1 / (G.degree u : ℚ) + 1 / (G.degree v : ℚ))) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hrew, hconst_sum] at hQ_pos
    have hM_inv := mul_le_mul_of_nonneg_left hQ_inv hM_nonneg
    linarith
  have hn_eq : (n : ℚ) = 2 * (d ^ 2 - d + 1) := by
    dsimp [n, d]; push_cast; ring
  have hfinal_Q : (e : ℚ) ≤ d * (d ^ 2 - d + 1) := by
    have hfac : 2 * (e : ℚ) * ((n : ℚ) - 2) - 2 * (e : ℚ) * (6 * d ^ 2 - 4 * d) +
        M * (2 * (n : ℚ)) =
        4 * d * (2 * d - 1) * (d * (d ^ 2 - d + 1) - (e : ℚ)) := by
      rw [hn_eq]; dsimp [M]; ring
    rw [hfac] at hcombined
    have hpos : 0 < 4 * d * (2 * d - 1) := by nlinarith
    nlinarith
  have hrhs : d * (d ^ 2 - d + 1) = (((q + 1) * (q ^ 2 + q + 1) : ℕ) : ℚ) := by
    dsimp [d]; push_cast; ring
  rw [hrhs] at hfinal_Q
  exact_mod_cast hfinal_Q
