import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1
-- Credit: @damred

/-!
Proof. The 7 points have 42 ordered pairs of distinct points. The two distances other than `c`
each occur between at least 8 unordered pairs, so at least 32 ordered pairs avoid `c` and at most
10 realise it. Let `H` be the graph on the points joining two points at distance other than `c`.
If `H` has a 4-clique, those four points avoid `c` (first alternative). Otherwise `H` is
`K₄`-free with at least 16 edges, which is the Turán number of `K₄` on 7 vertices, so by Turán's
theorem `H` is isomorphic to the Turán graph `T(7,3)`, whose parts have sizes 3, 2, 2. Inside a
part the points are at distance `c`: the part of size 3 is the triangle and a part of size 2
gives the further pair (second alternative).
-/

namespace OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H1

open Finset

open scoped Classical in
/-- At most 10 ordered pairs of the 7 points are at the largest distance `c`. -/
theorem count_c (A : Finset (EuclideanSpace ℝ (Fin 2))) (h7 : A.card = 7)
    (hD3 : (A.offDiag.image (fun p => dist p.1 p.2)).card = 3) (c : ℝ)
    (hc : c ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (hbig : ∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≠ c →
      8 ≤ OMA.S_erdos_132.pairMultiplicity A d) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = c)).card ≤ 10 := by
  have hsum := Finset.card_eq_sum_card_image
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist p.1 p.2) A.offDiag
  rw [← Finset.add_sum_erase _ _ hc, Finset.offDiag_card, h7] at hsum
  have hcard : ((A.offDiag.image (fun p => dist p.1 p.2)).erase c).card = 2 := by
    rw [Finset.card_erase_of_mem hc, hD3]
  have hrest : ((A.offDiag.image (fun p => dist p.1 p.2)).erase c).card • 16 ≤
      ∑ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)).erase c,
        (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
    apply Finset.card_nsmul_le_sum
    intro d hd
    have h8 := hbig d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
    unfold OMA.S_erdos_132.pairMultiplicity at h8
    omega
  rw [hcard, smul_eq_mul] at hrest
  omega

end OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H1

open OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H1 in
open scoped Classical SimpleGraph in
theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro A h7 hD3 c hc hmax hbig
  have hcpos : 0 < c := by
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hc
    exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2
  by_cases hQ : ∃ Q ⊆ A, Q.card = 4 ∧ ∀ p ∈ Q, ∀ q ∈ Q, dist p q ≠ c
  · exact Or.inl hQ
  right
  have hS := count_c A h7 hD3 c hc hbig
  -- the graph of pairs at distance other than `c`
  let H : SimpleGraph A :=
    { Adj := fun x y => x ≠ y ∧ dist (x : EuclideanSpace ℝ (Fin 2)) y ≠ c
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hV : Fintype.card A = 7 := by simp [h7]
  -- no four points pairwise avoid `c`
  have hcf : H.CliqueFree 4 := by
    intro s hs
    apply hQ
    refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hp
      exact x.2
    · rw [Finset.card_map]
      exact hs.card_eq
    · intro p hp q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hq
      by_cases hxy : x = y
      · subst hxy
        simp only [Function.Embedding.coe_subtype, dist_self]
        exact hcpos.ne
      · exact (hs.isClique hx hy hxy).2
  -- the darts of `H` are the ordered pairs at distance other than `c`
  have hdart : Fintype.card H.Dart = (A.offDiag.filter (fun p => dist p.1 p.2 ≠ c)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun d => ⟨((d.fst : EuclideanSpace ℝ (Fin 2)), (d.snd : EuclideanSpace ℝ (Fin 2))), by
          simp only [Finset.mem_filter, Finset.mem_offDiag]
          exact ⟨⟨d.fst.2, d.snd.2, fun h => d.adj.1 (Subtype.ext h)⟩, d.adj.2⟩⟩
        invFun := fun p => ⟨(⟨p.1.1, (Finset.mem_offDiag.mp (Finset.mem_filter.mp p.2).1).1⟩,
            ⟨p.1.2, (Finset.mem_offDiag.mp (Finset.mem_filter.mp p.2).1).2.1⟩),
          ⟨fun h => (Finset.mem_offDiag.mp (Finset.mem_filter.mp p.2).1).2.2 (congrArg Subtype.val h),
            (Finset.mem_filter.mp p.2).2⟩⟩
        left_inv := fun d => rfl
        right_inv := fun p => rfl }
  have hT : 32 ≤ (A.offDiag.filter (fun p => dist p.1 p.2 ≠ c)).card := by
    have := Finset.card_filter_add_card_filter_not (s := A.offDiag)
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist p.1 p.2 = c)
    rw [Finset.offDiag_card, h7] at this
    simp only [ne_eq] at this ⊢
    omega
  have hedges : 16 ≤ H.edgeFinset.card := by
    have := H.dart_card_eq_twice_card_edges
    omega
  -- Turán: `H` is Turán-maximal, hence isomorphic to `T(7,3)`
  have hTM : H.IsTuranMaximal 3 := by
    refine ⟨hcf, fun G' _ hG' => ?_⟩
    have := hG'.card_edgeFinset_le
    simp only [hV] at this
    norm_num at this
    omega
  obtain ⟨φ⟩ := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph (by norm_num : 0 < 3)).mp hTM
  have φ' : H ≃g SimpleGraph.turanGraph 7 3 := hV ▸ φ
  let w : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun i => ((φ'.symm i : A) : EuclideanSpace ℝ (Fin 2))
  have hmem : ∀ i, w i ∈ A := fun i => (φ'.symm i).2
  have hinj : Function.Injective w := Subtype.val_injective.comp φ'.symm.injective
  have same : ∀ i j : Fin 7, i ≠ j → ¬ (SimpleGraph.turanGraph 7 3).Adj i j → dist (w i) (w j) = c := by
    intro i j hij hT
    have hnot : ¬ H.Adj (φ'.symm i) (φ'.symm j) := by
      rw [φ'.symm.map_rel_iff]
      exact hT
    by_contra hne
    exact hnot ⟨fun h => hij (φ'.symm.injective h), hne⟩
  exact ⟨w 0, hmem 0, w 3, hmem 3, w 6, hmem 6, w 1, hmem 1, w 4, hmem 4,
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    same 0 3 (by decide) (by decide), same 3 6 (by decide) (by decide),
    same 6 0 (by decide) (by decide), same 1 4 (by decide) (by decide)⟩
