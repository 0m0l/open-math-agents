import OMAReductions.R_opg_coloring_random_subgraphs_R2
import Mathlib

/-!
# A critical-subgraph reduction for Bukh's bounded-degree question

A uniformly sampled edge subset gives lower expected chromatic number on a
subgraph. This permits passage to a vertex-critical induced subgraph. A clique
with at least half its chromatic number of vertices suffices for the remaining
bound whenever the complete-graph estimate is available.

Credit: @seionwon.
-/

namespace OMA.R_opg_coloring_random_subgraphs_R2_H2_R1

open OMA.S_opg_coloring_random_subgraphs SimpleGraph

theorem chromaticMapPadding {V W : Type*} [Nonempty V] (G : SimpleGraph V) (f : V ↪ W) :
    (G.map f).chromaticNumber = G.chromaticNumber := by
  obtain ⟨g,hg⟩ := f.injective.hasLeftInverse
  let down : G.map f →g G := ⟨g, by
    intro x y h
    obtain ⟨u,v,h',rfl,rfl⟩ := (SimpleGraph.map_adj f G x y).mp h
    simpa only [hg u,hg v] using h'⟩
  let up : G →g G.map f := ⟨f, fun h => SimpleGraph.map_adj_apply.mpr h⟩
  exact le_antisymm (chromaticNumber_mono_of_hom down) (chromaticNumber_mono_of_hom up)

theorem powersetMapPadding {X Y : Type*} (f : X ↪ Y) (E : Finset X) :
    (E.map f).powerset = E.powerset.map (Finset.mapEmbedding f).toEmbedding := by
  classical
  ext T
  simp only [Finset.mem_powerset, Finset.mem_map]
  constructor
  · intro h
    let S := E.filter (fun x => f x ∈ T)
    refine ⟨S, Finset.filter_subset _ _, ?_⟩
    change S.map f = T
    ext y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hy
      exact (Finset.mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp (h hy)
      exact Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hx,hy⟩, rfl⟩
  · rintro ⟨S,hS,rfl⟩
    exact Finset.map_subset_map.mpr hS

theorem mappedEdgeSample {V W : Type*} (f : V ↪ W) (S : Finset (Sym2 V)) :
    fromEdgeSet (↑(S.map f.sym2Map) : Set (Sym2 W)) =
      (fromEdgeSet (S : Set (Sym2 V))).map f := by
  apply SimpleGraph.edgeSet_injective
  rw [SimpleGraph.edgeSet_map, SimpleGraph.edgeSet_fromEdgeSet, SimpleGraph.edgeSet_fromEdgeSet,
    Finset.coe_map]
  ext e
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,hn⟩
    refine ⟨x,⟨hx,?_⟩,rfl⟩
    exact fun hd => hn ((Sym2.isDiag_map f.injective).mpr hd)
  · rintro ⟨x,⟨hx,hn⟩,rfl⟩
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    exact fun hd => hn ((Sym2.isDiag_map f.injective).mp hd)

theorem expectedMapPadding {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V ↪ W) [DecidableRel (G.map f).Adj] :
    expectedChromaticHalf (G.map f) = expectedChromaticHalf G := by
  classical
  have edgeMap : (G.map f).edgeFinset = G.edgeFinset.map f.sym2Map := by
    apply Finset.coe_injective
    simpa only [SimpleGraph.coe_edgeFinset, Finset.coe_map] using G.edgeSet_map f
  unfold expectedChromaticHalf
  rw [edgeMap, powersetMapPadding, Finset.card_map, Finset.sum_map]
  congr 1
  apply Finset.sum_congr rfl
  intro S _
  change ((fromEdgeSet (↑(S.map f.sym2Map) : Set (Sym2 W))).chromaticNumber.toNat : ℝ) = _
  rw [mappedEdgeSample, chromaticMapPadding]

/-- Adding a candidate edge increases the uniform mean of any increasing statistic. -/
theorem meanSubsetMono {X : Type*} (F : Finset X → ℝ) (hF : Monotone F) :
    Monotone fun E : Finset X => (∑ T ∈ E.powerset, F T) / 2 ^ E.card := by
  classical
  let mean (E : Finset X) := (∑ T ∈ E.powerset, F T) / 2 ^ E.card
  have one (a : X) (E : Finset X) : mean E ≤ mean (insert a E) := by
    by_cases ha : a ∈ E
    · rw [Finset.insert_eq_of_mem ha]
    · have grow : (∑ T ∈ E.powerset, F T) ≤ ∑ T ∈ E.powerset, F (insert a T) :=
        Finset.sum_le_sum fun T _ => hF (Finset.subset_insert a T)
      dsimp only [mean]
      rw [Finset.sum_powerset_insert ha, Finset.card_insert_of_notMem ha, pow_succ,
        div_mul_eq_div_div, le_div_iff₀ (by norm_num), add_div, mul_two]
      gcongr
  intro A B hab
  have extend (S : Finset X) : mean A ≤ mean (A ∪ S) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a T _ ih =>
      rw [Finset.union_insert]
      exact ih.trans (one a _)
  simpa only [Finset.union_eq_right.mpr hab] using extend B

/-- The expectation is monotone under inclusion of edges on a fixed vertex set. -/
theorem expectedMono {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G ≤ H) :
    expectedChromaticHalf G ≤ expectedChromaticHalf H := by
  let F (S : Finset (Sym2 V)) : ℝ :=
    (fromEdgeSet (S : Set (Sym2 V))).chromaticNumber.toNat
  have hF : Monotone F := by
    intro S T hST
    have leG : fromEdgeSet (S : Set (Sym2 V)) ≤ fromEdgeSet (T : Set (Sym2 V)) :=
      fromEdgeSet_mono (Finset.coe_subset.mpr hST)
    have fin : (fromEdgeSet (T : Set (Sym2 V))).chromaticNumber ≠ ⊤ :=
      (chromaticNumber_le_card.trans_lt (by simp)).ne
    dsimp only [F]
    exact_mod_cast ENat.toNat_le_toNat (chromaticNumber_mono _ leG) fin
  exact meanSubsetMono F hF (SimpleGraph.edgeFinset_mono h)

/-- Relabeling the smaller graph introduces isolated vertices and preserves its mean. -/
theorem expectedCopy {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    [Nonempty V] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (copy : SimpleGraph.Copy G H) :
    expectedChromaticHalf G ≤ expectedChromaticHalf H := by
  classical
  let f : V ↪ W := ⟨copy.toHom, copy.injective⟩
  rw [← expectedMapPadding G f]
  apply expectedMono
  intro x y hxy
  obtain ⟨u,v,h,rfl,rfl⟩ := (SimpleGraph.map_adj f G x y).mp hxy
  exact copy.toHom.map_adj h

/-- The lower bound on complete graphs alone. -/
def H1 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ (V : Type) [Fintype V] [DecidableEq V], 2 ≤ Fintype.card V →
    a * Fintype.card V / Real.log (Fintype.card V) <
      expectedChromaticHalf (⊤ : SimpleGraph V)

/-- The remaining graphs are vertex-critical and contain no clique of size at least half
their chromatic number and at least two. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj], 2 ≤ G.chromaticNumber →
    (∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ 2) →
    (∀ S : Finset V, S ≠ Finset.univ → (G.induce (S : Set V)).chromaticNumber < G.chromaticNumber) →
    (¬ ∃ S : Finset V, G.IsClique (S : Set V) ∧ 2 ≤ S.card ∧ G.chromaticNumber.toNat ≤ 2*S.card) →
    b * G.chromaticNumber.toNat / Real.log G.chromaticNumber.toNat < expectedChromaticHalf G

theorem main : H1 → H2 → OMA.R_opg_coloring_random_subgraphs_R2.H2 := by
  classical
  rintro ⟨a,ha,complete⟩ ⟨b,hb,poor⟩
  let c := min (a/2) b
  have hc : 0 < c := lt_min (by positivity) hb
  have all (n : ℕ) : ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], Fintype.card V = n → 2 ≤ G.chromaticNumber →
      (∀ v, G.degree v ≤ G.chromaticNumber.toNat ^ 2) →
      c * G.chromaticNumber.toNat / Real.log G.chromaticNumber.toNat < expectedChromaticHalf G := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G _ hn hchi hdeg
      have hfin : G.chromaticNumber ≠ ⊤ := (G.chromaticNumber_le_card.trans_lt (by simp)).ne
      have hk : 2 ≤ G.chromaticNumber.toNat := by
        apply ENat.natCast_le_natCast.mp
        rwa [ENat.natCast_toNat hfin]
      have hkR : (1 : ℝ) < G.chromaticNumber.toNat := by exact_mod_cast (show 1 < _ from hk)
      have hlog := Real.log_pos hkR
      by_cases rich : ∃ S : Finset V, G.IsClique (S : Set V) ∧ 2 ≤ S.card ∧ G.chromaticNumber.toNat ≤ 2*S.card
      · obtain ⟨S,hS,hsize,hratio⟩ := rich
        have : Nonempty (↥S) := (Finset.card_pos.mp (by omega : 0 < S.card)).to_subtype
        have hs' : 2 ≤ Fintype.card (↥S) := by simpa using hsize
        have topEq : G.induce (S : Set V) = ⊤ := G.induce_eq_top.mpr hS
        have embedded := SimpleGraph.Copy.induce G (S : Set V)
        have ht : (Fintype.card (↥S) : ℕ∞) ≤ G.chromaticNumber := by
          rw [← SimpleGraph.chromaticNumber_top, ← topEq]
          exact chromaticNumber_mono_of_hom embedded.toHom
        have htk : Fintype.card (↥S) ≤ G.chromaticNumber.toNat := by
          simpa using ENat.toNat_le_toNat ht hfin
        have Lt : 0 < Real.log (Fintype.card (↥S)) :=
          Real.log_pos (by exact_mod_cast (show 1 < Fintype.card (↥S) from hs'))
        have LtK : Real.log (Fintype.card (↥S)) ≤ Real.log G.chromaticNumber.toNat :=
          Real.log_le_log (by positivity) (by exact_mod_cast htk)
        have hratio' : (G.chromaticNumber.toNat : ℝ) ≤ 2*(Fintype.card (↥S) : ℝ) := by
          exact_mod_cast (show G.chromaticNumber.toNat ≤ 2 * Fintype.card (↥S) by simpa using hratio)
        have hcon : c * G.chromaticNumber.toNat ≤ a * Fintype.card (↥S) := by
          calc
            _ ≤ a/2 * G.chromaticNumber.toNat := by gcongr; exact min_le_left _ _
            _ ≤ a/2 * (2 * Fintype.card (↥S)) := by gcongr
            _ = _ := by ring
        have cliqueCopy : SimpleGraph.Copy (⊤ : SimpleGraph (↥S)) G := topEq ▸ embedded
        have mono := expectedCopy cliqueCopy
        exact (div_le_div_iff_of_pos_right hlog |>.mpr hcon).trans_lt
          ((div_le_div_of_nonneg_left (by positivity) Lt LtK).trans_lt
          ((complete (↥S) hs').trans_le mono))
      · by_cases critical : ∀ S : Finset V, S ≠ Finset.univ →
            (G.induce (S : Set V)).chromaticNumber < G.chromaticNumber
        · have smaller : c * G.chromaticNumber.toNat / Real.log G.chromaticNumber.toNat ≤
              b * G.chromaticNumber.toNat / Real.log G.chromaticNumber.toNat := by
            gcongr
            exact min_le_right _ _
          exact smaller.trans_lt (poor V G hchi hdeg critical rich)
        · push Not at critical
          obtain ⟨S,hS,hback⟩ := critical
          let K := G.induce (S : Set V)
          let emb := SimpleGraph.Copy.induce G (S : Set V)
          have same : K.chromaticNumber = G.chromaticNumber :=
            le_antisymm (chromaticNumber_mono_of_hom emb.toHom) hback
          have kχ : 2 ≤ K.chromaticNumber := same ▸ hchi
          have : Nonempty (↥S) := by
            by_contra! e
            let : IsEmpty (↥S) := e
            simp [SimpleGraph.chromaticNumber_eq_zero_of_isEmpty] at kχ
          have sk : Fintype.card (↥S) < n := by
            rw [← hn, Fintype.card_coe]
            exact Finset.card_lt_card ((Finset.ssubset_univ_iff).mpr hS)
          have dK : ∀ v, K.degree v ≤ K.chromaticNumber.toNat ^ 2 := by
            rw [same]
            intro v
            exact (emb.degree_le v).trans (hdeg v.val)
          have hK := ih _ sk (↥S) K rfl kχ dK
          rw [same] at hK
          exact hK.trans_le (expectedCopy emb)
  exact ⟨c,hc,fun V _ _ G _ hχ hd _ => all _ V G rfl hχ hd⟩

end OMA.R_opg_coloring_random_subgraphs_R2_H2_R1

