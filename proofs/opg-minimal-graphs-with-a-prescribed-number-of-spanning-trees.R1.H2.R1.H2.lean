import OMAReductions.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1
import Mathlib

-- Projection of the merged proof of opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2
-- (Cayley's formula; proofs/opg-minimal-graphs-with-a-prescribed-number-of-spanning-trees.R1.H2.lean on main,
-- by Samuel Kahessay), restricted to k ≠ 3 for the split reduction by @thread3d (PR #300987).

/-!
Cayley's formula for the complete graph on `Fin k`.

Proof: a spanning tree is encoded by its parent map towards the root (each non-root vertex points
to a neighbour strictly closer to the root). Parent maps are counted through rooted forest maps
(non-root vertices `U` pointing into `U ∪ R`, with a strictly decreasing rank), using the
first-layer recursion `F(U, R) = ∑_{A ⊆ U} |R| ^ |A| F(U - A, A)` and the binomial theorem,
giving `F(U, R) = |R| (|U| + |R|) ^ (|U| - 1)`.
-/

namespace OMA.CayleyH2Aux

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

noncomputable def Fo (U R : Finset α) : Finset (α → α) := by
  classical
  exact Finset.univ.filter (fun f => (∀ x, x ∉ U → f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧
    ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x)

theorem mem_Fo {U R : Finset α} {f : α → α} : f ∈ Fo U R ↔
    (∀ x, x ∉ U → f x = x) ∧ (∀ x ∈ U, f x ∈ U ∪ R) ∧
      ∃ ρ : α → ℕ, ∀ x ∈ U, ρ (f x) < ρ x := by
  unfold Fo; simp

noncomputable def Pm (A R : Finset α) : Finset (α → α) := by
  classical
  exact Finset.univ.filter (fun h => (∀ x, x ∉ A → h x = x) ∧ ∀ x ∈ A, h x ∈ R)

theorem mem_Pm {A R : Finset α} {h : α → α} : h ∈ Pm A R ↔
    (∀ x, x ∉ A → h x = x) ∧ ∀ x ∈ A, h x ∈ R := by
  unfold Pm; simp

theorem card_Pm (A R : Finset α) : (Pm A R).card = R.card ^ A.card := by
  rw [← Finset.prod_const, ← Finset.card_pi]
  apply Finset.card_nbij' (fun h a _ => h a) (fun p x => if hx : x ∈ A then p x hx else x)
  · intro h hh
    rw [Finset.mem_coe, mem_Pm] at hh
    rw [Finset.mem_coe, Finset.mem_pi]
    intro a ha
    exact hh.2 a ha
  · intro p hp
    rw [Finset.mem_coe, Finset.mem_pi] at hp
    rw [Finset.mem_coe, mem_Pm]
    refine ⟨fun x hx => by simp [hx], fun x hx => by simp [hx, hp x hx]⟩
  · intro h hh
    rw [Finset.mem_coe, mem_Pm] at hh
    funext x
    by_cases hx : x ∈ A
    · simp [hx]
    · simp [hx, hh.1 x hx]
  · intro p _
    funext a ha
    simp [ha]

theorem exists_root {U R : Finset α} {f : α → α} (hf : f ∈ Fo U R) (hU : U.Nonempty) :
    ∃ x ∈ U, f x ∈ R := by
  rw [mem_Fo] at hf
  obtain ⟨_, hmap, ρ, hρ⟩ := hf
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image U ρ hU
  refine ⟨x, hx, ?_⟩
  rcases Finset.mem_union.mp (hmap x hx) with h | h
  · exact absurd (hmin _ h) (not_le.mpr (hρ x hx))
  · exact h

theorem card_fiber {U R A : Finset α} (hUR : Disjoint U R) (hA : A ⊆ U) :
    ((Fo U R).filter (fun f => U.filter (fun x => f x ∈ R) = A)).card =
      (Fo (U \ A) A).card * R.card ^ A.card := by
  rw [← card_Pm, ← Finset.card_product]
  apply Finset.card_nbij'
    (fun f => ((fun x => if x ∈ A then x else f x), (fun x => if x ∈ A then f x else x)))
    (fun p x => if x ∈ A then p.2 x else p.1 x)
  · intro f hf
    rw [Finset.mem_coe, Finset.mem_filter, mem_Fo] at hf
    obtain ⟨⟨hfix, hmap, ρ, hρ⟩, hfA⟩ := hf
    have hAiff : ∀ x, x ∈ A ↔ x ∈ U ∧ f x ∈ R := by
      intro x; rw [← hfA, Finset.mem_filter]
    rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm]
    refine ⟨⟨?_, ?_, ρ, ?_⟩, ?_, ?_⟩
    · intro x hx
      by_cases hxA : x ∈ A
      · simp [hxA]
      · simp only [hxA, if_false]
        apply hfix
        intro hxU
        exact hx (Finset.mem_sdiff.mpr ⟨hxU, hxA⟩)
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      simp only [hx.2, if_false]
      have h1 := hmap x hx.1
      have h2 : f x ∉ R := fun h => hx.2 ((hAiff x).mpr ⟨hx.1, h⟩)
      have h3 : f x ∈ U := by
        rcases Finset.mem_union.mp h1 with h | h
        · exact h
        · exact absurd h h2
      by_cases h4 : f x ∈ A
      · exact Finset.mem_union_right _ h4
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h3, h4⟩)
    · intro x hx
      rw [Finset.mem_sdiff] at hx
      have := hρ x hx.1
      simp only [hx.2, if_false]
      exact this
    · intro x hx
      simp [hx]
    · intro x hx
      simp only [hx, if_true]
      exact ((hAiff x).mp hx).2
  · rintro ⟨g, h⟩ hgh
    rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm] at hgh
    obtain ⟨⟨gfix, gmap, ρ, hρ⟩, hfixh, hmaph⟩ := hgh
    rw [Finset.mem_coe, Finset.mem_filter, mem_Fo]
    refine ⟨⟨?_, ?_, fun x => if x ∈ U then ρ x + 1 else 0, ?_⟩, ?_⟩
    · intro x hx
      have hxA : x ∉ A := fun h' => hx (hA h')
      simp only [hxA, if_false]
      exact gfix x (fun h' => hx (Finset.mem_sdiff.mp h').1)
    · intro x hx
      by_cases hxA : x ∈ A
      · simp only [hxA, if_true]
        exact Finset.mem_union_right _ (hmaph x hxA)
      · simp only [hxA, if_false]
        have := gmap x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
        rcases Finset.mem_union.mp this with h' | h'
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mp h').1
        · exact Finset.mem_union_left _ (hA h')
    · intro x hx
      by_cases hxA : x ∈ A
      · simp only [hxA, if_true, hx]
        have hR := hmaph x hxA
        have hnU : h x ∉ U := fun h' => Finset.disjoint_left.mp hUR h' hR
        simp [hnU]
      · simp only [hxA, if_false, hx]
        have hx' : x ∈ U \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
        have := gmap x hx'
        have hgU : g x ∈ U := by
          rcases Finset.mem_union.mp this with h' | h'
          · exact (Finset.mem_sdiff.mp h').1
          · exact hA h'
        simp only [hgU, if_true]
        have := hρ x hx'
        dsimp only at this ⊢
        omega
    · ext x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hxR⟩
        by_contra hxA
        simp only [hxA, if_false] at hxR
        have := gmap x (Finset.mem_sdiff.mpr ⟨hx, hxA⟩)
        have hgU : g x ∈ U := by
          rcases Finset.mem_union.mp this with h' | h'
          · exact (Finset.mem_sdiff.mp h').1
          · exact hA h'
        exact Finset.disjoint_left.mp hUR hgU hxR
      · intro hxA
        refine ⟨hA hxA, ?_⟩
        simp only [hxA, if_true]
        exact hmaph x hxA
  · intro f _
    funext x
    by_cases hx : x ∈ A <;> simp [hx]
  · rintro ⟨g, h⟩ hgh
    rw [Finset.mem_coe, Finset.mem_product, mem_Fo, mem_Pm] at hgh
    obtain ⟨⟨gfix, _, _⟩, hfixh, _⟩ := hgh
    ext x
    · by_cases hx : x ∈ A
      · simp only [hx, if_true]
        exact (gfix x (fun h' => (Finset.mem_sdiff.mp h').2 hx)).symm
      · simp [hx]
    · by_cases hx : x ∈ A
      · simp [hx]
      · simp only [hx, if_false]
        exact (hfixh x hx).symm

theorem card_rec {U R : Finset α} (hUR : Disjoint U R) :
    (Fo U R).card = ∑ A ∈ U.powerset, (Fo (U \ A) A).card * R.card ^ A.card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => U.filter (fun x => f x ∈ R))
    (t := U.powerset)]
  · apply Finset.sum_congr rfl
    intro A hA
    exact card_fiber hUR (Finset.mem_powerset.mp hA)
  · intro f _
    simp only [Finset.mem_coe, Finset.mem_powerset]
    exact Finset.filter_subset _ _

theorem card_empty_roots {U : Finset α} (hU : U.Nonempty) : (Fo U (∅ : Finset α)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨x, _, hx⟩ := exists_root hf hU
  simp at hx

theorem card_empty_U (R : Finset α) : (Fo (∅ : Finset α) R).card = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨id, ?_⟩
  ext f
  rw [mem_Fo, Finset.mem_singleton]
  constructor
  · rintro ⟨h, _⟩
    funext x
    exact h x (Finset.notMem_empty x)
  · rintro rfl
    exact ⟨fun _ _ => rfl, fun x hx => absurd hx (Finset.notMem_empty x), fun _ => 0, fun x hx =>
      absurd hx (Finset.notMem_empty x)⟩

def Tc (m k : ℕ) : ℕ := if m = 0 then 1 else k * (m + k) ^ (m - 1)

theorem sum_identity (n k : ℕ) :
    ∑ j ∈ range (n + 2), (n + 1).choose j • (Tc (n + 1 - j) j * k ^ j) = Tc (n + 1) k := by
  rw [Finset.sum_range_succ']
  have h0 : Tc (n + 1 - 0) 0 = 0 := by simp [Tc]
  rw [h0]
  simp only [zero_mul, smul_zero, add_zero]
  have hT : Tc (n + 1) k = k * (k + (n + 1)) ^ n := by
    rw [Tc, if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel]; ring
  rw [hT, add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [smul_eq_mul]
  rcases Nat.lt_or_ge j n with hlt | hge
  · obtain ⟨d, rfl⟩ : ∃ d, n = j + d + 1 := ⟨n - j - 1, by omega⟩
    have hsub : j + d + 1 + 1 - (j + 1) = d + 1 := by omega
    have hsub2 : j + d + 1 - j = d + 1 := by omega
    rw [hsub, hsub2]
    have hTc : Tc (d + 1) (j + 1) = (j + 1) * (j + d + 1 + 1) ^ d := by
      rw [Tc, if_neg (Nat.succ_ne_zero d), Nat.add_sub_cancel]; ring
    rw [hTc]
    have hc := Nat.add_one_mul_choose_eq (j + d + 1) j
    calc (j + d + 1 + 1).choose (j + 1) * ((j + 1) * (j + d + 1 + 1) ^ d * k ^ (j + 1))
        = ((j + d + 1 + 1).choose (j + 1) * (j + 1)) * (j + d + 1 + 1) ^ d * k ^ (j + 1) := by
          ring
      _ = ((j + d + 1 + 1) * (j + d + 1).choose j) * (j + d + 1 + 1) ^ d * k ^ (j + 1) := by
          rw [hc]
      _ = _ := by simp only [Nat.cast_id]; ring
  · have hj : j = n := le_antisymm hjn hge
    subst hj
    simp [Tc]
    ring

theorem card_Fo : ∀ m : ℕ, ∀ U R : Finset α, U.card = m → Disjoint U R →
    (Fo U R).card = Tc m R.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro U R hm hUR
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      rw [Finset.card_eq_zero.mp hm, card_empty_U]
      simp [Tc]
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
      have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      rw [card_rec hUR]
      have key : ∀ A ∈ U.powerset, (Fo (U \ A) A).card * R.card ^ A.card =
          Tc (n + 1 - A.card) A.card * R.card ^ A.card := by
        intro A hA
        rw [Finset.mem_powerset] at hA
        congr 1
        rcases Finset.eq_empty_or_nonempty A with hAe | hAne
        · subst hAe
          rw [Finset.sdiff_empty, card_empty_roots hUne]
          simp [Tc]
        · have hcard : (U \ A).card = n + 1 - A.card := by
            rw [Finset.card_sdiff_of_subset hA, hm]
          apply ih (n + 1 - A.card) (by have := hAne.card_pos; omega) _ _ hcard
          exact Finset.sdiff_disjoint
      rw [Finset.sum_congr rfl key]
      rw [Finset.sum_powerset_apply_card (fun j => Tc (n + 1 - j) j * R.card ^ j), hm]
      exact sum_identity n R.card


/-- edges of a parent map -/
def Phi (r : α) (f : α → α) : Set (Sym2 α) :=
  (fun x => s(x, f x)) '' ((univ.erase r : Finset α) : Set α)

theorem injOn_edge {r : α} {f : α → α} {ρ : α → ℕ}
    (hρ : ∀ x ∈ univ.erase r, ρ (f x) < ρ x) :
    Set.InjOn (fun x => s(x, f x)) ((univ.erase r : Finset α) : Set α) := by
  intro x hx y hy hxy
  simp only [Sym2.eq_iff] at hxy
  rcases hxy with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact h1
  · have a := hρ x hx
    have b := hρ y hy
    rw [h2] at a
    rw [← h1] at b
    omega

theorem ncard_Phi {r : α} {f : α → α} {ρ : α → ℕ}
    (hρ : ∀ x ∈ univ.erase r, ρ (f x) < ρ x) :
    (Phi r f).ncard = Fintype.card α - 1 := by
  unfold Phi
  rw [(injOn_edge hρ).ncard_image, Set.ncard_coe_finset,
    Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

theorem exists_closer {G : SimpleGraph α} {x r : α} (h : G.Reachable x r) (hx : x ≠ r) :
    ∃ p, G.Adj x p ∧ G.dist p r < G.dist x r := by
  obtain ⟨w, hw⟩ := h.exists_walk_length_eq_dist
  cases w with
  | nil => exact absurd rfl hx
  | cons hadj w' =>
    refine ⟨_, hadj, lt_of_le_of_lt (SimpleGraph.dist_le w') ?_⟩
    rw [← hw, SimpleGraph.Walk.length_cons]
    omega

section
variable {r : α} {f : α → α} (hf : f ∈ Fo (univ.erase r) {r})
include hf

theorem Fo_fix : f r = r := by
  rw [mem_Fo] at hf
  exact hf.1 r (by simp)

theorem Fo_rank : ∃ ρ : α → ℕ, ∀ x ∈ univ.erase r, ρ (f x) < ρ x := by
  rw [mem_Fo] at hf
  exact hf.2.2

theorem Fo_ne {x : α} (hx : x ≠ r) : f x ≠ x := by
  obtain ⟨ρ, hρ⟩ := Fo_rank hf
  intro h
  have := hρ x (by simp [hx])
  rw [h] at this
  omega

theorem Phi_sub_top : Phi r f ⊆ (⊤ : SimpleGraph α).edgeSet := by
  rintro e ⟨x, hx, rfl⟩
  rw [SimpleGraph.mem_edgeSet, SimpleGraph.top_adj]
  have hx' : x ≠ r := by simpa using hx
  exact (Fo_ne hf hx').symm

theorem Phi_adj {x : α} (hx : x ≠ r) : (SimpleGraph.fromEdgeSet (Phi r f)).Adj x (f x) := by
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨x, by simp [hx], rfl⟩, (Fo_ne hf hx).symm⟩

theorem Phi_reach (x : α) : (SimpleGraph.fromEdgeSet (Phi r f)).Reachable x r := by
  obtain ⟨ρ, hρ⟩ := Fo_rank hf
  induction hn : ρ x using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases hx : x = r
    · subst hx; rfl
    · have hlt := hρ x (by simp [hx])
      exact (Phi_adj hf hx).reachable.trans (ih _ (hn ▸ hlt) (f x) rfl)

theorem Phi_tree : (SimpleGraph.fromEdgeSet (Phi r f)).IsTree := by
  have : Nonempty α := ⟨r⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => (Phi_reach hf u).trans (Phi_reach hf v).symm⟩, ?_⟩
  obtain ⟨ρ, hρ⟩ := Fo_rank hf
  rw [SimpleGraph.edgeSet_fromEdgeSet, Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  have hd : Phi r f \ Sym2.diagSet = Phi r f := by
    ext e
    refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
    have h1 := Phi_sub_top hf he
    rw [SimpleGraph.edgeSet_top] at h1
    exact h1
  rw [hd, ncard_Phi hρ]
  have : 0 < Fintype.card α := Fintype.card_pos
  omega

theorem dist_dec : ∀ x ∈ univ.erase r, (SimpleGraph.fromEdgeSet (Phi r f)).dist (f x) r <
    (SimpleGraph.fromEdgeSet (Phi r f)).dist x r := by
  intro x hx
  induction hn : (SimpleGraph.fromEdgeSet (Phi r f)).dist x r using Nat.strong_induction_on
    generalizing x with
  | _ n ih =>
    have hxr : x ≠ r := by simpa using hx
    obtain ⟨p, hadj, hp⟩ := exists_closer (Phi_reach hf x) hxr
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    obtain ⟨⟨z, hz, hze⟩, _⟩ := hadj
    simp only [Sym2.eq_iff] at hze
    rcases hze with ⟨hz1, h2⟩ | ⟨hz1, h2⟩
    · subst hz1; rw [← hn, h2]; exact hp
    · subst hz1
      have := ih _ (hn ▸ hp) z hz rfl
      rw [h2] at this
      omega

end

theorem Phi_inj {r : α} {f g : α → α} (hf : f ∈ Fo (univ.erase r) {r})
    (hg : g ∈ Fo (univ.erase r) {r}) (h : Phi r f = Phi r g) : f = g := by
  funext x
  by_cases hx : x = r
  · subst hx; rw [Fo_fix hf, Fo_fix hg]
  · have hxU : x ∈ univ.erase r := by simp [hx]
    have hmem : s(x, g x) ∈ Phi r f := by rw [h]; exact ⟨x, hxU, rfl⟩
    obtain ⟨z, hz, hze⟩ := hmem
    simp only [Sym2.eq_iff] at hze
    rcases hze with ⟨rfl, h1⟩ | ⟨hz1, h2⟩
    · exact h1
    · have a := dist_dec hf z hz
      have b := dist_dec hg x hxU
      rw [← h] at b
      rw [h2, hz1] at a
      omega

theorem Phi_surj {r : α} {T : Set (Sym2 α)} (hT : T ⊆ (⊤ : SimpleGraph α).edgeSet)
    (htree : (SimpleGraph.fromEdgeSet T).IsTree) :
    ∃ f ∈ Fo (univ.erase r) {r}, Phi r f = T := by
  classical
  set G := SimpleGraph.fromEdgeSet T with hG
  have hp : ∀ x, x ≠ r → ∃ p, G.Adj x p ∧ G.dist p r < G.dist x r :=
    fun x hx => exists_closer (htree.connected.preconnected x r) hx
  let f : α → α := fun x => if h : x = r then r else Classical.choose (hp x h)
  have hfx : ∀ x (h : x ≠ r), f x = Classical.choose (hp x h) := by
    intro x h; simp [f, h]
  have hfo : f ∈ Fo (univ.erase r) {r} := by
    rw [mem_Fo]
    refine ⟨?_, ?_, fun x => G.dist x r, ?_⟩
    · intro x hx
      have : x = r := by simpa using hx
      subst this; simp [f]
    · intro x _
      by_cases h : f x = r
      · simp [h]
      · simp [h]
    · intro x hx
      have hxr : x ≠ r := by simpa using hx
      rw [hfx x hxr]
      exact (Classical.choose_spec (hp x hxr)).2
  refine ⟨f, hfo, ?_⟩
  obtain ⟨ρ, hρ⟩ := Fo_rank hfo
  apply Set.eq_of_subset_of_ncard_le
  · rintro e ⟨x, hx, rfl⟩
    have hxr : x ≠ r := by simpa using hx
    have := (Classical.choose_spec (hp x hxr)).1
    rw [← hfx x hxr, hG, SimpleGraph.fromEdgeSet_adj] at this
    exact this.1
  · rw [ncard_Phi hρ]
    have h1 := (SimpleGraph.isTree_iff_connected_and_card.mp htree).2
    rw [SimpleGraph.edgeSet_fromEdgeSet, Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h1
    have hd : T \ Sym2.diagSet = T := by
      ext e
      refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
      have h1 := hT he
      rw [SimpleGraph.edgeSet_top] at h1
      exact h1
    rw [hd] at h1
    omega
  · exact Set.toFinite T

theorem cayley_gen (r : α) (h2 : 2 ≤ Fintype.card α) :
    {T : Set (Sym2 α) | T ⊆ (⊤ : SimpleGraph α).edgeSet ∧
      (SimpleGraph.fromEdgeSet T).IsTree}.ncard =
      Fintype.card α ^ (Fintype.card α - 2) := by
  have hset : {T : Set (Sym2 α) | T ⊆ (⊤ : SimpleGraph α).edgeSet ∧
      (SimpleGraph.fromEdgeSet T).IsTree} =
      (Phi r) '' ((Fo (univ.erase r) {r} : Finset (α → α)) : Set (α → α)) := by
    ext T
    constructor
    · rintro ⟨hT, htree⟩
      obtain ⟨f, hf, rfl⟩ := Phi_surj (r := r) hT htree
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      exact ⟨Phi_sub_top hf, Phi_tree hf⟩
  rw [hset, Set.InjOn.ncard_image (fun f hf g hg h => Phi_inj hf hg h), Set.ncard_coe_finset,
    card_Fo (Fintype.card α - 1) _ _ (by rw [Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ]) (by simp)]
  simp only [Tc, Finset.card_singleton]
  rw [if_neg (by omega), one_mul]
  congr 1
  omega


end OMA.CayleyH2Aux

theorem OMA.CayleyH2Aux.h2_main : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1.H2 := by
  intro k hk
  rw [OMA.S_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees.numSpanningTrees]
  have h := OMA.CayleyH2Aux.cayley_gen (α := Fin k) ⟨0, by omega⟩ (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at h
  exact h

theorem OMA.solution : OMA.R_opg_minimal_graphs_with_a_prescribed_number_of_spanning_trees_R1_H2_R1.H2 :=
  fun k hk _ => OMA.CayleyH2Aux.h2_main k hk
