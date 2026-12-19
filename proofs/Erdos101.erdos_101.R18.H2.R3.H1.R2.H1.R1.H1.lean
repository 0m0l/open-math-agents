import OMAReductions.R_Erdos101_erdos_101_R18_H2_R3_H1_R2_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! Counting noncollinear triangles on four-point lines by triangle removal. -/

-- Credit: @longvvy

open EuclideanGeometry Finset SimpleGraph
open scoped Classical

namespace FourPointTriangles

noncomputable section

abbrev PlaneLine := AffineSubspace ℝ ℝ²

def side (T : Finset ℝ²) (a b : ℝ²) : Prop :=
  a ≠ b ∧ line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²)

def graph (T : Finset ℝ²) : SimpleGraph T where
  Adj a b := side T a.val b.val
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def pts (T : Finset ℝ²) (L : PlaneLine) := T.filter fun a => a ∈ L

variable {T : Finset ℝ²} {L : PlaneLine}

lemma four (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) : (pts T L).card = 4 := by
  have e : (↑(pts T L) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext x
    simp [pts, and_comm]
  rw [← Set.ncard_coe_finset, e]
  exact h.2

lemma determines (h : L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    {a b : ℝ²} (ha : a ∈ L) (hb : b ∈ L) (hne : a ≠ b) : line[ℝ, a, b] = L := by
  obtain ⟨p, _, q, _, _, rfl⟩ := h.1
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne ha hb hne

-- Count ordered pairs. Each line accounts for exactly twelve of them.
lemma manyLines {u : ℝ}
    (hd : ∀ b ∈ T, u * T.card ≤ ((T.filter fun a => side T a b).card : ℝ)) :
    ∃ S : Finset PlaneLine, (∀ L ∈ S, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) ∧
      u / 12 * (T.card : ℝ) ^ 2 ≤ S.card := by
  let E := (T ×ˢ T).filter fun p => side T p.2 p.1
  let S := E.image fun p => line[ℝ, p.2, p.1]
  have valid : ∀ L ∈ S, L ∈ linesWithPointsFor 4 (T : Set ℝ²) := by
    intro L hL
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hL
    exact (mem_filter.mp hp).2.2
  refine ⟨S, valid, ?_⟩
  have low : u * (T.card : ℝ) ^ 2 ≤ E.card := by
    calc
      _ = ∑ _b ∈ T, u * (T.card : ℝ) := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ b ∈ T, ((T.filter fun a => side T a b).card : ℝ) := sum_le_sum hd
      _ = (E.card : ℝ) := by
        unfold E
        rw [natCast_card_filter, sum_product]
        simp only [sum_boole]
  have cover : E ⊆ S.biUnion (fun L => (pts T L).offDiag) := by
    intro p hp
    obtain ⟨hpT, h⟩ := mem_filter.mp hp
    obtain ⟨hb, ha⟩ := mem_product.mp hpT
    refine mem_biUnion.mpr ⟨_, mem_image_of_mem _ hp, mem_offDiag.mpr ⟨?_, ?_, h.1.symm⟩⟩
    · exact mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ..⟩
    · exact mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ..⟩
  have high : E.card ≤ S.card * 12 := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _L ∈ S, 12 := by
        apply sum_le_sum
        intro L hL
        rw [offDiag_card, four (valid L hL)]
      _ = S.card * 12 := by simp
  have h : (E.card : ℝ) ≤ (S.card : ℝ) * 12 := by exact_mod_cast high
  linarith

-- Select one triangle per line. Any two common vertices determine the line.
lemma far {u : ℝ}
    (hd : ∀ b ∈ T, u * T.card ≤ ((T.filter fun a => side T a b).card : ℝ)) :
    (graph T).FarFromTriangleFree (u / 12) := by
  obtain ⟨S, valid, big⟩ := manyLines hd
  have pick : ∀ L ∈ S, ∃ t : Finset T, t.card = 3 ∧ ∀ x ∈ t, x.val ∈ L := by
    intro L hL
    have hc : (T.attach.filter fun x => x.val ∈ L).card = 4 := by
      rw [filter_attach (fun x => x ∈ L), card_map, card_attach]
      exact four (valid L hL)
    obtain ⟨t, ht, h3⟩ := exists_subset_card_eq (show 3 ≤ _ from (by decide : 3 ≤ 4).trans hc.ge)
    exact ⟨t, h3, fun x hx => (mem_filter.mp (ht hx)).2⟩
  choose! tri size onLine using pick
  have unique : ∀ L ∈ S, ∀ M ∈ S, ∀ x ∈ tri L, x ∈ tri M →
      ∀ y ∈ tri L, y ∈ tri M → x ≠ y → L = M := by
    intro L hL M hM x hx hx' y hy hy' hxy
    have ne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    exact (determines (valid L hL) (onLine L hL x hx) (onLine L hL y hy) ne).symm.trans
      (determines (valid M hM) (onLine M hM x hx') (onLine M hM y hy') ne)
  refine farFromTriangleFree_of_disjoint_triangles (S.image tri) ?_ ?_ ?_
  · intro t ht
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    refine mem_cliqueFinset_iff.mpr ⟨?_, size L hL⟩
    intro x hx y hy hxy
    have ne : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
    refine ⟨ne, ?_⟩
    rw [determines (valid L hL) (onLine L hL x hx) (onLine L hL y hy) ne]
    exact valid L hL
  · intro t ht s hs hts x hx y hy
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hs
    by_contra hxy
    exact hts (congrArg tri (unique L hL M hM x hx.1 hx.2 y hy.1 hy.2 hxy))
  · have inj : Set.InjOn tri S := by
      intro L hL M hM he
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (show 1 < (tri L).card by rw [size L hL]; decide)
      exact unique L hL M hM x hx (he ▸ hx) y hy (he ▸ hy) hxy
    rw [card_image_of_injOn inj, Fintype.card_coe, Nat.cast_pow]
    exact big

def good (T : Finset ℝ²) :=
  (T ×ˢ T ×ˢ T).filter (fun q : ℝ² × ℝ² × ℝ² =>
    let (a, b, c) := q
    a ≠ b ∧ b ≠ c ∧ c ≠ a ∧ line[ℝ, a, b] ≠ line[ℝ, b, c] ∧
    line[ℝ, a, b] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
    line[ℝ, b, c] ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
    line[ℝ, c, a] ∈ linesWithPointsFor 4 (T : Set ℝ²))

def completions (T : Finset ℝ²) (p : ℝ² × ℝ²) :=
  (((pts T line[ℝ, p.1, p.2]).erase p.1).erase p.2).image (fun c => (p.1, p.2, c))

def pairs (T : Finset ℝ²) := (T ×ˢ T).filter fun p => side T p.1 p.2

lemma fewCompletions (T : Finset ℝ²) :
    ((pairs T).biUnion (completions T)).card ≤ 2 * T.card ^ 2 := by
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _p ∈ pairs T, 2 := by
      apply sum_le_sum
      rintro ⟨a, b⟩ hp
      obtain ⟨hT, hab, hL⟩ := mem_filter.mp hp
      obtain ⟨ha, hb⟩ := mem_product.mp hT
      have ha' : a ∈ pts T line[ℝ, a, b] :=
        mem_filter.mpr ⟨ha, left_mem_affineSpan_pair ..⟩
      have hb' : b ∈ (pts T line[ℝ, a, b]).erase a :=
        mem_erase.mpr ⟨Ne.symm hab, mem_filter.mpr ⟨hb, right_mem_affineSpan_pair ..⟩⟩
      refine card_image_le.trans ?_
      change (((pts T line[ℝ, a, b]).erase a).erase b).card ≤ 2
      rw [card_erase_of_mem hb', card_erase_of_mem ha', four hL]
    _ = 2 * (pairs T).card := by simp [mul_comm]
    _ ≤ _ := by
      have h : (pairs T).card ≤ (T ×ˢ T).card := card_le_card (filter_subset _ _)
      rw [card_product, ← sq] at h
      exact Nat.mul_le_mul_left _ h

-- Forget the ordering to cover every graph triangle by an ordered triple.
lemma countCliques (T : Finset ℝ²) :
    ((graph T).cliqueFinset 3).card ≤ (good T).card + 2 * T.card ^ 2 := by
  let U := good T ∪ (pairs T).biUnion (completions T)
  let forgetOrder := fun q : ℝ² × ℝ² × ℝ² =>
    T.attach.filter fun x => x.val = q.1 ∨ x.val = q.2.1 ∨ x.val = q.2.2
  have h : ((graph T).cliqueFinset 3).card ≤ U.card := by
    apply card_le_card_of_surjOn forgetOrder
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp ht)
    have hca : side T c.val a.val := hac.symm
    change side T a.val b.val at hab
    change side T b.val c.val at hbc
    refine ⟨(a.val, b.val, c.val), ?_, ?_⟩
    · apply mem_union.mpr
      by_cases e : line[ℝ, a.val, b.val] = line[ℝ, b.val, c.val]
      · right
        have hc : c.val ∈ line[ℝ, a.val, b.val] := by
          rw [e]
          exact right_mem_affineSpan_pair ..
        refine mem_biUnion.mpr ⟨(a.val, b.val), mem_filter.mpr
          ⟨mem_product.mpr ⟨a.property, b.property⟩, hab⟩, ?_⟩
        exact mem_image.mpr ⟨c.val, mem_erase.mpr ⟨Ne.symm hbc.1,
          mem_erase.mpr ⟨hca.1, mem_filter.mpr ⟨c.property, hc⟩⟩⟩, rfl⟩
      · left
        exact mem_filter.mpr ⟨mem_product.mpr ⟨a.property, mem_product.mpr
          ⟨b.property, c.property⟩⟩, hab.1, hbc.1, hca.1, e, hab.2, hbc.2, hca.2⟩
    · ext x
      simp [forgetOrder]
  exact h.trans ((card_union_le _ _).trans (Nat.add_le_add_left (fewCompletions T) _))

end

end FourPointTriangles

open FourPointTriangles

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R18_H2_R3_H1_R2_H1_R1.H1 := by
  intro u hu
  let δ := triangleRemovalBound (u / 12)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / δ)
  refine ⟨δ / 2, by positivity, N, ?_⟩
  intro T hT _ hd
  change δ / 2 * (T.card : ℝ) ^ 3 ≤ ((good T).card : ℝ)
  have deg : ∀ b ∈ T, u * T.card ≤ ((T.filter fun a => side T a b).card : ℝ) := by
    intro b hb
    refine (hd b hb).trans ?_
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    exact mem_filter.mpr (mem_filter.mp ha)
  have low := (far deg).le_card_cliqueFinset
  rw [Fintype.card_coe] at low
  have high : (((graph T).cliqueFinset 3).card : ℝ) ≤
      (good T).card + 2 * (T.card : ℝ) ^ 2 := by exact_mod_cast countCliques T
  have hn : 4 ≤ (T.card : ℝ) * δ :=
    (div_le_iff₀ hδ).mp (hN.le.trans (Nat.cast_le.mpr hT))
  have bound := mul_le_mul_of_nonneg_right hn (sq_nonneg (T.card : ℝ))
  change δ * (T.card : ℝ) ^ 3 ≤ _ at low
  linarith only [low, high, bound]
