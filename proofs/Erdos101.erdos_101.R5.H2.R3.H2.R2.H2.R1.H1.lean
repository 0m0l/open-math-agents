import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-! Triangle removal for a dense family of lines containing exactly three points each. -/

-- Credit: @longvvy

open EuclideanGeometry Finset SimpleGraph
open scoped Classical

namespace ThreePointLines

noncomputable section

abbrev PlaneLine := AffineSubspace ℝ ℝ²

def graph (B : Finset ℝ²) (G : Finset PlaneLine) : SimpleGraph B where
  Adj a b := a.val ≠ b.val ∧ line[ℝ, a.val, b.val] ∈ G
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [Set.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def tri (B : Finset ℝ²) (L : PlaneLine) : Finset B :=
  B.attach.filter fun x => x.val ∈ L

variable {B : Finset ℝ²} {G : Finset PlaneLine} {L : PlaneLine}

lemma size (h : L ∈ linesWithPointsFor 3 (B : Set ℝ²)) : (tri B L).card = 3 := by
  have e : (↑(B.filter fun x => x ∈ L) : Set ℝ²) = (L : Set ℝ²) ∩ B := by
    ext x
    simp [and_comm]
  unfold tri
  rw [filter_attach (fun x => x ∈ L), card_map, card_attach, ← Set.ncard_coe_finset, e]
  exact h.2

lemma determines (h : L ∈ linesWithPointsFor 3 (B : Set ℝ²))
    {a b : B} (ha : a ∈ tri B L) (hb : b ∈ tri B L) (hne : a ≠ b) :
    line[ℝ, a.val, b.val] = L := by
  obtain ⟨p, _, q, _, _, rfl⟩ := h.1
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (fun e => hne (Subtype.ext e))

lemma lineBound (valid : ∀ L ∈ G, L ∈ linesWithPointsFor 3 (B : Set ℝ²)) :
    G.card ≤ B.card ^ 2 := by
  rw [sq, ← card_product]
  apply card_le_card_of_surjOn (fun p : ℝ² × ℝ² => line[ℝ, p.1, p.2])
  intro L hL
  obtain ⟨p, hp, q, hq, _, rfl⟩ := (valid L hL).1
  exact ⟨(p, q), mem_product.mpr ⟨hp, hq⟩, rfl⟩

-- Each line contributes one triangle, and a shared edge determines its line.
lemma far {ε : ℝ} (valid : ∀ L ∈ G, L ∈ linesWithPointsFor 3 (B : Set ℝ²))
    (big : ε * (B.card : ℝ) ^ 2 ≤ G.card) : (graph B G).FarFromTriangleFree ε := by
  have unique : ∀ L ∈ G, ∀ M ∈ G, ∀ x ∈ tri B L, x ∈ tri B M →
      ∀ y ∈ tri B L, y ∈ tri B M → x ≠ y → L = M := by
    intro L hL M hM x hx hx' y hy hy' hxy
    exact (determines (valid L hL) hx hy hxy).symm.trans
      (determines (valid M hM) hx' hy' hxy)
  refine farFromTriangleFree_of_disjoint_triangles (G.image (tri B)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    refine mem_cliqueFinset_iff.mpr ⟨?_, size (valid L hL)⟩
    intro x hx y hy hxy
    refine ⟨fun e => hxy (Subtype.ext e), ?_⟩
    rw [determines (valid L hL) hx hy hxy]
    exact hL
  · intro t ht s hs hts x hx y hy
    obtain ⟨L, hL, rfl⟩ := mem_image.mp ht
    obtain ⟨M, hM, rfl⟩ := mem_image.mp hs
    by_contra hxy
    exact hts (congrArg (tri B) (unique L hL M hM x hx.1 hx.2 y hy.1 hy.2 hxy))
  · have inj : Set.InjOn (tri B) G := by
      intro L hL M hM he
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp
        (show 1 < (tri B L).card by rw [size (valid L hL)]; decide)
      exact unique L hL M hM x hx (he ▸ hx) y hy (he ▸ hy) hxy
    rw [card_image_of_injOn inj, Fintype.card_coe, Nat.cast_pow]
    exact big

def good (B : Finset ℝ²) (G : Finset PlaneLine) :=
  ((univ : Finset (Fin 3 → B)).image fun t i => (t i).val).filter fun t =>
    ¬ Collinear ℝ (Set.range t) ∧ ∀ i j, i ≠ j → line[ℝ, t i, t j] ∈ G

-- Every collinear clique exhausts the three points of its first side.
lemma countCliques (valid : ∀ L ∈ G, L ∈ linesWithPointsFor 3 (B : Set ℝ²)) :
    ((graph B G).cliqueFinset 3).card ≤ (good B G).card + G.card := by
  let forget := fun t : Fin 3 → ℝ² =>
    B.attach.filter fun x => x.val = t 0 ∨ x.val = t 1 ∨ x.val = t 2
  have cover : (graph B G).cliqueFinset 3 ⊆
      (good B G).image forget ∪ G.image (tri B) := by
    intro s hs
    have hsize := (mem_cliqueFinset_iff.mp hs).2
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hs)
    let t : Fin 3 → ℝ² := ![a.val, b.val, c.val]
    apply mem_union.mpr
    by_cases h : Collinear ℝ (Set.range t)
    · right
      have hc : c.val ∈ line[ℝ, a.val, b.val] :=
        h.mem_affineSpan_of_mem_of_ne ⟨0, rfl⟩ ⟨1, rfl⟩ ⟨2, rfl⟩ hab.1
      refine mem_image.mpr ⟨_, hab.2, Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
      · intro x hx
        refine mem_filter.mpr ⟨mem_attach _ _, ?_⟩
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact left_mem_affineSpan_pair ..
        · exact right_mem_affineSpan_pair ..
        · exact hc
      · exact (size (valid _ hab.2)).le.trans hsize.ge
    · left
      refine mem_image.mpr ⟨t, mem_filter.mpr ⟨?_, h, ?_⟩, ?_⟩
      · refine mem_image.mpr ⟨![a, b, c], mem_univ _, ?_⟩
        funext i
        fin_cases i <;> rfl
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact False.elim (hij rfl)
        · exact hab.2
        · exact hac.2
        · exact hab.symm.2
        · exact False.elim (hij rfl)
        · exact hbc.2
        · exact hac.symm.2
        · exact hbc.symm.2
        · exact False.elim (hij rfl)
      · ext x
        simp [forget, t]
  exact (card_le_card cover).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le card_image_le))

end

end ThreePointLines

open ThreePointLines

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R2_H2_R1.H1 := by
  intro ε hε
  let d := triangleRemovalBound ε
  have hd : 0 < d := triangleRemovalBound_pos hε
  obtain ⟨M, hM⟩ := exists_nat_gt (2 / (d * ε ^ 3))
  refine ⟨d * ε ^ 3 / 2, by positivity, M, ?_⟩
  intro n B G hn hB valid big
  refine ⟨good B G, ?_, ?_⟩
  · have hBn : (B.card : ℝ) ≤ n := by exact_mod_cast hB
    have hGB : (G.card : ℝ) ≤ (B.card : ℝ) ^ 2 := by exact_mod_cast lineBound valid
    have hn' := hM.trans_le (Nat.cast_le.mpr hn)
    have hnpos : 0 < (n : ℝ) := lt_trans (by positivity) hn'
    have sqle := pow_le_pow_left₀ (Nat.cast_nonneg B.card) hBn 2
    have low := (far valid ((mul_le_mul_of_nonneg_left sqle hε.le).trans big)).le_card_cliqueFinset
    rw [Fintype.card_coe] at low
    have linear : ε * n ≤ (B.card : ℝ) := by
      apply le_of_mul_le_mul_right _ hnpos
      rw [mul_assoc, ← sq]
      exact (big.trans hGB).trans (by rw [sq]; gcongr)
    have cubic : d * ε ^ 3 * (n : ℝ) ^ 3 ≤ ((graph B G).cliqueFinset 3).card := by
      rw [mul_assoc, ← mul_pow]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) linear 3) hd.le).trans low
    have high : (((graph B G).cliqueFinset 3).card : ℝ) ≤
        (good B G).card + (G.card : ℝ) := by exact_mod_cast countCliques valid
    have bound := mul_le_mul_of_nonneg_right ((div_le_iff₀ (by positivity)).mp hn'.le)
      (sq_nonneg (n : ℝ))
    linarith only [cubic, high, hGB.trans sqle, bound]
  · intro t ht
    obtain ⟨ht', h⟩ := mem_filter.mp ht
    obtain ⟨u, _, rfl⟩ := mem_image.mp ht'
    exact ⟨fun i => (u i).property, h⟩
