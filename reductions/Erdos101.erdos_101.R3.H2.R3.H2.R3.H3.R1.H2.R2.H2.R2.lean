import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2

/-! From a rooted triangle moment to a low-degree site in a transversal configuration.

Averaging first keeps a fixed fraction of the four-point lines while separating the anchors.
Repeated deletion of a low-degree vertex bounds those lines globally. Each triangle at a fixed
root is then encoded by its opposite side and the two endpoints on that line. -/

-- Reduction Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R2 of step Erdos101.erdos_101.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2
-- Credit: @connoranderson

namespace OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R2

open EuclideanGeometry Finset
open scoped Classical

/-- A four-color selection lemma for disjoint witness sets. Each endpoint and its four
anchors must receive the same color. The four endpoints on a retained line have different
colors. No geometric information about the incidences is required. -/
def H1 : Prop :=
  ∀ (F : Finset (AffineSubspace ℝ ℝ²)) (S : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (A : ℝ² → Finset ℝ²),
    (∀ L ∈ F, (S L).card = 4) →
    (∀ L ∈ F, ∀ p ∈ S L, p ∈ A p ∧ (A p).card ≤ 5) →
    (∀ L ∈ F, ∀ p ∈ S L, ∀ q ∈ S L, p ≠ q → Disjoint (A p) (A q)) →
    ∃ (g : ℝ² → Fin 4) (G : Finset (AffineSubspace ℝ ℝ²)), G ⊆ F ∧
      F.card ≤ 4 ^ 20 * G.card ∧
      ∀ L ∈ G, ∀ i : Fin 4, ∃ p ∈ S L, g p = i ∧ ∀ a ∈ A p, g a = i

/-- The geometric core. There are four disjoint classes of anchor points. Each site in
U lies at an intersection of two chords from its own class. Among lines meeting all four
classes of sites, there is a site of small degree. -/
def H2 : Prop :=
  ∀ k C : ℕ, 0 < k → ∃ N : ℕ,
    ∀ T B U : Finset ℝ², N ≤ T.card → NonCollinearFor 5 (T : Set ℝ²) →
      B ⊆ T → B.card ^ 2 ≤ C * T.card → U ⊆ T \ B → U.Nonempty →
      ∀ g : ℝ² → Fin 4,
        (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
          g a = g p ∧ g b = g p ∧ g c = g p ∧ g d = g p ∧
          a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
        ∀ F : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
          (∀ L ∈ F, ∀ i : Fin 4, ∃ p ∈ U, p ∈ L ∧ g p = i) →
          ∃ p ∈ U, k * (F.filter (fun L => p ∈ L)).card ≤ T.card

theorem peel (k n : ℕ) (g : ℝ² → Fin 4)
    (V : Finset ℝ²) (G : Finset (AffineSubspace ℝ ℝ²))
    (low : ∀ U ⊆ V, U.Nonempty → ∀ F ⊆ G,
      (∀ L ∈ F, ∀ i : Fin 4, ∃ p ∈ U, p ∈ L ∧ g p = i) →
      ∃ p ∈ U, k * (F.filter (fun L => p ∈ L)).card ≤ n)
    (transv : ∀ L ∈ G, ∀ i : Fin 4, ∃ p ∈ V, p ∈ L ∧ g p = i) :
    k * G.card ≤ V.card * n := by
  suffices aux : ∀ U ⊆ V, ∀ F ⊆ G, (∀ L ∈ F, ∀ i : Fin 4, ∃ p ∈ U, p ∈ L ∧ g p = i) →
      k * F.card ≤ U.card * n from aux V (by rfl) G (by rfl) transv
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hu F hf ht
    by_cases he : U.Nonempty
    · obtain ⟨p,hp,hb⟩ := low U hu he F hf ht
      have hr := ih (U.erase p) (erase_ssubset hp) ((erase_subset _ _).trans hu)
        (F.filter (fun L => p ∉ L)) ((filter_subset _ _).trans hf) (by
          intro L hl i
          obtain ⟨hf',hn⟩ := mem_filter.mp hl
          obtain ⟨q,hq,hqL,hg⟩ := ht L hf' i
          exact ⟨q, mem_erase.mpr ⟨fun h => hn (h ▸ hqL), hq⟩, hqL,hg⟩)
      have hm := Nat.add_le_add hb hr
      rw [← Nat.mul_add, card_filter_add_card_filter_not, Nat.add_comm n, ← Nat.succ_mul, Nat.succ_eq_add_one,
        card_erase_add_one hp] at hm
      exact hm
    · have hf0 : F = ∅ := eq_empty_iff_forall_notMem.mpr fun L hl => by
        obtain ⟨x,hx,_⟩ := ht L hl 0
        exact he ⟨x,hx⟩
      simp [hf0]

theorem opposite (D : Finset (Finset ℝ²))
    (F : Finset (AffineSubspace ℝ ℝ²)) (S : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hc : ∀ L ∈ F, (S L).card = 4) (hd : ∀ s ∈ D, s.card = 3)
    (hs : ∀ s ∈ D, ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ L ∈ F, x ∈ S L ∧ y ∈ S L)
    (v : ℝ²) : (D.filter fun s => v ∈ s).card ≤ 16 * F.card := by
  let Q := fun L => ((S L ×ˢ S L).image fun e => ({v,e.1,e.2} : Finset ℝ²))
  have hsub : (D.filter fun s => v ∈ s) ⊆ F.biUnion Q := by
    intro s h
    obtain ⟨hD,hv⟩ := mem_filter.mp h
    have htwo : (s.erase v).card = 2 := by rw [card_erase_of_mem hv, hd s hD]
    obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp htwo
    have hx : x ∈ s := mem_of_mem_erase (a := v) (by rw [he]; simp)
    have hy : y ∈ s := mem_of_mem_erase (a := v) (by rw [he]; simp)
    obtain ⟨L,hL,hxL,hyL⟩ := hs s hD x hx y hy hxy
    refine mem_biUnion.mpr ⟨L,hL,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hxL,hyL⟩,?_⟩⟩
    change insert v {x,y} = s
    rw [← he, insert_erase hv]
  calc
    _ ≤ (F.biUnion Q).card := card_le_card hsub
    _ ≤ ∑ L ∈ F, (Q L).card := card_biUnion_le
    _ ≤ ∑ _L ∈ F, 16 := by
      refine sum_le_sum fun L hL => card_image_le.trans ?_
      rw [card_product, hc L hL]
    _ = _ := by simp [mul_comm]

theorem separate (h₁ : H1) (T B : Finset ℝ²) (W : ℝ² → Finset ℝ²)
    (hw : ∀ p ∈ T \ B, (W p).card = 4 ∧ W p ⊆ B)
    (F : Finset (AffineSubspace ℝ ℝ²)) (S : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hc : ∀ L ∈ F, (S L).card = 4) (hu : ∀ L ∈ F, S L ⊆ T \ B)
    (hi : ∀ L ∈ F, ∀ p ∈ S L, p ∈ L)
    (hd : ∀ L ∈ F, ∀ p ∈ S L, ∀ q ∈ S L, p ≠ q → Disjoint (W p) (W q)) :
    ∃ (g : ℝ² → Fin 4) (G : Finset (AffineSubspace ℝ ℝ²)) (V : Finset ℝ²),
      G ⊆ F ∧ F.card ≤ 4 ^ 20 * G.card ∧ V ⊆ T \ B ∧
      (∀ p ∈ V, ∀ a ∈ W p, g a = g p) ∧
      ∀ L ∈ G, ∀ i : Fin 4, ∃ p ∈ V, p ∈ L ∧ g p = i := by
  let A := fun p => insert p (W p)
  have ha : ∀ L ∈ F, ∀ p ∈ S L, p ∈ A p ∧ (A p).card ≤ 5 := by
    intro L hl p hp
    have h := hw p (hu L hl hp)
    refine ⟨mem_insert_self _ _, (card_insert_le _ _).trans ?_⟩
    rw [h.1]
  have hdis : ∀ L ∈ F, ∀ p ∈ S L, ∀ q ∈ S L, p ≠ q → Disjoint (A p) (A q) := by
    intro L hl p hp q hq hpq
    have h1 := hu L hl hp
    have h2 := hu L hl hq
    refine disjoint_left.mpr fun a hab hac => ?_
    rcases mem_insert.mp hab with rfl | ha'
    · rcases mem_insert.mp hac with he | hx
      · exact hpq he
      · exact (mem_sdiff.mp h1).2 ((hw q h2).2 hx)
    · rcases mem_insert.mp hac with rfl | hx
      · exact (mem_sdiff.mp h2).2 ((hw p h1).2 ha')
      · exact disjoint_left.mp (hd L hl p hp q hq hpq) ha' hx
  obtain ⟨g,G,hg,hc',ht⟩ := h₁ F S A hc ha hdis
  refine ⟨g,G,(T \ B).filter (fun p => ∀ a ∈ W p, g a = g p),hg,hc',
    filter_subset _ _,fun _ h => (mem_filter.mp h).2,?_⟩
  intro L hl i
  obtain ⟨p,hp,hpi,hpa⟩ := ht L hl i
  exact ⟨p,mem_filter.mpr ⟨hu L (hg hl) hp,fun a h =>
    (hpa a (mem_insert_of_mem h)).trans hpi.symm⟩, hi L (hg hl) p hp, hpi⟩

theorem finish (T B : Finset ℝ²) (hn : 0 < T.card) (c : ℕ)
    (D : Finset (Finset ℝ²)) (f g : ℕ) (h : f ≤ 4 ^ 20 * g)
    (hg : 16 * c * 4 ^ 20 * g ≤ T.card * T.card)
    (hd : ∀ v, (D.filter fun s => v ∈ s).card ≤ 16 * f) :
    c ^ 2 * ∑ v ∈ T \ B, (D.filter fun s => v ∈ s).card ^ 2 < 9 * T.card ^ 5 := by
  have hb (v) : c * (D.filter fun s => v ∈ s).card ≤ T.card ^ 2 := by
    calc
      _ ≤ c * (16 * (4 ^ 20 * g)) := Nat.mul_le_mul_left _ ((hd v).trans (Nat.mul_le_mul_left _ h))
      _ = 16 * c * 4 ^ 20 * g := by ring
      _ ≤ _ := by rw [sq]; exact hg
  rw [mul_sum]
  calc
    _ ≤ ∑ _v ∈ T \ B, (T.card ^ 2) ^ 2 := by
      refine sum_le_sum fun v _ => ?_
      rw [← mul_pow]
      exact Nat.pow_le_pow_left (hb v) 2
    _ = (T \ B).card * (T.card ^ 2) ^ 2 := by simp
    _ ≤ T.card * (T.card ^ 2) ^ 2 := Nat.mul_le_mul_right _ (card_le_card sdiff_subset)
    _ = T.card ^ 5 := by ring
    _ < _ := by have := Nat.pow_pos (n := 5) hn; omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2.H2 := by
  intro h₁ h₂ c C hc
  let k := 16 * c * 4 ^ 20
  obtain ⟨N,hN⟩ := h₂ k C (by unfold k; positivity)
  refine ⟨0,N+1,?_⟩
  intro T B hn h5 _ hb hC _ W hw _ Δ
  let S := fun L : AffineSubspace ℝ ℝ² => T.filter (· ∈ L)
  let F := ((T ×ˢ T).image (fun e => line[ℝ,e.1,e.2])).filter fun L =>
    L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧ (∀ a ∈ B, a ∉ L) ∧
      ∀ p ∈ T \ B, ∀ q ∈ T \ B, p ≠ q → p ∈ L → q ∈ L → Disjoint (W p) (W q)
  have hmem : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²) :=
    fun _ h => (mem_filter.mp h).2.1
  have hcard : ∀ L ∈ F, (S L).card = 4 := by
    intro L hl
    have he : (S L : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
      ext
      simp [S, and_comm]
    rw [← Set.ncard_coe_finset, he]
    exact (hmem L hl).2
  have hu : ∀ L ∈ F, S L ⊆ T \ B := by
    intro L hl p hp
    obtain ⟨ht,hi⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨ht,fun h => (mem_filter.mp hl).2.2.1 p h hi⟩
  have hi : ∀ L ∈ F, ∀ p ∈ S L, p ∈ L := fun _ _ _ hp => (mem_filter.mp hp).2
  have hw' : ∀ p ∈ T \ B, (W p).card = 4 ∧ W p ⊆ B := by
    intro p hp
    obtain ⟨h,a,ha,b,hh,c',hc',d,hd,he,_⟩ := hw p hp
    refine ⟨h, ?_⟩
    rw [he]
    exact insert_subset ha (insert_subset hh (insert_subset hc' (singleton_subset_iff.mpr hd)))
  obtain ⟨g,G,V,hg,hsize,hV,hmono,htr⟩ :=
    separate h₁ T B W hw' F S hcard hu hi (fun L hl p hp q hq hne =>
      (mem_filter.mp hl).2.2.2 p (hu L hl hp) q (hu L hl hq) hne
        (hi L hl p hp) (hi L hl q hq))
  have hdeg : k * G.card ≤ V.card * T.card := by
    refine peel k T.card g V G ?_ htr
    intro U hU he J hJ hj
    refine hN T B U (by omega) h5 hb hC (hU.trans hV) he g ?_ J
      (fun L h => hmem L (hg (hJ h))) hj
    intro p hp
    obtain ⟨_,a,ha,b,hh,c',hc',d,hd,heq,hrest⟩ := hw p (hV (hU hp))
    have hm := hmono p (hU hp)
    rw [heq] at hm
    exact ⟨a,ha,b,hh,c',hc',d,hd,hm a (by simp),hm b (by simp),
      hm c' (by simp),hm d (by simp),hrest⟩
  have hv : V.card ≤ T.card := card_le_card (hV.trans sdiff_subset)
  refine finish T B (by omega) c Δ F.card G.card hsize
    (hdeg.trans (Nat.mul_le_mul_right _ hv)) (opposite Δ F S hcard ?_ ?_)
  · intro s hs
    exact (mem_powersetCard.mp (mem_filter.mp hs).1).2
  · intro s hs x hx y hy hxy
    obtain ⟨hsub,_,hprop⟩ := mem_filter.mp hs
    have ht : s ⊆ T := (mem_powersetCard.mp hsub).1.trans sdiff_subset
    exact ⟨line[ℝ,x,y],mem_filter.mpr ⟨mem_image.mpr
      ⟨(x,y),mem_product.mpr ⟨ht hx,ht hy⟩,rfl⟩,hprop x hx y hy hxy⟩,
      mem_filter.mpr ⟨ht hx,left_mem_affineSpan_pair _ _ _⟩,
      mem_filter.mpr ⟨ht hy,right_mem_affineSpan_pair _ _ _⟩⟩

end OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R2
