import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1
import Mathlib

-- Step Erdos151.erdos_151.R2.H2.R1.H2.R1.H2.R1.H1: cubic Levi graph via neighbour-set equivalences, equal part sizes by double counting,
-- connectivity by gluing the colourings of the reachable and unreachable line classes.

open Finset SimpleGraph

namespace OMA.P_E151H1

section
variable {α : Type} [DecidableEq α] (lines : Finset (Finset α))
  (G : SimpleGraph (↥(lines.biUnion id) ⊕ ↥lines))
  (hpl : ∀ p l, G.Adj (Sum.inl p) (Sum.inr l) ↔ p.val ∈ l.val)
  (hpp : ∀ p q, ¬ G.Adj (Sum.inl p) (Sum.inl q))
  (hll : ∀ l m, ¬ G.Adj (Sum.inr l) (Sum.inr m))
include hpl hpp hll

theorem nbr_point (p : ↥(lines.biUnion id)) :
    G.neighborSet (Sum.inl p) = Sum.inr '' {l : ↥lines | p.val ∈ l.val} := by
  ext w
  rw [mem_neighborSet]
  cases w with
  | inl q =>
    constructor
    · intro h
      exact absurd h (hpp p q)
    · rintro ⟨l, -, hl⟩
      cases hl
  | inr l =>
    rw [hpl]
    constructor
    · intro h
      exact ⟨l, h, rfl⟩
    · rintro ⟨l', hl', he⟩
      cases he
      exact hl'

theorem nbr_line (l : ↥lines) :
    G.neighborSet (Sum.inr l) = Sum.inl '' {p : ↥(lines.biUnion id) | p.val ∈ l.val} := by
  ext w
  rw [mem_neighborSet]
  cases w with
  | inl q =>
    rw [G.adj_comm, hpl]
    constructor
    · intro h
      exact ⟨q, h, rfl⟩
    · rintro ⟨q', hq', he⟩
      cases he
      exact hq'
  | inr m =>
    constructor
    · intro h
      exact absurd h (hll l m)
    · rintro ⟨q, -, hq⟩
      cases hq

theorem cubic (hdeg : ∀ x ∈ lines.biUnion id, (lines.filter fun l => x ∈ l).card = 3)
    (h3 : ∀ l ∈ lines, l.card = 3) (x : ↥(lines.biUnion id) ⊕ ↥lines) :
    Nat.card (G.neighborSet x) = 3 := by
  cases x with
  | inl p =>
    rw [nbr_point lines G hpl hpp hll p, ← Nat.card_congr (Equiv.Set.image Sum.inr _ Sum.inr_injective)]
    have e : {l : ↥lines // p.val ∈ l.val} ≃ ↥(lines.filter fun l => p.val ∈ l) :=
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun l => l ∈ lines) (fun l => p.val ∈ l)).trans
        (Equiv.subtypeEquivRight fun l => by rw [mem_filter])
    have h1 : Nat.card ↥{l : ↥lines | p.val ∈ l.val} = Nat.card {l : ↥lines // p.val ∈ l.val} :=
      rfl
    rw [h1, Nat.card_congr e, Nat.card_eq_finsetCard]
    exact hdeg p.val p.2
  | inr l =>
    rw [nbr_line lines G hpl hpp hll l, ← Nat.card_congr (Equiv.Set.image Sum.inl _ Sum.inl_injective)]
    have e : {p : ↥(lines.biUnion id) // p.val ∈ l.val} ≃ ↥l.val :=
      (Equiv.subtypeSubtypeEquivSubtypeInter (fun x => x ∈ lines.biUnion id)
        (fun x => x ∈ l.val)).trans
        (Equiv.subtypeEquivRight fun x =>
          ⟨fun h => h.2, fun h => ⟨mem_biUnion.mpr ⟨l.val, l.2, h⟩, h⟩⟩)
    have h1 : Nat.card ↥{p : ↥(lines.biUnion id) | p.val ∈ l.val} =
        Nat.card {p : ↥(lines.biUnion id) // p.val ∈ l.val} := rfl
    rw [h1, Nat.card_congr e, Nat.card_eq_finsetCard]
    exact h3 l.val l.2

theorem conn
    (hno : ¬ ∃ c : α → Bool, ∀ l ∈ lines, (∃ x ∈ l, c x = true) ∧ (∃ x ∈ l, c x = false))
    (hmin : ∀ sub ⊂ lines, ∃ c : α → Bool, ∀ l ∈ sub,
      (∃ x ∈ l, c x = true) ∧ (∃ x ∈ l, c x = false)) :
    G.Connected := by
  classical
  have hne : lines.Nonempty := by
    rw [nonempty_iff_ne_empty]
    rintro rfl
    exact hno ⟨fun _ => true, fun l hl => absurd hl (Finset.notMem_empty l)⟩
  obtain ⟨l0, hl0⟩ := hne
  have : Nonempty (↥(lines.biUnion id) ⊕ ↥lines) := ⟨Sum.inr ⟨l0, hl0⟩⟩
  have adjpl : ∀ (x : ↥(lines.biUnion id)) (l : ↥lines), x.val ∈ l.val →
      G.Adj (Sum.inr l) (Sum.inl x) := fun x l h => ((hpl x l).mpr h).symm
  have hline : ∀ w : ↥(lines.biUnion id) ⊕ ↥lines, ∃ l : ↥lines, G.Reachable w (Sum.inr l) := by
    intro w
    cases w with
    | inl p =>
      obtain ⟨l, hl, hpl'⟩ := mem_biUnion.mp p.2
      exact ⟨⟨l, hl⟩, ((hpl p ⟨l, hl⟩).mpr hpl').reachable⟩
    | inr l => exact ⟨l, Reachable.refl _⟩
  refine ⟨fun u v => ?_⟩
  by_contra huv
  obtain ⟨l1, hu1⟩ := hline u
  obtain ⟨l2, hv2⟩ := hline v
  have hn2 : ¬ G.Reachable u (Sum.inr l2) := fun h => huv (h.trans hv2.symm)
  set sub1 := lines.filter (fun l => ∃ h : l ∈ lines, G.Reachable u (Sum.inr ⟨l, h⟩)) with hs1
  set sub2 := lines.filter (fun l => ¬ ∃ h : l ∈ lines, G.Reachable u (Sum.inr ⟨l, h⟩))
    with hs2
  have hsub1 : sub1 ⊂ lines := by
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    refine ⟨l2.val, l2.2, fun h => ?_⟩
    obtain ⟨_, h⟩ := (mem_filter.mp h).2
    exact hn2 h
  have hsub2 : sub2 ⊂ lines := by
    rw [Finset.ssubset_iff_of_subset (filter_subset _ _)]
    refine ⟨l1.val, l1.2, fun h => ?_⟩
    exact (mem_filter.mp h).2 ⟨l1.2, hu1⟩
  obtain ⟨c1, hc1⟩ := hmin sub1 hsub1
  obtain ⟨c2, hc2⟩ := hmin sub2 hsub2
  apply hno
  refine ⟨fun x => if ∃ l ∈ sub1, x ∈ l then c1 x else c2 x, fun l hl => ?_⟩
  by_cases h1 : l ∈ sub1
  · have hx : ∀ x ∈ l, (if ∃ l ∈ sub1, x ∈ l then c1 x else c2 x) = c1 x := fun x hx =>
      if_pos ⟨l, h1, hx⟩
    obtain ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩ := hc1 l h1
    exact ⟨⟨a, ha, (hx a ha).trans hca⟩, ⟨b, hb, (hx b hb).trans hcb⟩⟩
  · have h2 : l ∈ sub2 := mem_filter.mpr ⟨hl, fun h => h1 (mem_filter.mpr ⟨hl, h⟩)⟩
    have hx : ∀ x ∈ l, (if ∃ l ∈ sub1, x ∈ l then c1 x else c2 x) = c2 x := by
      intro x hx
      refine if_neg ?_
      rintro ⟨l', hl', hxl'⟩
      obtain ⟨hl'm, hr⟩ := (mem_filter.mp hl').2
      have hxP : x ∈ lines.biUnion id := mem_biUnion.mpr ⟨l, hl, hx⟩
      apply h1
      refine mem_filter.mpr ⟨hl, hl, ?_⟩
      exact hr.trans ((adjpl ⟨x, hxP⟩ ⟨l', hl'm⟩ hxl').reachable.trans
        ((hpl ⟨x, hxP⟩ ⟨l, hl⟩).mpr hx).reachable)
    obtain ⟨⟨a, ha, hca⟩, ⟨b, hb, hcb⟩⟩ := hc2 l h2
    exact ⟨⟨a, ha, (hx a ha).trans hca⟩, ⟨b, hb, (hx b hb).trans hcb⟩⟩

end

theorem count {α : Type} [DecidableEq α] (lines : Finset (Finset α))
    (h3 : ∀ l ∈ lines, l.card = 3)
    (hdeg : ∀ x ∈ lines.biUnion id, (lines.filter fun l => x ∈ l).card = 3) :
    Nonempty (↥lines ≃ ↥(lines.biUnion id)) := by
  have hs := Finset.sum_card_inter (s := lines.biUnion id) (B := lines) hdeg
  have hc : ∀ t ∈ lines, ((lines.biUnion id) ∩ t).card = 3 := by
    intro t ht
    have hsub : t ⊆ lines.biUnion id := subset_biUnion_of_mem id ht
    rw [inter_eq_right.mpr hsub]
    exact h3 t ht
  rw [sum_congr rfl hc, sum_const, smul_eq_mul] at hs
  have hcard : lines.card = (lines.biUnion id).card := by omega
  refine ⟨Fintype.equivOfCardEq ?_⟩
  rw [Fintype.card_coe, Fintype.card_coe]
  exact hcard

end OMA.P_E151H1

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro α _ lines h3 hdeg hno hmin G
  exact ⟨OMA.P_E151H1.conn lines G (fun p l => Iff.rfl) (fun p q h => h) (fun l m h => h) hno hmin,
    OMA.P_E151H1.cubic lines G (fun p l => Iff.rfl) (fun p q h => h) (fun l m h => h) hdeg h3,
    OMA.P_E151H1.count lines h3 hdeg⟩

