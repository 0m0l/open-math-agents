import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3
import Mathlib

/-! # Sixteen distinct seeds on a four-point line

Each point is given by the intersection of two secants of a small seed set B.
A fixed seed can occur in the markings of at most 2 |B| points, since each of
its secants has at most two points of U. Consequently at most 8 |B| |U| rich
lines reuse a seed between different points. For |B|² ≤ C |U| this is lower
order. On every remaining line all sixteen marked seeds are distinct. The two
residual estimates concern lines with two internal segment crossings, or with
two intersections exterior to at least one of their marked segments.

The target is the small-seed incidence obstruction in @mattdorman's reduction.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3_H2_R1
open EuclideanGeometry Finset
open scoped Classical

private theorem line_of_pair {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²} {p q : ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) (hp : p ∈ L) (hq : q ∈ L)
    (hne : p ≠ q) : line[ℝ,p,q] = L := by
  obtain ⟨⟨x,_,y,_,_,rfl⟩,_⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private theorem four_points {U : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (U.filter (fun p => p ∈ L)).card = 4 := by
  classical
  have eq : ((U.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (U : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [← Set.ncard_coe_finset,eq]
  exact hL.2

private theorem seed_fiber {U B : Finset ℝ²} (a b c d : ℝ² → ℝ²)
    (h : ∀ p ∈ U, ({a p,b p,c p,d p} : Finset ℝ²) ⊆ B ∧
      a p ≠ b p ∧ c p ≠ d p ∧ p ∈ line[ℝ,a p,b p] ∧ p ∈ line[ℝ,c p,d p])
    (hsec : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → (U.filter (fun p => p ∈ line[ℝ,x,y])).card ≤ 2)
    (x : ℝ²) (hx : x ∈ B) :
    (U.filter (fun p => x ∈ ({a p,b p,c p,d p} : Finset ℝ²))).card ≤ 2*B.card := by
  classical
  let R := fun y : ℝ² => U.filter (fun p => p ∈ line[ℝ,x,y])
  have cover : U.filter (fun p => x ∈ ({a p,b p,c p,d p} : Finset ℝ²)) ⊆ (B.erase x).biUnion R := by
    intro p hf
    obtain ⟨hp,hx'⟩ := mem_filter.mp hf
    obtain ⟨hs,hab,hcd,h₁,h₂⟩ := h p hp
    simp only [mem_insert,mem_singleton] at hx'
    rcases hx' with rfl | rfl | rfl | rfl
    · exact mem_biUnion.mpr ⟨b p,mem_erase.mpr ⟨hab.symm,hs (by simp)⟩,mem_filter.mpr ⟨hp,h₁⟩⟩
    · exact mem_biUnion.mpr ⟨a p,mem_erase.mpr ⟨hab,hs (by simp)⟩,
        mem_filter.mpr ⟨hp,by simpa only [Set.pair_comm (b p) (a p)] using h₁⟩⟩
    · exact mem_biUnion.mpr ⟨d p,mem_erase.mpr ⟨hcd.symm,hs (by simp)⟩,mem_filter.mpr ⟨hp,h₂⟩⟩
    · exact mem_biUnion.mpr ⟨c p,mem_erase.mpr ⟨hcd,hs (by simp)⟩,
        mem_filter.mpr ⟨hp,by simpa only [Set.pair_comm (d p) (c p)] using h₂⟩⟩
  calc
    _ ≤ ∑ y ∈ B.erase x, (R y).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _y ∈ B.erase x, 2 := sum_le_sum fun y hy =>
        hsec x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm
    _ ≤ 2*B.card := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right 2 (card_le_card (erase_subset x B))

private theorem repeated_seed_lines {U B : Finset ℝ²} (A : Finset (AffineSubspace ℝ ℝ²))
    (tag : ℝ² → Finset ℝ²) (hsize : ∀ p ∈ U, (tag p).card ≤ 4 ∧ tag p ⊆ B)
    (hseed : ∀ x ∈ B, (U.filter (fun p => x ∈ tag p)).card ≤ 2*B.card)
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (U : Set ℝ²)) :
    (A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      ¬ Disjoint (tag p) (tag q))).card ≤ 8*B.card*U.card := by
  classical
  let W := fun p => (tag p).biUnion fun x => U.filter (fun q => x ∈ tag q)
  have bound : ∀ p ∈ U, (W p).card ≤ 8*B.card := by
    intro p hp
    calc
      _ ≤ ∑ x ∈ tag p, (U.filter (fun q => x ∈ tag q)).card := card_biUnion_le
      _ ≤ ∑ _x ∈ tag p, 2*B.card := sum_le_sum fun x hx => hseed x ((hsize p hp).2 hx)
      _ ≤ 8*B.card := by
        simp only [sum_const, nsmul_eq_mul]
        calc
          _ ≤ 4*(2*B.card) := Nat.mul_le_mul_right _ (hsize p hp).1
          _ = _ := by ring
  let D := fun p => (W p).image (fun q => line[ℝ,p,q])
  have cover : (A.filter (fun L => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      ¬ Disjoint (tag p) (tag q))) ⊆ U.biUnion D := by
    intro L hL
    obtain ⟨hL,p,hp,q,hq,hpL,hqL,hne,hnd⟩ := mem_filter.mp hL
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp hnd
    exact mem_biUnion.mpr ⟨p,hp,mem_image.mpr
      ⟨q,mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨hq,hx'⟩⟩,line_of_pair (hA L hL) hpL hqL hne⟩⟩
  calc
    _ ≤ ∑ p ∈ U, (D p).card := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ _p ∈ U, 8*B.card := sum_le_sum fun p hp => card_image_le.trans (bound p hp)
    _ = _ := by simp [Nat.mul_comm]

/-- Sparsity for sixteen distinct seeds with at least two internal crossings. -/
def H1 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ U B : Finset ℝ²,
    N ≤ U.card → Disjoint U B → NonCollinearFor 5 ((U ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card^2 ≤ C*U.card →
    ∀ a b c d : ℝ² → ℝ²,
    let tag := fun p => ({a p,b p,c p,d p} : Finset ℝ²)
    let inside := fun p => p ∈ segment ℝ (a p) (b p) ∧ p ∈ segment ℝ (c p) (d p)
    (∀ p ∈ U, (tag p).card = 4 ∧ tag p ⊆ B ∧
      a p ≠ b p ∧ c p ≠ d p ∧ line[ℝ,a p,b p] ≠ line[ℝ,c p,d p] ∧
      p ∈ line[ℝ,a p,b p] ∧ p ∈ line[ℝ,c p,d p]) →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      (∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → Disjoint (tag p) (tag q)) ∧
      2 ≤ ((U.filter (fun p => p ∈ L)).filter (fun p => inside p)).card) →
    8*s*F.card ≤ U.card^2

/-- Sparsity for sixteen distinct seeds with at least two exterior intersections. -/
def H2 : Prop :=
  ∀ s C : ℕ, 0 < s → ∃ N : ℕ, ∀ U B : Finset ℝ²,
    N ≤ U.card → Disjoint U B → NonCollinearFor 5 ((U ∪ B : Finset ℝ²) : Set ℝ²) →
    B.card^2 ≤ C*U.card →
    ∀ a b c d : ℝ² → ℝ²,
    let tag := fun p => ({a p,b p,c p,d p} : Finset ℝ²)
    let inside := fun p => p ∈ segment ℝ (a p) (b p) ∧ p ∈ segment ℝ (c p) (d p)
    (∀ p ∈ U, (tag p).card = 4 ∧ tag p ⊆ B ∧
      a p ≠ b p ∧ c p ≠ d p ∧ line[ℝ,a p,b p] ≠ line[ℝ,c p,d p] ∧
      p ∈ line[ℝ,a p,b p] ∧ p ∈ line[ℝ,c p,d p]) →
    ∀ F : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ F, L ∈ linesWithPointsFor 4 (U : Set ℝ²) ∧
      (∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → Disjoint (tag p) (tag q)) ∧
      2 ≤ ((U.filter (fun p => p ∈ L)).filter (fun p => ¬ inside p)).card) →
    8*s*F.card ≤ U.card^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3.H2 := by
  classical
  intro hI hE s C hs
  obtain ⟨N₁,Hin⟩ := hI s C hs
  obtain ⟨N₂,Hout⟩ := hE s C hs
  refine ⟨max (max N₁ N₂) ((64*s)^2*C+1),?_⟩
  intro U B U' A hN hdis hfive hsmall _ _ hrich hmany _ _ hsec _ hgen
  have hmark : ∀ p : ℝ², ∃ a b c d : ℝ², p ∈ U →
      ({a,b,c,d} : Finset ℝ²).card = 4 ∧ ({a,b,c,d} : Finset ℝ²) ⊆ B ∧
      a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d] := by
    intro p
    by_cases hp : p ∈ U
    · obtain ⟨a,ha,b,hb,c,hc,d,hd,hab,hac,had,hbc,hbd,hcd,hline,h₁,h₂⟩ := hgen p hp
      refine ⟨a,b,c,d,fun _ => ⟨?_,?_,hab,hcd,hline,h₁,h₂⟩⟩
      · simp [hab,hac,had,hbc,hbd,hcd]
      · simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha ⟨hb,hc,hd⟩
    · exact ⟨0,0,0,0,fun h => (hp h).elim⟩
  choose a b c d H using hmark
  let tag := fun p => ({a p,b p,c p,d p} : Finset ℝ²)
  let inside := fun p => p ∈ segment ℝ (a p) (b p) ∧ p ∈ segment ℝ (c p) (d p)
  let rep := fun L : AffineSubspace ℝ ℝ² => ∃ p ∈ U, ∃ q ∈ U, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
    ¬ Disjoint (tag p) (tag q)
  let bad := A.filter rep
  let good := A.filter (fun L => ¬ rep L)
  let two := fun L : AffineSubspace ℝ ℝ² => 2 ≤ ((U.filter (fun p => p ∈ L)).filter inside).card
  let I := good.filter two
  let O := good.filter (fun L => ¬ two L)
  have hbad : bad.card ≤ 8*B.card*U.card := by
    apply repeated_seed_lines A tag
    · intro p hp
      exact ⟨(H p hp).1.le,(H p hp).2.1⟩
    · apply seed_fiber a b c d _ hsec
      intro p hp
      obtain ⟨_,hB,hab,hcd,_,h₁,h₂⟩ := H p hp
      exact ⟨hB,hab,hcd,h₁,h₂⟩
    · exact hrich
  have separate {L : AffineSubspace ℝ ℝ²} (hL : L ∈ good) :
      ∀ p ∈ U, ∀ q ∈ U, p ∈ L → q ∈ L → p ≠ q → Disjoint (tag p) (tag q) := by
    intro p hp q hq h₁ h₂ hne
    by_contra hn
    exact (mem_filter.mp hL).2 ⟨p,hp,q,hq,h₁,h₂,hne,hn⟩
  have inCount := Hin U B (by omega) hdis hfive hsmall a b c d H I (by
    intro L hL
    obtain ⟨hg,ht⟩ := mem_filter.mp hL
    exact ⟨hrich L (mem_filter.mp hg).1,separate hg,ht⟩)
  have outCount := Hout U B (by omega) hdis hfive hsmall a b c d H O (by
    intro L hL
    obtain ⟨hg,ht⟩ := mem_filter.mp hL
    have hl := hrich L (mem_filter.mp hg).1
    refine ⟨hl,separate hg,?_⟩
    have hparts := card_filter_add_card_filter_not (s := U.filter (fun p => p ∈ L)) inside
    have h4 := four_points hl
    change ¬ 2 ≤ ((U.filter (fun p => p ∈ L)).filter inside).card at ht
    change 2 ≤ ((U.filter (fun p => p ∈ L)).filter fun p => ¬ inside p).card
    omega)
  have hcut : (64*s)^2*C < U.card := by omega
  have hB : 64*s*B.card ≤ U.card := by
    apply (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : 2 ≠ 0)).mp
    calc
      (64*s*B.card)^2 = (64*s)^2*B.card^2 := by ring
      _ ≤ (64*s)^2*(C*U.card) := Nat.mul_le_mul_left _ hsmall
      _ = ((64*s)^2*C)*U.card := by ring
      _ ≤ U.card^2 := by simpa [sq] using Nat.mul_le_mul_right U.card hcut.le
  have badCount : 8*s*bad.card ≤ U.card^2 := calc
    _ ≤ 8*s*(8*B.card*U.card) := Nat.mul_le_mul_left _ hbad
    _ = (64*s*B.card)*U.card := by ring
    _ ≤ U.card^2 := by simpa [sq] using Nat.mul_le_mul_right U.card hB
  have hsum : bad.card + good.card = A.card := card_filter_add_card_filter_not (s := A) rep
  have hsum' : I.card + O.card = good.card := card_filter_add_card_filter_not (s := good) two
  have total : 8*s*A.card ≤ 3*U.card^2 := calc
    _ = 8*s*bad.card + 8*s*I.card + 8*s*O.card := by rw [←hsum,←hsum']; ring
    _ ≤ U.card^2 + U.card^2 + U.card^2 := Nat.add_le_add (Nat.add_le_add badCount inCount) outCount
    _ = _ := by ring
  have u0 : 0 < U.card := by omega
  nlinarith [Nat.zero_le (U.card-1), Nat.mul_pos u0 u0]

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R4_H2_R3_H2_R1
