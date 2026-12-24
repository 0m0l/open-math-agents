import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1

/-!
# Interior four-lines and mixed-line repair

For anchors G contained in B, recover G and all intersections of two distinct
G-secants. A witness against the universal closure condition must recover all but
fewer than |T|/sqrt(s) ambient points. Every four-line entirely outside the anchors
must have at least two unrecovered points.

First find an anchor set satisfying only these interior-line conditions (H1).
Among these sets minimize the number of mixed defects: four-lines meeting B
that carry three recovered points but are not G-secants. H2 asks for a strict
improvement at a positive defect count. It is restricted to candidates satisfying
the quantitative loss, incidence and deletion bounds proved below. An optimal
candidate therefore has no remaining defects and contradicts the closure assumption.
-/

-- Reduction Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R1.H2.R1.H1.R1 of step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R3.H3.R1.H2.R1.H1
-- Credit: @dotneet
-- Uses note #362188
-- Uses note #424602
namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H1_R1

open Finset EuclideanGeometry
open scoped Classical

namespace AnchorGeometry

-- Four-point pencil lemmata from the accepted #101 proof R1.H2.R2.H2.R1.H2.R2.H2.
theorem four_pts {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    [DecidablePred fun p : ℝ² => p ∈ L]
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

theorem line_thru {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, hab, rfl⟩, _⟩ := hL
  have hcol : Collinear ℝ ({p, q, a, b} : Set ℝ²) :=
    collinear_insert_insert_of_mem_affineSpan_pair hp hq
  rw [hcol.affineSpan_eq_of_ne (by simp) (by simp) hne,
    hcol.affineSpan_eq_of_ne (by simp) (by simp) hab]

theorem pencil {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p : ℝ²}
    [DecidablePred fun L : AffineSubspace ℝ ℝ² => p ∈ L] (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  classical
  let T : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => (S.filter (fun q => q ∈ L)).erase p
  have hT : ∀ L ∈ A.filter (fun L => p ∈ L), (T L).card = 3 := by
    intro L hL
    rw [Finset.mem_filter] at hL
    have hm : p ∈ S.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hL.2⟩
    simp only [T]
    rw [Finset.card_erase_of_mem hm, four_pts (hA L hL.1)]
  have hdisj : ∀ L ∈ A.filter (fun L => p ∈ L), ∀ L' ∈ A.filter (fun L => p ∈ L),
      L ≠ L' → Disjoint (T L) (T L') := by
    intro L hL L' hL' hne
    rw [Finset.mem_filter] at hL hL'
    rw [Finset.disjoint_left]
    intro q hq hq'
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq hq'
    exact hne ((line_thru (hA L hL.1) hL.2 hq.2.2 (Ne.symm hq.1)).symm.trans
      (line_thru (hA L' hL'.1) hL'.2 hq'.2.2 (Ne.symm hq'.1)))
  have hsub : (A.filter (fun L => p ∈ L)).biUnion T ⊆ S.erase p := by
    intro q hq
    rw [Finset.mem_biUnion] at hq
    obtain ⟨L, _, hq⟩ := hq
    simp only [T, Finset.mem_erase, Finset.mem_filter] at hq
    exact Finset.mem_erase.mpr ⟨hq.1, hq.2.1⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hT, Finset.sum_const, smul_eq_mul,
    Finset.card_erase_of_mem hp] at hcard
  omega


end AnchorGeometry
theorem finite_four (U : Finset ℝ²) : (linesWithPointsFor 4 (U : Set ℝ²)).Finite := by
  apply (U.finite_toSet.image2 (fun p q => line[ℝ,p,q]) U.finite_toSet).subset
  rintro L ⟨⟨p,hp,q,hq,_,he⟩,_⟩
  exact ⟨p,hp,q,hq,he⟩


/-- Construct a near-cover with two lost points on every interior four-line. -/
def H1 : Prop := ∀ s : ℕ, 13 ≤ s → ∃ N : ℕ, ∀ T B : Finset ℝ²,
  let U := T \ B
  let gen := fun (G : Finset ℝ²) (p : ℝ²) => ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  let miss := fun G => T.filter fun p => ¬ (p ∈ G ∨ gen G p)
  let lost := fun G => U.filter fun p => ¬ gen G p
  let lines := (finite_four U).toFinset
  let valid := fun G => G ⊆ B ∧ s*(miss G).card^2 < T.card^2 ∧
    ∀ L ∈ lines, 2 ≤ ((lost G).filter (fun p => p ∈ L)).card
  N ≤ T.card → (NonCollinearFor 5 (T : Set ℝ²) ∧ B ⊆ T ∧ B.card ^ 2 ≤ 4 * T.card ∧
  3 * T.card ≤ 2 * (B.card * (B.card - 1)) ∧
  T.card ^ 2 ≤ 2 * s * (linesWithPointsFor 2 (U : Set ℝ²)).ncard ∧
  3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ∧
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2) ∧
  (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) ∧
  4 * B.card < T.card ∧ 3 * T.card ≤ 4 * U.card ∧
  4 ≤ B.card ∧ 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard) →
  ∃ G, valid G

/-- Strictly improve a near-cover with a positive number of mixed defects, retaining interior blocking.
The deleted fraction, a dense pencil through a lost point and an upper bound for mixed defects are given. -/
def H2 : Prop := ∀ s : ℕ, 13 ≤ s → ∃ N : ℕ, ∀ T B G : Finset ℝ²,
  let U := T \ B
  let gen := fun (G : Finset ℝ²) (p : ℝ²) => ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
    a ≠ b ∧ c ≠ d ∧ line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]
  let miss := fun G => T.filter fun p => ¬ (p ∈ G ∨ gen G p)
  let lost := fun G => U.filter fun p => ¬ gen G p
  let lines := (finite_four U).toFinset
  let valid := fun G => G ⊆ B ∧ s*(miss G).card^2 < T.card^2 ∧
    ∀ L ∈ lines, 2 ≤ ((lost G).filter (fun p => p ∈ L)).card
  let defects := fun G => ((finite_four T).toFinset).filter fun L =>
    (∃ b ∈ B, b ∈ L) ∧ 3 ≤ ((T.filter (fun p => p ∈ L)).filter (fun p => p ∉ miss G)).card ∧
    ¬ ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L
  N ≤ T.card → (NonCollinearFor 5 (T : Set ℝ²) ∧ B ⊆ T ∧ B.card ^ 2 ≤ 4 * T.card ∧
  3 * T.card ≤ 2 * (B.card * (B.card - 1)) ∧
  T.card ^ 2 ≤ 2 * s * (linesWithPointsFor 2 (U : Set ℝ²)).ncard ∧
  3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ∧
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2) ∧
  (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) ∧
  4 * B.card < T.card ∧ 3 * T.card ≤ 4 * U.card ∧
  4 ≤ B.card ∧ 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard) →
  valid G → 9*B.card ≤ 16*s*(B \ G).card →
  (∃ p ∈ lost G, 2*lines.card ≤ (lost G).card*(lines.filter (fun L => p ∈ L)).card) →
  (defects G).card ≤ B.card*((T.card-1)/3) → 0 < (defects G).card →
  ∃ G', valid G' ∧ (defects G').card < (defects G).card

section

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 →
    OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1.H1 := by
  classical
  let secantGenerated (G : Finset ℝ²) (p : ℝ²) : Prop :=
    ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G, a ≠ b ∧ c ≠ d ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]

  let Geometry (s : ℕ) (T B : Finset ℝ²) : Prop :=
    let U := T \ B
    NonCollinearFor 5 (T : Set ℝ²) ∧ B ⊆ T ∧ B.card ^ 2 ≤ 4 * T.card ∧
    3 * T.card ≤ 2 * (B.card * (B.card - 1)) ∧
    T.card ^ 2 ≤ 2 * s * (linesWithPointsFor 2 (U : Set ℝ²)).ncard ∧
    3 * T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 4 (U : Set ℝ²)).ncard ∧
    (∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2) ∧
    (∀ p ∈ U, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      line[ℝ,a,b] ≠ line[ℝ,c,d] ∧ p ∈ line[ℝ,a,b] ∧ p ∈ line[ℝ,c,d]) ∧
    4 * B.card < T.card ∧ 3 * T.card ≤ 4 * U.card ∧
    4 ≤ B.card ∧ 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard

  let fourLines (U : Finset ℝ²) := (finite_four U).toFinset

  let missing (T G : Finset ℝ²) :=
    T.filter fun p => ¬ (p ∈ G ∨ secantGenerated G p)

  let lostOutside (U G : Finset ℝ²) :=
    U.filter fun p => ¬ secantGenerated G p


  let Interior (s : ℕ) (T B G : Finset ℝ²) : Prop :=
    G ⊆ B ∧ s * (missing T G).card ^ 2 < T.card ^ 2 ∧
    ∀ L ∈ fourLines (T \ B), 2 ≤ ((lostOutside (T \ B) G).filter (fun p => p ∈ L)).card

  let mixedDefects (T B G : Finset ℝ²) :=
    (fourLines T).filter fun L =>
      (∃ b ∈ B, b ∈ L) ∧ 3 ≤ ((T.filter (fun p => p ∈ L)).filter (fun p => p ∉ missing T G)).card ∧
      ¬ ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L

  have lost_on_deleting_anchors {B U G : Finset ℝ²}
      (gen : ∀ p ∈ U, secantGenerated B p)
      (cap : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (U.filter (fun p => p ∈ line[ℝ,a,b])).card ≤ 2) :
      (U.filter (fun p => ¬secantGenerated G p)).card ≤ 2 * (B \ G).card * (B.card - 1) := by
    classical
    let pencil := fun a : ℝ² => (B.erase a).biUnion fun b => U.filter (fun p => p ∈ line[ℝ,a,b])
    have pencilcard (a) (ha : a ∈ B) : (pencil a).card ≤ 2*(B.card-1) := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _ ∈ B.erase a, 2 := sum_le_sum fun b hb =>
          cap a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm
        _ = _ := by simp [card_erase_of_mem ha, Nat.mul_comm]
    have cover : (U.filter fun p => ¬secantGenerated G p) ⊆ (B \ G).biUnion pencil := by
      intro p h
      obtain ⟨hu, no⟩ := mem_filter.mp h
      obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,neq,pab,pcd⟩ := gen p hu
      have hit (x y : ℝ²) (hx : x ∈ B) (hy : y ∈ B) (xy : x ≠ y)
          (pxy : p ∈ line[ℝ,x,y]) (miss : x ∉ G) : p ∈ (B \ G).biUnion pencil :=
        mem_biUnion.mpr ⟨x, mem_sdiff.mpr ⟨hx,miss⟩, mem_biUnion.mpr
          ⟨y, mem_erase.mpr ⟨xy.symm,hy⟩,mem_filter.mpr ⟨hu,pxy⟩⟩⟩
      by_cases ga : a ∈ G
      · by_cases gb : b ∈ G
        · by_cases gc : c ∈ G
          · by_cases gd : d ∈ G
            · exact (no ⟨a,ga,b,gb,c,gc,d,gd,ab,cd,neq,pab,pcd⟩).elim
            · exact hit d c hd hc cd.symm (by rwa [Set.pair_comm]) gd
          · exact hit c d hc hd cd pcd gc
        · exact hit b a hb ha ab.symm (by rwa [Set.pair_comm]) gb
      · exact hit a b ha hb ab pab ga
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ B \ G, 2*(B.card-1) :=
        sum_le_sum fun a ha => pencilcard a (mem_sdiff.mp ha).1
      _ = _ := by simp; ring

  have pencil_bound {T : Finset ℝ²} {p : ℝ²} (hp : p ∈ T) :
      3 * ((fourLines T).filter (fun L => p ∈ L)).card ≤ T.card-1 :=
    AnchorGeometry.pencil (fun _ hl => (finite_four T).mem_toFinset.mp hl) hp

  have mixed_budget {T B G : Finset ℝ²} (sub : B ⊆ T) :
      (mixedDefects T B G).card ≤ B.card * ((T.card-1)/3) := by
    classical
    have cover : mixedDefects T B G ⊆ B.biUnion (fun b => (fourLines T).filter (fun L => b ∈ L)) := by
      intro L h
      obtain ⟨hL,⟨b,hb,hit⟩,_⟩ := mem_filter.mp h
      exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨hL,hit⟩⟩
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_biUnion_le
      _ ≤ ∑ _ ∈ B, ((T.card-1)/3) := sum_le_sum fun b hb => by
        have h := pencil_bound (sub hb)
        omega
      _ = _ := by simp

  have interior_geometry {s : ℕ} {T B G : Finset ℝ²}
      (geo : Geometry s T B) (inside : Interior s T B G) :
      let U := T \ B
      9 * B.card ≤ 16*s*(B \ G).card ∧
      ∃ p ∈ lostOutside U G, 2*(fourLines U).card ≤
        (lostOutside U G).card * ((fourLines U).filter (fun L => p ∈ L)).card := by
    classical
    let U := T \ B
    let lost := lostOutside U G
    let lines := fourLines U
    let degree := fun p : ℝ² => (lines.filter (fun L => p ∈ L)).card
    obtain ⟨_,_,tight,_,_,dense,cap,gen,bt,_,_,one⟩ := geo
    obtain ⟨_,_,hits⟩ := inside
    change 3*T.card^2 ≤ 4*s*(linesWithPointsFor 4 (U : Set ℝ²)).ncard at dense
    have count : (linesWithPointsFor 4 (U : Set ℝ²)).ncard = lines.card :=
      Set.ncard_eq_toFinset_card _ (finite_four U)
    rw [count] at dense
    have sums := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := lines) (t := lost)
      (fun (L : AffineSubspace ℝ ℝ²) (p : ℝ²) => p ∈ L)
    simp only [bipartiteAbove,bipartiteBelow] at sums
    have incid : 2*lines.card ≤ ∑ p ∈ lost, degree p := by
      rw [← sums]
      simpa [Nat.mul_comm] using sum_le_sum hits
    have small : lost.card ≤ 2*(B \ G).card*(B.card-1) := by
      apply lost_on_deleting_anchors _ cap
      intro p hp
      obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,_,_,_,_,cd,ne,h1,h2⟩ := gen p hp
      exact ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,ne,h1,h2⟩
    have nonempty : lost.Nonempty := by
      by_contra! h
      change 1 ≤ (linesWithPointsFor 4 (U : Set ℝ²)).ncard at one
      obtain ⟨L,hl⟩ := card_pos.mp (by omega : 0 < lines.card)
      have hit := hits L hl
      change 2 ≤ (lost.filter (fun p => p ∈ L)).card at hit
      simp [h] at hit
    obtain ⟨p,hp,maximal⟩ := lost.exists_max_image degree nonempty
    have pencilHigh : 2*lines.card ≤ lost.card*degree p :=
      incid.trans ((sum_le_sum maximal).trans (by simp))
    refine ⟨?_,p,hp,pencilHigh⟩
    have pd := pencil_bound (mem_filter.mp hp).1
    change 3*degree p ≤ U.card-1 at pd
    have tpos : 0<T.card := by omega
    have up : U.card-1 ≤ T.card := (Nat.sub_le ..).trans (card_le_card sdiff_subset)
    have bound : 9*T.card ≤ 4*s*(B \ G).card*(B.card-1) := by
      apply Nat.le_of_mul_le_mul_right (c := T.card) _ tpos
      have b1 := Nat.mul_le_mul_left 3 dense
      have b2 := Nat.mul_le_mul_left (6*s) pencilHigh
      have b3 := Nat.mul_le_mul_left (2*s*lost.card) (pd.trans up)
      have b4 := Nat.mul_le_mul_right (2*s*T.card) small
      nlinarith only [b1,b2,b3,b4]
    by_cases hb : B.card=0
    · simp [hb]
    · apply Nat.le_of_mul_le_mul_right (c := B.card) _ (Nat.pos_of_ne_zero hb)
      have b1 := Nat.mul_le_mul_left 9 tight
      have b2 := Nat.mul_le_mul_left 4 bound
      have b3 := Nat.mul_le_mul_left (16*s*(B \ G).card) (Nat.sub_le B.card 1)
      nlinarith only [b1,b2,b3]

  have closed_of_no_defect {s : ℕ} {T B G : Finset ℝ²}
      (inside : Interior s T B G) (zero : (mixedDefects T B G).card = 0) :
      ∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter (fun p => p ∈ L)).filter (fun p => p ∉ missing T G)).card →
          ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ,a,b] = L := by
    classical
    intro L hL recovered
    by_contra no
    have hL' : L ∈ fourLines T := (finite_four T).mem_toFinset.mpr hL
    have bare : ∀ b ∈ B, b ∉ L := by
      intro b hb hit
      have ld : L ∈ mixedDefects T B G := mem_filter.mpr ⟨hL',⟨b,hb,hit⟩,recovered,no⟩
      exact (card_pos.mpr ⟨L,ld⟩).ne' zero
    let U := T \ B
    have toU (p : ℝ²) (ht : p ∈ T) (pl : p ∈ L) : p ∈ U :=
      mem_sdiff.mpr ⟨ht,fun pb => bare p pb pl⟩
    have insideL : L ∈ linesWithPointsFor 4 (U : Set ℝ²) := by
      obtain ⟨a,ha,b,hb,ab,e⟩ := hL.1
      refine ⟨⟨a,toU a ha (e ▸ left_mem_affineSpan_pair ℝ a b),
        b,toU b hb (e ▸ right_mem_affineSpan_pair ℝ a b),ab,e⟩,?_⟩
      have eq : (L : Set ℝ²) ∩ U = (L : Set ℝ²) ∩ T := by
        ext p
        exact ⟨fun h => ⟨h.1,(mem_sdiff.mp h.2).1⟩,fun h => ⟨h.1,toU p h.2 h.1⟩⟩
      rw [eq]
      exact hL.2
    have two := inside.2.2 L ((finite_four U).mem_toFinset.mpr insideL)
    let onL := T.filter (fun p => p ∈ L)
    have sub : (lostOutside U G).filter (fun p => p ∈ L) ⊆
        onL.filter (fun p => p ∈ missing T G) := by
      intro p h
      obtain ⟨lost,pl⟩ := mem_filter.mp h
      obtain ⟨pu,ng⟩ := mem_filter.mp lost
      obtain ⟨pt,nb⟩ := mem_sdiff.mp pu
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨pt,pl⟩,
        mem_filter.mpr ⟨pt,fun h' => h'.elim (fun pg => nb (inside.1 pg)) ng⟩⟩
    have lo := two.trans (card_le_card sub)
    have sum := card_filter_add_card_filter_not (s := onL) (fun p => p ∈ missing T G)
    have four : onL.card = 4 := AnchorGeometry.four_pts hL
    change 3 ≤ (onL.filter (fun p => p ∉ missing T G)).card at recovered
    omega
  intro interior repair s C hs _
  obtain ⟨N,hN⟩ := interior s hs
  obtain ⟨M,hM⟩ := repair s hs
  refine ⟨max N M, ?_⟩
  intro T B big nc sub tight lower closure
  dsimp only
  intro ordinary dense cap gen lt size four one
  have geo : Geometry s T B := ⟨nc, sub, tight, lower, ordinary, dense, cap, gen, lt, size, four, one⟩
  obtain ⟨G,inside⟩ := hN T B ((le_max_left N M).trans big) geo
  let choices := B.powerset.filter (fun A => Interior s T B A)
  have nonempty : choices.Nonempty := ⟨G, mem_filter.mpr ⟨mem_powerset.mpr inside.1,inside⟩⟩
  obtain ⟨G₀,member,minimal⟩ := choices.exists_min_image (fun A => (mixedDefects T B A).card) nonempty
  have optimal := (mem_filter.mp member).2
  have zero : (mixedDefects T B G₀).card = 0 := by
    by_contra! positive
    have ⟨deleted,pencil⟩ := interior_geometry geo optimal
    obtain ⟨G',better,strict⟩ := hM T B G₀ ((le_max_right N M).trans big) geo optimal
      deleted pencil (mixed_budget sub) (Nat.pos_of_ne_zero positive)
    have member' : G' ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr better.1,better⟩
    exact strict.not_ge (minimal G' member')
  have enough := closure G₀ optimal.1 (closed_of_no_defect optimal zero)
  exact optimal.2.1.not_ge enough

end

end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R3_H3_R1_H2_R1_H1_R1
