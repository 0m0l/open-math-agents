import OMAReductions.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R3

/-!
# Proof of `Erdos101.erdos_101.R3.H2.R11.H2.R1.H2.R3.H1`: Two-round generation from `O(n^(3/8))` anchors

We prove `OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R3.H1`: given a set `T ⊆ ℝ²` with
`NonCollinearFor 5 T`, an anchor set `B` with `|B|² ≤ C |T|` and `T ⊆ close B`, and a dense
family `F` of four-point lines (`|T|² ≤ s |F|`), there exist a subset `A ⊆ B` with
`|A|⁸ ≤ E |T|³` and a subfamily `G ⊆ F` with `|F| ≤ 2 |G|` such that every point `p ∈ T` on any
line `L ∈ G` lies in `close (close A)`.

## Proof outline
1. **High-degree pruning:** Discard all lines in `F` incident to a point `p ∈ T` whose pencil
   `pencil p` has `16 s |pencil p| < |T|`. Double counting removes at most `|F| / 16` lines,
   leaving `F_good ⊆ F`.
2. **8-anchor witnesses per pencil line:** Since `T ⊆ close B`, each `q ∈ T` has a witness set
   `W q ⊆ B` of size `1 ≤ |W q| ≤ 4` such that `W q ⊆ S → q ∈ close S`, every `u ∈ W q` either
   equals `q` or lies on a secant `line[ℝ, u, v]` (`v ∈ B`) through `q`, and any set `S ⊆ B`
   meeting `W q` in at least `3` elements contains an anchor pair generating a secant through `q`.
   For each `L ∈ pencil p`, choosing two points `xL p L, yL p L ∈ (T ∩ L) \ {p}` gives an anchor
   set `U p L = W (xL p L) ∪ W (yL p L)` of size `1 ≤ |U p L| ≤ 8` such that two distinct lines
   `L₁, L₂ ∈ pencil p` with `U p L₁, U p L₂ ⊆ A` witness `p ∈ close (close A)`.
3. **Overlap bounds:** For fixed `L₁ ∈ pencil p`:
   - At most `80 |B|` lines `L₂ ∈ pencil p` share at least one anchor with `U p L₁` (via the
     4-points-per-secant cap and injectivity of `xL p`, `yL p` on `pencil p`).
   - At most `512` lines `L₂ ∈ pencil p` share at least five anchors with `U p L₁` (by pigeonhole,
     at least one endpoint shares `≥ 3` anchors with `U p L₁`, hence lies on one of at most `64`
     secants through `U p L₁`, each containing at most `4` points of `T`).
4. **Weighted second-moment averaging over `Ω = ({b // b ∈ B} → Fin M)`:** With `K = (2^22 s (C+1))²`
   and `M` maximal with `K M⁸ ≤ |T|`, sample `A f = {b ∈ B | f b = 0}` uniformly over `Ω`
   (inclusion probability `r = 1 / M`). For each high-degree `p`, the weighted count
   `Y p f = ∑_{L ∈ pencil p} r^(8 - |U p L|) 1_{U p L ⊆ A f}` satisfies `Y p f ≤ |{L | U p L ⊆ A f}|`,
   `E[Y p] = |pencil p| r⁸ ≥ 4`, and `Var(Y p) ≤ |pencil p| (80 |B| r¹² + 512 r⁸)`.
   Chebyshev gives `P(Y p ≤ 1) ≤ 1 / 64`, so a union bound over the 4 points of each `L ∈ F_good`
   gives `E[|badLines|] ≤ |F| / 16`. Combining with `E[|A|] = |B| r` in a single nonnegative
   potential `|A| / (4 |B| r) + 4 |badLines| / |F|` of expectation `≤ 1 / 2 < 1` yields a
   deterministic choice `f : Ω` meeting both the anchor budget `|A f|⁸ ≤ E |T|³` and the line
   retention bound `|F| ≤ 2 |G|`.
-/

namespace Erdos101TwoRoundSampling

open EuclideanGeometry Finset
open scoped Classical

private abbrev closeSet (S : Set ℝ²) : Set ℝ² :=
  {p | p ∈ S ∨
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, a ≠ b ∧ c ≠ d ∧
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]}

/- ### Part 1: Basic incidence lemmas -/

private lemma four_points {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    (T.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((T.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ T := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

private lemma line_through {T : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (T : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

private lemma secant_bound (T : Finset ℝ²) (cap : NonCollinearFor 5 (T : Set ℝ²))
    (a b : ℝ²) : (T.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! large
  obtain ⟨S, hS, hfive⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from large)
  apply cap (S : Set ℝ²) (fun p hp => (Finset.mem_filter.mp (hS hp)).1) S.finite_toSet
    (by simpa using hfive)
  have col : Collinear ℝ (line[ℝ, a, b] : Set ℝ²) := by
    rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ a b)]
    refine ⟨b -ᵥ a, fun p hp => ?_⟩
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
    exact ⟨t, by rw [← ht, AffineMap.lineMap_apply]⟩
  exact col.subset fun p hp => (Finset.mem_filter.mp (hS hp)).2

private lemma card_biUnion_le_mul {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (f : ι → Finset α) (k : ℕ) (h : ∀ i ∈ I, (f i).card ≤ k) :
    (I.biUnion f).card ≤ I.card * k := by
  calc
    (I.biUnion f).card ≤ ∑ i ∈ I, (f i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, k := Finset.sum_le_sum h
    _ = I.card * k := by simp

/- ### Part 2: Point witnesses and pencil witnesses -/

private lemma card_inter_pair_le_one {α : Type*} [DecidableEq α] (S : Finset α)
    (a b : α) (hab : ¬ (a ∈ S ∧ b ∈ S)) : (S ∩ ({a, b} : Finset α)).card ≤ 1 := by
  by_cases ha : a ∈ S
  · have hb : b ∉ S := fun h => hab ⟨ha, h⟩
    have hsub : S ∩ ({a, b} : Finset α) ⊆ {a} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab ⊢
      rcases hxab with rfl | rfl
      · rfl
      · exact absurd hxS hb
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton a))
  · have hsub : S ∩ ({a, b} : Finset α) ⊆ {b} := by
      intro x hx
      rcases Finset.mem_inter.mp hx with ⟨hxS, hxab⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxab ⊢
      rcases hxab with rfl | rfl
      · exact absurd hxS ha
      · rfl
    exact (Finset.card_le_card hsub).trans (le_of_eq (Finset.card_singleton b))

private lemma card_inter_four_le_two {α : Type*} [DecidableEq α] (S : Finset α)
    (a b c d : α) (hab : ¬ (a ∈ S ∧ b ∈ S)) (hcd : ¬ (c ∈ S ∧ d ∈ S)) :
    (S ∩ ({a, b, c, d} : Finset α)).card ≤ 2 := by
  have hcov : S ∩ ({a, b, c, d} : Finset α) ⊆
      (S ∩ ({a, b} : Finset α)) ∪ (S ∩ ({c, d} : Finset α)) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hxS, hx4⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx4
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    rcases hx4 with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨hxS, Or.inl rfl⟩
    · exact Or.inl ⟨hxS, Or.inr rfl⟩
    · exact Or.inr ⟨hxS, Or.inl rfl⟩
    · exact Or.inr ⟨hxS, Or.inr rfl⟩
  have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
  have h2 := card_inter_pair_le_one S a b hab
  have h3 := card_inter_pair_le_one S c d hcd
  omega

private lemma exists_point_witness (T B : Finset ℝ²) (hTB : (T : Set ℝ²) ⊆ closeSet (B : Set ℝ²)) :
    ∃ W : ℝ² → Finset ℝ², ∀ q ∈ T,
      W q ⊆ B ∧ 1 ≤ (W q).card ∧ (W q).card ≤ 4 ∧
      (∀ S : Set ℝ², (W q : Set ℝ²) ⊆ S → q ∈ closeSet S) ∧
      (∀ u ∈ W q, u = q ∨ ∃ v ∈ B, u ≠ v ∧ q ∈ line[ℝ, u, v]) ∧
      (∀ S : Finset ℝ², 3 ≤ (S ∩ W q).card →
        ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ q ∈ line[ℝ, u, v]) := by
  have hpoint : ∀ q : ℝ², q ∈ T → ∃ Wq : Finset ℝ²,
      Wq ⊆ B ∧ 1 ≤ Wq.card ∧ Wq.card ≤ 4 ∧
      (∀ S : Set ℝ², (Wq : Set ℝ²) ⊆ S → q ∈ closeSet S) ∧
      (∀ u ∈ Wq, u = q ∨ ∃ v ∈ B, u ≠ v ∧ q ∈ line[ℝ, u, v]) ∧
      (∀ S : Finset ℝ², 3 ≤ (S ∩ Wq).card →
        ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ q ∈ line[ℝ, u, v]) := by
    intro q hqT
    rcases hTB hqT with hqB | ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hne, h1, h2⟩
    · refine ⟨{q}, Finset.singleton_subset_iff.mpr hqB,
        by rw [Finset.card_singleton], by rw [Finset.card_singleton]; decide, ?_, ?_, ?_⟩
      · intro S hS
        exact Or.inl (hS (Finset.mem_coe.mpr (Finset.mem_singleton_self q)))
      · intro u hu
        exact Or.inl (Finset.mem_singleton.mp hu)
      · intro S h3
        have hle : (S ∩ {q}).card ≤ ({q} : Finset ℝ²).card :=
          Finset.card_le_card Finset.inter_subset_right
        rw [Finset.card_singleton] at hle
        omega
    · let Wq : Finset ℝ² := {a, b, c, d}
      have hsub : Wq ⊆ B := by
        intro x hx
        simp only [Wq, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hcard_ge : 1 ≤ Wq.card :=
        Finset.card_pos.mpr ⟨a, Finset.mem_insert_self a _⟩
      have hcard_le : Wq.card ≤ 4 := by
        have h1' := Finset.card_insert_le a ({b, c, d} : Finset ℝ²)
        have h2' := Finset.card_insert_le b ({c, d} : Finset ℝ²)
        have h3' := Finset.card_insert_le c ({d} : Finset ℝ²)
        rw [Finset.card_singleton] at h3'
        dsimp [Wq]
        omega
      refine ⟨Wq, hsub, hcard_ge, hcard_le, ?_, ?_, ?_⟩
      · intro S hS
        right
        have haS : a ∈ S := hS (Finset.mem_coe.mpr (by simp only [Wq, Finset.mem_insert, true_or]))
        have hbS : b ∈ S := hS (Finset.mem_coe.mpr (by simp only [Wq, Finset.mem_insert, true_or, or_true]))
        have hcS : c ∈ S := hS (Finset.mem_coe.mpr (by simp only [Wq, Finset.mem_insert, true_or, or_true]))
        have hdS : d ∈ S := hS (Finset.mem_coe.mpr (by simp only [Wq, Finset.mem_insert, Finset.mem_singleton, or_true]))
        exact ⟨a, haS, b, hbS, c, hcS, d, hdS, hab, hcd, hne, h1, h2⟩
      · intro u hu
        simp only [Wq, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨b, hb, hab, h1⟩
        · exact Or.inr ⟨a, ha, hab.symm, by simpa only [Set.pair_comm] using h1⟩
        · exact Or.inr ⟨d, hd, hcd, h2⟩
        · exact Or.inr ⟨c, hc, hcd.symm, by simpa only [Set.pair_comm] using h2⟩
      · intro S h3
        by_cases habS : a ∈ S ∧ b ∈ S
        · exact ⟨a, habS.1, b, habS.2, hab, h1⟩
        · by_cases hcdS : c ∈ S ∧ d ∈ S
          · exact ⟨c, hcdS.1, d, hcdS.2, hcd, h2⟩
          · exfalso
            have hle := card_inter_four_le_two S a b c d habS hcdS
            dsimp only [Wq] at h3
            omega
  refine ⟨fun q => if h : q ∈ T then (hpoint q h).choose else ∅, fun q hq => ?_⟩
  simp only [dif_pos hq]
  exact (hpoint q hq).choose_spec

private lemma exists_line_pair (T : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) (p : ℝ²) (hp : p ∈ T) :
    ∃ (xL yL : AffineSubspace ℝ ℝ² → ℝ²),
      ∀ L ∈ F.filter (fun L => p ∈ L),
        xL L ∈ T ∧ yL L ∈ T ∧ xL L ∈ L ∧ yL L ∈ L ∧
        xL L ≠ p ∧ yL L ≠ p ∧ xL L ≠ yL L := by
  have hex : ∀ L : AffineSubspace ℝ ℝ², L ∈ F.filter (fun L => p ∈ L) →
      ∃ xy : ℝ² × ℝ²,
        xy.1 ∈ T ∧ xy.2 ∈ T ∧ xy.1 ∈ L ∧ xy.2 ∈ L ∧
        xy.1 ≠ p ∧ xy.2 ≠ p ∧ xy.1 ≠ xy.2 := by
    intro L hL
    obtain ⟨hLF, hpL⟩ := Finset.mem_filter.mp hL
    have hcard4 : (T.filter (fun q => q ∈ L)).card = 4 := four_points (hF L hLF)
    have hp_mem : p ∈ T.filter (fun q => q ∈ L) := Finset.mem_filter.mpr ⟨hp, hpL⟩
    have hcard3 : ((T.filter (fun q => q ∈ L)).erase p).card = 3 := by
      have := Finset.card_erase_add_one hp_mem
      omega
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      Finset.one_lt_card.mp (show 1 < ((T.filter (fun q => q ∈ L)).erase p).card by omega)
    obtain ⟨hxp, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hyp, hy'⟩ := Finset.mem_erase.mp hy
    obtain ⟨hxT, hxL⟩ := Finset.mem_filter.mp hx'
    obtain ⟨hyT, hyL⟩ := Finset.mem_filter.mp hy'
    exact ⟨(x, y), hxT, hyT, hxL, hyL, hxp, hyp, hxy⟩
  refine ⟨fun L => if h : L ∈ F.filter (fun L => p ∈ L) then (hex L h).choose.1 else p,
          fun L => if h : L ∈ F.filter (fun L => p ∈ L) then (hex L h).choose.2 else p,
          fun L hL => ?_⟩
  simp only [dif_pos hL]
  exact (hex L hL).choose_spec

/- ### Part 3: Overlap counting bounds on a pencil -/

private lemma overlap_count_ge_one (T B : Finset ℝ²) (hB_pos : 1 ≤ B.card)
    (cap : NonCollinearFor 5 (T : Set ℝ²))
    (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (W : ℝ² → Finset ℝ²)
    (hW_sec : ∀ q ∈ T, ∀ u ∈ W q, u = q ∨ ∃ v ∈ B, u ≠ v ∧ q ∈ line[ℝ, u, v])
    (p : ℝ²) (xL yL : AffineSubspace ℝ ℝ² → ℝ²)
    (hxy : ∀ L ∈ F.filter (fun L => p ∈ L),
      xL L ∈ T ∧ yL L ∈ T ∧ xL L ∈ L ∧ yL L ∈ L ∧ xL L ≠ p ∧ yL L ≠ p)
    (U : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hU_eq : ∀ L, U L = W (xL L) ∪ W (yL L))
    (hU_le : ∀ L ∈ F.filter (fun L => p ∈ L), (U L).card ≤ 8)
    (L₁ : AffineSubspace ℝ ℝ²) (hL₁ : L₁ ∈ F.filter (fun L => p ∈ L)) :
    ((F.filter (fun L => p ∈ L)).filter (fun L₂ => (U L₁ ∩ U L₂).Nonempty)).card ≤ 80 * B.card := by
  let P := F.filter (fun L => p ∈ L)
  have hx_inj : Set.InjOn xL (P : Set (AffineSubspace ℝ ℝ²)) := by
    intro a ha b hb heq
    have ha' := hxy a ha
    have hb' := hxy b hb
    have h1 := line_through (hF a (Finset.mem_filter.mp ha).1)
      (Finset.mem_filter.mp ha).2 ha'.2.2.1 ha'.2.2.2.2.1.symm
    have h2 := line_through (hF b (Finset.mem_filter.mp hb).1)
      (Finset.mem_filter.mp hb).2 hb'.2.2.1 hb'.2.2.2.2.1.symm
    rw [← h1, ← h2, heq]
  have hy_inj : Set.InjOn yL (P : Set (AffineSubspace ℝ ℝ²)) := by
    intro a ha b hb heq
    have ha' := hxy a ha
    have hb' := hxy b hb
    have h1 := line_through (hF a (Finset.mem_filter.mp ha).1)
      (Finset.mem_filter.mp ha).2 ha'.2.2.2.1 ha'.2.2.2.2.2.symm
    have h2 := line_through (hF b (Finset.mem_filter.mp hb).1)
      (Finset.mem_filter.mp hb).2 hb'.2.2.2.1 hb'.2.2.2.2.2.symm
    rw [← h1, ← h2, heq]
  let hit : ℝ² → Finset ℝ² := fun u => T.filter (fun q => u ∈ W q)
  have hhit_le : ∀ u : ℝ², (hit u).card ≤ 5 * B.card := by
    intro u
    have hsub : hit u ⊆ {u} ∪ B.biUnion (fun v => T.filter (fun q => q ∈ line[ℝ, u, v])) := by
      intro q hq
      obtain ⟨hqT, huW⟩ := Finset.mem_filter.mp hq
      rcases hW_sec q hqT u huW with rfl | ⟨v, hvB, _, hql⟩
      · exact Finset.mem_union_left _ (Finset.mem_singleton_self u)
      · exact Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨v, hvB, Finset.mem_filter.mpr ⟨hqT, hql⟩⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (B.biUnion (fun v => T.filter (fun q => q ∈ line[ℝ, u, v]))).card ≤ B.card * 4 :=
      card_biUnion_le_mul B _ 4 (fun v _ => secant_bound T cap u v)
    simp only [Finset.card_singleton] at h1
    omega
  let H₁ := (U L₁).biUnion hit
  have hH₁_le : H₁.card ≤ 40 * B.card := by
    have h1 := card_biUnion_le_mul (U L₁) hit (5 * B.card) (fun u _ => hhit_le u)
    have h2 := hU_le L₁ hL₁
    nlinarith
  have hsubP : P.filter (fun L₂ => (U L₁ ∩ U L₂).Nonempty) ⊆
      P.filter (fun L₂ => xL L₂ ∈ H₁) ∪ P.filter (fun L₂ => yL L₂ ∈ H₁) := by
    intro L₂ hL₂
    obtain ⟨hL₂P, u, hu⟩ := Finset.mem_filter.mp hL₂
    obtain ⟨hu1, hu2⟩ := Finset.mem_inter.mp hu
    rw [hU_eq L₂] at hu2
    rcases Finset.mem_union.mp hu2 with hux | huy
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL₂P,
        Finset.mem_biUnion.mpr ⟨u, hu1, Finset.mem_filter.mpr ⟨(hxy L₂ hL₂P).1, hux⟩⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL₂P,
        Finset.mem_biUnion.mpr ⟨u, hu1, Finset.mem_filter.mpr ⟨(hxy L₂ hL₂P).2.1, huy⟩⟩⟩)
  have hx_card : (P.filter (fun L₂ => xL L₂ ∈ H₁)).card ≤ H₁.card := by
    have hinj' : Set.InjOn xL (P.filter (fun L₂ => xL L₂ ∈ H₁) : Set (AffineSubspace ℝ ℝ²)) :=
      hx_inj.mono (by intro L hL; exact (Finset.mem_filter.mp hL).1)
    rw [← Finset.card_image_of_injOn hinj']
    apply Finset.card_le_card
    intro q hq
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hL₂).2
  have hy_card : (P.filter (fun L₂ => yL L₂ ∈ H₁)).card ≤ H₁.card := by
    have hinj' : Set.InjOn yL (P.filter (fun L₂ => yL L₂ ∈ H₁) : Set (AffineSubspace ℝ ℝ²)) :=
      hy_inj.mono (by intro L hL; exact (Finset.mem_filter.mp hL).1)
    rw [← Finset.card_image_of_injOn hinj']
    apply Finset.card_le_card
    intro q hq
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hL₂).2
  have htot := (Finset.card_le_card hsubP).trans (Finset.card_union_le _ _)
  change (P.filter (fun L₂ => (U L₁ ∩ U L₂).Nonempty)).card ≤ 80 * B.card
  omega

private lemma overlap_count_ge_five (T : Finset ℝ²)
    (cap : NonCollinearFor 5 (T : Set ℝ²))
    (F : Finset (AffineSubspace ℝ ℝ²))
    (hF : ∀ L ∈ F, L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (W : ℝ² → Finset ℝ²)
    (hW_three : ∀ q ∈ T, ∀ S : Finset ℝ², 3 ≤ (S ∩ W q).card →
      ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ q ∈ line[ℝ, u, v])
    (p : ℝ²) (xL yL : AffineSubspace ℝ ℝ² → ℝ²)
    (hxy : ∀ L ∈ F.filter (fun L => p ∈ L),
      xL L ∈ T ∧ yL L ∈ T ∧ xL L ∈ L ∧ yL L ∈ L ∧ xL L ≠ p ∧ yL L ≠ p)
    (U : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hU_eq : ∀ L, U L = W (xL L) ∪ W (yL L))
    (hU_le : ∀ L ∈ F.filter (fun L => p ∈ L), (U L).card ≤ 8)
    (L₁ : AffineSubspace ℝ ℝ²) (hL₁ : L₁ ∈ F.filter (fun L => p ∈ L)) :
    ((F.filter (fun L => p ∈ L)).filter (fun L₂ => 5 ≤ (U L₁ ∩ U L₂).card)).card ≤ 512 := by
  let P := F.filter (fun L => p ∈ L)
  have hx_inj : Set.InjOn xL (P : Set (AffineSubspace ℝ ℝ²)) := by
    intro a ha b hb heq
    have ha' := hxy a ha
    have hb' := hxy b hb
    have h1 := line_through (hF a (Finset.mem_filter.mp ha).1)
      (Finset.mem_filter.mp ha).2 ha'.2.2.1 ha'.2.2.2.2.1.symm
    have h2 := line_through (hF b (Finset.mem_filter.mp hb).1)
      (Finset.mem_filter.mp hb).2 hb'.2.2.1 hb'.2.2.2.2.1.symm
    rw [← h1, ← h2, heq]
  have hy_inj : Set.InjOn yL (P : Set (AffineSubspace ℝ ℝ²)) := by
    intro a ha b hb heq
    have ha' := hxy a ha
    have hb' := hxy b hb
    have h1 := line_through (hF a (Finset.mem_filter.mp ha).1)
      (Finset.mem_filter.mp ha).2 ha'.2.2.2.1 ha'.2.2.2.2.2.symm
    have h2 := line_through (hF b (Finset.mem_filter.mp hb).1)
      (Finset.mem_filter.mp hb).2 hb'.2.2.2.1 hb'.2.2.2.2.2.symm
    rw [← h1, ← h2, heq]
  let S₁ := U L₁
  let Sec := (S₁ ×ˢ S₁).biUnion (fun uv => T.filter (fun q => q ∈ line[ℝ, uv.1, uv.2]))
  have hSec_le : Sec.card ≤ 256 := by
    have h1 := card_biUnion_le_mul (S₁ ×ˢ S₁)
      (fun uv => T.filter (fun q => q ∈ line[ℝ, uv.1, uv.2])) 4
      (fun uv _ => secant_bound T cap uv.1 uv.2)
    rw [Finset.card_product] at h1
    have h2 : S₁.card ≤ 8 := hU_le L₁ hL₁
    nlinarith
  have hsubP : P.filter (fun L₂ => 5 ≤ (U L₁ ∩ U L₂).card) ⊆
      P.filter (fun L₂ => xL L₂ ∈ Sec) ∪ P.filter (fun L₂ => yL L₂ ∈ Sec) := by
    intro L₂ hL₂
    obtain ⟨hL₂P, h5⟩ := Finset.mem_filter.mp hL₂
    have hdist : S₁ ∩ U L₂ = (S₁ ∩ W (xL L₂)) ∪ (S₁ ∩ W (yL L₂)) := by
      rw [hU_eq L₂, Finset.inter_union_distrib_left]
    have hsum := Finset.card_union_le (S₁ ∩ W (xL L₂)) (S₁ ∩ W (yL L₂))
    rw [← hdist] at hsum
    change 5 ≤ (S₁ ∩ U L₂).card at h5
    have h3 : 3 ≤ (S₁ ∩ W (xL L₂)).card ∨ 3 ≤ (S₁ ∩ W (yL L₂)).card := by omega
    rcases h3 with hx3 | hy3
    · obtain ⟨u, hu, v, hv, _, hql⟩ := hW_three (xL L₂) (hxy L₂ hL₂P).1 S₁ hx3
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL₂P,
        Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩,
          Finset.mem_filter.mpr ⟨(hxy L₂ hL₂P).1, hql⟩⟩⟩)
    · obtain ⟨u, hu, v, hv, _, hql⟩ := hW_three (yL L₂) (hxy L₂ hL₂P).2.1 S₁ hy3
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL₂P,
        Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩,
          Finset.mem_filter.mpr ⟨(hxy L₂ hL₂P).2.1, hql⟩⟩⟩)
  have hx_card : (P.filter (fun L₂ => xL L₂ ∈ Sec)).card ≤ Sec.card := by
    have hinj' : Set.InjOn xL (P.filter (fun L₂ => xL L₂ ∈ Sec) : Set (AffineSubspace ℝ ℝ²)) :=
      hx_inj.mono (by intro L hL; exact (Finset.mem_filter.mp hL).1)
    rw [← Finset.card_image_of_injOn hinj']
    apply Finset.card_le_card
    intro q hq
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hL₂).2
  have hy_card : (P.filter (fun L₂ => yL L₂ ∈ Sec)).card ≤ Sec.card := by
    have hinj' : Set.InjOn yL (P.filter (fun L₂ => yL L₂ ∈ Sec) : Set (AffineSubspace ℝ ℝ²)) :=
      hy_inj.mono (by intro L hL; exact (Finset.mem_filter.mp hL).1)
    rw [← Finset.card_image_of_injOn hinj']
    apply Finset.card_le_card
    intro q hq
    obtain ⟨L₂, hL₂, rfl⟩ := Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hL₂).2
  have htot := (Finset.card_le_card hsubP).trans (Finset.card_union_le _ _)
  change (P.filter (fun L₂ => 5 ≤ (U L₁ ∩ U L₂).card)).card ≤ 512
  omega

/- ### Part 4: Finite uniform sampling on `{b // b ∈ B} → Fin M` -/

private abbrev SampleSpace (B : Finset ℝ²) (M : ℕ) := {b : ℝ² // b ∈ B} → Fin M

private noncomputable def sampledSet (B : Finset ℝ²) {M : ℕ} (hM : 0 < M)
    (f : SampleSpace B M) : Finset ℝ² :=
  (B.attach.filter (fun b => f b = ⟨0, hM⟩)).map ⟨Subtype.val, Subtype.val_injective⟩

private lemma sampledSet_subset (B : Finset ℝ²) {M : ℕ} (hM : 0 < M)
    (f : SampleSpace B M) : sampledSet B hM f ⊆ B := by
  intro x hx
  obtain ⟨b, _, rfl⟩ := Finset.mem_map.mp hx
  exact b.2

private lemma mem_sampledSet_iff (B : Finset ℝ²) {M : ℕ} (hM : 0 < M)
    (f : SampleSpace B M) (x : ℝ²) :
    x ∈ sampledSet B hM f ↔ ∃ hx : x ∈ B, f ⟨x, hx⟩ = ⟨0, hM⟩ := by
  simp only [sampledSet, Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨y, hy⟩, hf, rfl⟩
    exact ⟨hy, hf⟩
  · rintro ⟨hx, hf⟩
    exact ⟨⟨x, hx⟩, hf, rfl⟩

private lemma card_filter_subset_sampledSet (B S : Finset ℝ²) (hSB : S ⊆ B)
    {M : ℕ} (hM : 0 < M) :
    ((Finset.univ : Finset (SampleSpace B M)).filter (fun f => S ⊆ sampledSet B hM f)).card =
      M ^ (B.card - S.card) := by
  let e : {f : SampleSpace B M // S ⊆ sampledSet B hM f} ≃
      ({b : ℝ² // b ∈ B \ S} → Fin M) :=
    { toFun := fun f b => f.1 ⟨b.1, (Finset.mem_sdiff.mp b.2).1⟩
      invFun := fun g =>
        ⟨fun b => if h : b.1 ∈ S then ⟨0, hM⟩ else g ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, h⟩⟩, by
          intro x hxS
          rw [mem_sampledSet_iff]
          exact ⟨hSB hxS, dif_pos hxS⟩⟩
      left_inv := fun f => by
        ext b
        dsimp only
        by_cases h : b.1 ∈ S
        · rw [dif_pos h]
          have hmem := (mem_sampledSet_iff B hM f.1 b.1).mp (f.2 h)
          obtain ⟨_, hf0⟩ := hmem
          exact congrArg Fin.val hf0.symm
        · rw [dif_neg h]
      right_inv := fun g => by
        ext b
        dsimp only
        have hb : b.1 ∉ S := (Finset.mem_sdiff.mp b.2).2
        rw [dif_neg hb] }
  have h1 : ((Finset.univ : Finset (SampleSpace B M)).filter (fun f => S ⊆ sampledSet B hM f)).card =
      Fintype.card {f : SampleSpace B M // S ⊆ sampledSet B hM f} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    Finset.card_sdiff_of_subset hSB]

private lemma prob_subset_sampledSet (B S : Finset ℝ²) (hSB : S ⊆ B)
    {M : ℕ} (hM : 0 < M) :
    (((Finset.univ : Finset (SampleSpace B M)).filter (fun f => S ⊆ sampledSet B hM f)).card : ℝ) /
      (Fintype.card (SampleSpace B M) : ℝ) = ((M : ℝ)⁻¹) ^ S.card := by
  have hcardΩ : Fintype.card (SampleSpace B M) = M ^ B.card := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  rw [card_filter_subset_sampledSet B S hSB hM, hcardΩ]
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have hle : S.card ≤ B.card := Finset.card_le_card hSB
  push_cast
  rw [inv_pow]
  field_simp [hM0]
  rw [← pow_add, Nat.sub_add_cancel hle]

private lemma sum_indicator_subset_sampledSet (B S : Finset ℝ²) (hSB : S ⊆ B)
    {M : ℕ} (hM : 0 < M) :
    (∑ f : SampleSpace B M, if S ⊆ sampledSet B hM f then (1 : ℝ) else 0) /
      (Fintype.card (SampleSpace B M) : ℝ) = ((M : ℝ)⁻¹) ^ S.card := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact prob_subset_sampledSet B S hSB hM

private lemma expect_card_sampledSet (B : Finset ℝ²) {M : ℕ} (hM : 0 < M) :
    (∑ f : SampleSpace B M, ((sampledSet B hM f).card : ℝ)) /
      (Fintype.card (SampleSpace B M) : ℝ) = (B.card : ℝ) * (M : ℝ)⁻¹ := by
  have hcard_eq : ∀ f : SampleSpace B M,
      ((sampledSet B hM f).card : ℝ) =
        ∑ b ∈ B, if ({b} : Finset ℝ²) ⊆ sampledSet B hM f then (1 : ℝ) else 0 := by
    intro f
    have hfilt : B.filter (fun b => ({b} : Finset ℝ²) ⊆ sampledSet B hM f) = sampledSet B hM f := by
      ext b
      simp only [Finset.mem_filter, Finset.singleton_subset_iff]
      exact ⟨fun h => h.2, fun h => ⟨sampledSet_subset B hM f h, h⟩⟩
    rw [← Finset.sum_filter, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard_eq]
  rw [Finset.sum_comm, Finset.sum_div]
  calc
    ∑ b ∈ B, (∑ f : SampleSpace B M, if ({b} : Finset ℝ²) ⊆ sampledSet B hM f then (1 : ℝ) else 0) /
        (Fintype.card (SampleSpace B M) : ℝ)
        = ∑ b ∈ B, ((M : ℝ)⁻¹) ^ ({b} : Finset ℝ²).card := by
          refine Finset.sum_congr rfl fun b hb => ?_
          exact sum_indicator_subset_sampledSet B {b} (Finset.singleton_subset_iff.mpr hb) hM
    _ = (B.card : ℝ) * (M : ℝ)⁻¹ := by
          simp [Finset.sum_const, nsmul_eq_mul]

/- ### Part 5: Weighted second-moment bound for one high-degree point -/

private lemma bad_point_prob_bound (B : Finset ℝ²) {M : ℕ} (hM : 0 < M)
    (P : Finset (AffineSubspace ℝ ℝ²))
    (U : AffineSubspace ℝ ℝ² → Finset ℝ²)
    (hU_sub : ∀ L ∈ P, U L ⊆ B)
    (hU_le : ∀ L ∈ P, (U L).card ≤ 8)
    (hN1 : ∀ L₁ ∈ P, (P.filter (fun L₂ => (U L₁ ∩ U L₂).Nonempty)).card ≤ 80 * B.card)
    (hN5 : ∀ L₁ ∈ P, (P.filter (fun L₂ => 5 ≤ (U L₁ ∩ U L₂).card)).card ≤ 512)
    (hP_large : 4 * M ^ 8 ≤ P.card)
    (hVar_budget : 256 * (80 * B.card * M ^ 4 + 512 * M ^ 8) ≤ P.card) :
    let r : ℝ := (M : ℝ)⁻¹
    let Y : SampleSpace B M → ℝ := fun f =>
      ∑ L ∈ P, if U L ⊆ sampledSet B hM f then r ^ (8 - (U L).card) else 0
    (((Finset.univ : Finset (SampleSpace B M)).filter (fun f => Y f ≤ 1)).card : ℝ) /
      (Fintype.card (SampleSpace B M) : ℝ) ≤ 1 / 64 := by
  intro r Y
  let Ω := SampleSpace B M
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos hM _
    exact_mod_cast this
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hr_pos : 0 < r := inv_pos.mpr hM_posR
  have hr_le1 : r ≤ 1 := by
    dsimp [r]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  let μ : ℝ := (P.card : ℝ) * r ^ 8
  -- Expectation of Y equals μ
  have hEY : (∑ f : Ω, Y f) / (Fintype.card Ω : ℝ) = μ := by
    dsimp [Y, μ]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ L ∈ P,
        (∑ f : Ω, if U L ⊆ sampledSet B hM f then r ^ (8 - (U L).card) else 0) /
          (Fintype.card Ω : ℝ) = r ^ 8 := by
      intro L hL
      have hfactor :
          (∑ f : Ω, if U L ⊆ sampledSet B hM f then r ^ (8 - (U L).card) else 0) =
          r ^ (8 - (U L).card) *
            (∑ f : Ω, if U L ⊆ sampledSet B hM f then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> ring
      rw [hfactor, mul_div_assoc, sum_indicator_subset_sampledSet B (U L) (hU_sub L hL) hM]
      change r ^ (8 - (U L).card) * r ^ (U L).card = r ^ 8
      rw [← pow_add, Nat.sub_add_cancel (hU_le L hL)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  -- Second moment of Y
  have hEY2 : (∑ f : Ω, (Y f) ^ 2) / (Fintype.card Ω : ℝ) =
      ∑ L₁ ∈ P, ∑ L₂ ∈ P, r ^ (16 - (U L₁ ∩ U L₂).card) := by
    have hsq : ∀ f : Ω, (Y f) ^ 2 =
        ∑ L₁ ∈ P, ∑ L₂ ∈ P,
          if U L₁ ∪ U L₂ ⊆ sampledSet B hM f then
            r ^ (8 - (U L₁).card) * r ^ (8 - (U L₂).card)
          else 0 := by
      intro f
      dsimp [Y]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun L₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun L₂ _ => ?_
      by_cases h1 : U L₁ ⊆ sampledSet B hM f <;> by_cases h2 : U L₂ ⊆ sampledSet B hM f
      · rw [if_pos h1, if_pos h2, if_pos (Finset.union_subset h1 h2)]
      · rw [if_pos h1, if_neg h2, mul_zero,
          if_neg (fun hu => h2 (Finset.subset_union_right.trans hu))]
      · rw [if_neg h1, zero_mul,
          if_neg (fun hu => h1 (Finset.subset_union_left.trans hu))]
      · rw [if_neg h1, zero_mul,
          if_neg (fun hu => h1 (Finset.subset_union_left.trans hu))]
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun L₁ hL₁ => ?_
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun L₂ hL₂ => ?_
    have hfactor :
        (∑ f : Ω, if U L₁ ∪ U L₂ ⊆ sampledSet B hM f then
            r ^ (8 - (U L₁).card) * r ^ (8 - (U L₂).card) else 0) =
        (r ^ (8 - (U L₁).card) * r ^ (8 - (U L₂).card)) *
          (∑ f : Ω, if U L₁ ∪ U L₂ ⊆ sampledSet B hM f then (1 : ℝ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      split_ifs <;> ring
    rw [hfactor, mul_div_assoc,
      sum_indicator_subset_sampledSet B (U L₁ ∪ U L₂)
        (Finset.union_subset (hU_sub L₁ hL₁) (hU_sub L₂ hL₂)) hM]
    change r ^ (8 - (U L₁).card) * r ^ (8 - (U L₂).card) * r ^ (U L₁ ∪ U L₂).card =
      r ^ (16 - (U L₁ ∩ U L₂).card)
    rw [← pow_add, ← pow_add]
    congr 1
    have h1 := hU_le L₁ hL₁
    have h2 := hU_le L₂ hL₂
    have hui := Finset.card_union_add_card_inter (U L₁) (U L₂)
    have hint_le : (U L₁ ∩ U L₂).card ≤ (U L₁).card :=
      Finset.card_le_card Finset.inter_subset_left
    omega
  -- Variance identity
  have hVar_eq : (∑ f : Ω, (Y f - μ) ^ 2) / (Fintype.card Ω : ℝ) =
      ∑ L₁ ∈ P, ∑ L₂ ∈ P, (r ^ (16 - (U L₁ ∩ U L₂).card) - r ^ 16) := by
    have hexpand : ∑ f : Ω, (Y f - μ) ^ 2 =
        (∑ f : Ω, (Y f) ^ 2) - 2 * μ * (∑ f : Ω, Y f) + (Fintype.card Ω : ℝ) * μ ^ 2 := by
      have hterm : ∀ f : Ω, (Y f - μ) ^ 2 = (Y f) ^ 2 - 2 * μ * Y f + μ ^ 2 := fun f => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hexpand, add_div, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hΩ_pos.ne', hEY, hEY2]
    have hμ2 : μ ^ 2 = ∑ _L₁ ∈ P, ∑ _L₂ ∈ P, r ^ 16 := by
      simp only [Finset.sum_const, nsmul_eq_mul, μ]
      ring
    have hsub :
        (∑ L₁ ∈ P, ∑ L₂ ∈ P, r ^ (16 - (U L₁ ∩ U L₂).card)) - 2 * μ * μ + μ ^ 2 =
        (∑ L₁ ∈ P, ∑ L₂ ∈ P, r ^ (16 - (U L₁ ∩ U L₂).card)) - ∑ _L₁ ∈ P, ∑ _L₂ ∈ P, r ^ 16 := by
      rw [← hμ2]; ring
    rw [hsub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun L₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
  -- Upper bound on variance using N1 and N5
  have hVar_le : (∑ f : Ω, (Y f - μ) ^ 2) / (Fintype.card Ω : ℝ) ≤
      (P.card : ℝ) * (80 * (B.card : ℝ) * r ^ 12 + 512 * r ^ 8) := by
    rw [hVar_eq]
    have hper : ∀ L₁ ∈ P,
        ∑ L₂ ∈ P, (r ^ (16 - (U L₁ ∩ U L₂).card) - r ^ 16) ≤
          80 * (B.card : ℝ) * r ^ 12 + 512 * r ^ 8 := by
      intro L₁ hL₁
      let P1 := P.filter (fun L₂ => (U L₁ ∩ U L₂).Nonempty)
      let P5 := P.filter (fun L₂ => 5 ≤ (U L₁ ∩ U L₂).card)
      have hterm_le : ∀ L₂ ∈ P,
          r ^ (16 - (U L₁ ∩ U L₂).card) - r ^ 16 ≤
            (if L₂ ∈ P1 then r ^ 12 else 0) + (if L₂ ∈ P5 then r ^ 8 else 0) := by
        intro L₂ hL₂
        have ht_le8 : (U L₁ ∩ U L₂).card ≤ 8 :=
          (Finset.card_le_card Finset.inter_subset_left).trans (hU_le L₁ hL₁)
        by_cases h0 : (U L₁ ∩ U L₂).card = 0
        · rw [h0, Nat.sub_zero, sub_self]
          have h1 : (0 : ℝ) ≤ if L₂ ∈ P1 then r ^ 12 else 0 := by split_ifs <;> positivity
          have h2 : (0 : ℝ) ≤ if L₂ ∈ P5 then r ^ 8 else 0 := by split_ifs <;> positivity
          linarith
        · by_cases h5 : 5 ≤ (U L₁ ∩ U L₂).card
          · have hL₂P5 : L₂ ∈ P5 := Finset.mem_filter.mpr ⟨hL₂, h5⟩
            rw [if_pos hL₂P5]
            have hpow : r ^ (16 - (U L₁ ∩ U L₂).card) ≤ r ^ 8 :=
              pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega)
            have h1 : (0 : ℝ) ≤ if L₂ ∈ P1 then r ^ 12 else 0 := by split_ifs <;> positivity
            have hr16 : (0 : ℝ) ≤ r ^ 16 := by positivity
            linarith
          · have hne : (U L₁ ∩ U L₂).Nonempty := Finset.card_pos.mp (by omega)
            have hL₂P1 : L₂ ∈ P1 := Finset.mem_filter.mpr ⟨hL₂, hne⟩
            rw [if_pos hL₂P1]
            have hpow : r ^ (16 - (U L₁ ∩ U L₂).card) ≤ r ^ 12 :=
              pow_le_pow_of_le_one hr_pos.le hr_le1 (by omega)
            have h2 : (0 : ℝ) ≤ if L₂ ∈ P5 then r ^ 8 else 0 := by split_ifs <;> positivity
            have hr16 : (0 : ℝ) ≤ r ^ 16 := by positivity
            linarith
      calc
        ∑ L₂ ∈ P, (r ^ (16 - (U L₁ ∩ U L₂).card) - r ^ 16)
            ≤ ∑ L₂ ∈ P, ((if L₂ ∈ P1 then r ^ 12 else 0) + (if L₂ ∈ P5 then r ^ 8 else 0)) :=
              Finset.sum_le_sum hterm_le
        _ = (∑ L₂ ∈ P, if L₂ ∈ P1 then r ^ 12 else 0) +
            (∑ L₂ ∈ P, if L₂ ∈ P5 then r ^ 8 else 0) := Finset.sum_add_distrib
        _ = (P1.card : ℝ) * r ^ 12 + (P5.card : ℝ) * r ^ 8 := by
              have hP1 : P.filter (· ∈ P1) = P1 := by ext L; simp [P1]
              have hP5 : P.filter (· ∈ P5) = P5 := by ext L; simp [P5]
              rw [← Finset.sum_filter, hP1, ← Finset.sum_filter, hP5]
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 80 * (B.card : ℝ) * r ^ 12 + 512 * r ^ 8 := by
              have hc1 : (P1.card : ℝ) ≤ 80 * (B.card : ℝ) := by exact_mod_cast hN1 L₁ hL₁
              have hc5 : (P5.card : ℝ) ≤ 512 := by exact_mod_cast hN5 L₁ hL₁
              nlinarith [pow_nonneg hr_pos.le 12, pow_nonneg hr_pos.le 8]
    calc
      ∑ L₁ ∈ P, ∑ L₂ ∈ P, (r ^ (16 - (U L₁ ∩ U L₂).card) - r ^ 16)
          ≤ ∑ _L₁ ∈ P, (80 * (B.card : ℝ) * r ^ 12 + 512 * r ^ 8) := Finset.sum_le_sum hper
      _ = (P.card : ℝ) * (80 * (B.card : ℝ) * r ^ 12 + 512 * r ^ 8) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  -- Chebyshev step: μ ≥ 4 ⇒ Y f ≤ 1 implies (Y f - μ)² ≥ μ² / 4
  have hμ_ge4 : 4 ≤ μ := by
    dsimp [μ, r]
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hM_posR 8)]
    exact_mod_cast hP_large
  have hcheb : (μ ^ 2 / 4) *
      ((((Finset.univ : Finset Ω).filter (fun f => Y f ≤ 1)).card : ℝ) / (Fintype.card Ω : ℝ)) ≤
      (∑ f : Ω, (Y f - μ) ^ 2) / (Fintype.card Ω : ℝ) := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hΩ_pos]
    calc
      μ ^ 2 / 4 * (((Finset.univ : Finset Ω).filter (fun f => Y f ≤ 1)).card : ℝ)
          = ∑ _f ∈ (Finset.univ : Finset Ω).filter (fun f => Y f ≤ 1), (μ ^ 2 / 4) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ (Finset.univ : Finset Ω).filter (fun f => Y f ≤ 1), (Y f - μ) ^ 2 := by
            refine Finset.sum_le_sum fun f hf => ?_
            have hle1 : Y f ≤ 1 := (Finset.mem_filter.mp hf).2
            have hdiff1 : 0 ≤ (μ - Y f) - μ / 2 := by linarith
            have hdiff2 : 0 ≤ (μ - Y f) + μ / 2 := by linarith
            nlinarith [mul_nonneg hdiff1 hdiff2]
      _ ≤ ∑ f : Ω, (Y f - μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg (fun f => sq_nonneg _)
  -- Combine Chebyshev with hVar_le and hVar_budget
  have hbudgetR : 256 * (80 * (B.card : ℝ) * (M : ℝ) ^ 4 + 512 * (M : ℝ) ^ 8) ≤ (P.card : ℝ) := by
    exact_mod_cast hVar_budget
  have hVar_vs_μ : (P.card : ℝ) * (80 * (B.card : ℝ) * r ^ 12 + 512 * r ^ 8) ≤ μ ^ 2 / 256 := by
    have hP0 : (0 : ℝ) ≤ (P.card : ℝ) := Nat.cast_nonneg _
    have hM16 : (0 : ℝ) < (M : ℝ) ^ 16 := pow_pos hM_posR 16
    have hr12 : r ^ 12 = (M : ℝ) ^ 4 / (M : ℝ) ^ 16 := by
      dsimp [r]; field_simp [hM_posR.ne']
    have hr8 : r ^ 8 = (M : ℝ) ^ 8 / (M : ℝ) ^ 16 := by
      dsimp [r]; field_simp [hM_posR.ne']
    have hμ2 : μ ^ 2 = (P.card : ℝ) ^ 2 / (M : ℝ) ^ 16 := by
      dsimp [μ, r]; field_simp [hM_posR.ne']
    rw [hr12, hr8, hμ2]
    have hstep := mul_le_mul_of_nonneg_left hbudgetR hP0
    rw [div_div, le_div_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) ^ 16 * 256)]
    have hcalc : (P.card : ℝ) * (80 * (B.card : ℝ) * ((M : ℝ) ^ 4 / (M : ℝ) ^ 16) +
        512 * ((M : ℝ) ^ 8 / (M : ℝ) ^ 16)) * ((M : ℝ) ^ 16 * 256) =
        (P.card : ℝ) * (256 * (80 * (B.card : ℝ) * (M : ℝ) ^ 4 + 512 * (M : ℝ) ^ 8)) := by
      field_simp [hM_posR.ne']
    rw [hcalc]
    linarith [show (P.card : ℝ) * (P.card : ℝ) = (P.card : ℝ) ^ 2 by ring]
  have hμ2_pos : (0 : ℝ) < μ ^ 2 := by nlinarith
  have hcomb : (μ ^ 2 / 4) *
      ((((Finset.univ : Finset Ω).filter (fun f => Y f ≤ 1)).card : ℝ) / (Fintype.card Ω : ℝ)) ≤
      (μ ^ 2 / 4) * (1 / 64) := by
    have h1 := hcheb.trans (hVar_le.trans hVar_vs_μ)
    linarith
  exact le_of_mul_le_mul_left hcomb (by positivity)

/- ### Part 6: Main theorem -/

theorem main_proof : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R3.H1 := by
  intro s C hs
  let D : ℕ := 2 ^ 22 * s * (C + 1)
  let K : ℕ := D ^ 2
  let E : ℕ := 4 ^ 8 * 256 * K * C ^ 4
  refine ⟨K, E, ?_⟩
  intro T B hn cap hB_cap hTB F hF hF_dense
  let n := T.card
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have hn_ge_K : K ≤ n := hn
  have hn_pos : 0 < n := lt_of_lt_of_le hK_pos hn_ge_K
  -- B is nonempty since T is nonempty and T ⊆ close B
  have hB_pos : 1 ≤ B.card := by
    by_contra h0
    have hB_empty : B = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨q, hqT⟩ := Finset.card_pos.mp hn_pos
    have hq_close := hTB hqT
    rw [hB_empty] at hq_close
    rcases hq_close with h1 | ⟨a, ha, _⟩
    · simp at h1
    · simp at ha
  have hF_pos : 0 < F.card := by
    by_contra h0
    have hF0 : F.card = 0 := by omega
    rw [hF0, mul_zero] at hF_dense
    exact absurd hF_dense (not_le.mpr (pow_pos hn_pos 2))
  -- Choose maximal M with K * M^8 ≤ n (as an opaque variable so tactics do not unfold Finset.max')
  have hex_M : ∃ M : ℕ, 1 ≤ M ∧ K * M ^ 8 ≤ n ∧ n < K * (M + 1) ^ 8 := by
    let MS := (Finset.range (n + 1)).filter (fun m => K * m ^ 8 ≤ n)
    have h1MS : 1 ∈ MS :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simpa using hn_ge_K⟩
    let M₀ := MS.max' ⟨1, h1MS⟩
    refine ⟨M₀, Finset.le_max' MS 1 h1MS,
      (Finset.mem_filter.mp (Finset.max'_mem MS ⟨1, h1MS⟩)).2, ?_⟩
    by_contra hle
    push Not at hle
    have hM1_le_n : M₀ + 1 ≤ n := by
      have h1 : M₀ + 1 ≤ (M₀ + 1) ^ 8 := Nat.le_self_pow (by decide) _
      have h2 : (M₀ + 1) ^ 8 ≤ K * (M₀ + 1) ^ 8 := Nat.le_mul_of_pos_left _ hK_pos
      omega
    have hM1_mem : M₀ + 1 ∈ MS := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
    have := Finset.le_max' MS (M₀ + 1) hM1_mem
    omega
  obtain ⟨M, hM_ge1, hKM8_le, hn_lt_succ⟩ := hex_M
  have hM_pos : 0 < M := by omega
  have hn_lt_256 : n < 256 * K * M ^ 8 := by
    have h1 : (M + 1) ^ 8 ≤ (2 * M) ^ 8 := Nat.pow_le_pow_left (by omega) 8
    have h2 : (2 * M) ^ 8 = 256 * M ^ 8 := by ring
    have h3 : K * (M + 1) ^ 8 ≤ K * (256 * M ^ 8) := Nat.mul_le_mul_left K (h2 ▸ h1)
    linarith
  -- Key pure-Nat scaling bounds from K = (2^22 * s * (C + 1))^2 and K * M^8 ≤ n
  have hBM4_le : B.card * M ^ 4 * (2 ^ 22 * s) ≤ n := by
    have hsq : (B.card * M ^ 4 * (2 ^ 22 * s)) ^ 2 * (C + 1) ^ 2 ≤ n ^ 2 * (C + 1) ^ 2 := by
      have hid : (B.card * M ^ 4 * (2 ^ 22 * s)) ^ 2 * (C + 1) ^ 2 =
          B.card ^ 2 * (K * M ^ 8) := by
        dsimp [K, D]; ring
      rw [hid]
      have h1 : B.card ^ 2 * (K * M ^ 8) ≤ (C * n) * n := Nat.mul_le_mul hB_cap hKM8_le
      have h2 : C ≤ (C + 1) ^ 2 := by nlinarith
      calc
        B.card ^ 2 * (K * M ^ 8) ≤ C * n ^ 2 := by linarith
        _ ≤ (C + 1) ^ 2 * n ^ 2 := Nat.mul_le_mul_right _ h2
        _ = n ^ 2 * (C + 1) ^ 2 := by ring
    have hsq' : (B.card * M ^ 4 * (2 ^ 22 * s)) ^ 2 ≤ n ^ 2 :=
      Nat.le_of_mul_le_mul_right hsq (by positivity)
    nlinarith
  have hM8_le : M ^ 8 * (2 ^ 22 * s) ≤ n := by
    have hle : 2 ^ 22 * s ≤ K := by
      have h1 : 2 ^ 22 * s ≤ D := by dsimp [D]; nlinarith
      have h2 : D ≤ D ^ 2 := Nat.le_self_pow (by decide) D
      exact h1.trans h2
    calc
      M ^ 8 * (2 ^ 22 * s) = (2 ^ 22 * s) * M ^ 8 := mul_comm _ _
      _ ≤ K * M ^ 8 := Nat.mul_le_mul_right _ hle
      _ ≤ n := hKM8_le
  -- Step 1: High-degree pruning
  let pencil : ℝ² → Finset (AffineSubspace ℝ ℝ²) := fun p => F.filter (fun L => p ∈ L)
  let T_low := T.filter (fun p => 16 * s * (pencil p).card < n)
  let F_good := F.filter (fun L => ∀ p ∈ T, p ∈ L → n ≤ 16 * s * (pencil p).card)
  have hF_good_sub : F_good ⊆ F := Finset.filter_subset _ _
  have hF_drop : 16 * (F \ F_good).card ≤ F.card := by
    have hcov : F \ F_good ⊆ T_low.biUnion pencil := by
      intro L hL
      obtain ⟨hLF, hnot⟩ := Finset.mem_sdiff.mp hL
      have hex : ∃ p ∈ T, p ∈ L ∧ 16 * s * (pencil p).card < n := by
        by_contra! hall
        exact hnot (Finset.mem_filter.mpr ⟨hLF, hall⟩)
      obtain ⟨p, hpT, hpL, hlow⟩ := hex
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpT, hlow⟩,
        Finset.mem_filter.mpr ⟨hLF, hpL⟩⟩
    have h1 : 16 * s * (F \ F_good).card ≤ s * F.card := by
      calc
        16 * s * (F \ F_good).card ≤ 16 * s * (T_low.biUnion pencil).card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card hcov)
        _ ≤ 16 * s * ∑ p ∈ T_low, (pencil p).card :=
            Nat.mul_le_mul_left _ Finset.card_biUnion_le
        _ = ∑ p ∈ T_low, (16 * s * (pencil p).card) := Finset.mul_sum _ _ _
        _ ≤ ∑ _p ∈ T_low, n := Finset.sum_le_sum fun p hp => (Finset.mem_filter.mp hp).2.le
        _ = T_low.card * n := by simp
        _ ≤ n * n := Nat.mul_le_mul_right n (Finset.card_le_card (Finset.filter_subset _ _))
        _ = n ^ 2 := by ring
        _ ≤ s * F.card := hF_dense
    exact Nat.le_of_mul_le_mul_right (by linarith : 16 * (F \ F_good).card * s ≤ F.card * s) hs
  -- Step 2: Point witnesses W and pencil line pairs (xL, yL)
  obtain ⟨W, hW⟩ := exists_point_witness T B hTB
  let xyP : ℝ² → (AffineSubspace ℝ ℝ² → ℝ²) × (AffineSubspace ℝ ℝ² → ℝ²) :=
    fun p => if h : p ∈ T then
      ((exists_line_pair T F hF p h).choose, (exists_line_pair T F hF p h).choose_spec.choose)
    else (fun _ => p, fun _ => p)
  have hxyP : ∀ p, p ∈ T → ∀ L ∈ pencil p,
      (xyP p).1 L ∈ T ∧ (xyP p).2 L ∈ T ∧ (xyP p).1 L ∈ L ∧ (xyP p).2 L ∈ L ∧
      (xyP p).1 L ≠ p ∧ (xyP p).2 L ≠ p ∧ (xyP p).1 L ≠ (xyP p).2 L := by
    intro p hp
    dsimp only [xyP]
    rw [dif_pos hp]
    exact (exists_line_pair T F hF p hp).choose_spec.choose_spec
  let xL : ℝ² → AffineSubspace ℝ ℝ² → ℝ² := fun p => (xyP p).1
  let yL : ℝ² → AffineSubspace ℝ ℝ² → ℝ² := fun p => (xyP p).2
  let U : ℝ² → AffineSubspace ℝ ℝ² → Finset ℝ² := fun p L => W (xL p L) ∪ W (yL p L)
  -- Weighted count Y p f for each point p
  let Ω := SampleSpace B M
  let r : ℝ := (M : ℝ)⁻¹
  let Y : ℝ² → Ω → ℝ := fun p f =>
    ∑ L ∈ pencil p, if U p L ⊆ sampledSet B hM_pos f then r ^ (8 - (U p L).card) else 0
  -- Step 3: For every high-degree p ∈ T, P(Y p ≤ 1) ≤ 1/64
  have hpoint_bad : ∀ p ∈ T, n ≤ 16 * s * (pencil p).card →
      (((Finset.univ : Finset Ω).filter (fun f => Y p f ≤ 1)).card : ℝ) /
        (Fintype.card Ω : ℝ) ≤ 1 / 64 := by
    intro p hpT hdeg
    have hxy := hxyP p hpT
    have hU_sub : ∀ L ∈ pencil p, U p L ⊆ B := fun L hL =>
      Finset.union_subset (hW _ (hxy L hL).1).1 (hW _ (hxy L hL).2.1).1
    have hU_le : ∀ L ∈ pencil p, (U p L).card ≤ 8 := fun L hL => by
      dsimp only [U, xL, yL]
      have h1 := Finset.card_union_le (W ((xyP p).1 L)) (W ((xyP p).2 L))
      have h2 := (hW _ (hxy L hL).1).2.2.1
      have h3 := (hW _ (hxy L hL).2.1).2.2.1
      omega
    have hN1 : ∀ L₁ ∈ pencil p,
        ((pencil p).filter (fun L₂ => (U p L₁ ∩ U p L₂).Nonempty)).card ≤ 80 * B.card :=
      fun L₁ hL₁ => overlap_count_ge_one T B hB_pos cap F hF W (fun q hq => (hW q hq).2.2.2.2.1)
        p (xL p) (yL p) (fun L hL => ⟨(hxy L hL).1, (hxy L hL).2.1, (hxy L hL).2.2.1,
          (hxy L hL).2.2.2.1, (hxy L hL).2.2.2.2.1, (hxy L hL).2.2.2.2.2.1⟩)
        (U p) (fun _ => rfl) hU_le L₁ hL₁
    have hN5 : ∀ L₁ ∈ pencil p,
        ((pencil p).filter (fun L₂ => 5 ≤ (U p L₁ ∩ U p L₂).card)).card ≤ 512 :=
      fun L₁ hL₁ => overlap_count_ge_five T cap F hF W (fun q hq => (hW q hq).2.2.2.2.2)
        p (xL p) (yL p) (fun L hL => ⟨(hxy L hL).1, (hxy L hL).2.1, (hxy L hL).2.2.1,
          (hxy L hL).2.2.2.1, (hxy L hL).2.2.2.2.1, (hxy L hL).2.2.2.2.2.1⟩)
        (U p) (fun _ => rfl) hU_le L₁ hL₁
    have hP_large : 4 * M ^ 8 ≤ (pencil p).card := by
      have h1 : 16 * s * (4 * M ^ 8) ≤ n := by
        have : 16 * s * (4 * M ^ 8) ≤ M ^ 8 * (2 ^ 22 * s) := by nlinarith
        exact this.trans hM8_le
      have h2 : 16 * s * (4 * M ^ 8) ≤ 16 * s * (pencil p).card := h1.trans hdeg
      exact Nat.le_of_mul_le_mul_left h2 (by omega)
    have hVar_budget : 256 * (80 * B.card * M ^ 4 + 512 * M ^ 8) ≤ (pencil p).card := by
      have h1 : 16 * s * (256 * (80 * B.card * M ^ 4 + 512 * M ^ 8)) ≤ n := by
        have hpart1 : 16 * s * (256 * (80 * B.card * M ^ 4)) * 2 ≤ n := by
          have hle : 16 * s * (256 * (80 * B.card * M ^ 4)) * 2 ≤ B.card * M ^ 4 * (2 ^ 22 * s) := by
            calc
              16 * s * (256 * (80 * B.card * M ^ 4)) * 2
                  = B.card * M ^ 4 * (16 * 256 * 80 * 2 * s) := by ring
              _ ≤ B.card * M ^ 4 * (2 ^ 22 * s) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right s (by decide))
          exact hle.trans hBM4_le
        have hpart2 : 16 * s * (256 * (512 * M ^ 8)) * 2 ≤ n := by
          have hle : 16 * s * (256 * (512 * M ^ 8)) * 2 ≤ M ^ 8 * (2 ^ 22 * s) := by
            calc
              16 * s * (256 * (512 * M ^ 8)) * 2
                  = M ^ 8 * (16 * 256 * 512 * 2 * s) := by ring
              _ ≤ M ^ 8 * (2 ^ 22 * s) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right s (by decide))
          exact hle.trans hM8_le
        have hsum : 16 * s * (256 * (80 * B.card * M ^ 4 + 512 * M ^ 8)) =
            16 * s * (256 * (80 * B.card * M ^ 4)) + 16 * s * (256 * (512 * M ^ 8)) := by ring
        omega
      exact Nat.le_of_mul_le_mul_left (h1.trans hdeg) (by omega)
    exact bad_point_prob_bound B hM_pos (pencil p) (U p) hU_sub hU_le hN1 hN5
      hP_large hVar_budget
  -- Step 4: Expected number of bad lines in F_good is at most |F| / 16
  let badLines : Ω → Finset (AffineSubspace ℝ ℝ²) :=
    fun f => F_good.filter (fun L => ∃ p ∈ T, p ∈ L ∧ Y p f ≤ 1)
  have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    have : 0 < Fintype.card Ω := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos hM_pos _
    exact_mod_cast this
  have hEbad : (∑ f : Ω, ((badLines f).card : ℝ)) / (Fintype.card Ω : ℝ) ≤ (F.card : ℝ) / 16 := by
    have hcard_eq : ∀ f : Ω,
        ((badLines f).card : ℝ) =
          ∑ L ∈ F_good, if ∃ p ∈ T, p ∈ L ∧ Y p f ≤ 1 then (1 : ℝ) else 0 := by
      intro f
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hcard_eq]
    rw [Finset.sum_comm, Finset.sum_div]
    have hperL : ∀ L ∈ F_good,
        (∑ f : Ω, if ∃ p ∈ T, p ∈ L ∧ Y p f ≤ 1 then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ) ≤
          1 / 16 := by
      intro L hL
      have hLF : L ∈ F := (Finset.mem_filter.mp hL).1
      have hhigh : ∀ p ∈ T, p ∈ L → n ≤ 16 * s * (pencil p).card := (Finset.mem_filter.mp hL).2
      have hunion : (Finset.univ : Finset Ω).filter (fun f => ∃ p ∈ T, p ∈ L ∧ Y p f ≤ 1) ⊆
          (T.filter (fun p => p ∈ L)).biUnion
            (fun p => (Finset.univ : Finset Ω).filter (fun f => Y p f ≤ 1)) := by
        intro f hf
        obtain ⟨p, hpT, hpL, hY⟩ := (Finset.mem_filter.mp hf).2
        exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨hpT, hpL⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ f, hY⟩⟩
      have hcnt_le :
          ((Finset.univ : Finset Ω).filter (fun f => ∃ p ∈ T, p ∈ L ∧ Y p f ≤ 1)).card ≤
            ∑ p ∈ T.filter (fun p => p ∈ L),
              ((Finset.univ : Finset Ω).filter (fun f => Y p f ≤ 1)).card :=
        (Finset.card_le_card hunion).trans Finset.card_biUnion_le
      have hcnt_leR :
          (((Finset.univ : Finset Ω).filter (fun f => ∃ p ∈ T, p ∈ L ∧ Y p f ≤ 1)).card : ℝ) ≤
            ∑ p ∈ T.filter (fun p => p ∈ L),
              (((Finset.univ : Finset Ω).filter (fun f => Y p f ≤ 1)).card : ℝ) := by
        exact_mod_cast hcnt_le
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      calc
        (((Finset.univ : Finset Ω).filter (fun f => ∃ p ∈ T, p ∈ L ∧ Y p f ≤ 1)).card : ℝ) /
            (Fintype.card Ω : ℝ)
            ≤ (∑ p ∈ T.filter (fun p => p ∈ L),
                (((Finset.univ : Finset Ω).filter (fun f => Y p f ≤ 1)).card : ℝ)) /
                (Fintype.card Ω : ℝ) := div_le_div_of_nonneg_right hcnt_leR hΩ_pos.le
        _ = ∑ p ∈ T.filter (fun p => p ∈ L),
              (((Finset.univ : Finset Ω).filter (fun f => Y p f ≤ 1)).card : ℝ) /
                (Fintype.card Ω : ℝ) := Finset.sum_div _ _ _
        _ ≤ ∑ _p ∈ T.filter (fun p => p ∈ L), (1 / 64 : ℝ) := by
              refine Finset.sum_le_sum fun p hp => ?_
              obtain ⟨hpT, hpL⟩ := Finset.mem_filter.mp hp
              exact hpoint_bad p hpT (hhigh p hpT hpL)
        _ = ((T.filter (fun p => p ∈ L)).card : ℝ) * (1 / 64 : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ = 1 / 16 := by
              rw [four_points (hF L hLF)]
              norm_num
    calc
      ∑ L ∈ F_good,
          (∑ f : Ω, if ∃ p ∈ T, p ∈ L ∧ Y p f ≤ 1 then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ)
          ≤ ∑ _L ∈ F_good, (1 / 16 : ℝ) := Finset.sum_le_sum hperL
      _ = (F_good.card : ℝ) / 16 := by simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ (F.card : ℝ) / 16 := by
            have hle : (F_good.card : ℝ) ≤ (F.card : ℝ) := by
              exact_mod_cast Finset.card_le_card hF_good_sub
            linarith
  -- Step 5: Single averaging score < 1 yields a deterministic witness f : Ω
  have hB_posR : (0 : ℝ) < (B.card : ℝ) := by exact_mod_cast hB_pos
  have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hr_pos : 0 < r := inv_pos.mpr hM_posR
  have hF_posR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hF_pos
  let score : Ω → ℝ := fun f =>
    ((sampledSet B hM_pos f).card : ℝ) / (4 * (B.card : ℝ) * r) +
      4 * ((badLines f).card : ℝ) / (F.card : ℝ)
  have hEscore : (∑ f : Ω, score f) / (Fintype.card Ω : ℝ) ≤ 1 / 2 := by
    dsimp [score]
    rw [Finset.sum_add_distrib, add_div]
    have h1 : (∑ f : Ω, ((sampledSet B hM_pos f).card : ℝ) / (4 * (B.card : ℝ) * r)) /
        (Fintype.card Ω : ℝ) = 1 / 4 := by
      rw [← Finset.sum_div, div_right_comm, expect_card_sampledSet B hM_pos]
      change (B.card : ℝ) * r / (4 * (B.card : ℝ) * r) = 1 / 4
      field_simp [hB_posR.ne', hr_pos.ne']
    have h2 : (∑ f : Ω, 4 * ((badLines f).card : ℝ) / (F.card : ℝ)) / (Fintype.card Ω : ℝ) ≤
        1 / 4 := by
      rw [← Finset.sum_div, ← Finset.mul_sum, div_right_comm, mul_div_assoc]
      have h3 := mul_le_mul_of_nonneg_left hEbad (by norm_num : (0 : ℝ) ≤ 4)
      have h4 : 4 * ((F.card : ℝ) / 16) / (F.card : ℝ) = 1 / 4 := by
        field_simp [hF_posR.ne']
        ring
      calc
        4 * ((∑ f : Ω, ((badLines f).card : ℝ)) / (Fintype.card Ω : ℝ)) / (F.card : ℝ)
            ≤ 4 * ((F.card : ℝ) / 16) / (F.card : ℝ) := div_le_div_of_nonneg_right h3 hF_posR.le
        _ = 1 / 4 := h4
    linarith
  have hex_f : ∃ f : Ω, score f < 1 := by
    by_contra! hall
    have hsum_ge : (Fintype.card Ω : ℝ) ≤ ∑ f : Ω, score f := by
      calc
        (Fintype.card Ω : ℝ) = ∑ _f : Ω, (1 : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        _ ≤ ∑ f : Ω, score f := Finset.sum_le_sum (fun f _ => hall f)
    have hdiv_ge : 1 ≤ (∑ f : Ω, score f) / (Fintype.card Ω : ℝ) :=
      (one_le_div hΩ_pos).mpr hsum_ge
    linarith
  obtain ⟨f, hf_score⟩ := hex_f
  have h4Br_pos : 0 < 4 * (B.card : ℝ) * r := mul_pos (mul_pos (by norm_num) hB_posR) hr_pos
  have hterm1_nonneg : 0 ≤ ((sampledSet B hM_pos f).card : ℝ) / (4 * (B.card : ℝ) * r) :=
    div_nonneg (Nat.cast_nonneg _) h4Br_pos.le
  have hterm2_nonneg : 0 ≤ 4 * ((badLines f).card : ℝ) / (F.card : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hF_posR.le
  have hA_lt : ((sampledSet B hM_pos f).card : ℝ) / (4 * (B.card : ℝ) * r) < 1 := by
    dsimp [score] at hf_score; linarith
  have hbad_lt : 4 * ((badLines f).card : ℝ) / (F.card : ℝ) < 1 := by
    dsimp [score] at hf_score; linarith
  -- Verify |A|^8 ≤ E * n^3
  let A := sampledSet B hM_pos f
  have hA_sub : A ⊆ B := sampledSet_subset B hM_pos f
  have hMA_le : M * A.card ≤ 4 * B.card := by
    have h1 : (A.card : ℝ) < 4 * (B.card : ℝ) * (M : ℝ)⁻¹ :=
      (div_lt_one h4Br_pos).mp hA_lt
    have h2 : (M : ℝ) * (A.card : ℝ) < 4 * (B.card : ℝ) := by
      have := mul_lt_mul_of_pos_right h1 hM_posR
      rw [mul_assoc, inv_mul_cancel₀ hM_posR.ne', mul_one, mul_comm] at this
      exact this
    exact_mod_cast h2.le
  have hA8_le : A.card ^ 8 ≤ E * n ^ 3 := by
    have h1 : (M * A.card) ^ 8 ≤ (4 * B.card) ^ 8 := Nat.pow_le_pow_left hMA_le 8
    have hB8 : B.card ^ 8 ≤ C ^ 4 * n ^ 4 := by
      have := Nat.pow_le_pow_left hB_cap 4
      calc
        B.card ^ 8 = (B.card ^ 2) ^ 4 := by ring
        _ ≤ (C * n) ^ 4 := this
        _ = C ^ 4 * n ^ 4 := by ring
    have h2 : M ^ 8 * A.card ^ 8 ≤ 4 ^ 8 * C ^ 4 * n ^ 4 := by
      calc
        M ^ 8 * A.card ^ 8 = (M * A.card) ^ 8 := by ring
        _ ≤ (4 * B.card) ^ 8 := h1
        _ = 4 ^ 8 * B.card ^ 8 := by ring
        _ ≤ 4 ^ 8 * (C ^ 4 * n ^ 4) := Nat.mul_le_mul_left _ hB8
        _ = 4 ^ 8 * C ^ 4 * n ^ 4 := by ring
    have h3 : n * A.card ^ 8 ≤ E * n ^ 4 := by
      calc
        n * A.card ^ 8 ≤ (256 * K * M ^ 8) * A.card ^ 8 := Nat.mul_le_mul_right _ hn_lt_256.le
        _ = 256 * K * (M ^ 8 * A.card ^ 8) := by ring
        _ ≤ 256 * K * (4 ^ 8 * C ^ 4 * n ^ 4) := Nat.mul_le_mul_left _ h2
        _ = E * n ^ 4 := by dsimp [E]; ring
    exact Nat.le_of_mul_le_mul_left (by
      calc n * A.card ^ 8 ≤ E * n ^ 4 := h3
        _ = n * (E * n ^ 3) := by ring) hn_pos
  -- Verify G := F_good \ badLines f has |F| ≤ 2 |G| and two-round recovery
  let G := F_good \ badLines f
  have hG_sub : G ⊆ F := Finset.sdiff_subset.trans hF_good_sub
  have hbad_nat : 4 * (badLines f).card < F.card := by
    have h1 : 4 * ((badLines f).card : ℝ) < (F.card : ℝ) := (div_lt_one hF_posR).mp hbad_lt
    exact_mod_cast h1
  have hF_le_2G : F.card ≤ 2 * G.card := by
    have h1 : (F \ F_good).card + F_good.card = F.card := Finset.card_sdiff_add_card_eq_card hF_good_sub
    have h2 : G.card + (badLines f).card = F_good.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  refine ⟨A, hA_sub, hA8_le, G, hG_sub, hF_le_2G, ?_⟩
  intro L hLG p hpT hpL
  obtain ⟨hLFg, hLnotbad⟩ := Finset.mem_sdiff.mp hLG
  have hY_gt1 : 1 < Y p f := by
    by_contra! hle1
    exact hLnotbad (Finset.mem_filter.mpr ⟨hLFg, ⟨p, hpT, hpL, hle1⟩⟩)
  -- Since each weight r^(8 - |U p L'|) ≤ 1, at least 2 lines in pencil p have U p L' ⊆ A
  have hr_le1 : r ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hM_ge1)
  have hY_le_cnt : Y p f ≤ (((pencil p).filter (fun L' => U p L' ⊆ A)).card : ℝ) := by
    dsimp [Y]
    calc
      ∑ L' ∈ pencil p, (if U p L' ⊆ A then r ^ (8 - (U p L').card) else 0)
          ≤ ∑ L' ∈ pencil p, (if U p L' ⊆ A then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun L' _ => ?_
            split_ifs
            · exact pow_le_one₀ hr_pos.le hr_le1
            · exact le_refl 0
      _ = (((pencil p).filter (fun L' => U p L' ⊆ A)).card : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcnt_gt1 : 1 < ((pencil p).filter (fun L' => U p L' ⊆ A)).card := by
    have hR : (1 : ℝ) < (((pencil p).filter (fun L' => U p L' ⊆ A)).card : ℝ) :=
      lt_of_lt_of_le hY_gt1 hY_le_cnt
    exact_mod_cast hR
  obtain ⟨L₁, hL₁, L₂, hL₂, hL12⟩ := Finset.one_lt_card.mp hcnt_gt1
  obtain ⟨hL₁P, hU₁A⟩ := Finset.mem_filter.mp hL₁
  obtain ⟨hL₂P, hU₂A⟩ := Finset.mem_filter.mp hL₂
  have hxy := hxyP p hpT
  have h1 := hxy L₁ hL₁P
  have h2 := hxy L₂ hL₂P
  have hx1 : xL p L₁ ∈ closeSet (A : Set ℝ²) :=
    (hW _ h1.1).2.2.2.1 (A : Set ℝ²) (Finset.coe_subset.mpr (Finset.subset_union_left.trans hU₁A))
  have hy1 : yL p L₁ ∈ closeSet (A : Set ℝ²) :=
    (hW _ h1.2.1).2.2.2.1 (A : Set ℝ²) (Finset.coe_subset.mpr (Finset.subset_union_right.trans hU₁A))
  have hx2 : xL p L₂ ∈ closeSet (A : Set ℝ²) :=
    (hW _ h2.1).2.2.2.1 (A : Set ℝ²) (Finset.coe_subset.mpr (Finset.subset_union_left.trans hU₂A))
  have hy2 : yL p L₂ ∈ closeSet (A : Set ℝ²) :=
    (hW _ h2.2.1).2.2.2.1 (A : Set ℝ²) (Finset.coe_subset.mpr (Finset.subset_union_right.trans hU₂A))
  have hline1 : line[ℝ, xL p L₁, yL p L₁] = L₁ :=
    line_through (hF L₁ (Finset.mem_filter.mp hL₁P).1) h1.2.2.1 h1.2.2.2.1 h1.2.2.2.2.2.2
  have hline2 : line[ℝ, xL p L₂, yL p L₂] = L₂ :=
    line_through (hF L₂ (Finset.mem_filter.mp hL₂P).1) h2.2.2.1 h2.2.2.2.1 h2.2.2.2.2.2.2
  right
  exact ⟨xL p L₁, hx1, yL p L₁, hy1, xL p L₂, hx2, yL p L₂, hy2,
    h1.2.2.2.2.2.2, h2.2.2.2.2.2.2,
    by rw [hline1, hline2]; exact hL12,
    by rw [hline1]; exact (Finset.mem_filter.mp hL₁P).2,
    by rw [hline2]; exact (Finset.mem_filter.mp hL₂P).2⟩

end Erdos101TwoRoundSampling

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R11_H2_R1_H2_R3.H1 :=
  Erdos101TwoRoundSampling.main_proof
