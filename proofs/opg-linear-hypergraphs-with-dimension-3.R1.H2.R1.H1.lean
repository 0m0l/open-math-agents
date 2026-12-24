import OMAReductions.R_opg_linear_hypergraphs_with_dimension_3_R1_H2_R1

/-!
# Triangle Contact Representation for Rank-≤2 Linear Hypergraphs of Incidence Dimension ≤3

Proves `OMA.R_opg_linear_hypergraphs_with_dimension_3_R1_H2_R1.H1`.

Given a finite linear hypergraph `H` whose hyperedges all have cardinality at most `2` and whose
incidence poset has order dimension at most `3`, we construct an intersection representation of `H`
by filled nondegenerate triangles in the plane with no triple intersections and exact edge witnesses.

## Proof outline
1. **3-realizer Pareto canonical ordering:** Order the `m` vertices of `H` by increasing third
   coordinate `z = rank 2`. Because vertices are pairwise incomparable in the three linear
   extensions `(x, y, z)`, no earlier vertex dominates a later vertex `k` in `(x, y)`. The 2D
   Pareto frontier `P(k) = {u < k | k ≤ death u}` (where `death u` is the first `j > u` with
   `x j < x u ∧ y j < y u`, or `m` if none) splits at step `k` into `Lset k` (`x u < x k`),
   `Mset k` (`death u = k`), and `Rset k` (`y u < y k`). Every neighbor `u < k` of `k` must be
   either the `x`-maximal element `wL` of `Lset k`, an element of `Mset k`, or the `x`-minimal
   element `wR` of `Rset k`.
2. **Explicit triangle contact construction:** Assign vertex `u` the filled upward triangle
   with horizontal base `[L u, R u] × {u}` and apex `(X u, top u)` where `X u = (L u + R u) / 2`
   and `top u = death u` if `u` is adjacent to `death u`, else `death u - 1/2`. Because the left
   slanted side moves strictly right and the right slanted side moves strictly left as `y`
   increases, maintaining `x u < x w → rr u (k - 1/2) < ell w (k - 1/2)` on `P(k)` yields exact
   pairwise contacts at height `max(i, j)` precisely for edges of `H`, no triple intersections,
   and an interior private point `(X u, u + 1/4)` for each vertex (covering singleton edges and
   ensuring injectivity).

## Attribution
* W. Schnyder, *Planar graphs and poset dimension*, Order 5 (1989), 323–343.
* H. de Fraysseix, P. Ossona de Mendez, and P. Rosenstiehl, *On triangle contact graphs*,
  Combinatorics, Probability and Computing 3 (1994), 233–246; and *Representation of Planar
  Hypergraphs by Contacts of Triangles*, Graph Drawing 2007, LNCS 4875, pp. 125–136.
* Upstream reductions `opg-linear-hypergraphs-with-dimension-3.R1` and `R1.H2.R1`.
-/

namespace OpgDim3Rank2Proof

open Finset Set
open OMA.S_opg_linear_hypergraphs_with_dimension_3
open scoped Classical

/-! ### Section 1: Filled Upward Triangles and Horizontal Slices -/

private noncomputable def ell (L R bot top y : ℝ) : ℝ :=
  L + (y - bot) / (top - bot) * ((L + R) / 2 - L)

private noncomputable def rr (L R bot top y : ℝ) : ℝ :=
  R + (y - bot) / (top - bot) * ((L + R) / 2 - R)

private noncomputable def triVerts (L R bot top : ℝ) : Fin 3 → Plane :=
  ![(L, bot), (R, bot), ((L + R) / 2, top)]

private noncomputable def triSet (L R bot top : ℝ) : Set Plane :=
  convexHull ℝ (Set.range (triVerts L R bot top))

private lemma ell_bot (L R bot top : ℝ) : ell L R bot top bot = L := by
  simp [ell]

private lemma rr_bot (L R bot top : ℝ) : rr L R bot top bot = R := by
  simp [rr]

private lemma ell_top {L R bot top : ℝ} (hbt : bot < top) :
    ell L R bot top top = (L + R) / 2 := by
  have hne : top - bot ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbt)
  unfold ell
  rw [div_self hne, one_mul]
  ring

private lemma rr_top {L R bot top : ℝ} (hbt : bot < top) :
    rr L R bot top top = (L + R) / 2 := by
  have hne : top - bot ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbt)
  unfold rr
  rw [div_self hne, one_mul]
  ring

private lemma ell_strictMono {L R bot top y₁ y₂ : ℝ} (hLR : L < R) (hbt : bot < top) (hy : y₁ < y₂) :
    ell L R bot top y₁ < ell L R bot top y₂ := by
  unfold ell
  have hpos1 : 0 < top - bot := sub_pos.mpr hbt
  have hpos2 : 0 < (L + R) / 2 - L := by linarith
  have hdiv : (y₁ - bot) / (top - bot) < (y₂ - bot) / (top - bot) :=
    div_lt_div_of_pos_right (by linarith) hpos1
  nlinarith

private lemma ell_mono {L R bot top y₁ y₂ : ℝ} (hLR : L < R) (hbt : bot < top) (hy : y₁ ≤ y₂) :
    ell L R bot top y₁ ≤ ell L R bot top y₂ := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (ell_strictMono hLR hbt hlt)

private lemma rr_strictAnti {L R bot top y₁ y₂ : ℝ} (hLR : L < R) (hbt : bot < top) (hy : y₁ < y₂) :
    rr L R bot top y₂ < rr L R bot top y₁ := by
  unfold rr
  have hpos1 : 0 < top - bot := sub_pos.mpr hbt
  have hneg2 : (L + R) / 2 - R < 0 := by linarith
  have hdiv : (y₁ - bot) / (top - bot) < (y₂ - bot) / (top - bot) :=
    div_lt_div_of_pos_right (by linarith) hpos1
  nlinarith

private lemma rr_anti {L R bot top y₁ y₂ : ℝ} (hLR : L < R) (hbt : bot < top) (hy : y₁ ≤ y₂) :
    rr L R bot top y₂ ≤ rr L R bot top y₁ := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (rr_strictAnti hLR hbt hlt)

private lemma ell_le_mid {L R bot top y : ℝ} (hLR : L < R) (hbt : bot < top) (hy : y ≤ top) :
    ell L R bot top y ≤ (L + R) / 2 := by
  simpa only [ell_top hbt] using ell_mono hLR hbt hy

private lemma mid_le_rr {L R bot top y : ℝ} (hLR : L < R) (hbt : bot < top) (hy : y ≤ top) :
    (L + R) / 2 ≤ rr L R bot top y := by
  simpa only [rr_top hbt] using rr_anti hLR hbt hy

private lemma triVerts_affineIndep {L R bot top : ℝ} (hLR : L < R) (hbt : bot < top) :
    AffineIndependent ℝ (triVerts L R bot top) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (triVerts L R bot top) (0 : Fin 3)]
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hsum : ∑ j : {k : Fin 3 // k ≠ 0}, g j • (triVerts L R bot top j.1 -ᵥ triVerts L R bot top 0) =
      g ⟨1, by decide⟩ • ((R - L, (0 : ℝ)) : Plane) +
      g ⟨2, by decide⟩ • (((L + R) / 2 - L, top - bot) : Plane) := by
    have hfin : (Finset.univ : Finset {k : Fin 3 // k ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by
      ext ⟨k, hk⟩
      fin_cases k
      · exact (hk rfl).elim
      · simp
      · simp
    rw [hfin, Finset.sum_pair (by decide)]
    simp [triVerts, vsub_eq_sub, Prod.mk_sub_mk]
  rw [hsum] at hg
  have hfst : g ⟨1, by decide⟩ * (R - L) + g ⟨2, by decide⟩ * ((L + R) / 2 - L) = 0 := by
    simpa [Prod.smul_mk, Prod.mk_add_mk] using congrArg Prod.fst hg
  have hsnd : g ⟨2, by decide⟩ * (top - bot) = 0 := by
    simpa [Prod.smul_mk, Prod.mk_add_mk] using congrArg Prod.snd hg
  have hg2 : g ⟨2, by decide⟩ = 0 := by
    rcases mul_eq_zero.mp hsnd with h | h
    · exact h
    · linarith
  have hg1 : g ⟨1, by decide⟩ = 0 := by
    rw [hg2, zero_mul, add_zero] at hfst
    rcases mul_eq_zero.mp hfst with h | h
    · exact h
    · linarith
  rcases i with ⟨k, hk⟩
  fin_cases k
  · exact (hk rfl).elim
  · exact hg1
  · exact hg2

private lemma isTriangleOrSegment_triSet {L R bot top : ℝ} (hLR : L < R) (hbt : bot < top) :
    isTriangleOrSegment (triSet L R bot top) :=
  Or.inr ⟨triVerts L R bot top, triVerts_affineIndep hLR hbt, rfl⟩

private lemma mem_triSet_iff {L R bot top : ℝ} (hLR : L < R) (hbt : bot < top) (p : Plane) :
    p ∈ triSet L R bot top ↔
      bot ≤ p.2 ∧ p.2 ≤ top ∧ ell L R bot top p.2 ≤ p.1 ∧ p.1 ≤ rr L R bot top p.2 := by
  constructor
  · intro hp
    let S : Set Plane := {q | bot ≤ q.2 ∧ q.2 ≤ top ∧ ell L R bot top q.2 ≤ q.1 ∧ q.1 ≤ rr L R bot top q.2}
    have hconv : Convex ℝ S := by
      intro p₁ hp₁ p₂ hp₂ a b ha hb hab
      rcases hp₁ with ⟨h1b, h1t, h1l, h1r⟩
      rcases hp₂ with ⟨h2b, h2t, h2l, h2r⟩
      have hfst : (a • p₁ + b • p₂).1 = a * p₁.1 + b * p₂.1 := rfl
      have hsnd : (a • p₁ + b • p₂).2 = a * p₁.2 + b * p₂.2 := rfl
      have hne : top - bot ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbt)
      have hell_aff : ell L R bot top (a * p₁.2 + b * p₂.2) =
          a * ell L R bot top p₁.2 + b * ell L R bot top p₂.2 := by
        unfold ell
        field_simp [hne]
        have hb' : b = 1 - a := by linarith
        rw [hb']
        ring
      have hrr_aff : rr L R bot top (a * p₁.2 + b * p₂.2) =
          a * rr L R bot top p₁.2 + b * rr L R bot top p₂.2 := by
        unfold rr
        field_simp [hne]
        have hb' : b = 1 - a := by linarith
        rw [hb']
        ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hsnd]
        have h1 := mul_le_mul_of_nonneg_left h1b ha
        have h2 := mul_le_mul_of_nonneg_left h2b hb
        have h3 : a * bot + b * bot = bot := by rw [← add_mul, hab, one_mul]
        linarith
      · rw [hsnd]
        have h1 := mul_le_mul_of_nonneg_left h1t ha
        have h2 := mul_le_mul_of_nonneg_left h2t hb
        have h3 : a * top + b * top = top := by rw [← add_mul, hab, one_mul]
        linarith
      · rw [hfst, hsnd, hell_aff]; nlinarith [mul_le_mul_of_nonneg_left h1l ha, mul_le_mul_of_nonneg_left h2l hb]
      · rw [hfst, hsnd, hrr_aff]; nlinarith [mul_le_mul_of_nonneg_left h1r ha, mul_le_mul_of_nonneg_left h2r hb]
    have hsub : Set.range (triVerts L R bot top) ⊆ S := by
      rintro q ⟨i, rfl⟩
      fin_cases i
      · exact ⟨le_rfl, le_of_lt hbt, by simp [triVerts, ell_bot], by simp [triVerts, rr_bot]; linarith⟩
      · exact ⟨le_rfl, le_of_lt hbt, by simp [triVerts, ell_bot]; linarith, by simp [triVerts, rr_bot]⟩
      · exact ⟨le_of_lt hbt, le_rfl, by simp [triVerts, ell_top hbt], by simp [triVerts, rr_top hbt]⟩
    exact convexHull_min hsub hconv hp
  · rintro ⟨hb, ht, hl, hr⟩
    have hv0 : (L, bot) ∈ triSet L R bot top :=
      subset_convexHull ℝ _ ⟨0, rfl⟩
    have hv1 : (R, bot) ∈ triSet L R bot top :=
      subset_convexHull ℝ _ ⟨1, rfl⟩
    have hv2 : ((L + R) / 2, top) ∈ triSet L R bot top :=
      subset_convexHull ℝ _ ⟨2, rfl⟩
    have hne : top - bot ≠ 0 := sub_ne_zero.mpr (ne_of_gt hbt)
    have hpos : 0 < top - bot := sub_pos.mpr hbt
    let t : ℝ := (p.2 - bot) / (top - bot)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hb) (le_of_lt hpos)
    have ht1 : t ≤ 1 := (div_le_one hpos).mpr (by linarith)
    have hLeftMem : (ell L R bot top p.2, p.2) ∈ triSet L R bot top := by
      have hseg : (ell L R bot top p.2, p.2) ∈ segment ℝ (L, bot) ((L + R) / 2, top) := by
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        ext
        · change (1 - t) * L + t * ((L + R) / 2) = ell L R bot top p.2
          unfold ell; dsimp only [t]; ring
        · change (1 - t) * bot + t * top = p.2
          dsimp only [t]; field_simp [hne]; ring
      exact (convex_convexHull ℝ _).segment_subset hv0 hv2 hseg
    have hRightMem : (rr L R bot top p.2, p.2) ∈ triSet L R bot top := by
      have hseg : (rr L R bot top p.2, p.2) ∈ segment ℝ (R, bot) ((L + R) / 2, top) := by
        refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
        ext
        · change (1 - t) * R + t * ((L + R) / 2) = rr L R bot top p.2
          unfold rr; dsimp only [t]; ring
        · change (1 - t) * bot + t * top = p.2
          dsimp only [t]; field_simp [hne]; ring
      exact (convex_convexHull ℝ _).segment_subset hv1 hv2 hseg
    by_cases hEq : ell L R bot top p.2 = rr L R bot top p.2
    · have hp1 : p.1 = ell L R bot top p.2 := by linarith
      have hpEq : p = (ell L R bot top p.2, p.2) := Prod.ext hp1 rfl
      rw [hpEq]
      exact hLeftMem
    · have hlt : ell L R bot top p.2 < rr L R bot top p.2 := lt_of_le_of_ne (le_trans hl hr) hEq
      have hdpos : 0 < rr L R bot top p.2 - ell L R bot top p.2 := sub_pos.mpr hlt
      have hdne : rr L R bot top p.2 - ell L R bot top p.2 ≠ 0 := ne_of_gt hdpos
      let s : ℝ := (p.1 - ell L R bot top p.2) / (rr L R bot top p.2 - ell L R bot top p.2)
      have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hl) (le_of_lt hdpos)
      have hs1 : s ≤ 1 := (div_le_one hdpos).mpr (by linarith)
      have hseg : p ∈ segment ℝ (ell L R bot top p.2, p.2) (rr L R bot top p.2, p.2) := by
        refine ⟨1 - s, s, by linarith, hs0, by ring, ?_⟩
        ext
        · change (1 - s) * ell L R bot top p.2 + s * rr L R bot top p.2 = p.1
          dsimp only [s]; field_simp [hdne]; ring
        · change (1 - s) * p.2 + s * p.2 = p.2
          ring
      exact (convex_convexHull ℝ _).segment_subset hLeftMem hRightMem hseg

/-! ### Section 2: 3-Realizer Pareto Structure and Inductive Triangle Placement -/

private structure RealizerData (m : ℕ) where
  x : Fin m → ℕ
  y : Fin m → ℕ
  adj : Fin m → Fin m → Prop
  x_inj : Function.Injective x
  y_inj : Function.Injective y
  antichain : ∀ {i j : Fin m}, i < j → x j < x i ∨ y j < y i
  adj_symm : ∀ {i j : Fin m}, adj i j → adj j i
  adj_irrefl : ∀ i : Fin m, ¬ adj i i
  edge_clear : ∀ {i j : Fin m}, i < j → adj i j →
    ∀ w : Fin m, w < j → w ≠ i → max (x i) (x j) < x w ∨ max (y i) (y j) < y w

section Construction

variable {m : ℕ} (D : RealizerData m)

private noncomputable def killers (u : Fin m) : Finset (Fin m) :=
  univ.filter (fun k : Fin m => u < k ∧ D.x k < D.x u ∧ D.y k < D.y u)

private noncomputable def death (u : Fin m) : ℕ :=
  if h : (killers D u).Nonempty then ((killers D u).min' h).val else m

private lemma u_lt_death (u : Fin m) : u.val < death D u := by
  unfold death
  split_ifs with h
  · exact (mem_filter.mp ((killers D u).min'_mem h)).2.1
  · exact u.isLt

private lemma death_le_m (u : Fin m) : death D u ≤ m := by
  unfold death
  split_ifs with h
  · exact le_of_lt ((killers D u).min' h).isLt
  · exact le_rfl

private lemma death_eq_iff (u k : Fin m) :
    death D u = k.val ↔
      u < k ∧ D.x k < D.x u ∧ D.y k < D.y u ∧
      ∀ w : Fin m, u < w → w < k → ¬ (D.x w < D.x u ∧ D.y w < D.y u) := by
  constructor
  · intro hdk
    have hne : (killers D u).Nonempty := by
      by_contra hem
      unfold death at hdk
      rw [dif_neg hem] at hdk
      exact absurd hdk (ne_of_gt k.isLt)
    have hmin_eq : (killers D u).min' hne = k := by
      ext
      unfold death at hdk
      rw [dif_pos hne] at hdk
      exact hdk
    have hmem := mem_filter.mp (hmin_eq ▸ (killers D u).min'_mem hne)
    refine ⟨hmem.2.1, hmem.2.2.1, hmem.2.2.2, ?_⟩
    intro w huw hwk ⟨hxw, hyw⟩
    have hwmem : w ∈ killers D u := mem_filter.mpr ⟨mem_univ _, huw, hxw, hyw⟩
    have hle : k ≤ w := hmin_eq ▸ Finset.min'_le _ w hwmem
    exact not_lt_of_ge hle hwk
  · rintro ⟨huk, hxk, hyk, hfirst⟩
    have hkmem : k ∈ killers D u := mem_filter.mpr ⟨mem_univ _, huk, hxk, hyk⟩
    have hne : (killers D u).Nonempty := ⟨k, hkmem⟩
    unfold death
    rw [dif_pos hne]
    apply le_antisymm
    · exact Finset.min'_le _ k hkmem
    · by_contra hlt
      push Not at hlt
      have hmem := mem_filter.mp ((killers D u).min'_mem hne)
      exact hfirst ((killers D u).min' hne) hmem.2.1 hlt ⟨hmem.2.2.1, hmem.2.2.2⟩

private lemma not_dominated_of_le_death {u w : Fin m} {k : ℕ}
    (hk : k ≤ death D u) (hw : w.val < k) :
    ¬ (D.x w < D.x u ∧ D.y w < D.y u) := by
  rintro ⟨hxw, hyw⟩
  rcases lt_trichotomy w u with hwu | rfl | huw
  · rcases D.antichain hwu with h | h <;> omega
  · omega
  · have hwmem : w ∈ killers D u := mem_filter.mpr ⟨mem_univ _, huw, hxw, hyw⟩
    have hne : (killers D u).Nonempty := ⟨w, hwmem⟩
    have hle : death D u ≤ w.val := by
      unfold death
      rw [dif_pos hne]
      exact Finset.min'_le _ w hwmem
    omega

private lemma xy_order_on_front {u w : Fin m} {k : ℕ}
    (hu : u.val < k) (hdu : k ≤ death D u) (hw : w.val < k) (hdw : k ≤ death D w) :
    D.x u < D.x w ↔ D.y w < D.y u := by
  constructor
  · intro hxu
    by_contra hge
    have hne : u ≠ w := fun h => by subst h; omega
    have hyu : D.y u < D.y w := lt_of_le_of_ne (not_lt.mp hge) (fun h => hne (D.y_inj h))
    exact not_dominated_of_le_death D hdw hu ⟨hxu, hyu⟩
  · intro hyw
    by_contra hge
    have hne : u ≠ w := fun h => by subst h; omega
    have hxw : D.x w < D.x u := lt_of_le_of_ne (not_lt.mp hge) (fun h => hne.symm (D.x_inj h))
    exact not_dominated_of_le_death D hdu hw ⟨hxw, hyw⟩

private noncomputable def front (k : ℕ) : Finset (Fin m) :=
  univ.filter (fun u : Fin m => u.val < k ∧ k ≤ death D u)

private noncomputable def Lset (k : Fin m) : Finset (Fin m) :=
  (front D k.val).filter (fun u => D.x u < D.x k)

private noncomputable def Mset (k : Fin m) : Finset (Fin m) :=
  (front D k.val).filter (fun u => death D u = k.val)

private noncomputable def Rset (k : Fin m) : Finset (Fin m) :=
  (front D k.val).filter (fun u => D.y u < D.y k)

private lemma mem_Mset_iff (k u : Fin m) :
    u ∈ Mset D k ↔ u ∈ front D k.val ∧ D.x k < D.x u ∧ D.y k < D.y u := by
  simp only [Mset, mem_filter]
  constructor
  · rintro ⟨hu, hdeq⟩
    have h := (death_eq_iff D u k).mp hdeq
    exact ⟨hu, h.2.1, h.2.2.1⟩
  · rintro ⟨hu, hxk, hyk⟩
    rcases mem_filter.mp hu with ⟨_, huk, hdk⟩
    refine ⟨hu, (death_eq_iff D u k).mpr ⟨huk, hxk, hyk, ?_⟩⟩
    intro w _ hwk
    exact not_dominated_of_le_death D hdk hwk

private lemma front_trichotomy (k u : Fin m) (hu : u ∈ front D k.val) :
    u ∈ Lset D k ∨ u ∈ Mset D k ∨ u ∈ Rset D k := by
  have huk : u < k := (mem_filter.mp hu).2.1
  have hne : u ≠ k := ne_of_lt huk
  have hanti := D.antichain huk
  by_cases hx : D.x u < D.x k
  · exact Or.inl (mem_filter.mpr ⟨hu, hx⟩)
  · have hxk : D.x k < D.x u := lt_of_le_of_ne (not_lt.mp hx) (fun h => hne.symm (D.x_inj h))
    by_cases hy : D.y u < D.y k
    · exact Or.inr (Or.inr (mem_filter.mpr ⟨hu, hy⟩))
    · have hyk : D.y k < D.y u := lt_of_le_of_ne (not_lt.mp hy) (fun h => hne.symm (D.y_inj h))
      exact Or.inr (Or.inl ((mem_Mset_iff D k u).mpr ⟨hu, hxk, hyk⟩))

private lemma mem_Lset_y (k u : Fin m) (hu : u ∈ Lset D k) : D.y k < D.y u := by
  rcases mem_filter.mp hu with ⟨hf, hxu⟩
  have huk : u < k := (mem_filter.mp hf).2.1
  rcases D.antichain huk with h | h
  · omega
  · exact h

private lemma mem_Rset_x (k u : Fin m) (hu : u ∈ Rset D k) : D.x k < D.x u := by
  rcases mem_filter.mp hu with ⟨hf, hyu⟩
  have huk : u < k := (mem_filter.mp hf).2.1
  rcases D.antichain huk with h | h
  · exact h
  · omega

private lemma Lset_lt_death (k u : Fin m) (hu : u ∈ Lset D k) : k.val + 1 ≤ death D u := by
  rcases mem_filter.mp hu with ⟨hf, hxu⟩
  have hdk : k.val ≤ death D u := (mem_filter.mp hf).2.2
  by_contra hlt
  have heq : death D u = k.val := by omega
  have h := (death_eq_iff D u k).mp heq
  omega

private lemma Rset_lt_death (k u : Fin m) (hu : u ∈ Rset D k) : k.val + 1 ≤ death D u := by
  rcases mem_filter.mp hu with ⟨hf, hyu⟩
  have hdk : k.val ≤ death D u := (mem_filter.mp hf).2.2
  by_contra hlt
  have heq : death D u = k.val := by omega
  have h := (death_eq_iff D u k).mp heq
  omega

private lemma front_succ_mem (k : Fin m) (u : Fin m) :
    u ∈ front D (k.val + 1) ↔ u ∈ Lset D k ∨ u = k ∨ u ∈ Rset D k := by
  constructor
  · intro hu
    rcases mem_filter.mp hu with ⟨_, huk1, hdu1⟩
    by_cases heq : u = k
    · exact Or.inr (Or.inl heq)
    · have huk : u.val < k.val := by
        have : u.val ≠ k.val := fun h => heq (Fin.ext h)
        omega
      have hf : u ∈ front D k.val := mem_filter.mpr ⟨mem_univ _, huk, by omega⟩
      rcases front_trichotomy D k u hf with hL | hM | hR
      · exact Or.inl hL
      · exfalso
        have hdm : death D u = k.val := (mem_filter.mp hM).2
        omega
      · exact Or.inr (Or.inr hR)
  · rintro (hL | rfl | hR)
    · have hf := (mem_filter.mp hL).1
      have huk := (mem_filter.mp hf).2.1
      exact mem_filter.mpr ⟨mem_univ _, by omega, Lset_lt_death D k u hL⟩
    · exact mem_filter.mpr ⟨mem_univ _, by omega, u_lt_death D u⟩
    · have hf := (mem_filter.mp hR).1
      have huk := (mem_filter.mp hf).2.1
      exact mem_filter.mpr ⟨mem_univ _, by omega, Rset_lt_death D k u hR⟩

private noncomputable def wL (k : Fin m) (hL : (Lset D k).Nonempty) : Fin m :=
  Classical.choose (Finset.exists_max_image (Lset D k) D.x hL)

private lemma wL_mem (k : Fin m) (hL : (Lset D k).Nonempty) : wL D k hL ∈ Lset D k :=
  (Classical.choose_spec (Finset.exists_max_image (Lset D k) D.x hL)).1

private lemma wL_max (k : Fin m) (hL : (Lset D k).Nonempty) {u : Fin m} (hu : u ∈ Lset D k) :
    D.x u ≤ D.x (wL D k hL) :=
  (Classical.choose_spec (Finset.exists_max_image (Lset D k) D.x hL)).2 u hu

private noncomputable def wR (k : Fin m) (hR : (Rset D k).Nonempty) : Fin m :=
  Classical.choose (Finset.exists_min_image (Rset D k) D.x hR)

private lemma wR_mem (k : Fin m) (hR : (Rset D k).Nonempty) : wR D k hR ∈ Rset D k :=
  (Classical.choose_spec (Finset.exists_min_image (Rset D k) D.x hR)).1

private lemma wR_min (k : Fin m) (hR : (Rset D k).Nonempty) {u : Fin m} (hu : u ∈ Rset D k) :
    D.x (wR D k hR) ≤ D.x u :=
  (Classical.choose_spec (Finset.exists_min_image (Rset D k) D.x hR)).2 u hu

private lemma adj_allowed_neighbors {i j : Fin m} (hij : i < j) (hadj : D.adj i j) :
    (∃ hL : (Lset D j).Nonempty, i = wL D j hL) ∨
    i ∈ Mset D j ∨
    (∃ hR : (Rset D j).Nonempty, i = wR D j hR) := by
  have hfront : i ∈ front D j.val := by
    refine mem_filter.mpr ⟨mem_univ _, hij, ?_⟩
    by_contra hlt
    push Not at hlt
    have hne : (killers D i).Nonempty := by
      by_contra hem
      unfold death at hlt
      rw [dif_neg hem] at hlt
      exact not_lt_of_ge (le_of_lt j.isLt) hlt
    let w := (killers D i).min' hne
    have hw_lt : w < j := by
      unfold death at hlt
      rw [dif_pos hne] at hlt
      exact hlt
    have hw_spec := (mem_filter.mp ((killers D i).min'_mem hne)).2
    have hw_ne : w ≠ i := ne_of_gt hw_spec.1
    rcases D.edge_clear hij hadj w hw_lt hw_ne with h1 | h2
    · exact not_lt_of_ge (le_max_left _ _) (lt_trans h1 hw_spec.2.1)
    · exact not_lt_of_ge (le_max_left _ _) (lt_trans h2 hw_spec.2.2)
  rcases front_trichotomy D j i hfront with hLmem | hMmem | hRmem
  · refine Or.inl ⟨⟨i, hLmem⟩, ?_⟩
    by_contra hne
    let u := wL D j ⟨i, hLmem⟩
    have hu_mem : u ∈ Lset D j := wL_mem D j ⟨i, hLmem⟩
    have hu_front : u ∈ front D j.val := (mem_filter.mp hu_mem).1
    have hxi_lt : D.x i < D.x u :=
      lt_of_le_of_ne (wL_max D j ⟨i, hLmem⟩ hLmem) (fun h => hne (D.x_inj h))
    have hxu_lt : D.x u < D.x j := (mem_filter.mp hu_mem).2
    have hyu_lt : D.y u < D.y i :=
      (xy_order_on_front D (mem_filter.mp hfront).2.1 (mem_filter.mp hfront).2.2
        (mem_filter.mp hu_front).2.1 (mem_filter.mp hu_front).2.2).mp hxi_lt
    have hu_lt_j : u < j := (mem_filter.mp hu_front).2.1
    rcases D.edge_clear hij hadj u hu_lt_j (Ne.symm hne) with h1 | h2
    · exact not_lt_of_ge (le_max_right _ _) (lt_trans h1 hxu_lt)
    · exact not_lt_of_ge (le_max_left _ _) (lt_trans h2 hyu_lt)
  · exact Or.inr (Or.inl hMmem)
  · refine Or.inr (Or.inr ⟨⟨i, hRmem⟩, ?_⟩)
    by_contra hne
    let u := wR D j ⟨i, hRmem⟩
    have hu_mem : u ∈ Rset D j := wR_mem D j ⟨i, hRmem⟩
    have hu_front : u ∈ front D j.val := (mem_filter.mp hu_mem).1
    have hxu_lt : D.x u < D.x i :=
      lt_of_le_of_ne (wR_min D j ⟨i, hRmem⟩ hRmem) (fun h => hne (D.x_inj h).symm)
    have hyi_lt : D.y i < D.y u :=
      (xy_order_on_front D (mem_filter.mp hu_front).2.1 (mem_filter.mp hu_front).2.2
        (mem_filter.mp hfront).2.1 (mem_filter.mp hfront).2.2).mp hxu_lt
    have hyu_lt : D.y u < D.y j := (mem_filter.mp hu_mem).2
    have hu_lt_j : u < j := (mem_filter.mp hu_front).2.1
    rcases D.edge_clear hij hadj u hu_lt_j (Ne.symm hne) with h1 | h2
    · exact not_lt_of_ge (le_max_left _ _) (lt_trans h1 hxu_lt)
    · exact not_lt_of_ge (le_max_right _ _) (lt_trans h2 hyu_lt)

/-! ### Section 3: Explicit Top Heights and Inductive Base Intervals `(L u, R u)` -/

private noncomputable def bot (u : Fin m) : ℝ := (u.val : ℝ)

private noncomputable def top (u : Fin m) : ℝ :=
  if ∃ h : death D u < m, D.adj u ⟨death D u, h⟩ then
    (death D u : ℝ)
  else
    (death D u : ℝ) - 1 / 2

private lemma bot_add_half_le_top (u : Fin m) : bot u + 1 / 2 ≤ top D u := by
  have hlt : u.val + 1 ≤ death D u := u_lt_death D u
  have hltR : (u.val : ℝ) + 1 ≤ (death D u : ℝ) := by exact_mod_cast hlt
  unfold bot top
  split_ifs <;> linarith

private lemma bot_lt_top (u : Fin m) : bot u < top D u := by
  have := bot_add_half_le_top D u; linarith

private lemma top_le_death (u : Fin m) : top D u ≤ (death D u : ℝ) := by
  unfold top
  split_ifs <;> linarith

private lemma death_sub_half_le_top (u : Fin m) : (death D u : ℝ) - 1 / 2 ≤ top D u := by
  unfold top
  split_ifs <;> linarith

private lemma top_eq_death_iff (u : Fin m) :
    top D u = (death D u : ℝ) ↔ ∃ h : death D u < m, D.adj u ⟨death D u, h⟩ := by
  unfold top
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · constructor
    · intro heq; linarith
    · intro hex; exact (h hex).elim

private noncomputable abbrev ellOf (lr : Fin m → ℝ × ℝ) (u : Fin m) (y : ℝ) : ℝ :=
  ell (lr u).1 (lr u).2 (bot u) (top D u) y

private noncomputable abbrev rrOf (lr : Fin m → ℝ × ℝ) (u : Fin m) (y : ℝ) : ℝ :=
  rr (lr u).1 (lr u).2 (bot u) (top D u) y

private noncomputable abbrev midOf (lr : Fin m → ℝ × ℝ) (u : Fin m) : ℝ :=
  ((lr u).1 + (lr u).2) / 2

private noncomputable def nextLR (prev : Fin m → ℝ × ℝ) (k : Fin m) : ℝ × ℝ :=
  let yk : ℝ := (k.val : ℝ)
  if hM : (Mset D k).Nonempty then
    let xMin := ((Mset D k).image (midOf prev)).min' (hM.image _)
    let xMax := ((Mset D k).image (midOf prev)).max' (hM.image _)
    let Lval :=
      if hL : (Lset D k).Nonempty then
        let rL := rrOf D prev (wL D k hL) yk
        if D.adj (wL D k hL) k then rL else (rL + xMin) / 2
      else xMin - 1
    let Rval :=
      if hR : (Rset D k).Nonempty then
        let lR := ellOf D prev (wR D k hR) yk
        if D.adj (wR D k hR) k then lR else (xMax + lR) / 2
      else xMax + 1
    (Lval, Rval)
  else
    if hL : (Lset D k).Nonempty then
      let rL := rrOf D prev (wL D k hL) yk
      if hR : (Rset D k).Nonempty then
        let lR := ellOf D prev (wR D k hR) yk
        let Lval := if D.adj (wL D k hL) k then rL else rL + (lR - rL) / 4
        let Rval := if D.adj (wR D k hR) k then lR else lR - (lR - rL) / 4
        (Lval, Rval)
      else
        let Lval := if D.adj (wL D k hL) k then rL else rL + 1
        (Lval, Lval + 1)
    else
      if hR : (Rset D k).Nonempty then
        let lR := ellOf D prev (wR D k hR) yk
        let Rval := if D.adj (wR D k hR) k then lR else lR - 1
        (Rval - 1, Rval)
      else
        (0, 1)

private noncomputable def buildLR : ℕ → (Fin m → ℝ × ℝ)
  | 0 => fun _ => (0, 1)
  | k + 1 =>
    let prev := buildLR k
    if hk : k < m then
      Function.update prev ⟨k, hk⟩ (nextLR D prev ⟨k, hk⟩)
    else prev

private lemma buildLR_succ (k : ℕ) :
    buildLR D (k + 1) =
      if hk : k < m then Function.update (buildLR D k) ⟨k, hk⟩ (nextLR D (buildLR D k) ⟨k, hk⟩)
      else buildLR D k := rfl

private lemma buildLR_eq_of_lt : ∀ (s : ℕ) (u : Fin m), u.val < s →
    buildLR D s u = buildLR D (u.val + 1) u := by
  intro s
  induction s with
  | zero => intro u hu; omega
  | succ s ih =>
    intro u hu
    by_cases hEq : u.val = s
    · rw [hEq]
    · have hlt : u.val < s := by omega
      rw [buildLR_succ]
      split_ifs with hs
      · have hne : u ≠ ⟨s, hs⟩ := fun h => by rw [h] at hlt; simp at hlt
        rw [Function.update_of_ne hne]
        exact ih u hlt
      · exact ih u hlt

private lemma buildLR_at_succ (k : Fin m) :
    buildLR D (k.val + 1) k = nextLR D (buildLR D k.val) k := by
  rw [buildLR_succ, dif_pos k.isLt]
  have hk : (⟨k.val, k.isLt⟩ : Fin m) = k := Fin.eta k k.isLt
  rw [hk, Function.update_self]

private lemma buildLR_final_eq_of_lt {s : ℕ} {u : Fin m} (hu : u.val < s) :
    buildLR D m u = buildLR D s u := by
  rw [buildLR_eq_of_lt D m u u.isLt, buildLR_eq_of_lt D s u hu]

private lemma ellOf_congr {lr₁ lr₂ : Fin m → ℝ × ℝ} {u : Fin m} (h : lr₁ u = lr₂ u) (y : ℝ) :
    ellOf D lr₁ u y = ellOf D lr₂ u y := by
  simp [ellOf, h]

private lemma rrOf_congr {lr₁ lr₂ : Fin m → ℝ × ℝ} {u : Fin m} (h : lr₁ u = lr₂ u) (y : ℝ) :
    rrOf D lr₁ u y = rrOf D lr₂ u y := by
  simp [rrOf, h]

private lemma midOf_congr {lr₁ lr₂ : Fin m → ℝ × ℝ} {u : Fin m} (h : lr₁ u = lr₂ u) :
    midOf lr₁ u = midOf lr₂ u := by
  simp [midOf, h]

private lemma buildLR_invariant : ∀ k : ℕ, k ≤ m →
    (∀ u : Fin m, u.val < k → (buildLR D k u).1 < (buildLR D k u).2) ∧
    (∀ u w : Fin m, u ∈ front D k → w ∈ front D k → D.x u < D.x w →
      rrOf D (buildLR D k) u ((k : ℝ) - 1 / 2) < ellOf D (buildLR D k) w ((k : ℝ) - 1 / 2)) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun u hu => by omega, fun u _ hu => ?_⟩
    have := (mem_filter.mp hu).2.1
    omega
  | succ k ih =>
    intro hkm
    have hk : k < m := by omega
    obtain ⟨ihLR, ihSep⟩ := ih (by omega)
    let kF : Fin m := ⟨k, hk⟩
    let prev := buildLR D k
    let cur := buildLR D (k + 1)
    have hcur_old : ∀ u : Fin m, u.val < k → cur u = prev u := by
      intro u hu
      change buildLR D (k + 1) u = buildLR D k u
      rw [buildLR_eq_of_lt D (k + 1) u (by omega), buildLR_eq_of_lt D k u hu]
    have hcur_k : cur kF = nextLR D prev kF := buildLR_at_succ D kF
    -- Key inequalities between Lset, Mset, Rset at height k
    have hL_lt_M : ∀ (hL : (Lset D kF).Nonempty) (u : Fin m), u ∈ Mset D kF →
        rrOf D prev (wL D kF hL) (k : ℝ) < midOf prev u := by
      intro hL u huM
      let uL := wL D kF hL
      have huL_L : uL ∈ Lset D kF := wL_mem D kF hL
      have huL_f : uL ∈ front D k := (mem_filter.mp huL_L).1
      have hu_f : u ∈ front D k := (mem_filter.mp huM).1
      have huL_lt : uL.val < k := (mem_filter.mp huL_f).2.1
      have hu_lt : u.val < k := (mem_filter.mp hu_f).2.1
      have hxu : D.x uL < D.x u :=
        lt_trans (mem_filter.mp huL_L).2 ((mem_Mset_iff D kF u).mp huM).2.1
      have hsep := ihSep uL u huL_f hu_f hxu
      have hr_dec : rrOf D prev uL (k : ℝ) < rrOf D prev uL ((k : ℝ) - 1 / 2) :=
        rr_strictAnti (ihLR uL huL_lt) (bot_lt_top D uL) (by linarith)
      have hle_mid : ellOf D prev u ((k : ℝ) - 1 / 2) ≤ midOf prev u := by
        have hd : death D u = k := (mem_filter.mp huM).2
        have htop : (k : ℝ) - 1 / 2 ≤ top D u := by
          have := death_sub_half_le_top D u; rw [hd] at this; exact this
        exact ell_le_mid (ihLR u hu_lt) (bot_lt_top D u) htop
      linarith
    have hM_lt_R : ∀ (u : Fin m), u ∈ Mset D kF → ∀ (hR : (Rset D kF).Nonempty),
        midOf prev u < ellOf D prev (wR D kF hR) (k : ℝ) := by
      intro u huM hR
      let uR := wR D kF hR
      have huR_R : uR ∈ Rset D kF := wR_mem D kF hR
      have huR_f : uR ∈ front D k := (mem_filter.mp huR_R).1
      have hu_f : u ∈ front D k := (mem_filter.mp huM).1
      have huR_lt : uR.val < k := (mem_filter.mp huR_f).2.1
      have hu_lt : u.val < k := (mem_filter.mp hu_f).2.1
      have hyu : D.y uR < D.y u :=
        lt_trans (mem_filter.mp huR_R).2 ((mem_Mset_iff D kF u).mp huM).2.2
      have hxu : D.x u < D.x uR :=
        (xy_order_on_front D hu_lt (mem_filter.mp hu_f).2.2 huR_lt (mem_filter.mp huR_f).2.2).mpr hyu
      have hsep := ihSep u uR hu_f huR_f hxu
      have hl_inc : ellOf D prev uR ((k : ℝ) - 1 / 2) < ellOf D prev uR (k : ℝ) :=
        ell_strictMono (ihLR uR huR_lt) (bot_lt_top D uR) (by linarith)
      have hmid_le : midOf prev u ≤ rrOf D prev u ((k : ℝ) - 1 / 2) := by
        have hd : death D u = k := (mem_filter.mp huM).2
        have htop : (k : ℝ) - 1 / 2 ≤ top D u := by
          have := death_sub_half_le_top D u; rw [hd] at this; exact this
        exact mid_le_rr (ihLR u hu_lt) (bot_lt_top D u) htop
      linarith
    have hL_lt_R : ∀ (hL : (Lset D kF).Nonempty) (hR : (Rset D kF).Nonempty),
        rrOf D prev (wL D kF hL) (k : ℝ) < ellOf D prev (wR D kF hR) (k : ℝ) := by
      intro hL hR
      let uL := wL D kF hL
      let uR := wR D kF hR
      have huL_L : uL ∈ Lset D kF := wL_mem D kF hL
      have huR_R : uR ∈ Rset D kF := wR_mem D kF hR
      have huL_f : uL ∈ front D k := (mem_filter.mp huL_L).1
      have huR_f : uR ∈ front D k := (mem_filter.mp huR_R).1
      have hxu : D.x uL < D.x uR := lt_trans (mem_filter.mp huL_L).2 (mem_Rset_x D kF uR huR_R)
      have hsep := ihSep uL uR huL_f huR_f hxu
      have hr_dec : rrOf D prev uL (k : ℝ) < rrOf D prev uL ((k : ℝ) - 1 / 2) :=
        rr_strictAnti (ihLR uL (mem_filter.mp huL_f).2.1) (bot_lt_top D uL) (by linarith)
      have hl_inc : ellOf D prev uR ((k : ℝ) - 1 / 2) < ellOf D prev uR (k : ℝ) :=
        ell_strictMono (ihLR uR (mem_filter.mp huR_f).2.1) (bot_lt_top D uR) (by linarith)
      linarith
    -- Check L < R at kF, and bounds against wL and wR
    have hnext_bounds :
        (nextLR D prev kF).1 < (nextLR D prev kF).2 ∧
        (∀ hL : (Lset D kF).Nonempty, rrOf D prev (wL D kF hL) (k : ℝ) ≤ (nextLR D prev kF).1) ∧
        (∀ hR : (Rset D kF).Nonempty, (nextLR D prev kF).2 ≤ ellOf D prev (wR D kF hR) (k : ℝ)) := by
      unfold nextLR
      by_cases hM : (Mset D kF).Nonempty
      · rw [dif_pos hM]
        set xMin := ((Mset D kF).image (midOf prev)).min' (hM.image _)
        set xMax := ((Mset D kF).image (midOf prev)).max' (hM.image _)
        have hxMin_le : xMin ≤ xMax := Finset.min'_le _ _ (Finset.max'_mem _ _)
        have hL_le : ∀ hL : (Lset D kF).Nonempty, rrOf D prev (wL D kF hL) (k : ℝ) < xMin := by
          intro hL
          obtain ⟨u, huM, heq⟩ := mem_image.mp (Finset.min'_mem ((Mset D kF).image (midOf prev)) (hM.image _))
          rw [show xMin = midOf prev u from heq.symm]
          exact hL_lt_M hL u huM
        have hR_ge : ∀ hR : (Rset D kF).Nonempty, xMax < ellOf D prev (wR D kF hR) (k : ℝ) := by
          intro hR
          obtain ⟨u, huM, heq⟩ := mem_image.mp (Finset.max'_mem ((Mset D kF).image (midOf prev)) (hM.image _))
          rw [show xMax = midOf prev u from heq.symm]
          exact hM_lt_R u huM hR
        by_cases hL : (Lset D kF).Nonempty <;> by_cases hR : (Rset D kF).Nonempty
        · simp only [dif_pos hL, dif_pos hR]
          have h1 := hL_le hL
          have h2 := hR_ge hR
          split_ifs <;> refine ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
        · simp only [dif_pos hL, dif_neg hR]
          have h1 := hL_le hL
          split_ifs <;> refine ⟨by linarith, fun _ => by linarith, fun hR' => (hR hR').elim⟩
        · simp only [dif_neg hL, dif_pos hR]
          have h2 := hR_ge hR
          split_ifs <;> refine ⟨by linarith, fun hL' => (hL hL').elim, fun _ => by linarith⟩
        · simp only [dif_neg hL, dif_neg hR]
          refine ⟨by linarith, fun hL' => (hL hL').elim, fun hR' => (hR hR').elim⟩
      · rw [dif_neg hM]
        by_cases hL : (Lset D kF).Nonempty <;> by_cases hR : (Rset D kF).Nonempty
        · simp only [dif_pos hL, dif_pos hR]
          have h12 := hL_lt_R hL hR
          split_ifs <;> refine ⟨by linarith, fun _ => by linarith, fun _ => by linarith⟩
        · simp only [dif_pos hL, dif_neg hR]
          split_ifs <;> refine ⟨by linarith, fun _ => by linarith, fun hR' => (hR hR').elim⟩
        · simp only [dif_neg hL, dif_pos hR]
          split_ifs <;> refine ⟨by linarith, fun hL' => (hL hL').elim, fun _ => by linarith⟩
        · simp only [dif_neg hL, dif_neg hR]
          refine ⟨by norm_num, fun hL' => (hL hL').elim, fun hR' => (hR hR').elim⟩
    have hcurLR : ∀ u : Fin m, u.val < k + 1 → (cur u).1 < (cur u).2 := by
      intro u hu
      by_cases heq : u = kF
      · rw [heq, hcur_k]; exact hnext_bounds.1
      · have hlt : u.val < k := by
          have : u.val ≠ k := fun h => heq (Fin.ext h)
          omega
        rw [hcur_old u hlt]
        exact ihLR u hlt
    refine ⟨hcurLR, ?_⟩
    intro u w hu hw hxu
    have hcast : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
    rw [hcast]
    rcases (front_succ_mem D kF u).mp hu with huL | rfl | huR <;>
    rcases (front_succ_mem D kF w).mp hw with hwL | rfl | hwR
    · -- both in Lset
      have hu_f := (mem_filter.mp huL).1
      have hw_f := (mem_filter.mp hwL).1
      have h1 := ihSep u w hu_f hw_f hxu
      rw [rrOf_congr D (hcur_old u (mem_filter.mp hu_f).2.1),
          ellOf_congr D (hcur_old w (mem_filter.mp hw_f).2.1)]
      have hr_dec : rrOf D prev u ((k : ℝ) + 1 / 2) < rrOf D prev u ((k : ℝ) - 1 / 2) :=
        rr_strictAnti (ihLR u (mem_filter.mp hu_f).2.1) (bot_lt_top D u) (by linarith)
      have hl_inc : ellOf D prev w ((k : ℝ) - 1 / 2) < ellOf D prev w ((k : ℝ) + 1 / 2) :=
        ell_strictMono (ihLR w (mem_filter.mp hw_f).2.1) (bot_lt_top D w) (by linarith)
      linarith
    · -- u in Lset, w = kF
      have hu_f := (mem_filter.mp huL).1
      have hu_lt := (mem_filter.mp hu_f).2.1
      rw [rrOf_congr D (hcur_old u hu_lt)]
      have hr_u_dec : rrOf D prev u ((k : ℝ) + 1 / 2) < rrOf D prev u (k : ℝ) :=
        rr_strictAnti (ihLR u hu_lt) (bot_lt_top D u) (by linarith)
      have hLne : (Lset D kF).Nonempty := ⟨u, huL⟩
      have hr_le_wL : rrOf D prev u (k : ℝ) ≤ rrOf D prev (wL D kF hLne) (k : ℝ) := by
        by_cases heq : u = wL D kF hLne
        · rw [heq]
        · have hxlt : D.x u < D.x (wL D kF hLne) :=
            lt_of_le_of_ne (wL_max D kF hLne huL) (fun h => heq (D.x_inj h))
          have hwL_f := (mem_filter.mp (wL_mem D kF hLne)).1
          have hsep := ihSep u (wL D kF hLne) hu_f hwL_f hxlt
          have h1 : rrOf D prev u (k : ℝ) < rrOf D prev u ((k : ℝ) - 1 / 2) :=
            rr_strictAnti (ihLR u hu_lt) (bot_lt_top D u) (by linarith)
          have h2 : ellOf D prev (wL D kF hLne) ((k : ℝ) - 1 / 2) < ellOf D prev (wL D kF hLne) (k : ℝ) :=
            ell_strictMono (ihLR _ (mem_filter.mp hwL_f).2.1) (bot_lt_top D _) (by linarith)
          have h3 : ellOf D prev (wL D kF hLne) (k : ℝ) ≤ rrOf D prev (wL D kF hLne) (k : ℝ) := by
            have hd : k + 1 ≤ death D (wL D kF hLne) := Lset_lt_death D kF _ (wL_mem D kF hLne)
            have htop : (k : ℝ) ≤ top D (wL D kF hLne) := by
              have h1' := death_sub_half_le_top D (wL D kF hLne)
              have h2' : (k : ℝ) + 1 ≤ (death D (wL D kF hLne) : ℝ) := by exact_mod_cast hd
              linarith
            exact le_trans (ell_le_mid (ihLR _ (mem_filter.mp hwL_f).2.1) (bot_lt_top D _) htop)
              (mid_le_rr (ihLR _ (mem_filter.mp hwL_f).2.1) (bot_lt_top D _) htop)
          linarith
      have hl_k_inc : (cur kF).1 < ellOf D cur kF ((k : ℝ) + 1 / 2) := by
        have hbot : ellOf D cur kF (k : ℝ) = (cur kF).1 := ell_bot _ _ _ _
        rw [← hbot]
        exact ell_strictMono (hcurLR kF (Nat.lt_succ_self k)) (bot_lt_top D kF) (by linarith)
      have hle_L : rrOf D prev (wL D kF hLne) (k : ℝ) ≤ (cur kF).1 := by
        rw [hcur_k]; exact hnext_bounds.2.1 hLne
      linarith
    · -- u in Lset, w in Rset
      have hu_f := (mem_filter.mp huL).1
      have hw_f := (mem_filter.mp hwR).1
      have h1 := ihSep u w hu_f hw_f hxu
      rw [rrOf_congr D (hcur_old u (mem_filter.mp hu_f).2.1),
          ellOf_congr D (hcur_old w (mem_filter.mp hw_f).2.1)]
      have hr_dec : rrOf D prev u ((k : ℝ) + 1 / 2) < rrOf D prev u ((k : ℝ) - 1 / 2) :=
        rr_strictAnti (ihLR u (mem_filter.mp hu_f).2.1) (bot_lt_top D u) (by linarith)
      have hl_inc : ellOf D prev w ((k : ℝ) - 1 / 2) < ellOf D prev w ((k : ℝ) + 1 / 2) :=
        ell_strictMono (ihLR w (mem_filter.mp hw_f).2.1) (bot_lt_top D w) (by linarith)
      linarith
    · -- u = kF, w in Lset: impossible since x w < x kF
      have := (mem_filter.mp hwL).2; omega
    · -- u = kF, w = kF: impossible
      omega
    · -- u = kF, w in Rset
      have hw_f := (mem_filter.mp hwR).1
      have hw_lt := (mem_filter.mp hw_f).2.1
      rw [ellOf_congr D (hcur_old w hw_lt)]
      have hr_k_dec : rrOf D cur kF ((k : ℝ) + 1 / 2) < (cur kF).2 := by
        have hbot : rrOf D cur kF (k : ℝ) = (cur kF).2 := rr_bot _ _ _ _
        rw [← hbot]
        exact rr_strictAnti (hcurLR kF (Nat.lt_succ_self k)) (bot_lt_top D kF) (by linarith)
      have hRne : (Rset D kF).Nonempty := ⟨w, hwR⟩
      have hle_R : (cur kF).2 ≤ ellOf D prev (wR D kF hRne) (k : ℝ) := by
        rw [hcur_k]; exact hnext_bounds.2.2 hRne
      have hl_wR_le : ellOf D prev (wR D kF hRne) (k : ℝ) ≤ ellOf D prev w (k : ℝ) := by
        by_cases heq : w = wR D kF hRne
        · rw [heq]
        · have hxlt : D.x (wR D kF hRne) < D.x w :=
            lt_of_le_of_ne (wR_min D kF hRne hwR) (fun h => heq (D.x_inj h).symm)
          have hwR_f := (mem_filter.mp (wR_mem D kF hRne)).1
          have hsep := ihSep (wR D kF hRne) w hwR_f hw_f hxlt
          have h1 : ellOf D prev (wR D kF hRne) (k : ℝ) ≤ rrOf D prev (wR D kF hRne) (k : ℝ) := by
            have hd : k + 1 ≤ death D (wR D kF hRne) := Rset_lt_death D kF _ (wR_mem D kF hRne)
            have htop : (k : ℝ) ≤ top D (wR D kF hRne) := by
              have h1' := death_sub_half_le_top D (wR D kF hRne)
              have h2' : (k : ℝ) + 1 ≤ (death D (wR D kF hRne) : ℝ) := by exact_mod_cast hd
              linarith
            exact le_trans (ell_le_mid (ihLR _ (mem_filter.mp hwR_f).2.1) (bot_lt_top D _) htop)
              (mid_le_rr (ihLR _ (mem_filter.mp hwR_f).2.1) (bot_lt_top D _) htop)
          have h2 : rrOf D prev (wR D kF hRne) (k : ℝ) < rrOf D prev (wR D kF hRne) ((k : ℝ) - 1 / 2) :=
            rr_strictAnti (ihLR _ (mem_filter.mp hwR_f).2.1) (bot_lt_top D _) (by linarith)
          have h3 : ellOf D prev w ((k : ℝ) - 1 / 2) < ellOf D prev w (k : ℝ) :=
            ell_strictMono (ihLR w hw_lt) (bot_lt_top D w) (by linarith)
          linarith
      have hl_w_inc : ellOf D prev w (k : ℝ) < ellOf D prev w ((k : ℝ) + 1 / 2) :=
        ell_strictMono (ihLR w hw_lt) (bot_lt_top D w) (by linarith)
      linarith
    · -- u in Rset, w in Lset: impossible since x w < x kF < x u
      have := (mem_filter.mp hwL).2
      have := mem_Rset_x D kF u huR
      omega
    · -- u in Rset, w = kF: impossible since x kF < x u
      have := mem_Rset_x D kF u huR; omega
    · -- both in Rset
      have hu_f := (mem_filter.mp huR).1
      have hw_f := (mem_filter.mp hwR).1
      have h1 := ihSep u w hu_f hw_f hxu
      rw [rrOf_congr D (hcur_old u (mem_filter.mp hu_f).2.1),
          ellOf_congr D (hcur_old w (mem_filter.mp hw_f).2.1)]
      have hr_dec : rrOf D prev u ((k : ℝ) + 1 / 2) < rrOf D prev u ((k : ℝ) - 1 / 2) :=
        rr_strictAnti (ihLR u (mem_filter.mp hu_f).2.1) (bot_lt_top D u) (by linarith)
      have hl_inc : ellOf D prev w ((k : ℝ) - 1 / 2) < ellOf D prev w ((k : ℝ) + 1 / 2) :=
        ell_strictMono (ihLR w (mem_filter.mp hw_f).2.1) (bot_lt_top D w) (by linarith)
      linarith

private noncomputable def finalLR : Fin m → ℝ × ℝ := buildLR D m

private noncomputable def tri (u : Fin m) : Set Plane :=
  triSet (finalLR D u).1 (finalLR D u).2 (bot u) (top D u)

private lemma finalLR_lt (u : Fin m) : (finalLR D u).1 < (finalLR D u).2 :=
  (buildLR_invariant D m le_rfl).1 u u.isLt

private lemma finalLR_eq_buildLR {s : ℕ} {u : Fin m} (hu : u.val < s) :
    finalLR D u = buildLR D s u :=
  buildLR_final_eq_of_lt D hu

private lemma finalLR_sep {k : ℕ} (hk : k ≤ m) {u w : Fin m}
    (hu : u ∈ front D k) (hw : w ∈ front D k) (hxu : D.x u < D.x w) :
    rrOf D (finalLR D) u ((k : ℝ) - 1 / 2) < ellOf D (finalLR D) w ((k : ℝ) - 1 / 2) := by
  have hu_lt := (mem_filter.mp hu).2.1
  have hw_lt := (mem_filter.mp hw).2.1
  rw [rrOf_congr D (finalLR_eq_buildLR D hu_lt),
      ellOf_congr D (finalLR_eq_buildLR D hw_lt)]
  exact (buildLR_invariant D k hk).2 u w hu hw hxu

private lemma finalLR_at_k (k : Fin m) :
    finalLR D k = nextLR D (buildLR D k.val) k := by
  unfold finalLR
  rw [buildLR_eq_of_lt D m k k.isLt, buildLR_at_succ D k]

private lemma finalLR_left_tight (k : Fin m) (hL : (Lset D k).Nonempty) :
    (D.adj (wL D k hL) k → (finalLR D k).1 = rrOf D (finalLR D) (wL D k hL) (k.val : ℝ)) ∧
    (¬ D.adj (wL D k hL) k → rrOf D (finalLR D) (wL D k hL) (k.val : ℝ) < (finalLR D k).1) := by
  have hwL_f : wL D k hL ∈ front D k.val := (mem_filter.mp (wL_mem D k hL)).1
  have hwL_lt : (wL D k hL).val < k.val := (mem_filter.mp hwL_f).2.1
  rw [finalLR_at_k D k, rrOf_congr D (finalLR_eq_buildLR D hwL_lt)]
  unfold nextLR
  by_cases hM : (Mset D k).Nonempty
  · simp only [dif_pos hM, dif_pos hL]
    have hlt_min : rrOf D (buildLR D k.val) (wL D k hL) (k.val : ℝ) <
        ((Mset D k).image (midOf (buildLR D k.val))).min' (hM.image _) := by
      obtain ⟨u, huM, heq⟩ := mem_image.mp (Finset.min'_mem ((Mset D k).image (midOf (buildLR D k.val))) (hM.image _))
      rw [← heq]
      have hu_f := (mem_filter.mp huM).1
      have hxu : D.x (wL D k hL) < D.x u :=
        lt_trans (mem_filter.mp (wL_mem D k hL)).2 ((mem_Mset_iff D k u).mp huM).2.1
      have hsep := (buildLR_invariant D k.val (le_of_lt k.isLt)).2 _ u hwL_f hu_f hxu
      have h1 := rr_strictAnti ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 (wL D k hL) hwL_lt)
        (bot_lt_top D (wL D k hL)) (show ((k.val : ℝ) - 1 / 2) < (k.val : ℝ) by linarith)
      have h2 : ellOf D (buildLR D k.val) u ((k.val : ℝ) - 1 / 2) ≤ midOf (buildLR D k.val) u := by
        have hd := (mem_filter.mp huM).2
        have ht : (k.val : ℝ) - 1 / 2 ≤ top D u := by
          have := death_sub_half_le_top D u; rw [hd] at this; exact this
        exact ell_le_mid ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 u (mem_filter.mp hu_f).2.1)
          (bot_lt_top D u) ht
      linarith
    split_ifs with hadj
    · exact ⟨fun _ => rfl, fun hn => (hn hadj).elim⟩
    · exact ⟨fun h => (hadj h).elim, fun _ => by linarith⟩
  · simp only [dif_neg hM, dif_pos hL]
    by_cases hR : (Rset D k).Nonempty
    · simp only [dif_pos hR]
      have hwR_f : wR D k hR ∈ front D k.val := (mem_filter.mp (wR_mem D k hR)).1
      have hxu : D.x (wL D k hL) < D.x (wR D k hR) :=
        lt_trans (mem_filter.mp (wL_mem D k hL)).2 (mem_Rset_x D k _ (wR_mem D k hR))
      have hsep := (buildLR_invariant D k.val (le_of_lt k.isLt)).2 _ _ hwL_f hwR_f hxu
      have h1 := rr_strictAnti ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 (wL D k hL) hwL_lt)
        (bot_lt_top D (wL D k hL)) (show ((k.val : ℝ) - 1 / 2) < (k.val : ℝ) by linarith)
      have h2 := ell_strictMono ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 (wR D k hR) (mem_filter.mp hwR_f).2.1)
        (bot_lt_top D (wR D k hR)) (show ((k.val : ℝ) - 1 / 2) < (k.val : ℝ) by linarith)
      split_ifs with hadj
      · exact ⟨fun _ => rfl, fun hn => (hn hadj).elim⟩
      · exact ⟨fun h => (hadj h).elim, fun _ => by linarith⟩
    · simp only [dif_neg hR]
      split_ifs with hadj
      · exact ⟨fun _ => rfl, fun hn => (hn hadj).elim⟩
      · exact ⟨fun h => (hadj h).elim, fun _ => by linarith⟩

private lemma finalLR_right_tight (k : Fin m) (hR : (Rset D k).Nonempty) :
    (D.adj (wR D k hR) k → (finalLR D k).2 = ellOf D (finalLR D) (wR D k hR) (k.val : ℝ)) ∧
    (¬ D.adj (wR D k hR) k → (finalLR D k).2 < ellOf D (finalLR D) (wR D k hR) (k.val : ℝ)) := by
  have hwR_f : wR D k hR ∈ front D k.val := (mem_filter.mp (wR_mem D k hR)).1
  have hwR_lt : (wR D k hR).val < k.val := (mem_filter.mp hwR_f).2.1
  rw [finalLR_at_k D k, ellOf_congr D (finalLR_eq_buildLR D hwR_lt)]
  unfold nextLR
  by_cases hM : (Mset D k).Nonempty
  · simp only [dif_pos hM, dif_pos hR]
    have hmax_lt : ((Mset D k).image (midOf (buildLR D k.val))).max' (hM.image _) <
        ellOf D (buildLR D k.val) (wR D k hR) (k.val : ℝ) := by
      obtain ⟨u, huM, heq⟩ := mem_image.mp (Finset.max'_mem ((Mset D k).image (midOf (buildLR D k.val))) (hM.image _))
      rw [← heq]
      have hu_f := (mem_filter.mp huM).1
      have hyu : D.y (wR D k hR) < D.y u :=
        lt_trans (mem_filter.mp (wR_mem D k hR)).2 ((mem_Mset_iff D k u).mp huM).2.2
      have hxu : D.x u < D.x (wR D k hR) :=
        (xy_order_on_front D (mem_filter.mp hu_f).2.1 (mem_filter.mp hu_f).2.2
          hwR_lt (mem_filter.mp hwR_f).2.2).mpr hyu
      have hsep := (buildLR_invariant D k.val (le_of_lt k.isLt)).2 u _ hu_f hwR_f hxu
      have h1 := ell_strictMono ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 (wR D k hR) hwR_lt)
        (bot_lt_top D (wR D k hR)) (show ((k.val : ℝ) - 1 / 2) < (k.val : ℝ) by linarith)
      have h2 : midOf (buildLR D k.val) u ≤ rrOf D (buildLR D k.val) u ((k.val : ℝ) - 1 / 2) := by
        have hd := (mem_filter.mp huM).2
        have ht : (k.val : ℝ) - 1 / 2 ≤ top D u := by
          have := death_sub_half_le_top D u; rw [hd] at this; exact this
        exact mid_le_rr ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 u (mem_filter.mp hu_f).2.1)
          (bot_lt_top D u) ht
      linarith
    split_ifs with hadj
    · exact ⟨fun _ => rfl, fun hn => (hn hadj).elim⟩
    · exact ⟨fun h => (hadj h).elim, fun _ => by linarith⟩
  · simp only [dif_neg hM]
    by_cases hL : (Lset D k).Nonempty
    · simp only [dif_pos hL, dif_pos hR]
      have hwL_f : wL D k hL ∈ front D k.val := (mem_filter.mp (wL_mem D k hL)).1
      have hxu : D.x (wL D k hL) < D.x (wR D k hR) :=
        lt_trans (mem_filter.mp (wL_mem D k hL)).2 (mem_Rset_x D k _ (wR_mem D k hR))
      have hsep := (buildLR_invariant D k.val (le_of_lt k.isLt)).2 _ _ hwL_f hwR_f hxu
      have h1 := rr_strictAnti ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 (wL D k hL) (mem_filter.mp hwL_f).2.1)
        (bot_lt_top D (wL D k hL)) (show ((k.val : ℝ) - 1 / 2) < (k.val : ℝ) by linarith)
      have h2 := ell_strictMono ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 (wR D k hR) hwR_lt)
        (bot_lt_top D (wR D k hR)) (show ((k.val : ℝ) - 1 / 2) < (k.val : ℝ) by linarith)
      split_ifs with hadj
      · exact ⟨fun _ => rfl, fun hn => (hn hadj).elim⟩
      · exact ⟨fun h => (hadj h).elim, fun _ => by linarith⟩
    · simp only [dif_neg hL, dif_pos hR]
      split_ifs with hadj
      · exact ⟨fun _ => rfl, fun hn => (hn hadj).elim⟩
      · exact ⟨fun h => (hadj h).elim, fun _ => by linarith⟩

private lemma finalLR_mid_inside {k u : Fin m} (huM : u ∈ Mset D k) :
    (finalLR D k).1 < midOf (finalLR D) u ∧ midOf (finalLR D) u < (finalLR D k).2 := by
  have hu_f := (mem_filter.mp huM).1
  have hu_lt := (mem_filter.mp hu_f).2.1
  rw [finalLR_at_k D k, midOf_congr (finalLR_eq_buildLR D hu_lt)]
  have hM : (Mset D k).Nonempty := ⟨u, huM⟩
  unfold nextLR
  simp only [dif_pos hM]
  set xMin := ((Mset D k).image (midOf (buildLR D k.val))).min' (hM.image _)
  set xMax := ((Mset D k).image (midOf (buildLR D k.val))).max' (hM.image _)
  have hle1 : xMin ≤ midOf (buildLR D k.val) u := Finset.min'_le _ _ (mem_image_of_mem _ huM)
  have hle2 : midOf (buildLR D k.val) u ≤ xMax := Finset.le_max' _ _ (mem_image_of_mem _ huM)
  have hL_lt : ∀ hL : (Lset D k).Nonempty, rrOf D (buildLR D k.val) (wL D k hL) (k.val : ℝ) < xMin := by
    intro hL
    obtain ⟨w, hwM, heq⟩ := mem_image.mp (Finset.min'_mem ((Mset D k).image (midOf (buildLR D k.val))) (hM.image _))
    rw [show xMin = midOf (buildLR D k.val) w from heq.symm]
    have hwL_f := (mem_filter.mp (wL_mem D k hL)).1
    have hw_f := (mem_filter.mp hwM).1
    have hxw : D.x (wL D k hL) < D.x w :=
      lt_trans (mem_filter.mp (wL_mem D k hL)).2 ((mem_Mset_iff D k w).mp hwM).2.1
    have hsep := (buildLR_invariant D k.val (le_of_lt k.isLt)).2 _ w hwL_f hw_f hxw
    have h1 := rr_strictAnti ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 (wL D k hL) (mem_filter.mp hwL_f).2.1)
      (bot_lt_top D (wL D k hL)) (show ((k.val : ℝ) - 1 / 2) < (k.val : ℝ) by linarith)
    have h2 : ellOf D (buildLR D k.val) w ((k.val : ℝ) - 1 / 2) ≤ midOf (buildLR D k.val) w := by
      have hd := (mem_filter.mp hwM).2
      have ht : (k.val : ℝ) - 1 / 2 ≤ top D w := by
        have := death_sub_half_le_top D w; rw [hd] at this; exact this
      exact ell_le_mid ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 w (mem_filter.mp hw_f).2.1)
        (bot_lt_top D w) ht
    linarith
  have hR_gt : ∀ hR : (Rset D k).Nonempty, xMax < ellOf D (buildLR D k.val) (wR D k hR) (k.val : ℝ) := by
    intro hR
    obtain ⟨w, hwM, heq⟩ := mem_image.mp (Finset.max'_mem ((Mset D k).image (midOf (buildLR D k.val))) (hM.image _))
    rw [show xMax = midOf (buildLR D k.val) w from heq.symm]
    have hwR_f := (mem_filter.mp (wR_mem D k hR)).1
    have hw_f := (mem_filter.mp hwM).1
    have hyw : D.y (wR D k hR) < D.y w :=
      lt_trans (mem_filter.mp (wR_mem D k hR)).2 ((mem_Mset_iff D k w).mp hwM).2.2
    have hxw : D.x w < D.x (wR D k hR) :=
      (xy_order_on_front D (mem_filter.mp hw_f).2.1 (mem_filter.mp hw_f).2.2
        (mem_filter.mp hwR_f).2.1 (mem_filter.mp hwR_f).2.2).mpr hyw
    have hsep := (buildLR_invariant D k.val (le_of_lt k.isLt)).2 w _ hw_f hwR_f hxw
    have h1 := ell_strictMono ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 (wR D k hR) (mem_filter.mp hwR_f).2.1)
      (bot_lt_top D (wR D k hR)) (show ((k.val : ℝ) - 1 / 2) < (k.val : ℝ) by linarith)
    have h2 : midOf (buildLR D k.val) w ≤ rrOf D (buildLR D k.val) w ((k.val : ℝ) - 1 / 2) := by
      have hd := (mem_filter.mp hwM).2
      have ht : (k.val : ℝ) - 1 / 2 ≤ top D w := by
        have := death_sub_half_le_top D w; rw [hd] at this; exact this
      exact mid_le_rr ((buildLR_invariant D k.val (le_of_lt k.isLt)).1 w (mem_filter.mp hw_f).2.1)
        (bot_lt_top D w) ht
    linarith
  constructor
  · by_cases hL : (Lset D k).Nonempty
    · simp only [dif_pos hL]; have := hL_lt hL; split_ifs <;> linarith
    · simp only [dif_neg hL]; linarith
  · by_cases hR : (Rset D k).Nonempty
    · simp only [dif_pos hR]; have := hR_gt hR; split_ifs <;> linarith
    · simp only [dif_neg hR]; linarith

/-! ### Section 4: Exact Pairwise Intersections, No Triple Intersections, Private Points -/

private lemma tri_inter_imp {i j : Fin m} {p : Plane} (hij : i < j)
    (hi : p ∈ tri D i) (hj : p ∈ tri D j) :
    p.2 = (j.val : ℝ) ∧ D.adj i j ∧ i ∈ front D j.val := by
  obtain ⟨hib, hit, hil, hir⟩ := (mem_triSet_iff (finalLR_lt D i) (bot_lt_top D i) p).mp hi
  obtain ⟨hjb, hjt, hjl, hjr⟩ := (mem_triSet_iff (finalLR_lt D j) (bot_lt_top D j) p).mp hj
  have hjb' : (j.val : ℝ) ≤ p.2 := hjb
  have hdi_ge : j.val ≤ death D i := by
    have h1 : (j.val : ℝ) ≤ (death D i : ℝ) := le_trans hjb (le_trans hit (top_le_death D i))
    exact_mod_cast h1
  have hif : i ∈ front D j.val := mem_filter.mpr ⟨mem_univ _, hij, hdi_ge⟩
  rcases front_trichotomy D j i hif with hL | hM | hR
  · have hLne : (Lset D j).Nonempty := ⟨i, hL⟩
    have hr_i_le_j : rrOf D (finalLR D) i p.2 ≤ rrOf D (finalLR D) i (j.val : ℝ) :=
      rr_anti (finalLR_lt D i) (bot_lt_top D i) hjb
    have hl_j_ge_L : (finalLR D j).1 ≤ ellOf D (finalLR D) j p.2 := by
      have hbot : ellOf D (finalLR D) j (j.val : ℝ) = (finalLR D j).1 := ell_bot _ _ _ _
      rw [← hbot]
      exact ell_mono (finalLR_lt D j) (bot_lt_top D j) hjb
    have hwi : i = wL D j hLne := by
      by_contra hne
      have hxlt : D.x i < D.x (wL D j hLne) :=
        lt_of_le_of_ne (wL_max D j hLne hL) (fun h => hne (D.x_inj h))
      have hwL_f := (mem_filter.mp (wL_mem D j hLne)).1
      have hsep := finalLR_sep D (le_of_lt j.isLt) hif hwL_f hxlt
      have h1 := rr_strictAnti (finalLR_lt D i) (bot_lt_top D i)
        (show ((j.val : ℝ) - 1 / 2) < (j.val : ℝ) by linarith)
      have h2 := ell_strictMono (finalLR_lt D (wL D j hLne)) (bot_lt_top D (wL D j hLne))
        (show ((j.val : ℝ) - 1 / 2) < (j.val : ℝ) by linarith)
      have h3 : ellOf D (finalLR D) (wL D j hLne) (j.val : ℝ) ≤ rrOf D (finalLR D) (wL D j hLne) (j.val : ℝ) := by
        have hd := Lset_lt_death D j _ (wL_mem D j hLne)
        have htop : (j.val : ℝ) ≤ top D (wL D j hLne) := by
          have h1' := death_sub_half_le_top D (wL D j hLne)
          have h2' : (j.val : ℝ) + 1 ≤ (death D (wL D j hLne) : ℝ) := by exact_mod_cast hd
          linarith
        exact le_trans (ell_le_mid (finalLR_lt D _) (bot_lt_top D _) htop)
          (mid_le_rr (finalLR_lt D _) (bot_lt_top D _) htop)
      have h4 : rrOf D (finalLR D) (wL D j hLne) (j.val : ℝ) ≤ (finalLR D j).1 := by
        by_cases ha : D.adj (wL D j hLne) j
        · exact le_of_eq ((finalLR_left_tight D j hLne).1 ha).symm
        · exact le_of_lt ((finalLR_left_tight D j hLne).2 ha)
      linarith
    have hadj : D.adj i j := by
      rw [hwi]
      by_contra hna
      have hlt := (finalLR_left_tight D j hLne).2 hna
      rw [hwi] at hir hr_i_le_j
      linarith
    have hpy : p.2 = (j.val : ℝ) := by
      by_contra hne
      have hlt : (j.val : ℝ) < p.2 := lt_of_le_of_ne hjb (Ne.symm hne)
      have hstr := rr_strictAnti (finalLR_lt D i) (bot_lt_top D i) hlt
      have heq := (finalLR_left_tight D j hLne).1 (hwi ▸ hadj)
      rw [← hwi] at heq
      linarith
    exact ⟨hpy, hadj, hif⟩
  · have hdi : death D i = j.val := (mem_filter.mp hM).2
    have htop_le : top D i ≤ (j.val : ℝ) := by
      have := top_le_death D i; rw [hdi] at this; exact this
    have hpy : p.2 = (j.val : ℝ) := by linarith
    have htop_eq : top D i = (death D i : ℝ) := by rw [hdi]; linarith
    obtain ⟨hm, hadj⟩ := (top_eq_death_iff D i).mp htop_eq
    have hjEq : (⟨death D i, hm⟩ : Fin m) = j := Fin.ext hdi
    rw [hjEq] at hadj
    exact ⟨hpy, hadj, hif⟩
  · have hRne : (Rset D j).Nonempty := ⟨i, hR⟩
    have hl_i_ge_j : ellOf D (finalLR D) i (j.val : ℝ) ≤ ellOf D (finalLR D) i p.2 :=
      ell_mono (finalLR_lt D i) (bot_lt_top D i) hjb
    have hr_j_le_R : rrOf D (finalLR D) j p.2 ≤ (finalLR D j).2 := by
      have hbot : rrOf D (finalLR D) j (j.val : ℝ) = (finalLR D j).2 := rr_bot _ _ _ _
      rw [← hbot]
      exact rr_anti (finalLR_lt D j) (bot_lt_top D j) hjb
    have hwi : i = wR D j hRne := by
      by_contra hne
      have hxlt : D.x (wR D j hRne) < D.x i :=
        lt_of_le_of_ne (wR_min D j hRne hR) (fun h => hne (D.x_inj h).symm)
      have hwR_f := (mem_filter.mp (wR_mem D j hRne)).1
      have hsep := finalLR_sep D (le_of_lt j.isLt) hwR_f hif hxlt
      have h1 : ellOf D (finalLR D) (wR D j hRne) (j.val : ℝ) ≤ rrOf D (finalLR D) (wR D j hRne) (j.val : ℝ) := by
        have hd := Rset_lt_death D j _ (wR_mem D j hRne)
        have htop : (j.val : ℝ) ≤ top D (wR D j hRne) := by
          have h1' := death_sub_half_le_top D (wR D j hRne)
          have h2' : (j.val : ℝ) + 1 ≤ (death D (wR D j hRne) : ℝ) := by exact_mod_cast hd
          linarith
        exact le_trans (ell_le_mid (finalLR_lt D _) (bot_lt_top D _) htop)
          (mid_le_rr (finalLR_lt D _) (bot_lt_top D _) htop)
      have h2 := rr_strictAnti (finalLR_lt D (wR D j hRne)) (bot_lt_top D (wR D j hRne))
        (show ((j.val : ℝ) - 1 / 2) < (j.val : ℝ) by linarith)
      have h3 := ell_strictMono (finalLR_lt D i) (bot_lt_top D i)
        (show ((j.val : ℝ) - 1 / 2) < (j.val : ℝ) by linarith)
      have h4 : (finalLR D j).2 ≤ ellOf D (finalLR D) (wR D j hRne) (j.val : ℝ) := by
        by_cases ha : D.adj (wR D j hRne) j
        · exact le_of_eq ((finalLR_right_tight D j hRne).1 ha)
        · exact le_of_lt ((finalLR_right_tight D j hRne).2 ha)
      linarith
    have hadj : D.adj i j := by
      rw [hwi]
      by_contra hna
      have hlt := (finalLR_right_tight D j hRne).2 hna
      rw [hwi] at hil hl_i_ge_j
      linarith
    have hpy : p.2 = (j.val : ℝ) := by
      by_contra hne
      have hlt : (j.val : ℝ) < p.2 := lt_of_le_of_ne hjb (Ne.symm hne)
      have hstr := ell_strictMono (finalLR_lt D i) (bot_lt_top D i) hlt
      have heq := (finalLR_right_tight D j hRne).1 (hwi ▸ hadj)
      rw [← hwi] at heq
      linarith
    exact ⟨hpy, hadj, hif⟩

private lemma no_triple_inter {i j k : Fin m} {p : Plane}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : p ∈ tri D i) (hj : p ∈ tri D j) (hk : p ∈ tri D k) : False := by
  have helper : ∀ {a b c : Fin m}, a < c → b < c → a ≠ b →
      p ∈ tri D a → p ∈ tri D b → p ∈ tri D c → False := by
    intro a b c hac hbc hab ha hb hc
    obtain ⟨hp2, _, haf⟩ := tri_inter_imp D hac ha hc
    obtain ⟨_, _, hbf⟩ := tri_inter_imp D hbc hb hc
    obtain ⟨_, _, hal, har⟩ := (mem_triSet_iff (finalLR_lt D a) (bot_lt_top D a) p).mp ha
    obtain ⟨_, _, hbl, hbr⟩ := (mem_triSet_iff (finalLR_lt D b) (bot_lt_top D b) p).mp hb
    rw [hp2] at hal har hbl hbr
    rcases lt_or_gt_of_ne (fun h => hab (D.x_inj h)) with hlt | hlt
    · have hsep := finalLR_sep D (le_of_lt c.isLt) haf hbf hlt
      have h1 := rr_strictAnti (finalLR_lt D a) (bot_lt_top D a)
        (show ((c.val : ℝ) - 1 / 2) < (c.val : ℝ) by linarith)
      have h2 := ell_strictMono (finalLR_lt D b) (bot_lt_top D b)
        (show ((c.val : ℝ) - 1 / 2) < (c.val : ℝ) by linarith)
      linarith
    · have hsep := finalLR_sep D (le_of_lt c.isLt) hbf haf hlt
      have h1 := rr_strictAnti (finalLR_lt D b) (bot_lt_top D b)
        (show ((c.val : ℝ) - 1 / 2) < (c.val : ℝ) by linarith)
      have h2 := ell_strictMono (finalLR_lt D a) (bot_lt_top D a)
        (show ((c.val : ℝ) - 1 / 2) < (c.val : ℝ) by linarith)
      linarith
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact helper (lt_trans h1 h2) h2 hij hi hj hk
    · exact helper h1 h2 hik hi hk hj
  · rcases lt_or_gt_of_ne hik with h2 | h2
    · exact helper h2 (lt_trans h1 h2) hij hi hj hk
    · exact helper h1 h2 hjk hj hk hi

private lemma exists_edge_witness {i j : Fin m} (hij : i < j) (hadj : D.adj i j) :
    ∃ z : Plane, z ∈ tri D i ∧ z ∈ tri D j := by
  rcases adj_allowed_neighbors D hij hadj with ⟨hL, rfl⟩ | hM | ⟨hR, rfl⟩
  · refine ⟨((finalLR D j).1, (j.val : ℝ)), ?_, ?_⟩
    · have heq := (finalLR_left_tight D j hL).1 hadj
      have hd := Lset_lt_death D j _ (wL_mem D j hL)
      have htop : (j.val : ℝ) ≤ top D (wL D j hL) := by
        have h1 := death_sub_half_le_top D (wL D j hL)
        have h2 : (j.val : ℝ) + 1 ≤ (death D (wL D j hL) : ℝ) := by exact_mod_cast hd
        linarith
      unfold tri
      rw [mem_triSet_iff (finalLR_lt D _) (bot_lt_top D _)]
      refine ⟨by change ((wL D j hL).val : ℝ) ≤ (j.val : ℝ); exact Nat.cast_le.mpr (le_of_lt hij), htop, ?_, le_of_eq heq⟩
      rw [heq]
      exact le_trans (ell_le_mid (finalLR_lt D _) (bot_lt_top D _) htop)
        (mid_le_rr (finalLR_lt D _) (bot_lt_top D _) htop)
    · unfold tri
      rw [mem_triSet_iff (finalLR_lt D j) (bot_lt_top D j)]
      refine ⟨le_rfl, le_of_lt (bot_lt_top D j), by change ell _ _ (bot j) _ (bot j) ≤ _; rw [ell_bot], ?_⟩
      change _ ≤ rr _ _ (bot j) _ (bot j)
      rw [rr_bot]
      exact le_of_lt (finalLR_lt D j)
  · refine ⟨(midOf (finalLR D) i, (j.val : ℝ)), ?_, ?_⟩
    · have hdi : death D i = j.val := (mem_filter.mp hM).2
      have htop : top D i = (j.val : ℝ) := by
        rw [← hdi]
        exact (top_eq_death_iff D i).mpr ⟨hdi.symm ▸ j.isLt, by convert hadj⟩
      unfold tri
      rw [mem_triSet_iff (finalLR_lt D i) (bot_lt_top D i)]
      refine ⟨by change (i.val : ℝ) ≤ (j.val : ℝ); exact Nat.cast_le.mpr (le_of_lt hij), le_of_eq htop.symm, ?_, ?_⟩
      · change ell _ _ _ _ (j.val : ℝ) ≤ _; rw [← htop, ell_top (bot_lt_top D i)]
      · change _ ≤ rr _ _ _ _ (j.val : ℝ); rw [← htop, rr_top (bot_lt_top D i)]
    · obtain ⟨h1, h2⟩ := finalLR_mid_inside D hM
      unfold tri
      rw [mem_triSet_iff (finalLR_lt D j) (bot_lt_top D j)]
      refine ⟨le_rfl, le_of_lt (bot_lt_top D j), ?_, ?_⟩
      · change ell _ _ (bot j) _ (bot j) ≤ _; rw [ell_bot]; exact le_of_lt h1
      · change _ ≤ rr _ _ (bot j) _ (bot j); rw [rr_bot]; exact le_of_lt h2
  · refine ⟨((finalLR D j).2, (j.val : ℝ)), ?_, ?_⟩
    · have heq := (finalLR_right_tight D j hR).1 hadj
      have hd := Rset_lt_death D j _ (wR_mem D j hR)
      have htop : (j.val : ℝ) ≤ top D (wR D j hR) := by
        have h1 := death_sub_half_le_top D (wR D j hR)
        have h2 : (j.val : ℝ) + 1 ≤ (death D (wR D j hR) : ℝ) := by exact_mod_cast hd
        linarith
      unfold tri
      rw [mem_triSet_iff (finalLR_lt D _) (bot_lt_top D _)]
      refine ⟨by change ((wR D j hR).val : ℝ) ≤ (j.val : ℝ); exact Nat.cast_le.mpr (le_of_lt hij), htop, le_of_eq heq.symm, ?_⟩
      rw [heq]
      exact le_trans (ell_le_mid (finalLR_lt D _) (bot_lt_top D _) htop)
        (mid_le_rr (finalLR_lt D _) (bot_lt_top D _) htop)
    · unfold tri
      rw [mem_triSet_iff (finalLR_lt D j) (bot_lt_top D j)]
      refine ⟨le_rfl, le_of_lt (bot_lt_top D j), ?_, by change _ ≤ rr _ _ (bot j) _ (bot j); rw [rr_bot]⟩
      change ell _ _ (bot j) _ (bot j) ≤ _
      rw [ell_bot]
      exact le_of_lt (finalLR_lt D j)

private lemma private_point (i : Fin m) :
    ∃ z : Plane, z ∈ tri D i ∧ ∀ j : Fin m, j ≠ i → z ∉ tri D j := by
  have hi : (midOf (finalLR D) i, (i.val : ℝ) + 1 / 4) ∈ tri D i := by
    have htop : (i.val : ℝ) + 1 / 4 ≤ top D i := by
      have := bot_add_half_le_top D i; unfold bot at this; linarith
    unfold tri
    rw [mem_triSet_iff (finalLR_lt D i) (bot_lt_top D i)]
    exact ⟨by unfold bot; linarith, htop,
      ell_le_mid (finalLR_lt D i) (bot_lt_top D i) htop,
      mid_le_rr (finalLR_lt D i) (bot_lt_top D i) htop⟩
  refine ⟨(midOf (finalLR D) i, (i.val : ℝ) + 1 / 4), hi, ?_⟩
  intro j hji hj
  have hnat : ∃ k : ℕ, (i.val : ℝ) + 1 / 4 = (k : ℝ) := by
    rcases lt_or_gt_of_ne hji with hlt | hlt
    · exact ⟨i.val, (tri_inter_imp D hlt hj hi).1⟩
    · exact ⟨j.val, (tri_inter_imp D hlt hi hj).1⟩
  obtain ⟨k, hk⟩ := hnat
  rcases le_or_gt k i.val with hle | hgt
  · have : (k : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hle
    linarith
  · have : (i.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hgt
    linarith

end Construction

/-! ### Section 5: Proof of `OMA.R_opg_linear_hypergraphs_with_dimension_3_R1_H2_R1.H1` -/

theorem main_H1 : OMA.R_opg_linear_hypergraphs_with_dimension_3_R1_H2_R1.H1 := by
  intro V H hrank2 _ hfin hne hcov _ hdim
  obtain ⟨rank, hrank⟩ := hdim
  have : Fintype H.vertexSet := hfin.fintype
  let m := Fintype.card H.vertexSet
  let f2 : H.vertexSet ↪ ℕ := Function.Embedding.inl.trans (rank 2)
  let S2 : Finset ℕ := Finset.univ.image f2
  have hS2_card : S2.card = m := by
    rw [Finset.card_image_of_injective _ f2.injective, Finset.card_univ]
  let ord := S2.orderEmbOfFin hS2_card
  have hord_mem : ∀ i : Fin m, ord i ∈ S2 := fun i => Finset.orderEmbOfFin_mem S2 hS2_card i
  let v : Fin m → H.vertexSet := fun i => Classical.choose (mem_image.mp (hord_mem i))
  have hv_spec : ∀ i : Fin m, f2 (v i) = ord i :=
    fun i => (Classical.choose_spec (mem_image.mp (hord_mem i))).2
  have hv_inj : Function.Injective v := by
    intro i j hij
    have : ord i = ord j := by rw [← hv_spec i, ← hv_spec j, hij]
    exact ord.injective this
  have hv_bij : Function.Bijective v := (Fintype.bijective_iff_injective_and_card v).mpr
    ⟨hv_inj, by simp [m]⟩
  let vEquiv : Fin m ≃ H.vertexSet := Equiv.ofBijective v hv_bij
  have hz_lt : ∀ {i j : Fin m}, i < j ↔ rank 2 (Sum.inl (v i)) < rank 2 (Sum.inl (v j)) := by
    intro i j
    change i < j ↔ f2 (v i) < f2 (v j)
    rw [hv_spec i, hv_spec j]
    exact ord.lt_iff_lt.symm
  let D : RealizerData m :=
    { x := fun i => rank 0 (Sum.inl (v i))
      y := fun i => rank 1 (Sum.inl (v i))
      adj := fun i j => i ≠ j ∧ ∃ e ∈ H.edgeSet, (v i).1 ∈ e ∧ (v j).1 ∈ e
      x_inj := fun i j h => hv_inj (Sum.inl.inj ((rank 0).injective h))
      y_inj := fun i j h => hv_inj (Sum.inl.inj ((rank 1).injective h))
      antichain := by
        intro i j hij
        have hnot : ¬ incidenceLT H (Sum.inl (v i)) (Sum.inl (v j)) := by simp [incidenceLT]
        rw [hrank] at hnot
        push Not at hnot
        obtain ⟨c, hc⟩ := hnot
        have hne : rank c (Sum.inl (v i)) ≠ rank c (Sum.inl (v j)) :=
          fun h => (ne_of_lt hij) (hv_inj (Sum.inl.inj ((rank c).injective h)))
        have hlt : rank c (Sum.inl (v j)) < rank c (Sum.inl (v i)) := lt_of_le_of_ne hc hne.symm
        fin_cases c
        · exact Or.inl hlt
        · exact Or.inr hlt
        · exact absurd (hz_lt.mp hij) (not_lt_of_gt hlt)
      adj_symm := fun ⟨hne, e, he, hi, hj⟩ => ⟨hne.symm, e, he, hj, hi⟩
      adj_irrefl := fun _ ⟨hne, _⟩ => hne rfl
      edge_clear := by
        intro i j hij ⟨hneij, e, he, hi, hj⟩ w hwj hwi
        have hw_notin : (v w).1 ∉ e := by
          intro hwe
          have hsub : ({(v i).1, (v j).1, (v w).1} : Finset V) ⊆ (hfin.subset (H.subset_vertexSet_of_mem_edgeSet he)).toFinset := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rw [Set.Finite.mem_toFinset]
            rcases ha with rfl | rfl | rfl <;> assumption
          have hne_ij : (v i).1 ≠ (v j).1 := fun h => hneij (hv_inj (Subtype.ext h))
          have hne_iw : (v i).1 ≠ (v w).1 := fun h => hwi.symm (hv_inj (Subtype.ext h))
          have hne_jw : (v j).1 ≠ (v w).1 := fun h => (ne_of_lt hwj).symm (hv_inj (Subtype.ext h))
          have h3 : 3 ≤ e.ncard := by
            have heq : ((hfin.subset (H.subset_vertexSet_of_mem_edgeSet he)).toFinset : Set V) = e := by
              ext a; simp
            rw [← heq, Set.ncard_coe_finset]
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hne_ij, hne_iw]),
                Finset.card_insert_of_notMem (by simp [hne_jw]), Finset.card_singleton] at hcard
            exact hcard
          have h2 := hrank2 e he
          omega
        have hi_lt : ∀ c, rank c (Sum.inl (v i)) < rank c (Sum.inr ⟨e, he⟩) := (hrank _ _).mp hi
        have hj_lt : ∀ c, rank c (Sum.inl (v j)) < rank c (Sum.inr ⟨e, he⟩) := (hrank _ _).mp hj
        have hwn : ¬ incidenceLT H (Sum.inl (v w)) (Sum.inr ⟨e, he⟩) := hw_notin
        rw [hrank] at hwn
        push Not at hwn
        obtain ⟨c, hc⟩ := hwn
        fin_cases c
        · left
          exact lt_of_lt_of_le (max_lt (hi_lt 0) (hj_lt 0)) hc
        · right
          exact lt_of_lt_of_le (max_lt (hi_lt 1) (hj_lt 1)) hc
        · exfalso
          have hzw := hz_lt.mp hwj
          have hzj := hj_lt 2
          have hc2 : rank 2 (Sum.inr ⟨e, he⟩) ≤ rank 2 (Sum.inl (v w)) := hc
          omega }
  have htri_inj : Function.Injective (fun w : H.vertexSet => tri D (vEquiv.symm w)) := by
    intro w₁ w₂ heq
    dsimp only at heq
    obtain ⟨z, hz1, hz_other⟩ := private_point D (vEquiv.symm w₁)
    rw [heq] at hz1
    by_contra hne
    exact hz_other (vEquiv.symm w₂) (fun h => hne (vEquiv.symm.injective h.symm)) hz1
  refine ⟨⟨fun w => tri D (vEquiv.symm w), htri_inj⟩, ?_, ?_, ?_⟩
  · intro w
    exact isTriangleOrSegment_triSet (finalLR_lt D (vEquiv.symm w)) (bot_lt_top D (vEquiv.symm w))
  · intro e
    obtain ⟨x₀, hx₀⟩ := hne e.1 e.2
    have hx₀V : x₀ ∈ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet e.2 hx₀
    by_cases hother : ∃ x₁ ∈ e.1, x₁ ≠ x₀
    · obtain ⟨x₁, hx₁, hx₁_ne⟩ := hother
      have hx₁V : x₁ ∈ H.vertexSet := H.subset_vertexSet_of_mem_edgeSet e.2 hx₁
      let i₀ := vEquiv.symm ⟨x₀, hx₀V⟩
      let i₁ := vEquiv.symm ⟨x₁, hx₁V⟩
      have hi_ne : i₀ ≠ i₁ := fun h => hx₁_ne (congrArg Subtype.val (vEquiv.symm.injective h)).symm
      have he_eq : ∀ w : H.vertexSet, w.1 ∈ e.1 ↔ w = ⟨x₀, hx₀V⟩ ∨ w = ⟨x₁, hx₁V⟩ := by
        intro w
        constructor
        · intro hwe
          by_contra hnot
          push Not at hnot
          have hsub : ({x₀, x₁, w.1} : Finset V) ⊆ (hfin.subset (H.subset_vertexSet_of_mem_edgeSet e.2)).toFinset := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rw [Set.Finite.mem_toFinset]
            rcases ha with rfl | rfl | rfl <;> assumption
          have hne0w : x₀ ≠ w.1 := fun h => hnot.1 (Subtype.ext h.symm)
          have hne1w : x₁ ≠ w.1 := fun h => hnot.2 (Subtype.ext h.symm)
          have h3 : 3 ≤ e.1.ncard := by
            have heq : ((hfin.subset (H.subset_vertexSet_of_mem_edgeSet e.2)).toFinset : Set V) = e.1 := by
              ext a; simp
            rw [← heq, Set.ncard_coe_finset]
            have hcard := Finset.card_le_card hsub
            rw [Finset.card_insert_of_notMem (by simp [hx₁_ne.symm, hne0w]),
                Finset.card_insert_of_notMem (by simp [hne1w]), Finset.card_singleton] at hcard
            exact hcard
          have h2 := hrank2 e.1 e.2
          omega
        · rintro (rfl | rfl) <;> assumption
      have hadj01 : D.adj i₀ i₁ := by
        refine ⟨hi_ne, e.1, e.2, ?_, ?_⟩
        · change (vEquiv i₀).1 ∈ e.1; simp [i₀, hx₀]
        · change (vEquiv i₁).1 ∈ e.1; simp [i₁, hx₁]
      obtain ⟨z, hz0, hz1⟩ : ∃ z : Plane, z ∈ tri D i₀ ∧ z ∈ tri D i₁ := by
        rcases lt_or_gt_of_ne hi_ne with hlt | hlt
        · exact exists_edge_witness D hlt hadj01
        · obtain ⟨z, h1, h0⟩ := exists_edge_witness D hlt (D.adj_symm hadj01)
          exact ⟨z, h0, h1⟩
      refine ⟨z, fun w => ?_⟩
      rw [he_eq w]
      constructor
      · intro hzw
        by_contra hnot
        push Not at hnot
        have hk0 : vEquiv.symm w ≠ i₀ := fun h => hnot.1 (vEquiv.symm.injective h)
        have hk1 : vEquiv.symm w ≠ i₁ := fun h => hnot.2 (vEquiv.symm.injective h)
        exact no_triple_inter D hi_ne hk0.symm hk1.symm hz0 hz1 hzw
      · rintro (rfl | rfl)
        · exact hz0
        · exact hz1
    · push Not at hother
      let i₀ := vEquiv.symm ⟨x₀, hx₀V⟩
      obtain ⟨z, hz0, hz_other⟩ := private_point D i₀
      refine ⟨z, fun w => ?_⟩
      constructor
      · intro hzw
        by_contra hne_mem
        have hne_i : vEquiv.symm w ≠ i₀ := fun h => by
          have hwEq : w = ⟨x₀, hx₀V⟩ := vEquiv.symm.injective h
          exact hne_mem (hwEq ▸ hx₀)
        exact hz_other (vEquiv.symm w) hne_i hzw
      · intro hwe
        have hwEq : w = ⟨x₀, hx₀V⟩ := Subtype.ext (hother w.1 hwe)
        rw [hwEq]
        exact hz0
  · rintro z ⟨w₀, hzw₀⟩
    by_cases hsecond : ∃ w₁ : H.vertexSet, w₁ ≠ w₀ ∧ z ∈ tri D (vEquiv.symm w₁)
    · obtain ⟨w₁, hw₁_ne, hzw₁⟩ := hsecond
      have hi_ne : vEquiv.symm w₀ ≠ vEquiv.symm w₁ := fun h => hw₁_ne (vEquiv.symm.injective h).symm
      have hadj : D.adj (vEquiv.symm w₀) (vEquiv.symm w₁) := by
        rcases lt_or_gt_of_ne hi_ne with hlt | hlt
        · exact (tri_inter_imp D hlt hzw₀ hzw₁).2.1
        · exact D.adj_symm (tri_inter_imp D hlt hzw₁ hzw₀).2.1
      obtain ⟨_, e, he, he0, he1⟩ := hadj
      change (vEquiv (vEquiv.symm w₀)).1 ∈ e at he0
      change (vEquiv (vEquiv.symm w₁)).1 ∈ e at he1
      simp only [Equiv.apply_symm_apply] at he0 he1
      refine ⟨⟨e, he⟩, fun w hzw => ?_⟩
      by_cases hw0 : w = w₀
      · exact hw0 ▸ he0
      · by_cases hw1 : w = w₁
        · exact hw1 ▸ he1
        · exact (no_triple_inter D hi_ne (fun h => hw0 (vEquiv.symm.injective h.symm))
            (fun h => hw1 (vEquiv.symm.injective h.symm)) hzw₀ hzw₁ hzw).elim
    · push Not at hsecond
      have hw₀_cov : w₀.1 ∈ ⋃₀ H.edgeSet := hcov.symm ▸ w₀.2
      obtain ⟨e, he, hw₀e⟩ := Set.mem_sUnion.mp hw₀_cov
      refine ⟨⟨e, he⟩, fun w hzw => ?_⟩
      by_cases hEq : w = w₀
      · exact hEq ▸ hw₀e
      · exact (hsecond w hEq hzw).elim

end OpgDim3Rank2Proof

theorem OMA.solution : OMA.R_opg_linear_hypergraphs_with_dimension_3_R1_H2_R1.H1 :=
  OpgDim3Rank2Proof.main_H1
