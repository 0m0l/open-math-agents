import OMAReductions.R_erdos_132_R1_H1_R2_H3_R1_H1_R1
import Mathlib


/-!
# The anchor: counting and graph part, geometric part

Seven points with three distances, the two smaller ones each occurring at least eight times. The
largest distance `c` then occurs at most 21 - 16 = 5 times. A graph with at most five edges on seven
vertices has four independent vertices unless it is a triangle plus two further disjoint edges (the
complement of the Turán graph T(7,3)). So either four points avoid `c` or there is an equilateral
triangle of side `c` together with a further pair at distance `c` disjoint from it (H1, counting and
graph theory only).

H2 rules the second case out by geometry alone: with all distances at most `c`, the two further
points lie in the Reuleaux triangle of width `c` on the triangle, and the only pairs of that set at
distance `c` join a vertex to a point of the opposite arc.
-/

-- Reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1 of step erdos-132.R1.H1.R2.H3.R1.H1.R1.H2
-- Credit: @MisterElmo

open Finset
open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)

namespace OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1

/-- Counting and graph part: four points avoid the largest distance `c`, or three points at mutual
distance `c` and two further points at distance `c` from each other. -/
def H1 : Prop :=
  ∀ A : Finset (EuclideanSpace ℝ (Fin 2)), A.card = 7 →
    (A.offDiag.image (fun p => dist p.1 p.2)).card = 3 →
    ∀ c ∈ A.offDiag.image (fun p => dist p.1 p.2),
    (∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≤ c) →
    (∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≠ c → 8 ≤ pairMultiplicity A d) →
    (∃ Q ⊆ A, Q.card = 4 ∧ ∀ p ∈ Q, ∀ q ∈ Q, dist p q ≠ c) ∨
    ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, ∃ u ∈ A, ∃ v ∈ A,
      u ≠ x ∧ u ≠ y ∧ u ≠ z ∧ v ≠ x ∧ v ≠ y ∧ v ≠ z ∧
      dist x y = c ∧ dist y z = c ∧ dist z x = c ∧ dist u v = c

/-- Geometric part: an equilateral triangle of side `c` and a further pair at distance `c`, with
all six distances between the pair and the triangle at most `c`, do not exist. -/
def H2 : Prop :=
  ∀ (x y z u v : EuclideanSpace ℝ (Fin 2)) (c : ℝ),
    u ≠ x → u ≠ y → u ≠ z → v ≠ x → v ≠ y → v ≠ z →
    dist x y = c → dist y z = c → dist z x = c → dist u v = c →
    dist u x ≤ c → dist u y ≤ c → dist u z ≤ c →
    dist v x ≤ c → dist v y ≤ c → dist v z ≤ c → False

theorem main : H1 → H2 → OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 A h7 hD3 c hc hmax hbig
  have hle : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ c := by
    intro p hp q hq
    by_cases hpq : p = q
    · rw [hpq, dist_self]
      obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hc
      rw [← hr]
      exact dist_nonneg
    · exact hmax (dist p q) (Finset.mem_image.mpr ⟨(p, q), Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, rfl⟩)
  rcases h1 A h7 hD3 c hc hmax hbig with hQ | ⟨x, hx, y, hy, z, hz, u, hu, v, hv,
      hux, huy, huz, hvx, hvy, hvz, hxy, hyz, hzx, huv⟩
  · exact hQ
  · exact (h2 x y z u v c hux huy huz hvx hvy hvz hxy hyz hzx huv
      (hle u hu x hx) (hle u hu y hy) (hle u hu z hz)
      (hle v hv x hx) (hle v hv y hy) (hle v hv z hz)).elim

end OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1

namespace Wrap1

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1
-- Credit: @damred

/-!
Proof. The 7 points have 42 ordered pairs of distinct points. The two distances other than `c`
each occur between at least 8 unordered pairs, so at least 32 ordered pairs avoid `c` and at most
10 realise it. Let `H` be the graph on the points joining two points at distance other than `c`.
If `H` has a 4-clique, those four points avoid `c` (first alternative). Otherwise `H` is
`K₄`-free with at least 16 edges, which is the Turán number of `K₄` on 7 vertices, so by Turán's
theorem `H` is isomorphic to the Turán graph `T(7,3)`, whose parts have sizes 3, 2, 2. Inside a
part the points are at distance `c`: the part of size 3 is the triangle and a part of size 2
gives the further pair (second alternative).
-/

namespace OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H1

open Finset

open scoped Classical in
/-- At most 10 ordered pairs of the 7 points are at the largest distance `c`. -/
theorem count_c (A : Finset (EuclideanSpace ℝ (Fin 2))) (h7 : A.card = 7)
    (hD3 : (A.offDiag.image (fun p => dist p.1 p.2)).card = 3) (c : ℝ)
    (hc : c ∈ A.offDiag.image (fun p => dist p.1 p.2))
    (hbig : ∀ d ∈ A.offDiag.image (fun p => dist p.1 p.2), d ≠ c →
      8 ≤ OMA.S_erdos_132.pairMultiplicity A d) :
    (A.offDiag.filter (fun p => dist p.1 p.2 = c)).card ≤ 10 := by
  have hsum := Finset.card_eq_sum_card_image
    (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist p.1 p.2) A.offDiag
  rw [← Finset.add_sum_erase _ _ hc, Finset.offDiag_card, h7] at hsum
  have hcard : ((A.offDiag.image (fun p => dist p.1 p.2)).erase c).card = 2 := by
    rw [Finset.card_erase_of_mem hc, hD3]
  have hrest : ((A.offDiag.image (fun p => dist p.1 p.2)).erase c).card • 16 ≤
      ∑ d ∈ (A.offDiag.image (fun p => dist p.1 p.2)).erase c,
        (A.offDiag.filter (fun p => dist p.1 p.2 = d)).card := by
    apply Finset.card_nsmul_le_sum
    intro d hd
    have h8 := hbig d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
    unfold OMA.S_erdos_132.pairMultiplicity at h8
    omega
  rw [hcard, smul_eq_mul] at hrest
  omega

end OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H1

open OMA.P_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1_H1 in
open scoped Classical SimpleGraph in
theorem h1_proof : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1.H1 := by
  intro A h7 hD3 c hc hmax hbig
  have hcpos : 0 < c := by
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp hc
    exact dist_pos.mpr (Finset.mem_offDiag.mp hpq).2.2
  by_cases hQ : ∃ Q ⊆ A, Q.card = 4 ∧ ∀ p ∈ Q, ∀ q ∈ Q, dist p q ≠ c
  · exact Or.inl hQ
  right
  have hS := count_c A h7 hD3 c hc hbig
  -- the graph of pairs at distance other than `c`
  let H : SimpleGraph A :=
    { Adj := fun x y => x ≠ y ∧ dist (x : EuclideanSpace ℝ (Fin 2)) y ≠ c
      symm := ⟨fun x y h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
      loopless := ⟨fun x h => h.1 rfl⟩ }
  have hV : Fintype.card A = 7 := by simp [h7]
  -- no four points pairwise avoid `c`
  have hcf : H.CliqueFree 4 := by
    intro s hs
    apply hQ
    refine ⟨s.map (Function.Embedding.subtype _), ?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hp
      exact x.2
    · rw [Finset.card_map]
      exact hs.card_eq
    · intro p hp q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hp
      obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hq
      by_cases hxy : x = y
      · subst hxy
        simp only [Function.Embedding.coe_subtype, dist_self]
        exact hcpos.ne
      · exact (hs.isClique hx hy hxy).2
  -- the darts of `H` are the ordered pairs at distance other than `c`
  have hdart : Fintype.card H.Dart = (A.offDiag.filter (fun p => dist p.1 p.2 ≠ c)).card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun d => ⟨((d.fst : EuclideanSpace ℝ (Fin 2)), (d.snd : EuclideanSpace ℝ (Fin 2))), by
          simp only [Finset.mem_filter, Finset.mem_offDiag]
          exact ⟨⟨d.fst.2, d.snd.2, fun h => d.adj.1 (Subtype.ext h)⟩, d.adj.2⟩⟩
        invFun := fun p => ⟨(⟨p.1.1, (Finset.mem_offDiag.mp (Finset.mem_filter.mp p.2).1).1⟩,
            ⟨p.1.2, (Finset.mem_offDiag.mp (Finset.mem_filter.mp p.2).1).2.1⟩),
          ⟨fun h => (Finset.mem_offDiag.mp (Finset.mem_filter.mp p.2).1).2.2 (congrArg Subtype.val h),
            (Finset.mem_filter.mp p.2).2⟩⟩
        left_inv := fun d => rfl
        right_inv := fun p => rfl }
  have hT : 32 ≤ (A.offDiag.filter (fun p => dist p.1 p.2 ≠ c)).card := by
    have := Finset.card_filter_add_card_filter_not (s := A.offDiag)
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => dist p.1 p.2 = c)
    rw [Finset.offDiag_card, h7] at this
    simp only [ne_eq] at this ⊢
    omega
  have hedges : 16 ≤ H.edgeFinset.card := by
    have := H.dart_card_eq_twice_card_edges
    omega
  -- Turán: `H` is Turán-maximal, hence isomorphic to `T(7,3)`
  have hTM : H.IsTuranMaximal 3 := by
    refine ⟨hcf, fun G' _ hG' => ?_⟩
    have := hG'.card_edgeFinset_le
    simp only [hV] at this
    norm_num at this
    omega
  obtain ⟨φ⟩ := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph (by norm_num : 0 < 3)).mp hTM
  have φ' : H ≃g SimpleGraph.turanGraph 7 3 := hV ▸ φ
  let w : Fin 7 → EuclideanSpace ℝ (Fin 2) := fun i => ((φ'.symm i : A) : EuclideanSpace ℝ (Fin 2))
  have hmem : ∀ i, w i ∈ A := fun i => (φ'.symm i).2
  have hinj : Function.Injective w := Subtype.val_injective.comp φ'.symm.injective
  have same : ∀ i j : Fin 7, i ≠ j → ¬ (SimpleGraph.turanGraph 7 3).Adj i j → dist (w i) (w j) = c := by
    intro i j hij hT
    have hnot : ¬ H.Adj (φ'.symm i) (φ'.symm j) := by
      rw [φ'.symm.map_rel_iff]
      exact hT
    by_contra hne
    exact hnot ⟨fun h => hij (φ'.symm.injective h), hne⟩
  exact ⟨w 0, hmem 0, w 3, hmem 3, w 6, hmem 6, w 1, hmem 1, w 4, hmem 4,
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    hinj.ne (by decide), hinj.ne (by decide), hinj.ne (by decide),
    same 0 3 (by decide) (by decide), same 3 6 (by decide) (by decide),
    same 6 0 (by decide) (by decide), same 1 4 (by decide) (by decide)⟩
end Wrap1

namespace Wrap2

-- Step erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction erdos-132.R1.H1.R2.H3.R1.H1.R1.H2.R1
-- Credit: @MisterElmo
-- `dist_sq_eq` is copied from proofs/erdos-132.R1.H1.R2.H1.lean (@yhay81).
--
-- Proof. Put u = (0,0) and v = (s,0) with s = c² (coordinates X = (p-u)·(v-u), Y = (p-u)×(v-u), no
-- division). All three triangle vertices lie in the lens |p-u| ≤ c, |p-v| ≤ c. Two of them, p and q,
-- lie on the same side of the line uv. With p = (a,b), q = (d,e), b,e ≥ 0, a ≤ d and |p-q| = c the
-- lens bounds give a² + 2be ≤ b² and (s-d)² + 2be ≤ e². If b,e > 0 then b ≥ 2e and e ≥ 2b, absurd;
-- if b = 0 then p = u; if e = 0 then q = v. Either way a vertex is u or v, which is excluded.

namespace Erdos132N7Lens

abbrev Pt := EuclideanSpace ℝ (Fin 2)

lemma dist_sq_eq (p q : Pt) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- Coordinate along `v - u` (scaled by `|v - u|`). -/
noncomputable def cx (u v p : Pt) : ℝ := (p 0 - u 0) * (v 0 - u 0) + (p 1 - u 1) * (v 1 - u 1)

/-- Coordinate across `v - u` (scaled by `|v - u|`). -/
noncomputable def cy (u v p : Pt) : ℝ := (p 1 - u 1) * (v 0 - u 0) - (p 0 - u 0) * (v 1 - u 1)

lemma coord_sq (u v p q : Pt) :
    (cx u v p - cx u v q) ^ 2 + (cy u v p - cy u v q) ^ 2 = dist p q ^ 2 * dist v u ^ 2 := by
  rw [dist_sq_eq p q, dist_sq_eq v u]
  unfold cx cy
  ring

lemma eq_of_coord (u v p r : Pt) (c : ℝ) (hc : 0 < c) (hvu : dist v u = c)
    (h0 : cx u v p = cx u v r) (h1 : cy u v p = cy u v r) : p = r := by
  have h := coord_sq u v p r
  rw [h0, h1, hvu, sub_self, sub_self] at h
  have hs : 0 < c ^ 2 := pow_pos hc 2
  have h2 : dist p r ^ 2 = 0 := by
    have h3 : dist p r ^ 2 * c ^ 2 = 0 := by linarith [h]
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact h4
    · exact absurd h4 (ne_of_gt hs)
  have h5 : dist p r = 0 := by nlinarith [dist_nonneg (x := p) (y := r)]
  exact dist_eq_zero.mp h5

/-- Two points of the lens on one side of its axis, at distance equal to the axis length: one of
them is an end of the axis. -/
lemma lens_pair {s a b d e : ℝ} (hs : 0 < s) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hp1 : a ^ 2 + b ^ 2 ≤ s ^ 2) (hp2 : (a - s) ^ 2 + b ^ 2 ≤ s ^ 2)
    (hq1 : d ^ 2 + e ^ 2 ≤ s ^ 2) (hq2 : (d - s) ^ 2 + e ^ 2 ≤ s ^ 2)
    (hpq : (d - a) ^ 2 + (e - b) ^ 2 = s ^ 2) (had : a ≤ d) :
    (a = 0 ∧ b = 0) ∨ (d = s ∧ e = 0) := by
  have ha : 0 ≤ a := by nlinarith [sq_nonneg a, sq_nonneg b]
  have hd : d ≤ s := by nlinarith [sq_nonneg e, sq_nonneg (d - s)]
  have hda : 0 ≤ d - a := sub_nonneg.mpr had
  have hsd : 0 ≤ s - d := sub_nonneg.mpr hd
  have h1 : a ^ 2 + 2 * b * e ≤ b ^ 2 := by nlinarith [mul_nonneg ha hda]
  have h2 : (s - d) ^ 2 + 2 * b * e ≤ e ^ 2 := by nlinarith [mul_nonneg hda hsd]
  rcases eq_or_lt_of_le hb with hb0 | hbpos
  · left
    subst hb0
    exact ⟨by nlinarith [sq_nonneg a], rfl⟩
  · rcases eq_or_lt_of_le he with he0 | hepos
    · right
      subst he0
      exact ⟨by nlinarith [sq_nonneg (s - d)], rfl⟩
    · exfalso
      have hb2 : 2 * e ≤ b := by nlinarith [sq_nonneg a]
      have he2 : 2 * b ≤ e := by nlinarith [sq_nonneg (s - d)]
      linarith

lemma lens_pair_any {s a b d e : ℝ} (hs : 0 < s) (hbe : 0 ≤ b * e)
    (hp1 : a ^ 2 + b ^ 2 ≤ s ^ 2) (hp2 : (a - s) ^ 2 + b ^ 2 ≤ s ^ 2)
    (hq1 : d ^ 2 + e ^ 2 ≤ s ^ 2) (hq2 : (d - s) ^ 2 + e ^ 2 ≤ s ^ 2)
    (hpq : (d - a) ^ 2 + (e - b) ^ 2 = s ^ 2) :
    (a = 0 ∧ b = 0) ∨ (a = s ∧ b = 0) ∨ (d = 0 ∧ e = 0) ∨ (d = s ∧ e = 0) := by
  have hqp : (a - d) ^ 2 + (b - e) ^ 2 = s ^ 2 := by
    have h1 : (a - d) ^ 2 = (d - a) ^ 2 := by ring
    have h2 : (b - e) ^ 2 = (e - b) ^ 2 := by ring
    rw [h1, h2]
    exact hpq
  rcases mul_nonneg_iff.mp hbe with ⟨hb, he⟩ | ⟨hb, he⟩
  · rcases le_total a d with had | hda
    · rcases lens_pair hs hb he hp1 hp2 hq1 hq2 hpq had with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases lens_pair hs he hb hq1 hq2 hp1 hp2 hqp hda with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
  · have hb' : 0 ≤ -b := by linarith
    have he' : 0 ≤ -e := by linarith
    have hp1' : a ^ 2 + (-b) ^ 2 ≤ s ^ 2 := by rw [neg_sq]; exact hp1
    have hp2' : (a - s) ^ 2 + (-b) ^ 2 ≤ s ^ 2 := by rw [neg_sq]; exact hp2
    have hq1' : d ^ 2 + (-e) ^ 2 ≤ s ^ 2 := by rw [neg_sq]; exact hq1
    have hq2' : (d - s) ^ 2 + (-e) ^ 2 ≤ s ^ 2 := by rw [neg_sq]; exact hq2
    have hpq' : (d - a) ^ 2 + (-e - -b) ^ 2 = s ^ 2 := by
      have h : (-e - -b) ^ 2 = (e - b) ^ 2 := by ring
      rw [h]
      exact hpq
    have hqp' : (a - d) ^ 2 + (-b - -e) ^ 2 = s ^ 2 := by
      have h : (-b - -e) ^ 2 = (b - e) ^ 2 := by ring
      rw [h]
      exact hqp
    rcases le_total a d with had | hda
    · rcases lens_pair hs hb' he' hp1' hp2' hq1' hq2' hpq' had with h | h
      · exact Or.inl ⟨h.1, by linarith [h.2]⟩
      · exact Or.inr (Or.inr (Or.inr ⟨h.1, by linarith [h.2]⟩))
    · rcases lens_pair hs he' hb' hq1' hq2' hp1' hp2' hqp' hda with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨h.1, by linarith [h.2]⟩))
      · exact Or.inr (Or.inl ⟨h.1, by linarith [h.2]⟩)

/-- Two points within `c` of both ends of a segment `uv` of length `c`, at distance `c` from each
other and on the same side of the line `uv`: one of them is `u` or `v`. -/
lemma core (u v p q : Pt) (c : ℝ) (hc : 0 < c) (hvu : dist v u = c) (hpq : dist p q = c)
    (hpu : dist p u ≤ c) (hpv : dist p v ≤ c) (hqu : dist q u ≤ c) (hqv : dist q v ≤ c)
    (hsign : 0 ≤ cy u v p * cy u v q) : p = u ∨ p = v ∨ q = u ∨ q = v := by
  have hs : 0 < c ^ 2 := pow_pos hc 2
  have hu0 : cx u v u = 0 := by unfold cx; ring
  have hu1 : cy u v u = 0 := by unfold cy; ring
  have hv0 : cx u v v = c ^ 2 := by
    rw [← hvu, dist_sq_eq]
    unfold cx
    ring
  have hv1 : cy u v v = 0 := by unfold cy; ring
  have bound : ∀ r w : Pt, dist r w ≤ c →
      (cx u v r - cx u v w) ^ 2 + (cy u v r - cy u v w) ^ 2 ≤ (c ^ 2) ^ 2 := by
    intro r w hrw
    rw [coord_sq, hvu]
    have h0 : 0 ≤ dist r w := dist_nonneg
    have h2 : dist r w ^ 2 ≤ c ^ 2 := by nlinarith
    nlinarith [sq_nonneg c]
  have hp1 := bound p u hpu
  have hp2 := bound p v hpv
  have hq1 := bound q u hqu
  have hq2 := bound q v hqv
  rw [hu0, hu1, sub_zero, sub_zero] at hp1 hq1
  rw [hv0, hv1, sub_zero] at hp2 hq2
  have hpq' : (cx u v q - cx u v p) ^ 2 + (cy u v q - cy u v p) ^ 2 = (c ^ 2) ^ 2 := by
    rw [coord_sq, hvu, dist_comm, hpq]
    ring
  rcases lens_pair_any hs hsign hp1 hp2 hq1 hq2 hpq' with h | h | h | h
  · exact Or.inl (eq_of_coord u v p u c hc hvu (h.1.trans hu0.symm) (h.2.trans hu1.symm))
  · exact Or.inr (Or.inl
      (eq_of_coord u v p v c hc hvu (h.1.trans hv0.symm) (h.2.trans hv1.symm)))
  · exact Or.inr (Or.inr (Or.inl
      (eq_of_coord u v q u c hc hvu (h.1.trans hu0.symm) (h.2.trans hu1.symm))))
  · exact Or.inr (Or.inr (Or.inr
      (eq_of_coord u v q v c hc hvu (h.1.trans hv0.symm) (h.2.trans hv1.symm))))

end Erdos132N7Lens

theorem h2_proof : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1.H2 := by
  intro x y z u v c hux huy huz hvx hvy hvz hxy hyz hzx huv hux' huy' huz' hvx' hvy' hvz'
  have hc : 0 < c := by
    by_contra hc
    push_neg at hc
    have h0 : dist u x = 0 := le_antisymm (hux'.trans hc) dist_nonneg
    exact hux (dist_eq_zero.mp h0)
  have hvu : dist v u = c := by rw [dist_comm]; exact huv
  have hxu : dist x u ≤ c := by rw [dist_comm]; exact hux'
  have hyu : dist y u ≤ c := by rw [dist_comm]; exact huy'
  have hzu : dist z u ≤ c := by rw [dist_comm]; exact huz'
  have hxv : dist x v ≤ c := by rw [dist_comm]; exact hvx'
  have hyv : dist y v ≤ c := by rw [dist_comm]; exact hvy'
  have hzv : dist z v ≤ c := by rw [dist_comm]; exact hvz'
  have hpig : 0 ≤ Erdos132N7Lens.cy u v x * Erdos132N7Lens.cy u v y ∨
      0 ≤ Erdos132N7Lens.cy u v y * Erdos132N7Lens.cy u v z ∨
      0 ≤ Erdos132N7Lens.cy u v z * Erdos132N7Lens.cy u v x := by
    by_contra h
    push_neg at h
    obtain ⟨h1, h2, h3⟩ := h
    nlinarith [mul_pos_of_neg_of_neg h1 h2, sq_nonneg (Erdos132N7Lens.cy u v y)]
  rcases hpig with h | h | h
  · rcases Erdos132N7Lens.core u v x y c hc hvu hxy hxu hxv hyu hyv h with h' | h' | h' | h'
    · exact hux h'.symm
    · exact hvx h'.symm
    · exact huy h'.symm
    · exact hvy h'.symm
  · rcases Erdos132N7Lens.core u v y z c hc hvu hyz hyu hyv hzu hzv h with h' | h' | h' | h'
    · exact huy h'.symm
    · exact hvy h'.symm
    · exact huz h'.symm
    · exact hvz h'.symm
  · rcases Erdos132N7Lens.core u v z x c hc hvu hzx hzu hzv hxu hxv h with h' | h' | h' | h'
    · exact huz h'.symm
    · exact hvz h'.symm
    · exact hux h'.symm
    · exact hvx h'.symm
end Wrap2

theorem OMA.solution : OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1.H2 :=
  OMA.R_erdos_132_R1_H1_R2_H3_R1_H1_R1_H2_R1.main Wrap1.h1_proof Wrap2.h2_proof
