import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2 (the core of the exact bound).
The window n - 2 ≤ diam A is replaced by a tight normalization.

* H1: the exact bound for structured sets: a slab of width √n / 200, or at least 21 n / 25 points on one line.
* H2: the core, only for sets where two distances differ by exactly 1, two points are at most 2 √n apart,
  and diam A < n - 1 (so the conclusion is a contradiction).

Method: let g ≥ 1 be the smallest difference of two different distances (0 included). The set g⁻¹ • A is
still separated, its diameter is not larger, and the gap 1 is attained. If 1 is itself a distance, the
unit-distance case gives the bound. The close pair comes from a grid of cells of side √(2n).

H2 follows from the strong form of Erdos Problem 100, and H1 and H2 together give it back. H2 is open.
-/

-- Credit: @bigdegenenergy
-- Unit-distance case: copied from proofs/Erdos100.erdos_100.variants.strong.R4.H1.lean (via LTS Wiki)
-- Distance count: copied from reductions/Erdos100.erdos_100.variants.strong.R2.lean (Credit: @green-notes)

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
open Erdos100
open scoped EuclideanGeometry

private lemma finset_separated_max_ge_card :
    ∀ (k : ℕ) (S : Finset ℝ), S.card = k →
      (∀ x ∈ S, (1 : ℝ) ≤ x) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → (1 : ℝ) ≤ |x - y|) →
      ∀ hk : 0 < k, ∃ m ∈ S, (k : ℝ) ≤ m := by
  intro k
  induction k with
  | zero => intro _ _ _ _ hk; exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    intro S hcard hge1 hsep _
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.max' hSne
    have hm_mem : m ∈ S := Finset.max'_mem S hSne
    cases k with
    | zero =>
      exact ⟨m, hm_mem, by simpa using hge1 m hm_mem⟩
    | succ k' =>
      let S' := S.erase m
      have hcard' : S'.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hm_mem, hcard]
        omega
      have hge1' : ∀ x ∈ S', (1 : ℝ) ≤ x := fun x hx => hge1 x (Finset.mem_of_mem_erase hx)
      have hsep' : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → (1 : ℝ) ≤ |x - y| :=
        fun x hx y hy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      obtain ⟨m', hm'_mem, hm'_ge⟩ := ih S' hcard' hge1' hsep' (Nat.succ_pos k')
      have hm'_ne : m' ≠ m := Finset.ne_of_mem_erase hm'_mem
      have hm'_in : m' ∈ S := Finset.mem_of_mem_erase hm'_mem
      have hm'_le : m' ≤ m := Finset.le_max' S m' hm'_in
      have hdiff : (1 : ℝ) ≤ m - m' := by
        have habs := hsep m hm_mem m' hm'_in hm'_ne.symm
        rwa [abs_of_nonneg (sub_nonneg.mpr hm'_le)] at habs
      refine ⟨m, hm_mem, ?_⟩
      push_cast at hm'_ge ⊢
      linarith

private lemma ncard_distances_le_diam (A : Finset ℝ²)
    (hsep : Erdos100.DistancesSeparated A) :
    ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) ≤
      Metric.diam (A : Set ℝ²) := by
  classical
  let S : Set ℝ := { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }
  have hS_fin : S.Finite := by
    refine ((A.finite_toSet.prod A.finite_toSet).image (fun pq : ℝ² × ℝ² => dist pq.1 pq.2)).subset ?_
    rintro d ⟨p, hp, q, hq, _, rfl⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  rw [Set.ncard_eq_toFinset_card S hS_fin]
  by_cases hne : hS_fin.toFinset.Nonempty
  · have hpos : 0 < hS_fin.toFinset.card := Finset.card_pos.mpr hne
    have hge1 : ∀ x ∈ hS_fin.toFinset, (1 : ℝ) ≤ x := by
      intro x hx
      rw [Set.Finite.mem_toFinset] at hx
      obtain ⟨p, hp, q, hq, hpq, rfl⟩ := hx
      have hne0 : dist p q ≠ dist p p := by
        rw [dist_self]
        exact dist_ne_zero.mpr hpq
      have h1 := hsep p q p p hp hq hp hp hne0
      rw [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h1
      exact h1
    have hsepS : ∀ x ∈ hS_fin.toFinset, ∀ y ∈ hS_fin.toFinset, x ≠ y → (1 : ℝ) ≤ |x - y| := by
      intro x hx y hy hxy
      rw [Set.Finite.mem_toFinset] at hx hy
      obtain ⟨p₁, hp₁, q₁, hq₁, _, rfl⟩ := hx
      obtain ⟨p₂, hp₂, q₂, hq₂, _, rfl⟩ := hy
      exact hsep p₁ q₁ p₂ q₂ hp₁ hq₁ hp₂ hq₂ hxy
    obtain ⟨m, hm_mem, hm_ge⟩ :=
      finset_separated_max_ge_card hS_fin.toFinset.card hS_fin.toFinset rfl hge1 hsepS hpos
    rw [Set.Finite.mem_toFinset] at hm_mem
    obtain ⟨p, hp, q, hq, _, rfl⟩ := hm_mem
    exact le_trans hm_ge (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp [Metric.diam_nonneg]

private lemma dist_sq_eq_coords (p q : ℝ²) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private noncomputable def cx (u v p : ℝ²) : ℝ :=
  (p 0 - (u 0 + v 0) / 2) * (v 0 - u 0) + (p 1 - (u 1 + v 1) / 2) * (v 1 - u 1)

private noncomputable def cy (u v p : ℝ²) : ℝ :=
  (p 0 - (u 0 + v 0) / 2) * (-(v 1 - u 1)) + (p 1 - (u 1 + v 1) / 2) * (v 0 - u 0)

private lemma unit_vec_sq {u v : ℝ²} (huv : dist u v = 1) :
    (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = 1 := by
  have h := dist_sq_eq_coords u v
  rw [huv] at h
  nlinarith

private lemma dist_sq_eq_cx_cy {u v : ℝ²} (huv : dist u v = 1) (p q : ℝ²) :
    dist p q ^ 2 = (cx u v p - cx u v q) ^ 2 + (cy u v p - cy u v q) ^ 2 := by
  have he := unit_vec_sq huv
  rw [dist_sq_eq_coords p q]
  simp only [cx, cy]
  nlinarith [sq_nonneg (p 0 - q 0), sq_nonneg (p 1 - q 1)]

private lemma cx_u {u v : ℝ²} (huv : dist u v = 1) : cx u v u = -(1 / 2) := by
  have he := unit_vec_sq huv
  simp only [cx]
  nlinarith

private lemma cy_u (u v : ℝ²) : cy u v u = 0 := by
  simp only [cy]
  ring

private lemma cx_v {u v : ℝ²} (huv : dist u v = 1) : cx u v v = 1 / 2 := by
  have he := unit_vec_sq huv
  simp only [cx]
  nlinarith

private lemma cy_v (u v : ℝ²) : cy u v v = 0 := by
  simp only [cy]
  ring

private lemma abs_sub_eq_one_imp_zero {a b x1 x2 d : ℝ}
    (ha2 : a ^ 2 = x1 ^ 2 + d ^ 2)
    (hb2 : b ^ 2 = x2 ^ 2 + d ^ 2)
    (hx : (x1 - x2) ^ 2 = 1)
    (h : |a - b| = 1) : d = 0 := by
  have hsq : (a - b) ^ 2 = 1 := by rw [← sq_abs, h]; ring
  have h2ab : 2 * a * b = a ^ 2 + b ^ 2 - 1 := by linarith
  have h4 : (2 * a * b) ^ 2 = 4 * a ^ 2 * b ^ 2 := by ring
  have hd2 : d ^ 2 = 0 := by
    have hdiff : (a ^ 2 + b ^ 2 - 1) ^ 2 - 4 * a ^ 2 * b ^ 2 =
        ((x1 - x2) ^ 2) * (x1 + x2) ^ 2 - 2 * (x1 ^ 2 + x2 ^ 2) + 1 - 4 * d ^ 2 := by
      rw [ha2, hb2]
      ring
    rw [hx] at hdiff
    have hzero : (a ^ 2 + b ^ 2 - 1) ^ 2 - 4 * a ^ 2 * b ^ 2 = 0 := by
      rw [← h2ab, h4]; ring
    nlinarith
  exact sq_eq_zero_iff.mp hd2

private lemma one_le_dist_of_sep {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) : (1 : ℝ) ≤ dist p q := by
  have hne : dist p q ≠ dist p p := by
    rw [dist_self]
    exact dist_ne_zero.mpr hpq
  have h := hsep p q p p hp hq hp hp hne
  rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at h

private lemma dist_eq_one_or_two_le {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {u v : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (huv : dist u v = 1)
    {p q : ℝ²} (hp : p ∈ A) (hq : q ∈ A) (hpq : p ≠ q) :
    dist p q = 1 ∨ (2 : ℝ) ≤ dist p q := by
  by_cases h1 : dist p q = 1
  · exact Or.inl h1
  · right
    have hge1 := one_le_dist_of_sep hsep hp hq hpq
    have hne : dist p q ≠ dist u v := by rw [huv]; exact h1
    have h := hsep p q u v hp hq hu hv hne
    rw [huv, abs_of_nonneg (by linarith)] at h
    linarith

private lemma gap_le_max'_sub_min' {S : Finset ℝ} (hne : S.Nonempty) {c : ℝ}
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c ≤ |s - t|) :
    ((S.card : ℝ) - 1) * c ≤ S.max' hne - S.min' hne := by
  induction hn : S.card generalizing S with
  | zero => exact absurd hn (Finset.card_ne_zero.mpr hne)
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, Nat.cast_one, sub_self, zero_mul]
      linarith [Finset.min'_le S (S.max' hne) (Finset.max'_mem S hne)]
    | succ k' =>
      set m := S.min' hne
      have hmS : m ∈ S := Finset.min'_mem S hne
      set T := S.erase m
      have hTcard : T.card = k' + 1 := by
        rw [Finset.card_erase_of_mem hmS, hn]
        omega
      have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
      have hTsep : ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c ≤ |s - t| :=
        fun s hs t ht hst => hsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht) hst
      have hih := ih hTne hTsep hTcard
      set m' := T.min' hTne
      have hm'T : m' ∈ T := Finset.min'_mem T hTne
      have hm'S : m' ∈ S := Finset.mem_of_mem_erase hm'T
      have hm'ne : m' ≠ m := Finset.ne_of_mem_erase hm'T
      have hm_le : m ≤ m' := Finset.min'_le S m' hm'S
      have hgap : c ≤ m' - m := by
        have h := hsep m' hm'S m hmS hm'ne
        rwa [abs_of_nonneg (by linarith)] at h
      have hmax : T.max' hTne ≤ S.max' hne :=
        Finset.le_max' S (T.max' hTne) (Finset.mem_of_mem_erase (Finset.max'_mem T hTne))
      push_cast at hih ⊢
      linarith

private lemma mem_axis_or_perp {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {u v w : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (huv : dist u v = 1) :
    cx u v w = 0 ∨ cy u v w = 0 := by
  by_cases heq : dist w u = dist w v
  · left
    have h1 := dist_sq_eq_cx_cy huv w u
    have h2 := dist_sq_eq_cx_cy huv w v
    rw [cx_u huv, cy_u] at h1
    rw [cx_v huv, cy_v] at h2
    have hsq : dist w u ^ 2 = dist w v ^ 2 := by rw [heq]
    nlinarith
  · right
    have hge : (1 : ℝ) ≤ |dist w u - dist w v| := hsep w u w v hw hu hw hv heq
    have hle : |dist w u - dist w v| ≤ 1 := by
      rw [abs_le]
      constructor
      · linarith [dist_triangle w u v, dist_comm u v]
      · linarith [dist_triangle w v u, dist_comm v u]
    have habs : |dist w u - dist w v| = 1 := le_antisymm hle hge
    have h1 : dist w u ^ 2 = (cx u v w + 1 / 2) ^ 2 + cy u v w ^ 2 := by
      have h := dist_sq_eq_cx_cy huv w u
      rw [cx_u huv, cy_u] at h
      linarith
    have h2 : dist w v ^ 2 = (cx u v w - 1 / 2) ^ 2 + cy u v w ^ 2 := by
      have h := dist_sq_eq_cx_cy huv w v
      rw [cx_v huv, cy_v] at h
      linarith
    exact abs_sub_eq_one_imp_zero h1 h2 (by ring) habs

private lemma not_both_zero {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {u v w : ℝ²} (hu : u ∈ A) (hw : w ∈ A) (huv : dist u v = 1)
    (hx : cx u v w = 0) (hy : cy u v w = 0) : False := by
  have hwu : w ≠ u := by
    intro h
    subst h
    have := cx_u huv
    linarith
  have hge := one_le_dist_of_sep hsep hw hu hwu
  have hsq := dist_sq_eq_cx_cy huv w u
  rw [hx, hy, cx_u huv, cy_u] at hsq
  nlinarith

private lemma two_le_on_line_of_perp {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {u v w p q : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hp : p ∈ A) (hq : q ∈ A)
    (huv : dist u v = 1)
    (hwx : cx u v w = 0) (hwy : cy u v w ≠ 0)
    (hpy : cy u v p = 0) (hqy : cy u v q = 0)
    (hpq : p ≠ q) (hpv : cx u v p ≠ 1 / 2) (hqv : cx u v q ≠ 1 / 2) :
    (2 : ℝ) ≤ |cx u v p - cx u v q| := by
  have hdpq : dist p q = |cx u v p - cx u v q| := by
    have h := dist_sq_eq_cx_cy huv p q
    rw [hpy, hqy, sub_zero, zero_pow two_ne_zero, add_zero] at h
    have h2 : dist p q ^ 2 = |cx u v p - cx u v q| ^ 2 := by rw [sq_abs]; exact h
    nlinarith [dist_nonneg (x := p) (y := q), abs_nonneg (cx u v p - cx u v q)]
  rcases dist_eq_one_or_two_le hsep hu hv huv hp hq hpq with h1 | h2
  · exfalso
    have hcx_sq : (cx u v p - cx u v q) ^ 2 = 1 := by
      rw [← sq_abs, ← hdpq, h1]; ring
    by_cases heq : dist w p = dist w q
    · have h1' := dist_sq_eq_cx_cy huv w p
      have h2' := dist_sq_eq_cx_cy huv w q
      rw [hwx, hpy] at h1'
      rw [hwx, hqy] at h2'
      have hsq : dist w p ^ 2 = dist w q ^ 2 := by rw [heq]
      have hsum : cx u v p + cx u v q = 0 := by
        have : (cx u v p - cx u v q) * (cx u v p + cx u v q) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with hdiff | hadd
        · exfalso; rw [hdiff] at hcx_sq; norm_num at hcx_sq
        · exact hadd
      have hcases : cx u v p - cx u v q = 1 ∨ cx u v p - cx u v q = -1 := by
        have : (cx u v p - cx u v q - 1) * (cx u v p - cx u v q + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h' | h' <;> [left; right] <;> linarith
      rcases hcases with h' | h'
      · exact hpv (by linarith)
      · exact hqv (by linarith)
    · have hge : (1 : ℝ) ≤ |dist w p - dist w q| := hsep w p w q hw hp hw hq heq
      have hle : |dist w p - dist w q| ≤ 1 := by
        rw [abs_le]
        constructor
        · linarith [dist_triangle w p q, dist_comm p q]
        · linarith [dist_triangle w q p, dist_comm q p]
      have habs : |dist w p - dist w q| = 1 := le_antisymm hle hge
      have h1' : dist w p ^ 2 = cx u v p ^ 2 + cy u v w ^ 2 := by
        have h := dist_sq_eq_cx_cy huv w p
        rw [hwx, hpy] at h; linarith
      have h2' : dist w q ^ 2 = cx u v q ^ 2 + cy u v w ^ 2 := by
        have h := dist_sq_eq_cx_cy huv w q
        rw [hwx, hqy] at h; linarith
      exact hwy (abs_sub_eq_one_imp_zero h1' h2' hcx_sq habs)
  · linarith

private lemma two_le_on_perp {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {u v w1 w2 : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (hw1 : w1 ∈ A) (hw2 : w2 ∈ A)
    (huv : dist u v = 1)
    (hx1 : cx u v w1 = 0) (hx2 : cx u v w2 = 0) (hne : w1 ≠ w2) :
    (2 : ℝ) ≤ |cy u v w1 - cy u v w2| := by
  have hd : dist w1 w2 = |cy u v w1 - cy u v w2| := by
    have h := dist_sq_eq_cx_cy huv w1 w2
    rw [hx1, hx2, sub_self, zero_pow two_ne_zero, zero_add] at h
    have h2 : dist w1 w2 ^ 2 = |cy u v w1 - cy u v w2| ^ 2 := by rw [sq_abs]; exact h
    nlinarith [dist_nonneg (x := w1) (y := w2), abs_nonneg (cy u v w1 - cy u v w2)]
  rcases dist_eq_one_or_two_le hsep hu hv huv hw1 hw2 hne with h1 | h2
  · exfalso
    have hcy_sq : (cy u v w1 - cy u v w2) ^ 2 = 1 := by
      rw [← sq_abs, ← hd, h1]; ring
    by_cases heq : dist u w1 = dist u w2
    · have h1' := dist_sq_eq_cx_cy huv u w1
      have h2' := dist_sq_eq_cx_cy huv u w2
      rw [cx_u huv, cy_u, hx1] at h1'
      rw [cx_u huv, cy_u, hx2] at h2'
      have hsq : dist u w1 ^ 2 = dist u w2 ^ 2 := by rw [heq]
      have hsum : cy u v w1 + cy u v w2 = 0 := by
        have : (cy u v w1 - cy u v w2) * (cy u v w1 + cy u v w2) = 0 := by nlinarith
        rcases mul_eq_zero.mp this with hdiff | hadd
        · exfalso; rw [hdiff] at hcy_sq; norm_num at hcy_sq
        · exact hadd
      have hwy1_sq : cy u v w1 ^ 2 = 1 / 4 := by nlinarith
      have huw1 : u ≠ w1 := by
        intro h; subst h; have := cx_u huv; linarith
      have hge1 := one_le_dist_of_sep hsep hu hw1 huw1
      nlinarith
    · have hge : (1 : ℝ) ≤ |dist u w1 - dist u w2| := hsep u w1 u w2 hu hw1 hu hw2 heq
      have hle : |dist u w1 - dist u w2| ≤ 1 := by
        rw [abs_le]
        constructor
        · linarith [dist_triangle u w1 w2, dist_comm w1 w2]
        · linarith [dist_triangle u w2 w1, dist_comm w2 w1]
      have habs : |dist u w1 - dist u w2| = 1 := le_antisymm hle hge
      have h1' : dist u w1 ^ 2 = cy u v w1 ^ 2 + (-(1 / 2 : ℝ)) ^ 2 := by
        have h := dist_sq_eq_cx_cy huv u w1
        rw [cx_u huv, cy_u, hx1] at h; linarith
      have h2' : dist u w2 ^ 2 = cy u v w2 ^ 2 + (-(1 / 2 : ℝ)) ^ 2 := by
        have h := dist_sq_eq_cx_cy huv u w2
        rw [cx_u huv, cy_u, hx2] at h; linarith
      have h0 := abs_sub_eq_one_imp_zero h1' h2' hcy_sq habs
      norm_num at h0
  · linarith

private lemma small_gap_contra {A : Finset ℝ²} (hsep : DistancesSeparated A)
    {u v w z : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (hw : w ∈ A) (hz : z ∈ A)
    (huv : dist u v = 1)
    (hwx : cx u v w = 0) (hwy : (18 : ℝ) ≤ |cy u v w|)
    (hzy : cy u v z = 0)
    (hzx : (1 / 2 < cx u v z ∧ cx u v z < 11 / 2) ∨ (-(11 / 2) < cx u v z ∧ cx u v z < -(1 / 2))) :
    False := by
  have hwy2 : (18 : ℝ) ^ 2 ≤ cy u v w ^ 2 := by
    rw [← sq_abs (cy u v w)]; nlinarith [abs_nonneg (cy u v w)]
  have hwz_ge : (18 : ℝ) ≤ dist w z := by
    have h := dist_sq_eq_cx_cy huv w z
    rw [hwx, hzy] at h
    nlinarith [dist_nonneg (x := w) (y := z), sq_nonneg (cx u v z)]
  rcases hzx with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have hwv_ge : (18 : ℝ) ≤ dist w v := by
      have h := dist_sq_eq_cx_cy huv w v
      rw [hwx, cy_v] at h
      nlinarith [dist_nonneg (x := w) (y := v), sq_nonneg (cx u v v)]
    have h1 := dist_sq_eq_cx_cy huv w z
    have h2 := dist_sq_eq_cx_cy huv w v
    rw [hwx, hzy] at h1
    rw [hwx, cx_v huv, cy_v] at h2
    have hdiff : dist w z ^ 2 - dist w v ^ 2 = (cx u v z - 1 / 2) * (cx u v z + 1 / 2) := by
      nlinarith
    have hpos : 0 < dist w z ^ 2 - dist w v ^ 2 := by nlinarith
    have hlt30 : dist w z ^ 2 - dist w v ^ 2 < 30 := by nlinarith
    have hne : dist w z ≠ dist w v := by
      intro heq; rw [heq, sub_self] at hpos; linarith
    have hge1 := hsep w z w v hw hz hw hv hne
    have hgt : dist w v < dist w z := by nlinarith [dist_nonneg (x := w) (y := z), dist_nonneg (x := w) (y := v)]
    rw [abs_of_pos (by linarith)] at hge1
    have hprod : (dist w z - dist w v) * (dist w z + dist w v) = dist w z ^ 2 - dist w v ^ 2 := by ring
    nlinarith
  · have hwu_ge : (18 : ℝ) ≤ dist w u := by
      have h := dist_sq_eq_cx_cy huv w u
      rw [hwx, cy_u] at h
      nlinarith [dist_nonneg (x := w) (y := u), sq_nonneg (cx u v u)]
    have h1 := dist_sq_eq_cx_cy huv w z
    have h2 := dist_sq_eq_cx_cy huv w u
    rw [hwx, hzy] at h1
    rw [hwx, cx_u huv, cy_u] at h2
    have hdiff : dist w z ^ 2 - dist w u ^ 2 = (-(1 / 2) - cx u v z) * (1 / 2 - cx u v z) := by
      nlinarith
    have hpos : 0 < dist w z ^ 2 - dist w u ^ 2 := by nlinarith
    have hlt30 : dist w z ^ 2 - dist w u ^ 2 < 30 := by nlinarith
    have hne : dist w z ≠ dist w u := by
      intro heq; rw [heq, sub_self] at hpos; linarith
    have hge1 := hsep w z w u hw hz hw hu hne
    have hgt : dist w u < dist w z := by nlinarith [dist_nonneg (x := w) (y := z), dist_nonneg (x := w) (y := u)]
    rw [abs_of_pos (by linarith)] at hge1
    have hprod : (dist w z - dist w u) * (dist w z + dist w u) = dist w z ^ 2 - dist w u ^ 2 := by ring
    nlinarith

private lemma exists_close_in_xs {S : Finset ℝ} {a n : ℕ} {D : ℝ}
    (hcard : S.card = a - 1) (ha3 : 3 ≤ a) (h2a : n ≤ 2 * a)
    (hmem : (-(1 / 2 : ℝ)) ∈ S)
    (hsep : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → (2 : ℝ) ≤ |s - t|)
    (hsplit : ∀ t ∈ S, t ≤ -(1 / 2) ∨ 1 / 2 < t)
    (hD1 : ∀ s ∈ S, ∀ t ∈ S, s - t ≤ D)
    (hD2 : ∀ t ∈ S, 1 / 2 - t ≤ D)
    (hDlt : D < (n : ℝ) - 1) :
    ∃ t ∈ S, (1 / 2 < t ∧ t < 11 / 2) ∨ (-(11 / 2) < t ∧ t < -(1 / 2)) := by
  classical
  by_contra hnone
  push Not at hnone
  set L := S.filter (fun t : ℝ => t ≤ -(1 / 2))
  set R := S.filter (fun t : ℝ => 1 / 2 < t)
  have hdisj : Disjoint L R := by
    rw [Finset.disjoint_filter]
    intro t _ h1 h2; linarith
  have hunion : L ∪ R = S := by
    ext t
    simp only [L, R, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    · intro ht
      rcases hsplit t ht with h1 | h2
      · exact Or.inl ⟨ht, h1⟩
      · exact Or.inr ⟨ht, h2⟩
  have hcards : L.card + R.card = a - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
  have hLmem : (-(1 / 2 : ℝ)) ∈ L := Finset.mem_filter.mpr ⟨hmem, le_refl _⟩
  have hLne : L.Nonempty := ⟨-(1 / 2), hLmem⟩
  have hLsep : ∀ s ∈ L, ∀ t ∈ L, s ≠ t → (2 : ℝ) ≤ |s - t| :=
    fun s hs t ht => hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
  by_cases hRne : R.Nonempty
  · have hRsep : ∀ s ∈ R, ∀ t ∈ R, s ≠ t → (2 : ℝ) ≤ |s - t| :=
      fun s hs t ht => hsep s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1
    have hLgap := gap_le_max'_sub_min' hLne hLsep
    have hRgap := gap_le_max'_sub_min' hRne hRsep
    have hLmax : L.max' hLne = -(1 / 2) := by
      apply le_antisymm
      · exact (Finset.mem_filter.mp (Finset.max'_mem L hLne)).2
      · exact Finset.le_max' L (-(1 / 2)) hLmem
    have hRmin : (11 / 2 : ℝ) ≤ R.min' hRne := by
      have hm := Finset.mem_filter.mp (Finset.min'_mem R hRne)
      exact (hnone (R.min' hRne) hm.1).1 hm.2
    have hdiam : R.max' hRne - L.min' hLne ≤ D :=
      hD1 _ (Finset.mem_filter.mp (Finset.max'_mem R hRne)).1
        _ (Finset.mem_filter.mp (Finset.min'_mem L hLne)).1
    have h2a' : (n : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast h2a
    have hcards' : (L.card : ℝ) + (R.card : ℝ) = (a : ℝ) - 1 := by
      have h1 : (L.card + R.card : ℕ) = a - 1 := hcards
      have h2 : ((L.card + R.card : ℕ) : ℝ) = ((a - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ a), Nat.cast_one] at h2
      exact h2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hRne
    have hLcard : L.card = a - 1 := by rw [hRne, Finset.card_empty, add_zero] at hcards; exact hcards
    set F := L.erase (-(1 / 2))
    have hFcard : F.card = a - 2 := by
      rw [Finset.card_erase_of_mem hLmem, hLcard]; omega
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    have hFsep : ∀ s ∈ F, ∀ t ∈ F, s ≠ t → (2 : ℝ) ≤ |s - t| :=
      fun s hs t ht => hLsep s (Finset.mem_of_mem_erase hs) t (Finset.mem_of_mem_erase ht)
    have hFgap := gap_le_max'_sub_min' hFne hFsep
    have hFmax : F.max' hFne ≤ -(11 / 2) := by
      have hmF := Finset.max'_mem F hFne
      have hmL := Finset.mem_filter.mp (Finset.mem_of_mem_erase hmF)
      have hmne : F.max' hFne ≠ -(1 / 2) := Finset.ne_of_mem_erase hmF
      have hlt : F.max' hFne < -(1 / 2) := lt_of_le_of_ne hmL.2 hmne
      have hge := (hnone (F.max' hFne) hmL.1).2
      by_contra hnot
      push Not at hnot
      linarith [hge hnot]
    have hdiam : 1 / 2 - F.min' hFne ≤ D :=
      hD2 _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase (Finset.min'_mem F hFne))).1
    have h2a' : (n : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast h2a
    have hFcard' : (F.card : ℝ) = (a : ℝ) - 2 := by
      rw [hFcard, Nat.cast_sub (by omega : 2 ≤ a)]; norm_num
    linarith

private lemma diam_ge_of_unit_dist {n : ℕ} (hn : 40 ≤ n) {A : Finset ℝ²}
    (hcard : A.card = n) (hsep : DistancesSeparated A)
    {u v : ℝ²} (hu : u ∈ A) (hv : v ∈ A) (huv : dist u v = 1) :
    Metric.diam (A : Set ℝ²) ≥ (n : ℝ) - 1 := by
  classical
  by_contra hlt
  push Not at hlt
  set D := Metric.diam (A : Set ℝ²)
  have hdiam_mem : ∀ p ∈ A, ∀ q ∈ A, dist p q ≤ D :=
    fun p hp q hq => Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  set A_L := A.filter (fun p => cy u v p = 0)
  set A_P := A.filter (fun p => cx u v p = 0)
  have hdisj : Disjoint A_L A_P := by
    rw [Finset.disjoint_filter]
    intro p hp hpy hpx
    exact not_both_zero hsep hu hp huv hpx hpy
  have hunion : A_L ∪ A_P = A := by
    ext p
    simp only [A_L, A_P, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    · intro hp
      rcases mem_axis_or_perp hsep hu hv hp huv with hx | hy
      · exact Or.inr ⟨hp, hx⟩
      · exact Or.inl ⟨hp, hy⟩
  have hcards : A_L.card + A_P.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard]
  have hcx_inj : Set.InjOn (cx u v) (A_L : Set ℝ²) := by
    intro p hp q hq heq
    have hpy : cy u v p = 0 := (Finset.mem_filter.mp hp).2
    have hqy : cy u v q = 0 := (Finset.mem_filter.mp hq).2
    have hsq := dist_sq_eq_cx_cy huv p q
    rw [heq, hpy, hqy] at hsq
    have h0 : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
    exact dist_eq_zero.mp h0
  have hcy_inj : Set.InjOn (cy u v) (A_P : Set ℝ²) := by
    intro p hp q hq heq
    have hpx : cx u v p = 0 := (Finset.mem_filter.mp hp).2
    have hqx : cx u v q = 0 := (Finset.mem_filter.mp hq).2
    have hsq := dist_sq_eq_cx_cy huv p q
    rw [heq, hpx, hqx] at hsq
    have h0 : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
    exact dist_eq_zero.mp h0
  set xs := A_L.image (cx u v)
  set ys := A_P.image (cy u v)
  have hxs_card : xs.card = A_L.card := Finset.card_image_of_injOn hcx_inj
  have hys_card : ys.card = A_P.card := Finset.card_image_of_injOn hcy_inj
  have huL : u ∈ A_L := Finset.mem_filter.mpr ⟨hu, cy_u u v⟩
  have hvL : v ∈ A_L := Finset.mem_filter.mpr ⟨hv, cy_v u v⟩
  have hu_xs : (-(1 / 2 : ℝ)) ∈ xs := Finset.mem_image.mpr ⟨u, huL, cx_u huv⟩
  have hv_xs : (1 / 2 : ℝ) ∈ xs := Finset.mem_image.mpr ⟨v, hvL, cx_v huv⟩
  have hxs_diam : ∀ s ∈ xs, ∀ t ∈ xs, s - t ≤ D := by
    intro s hs t ht
    obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨q, hqL, rfl⟩ := Finset.mem_image.mp ht
    have hpy := (Finset.mem_filter.mp hpL).2
    have hqy := (Finset.mem_filter.mp hqL).2
    have hsq := dist_sq_eq_cx_cy huv p q
    rw [hpy, hqy, sub_zero, zero_pow two_ne_zero, add_zero] at hsq
    have hle := hdiam_mem p (Finset.mem_filter.mp hpL).1 q (Finset.mem_filter.mp hqL).1
    nlinarith [dist_nonneg (x := p) (y := q)]
  by_cases hPne : A_P.Nonempty
  · obtain ⟨w0, hw0P⟩ := hPne
    have hw0A : w0 ∈ A := (Finset.mem_filter.mp hw0P).1
    have hw0x : cx u v w0 = 0 := (Finset.mem_filter.mp hw0P).2
    have hw0y : cy u v w0 ≠ 0 := fun hy => not_both_zero hsep hu hw0A huv hw0x hy
    set xs' := xs.erase (1 / 2)
    have hxs'_card : xs'.card = A_L.card - 1 := by
      rw [Finset.card_erase_of_mem hv_xs, hxs_card]
    have hu_xs' : (-(1 / 2 : ℝ)) ∈ xs' :=
      Finset.mem_erase.mpr ⟨by norm_num, hu_xs⟩
    have hxs'_ne : xs'.Nonempty := ⟨-(1 / 2), hu_xs'⟩
    have hxs'_sep : ∀ s ∈ xs', ∀ t ∈ xs', s ≠ t → (2 : ℝ) ≤ |s - t| := by
      intro s hs t ht hst
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hs)
      obtain ⟨q, hqL, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ht)
      have hpq : p ≠ q := fun h => hst (congrArg (cx u v) h)
      exact two_le_on_line_of_perp hsep hu hv hw0A
        (Finset.mem_filter.mp hpL).1 (Finset.mem_filter.mp hqL).1 huv
        hw0x hw0y (Finset.mem_filter.mp hpL).2 (Finset.mem_filter.mp hqL).2 hpq
        (Finset.ne_of_mem_erase hs) (Finset.ne_of_mem_erase ht)
    have hL2 : 2 ≤ A_L.card := by
      have huv_ne : u ≠ v := by intro h; subst h; rw [dist_self] at huv; norm_num at huv
      exact Finset.one_lt_card.mpr ⟨u, huL, v, hvL, huv_ne⟩
    have hxs'_gap := gap_le_max'_sub_min' hxs'_ne hxs'_sep
    have hxs'_le_D : xs'.max' hxs'_ne - xs'.min' hxs'_ne ≤ D :=
      hxs_diam _ (Finset.mem_of_mem_erase (Finset.max'_mem xs' hxs'_ne))
        _ (Finset.mem_of_mem_erase (Finset.min'_mem xs' hxs'_ne))
    have hxs'_card_r : (xs'.card : ℝ) = (A_L.card : ℝ) - 1 := by
      rw [hxs'_card, Nat.cast_sub (by omega : 1 ≤ A_L.card), Nat.cast_one]
    have h2a_le : 2 * A_L.card ≤ n + 2 := by
      have hreal : (2 * (A_L.card : ℝ) - 4) < (n : ℝ) - 1 := by linarith
      have : (2 * A_L.card : ℝ) < (n + 3 : ℝ) := by linarith
      have : 2 * A_L.card < n + 3 := by exact_mod_cast this
      omega
    have hb_ge19 : 19 ≤ A_P.card := by omega
    have hys_ne : ys.Nonempty := Finset.card_pos.mp (by omega)
    have hys_sep : ∀ s ∈ ys, ∀ t ∈ ys, s ≠ t → (2 : ℝ) ≤ |s - t| := by
      intro s hs t ht hst
      obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨q, hqP, rfl⟩ := Finset.mem_image.mp ht
      have hpq : p ≠ q := fun h => hst (congrArg (cy u v) h)
      exact two_le_on_perp hsep hu hv
        (Finset.mem_filter.mp hpP).1 (Finset.mem_filter.mp hqP).1 huv
        (Finset.mem_filter.mp hpP).2 (Finset.mem_filter.mp hqP).2 hpq
    have hys_gap := gap_le_max'_sub_min' hys_ne hys_sep
    have hys_le_D : ys.max' hys_ne - ys.min' hys_ne ≤ D := by
      obtain ⟨p, hpP, hp_eq⟩ := Finset.mem_image.mp (Finset.max'_mem ys hys_ne)
      obtain ⟨q, hqP, hq_eq⟩ := Finset.mem_image.mp (Finset.min'_mem ys hys_ne)
      have hsq := dist_sq_eq_cx_cy huv p q
      rw [(Finset.mem_filter.mp hpP).2, (Finset.mem_filter.mp hqP).2, sub_self,
        zero_pow two_ne_zero, zero_add] at hsq
      have hle := hdiam_mem p (Finset.mem_filter.mp hpP).1 q (Finset.mem_filter.mp hqP).1
      rw [← hp_eq, ← hq_eq]
      nlinarith [dist_nonneg (x := p) (y := q)]
    have h2b_le : 2 * A_P.card ≤ n := by
      have hreal : (2 * (A_P.card : ℝ) - 2) < (n : ℝ) - 1 := by
        rw [hys_card] at hys_gap; linarith
      have : (2 * A_P.card : ℝ) < (n + 1 : ℝ) := by linarith
      have : 2 * A_P.card < n + 1 := by exact_mod_cast this
      omega
    have h2a_ge : n ≤ 2 * A_L.card := by omega
    have ha3 : 3 ≤ A_L.card := by omega
    have hys_span : (36 : ℝ) ≤ ys.max' hys_ne - ys.min' hys_ne := by
      have : (19 : ℝ) ≤ (ys.card : ℝ) := by rw [hys_card]; exact_mod_cast hb_ge19
      linarith
    have hw_exists : ∃ w ∈ A_P, (18 : ℝ) ≤ |cy u v w| := by
      by_cases h1 : (18 : ℝ) ≤ |ys.max' hys_ne|
      · obtain ⟨w, hwP, hweq⟩ := Finset.mem_image.mp (Finset.max'_mem ys hys_ne)
        exact ⟨w, hwP, by rw [hweq]; exact h1⟩
      · obtain ⟨w, hwP, hweq⟩ := Finset.mem_image.mp (Finset.min'_mem ys hys_ne)
        refine ⟨w, hwP, ?_⟩
        rw [hweq]
        have h1' : ys.max' hys_ne < 18 := lt_of_le_of_lt (le_abs_self _) (not_le.mp h1)
        have h2' : ys.min' hys_ne ≤ -18 := by linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
    obtain ⟨w, hwP, hwy_ge⟩ := hw_exists
    have hsplit : ∀ t ∈ xs', t ≤ -(1 / 2) ∨ 1 / 2 < t := by
      intro t ht
      by_contra hnot
      push Not at hnot
      obtain ⟨hgt, hle⟩ := hnot
      have hlt_half : t < 1 / 2 := lt_of_le_of_ne hle (Finset.ne_of_mem_erase ht)
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ht)
      have hpu : p ≠ u := by intro h; subst h; rw [cx_u huv] at hgt; linarith
      have hge1 := one_le_dist_of_sep hsep (Finset.mem_filter.mp hpL).1 hu hpu
      have hsq := dist_sq_eq_cx_cy huv p u
      rw [cx_u huv, cy_u, (Finset.mem_filter.mp hpL).2] at hsq
      nlinarith
    obtain ⟨t, ht_mem, ht_close⟩ := exists_close_in_xs hxs'_card ha3 h2a_ge hu_xs' hxs'_sep hsplit
      (fun s hs r hr => hxs_diam s (Finset.mem_of_mem_erase hs) r (Finset.mem_of_mem_erase hr))
      (fun r hr => hxs_diam (1 / 2) hv_xs r (Finset.mem_of_mem_erase hr)) hlt
    obtain ⟨z, hzL, hzeq⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase ht_mem)
    rw [← hzeq] at ht_close
    exact small_gap_contra hsep hu hv (Finset.mem_filter.mp hwP).1 (Finset.mem_filter.mp hzL).1
      huv (Finset.mem_filter.mp hwP).2 hwy_ge (Finset.mem_filter.mp hzL).2 ht_close
  · rw [Finset.not_nonempty_iff_eq_empty] at hPne
    have hLcard : A_L.card = n := by rw [hPne, Finset.card_empty, add_zero] at hcards; exact hcards
    have hxs_ne : xs.Nonempty := ⟨-(1 / 2), hu_xs⟩
    have hxs_sep : ∀ s ∈ xs, ∀ t ∈ xs, s ≠ t → (1 : ℝ) ≤ |s - t| := by
      intro s hs t ht hst
      obtain ⟨p, hpL, rfl⟩ := Finset.mem_image.mp hs
      obtain ⟨q, hqL, rfl⟩ := Finset.mem_image.mp ht
      have hpq : p ≠ q := fun h => hst (congrArg (cx u v) h)
      have hge1 := one_le_dist_of_sep hsep (Finset.mem_filter.mp hpL).1 (Finset.mem_filter.mp hqL).1 hpq
      have hsq := dist_sq_eq_cx_cy huv p q
      rw [(Finset.mem_filter.mp hpL).2, (Finset.mem_filter.mp hqL).2, sub_zero,
        zero_pow two_ne_zero, add_zero] at hsq
      have h2 : dist p q ^ 2 = |cx u v p - cx u v q| ^ 2 := by rw [sq_abs]; exact hsq
      nlinarith [dist_nonneg (x := p) (y := q), abs_nonneg (cx u v p - cx u v q)]
    have hgap := gap_le_max'_sub_min' hxs_ne hxs_sep
    have hle_D := hxs_diam _ (Finset.max'_mem xs hxs_ne) _ (Finset.min'_mem xs hxs_ne)
    rw [hxs_card, hLcard] at hgap
    linarith


/-- Scaling down by the smallest gap makes the gap 1 attained and does not increase the diameter. -/
private lemma exact_gap (A : Finset ℝ²) (h2 : 2 ≤ A.card) (hsep : DistancesSeparated A) :
    ∃ B : Finset ℝ², B.card = A.card ∧ DistancesSeparated B ∧
      Metric.diam (B : Set ℝ²) ≤ Metric.diam (A : Set ℝ²) ∧
      ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, ∃ s ∈ B, dist p q = dist r s + 1 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < A.card by omega)
  let Q := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun z => dist z.2.1 z.2.2 < dist z.1.1 z.1.2)
  have hQ : Q.Nonempty := ⟨((a, b), (a, a)), by
    simp only [Q, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨⟨ha, hb⟩, ha, ha⟩, by rw [dist_self]; exact dist_pos.mpr hab⟩⟩
  obtain ⟨⟨⟨p, q⟩, r, s⟩, hz, hmin⟩ :=
    Q.exists_min_image (fun z => dist z.1.1 z.1.2 - dist z.2.1 z.2.2) hQ
  simp only [Q, Finset.mem_filter, Finset.mem_product] at hz hmin
  obtain ⟨⟨⟨hp, hq⟩, hr, hs⟩, hlt⟩ := hz
  obtain ⟨g, hg⟩ : ∃ g, g = dist p q - dist r s := ⟨_, rfl⟩
  have hg1 : 1 ≤ g := by
    have := hsep p q r s hp hq hr hs hlt.ne'
    rwa [abs_of_pos (sub_pos.mpr hlt), ← hg] at this
  have hg0 : 0 < g := by linarith
  have hd : ∀ x y : ℝ², dist (g⁻¹ • x) (g⁻¹ • y) = g⁻¹ * dist x y := by
    intro x y
    rw [dist_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hg0.le)]
  have hinj : Function.Injective (fun x : ℝ² => g⁻¹ • x) :=
    smul_right_injective _ (inv_ne_zero hg0.ne')
  have key : ∀ p₁ ∈ A, ∀ q₁ ∈ A, ∀ p₂ ∈ A, ∀ q₂ ∈ A, dist p₂ q₂ < dist p₁ q₁ →
      1 ≤ g⁻¹ * dist p₁ q₁ - g⁻¹ * dist p₂ q₂ := by
    intro p₁ h₁ q₁ h₂ p₂ h₃ q₂ h₄ h
    have hm := hmin ((p₁, q₁), (p₂, q₂)) ⟨⟨⟨h₁, h₂⟩, h₃, h₄⟩, h⟩
    simp only at hm
    rw [← hg] at hm
    rw [← mul_sub, inv_mul_eq_div, le_div_iff₀ hg0]
    linarith
  refine ⟨A.image (fun x => g⁻¹ • x), Finset.card_image_of_injective _ hinj, ?_, ?_, ?_⟩
  · intro p₁ q₁ p₂ q₂ h₁ h₂ h₃ h₄ hne
    obtain ⟨p₁, h₁', rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨q₁, h₂', rfl⟩ := Finset.mem_image.mp h₂
    obtain ⟨p₂, h₃', rfl⟩ := Finset.mem_image.mp h₃
    obtain ⟨q₂, h₄', rfl⟩ := Finset.mem_image.mp h₄
    simp only [hd] at hne ⊢
    have hne' : dist p₁ q₁ ≠ dist p₂ q₂ := fun h => hne (by rw [h])
    rcases lt_or_gt_of_ne hne' with h | h
    · rw [abs_sub_comm]
      exact (key p₂ h₃' q₂ h₄' p₁ h₁' q₁ h₂' h).trans (le_abs_self _)
    · exact (key p₁ h₁' q₁ h₂' p₂ h₃' q₂ h₄' h).trans (le_abs_self _)
  · refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg ?_
    intro x hx y hy
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    simp only [hd]
    exact (mul_le_of_le_one_left dist_nonneg (inv_le_one_of_one_le₀ hg1)).trans
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hx') (Finset.mem_coe.mpr hy'))
  · refine ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hq,
      _, Finset.mem_image_of_mem _ hr, _, Finset.mem_image_of_mem _ hs, ?_⟩
    simp only [hd]
    have : dist p q = dist r s + g := by linarith
    rw [this, mul_add, inv_mul_cancel₀ hg0.ne']

/-- A set of n points with diameter below n has two points at distance at most 2 √n. -/
private lemma close_pair (A : Finset ℝ²) {n : ℕ} (hn : 16 ≤ n) (hcard : A.card = n)
    (hD : Metric.diam (A : Set ℝ²) < (n : ℝ)) :
    ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q ≤ 2 * Real.sqrt n := by
  classical
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, hamin⟩ := A.exists_min_image (fun z => z 0) hAne
  obtain ⟨b, hb, hbmin⟩ := A.exists_min_image (fun z => z 1) hAne
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (2 * n) := ⟨_, rfl⟩
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 2 * n := by rw [hs, Real.sq_sqrt (by linarith)]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌊(n : ℝ) / s⌋₊ + 1 := ⟨_, rfl⟩
  have hquot : ((n : ℝ) / s) ^ 2 = n / 2 := by
    rw [div_pow, hs2]; field_simp
  have hq0 : 0 ≤ (n : ℝ) / s := by positivity
  have hmn : m * m < n := by
    have h1 : (m : ℝ) ≤ n / s + 1 := by
      rw [hm]; push_cast; linarith [Nat.floor_le hq0]
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : (m : ℝ) * m < n := by
      nlinarith [sq_nonneg ((n : ℝ) / s - 5 / 2)]
    exact_mod_cast h3
  have hle : ∀ x ∈ A, ∀ y ∈ A, x 0 - y 0 ≤ n ∧ x 1 - y 1 ≤ n := by
    intro x hx y hy
    have h := dist_sq_eq_coords x y
    have h1 := (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy).trans hD.le
    have h0 : 0 ≤ dist x y := dist_nonneg
    constructor
    · exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 1 - y 1)]) h0).2.trans h1
    · exact (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (x 0 - y 0)]) h0).2.trans h1
  obtain ⟨p, hp, q, hq, hpq, hcell⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := A) (t := Finset.range m ×ˢ Finset.range m)
    (f := fun z => (⌊(z 0 - a 0) / s⌋₊, ⌊(z 1 - b 1) / s⌋₊))
    (by rw [Finset.card_product, Finset.card_range, hcard]; exact hmn)
    (by
      intro z hz
      have hz' := Finset.mem_coe.mp hz
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩)
      · rw [hm]
        exact Nat.lt_succ_of_le (Nat.floor_le_floor
          (div_le_div_of_nonneg_right (hle z hz' a ha).1 hs0.le))
      · rw [hm]
        exact Nat.lt_succ_of_le (Nat.floor_le_floor
          (div_le_div_of_nonneg_right (hle z hz' b hb).2 hs0.le)))
  refine ⟨p, hp, q, hq, hpq, ?_⟩
  simp only [Prod.mk.injEq] at hcell
  have cell : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → ⌊x / s⌋₊ = ⌊y / s⌋₊ → (x - y) ^ 2 ≤ s ^ 2 := by
    intro x y hx hy h
    have h1 := Nat.floor_le (div_nonneg hx hs0.le)
    have h2 := Nat.floor_le (div_nonneg hy hs0.le)
    have h3 := Nat.lt_floor_add_one (x / s)
    have h4 := Nat.lt_floor_add_one (y / s)
    rw [h] at h1 h3
    have h5 : |x / s - y / s| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hs0, div_le_one hs0] at h5
    exact sq_le_sq' (abs_le.mp h5).1 (abs_le.mp h5).2
  have e0 := cell _ _ (sub_nonneg.mpr (hamin p hp)) (sub_nonneg.mpr (hamin q hq)) hcell.1
  have e1 := cell _ _ (sub_nonneg.mpr (hbmin p hp)) (sub_nonneg.mpr (hbmin q hq)) hcell.2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by linarith), dist_sq_eq_coords]
  have t0 : p 0 - a 0 - (q 0 - a 0) = p 0 - q 0 := by ring
  have t1 : p 1 - b 1 - (q 1 - b 1) = p 1 - q 1 := by ring
  rw [t0] at e0
  rw [t1] at e1
  linarith

/-- Structured case: a slab of width √n / 200, or 21 n / 25 points on one line. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ((∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ Real.sqrt n / 200) ∨
     (∃ B ⊆ A, 21 * n ≤ 25 * B.card ∧ Collinear ℝ (B : Set ℝ²))) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- The core: no unstructured set with diameter below n - 1 has two distances with difference exactly 1. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ dist p q = dist r s + 1) →
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q ≤ 2 * Real.sqrt n) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ A, ∃ q ∈ A, Real.sqrt n / 200 < |a * (p 0 - q 0) + b * (p 1 - q 1)|) →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → 25 * B.card < 21 * n) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2, Filter.eventually_ge_atTop 40] with n g1 g2 hn A hcard hsep _ _ _ _ _
  by_contra hlt
  push Not at hlt
  obtain ⟨B, hBc, hBsep, hBD, p, hp, q, hq, r, hr, s, hs, hgap⟩ := exact_gap A (by omega) hsep
  rw [hcard] at hBc
  have hBlt : Metric.diam (B : Set ℝ²) < (n : ℝ) - 1 := lt_of_le_of_lt hBD hlt
  have hunit : ∀ p ∈ B, ∀ q ∈ B, dist p q ≠ 1 := fun p hp q hq hpq =>
    absurd (diam_ge_of_unit_dist hn hBc hBsep hp hq hpq) (not_le.mpr hBlt)
  have hno := mt (g1 B hBc hBsep) (not_le.mpr hBlt)
  refine absurd (g2 B hBc hBsep hunit ?_ ⟨p, hp, q, hq, r, hr, s, hs, ?_, hgap⟩
    (close_pair B (by omega) hBc (by linarith)) ?_ ?_) (not_le.mpr hBlt)
  · have h := ncard_distances_le_diam B hBsep
    have h' : ({ d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard : ℝ) + 1 < n := by linarith
    have h'' : { d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard + 1 < n := by exact_mod_cast h'
    omega
  · rintro rfl
    rw [dist_self, zero_add] at hgap
    exact hunit p hp q hq hgap
  · intro a b hab
    by_contra hcon
    push Not at hcon
    exact hno (Or.inl ⟨a, b, hab, hcon⟩)
  · intro C hC hCc
    by_contra hcon
    exact hno (Or.inr ⟨C, hC, not_lt.mp hcon, hCc⟩)

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
