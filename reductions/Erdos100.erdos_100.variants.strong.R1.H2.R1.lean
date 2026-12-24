import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1
import Mathlib

/-!
# Reduction of the coordinate form of Erdos Problem 100 (strong variant)

For large n, a planar set of n points whose distances are pairwise equal or at least 1 apart
should have diameter at least n - 1.  The reduction follows the three quantitative stages of the
problem and discharges three configurations outright:

* H1 is the linear lower bound (the main question of Erdos Problem 100);
* H2 sharpens an arbitrary linear constant to 1 - eps;
* H3 is the stability statement: from (1 - eps) n to n - 1.

In H2 and H3 the set may be assumed not collinear, without a pair at distance exactly 1, and with
fewer than n - 1 distinct positive distances; main proves the bound in the excluded cases.
Each of H1, H2, H3 follows from the target, so no strength is lost.
-/

-- Credit: @bigdegenenergy
-- Unit-distance case: copied from proofs/Erdos100.erdos_100.variants.strong.R4.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b491f345d37bd8b7c5e31dd49685a371d3ca09da/proofs/Erdos100.erdos_100.variants.strong.R4.H1.lean (via LTS Wiki)
-- Distance count: copied from reductions/Erdos100.erdos_100.variants.strong.R2.lean (Credit: @green-notes)
-- Collinear case: copied from proofs/Erdos100.erdos_100.variants.strong.R2.H2.lean (Credit: @lennyRug)

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1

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

private theorem line_diam {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Finset E)
    (hsep : ∀ p₁ q₁ p₂ q₂, p₁ ∈ A → q₁ ∈ A → p₂ ∈ A → q₂ ∈ A →
      dist p₁ q₁ ≠ dist p₂ q₂ → |dist p₁ q₁ - dist p₂ q₂| ≥ 1)
    (hcol : Collinear ℝ (A : Set E)) (hne : A.Nonempty) :
    (A.card : ℝ) - 1 ≤ Metric.diam (A : Set E) := by
  obtain ⟨p0, hp0⟩ := hne
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem (show p0 ∈ (A : Set E) from hp0)).mp hcol
  have hv' : ∀ p ∈ A, ∃ r : ℝ, p = r • v +ᵥ p0 := fun p hp => hv p (Finset.mem_coe.mpr hp)
  choose! r hr using hv'
  obtain ⟨pm, hpm, hmin⟩ := A.exists_min_image r ⟨p0, hp0⟩
  have hdist : ∀ p ∈ A, dist pm p = (r p - r pm) * ‖v‖ := by
    intro p hp
    have e1 := hr p hp
    have e2 := hr pm hpm
    calc dist pm p = dist (r pm • v +ᵥ p0) (r p • v +ᵥ p0) := by rw [← e1, ← e2]
      _ = (r p - r pm) * ‖v‖ := by
        rw [dist_vadd_cancel_right, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hmin p hp))]
  have hinj : Set.InjOn (fun p => dist pm p) (A : Set E) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    have hpq' : dist pm p = dist pm q := hpq
    rw [hdist p hp', hdist q hq'] at hpq'
    by_cases hv0 : v = 0
    · calc p = r p • v +ᵥ p0 := hr p hp'
        _ = r q • v +ᵥ p0 := by rw [hv0, smul_zero, smul_zero]
        _ = q := (hr q hq').symm
    · have h1 := mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0) hpq'
      have h2 : r p = r q := by linarith
      calc p = r p • v +ᵥ p0 := hr p hp'
        _ = r q • v +ᵥ p0 := by rw [h2]
        _ = q := (hr q hq').symm
  have hbd : ∀ p ∈ A, dist pm p ≤ Metric.diam (A : Set E) := fun p hp =>
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_coe.mpr hpm)
      (Finset.mem_coe.mpr hp)
  have hinj2 : Set.InjOn (fun p => ⌊dist pm p⌋₊) (A : Set E) := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.mp hp
    have hq' := Finset.mem_coe.mp hq
    have hpq' : ⌊dist pm p⌋₊ = ⌊dist pm q⌋₊ := hpq
    apply hinj hp hq
    show dist pm p = dist pm q
    by_contra hneq
    have h1 := hsep pm p pm q hpm hp' hpm hq' hneq
    have h2 := Nat.floor_le (dist_nonneg (x := pm) (y := p))
    have h3 := Nat.floor_le (dist_nonneg (x := pm) (y := q))
    have h4 := Nat.lt_floor_add_one (dist pm p)
    have h5 := Nat.lt_floor_add_one (dist pm q)
    rw [hpq'] at h2 h4
    have h6 : |dist pm p - dist pm q| < 1 := by
      rw [abs_lt]
      constructor <;> linarith
    linarith
  have hcard : A.card ≤ ⌊Metric.diam (A : Set E)⌋₊ + 1 := by
    rw [← Finset.card_image_of_injOn hinj2, ← Finset.card_range (⌊Metric.diam (A : Set E)⌋₊ + 1)]
    apply Finset.card_le_card
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hk
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_le_floor (hbd p hp))
  have h7 : ((⌊Metric.diam (A : Set E)⌋₊ : ℕ) : ℝ) ≤ Metric.diam (A : Set E) :=
    Nat.floor_le Metric.diam_nonneg
  have h8 : (A.card : ℝ) ≤ (⌊Metric.diam (A : Set E)⌋₊ : ℝ) + 1 := by exact_mod_cast hcard
  linarith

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


/-- The linear bound: the diameter is at least a constant times the number of points. -/
def H1 : Prop :=
  ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A → C * n < Metric.diam (A : Set ℝ²)

/-- Sharpening the constant: any linear lower bound improves to (1 - ε) n. -/
def H2 : Prop :=
  ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ¬ Collinear ℝ (A : Set ℝ²) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    C * n < Metric.diam (A : Set ℝ²) →
    (1 - ε) * n ≤ Metric.diam (A : Set ℝ²)

/-- Stability: a diameter of size (1 - ε) n is already at least n - 1. -/
def H3 : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ¬ Collinear ℝ (A : Set ℝ²) →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    (1 - ε) * n ≤ Metric.diam (A : Set ℝ²) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem finset_form (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
      A.card = n → Erdos100.DistancesSeparated A → (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²) := by
  obtain ⟨C, hC, h1⟩ := h1
  obtain ⟨ε, hε, h3⟩ := h3
  filter_upwards [h1, h2 C hC ε hε, h3, Filter.eventually_ge_atTop 40]
    with n hn1 hn2 hn3 hn A hcard hsep
  by_cases hcol : Collinear ℝ (A : Set ℝ²)
  · have h := line_diam A hsep hcol (Finset.card_pos.mp (by omega))
    rwa [hcard] at h
  by_cases hunit : ∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1
  · by_cases hlt : { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1
    · exact hn3 A hcard hsep hcol hunit hlt
        (hn2 A hcard hsep hcol hunit hlt (hn1 A hcard hsep))
    · have hge : n ≤ { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard + 1 := by omega
      have hge' : (n : ℝ) ≤
          ({ d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard : ℝ) + 1 := by
        exact_mod_cast hge
      have hle := ncard_distances_le_diam A hsep
      linarith
  · push Not at hunit
    obtain ⟨u, hu, v, hv, huv⟩ := hunit
    exact diam_ge_of_unit_dist hn hcard hsep hu hv huv

theorem main : H1 → H2 → H3 → OMA.R_Erdos100_erdos_100_variants_strong_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (finset_form h1 h2 h3)
  refine ⟨max N 2, fun n hn x y hinj hsep => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right N 2) hn
  let P : Fin n → ℝ² := fun i => !₂[x i, y i]
  have hd : ∀ i j, dist (P i) (P j) = Real.sqrt ((x i - x j) ^ 2 + (y i - y j) ^ 2) := by
    intro i j
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    rfl
  have hPinj : Function.Injective P := by
    intro i j hij
    by_contra hne
    apply hinj i j hne
    have h0 : x i = x j := congrArg (fun p : ℝ² => p 0) hij
    have h1 : y i = y j := congrArg (fun p : ℝ² => p 1) hij
    rw [h0, h1]
  let A : Finset ℝ² := Finset.univ.map ⟨P, hPinj⟩
  have hmem : ∀ p ∈ A, ∃ i, P i = p := by
    intro p hp
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hp
    exact ⟨i, hi⟩
  have hAcard : A.card = n := by simp [A]
  have hAsep : Erdos100.DistancesSeparated A := by
    intro p q r s hp hq hr hs hne
    obtain ⟨i, rfl⟩ := hmem p hp
    obtain ⟨j, rfl⟩ := hmem q hq
    obtain ⟨k, rfl⟩ := hmem r hr
    obtain ⟨l, rfl⟩ := hmem s hs
    rw [hd, hd] at hne ⊢
    exact hsep i j k l hne
  have hdiam := hN n (le_trans (le_max_left N 2) hn) A hAcard hAsep
  by_contra hno
  push Not at hno
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hpos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hlt : ∀ i j, dist (P i) (P j) < (n : ℝ) - 1 := by
    intro i j
    rw [hd]
    have h := hno i j
    rw [hcast] at h
    exact (Real.sqrt_lt' hpos).mpr h
  haveI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨m, hm⟩ := Finite.exists_max (fun ij : Fin n × Fin n => dist (P ij.1) (P ij.2))
  have hle : Metric.diam (A : Set ℝ²) ≤ dist (P m.1) (P m.2) := by
    apply Metric.diam_le_of_forall_dist_le dist_nonneg
    intro p hp q hq
    obtain ⟨i, rfl⟩ := hmem p hp
    obtain ⟨j, rfl⟩ := hmem q hq
    exact hm (i, j)
  linarith [hlt m.1 m.2]

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1
