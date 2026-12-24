import OMAReductions.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Sub-reduction of Erdos100.erdos_100.variants.strong.R1.H2.R1.H3.R1.H3.R1.H3.R1.H2.R1.H2 (the normalized core).

* H1: the exact bound for structured sets (a slab of width √n / 200, or 21 n / 25 points on one line).
* H2: the core when the distances are dense: at least n / 2 different positive distances.
* H3: the core when the distances are sparse: fewer than n / 2 different positive distances.

In H2 and H3 the window n - 2 ≤ diam A < n - 1 and an attained gap 1 hold at the same time.

Method: keep a diametral pair and the four points of the gap 1, and delete other points until the
cardinality is ⌊diam A⌋ + 2. A separated set of bounded diameter has bounded cardinality, so the new
cardinality still tends to infinity. The close pair comes again from a grid of cells of side √(2n).

H2 and H3 are open. Together with H1 they are equivalent to the strong form of Erdos Problem 100.
-/

-- Credit: @bigdegenenergy
-- Distance count: copied from reductions/Erdos100.erdos_100.variants.strong.R2.lean (Credit: @green-notes)
-- Close pair: copied from the parent reduction

namespace OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1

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

private theorem card_bound (M : ℝ) : ∃ N : ℕ, ∀ A : Finset ℝ²,
    (∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) → (∀ p ∈ A, ∀ q ∈ A, dist p q ≤ M) → A.card ≤ N := by
  classical
  refine ⟨((Finset.Icc (-⌈2 * M⌉ - 1) (⌈2 * M⌉ + 1)) ×ˢ
    (Finset.Icc (-⌈2 * M⌉ - 1) (⌈2 * M⌉ + 1))).card, fun A h1 hM => ?_⟩
  rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
  · simp
  have hsq : ∀ a b : ℝ², dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
    intro a b
    rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
      Real.dist_eq, sq_abs, sq_abs]
  refine Finset.card_le_card_of_injOn
    (fun z => (⌊2 * (z 0 - p 0)⌋, ⌊2 * (z 1 - p 1)⌋)) ?_ ?_
  · intro z hz
    have hd := hM z hz p hp
    have h0 := hsq z p
    have hdn : 0 ≤ dist z p := dist_nonneg
    have hc := Int.le_ceil (2 * M)
    have key : ∀ x : ℝ, x ^ 2 ≤ dist z p ^ 2 → ⌊2 * x⌋ ∈
        Finset.Icc (-⌈2 * M⌉ - 1) (⌈2 * M⌉ + 1) := by
      intro x hx
      have hx' := abs_le.mp (abs_le_of_sq_le_sq hx hdn)
      rw [Finset.mem_Icc]
      constructor
      · rw [Int.le_floor]; push_cast; linarith [hx'.1]
      · have : (⌊2 * x⌋ : ℝ) ≤ ⌈2 * M⌉ + 1 := by linarith [Int.floor_le (2 * x), hx'.2]
        exact_mod_cast this
    exact Finset.mem_coe.mpr (Finset.mem_product.mpr
      ⟨key _ (by nlinarith [sq_nonneg (z 1 - p 1)]), key _ (by nlinarith [sq_nonneg (z 0 - p 0)])⟩)
  · intro z hz w hw hzw
    by_contra hne
    have hd := h1 z hz w hw hne
    have h0 := hsq z w
    simp only [Prod.mk.injEq] at hzw
    have ha := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor hzw.1)
    have hb := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor hzw.2)
    nlinarith [ha.1, ha.2, hb.1, hb.2]


/-- Delete points but keep a diametral pair and a given set K of at most four points. -/
private theorem deletion_keep (A K : Finset ℝ²) {n : ℕ} (hcard : A.card = n) (hK : K ⊆ A)
    (hK4 : K.card ≤ 4) (h1 : 4 ≤ Metric.diam (A : Set ℝ²))
    (hlt : Metric.diam (A : Set ℝ²) < (n : ℝ) - 1) :
    ∃ m : ℕ, ∃ B ⊆ A, K ⊆ B ∧ B.card = m ∧
      Metric.diam (B : Set ℝ²) = Metric.diam (A : Set ℝ²) ∧
      (m : ℝ) - 2 ≤ Metric.diam (A : Set ℝ²) ∧ Metric.diam (A : Set ℝ²) < (m : ℝ) - 1 := by
  classical
  have hn : 5 < n := by
    have h : (5 : ℝ) < n := by linarith
    exact_mod_cast h
  have hne : (A ×ˢ A).Nonempty := by
    have h : A.Nonempty := Finset.card_pos.mp (by omega)
    exact h.product h
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := Finset.exists_max_image (A ×ˢ A) (fun x => dist x.1 x.2) hne
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
  simp only at hu hv hmax
  have hD : Metric.diam (A : Set ℝ²) = dist u v := by
    apply le_antisymm
    · exact Metric.diam_le_of_forall_dist_le dist_nonneg fun p hp q hq =>
        hmax (p, q) (Finset.mem_product.mpr ⟨hp, hq⟩)
    · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hu hv
  set D := Metric.diam (A : Set ℝ²) with hDdef
  have hf1 := Nat.floor_le (show 0 ≤ D by linarith)
  have hf2 := Nat.lt_floor_add_one D
  have hf4 : 4 ≤ ⌊D⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have hmn : ⌊D⌋₊ + 2 ≤ n := by
    have h : (⌊D⌋₊ : ℝ) + 1 < n := by linarith
    have h' : ⌊D⌋₊ + 1 < n := by exact_mod_cast h
    omega
  have hsub : ({u, v} ∪ K : Finset ℝ²) ⊆ A := by
    refine Finset.union_subset ?_ hK
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hu
    · rw [Finset.mem_singleton.mp hx]; exact hv
  have hc : ({u, v} ∪ K : Finset ℝ²).card ≤ ⌊D⌋₊ + 2 := by
    have h2 : ({u, v} : Finset ℝ²).card ≤ 2 := Finset.card_le_two
    have := Finset.card_union_le ({u, v} : Finset ℝ²) K
    omega
  obtain ⟨B, hB1, hB2, hBc⟩ := Finset.exists_subsuperset_card_eq hsub hc
    (show ⌊D⌋₊ + 2 ≤ A.card by omega)
  refine ⟨⌊D⌋₊ + 2, B, hB2, Finset.subset_union_right.trans hB1, hBc, ?_, ?_, ?_⟩
  · apply le_antisymm
    · exact Metric.diam_mono (Finset.coe_subset.mpr hB2) A.finite_toSet.isBounded
    · rw [hD]
      exact Metric.dist_le_diam_of_mem B.finite_toSet.isBounded
        (Finset.mem_coe.mpr (hB1 (by simp))) (Finset.mem_coe.mpr (hB1 (by simp)))
  · push_cast; linarith
  · push_cast; linarith

/-- Structured case: a slab of width √n / 200, or 21 n / 25 points on one line. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    ((∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧
      ∀ p ∈ A, ∀ q ∈ A, |a * (p 0 - q 0) + b * (p 1 - q 1)| ≤ Real.sqrt n / 200) ∨
     (∃ B ⊆ A, 21 * n ≤ 25 * B.card ∧ Collinear ℝ (B : Set ℝ²))) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- The core with dense distances: at least n / 2 different positive distances in a window of length n. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    n ≤ 2 * { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard →
    (n : ℝ) - 2 ≤ Metric.diam (A : Set ℝ²) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ dist p q = dist r s + 1) →
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q ≤ 2 * Real.sqrt n) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ A, ∃ q ∈ A, Real.sqrt n / 200 < |a * (p 0 - q 0) + b * (p 1 - q 1)|) →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → 25 * B.card < 21 * n) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

/-- The core with sparse distances: fewer than n / 2 different positive distances. -/
def H3 : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ A : Finset ℝ²,
    A.card = n → Erdos100.DistancesSeparated A →
    (∀ p ∈ A, ∀ q ∈ A, dist p q ≠ 1) →
    { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n - 1 →
    2 * { d : ℝ | ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ d = dist p q }.ncard < n →
    (n : ℝ) - 2 ≤ Metric.diam (A : Set ℝ²) →
    (∃ p ∈ A, ∃ q ∈ A, ∃ r ∈ A, ∃ s ∈ A, r ≠ s ∧ dist p q = dist r s + 1) →
    (∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q ≤ 2 * Real.sqrt n) →
    (∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ A, ∃ q ∈ A, Real.sqrt n / 200 < |a * (p 0 - q 0) + b * (p 1 - q 1)|) →
    (∀ B ⊆ A, Collinear ℝ (B : Set ℝ²) → 25 * B.card < 21 * n) →
    (n : ℝ) - 1 ≤ Metric.diam (A : Set ℝ²)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h1.and (h2.and h3))
  obtain ⟨M, hM⟩ := card_bound ((N : ℝ) + 16)
  filter_upwards [Filter.eventually_ge_atTop (M + 40)] with n hn A hcard hsep hunit _ hgap _ _ _
  by_contra hlt
  push Not at hlt
  have hone : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q := by
    intro p hp q hq hpq
    have := hsep p q p p hp hq hp hp (by rw [dist_self]; exact dist_ne_zero.mpr hpq)
    rwa [dist_self, sub_zero, abs_of_nonneg dist_nonneg] at this
  have hbig : (N : ℝ) + 16 < Metric.diam (A : Set ℝ²) := by
    by_contra hle
    have := hM A hone (fun p hp q hq =>
      (Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq).trans (not_lt.mp hle))
    omega
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨p, hp, q, hq, r, hr, s, hs, hrs, hpq⟩ := hgap
  have hKA : ({p, q, r, s} : Finset ℝ²) ⊆ A := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨m, B, hBA, hKB, hBc, hBD, hm1, hm2⟩ :=
    deletion_keep A {p, q, r, s} hcard hKA Finset.card_le_four (by linarith) hlt
  have hNm : N ≤ m ∧ 16 ≤ m := by
    have h : (N : ℝ) + 16 ≤ m := by linarith
    have h' : N + 16 ≤ m := by exact_mod_cast h
    omega
  obtain ⟨g1, g2, g3⟩ := hN m hNm.1
  have hBsep : Erdos100.DistancesSeparated B := fun p q r s hp hq hr hs =>
    hsep p q r s (hBA hp) (hBA hq) (hBA hr) (hBA hs)
  rw [← hBD] at hm1 hm2
  have hno := mt (g1 B hBc hBsep) (not_le.mpr hm2)
  have hunitB : ∀ p ∈ B, ∀ q ∈ B, dist p q ≠ 1 := fun p hp q hq => hunit p (hBA hp) q (hBA hq)
  have hcount : { d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard < m - 1 := by
    have h := ncard_distances_le_diam B hBsep
    have h' : ({ d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard : ℝ) + 1 < m := by linarith
    have h'' : { d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard + 1 < m := by exact_mod_cast h'
    omega
  have hgapB : ∃ p ∈ B, ∃ q ∈ B, ∃ r ∈ B, ∃ s ∈ B, r ≠ s ∧ dist p q = dist r s + 1 :=
    ⟨p, hKB (by simp), q, hKB (by simp), r, hKB (by simp), s, hKB (by simp), hrs, hpq⟩
  have hclose := close_pair B hNm.2 hBc (by linarith)
  have hwidth : ∀ a b : ℝ, a ^ 2 + b ^ 2 = 1 →
      ∃ p ∈ B, ∃ q ∈ B, Real.sqrt m / 200 < |a * (p 0 - q 0) + b * (p 1 - q 1)| := by
    intro a b hab
    by_contra hcon
    push Not at hcon
    exact hno (Or.inl ⟨a, b, hab, hcon⟩)
  have hline : ∀ C ⊆ B, Collinear ℝ (C : Set ℝ²) → 25 * C.card < 21 * m := by
    intro C hC hCc
    by_contra hcon
    exact hno (Or.inr ⟨C, hC, not_lt.mp hcon, hCc⟩)
  rcases le_or_gt m (2 * { d : ℝ | ∃ p ∈ B, ∃ q ∈ B, p ≠ q ∧ d = dist p q }.ncard) with hd | hd
  · exact absurd (g2 B hBc hBsep hunitB hcount hd hm1 hgapB hclose hwidth hline) (not_le.mpr hm2)
  · exact absurd (g3 B hBc hBsep hunitB hcount hd hm1 hgapB hclose hwidth hline) (not_le.mpr hm2)

end OMA.R_Erdos100_erdos_100_variants_strong_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
