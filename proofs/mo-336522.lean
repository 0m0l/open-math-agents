import OMAStatements.S_mo_336522
import Mathlib

/-!
# Proof of MathOverflow 336522: Truncated tetrahedron fixed under 2π/3 face twisting

Let `P₀` be the convex hull of the 12 integer vertices of the regular truncated tetrahedron,
consisting of all coordinate permutations and even-sign changes of `(3, 1, 1)`.
Its facets are 4 equilateral triangles (`±x ± y ± z = 5` with even minus signs) and
4 regular hexagons (`±x ± y ± z = 3` with odd minus signs).
Any centre rule fixing each facet under its ambient symmetries sends each facet to its center
(`±(5/3, 5/3, 5/3)` for triangles and `±(1, 1, 1)` for hexagons), and rotating each facet
around that normal by `2π/3` permutes its vertices onto themselves, so `twist cen (2π/3) P₀ = P₀`.
-/

namespace OMA.P_mo_336522

open OMA.S_mo_336522
open scoped RealInnerProductSpace

section Geom

private def e3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp]
private lemma e3_zero (a b c : ℝ) : e3 a b c 0 = a := rfl

@[simp]
private lemma e3_one (a b c : ℝ) : e3 a b c 1 = b := rfl

@[simp]
private lemma e3_two (a b c : ℝ) : e3 a b c 2 = c := rfl

private lemma e3_ext {x y : E3} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i <;> assumption

private lemma e3_inner (x y : E3) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  ring

private lemma e3_norm_sq (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, e3_inner]
  ring

private lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

private lemma e3_dist_sq (x y : E3) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by
  rw [dist_eq_norm, e3_norm_sq]
  simp only [PiLp.sub_apply]

private lemma e3_cross (u v : E3) :
    cross u v =
      e3 (u 1 * v 2 - u 2 * v 1) (u 2 * v 0 - u 0 * v 2) (u 0 * v 1 - u 1 * v 0) := by
  apply e3_ext <;>
    simp [cross, crossProduct]

private noncomputable def S0 : Finset E3 :=
  { e3 3 1 1, e3 1 3 1, e3 1 1 3,
    e3 3 (-1) (-1), e3 1 (-3) (-1), e3 1 (-1) (-3),
    e3 (-3) 1 (-1), e3 (-1) 3 (-1), e3 (-1) 1 (-3),
    e3 (-3) (-1) 1, e3 (-1) (-3) 1, e3 (-1) (-1) 3 }

private noncomputable def P0 : Set E3 := convexHull ℝ (S0 : Set E3)

private lemma S0_prop (v : E3) :
    v ∈ S0 ↔
      ((|v 0| = 3 ∧ |v 1| = 1 ∧ |v 2| = 1) ∨
       (|v 0| = 1 ∧ |v 1| = 3 ∧ |v 2| = 1) ∨
       (|v 0| = 1 ∧ |v 1| = 1 ∧ |v 2| = 3)) ∧
      v 0 * v 1 * v 2 = 3 := by
  constructor
  · intro hv
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num
  · rintro ⟨habs, hprod⟩
    have hv0 : v 0 = 3 ∨ v 0 = -3 ∨ v 0 = 1 ∨ v 0 = -1 := by
      rcases habs with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3) |>.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    have hv1 : v 1 = 3 ∨ v 1 = -3 ∨ v 1 = 1 ∨ v 1 = -1 := by
      rcases habs with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3) |>.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
    have hv2 : v 2 = 3 ∨ v 2 = -3 ∨ v 2 = 1 ∨ v 2 = -1 := by
      rcases habs with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp h with h' | h'
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr h'))
      · rcases abs_eq (by norm_num : (0 : ℝ) ≤ 3) |>.mp h with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
    have hveq : v = e3 (v 0) (v 1) (v 2) := e3_ext rfl rfl rfl
    rw [hveq]
    rcases hv0 with h0 | h0 | h0 | h0 <;>
    rcases hv1 with h1 | h1 | h1 | h1 <;>
    rcases hv2 with h2 | h2 | h2 | h2 <;>
    rw [h0, h1, h2] at habs hprod ⊢ <;>
    first
      | { norm_num at hprod; done }
      | simp [S0]

private lemma S0_mem_or_cases {v : E3} (hv : v ∈ S0) :
    v = e3 3 1 1 ∨ v = e3 1 3 1 ∨ v = e3 1 1 3 ∨
    v = e3 3 (-1) (-1) ∨ v = e3 1 (-3) (-1) ∨ v = e3 1 (-1) (-3) ∨
    v = e3 (-3) 1 (-1) ∨ v = e3 (-1) 3 (-1) ∨ v = e3 (-1) 1 (-3) ∨
    v = e3 (-3) (-1) 1 ∨ v = e3 (-1) (-3) 1 ∨ v = e3 (-1) (-1) 3 := by
  simpa [S0] using hv

private lemma P0_isConvexPolyhedron : IsConvexPolyhedron P0 := by
  refine ⟨S0, rfl, ?_⟩
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 (1 / 4), ?_, Metric.isOpen_ball,
    Metric.mem_ball_self (by norm_num)⟩⟩
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  have hx0 : |x 0| < 1 / 4 := by
    calc |x 0| = ‖x 0‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      _ < 1 / 4 := hx
  have hx1 : |x 1| < 1 / 4 := by
    calc |x 1| = ‖x 1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x 1
      _ < 1 / 4 := hx
  have hx2 : |x 2| < 1 / 4 := by
    calc |x 2| = ‖x 2‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖x‖ := PiLp.norm_apply_le x 2
      _ < 1 / 4 := hx
  obtain ⟨hx0l, hx0u⟩ := abs_lt.mp hx0
  obtain ⟨hx1l, hx1u⟩ := abs_lt.mp hx1
  obtain ⟨hx2l, hx2u⟩ := abs_lt.mp hx2
  let w : Fin 4 → ℝ :=
    ![(1 + x 0 / 3 + x 1 + x 2) / 4,
      (1 + x 0 / 3 - x 1 - x 2) / 4,
      (1 - x 0 / 3 + x 1 - x 2) / 4,
      (1 - x 0 / 3 - x 1 + x 2) / 4]
  let q : Fin 4 → E3 :=
    ![e3 3 1 1, e3 3 (-1) (-1), e3 (-3) 1 (-1), e3 (-3) (-1) 1]
  have hw0 : ∀ k : Fin 4, 0 ≤ w k := by
    intro k
    fin_cases k <;> simp [w] <;> linarith
  have hw1 : ∑ k : Fin 4, w k = 1 := by
    simp [Fin.sum_univ_four, w]
    ring
  have hqmem : ∀ k : Fin 4, q k ∈ P0 := by
    intro k
    refine subset_convexHull ℝ (S0 : Set E3) ?_
    fin_cases k <;> simp [q, S0]
  have hx_eq : ∑ k : Fin 4, w k • q k = x := by
    simp only [Fin.sum_univ_four]
    apply e3_ext <;>
    · simp [w, q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  rw [← hx_eq]
  exact (convex_convexHull ℝ (S0 : Set E3)).sum_mem (fun k _ => hw0 k) hw1 (fun k _ => hqmem k)

end Geom

section FaceClassification

private lemma finset_centerMass_id {s : Finset E3} {w : E3 → ℝ} (hw1 : ∑ t ∈ s, w t = 1) :
    s.centerMass w id = ∑ t ∈ s, w t • t := by
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
  simp only [id_eq]

private lemma collinear_pair (a b : E3) : Collinear ℝ (convexHull ℝ ({a, b} : Set E3)) := by
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  by_cases hab : a = b
  · subst hab
    simp only [Set.insert_eq_of_mem, Set.mem_singleton_iff, convexHull_singleton] at hp
    subst hp
    exact ⟨0, by simp⟩
  · have hp' : p ∈ convexHull ℝ (({a, b} : Finset E3) : Set E3) := by simpa using hp
    rw [Finset.convexHull_eq] at hp'
    obtain ⟨w, _, hw1, hwp⟩ := hp'
    have hcm := finset_centerMass_id hw1
    rw [Finset.sum_pair hab] at hw1
    rw [← hwp, hcm, Finset.sum_pair hab]
    refine ⟨w b, ?_⟩
    simp only [vadd_eq_add]
    have hwa : w a = 1 - w b := by linarith
    rw [hwa]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring

private lemma face_eq_convexHull (u : E3) :
    face P0 u = convexHull ℝ ((S0.filter (fun s => ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪s, u⟫) : Finset E3) : Set E3) := by
  let F : Finset E3 := S0.filter (fun s => ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪s, u⟫)
  have hS0ne : S0.Nonempty := ⟨e3 3 1 1, by simp [S0]⟩
  obtain ⟨smax, hsmax_mem, hsmax⟩ := Finset.exists_max_image S0 (fun t => ⟪t, u⟫) hS0ne
  let M : ℝ := ⟪smax, u⟫
  have hF_iff : ∀ s, s ∈ F ↔ s ∈ S0 ∧ ⟪s, u⟫ = M := by
    intro s
    simp only [F, Finset.mem_filter]
    constructor
    · rintro ⟨hs, hmax⟩
      exact ⟨hs, le_antisymm (hsmax s hs) (hmax smax hsmax_mem)⟩
    · rintro ⟨hs, heq⟩
      exact ⟨hs, fun t ht => heq ▸ hsmax t ht⟩
  have hbound : ∀ x ∈ P0, ⟪x, u⟫ ≤ M := by
    intro x hx
    rw [P0, Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    rw [← hwx, finset_centerMass_id hw1, sum_inner]
    simp_rw [real_inner_smul_left]
    calc ∑ t ∈ S0, w t * ⟪t, u⟫
        ≤ ∑ t ∈ S0, w t * M := Finset.sum_le_sum fun t ht =>
          mul_le_mul_of_nonneg_left (hsmax t ht) (hw0 t ht)
      _ = (∑ t ∈ S0, w t) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by rw [hw1, one_mul]
  change face P0 u = convexHull ℝ (F : Set E3)
  apply Set.eq_of_subset_of_subset
  · intro x hx
    rcases hx with ⟨hxP, hxmax⟩
    have hxM : ⟪x, u⟫ = M := by
      have hsmaxP : smax ∈ P0 := subset_convexHull ℝ (S0 : Set E3) hsmax_mem
      exact le_antisymm (hbound x hxP) (hxmax smax hsmaxP)
    rw [P0, Finset.convexHull_eq] at hxP
    obtain ⟨w, hw0, hw1, hwx⟩ := hxP
    have hdiff_zero : ∀ t ∈ S0, w t * (M - ⟪t, u⟫) = 0 := by
      have hsum0 : ∑ t ∈ S0, w t * (M - ⟪t, u⟫) = 0 := by
        calc ∑ t ∈ S0, w t * (M - ⟪t, u⟫)
            = (∑ t ∈ S0, w t) * M - ∑ t ∈ S0, w t * ⟪t, u⟫ := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = M - ⟪x, u⟫ := by
              rw [hw1, one_mul, ← hwx, finset_centerMass_id hw1, sum_inner]
              simp_rw [real_inner_smul_left]
          _ = 0 := sub_eq_zero.mpr hxM.symm
      exact fun t ht => (Finset.sum_eq_zero_iff_of_nonneg fun s hs =>
        mul_nonneg (hw0 s hs) (sub_nonneg.mpr (hsmax s hs))).mp hsum0 t ht
    have hsupp : ∀ t ∈ S0, t ∉ F → w t = 0 := by
      intro t ht hnot
      have hlt : ⟪t, u⟫ < M := lt_of_le_of_ne (hsmax t ht) (fun heq => hnot ((hF_iff t).mpr ⟨ht, heq⟩))
      have hz := hdiff_zero t ht
      exact (mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hlt.ne')
    have hsumF1 : ∑ t ∈ F, w t = 1 := by
      rw [← hw1]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => hsupp t ht hnot
    rw [Finset.convexHull_eq]
    refine ⟨w, fun t ht => hw0 t (Finset.mem_filter.mp ht).1, hsumF1, ?_⟩
    rw [← hwx, finset_centerMass_id hw1, finset_centerMass_id hsumF1]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun t ht hnot => by
      rw [hsupp t ht hnot, zero_smul]
  · intro x hx
    rw [Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    have hxP : x ∈ P0 := by
      rw [← hwx, finset_centerMass_id hw1, P0]
      refine (convex_convexHull ℝ (S0 : Set E3)).sum_mem (fun t ht => hw0 t ht) hw1 ?_
      · intro t ht
        exact subset_convexHull ℝ (S0 : Set E3) (Finset.mem_filter.mp ht).1
    have hxM : ⟪x, u⟫ = M := by
      rw [← hwx, finset_centerMass_id hw1, sum_inner]
      calc ∑ t ∈ F, ⟪w t • t, u⟫
          = ∑ t ∈ F, w t * M := Finset.sum_congr rfl fun t ht => by
            rw [real_inner_smul_left, ((hF_iff t).mp ht).2]
        _ = (∑ t ∈ F, w t) * M := (Finset.sum_mul _ _ _).symm
        _ = M := by rw [hw1, one_mul]
    exact ⟨hxP, fun y hy => hxM ▸ hbound y hy⟩

private lemma card_ge_three_of_faceNormal {u : E3} (hu : IsFaceNormal P0 u) :
    3 ≤ (S0.filter (fun s => ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪s, u⟫)).card := by
  let F := S0.filter (fun s => ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪s, u⟫)
  by_contra hlt
  have hlt' : F.card < 3 := by simpa [F] using hlt
  have hle : F.card ≤ 2 := by omega
  have hcol : Collinear ℝ (face P0 u) := by
    rw [face_eq_convexHull u]
    change Collinear ℝ (convexHull ℝ (F : Set E3))
    rcases Nat.eq_zero_or_pos F.card with hc0 | hpos
    · rw [Finset.card_eq_zero.mp hc0]
      simp [collinear_empty]
    · rcases eq_or_lt_of_le hle with hc2 | hlt2
      · obtain ⟨a, b, _, hab⟩ := Finset.card_eq_two.mp hc2
        rw [hab]
        push_cast
        exact collinear_pair a b
      · have hc1 : F.card = 1 := by omega
        obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hc1
        rw [ha]
        simp only [Finset.coe_singleton, convexHull_singleton, collinear_singleton]
  exact hu.2 hcol

private lemma inner_max_sorted {u : E3} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1)
    (h10 : u 1 ≤ u 0) (h21 : |u 2| ≤ u 1) (hnorm : ‖u‖ = 1)
    {F : Finset E3} (hF : F = S0.filter (fun s => ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪s, u⟫))
    (hcard : 3 ≤ F.card) :
    u 0 = u 1 ∧ (u 1 = u 2 ∨ u 1 = -u 2) := by
  have hu_nz : 0 < u 0 := by
    by_contra hle
    have h0 : u 0 = 0 := le_antisymm (not_lt.mp hle) hu0
    have h1 : u 1 = 0 := le_antisymm (h0 ▸ h10) hu1
    have h2 : u 2 = 0 := abs_nonpos_iff.mp (h1 ▸ h21)
    have hns : ‖u‖ ^ 2 = 0 := by rw [e3_norm_sq, h0, h1, h2]; norm_num
    rw [hnorm] at hns
    norm_num at hns
  obtain ⟨h2l, h2u⟩ := abs_le.mp h21
  let p0 : E3 := e3 3 1 1
  have hp0S : p0 ∈ S0 := by simp [p0, S0]
  have hp0max : ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪p0, u⟫ := by
    intro t ht
    rcases S0_mem_or_cases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [p0, e3_inner, e3_zero, e3_one, e3_two] <;> linarith
  have hp0F : p0 ∈ F := by rw [hF, Finset.mem_filter]; exact ⟨hp0S, hp0max⟩
  have hex2 : ∃ q₁ ∈ F, ∃ q₂ ∈ F, q₁ ≠ p0 ∧ q₂ ≠ p0 ∧ q₁ ≠ q₂ := by
    have hne : (F.erase p0).card ≥ 2 := by
      rw [Finset.card_erase_of_mem hp0F]; omega
    obtain ⟨q₁, hq₁, q₂, hq₂, hqne⟩ := Finset.one_lt_card.mp (by omega : 1 < (F.erase p0).card)
    rw [Finset.mem_erase] at hq₁ hq₂
    exact ⟨q₁, hq₁.2, q₂, hq₂.2, hq₁.1, hq₂.1, hqne⟩
  obtain ⟨q₁, hq₁F, q₂, hq₂F, hq₁ne, hq₂ne, hqne⟩ := hex2
  have htie : ∀ q ∈ F, q ≠ p0 →
      (q = e3 1 3 1 ∧ u 0 = u 1) ∨
      (q = e3 1 1 3 ∧ u 0 = u 2) ∨
      (q = e3 3 (-1) (-1) ∧ u 1 = -u 2) ∨
      (u 0 = u 1 ∧ u 1 = -u 2) := by
    intro q hqF hqne0
    rw [hF, Finset.mem_filter] at hqF
    have heq : ⟪p0, u⟫ = ⟪q, u⟫ :=
      le_antisymm (hqF.2 p0 hp0S) (hp0max q hqF.1)
    rcases S0_mem_or_cases hqF.1 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hqne0
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exact Or.inl ⟨rfl, by linarith⟩
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exact Or.inr (Or.inl ⟨rfl, by linarith⟩)
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exact Or.inr (Or.inr (Or.inl ⟨rfl, by linarith⟩))
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exfalso; linarith
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exfalso; linarith
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exfalso; linarith
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exfalso; linarith
    · simp only [p0, e3_inner, e3_zero, e3_one, e3_two] at heq
      exfalso; linarith
  rcases htie q₁ hq₁F hq₁ne with ⟨rfl, h01⟩ | ⟨rfl, h02⟩ | ⟨rfl, h12⟩ | ⟨h01, h12⟩
  · rcases htie q₂ hq₂F hq₂ne with ⟨hq2, _⟩ | ⟨_, h02⟩ | ⟨_, h12⟩ | ⟨_, h12⟩
    · exact absurd hq2 hqne.symm
    · exact ⟨h01, Or.inl (by linarith)⟩
    · exact ⟨h01, Or.inr h12⟩
    · exact ⟨h01, Or.inr h12⟩
  · rcases htie q₂ hq₂F hq₂ne with ⟨_, h01⟩ | ⟨hq2, _⟩ | ⟨_, h12⟩ | ⟨h01, h12⟩
    · exact ⟨h01, Or.inl (by linarith)⟩
    · exact absurd hq2 hqne.symm
    · exfalso; linarith
    · exact ⟨h01, Or.inr h12⟩
  · rcases htie q₂ hq₂F hq₂ne with ⟨_, h01⟩ | ⟨_, h02⟩ | ⟨hq2, _⟩ | ⟨h01, _⟩
    · exact ⟨h01, Or.inr h12⟩
    · exfalso; linarith
    · exact absurd hq2 hqne.symm
    · exact ⟨h01, Or.inr h12⟩
  · exact ⟨h01, Or.inr h12⟩

private lemma abs_eq_of_faceNormal {u : E3} (hu : IsFaceNormal P0 u) :
    |u 0| = 1 / Real.sqrt 3 ∧ |u 1| = 1 / Real.sqrt 3 ∧ |u 2| = 1 / Real.sqrt 3 := by
  have hcard := card_ge_three_of_faceNormal hu
  have hex : ∃ σ : Equiv.Perm (Fin 3), |u (σ 2)| ≤ |u (σ 1)| ∧ |u (σ 1)| ≤ |u (σ 0)| := by
    have e12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have e12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := Equiv.swap_apply_left _ _
    have e12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := Equiv.swap_apply_right _ _
    have e01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := Equiv.swap_apply_left _ _
    have e01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := Equiv.swap_apply_right _ _
    have e01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have e02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := Equiv.swap_apply_left _ _
    have e02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    have e02_2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := Equiv.swap_apply_right _ _
    let s : Fin 3 → ℝ := fun i => |u i|
    by_cases h01 : s 1 ≤ s 0 <;> by_cases h02 : s 2 ≤ s 0 <;> by_cases h12 : s 2 ≤ s 1
    all_goals dsimp only [s] at h01 h02 h12
    · exact ⟨1, h12, h01⟩
    · refine ⟨Equiv.swap 1 2, ?_, ?_⟩ <;> simp only [e12_0, e12_1, e12_2] <;> linarith
    · exfalso; linarith
    · refine ⟨Equiv.swap 0 2 * Equiv.swap 1 2, ?_, ?_⟩ <;>
        simp only [Equiv.Perm.mul_apply, e12_0, e12_1, e12_2, e02_0, e02_1, e02_2] <;> linarith
    · refine ⟨Equiv.swap 0 1, ?_, ?_⟩ <;> simp only [e01_0, e01_1, e01_2] <;> linarith
    · exfalso; linarith
    · refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, ?_, ?_⟩ <;>
        simp only [Equiv.Perm.mul_apply, e12_0, e12_1, e12_2, e01_0, e01_1, e01_2] <;> linarith
    · refine ⟨Equiv.swap 0 2, ?_, ?_⟩ <;> simp only [e02_0, e02_1, e02_2] <;> linarith
  obtain ⟨σ, hσ21, hσ10⟩ := hex
  let ε : Fin 3 → ℝ := ![if 0 ≤ u (σ 0) then 1 else -1, if 0 ≤ u (σ 1) then 1 else -1,
    (if 0 ≤ u (σ 0) then 1 else -1) * (if 0 ≤ u (σ 1) then 1 else -1)]
  have hεabs : ∀ i : Fin 3, |ε i| = 1 := by
    intro i
    fin_cases i <;> simp only [ε] <;> split_ifs <;> norm_num
  have hεprod : ε 0 * ε 1 * ε 2 = 1 := by
    simp [ε]
    split_ifs <;> norm_num
  let T : E3 → E3 := fun x => e3 (ε 0 * x (σ 0)) (ε 1 * x (σ 1)) (ε 2 * x (σ 2))
  let Tinv : E3 → E3 := fun y =>
    WithLp.toLp 2 fun i => ε (σ.symm i) * y (σ.symm i)
  have hTTinv : ∀ y, T (Tinv y) = y := by
    intro y
    apply e3_ext <;>
    · simp only [T, Tinv, e3_zero, e3_one, e3_two, Equiv.symm_apply_apply]
      have hsq : ∀ i : Fin 3, ε i * ε i = 1 := fun i => by
        have := hεabs i
        rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp this with h | h <;> rw [h] <;> norm_num
      first | { rw [← mul_assoc, hsq 0, one_mul] } | { rw [← mul_assoc, hsq 1, one_mul] } |
        { rw [← mul_assoc, hsq 2, one_mul] }
  have hTinvT : ∀ x, Tinv (T x) = x := by
    intro x
    ext i
    have hi : ∀ k : Fin 3, ε k * ε k = 1 := fun k => by
      have := hεabs k
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp this with h | h <;> rw [h] <;> norm_num
    change ε (σ.symm i) * T x (σ.symm i) = x i
    have heq : T x (σ.symm i) = ε (σ.symm i) * x (σ (σ.symm i)) := by
      rcases fin3_cases (σ.symm i) with h | h | h <;> simp [T, h]
    rw [heq, Equiv.apply_symm_apply, ← mul_assoc, hi, one_mul]
  have hT_inner : ∀ x y : E3, ⟪T x, T y⟫ = ⟪x, y⟫ := by
    intro x y
    have hsq : ∀ k : Fin 3, ε k * ε k = 1 := fun k => by
      have := hεabs k
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp this with h | h <;> rw [h] <;> norm_num
    have hsum : ∑ i : Fin 3, x (σ i) * y (σ i) = ∑ i : Fin 3, x i * y i :=
      Equiv.sum_comp σ (fun i => x i * y i)
    rw [e3_inner, e3_inner]
    simp only [T, e3_zero, e3_one, e3_two]
    have hs3 : x (σ 0) * y (σ 0) + x (σ 1) * y (σ 1) + x (σ 2) * y (σ 2) =
        x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
      simpa [Fin.sum_univ_three] using hsum
    calc (ε 0 * x (σ 0)) * (ε 0 * y (σ 0)) + (ε 1 * x (σ 1)) * (ε 1 * y (σ 1)) +
          (ε 2 * x (σ 2)) * (ε 2 * y (σ 2))
        = (ε 0 * ε 0) * (x (σ 0) * y (σ 0)) + (ε 1 * ε 1) * (x (σ 1) * y (σ 1)) +
          (ε 2 * ε 2) * (x (σ 2) * y (σ 2)) := by ring
      _ = x (σ 0) * y (σ 0) + x (σ 1) * y (σ 1) + x (σ 2) * y (σ 2) := by
          rw [hsq 0, hsq 1, hsq 2, one_mul, one_mul, one_mul]
      _ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := hs3
  have hTS0 : ∀ x, x ∈ S0 ↔ T x ∈ S0 := by
    intro x
    rw [S0_prop, S0_prop]
    have hprod_perm : x (σ 0) * x (σ 1) * x (σ 2) = x 0 * x 1 * x 2 := by
      have hp := Equiv.prod_comp σ (fun i => x i)
      simpa [Fin.prod_univ_three, mul_assoc] using hp
    constructor
    · rintro ⟨habs, hprod⟩
      refine ⟨?_, ?_⟩
      · have h012 : (|T x 0| = 3 ∧ |T x 1| = 1 ∧ |T x 2| = 1) ∨
            (|T x 0| = 1 ∧ |T x 1| = 3 ∧ |T x 2| = 1) ∨
            (|T x 0| = 1 ∧ |T x 1| = 1 ∧ |T x 2| = 3) := by
          have ha : ∀ k : Fin 3, |T x k| = |x (σ k)| := fun k => by
            fin_cases k <;> simp [T, abs_mul, hεabs]
          rw [ha 0, ha 1, ha 2]
          have hset : ({σ 0, σ 1, σ 2} : Finset (Fin 3)) = Finset.univ := by
            ext k
            simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, iff_true]
            by_cases k0 : k = σ 0
            · exact Or.inl k0
            · by_cases k1 : k = σ 1
              · exact Or.inr (Or.inl k1)
              · right; right
                have : σ.symm k = 2 := by
                  have h0 : σ.symm k ≠ 0 := fun h => k0 (by rw [← h, Equiv.apply_symm_apply])
                  have h1 : σ.symm k ≠ 1 := fun h => k1 (by rw [← h, Equiv.apply_symm_apply])
                  rcases fin3_cases (σ.symm k) with h | h | h <;> simp_all
                rw [← this, Equiv.apply_symm_apply]
          have hd01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
          have hd02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
          have hd12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
          rcases habs with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩
          · have : σ 0 = 0 ∨ σ 1 = 0 ∨ σ 2 = 0 := by
              have hm : (0 : Fin 3) ∈ ({σ 0, σ 1, σ 2} : Finset (Fin 3)) := hset ▸ Finset.mem_univ 0
              simpa [eq_comm] using hm
            rcases this with hs | hs | hs
            · left; refine ⟨by rw [hs, a0],
                by rcases fin3_cases (σ 1) with h | h | h <;> simp_all,
                by rcases fin3_cases (σ 2) with h | h | h <;> simp_all⟩
            · right; left; refine ⟨
                by rcases fin3_cases (σ 0) with h | h | h <;> simp_all,
                by rw [hs, a0],
                by rcases fin3_cases (σ 2) with h | h | h <;> simp_all⟩
            · right; right; refine ⟨
                by rcases fin3_cases (σ 0) with h | h | h <;> simp_all,
                by rcases fin3_cases (σ 1) with h | h | h <;> simp_all,
                by rw [hs, a0]⟩
          · have : σ 0 = 1 ∨ σ 1 = 1 ∨ σ 2 = 1 := by
              have hm : (1 : Fin 3) ∈ ({σ 0, σ 1, σ 2} : Finset (Fin 3)) := hset ▸ Finset.mem_univ 1
              simpa [eq_comm] using hm
            rcases this with hs | hs | hs
            · left; refine ⟨by rw [hs, a1],
                by rcases fin3_cases (σ 1) with h | h | h <;> simp_all,
                by rcases fin3_cases (σ 2) with h | h | h <;> simp_all⟩
            · right; left; refine ⟨
                by rcases fin3_cases (σ 0) with h | h | h <;> simp_all,
                by rw [hs, a1],
                by rcases fin3_cases (σ 2) with h | h | h <;> simp_all⟩
            · right; right; refine ⟨
                by rcases fin3_cases (σ 0) with h | h | h <;> simp_all,
                by rcases fin3_cases (σ 1) with h | h | h <;> simp_all,
                by rw [hs, a1]⟩
          · have : σ 0 = 2 ∨ σ 1 = 2 ∨ σ 2 = 2 := by
              have hm : (2 : Fin 3) ∈ ({σ 0, σ 1, σ 2} : Finset (Fin 3)) := hset ▸ Finset.mem_univ 2
              simpa [eq_comm] using hm
            rcases this with hs | hs | hs
            · left; refine ⟨by rw [hs, a2],
                by rcases fin3_cases (σ 1) with h | h | h <;> simp_all,
                by rcases fin3_cases (σ 2) with h | h | h <;> simp_all⟩
            · right; left; refine ⟨
                by rcases fin3_cases (σ 0) with h | h | h <;> simp_all,
                by rw [hs, a2],
                by rcases fin3_cases (σ 2) with h | h | h <;> simp_all⟩
            · right; right; refine ⟨
                by rcases fin3_cases (σ 0) with h | h | h <;> simp_all,
                by rcases fin3_cases (σ 1) with h | h | h <;> simp_all,
                by rw [hs, a2]⟩
        exact h012
      · simp only [T, e3_zero, e3_one, e3_two]
        calc (ε 0 * x (σ 0)) * (ε 1 * x (σ 1)) * (ε 2 * x (σ 2))
            = (ε 0 * ε 1 * ε 2) * (x (σ 0) * x (σ 1) * x (σ 2)) := by ring
          _ = 1 * (x 0 * x 1 * x 2) := by rw [hεprod, hprod_perm]
          _ = 3 := by rw [one_mul, hprod]
    · rintro ⟨habs, hprod⟩
      refine ⟨?_, ?_⟩
      · have ha : ∀ k : Fin 3, |T x k| = |x (σ k)| := fun k => by
          fin_cases k <;> simp [T, abs_mul, hεabs]
        rw [ha 0, ha 1, ha 2] at habs
        have hsum_sq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 11 := by
          have hp := Equiv.sum_comp σ (fun i => x i ^ 2)
          have h1 : x (σ 0) ^ 2 + x (σ 1) ^ 2 + x (σ 2) ^ 2 = 11 := by
            rcases habs with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
            · rw [← sq_abs (x (σ 0)), ← sq_abs (x (σ 1)), ← sq_abs (x (σ 2)), a0, a1, a2]; norm_num
          calc x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
              = ∑ i : Fin 3, x i ^ 2 := by simp [Fin.sum_univ_three, add_assoc]
            _ = ∑ i : Fin 3, x (σ i) ^ 2 := hp.symm
            _ = x (σ 0) ^ 2 + x (σ 1) ^ 2 + x (σ 2) ^ 2 := by simp [Fin.sum_univ_three, add_assoc]
            _ = 11 := h1
        have hmul_abs : ∀ k : Fin 3, |x (σ k)| = 1 ∨ |x (σ k)| = 3 := fun k => by
          fin_cases k <;> rcases habs with ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ | ⟨a0, a1, a2⟩ <;>
            simp_all
        have hi0 : |x 0| = 1 ∨ |x 0| = 3 := by simpa using hmul_abs (σ.symm 0)
        have hi1 : |x 1| = 1 ∨ |x 1| = 3 := by simpa using hmul_abs (σ.symm 1)
        have hi2 : |x 2| = 1 ∨ |x 2| = 3 := by simpa using hmul_abs (σ.symm 2)
        rw [← sq_abs (x 0), ← sq_abs (x 1), ← sq_abs (x 2)] at hsum_sq
        rcases hi0 with a0 | a0 <;> rcases hi1 with a1 | a1 <;> rcases hi2 with a2 | a2 <;>
        · rw [a0, a1, a2] at hsum_sq
          first
            | { norm_num at hsum_sq; done }
            | { left; exact ⟨a0, a1, a2⟩ }
            | { right; left; exact ⟨a0, a1, a2⟩ }
            | { right; right; exact ⟨a0, a1, a2⟩ }
      · simp only [T, e3_zero, e3_one, e3_two] at hprod
        calc x 0 * x 1 * x 2 = x (σ 0) * x (σ 1) * x (σ 2) := hprod_perm.symm
          _ = 1 * (x (σ 0) * x (σ 1) * x (σ 2)) := (one_mul _).symm
          _ = (ε 0 * ε 1 * ε 2) * (x (σ 0) * x (σ 1) * x (σ 2)) := by rw [hεprod]
          _ = (ε 0 * x (σ 0)) * (ε 1 * x (σ 1)) * (ε 2 * x (σ 2)) := by ring
          _ = 3 := hprod
  let u' := T u
  have hu'0 : 0 ≤ u' 0 := by
    simp only [u', T, e3_zero, ε, Matrix.cons_val_zero]
    split_ifs with h <;> nlinarith
  have hu'1 : 0 ≤ u' 1 := by
    simp [u', T, ε]
    split_ifs with h <;> nlinarith
  have hu'10 : u' 1 ≤ u' 0 := by
    have h0eq : u' 0 = |u (σ 0)| := by
      simp [u', T, ε]
      split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (not_le.mp h)]
    have h1eq : u' 1 = |u (σ 1)| := by
      simp [u', T, ε]
      split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (not_le.mp h)]
    rw [h0eq, h1eq]; exact hσ10
  have hu'21 : |u' 2| ≤ u' 1 := by
    have h1eq : u' 1 = |u (σ 1)| := by
      simp [u', T, ε]
      split_ifs with h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg (not_le.mp h)]
    have h2eq : |u' 2| = |u (σ 2)| := by
      simp only [u', T, e3_two, abs_mul, hεabs 2, one_mul]
    rw [h1eq, h2eq]; exact hσ21
  have hu'norm : ‖u'‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), ← real_inner_self_eq_norm_sq,
      hT_inner, real_inner_self_eq_norm_sq, hu.1]
  let F' := S0.filter (fun s => ∀ t ∈ S0, ⟪t, u'⟫ ≤ ⟪s, u'⟫)
  have hF'card : 3 ≤ F'.card := by
    let F := S0.filter (fun s => ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪s, u⟫)
    have hmap : F.image T ⊆ F' := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      rw [Finset.mem_filter] at hs ⊢
      refine ⟨(hTS0 s).mp hs.1, fun t ht => ?_⟩
      rw [← hTTinv t, hT_inner, hT_inner]
      exact hs.2 (Tinv t) ((hTS0 (Tinv t)).mpr (by rwa [hTTinv]))
    have hinj : Function.Injective T := fun x y h => by rw [← hTinvT x, h, hTinvT]
    calc 3 ≤ F.card := hcard
      _ = (F.image T).card := (Finset.card_image_of_injective F hinj).symm
      _ ≤ F'.card := Finset.card_le_card hmap
  obtain ⟨heq01, heq12⟩ := inner_max_sorted hu'0 hu'1 hu'10 hu'21 hu'norm rfl hF'card
  have hsq : u' 0 ^ 2 = 1 / 3 := by
    have hns := e3_norm_sq u'
    rw [hu'norm] at hns
    have h1 : u' 1 ^ 2 = u' 0 ^ 2 := by rw [heq01]
    have h2 : u' 2 ^ 2 = u' 0 ^ 2 := by
      rw [heq01]
      rcases heq12 with h | h
      · rw [h]
      · rw [h]; ring
    linarith
  have ha0 : |u' 0| = 1 / Real.sqrt 3 := by
    rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs, hsq, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  have ha1 : |u' 1| = 1 / Real.sqrt 3 := by rw [← heq01]; exact ha0
  have ha2 : |u' 2| = 1 / Real.sqrt 3 := by
    rcases heq12 with h | h
    · rw [← h]; exact ha1
    · have h2' : u' 2 = -u' 1 := by linarith
      rw [h2', abs_neg]; exact ha1
  have habsσ : ∀ k : Fin 3, |u (σ k)| = 1 / Real.sqrt 3 := by
    intro k
    have h1 : |u' k| = |u (σ k)| := by
      rcases fin3_cases k with rfl | rfl | rfl
      · simp only [u', T, e3_zero, abs_mul, hεabs 0, one_mul]
      · simp only [u', T, e3_one, abs_mul, hεabs 1, one_mul]
      · simp only [u', T, e3_two, abs_mul, hεabs 2, one_mul]
    rcases fin3_cases k with rfl | rfl | rfl <;> rw [← h1] <;> [exact ha0; exact ha1; exact ha2]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Equiv.apply_symm_apply] using habsσ (σ.symm 0)
  · simpa only [Equiv.apply_symm_apply] using habsσ (σ.symm 1)
  · simpa only [Equiv.apply_symm_apply] using habsσ (σ.symm 2)

end FaceClassification

section NotDeltahedron

private noncomputable def hexNormal : E3 := e3 (-1 / Real.sqrt 3) (-1 / Real.sqrt 3) (-1 / Real.sqrt 3)

private lemma hexNormal_norm : ‖hexNormal‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), e3_norm_sq]
  simp only [hexNormal, e3_zero, e3_one, e3_two, div_pow, neg_sq, one_pow]
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

private lemma hexNormal_face :
    face P0 hexNormal =
      convexHull ℝ ({e3 1 (-3) (-1), e3 1 (-1) (-3), e3 (-1) 1 (-3),
        e3 (-3) 1 (-1), e3 (-3) (-1) 1, e3 (-1) (-3) 1} : Set E3) := by
  rw [face_eq_convexHull]
  congr 1
  have hsq : 0 < Real.sqrt 3 := by positivity
  have hinner : ∀ t : E3, ⟪t, hexNormal⟫ = -(t 0 + t 1 + t 2) / Real.sqrt 3 := by
    intro t
    simp only [hexNormal, e3_inner, e3_zero, e3_one, e3_two]
    ring
  ext s
  simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hs, hmax⟩
    have h1 := hmax (e3 1 (-3) (-1)) (by simp [S0])
    rw [hinner, hinner] at h1
    have h1' : (3 : ℝ) ≤ -(s 0 + s 1 + s 2) := by
      have h2 := (div_le_div_iff_of_pos_right hsq).mp h1
      simp only [e3_zero, e3_one, e3_two] at h2
      linarith
    rcases S0_mem_or_cases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [e3_zero, e3_one, e3_two] at h1'
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · left; rfl
    · right; left; rfl
    · right; right; right; left; rfl
    · exfalso; linarith
    · right; right; left; rfl
    · right; right; right; right; left; rfl
    · right; right; right; right; right; rfl
    · exfalso; linarith
  · intro hs
    have hsS : s ∈ S0 := by
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [S0]
    refine ⟨hsS, fun t ht => ?_⟩
    have hle : ⟪t, hexNormal⟫ ≤ 3 / Real.sqrt 3 := by
      rw [hinner]
      rcases S0_mem_or_cases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [e3_zero, e3_one, e3_two] <;>
        exact div_le_div_of_nonneg_right (by norm_num) hsq.le
    have heq : ⟪s, hexNormal⟫ = 3 / Real.sqrt 3 := by
      rw [hinner]
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [e3_zero, e3_one, e3_two] <;> norm_num
    linarith

private lemma hexNormal_isFaceNormal : IsFaceNormal P0 hexNormal := by
  refine ⟨hexNormal_norm, fun hcol => ?_⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  obtain ⟨p0, v, hv⟩ := hcol
  have hmem : ∀ s : E3,
      s ∈ ({e3 1 (-3) (-1), e3 1 (-1) (-3), e3 (-1) 1 (-3),
        e3 (-3) 1 (-1), e3 (-3) (-1) 1, e3 (-1) (-3) 1} : Set E3) → s ∈ face P0 hexNormal := by
    intro s hs
    rw [hexNormal_face]
    exact subset_convexHull ℝ _ hs
  obtain ⟨r0, hr0⟩ := hv (e3 1 (-3) (-1)) (hmem _ (by simp))
  obtain ⟨r1, hr1⟩ := hv (e3 1 (-1) (-3)) (hmem _ (by simp))
  obtain ⟨r2, hr2⟩ := hv (e3 (-1) 1 (-3)) (hmem _ (by simp))
  have h10 : e3 1 (-1) (-3) - e3 1 (-3) (-1) = (r1 - r0) • v := by
    rw [hr1, hr0]
    simp only [vadd_eq_add, sub_smul]
    abel
  have h20 : e3 (-1) 1 (-3) - e3 1 (-3) (-1) = (r2 - r0) • v := by
    rw [hr2, hr0]
    simp only [vadd_eq_add, sub_smul]
    abel
  have h10_0 := congrArg (fun x => x 0) h10
  have h10_1 := congrArg (fun x => x 1) h10
  have h20_0 := congrArg (fun x => x 0) h20
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e3_zero, e3_one] at h10_0 h10_1 h20_0
  rcases mul_eq_zero.mp (by linarith : (r1 - r0) * v 0 = 0) with hr | hv0
  · rw [hr, zero_mul] at h10_1; norm_num at h10_1
  · rw [hv0, mul_zero] at h20_0; norm_num at h20_0

private noncomputable def Hhex : Finset E3 :=
  {e3 1 (-3) (-1), e3 1 (-1) (-3), e3 (-1) 1 (-3),
   e3 (-3) 1 (-1), e3 (-3) (-1) 1, e3 (-1) (-3) 1}

private lemma hexNormal_face_Hhex : face P0 hexNormal = convexHull ℝ (Hhex : Set E3) := by
  simpa [Hhex] using hexNormal_face

private lemma hex_norm_le {y : E3} (hy : y ∈ face P0 hexNormal) :
    ‖y - e3 (-1) (-1) (-1)‖ ≤ Real.sqrt 8 := by
  let c0 : E3 := e3 (-1) (-1) (-1)
  rw [hexNormal_face_Hhex, Finset.convexHull_eq] at hy
  obtain ⟨w, hw0, hw1, hwy⟩ := hy
  have hnorm_s : ∀ s ∈ Hhex, ‖s - c0‖ ≤ Real.sqrt 8 := by
    intro s hs
    have hsq : ‖s - c0‖ ^ 2 = 8 := by
      rw [e3_norm_sq]
      simp only [Hhex, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [PiLp.sub_apply, c0, e3_zero, e3_one, e3_two] <;> norm_num
    exact le_of_eq (by rw [← Real.sqrt_sq (norm_nonneg _), hsq])
  have hsum : y - c0 = ∑ s ∈ Hhex, w s • (s - c0) := by
    rw [← hwy, finset_centerMass_id hw1]
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
  change ‖y - c0‖ ≤ Real.sqrt 8
  rw [hsum]
  calc ‖∑ s ∈ Hhex, w s • (s - c0)‖
      ≤ ∑ s ∈ Hhex, ‖w s • (s - c0)‖ := norm_sum_le _ _
    _ = ∑ s ∈ Hhex, w s * ‖s - c0‖ := by
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw0 s hs)]
    _ ≤ ∑ s ∈ Hhex, w s * Real.sqrt 8 := Finset.sum_le_sum fun s hs =>
        mul_le_mul_of_nonneg_left (hnorm_s s hs) (hw0 s hs)
    _ = (∑ s ∈ Hhex, w s) * Real.sqrt 8 := (Finset.sum_mul _ _ _).symm
    _ = Real.sqrt 8 := by rw [hw1, one_mul]

private lemma convexHull_triple_exists_weights {a b c p : E3}
    (hp : p ∈ convexHull ℝ ({a, b, c} : Set E3)) :
    ∃ wa wb wc : ℝ, 0 ≤ wa ∧ 0 ≤ wb ∧ 0 ≤ wc ∧ wa + wb + wc = 1 ∧
      p = wa • a + wb • b + wc • c := by
  let S : Set E3 := {x | ∃ wa wb wc : ℝ, 0 ≤ wa ∧ 0 ≤ wb ∧ 0 ≤ wc ∧ wa + wb + wc = 1 ∧
    x = wa • a + wb • b + wc • c}
  have hsub : convexHull ℝ ({a, b, c} : Set E3) ⊆ S := by
    refine convexHull_min ?_ ?_
    · rintro x (rfl | rfl | rfl)
      · exact ⟨1, 0, 0, by norm_num, le_rfl, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 1, 0, le_rfl, by norm_num, le_rfl, by norm_num, by simp⟩
      · exact ⟨0, 0, 1, le_rfl, le_rfl, by norm_num, by norm_num, by simp⟩
    · rintro x ⟨wa1, wb1, wc1, ha1, hb1, hc1, hs1, rfl⟩
        y ⟨wa2, wb2, wc2, ha2, hb2, hc2, hs2, rfl⟩ u v hu hv huv
      refine ⟨u * wa1 + v * wa2, u * wb1 + v * wb2, u * wc1 + v * wc2,
        add_nonneg (mul_nonneg hu ha1) (mul_nonneg hv ha2),
        add_nonneg (mul_nonneg hu hb1) (mul_nonneg hv hb2),
        add_nonneg (mul_nonneg hu hc1) (mul_nonneg hv hc2), by nlinarith, ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
  exact hsub hp

private lemma convexHull_triple_extreme {a b c c0 p : E3}
    (hp : p ∈ convexHull ℝ ({a, b, c} : Set E3))
    (hp8 : ‖p - c0‖ ^ 2 = 8)
    (ha : ‖a - c0‖ ≤ Real.sqrt 8)
    (hb : ‖b - c0‖ ≤ Real.sqrt 8)
    (hc : ‖c - c0‖ ≤ Real.sqrt 8) :
    p = a ∨ p = b ∨ p = c := by
  obtain ⟨wa, wb, wc, hwa, hwb, hwc, hsum1, rfl⟩ := convexHull_triple_exists_weights hp
  have hp_diff : (wa • a + wb • b + wc • c) - c0 =
      wa • (a - c0) + wb • (b - c0) + wc • (c - c0) := by
    have h1 : 1 - (wa + wb + wc) = 0 := sub_eq_zero.mpr hsum1.symm
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -c0 i * h1
  have hnorm_sq : ∀ x : E3, ‖x - c0‖ ≤ Real.sqrt 8 → ‖x - c0‖ ^ 2 ≤ 8 := fun x hx => by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rwa [Real.sq_sqrt (by norm_num)] at h1
  have ha2 := hnorm_sq a ha
  have hb2 := hnorm_sq b hb
  have hc2 := hnorm_sq c hc
  have hin_le : ∀ x : E3, ‖x - c0‖ ≤ Real.sqrt 8 →
      ⟪x - c0, (wa • a + wb • b + wc • c) - c0⟫ ≤ 8 := fun x hx => by
    calc ⟪x - c0, (wa • a + wb • b + wc • c) - c0⟫
        ≤ ‖x - c0‖ * ‖(wa • a + wb • b + wc • c) - c0‖ := real_inner_le_norm _ _
      _ ≤ Real.sqrt 8 * Real.sqrt 8 := mul_le_mul hx
          (by rw [← Real.sqrt_sq (norm_nonneg _), hp8]) (norm_nonneg _) (by positivity)
      _ = 8 := Real.mul_self_sqrt (by norm_num)
  have hia := hin_le a ha
  have hib := hin_le b hb
  have hic := hin_le c hc
  have heq_inner :
      wa * ⟪a - c0, (wa • a + wb • b + wc • c) - c0⟫ +
      wb * ⟪b - c0, (wa • a + wb • b + wc • c) - c0⟫ +
      wc * ⟪c - c0, (wa • a + wb • b + wc • c) - c0⟫ = 8 := by
    calc wa * ⟪a - c0, (wa • a + wb • b + wc • c) - c0⟫ +
        wb * ⟪b - c0, (wa • a + wb • b + wc • c) - c0⟫ +
        wc * ⟪c - c0, (wa • a + wb • b + wc • c) - c0⟫
        = ⟪wa • (a - c0) + wb • (b - c0) + wc • (c - c0),
            (wa • a + wb • b + wc • c) - c0⟫ := by
          simp only [inner_add_left, real_inner_smul_left]
      _ = ⟪(wa • a + wb • b + wc • c) - c0, (wa • a + wb • b + wc • c) - c0⟫ := by rw [hp_diff]
      _ = ‖(wa • a + wb • b + wc • c) - c0‖ ^ 2 := real_inner_self_eq_norm_sq _
      _ = 8 := hp8
  have hpoint : ∀ x : E3, ‖x - c0‖ ^ 2 ≤ 8 →
      8 ≤ ⟪x - c0, (wa • a + wb • b + wc • c) - c0⟫ →
      wa • a + wb • b + wc • c = x := by
    intro x hx2 hix
    have hdiff_sq : ‖x - (wa • a + wb • b + wc • c)‖ ^ 2 ≤ 0 := by
      have hsub : x - (wa • a + wb • b + wc • c) =
          (x - c0) - ((wa • a + wb • b + wc • c) - c0) := by abel
      rw [hsub, norm_sub_sq_real]
      linarith
    have h0 : ‖x - (wa • a + wb • b + wc • c)‖ ^ 2 = 0 := le_antisymm hdiff_sq (sq_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))).symm
  by_cases ha0 : 0 < wa
  · left; apply hpoint a ha2; by_contra hlt; push Not at hlt; nlinarith
  · by_cases hb0 : 0 < wb
    · right; left; apply hpoint b hb2; by_contra hlt; push Not at hlt; nlinarith
    · by_cases hc0 : 0 < wc
      · right; right; apply hpoint c hc2; by_contra hlt; push Not at hlt; nlinarith
      · exfalso; linarith

private lemma P0_not_deltahedron : ¬ IsDeltahedron P0 := by
  intro hdelta
  obtain ⟨a, b, c, htri, _⟩ := hdelta hexNormal hexNormal_isFaceNormal
  let c0 : E3 := e3 (-1) (-1) (-1)
  let h : Fin 4 → E3 := ![e3 1 (-3) (-1), e3 1 (-1) (-3), e3 (-1) 1 (-3), e3 (-3) 1 (-1)]
  have ha_le : ‖a - c0‖ ≤ Real.sqrt 8 := hex_norm_le (htri ▸ subset_convexHull ℝ _ (by simp))
  have hb_le : ‖b - c0‖ ≤ Real.sqrt 8 := hex_norm_le (htri ▸ subset_convexHull ℝ _ (by simp))
  have hc_le : ‖c - c0‖ ≤ Real.sqrt 8 := hex_norm_le (htri ▸ subset_convexHull ℝ _ (by simp))
  have h_in_face : ∀ k : Fin 4, h k ∈ face P0 hexNormal := by
    intro k
    rw [hexNormal_face_Hhex]
    refine subset_convexHull ℝ _ ?_
    fin_cases k <;> simp [h, Hhex]
  have hnorm8 : ∀ k : Fin 4, ‖h k - c0‖ ^ 2 = 8 := by
    intro k
    rw [e3_norm_sq]
    fin_cases k <;> simp only [h, c0, PiLp.sub_apply, e3_zero, e3_one, e3_two] <;> norm_num
  have h_eq_mem : ∀ k : Fin 4, h k ∈ ({a, b, c} : Finset E3) := by
    intro k
    have hk := convexHull_triple_extreme (htri ▸ h_in_face k) (hnorm8 k) ha_le hb_le hc_le
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
  have h_inj : Function.Injective h := by
    intro i j hij
    have h0 := congrArg (fun x => x 0) hij
    have h1 := congrArg (fun x => x 1) hij
    have h2 := congrArg (fun x => x 2) hij
    fin_cases i <;> fin_cases j
    all_goals try rfl
    all_goals exfalso
    all_goals try simp [h] at h0 h1 h2
    all_goals norm_num at h0
  have hsub : Finset.image h Finset.univ ⊆ ({a, b, c} : Finset E3) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact h_eq_mem k
  have hcard1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ h_inj, Finset.card_fin] at hcard1
  have hcard2 : ({a, b, c} : Finset E3).card ≤ 3 := by
    calc ({a, b, c} : Finset E3).card
        ≤ ({b, c} : Finset E3).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c} : Finset E3).card + 1 + 1 := by grw [Finset.card_insert_le]
      _ = 3 := by simp
  omega

end NotDeltahedron

section RotationInvariance

private lemma rotAxis_norm_sq {u v : E3} (hu : ‖u‖ = 1) (θ : ℝ) :
    ‖rotAxis u θ v‖ ^ 2 = ‖v‖ ^ 2 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 - 1 = 0 := by
    rw [← e3_norm_sq, hu, one_pow, sub_self]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 - 1 = 0 := by
    rw [Real.sin_sq_add_cos_sq θ, sub_self]
  simp only [rotAxis, e3_cross, e3_norm_sq, e3_inner, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, e3_zero, e3_one, e3_two]
  set k := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
  set vn := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  linear_combination
    (vn - k ^ 2) * hsc + (Real.sin θ ^ 2 * vn + (1 - Real.cos θ) ^ 2 * k ^ 2) * hu2

private lemma rotAxis_add (u : E3) (θ : ℝ) (x y : E3) :
    rotAxis u θ (x + y) = rotAxis u θ x + rotAxis u θ y := by
  apply e3_ext <;>
    simp only [rotAxis, e3_cross, e3_inner, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e3_zero, e3_one, e3_two] <;> ring

private lemma rotAxis_sub (u : E3) (θ : ℝ) (x y : E3) :
    rotAxis u θ (x - y) = rotAxis u θ x - rotAxis u θ y := by
  apply e3_ext <;>
    simp only [rotAxis, e3_cross, e3_inner, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e3_zero, e3_one, e3_two] <;> ring

private lemma rotAxis_smul (u : E3) (θ r : ℝ) (x : E3) :
    rotAxis u θ (r • x) = r • rotAxis u θ x := by
  apply e3_ext <;>
    simp only [rotAxis, e3_cross, e3_inner, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, e3_zero, e3_one, e3_two] <;> ring

private lemma rotAbout_isometry {c u : E3} (hu : ‖u‖ = 1) (θ : ℝ) :
    Isometry (rotAbout c u θ) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : rotAbout c u θ x - rotAbout c u θ y = rotAxis u θ (x - y) := by
    simp only [rotAbout]
    rw [add_sub_add_left_eq_sub, ← rotAxis_sub, sub_sub_sub_cancel_right]
  rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), rotAxis_norm_sq hu θ]

private noncomputable def reflPlane (c u x : E3) : E3 :=
  x - (2 * ⟪x - c, u⟫) • u

private lemma reflPlane_isometry {c u : E3} (hu : ‖u‖ = 1) :
    Isometry (reflPlane c u) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : reflPlane c u x - reflPlane c u y = (x - y) - (2 * ⟪x - y, u⟫) • u := by
    simp only [reflPlane]
    have hin : ⟪x - c, u⟫ - ⟪y - c, u⟫ = ⟪x - y, u⟫ := by
      rw [← inner_sub_left]
      congr 1
      abel
    rw [sub_sub_sub_comm, ← sub_smul, ← mul_sub, hin]
  rw [hsub, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_smul,
    real_inner_smul_right, hu, Real.norm_eq_abs]
  have hsq : ‖x - y‖ ^ 2 + (|2 * ⟪x - y, u⟫| * 1) ^ 2 - 2 * (2 * ⟪x - y, u⟫ * ⟪x - y, u⟫) =
      ‖x - y‖ ^ 2 := by
    rw [mul_one, sq_abs]
    ring
  linarith [hsq]

private lemma cos_two_pi_div_three : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

private lemma sin_two_pi_div_three : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma image_convexHull_affine {f : E3 → E3}
    (hf : ∀ (a b : ℝ) (x y : E3), a + b = 1 → f (a • x + b • y) = a • f x + b • f y)
    (T : Finset E3) :
    f '' convexHull ℝ (T : Set E3) = convexHull ℝ (f '' (T : Set E3)) := by
  apply Set.eq_of_subset_of_subset
  · rintro _ ⟨x, hx, rfl⟩
    rw [Finset.convexHull_eq] at hx
    obtain ⟨w, hw0, hw1, hwx⟩ := hx
    have hsum : ∀ (s : Finset E3) (v : E3 → ℝ), (∀ t ∈ s, 0 ≤ v t) → (∑ t ∈ s, v t) = 1 →
        f (∑ t ∈ s, v t • t) = ∑ t ∈ s, v t • f t := by
      intro s
      induction s using Finset.induction with
      | empty => intro v _ hsum1; simp at hsum1
      | @insert a s ha ih =>
        intro v hv0 hv1
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        by_cases hsum0 : ∑ t ∈ s, v t = 0
        · have hvs : ∀ t ∈ s, v t = 0 := fun t ht =>
            le_antisymm (by
              have := Finset.single_le_sum (fun x hx => hv0 x (Finset.mem_insert_of_mem hx)) ht
              linarith) (hv0 t (Finset.mem_insert_of_mem ht))
          have hva : v a = 1 := by
            rw [Finset.sum_insert ha] at hv1
            linarith
          have hs0 : ∑ t ∈ s, v t • t = 0 := Finset.sum_eq_zero fun t ht => by rw [hvs t ht, zero_smul]
          have hs0' : ∑ t ∈ s, v t • f t = 0 := Finset.sum_eq_zero fun t ht => by rw [hvs t ht, zero_smul]
          rw [hs0, hs0', hva, one_smul, one_smul, add_zero, add_zero]
        · have hs_pos : 0 < ∑ t ∈ s, v t :=
            lt_of_le_of_ne (Finset.sum_nonneg fun t ht => hv0 t (Finset.mem_insert_of_mem ht))
              (Ne.symm hsum0)
          let S := ∑ t ∈ s, v t
          have hS : S = ∑ t ∈ s, v t := rfl
          have hcomb : v a • a + ∑ t ∈ s, v t • t = v a • a + S • ∑ t ∈ s, (v t / S) • t := by
            congr 1
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun t _ => ?_
            rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
          rw [hcomb, hf (v a) S (a) (∑ t ∈ s, (v t / S) • t) (by rw [← Finset.sum_insert ha]; exact hv1)]
          rw [ih (fun t => v t / S) (fun t ht => div_nonneg (hv0 t (Finset.mem_insert_of_mem ht)) hs_pos.le)
            (by rw [← Finset.sum_div, div_self hs_pos.ne'])]
          congr 1
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [smul_smul, mul_div_cancel₀ _ hs_pos.ne']
    rw [← hwx, finset_centerMass_id hw1, hsum T w hw0 hw1]
    refine (convex_convexHull ℝ (f '' (T : Set E3))).sum_mem (fun t ht => hw0 t ht) hw1 ?_
    intro t ht
    exact subset_convexHull ℝ _ ⟨t, ht, rfl⟩
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨t, ht, rfl⟩
      exact ⟨t, subset_convexHull ℝ _ ht, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
      refine ⟨a • x + b • y, (convex_convexHull ℝ _ ) hx hy ha hb hab, ?_⟩
      exact hf a b x y hab

private lemma rotAbout_affine (c u : E3) (θ a b : ℝ) (x y : E3) (hab : a + b = 1) :
    rotAbout c u θ (a • x + b • y) = a • rotAbout c u θ x + b • rotAbout c u θ y := by
  have hc : 1 - (a + b) = 0 := sub_eq_zero.mpr hab.symm
  have hsub : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination -c i * hc
  simp only [rotAbout, hsub, rotAxis_add, rotAxis_smul]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination c i * hc

private lemma inner_cross_self (u w : E3) : ⟪w, cross u w⟫ = 0 := by
  rw [e3_inner, e3_cross]
  simp only [e3_zero, e3_one, e3_two]
  ring

private lemma rotAbout_fix_of_orth {c u y : E3}
    (hrot : rotAbout c u (2 * Real.pi / 3) y = y)
    (horth : ⟪y - c, u⟫ = 0) : y = c := by
  let w := y - c
  have hfix : rotAxis u (2 * Real.pi / 3) w = w := by
    have h1 := congrArg (fun z => z - c) hrot
    simpa [rotAbout, w] using h1
  have horth' : ⟪u, w⟫ = 0 := by
    rw [real_inner_comm]
    exact horth
  simp only [rotAxis, cos_two_pi_div_three, sin_two_pi_div_three, horth', mul_zero, zero_smul,
    add_zero] at hfix
  have hcw : (3 / 2 : ℝ) • w = (Real.sqrt 3 / 2) • cross u w := by
    ext i
    have hi := congrArg (fun z => z i) hfix
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  have hin : ⟪w, (3 / 2 : ℝ) • w⟫ = ⟪w, (Real.sqrt 3 / 2) • cross u w⟫ := by
    rw [hcw]
  rw [real_inner_smul_right, real_inner_smul_right, inner_cross_self, mul_zero] at hin
  have hww : ⟪w, w⟫ = 0 := by linarith
  rw [real_inner_self_eq_norm_sq] at hww
  have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hww)
  exact sub_eq_zero.mp hw0

private lemma reflPlane_eq_self_of_orth {c u x : E3} (h : ⟪x - c, u⟫ = 0) :
    reflPlane c u x = x := by
  simp [reflPlane, h]

private lemma cen_eq_from_symms {u c : E3} (hu : IsFaceNormal P0 u)
    (hrot_img : rotAbout c u (2 * Real.pi / 3) '' face P0 u = face P0 u)
    (hrefl_img : reflPlane c u '' face P0 u = face P0 u)
    (cen : Set E3 → E3) (hcen : IsCentreRule cen) :
    cen (face P0 u) = c := by
  have h1 := hcen P0 u P0_isConvexPolyhedron hu _ (rotAbout_isometry hu.1 _) hrot_img
  have h2 := hcen P0 u P0_isConvexPolyhedron hu _ (reflPlane_isometry hu.1) hrefl_img
  have horth : ⟪cen (face P0 u) - c, u⟫ = 0 := by
    have hsub : (2 * ⟪cen (face P0 u) - c, u⟫) • u = 0 := by
      have h2' : cen (face P0 u) - (2 * ⟪cen (face P0 u) - c, u⟫) • u = cen (face P0 u) := h2
      have := congrArg (fun z => cen (face P0 u) - z) h2'
      simpa using this
    have hn : ‖(2 * ⟪cen (face P0 u) - c, u⟫) • u‖ = 0 := by rw [hsub, norm_zero]
    rw [norm_smul, hu.1, mul_one, Real.norm_eq_abs, abs_eq_zero] at hn
    linarith
  exact rotAbout_fix_of_orth h1 horth

private lemma tri_face_filter {s0 s1 s2 : ℝ}
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hprod : s0 * s1 * s2 = 1) :
    let u := e3 (s0 / Real.sqrt 3) (s1 / Real.sqrt 3) (s2 / Real.sqrt 3)
    S0.filter (fun s => ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪s, u⟫) =
      {e3 (3 * s0) s1 s2, e3 s0 (3 * s1) s2, e3 s0 s1 (3 * s2)} := by
  intro u
  have hsq : 0 < Real.sqrt 3 := by positivity
  have hs0sq : s0 * s0 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
  have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  have htrans_mem : ∀ v : E3, v ∈ S0 → e3 (v 0 * s0) (v 1 * s1) (v 2 * s2) ∈ S0 := by
    intro v hv
    rw [S0_prop] at hv ⊢
    rcases hv with ⟨habs, hp⟩
    refine ⟨?_, ?_⟩
    · simp only [e3_zero, e3_one, e3_two, abs_mul,
        show |s0| = 1 from by rcases hs0 with rfl | rfl <;> norm_num,
        show |s1| = 1 from by rcases hs1 with rfl | rfl <;> norm_num,
        show |s2| = 1 from by rcases hs2 with rfl | rfl <;> norm_num, mul_one]
      exact habs
    · simp only [e3_zero, e3_one, e3_two]
      calc (v 0 * s0) * (v 1 * s1) * (v 2 * s2)
          = (v 0 * v 1 * v 2) * (s0 * s1 * s2) := by ring
        _ = 3 * 1 := by rw [hp, hprod]
        _ = 3 := mul_one 3
  have hinner_v : ∀ t : E3, ⟪t, u⟫ = (t 0 * s0 + t 1 * s1 + t 2 * s2) / Real.sqrt 3 := by
    intro t
    simp only [u, e3_inner, e3_zero, e3_one, e3_two]
    ring
  have hmax_val : ∀ v ∈ S0, ⟪v, u⟫ ≤ 5 / Real.sqrt 3 := by
    intro v hv
    have hv' := htrans_mem v hv
    rw [hinner_v]
    have hle5 : v 0 * s0 + v 1 * s1 + v 2 * s2 ≤ 5 := by
      rcases S0_mem_or_cases hv' with h | h | h | h | h | h | h | h | h | h | h | h <;>
      · have h0 := congrArg (fun z => z 0) h
        have h1 := congrArg (fun z => z 1) h
        have h2 := congrArg (fun z => z 2) h
        simp only [e3_zero, e3_one, e3_two] at h0 h1 h2
        linarith
    exact div_le_div_of_nonneg_right hle5 hsq.le
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨htS, hmax⟩
    have hv' := htrans_mem t htS
    have h1 := hmax (e3 (3 * s0) s1 s2) (by
      simpa only [e3_zero, e3_one, e3_two, one_mul] using htrans_mem (e3 3 1 1) (by simp [S0]))
    have ht_ge5 : 5 ≤ t 0 * s0 + t 1 * s1 + t 2 * s2 := by
      rw [hinner_v, hinner_v] at h1
      simp only [e3_zero, e3_one, e3_two] at h1
      have h5 : (3 * s0) * s0 + s1 * s1 + s2 * s2 = 5 := by
        calc (3 * s0) * s0 + s1 * s1 + s2 * s2 = 3 * (s0 * s0) + s1 * s1 + s2 * s2 := by ring
          _ = 5 := by rw [hs0sq, hs1sq, hs2sq]; norm_num
      rw [h5] at h1
      exact (div_le_div_iff_of_pos_right hsq).mp h1
    have ht0 : t 0 = (t 0 * s0) * s0 := by rw [mul_assoc, hs0sq, mul_one]
    have ht1 : t 1 = (t 1 * s1) * s1 := by rw [mul_assoc, hs1sq, mul_one]
    have ht2 : t 2 = (t 2 * s2) * s2 := by rw [mul_assoc, hs2sq, mul_one]
    rcases S0_mem_or_cases hv' with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      have h0 := congrArg (fun z => z 0) h
      have h1 := congrArg (fun z => z 1) h
      have h2 := congrArg (fun z => z 2) h
      simp only [e3_zero, e3_one, e3_two] at h0 h1 h2
    · left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    · right; left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    · right; right; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    all_goals (exfalso; linarith)
  · intro ht
    have htS : t ∈ S0 := by
      rcases ht with rfl | rfl | rfl
      · simpa only [e3_zero, e3_one, e3_two, one_mul] using htrans_mem (e3 3 1 1) (by simp [S0])
      · simpa only [e3_zero, e3_one, e3_two, one_mul] using htrans_mem (e3 1 3 1) (by simp [S0])
      · simpa only [e3_zero, e3_one, e3_two, one_mul] using htrans_mem (e3 1 1 3) (by simp [S0])
    refine ⟨htS, fun w hw => ?_⟩
    have hle := hmax_val w hw
    have heq : ⟪t, u⟫ = 5 / Real.sqrt 3 := by
      rw [hinner_v]
      congr 1
      rcases ht with rfl | rfl | rfl <;>
      · simp only [e3_zero, e3_one, e3_two]
        nlinarith [hs0sq, hs1sq, hs2sq]
    linarith

private lemma hex_face_filter {s0 s1 s2 : ℝ}
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hprod : s0 * s1 * s2 = -1) :
    let u := e3 (s0 / Real.sqrt 3) (s1 / Real.sqrt 3) (s2 / Real.sqrt 3)
    S0.filter (fun s => ∀ t ∈ S0, ⟪t, u⟫ ≤ ⟪s, u⟫) =
      {e3 (3 * s0) s1 (-s2), e3 s0 (3 * s1) (-s2), e3 (-s0) (3 * s1) s2,
       e3 (-s0) s1 (3 * s2), e3 s0 (-s1) (3 * s2), e3 (3 * s0) (-s1) s2} := by
  intro u
  have hsq : 0 < Real.sqrt 3 := by positivity
  have hs0sq : s0 * s0 = 1 := by rcases hs0 with rfl | rfl <;> norm_num
  have hs1sq : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2sq : s2 * s2 = 1 := by rcases hs2 with rfl | rfl <;> norm_num
  have hneg_mem : ∀ v : E3, v ∈ S0 → e3 (-(v 0 * s0)) (-(v 1 * s1)) (-(v 2 * s2)) ∈ S0 := by
    intro v hv
    rw [S0_prop] at hv ⊢
    rcases hv with ⟨habs, hp⟩
    refine ⟨?_, ?_⟩
    · simp only [e3_zero, e3_one, e3_two, abs_neg, abs_mul,
        show |s0| = 1 from by rcases hs0 with rfl | rfl <;> norm_num,
        show |s1| = 1 from by rcases hs1 with rfl | rfl <;> norm_num,
        show |s2| = 1 from by rcases hs2 with rfl | rfl <;> norm_num, mul_one]
      exact habs
    · simp only [e3_zero, e3_one, e3_two]
      calc -(v 0 * s0) * -(v 1 * s1) * -(v 2 * s2)
          = -(v 0 * v 1 * v 2) * (s0 * s1 * s2) := by ring
        _ = -3 * (-1) := by rw [hp, hprod]
        _ = 3 := by norm_num
  have hmem_back : ∀ v : E3, v ∈ S0 → e3 (-v 0 * s0) (-v 1 * s1) (-v 2 * s2) ∈ S0 := by
    intro v hv
    rw [S0_prop] at hv ⊢
    rcases hv with ⟨habs, hp⟩
    refine ⟨?_, ?_⟩
    · simp only [e3_zero, e3_one, e3_two, abs_mul, abs_neg,
        show |s0| = 1 from by rcases hs0 with rfl | rfl <;> norm_num,
        show |s1| = 1 from by rcases hs1 with rfl | rfl <;> norm_num,
        show |s2| = 1 from by rcases hs2 with rfl | rfl <;> norm_num, mul_one]
      exact habs
    · simp only [e3_zero, e3_one, e3_two]
      calc (-v 0 * s0) * (-v 1 * s1) * (-v 2 * s2)
          = -(v 0 * v 1 * v 2) * (s0 * s1 * s2) := by ring
        _ = -3 * (-1) := by rw [hp, hprod]
        _ = 3 := by norm_num
  have hinner_v : ∀ t : E3, ⟪t, u⟫ = (t 0 * s0 + t 1 * s1 + t 2 * s2) / Real.sqrt 3 := by
    intro t
    simp only [u, e3_inner, e3_zero, e3_one, e3_two]
    ring
  have hmax_val : ∀ v ∈ S0, ⟪v, u⟫ ≤ 3 / Real.sqrt 3 := by
    intro v hv
    have hv' := hneg_mem v hv
    rw [hinner_v]
    have hge_neg3 : -3 ≤ -(v 0 * s0) + -(v 1 * s1) + -(v 2 * s2) := by
      rcases S0_mem_or_cases hv' with h | h | h | h | h | h | h | h | h | h | h | h <;>
      · have h0 := congrArg (fun z => z 0) h
        have h1 := congrArg (fun z => z 1) h
        have h2 := congrArg (fun z => z 2) h
        simp only [e3_zero, e3_one, e3_two] at h0 h1 h2
        linarith
    exact div_le_div_of_nonneg_right (by linarith) hsq.le
  ext t
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨htS, hmax⟩
    have hv' := hneg_mem t htS
    have h1 := hmax (e3 (3 * s0) s1 (-s2)) (by
      simpa only [e3_zero, e3_one, e3_two, neg_mul, one_mul, neg_neg] using
        hmem_back (e3 (-3) (-1) 1) (by simp [S0]))
    have ht_ge3 : 3 ≤ t 0 * s0 + t 1 * s1 + t 2 * s2 := by
      rw [hinner_v, hinner_v] at h1
      simp only [e3_zero, e3_one, e3_two] at h1
      have h3 : (3 * s0) * s0 + s1 * s1 + (-s2) * s2 = 3 := by
        calc (3 * s0) * s0 + s1 * s1 + (-s2) * s2 = 3 * (s0 * s0) + s1 * s1 - s2 * s2 := by ring
          _ = 3 := by rw [hs0sq, hs1sq, hs2sq]; norm_num
      rw [h3] at h1
      exact (div_le_div_iff_of_pos_right hsq).mp h1
    have ht0 : t 0 = (t 0 * s0) * s0 := by rw [mul_assoc, hs0sq, mul_one]
    have ht1 : t 1 = (t 1 * s1) * s1 := by rw [mul_assoc, hs1sq, mul_one]
    have ht2 : t 2 = (t 2 * s2) * s2 := by rw [mul_assoc, hs2sq, mul_one]
    rcases S0_mem_or_cases hv' with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals
      have h0 := congrArg (fun z => z 0) h
      have h1 := congrArg (fun z => z 1) h
      have h2 := congrArg (fun z => z 2) h
      simp only [e3_zero, e3_one, e3_two] at h0 h1 h2
      rw [neg_eq_iff_eq_neg] at h0 h1 h2
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · exfalso; linarith
    · right; right; left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    · right; right; right; left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    · right; right; right; right; right; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    · exfalso; linarith
    · right; right; right; right; left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    · left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    · right; left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;>
        [rw [ht0, h0]; rw [ht1, h1]; rw [ht2, h2]] <;> ring
    · exfalso; linarith
  · intro ht
    have htS : t ∈ S0 := by
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [e3_zero, e3_one, e3_two, neg_mul, one_mul, neg_neg] using
          hmem_back (e3 (-3) (-1) 1) (by simp [S0])
      · simpa only [e3_zero, e3_one, e3_two, neg_mul, one_mul, neg_neg] using
          hmem_back (e3 (-1) (-3) 1) (by simp [S0])
      · simpa only [e3_zero, e3_one, e3_two, neg_mul, one_mul, neg_neg] using
          hmem_back (e3 1 (-3) (-1)) (by simp [S0])
      · simpa only [e3_zero, e3_one, e3_two, neg_mul, one_mul, neg_neg] using
          hmem_back (e3 1 (-1) (-3)) (by simp [S0])
      · simpa only [e3_zero, e3_one, e3_two, neg_mul, one_mul, neg_neg] using
          hmem_back (e3 (-1) 1 (-3)) (by simp [S0])
      · simpa only [e3_zero, e3_one, e3_two, neg_mul, one_mul, neg_neg] using
          hmem_back (e3 (-3) 1 (-1)) (by simp [S0])
    refine ⟨htS, fun w hw => ?_⟩
    have hle := hmax_val w hw
    have heq : ⟪t, u⟫ = 3 / Real.sqrt 3 := by
      rw [hinner_v]
      congr 1
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp only [e3_zero, e3_one, e3_two]
        nlinarith [hs0sq, hs1sq, hs2sq]
    linarith

private lemma tri_rot_vertices (s0 s1 s2 : ℝ)
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hp : s0 * s1 * s2 = 1) :
    let u := e3 (s0 / Real.sqrt 3) (s1 / Real.sqrt 3) (s2 / Real.sqrt 3)
    let c := e3 (5 / 3 * s0) (5 / 3 * s1) (5 / 3 * s2)
    rotAbout c u (2 * Real.pi / 3) (e3 (3 * s0) s1 s2) = e3 s0 (3 * s1) s2 ∧
    rotAbout c u (2 * Real.pi / 3) (e3 s0 (3 * s1) s2) = e3 s0 s1 (3 * s2) ∧
    rotAbout c u (2 * Real.pi / 3) (e3 s0 s1 (3 * s2)) = e3 (3 * s0) s1 s2 := by
  intro u c
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3_pow : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
  · first
      | { norm_num at hp; done }
      | { refine ⟨?_, ?_, ?_⟩ <;> apply e3_ext <;>
          · simp only [u, c, rotAbout, rotAxis, e3_cross, e3_inner, cos_two_pi_div_three,
              sin_two_pi_div_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul, e3_zero, e3_one, e3_two]
            field_simp [hsq3]
            repeat rw [hsq3_pow]
            norm_num }

private lemma hex_rot_vertices (s0 s1 s2 : ℝ)
    (hs0 : s0 = 1 ∨ s0 = -1) (hs1 : s1 = 1 ∨ s1 = -1) (hs2 : s2 = 1 ∨ s2 = -1)
    (hp : s0 * s1 * s2 = -1) :
    let u := e3 (s0 / Real.sqrt 3) (s1 / Real.sqrt 3) (s2 / Real.sqrt 3)
    let c := e3 s0 s1 s2
    rotAbout c u (2 * Real.pi / 3) (e3 (3 * s0) s1 (-s2)) = e3 s0 (-s1) (3 * s2) ∧
    rotAbout c u (2 * Real.pi / 3) (e3 s0 (-s1) (3 * s2)) = e3 (-s0) (3 * s1) s2 ∧
    rotAbout c u (2 * Real.pi / 3) (e3 (-s0) (3 * s1) s2) = e3 (3 * s0) s1 (-s2) ∧
    rotAbout c u (2 * Real.pi / 3) (e3 s0 (3 * s1) (-s2)) = e3 (3 * s0) (-s1) s2 ∧
    rotAbout c u (2 * Real.pi / 3) (e3 (3 * s0) (-s1) s2) = e3 (-s0) s1 (3 * s2) ∧
    rotAbout c u (2 * Real.pi / 3) (e3 (-s0) s1 (3 * s2)) = e3 s0 (3 * s1) (-s2) := by
  intro u c
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3_pow : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases hs0 with rfl | rfl <;> rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;>
  · first
      | { norm_num at hp; done }
      | { refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply e3_ext <;>
          · simp only [u, c, rotAbout, rotAxis, e3_cross, e3_inner, cos_two_pi_div_three,
              sin_two_pi_div_three, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
              smul_eq_mul, e3_zero, e3_one, e3_two]
            field_simp [hsq3]
            repeat rw [hsq3_pow]
            norm_num }

private lemma face_rot_and_refl {u : E3} (hu : IsFaceNormal P0 u) :
    ∃ c : E3,
      rotAbout c u (2 * Real.pi / 3) '' face P0 u = face P0 u ∧
      reflPlane c u '' face P0 u = face P0 u := by
  obtain ⟨hu0, hu1, hu2⟩ := abs_eq_of_faceNormal hu
  let s0 : ℝ := if 0 ≤ u 0 then 1 else -1
  let s1 : ℝ := if 0 ≤ u 1 then 1 else -1
  let s2 : ℝ := if 0 ≤ u 2 then 1 else -1
  have hs0 : s0 = 1 ∨ s0 = -1 := by dsimp [s0]; split_ifs <;> simp
  have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; split_ifs <;> simp
  have hs2 : s2 = 1 ∨ s2 = -1 := by dsimp [s2]; split_ifs <;> simp
  have hs0_pow : s0 ^ 2 = 1 := by rcases hs0 with h | h <;> rw [h] <;> norm_num
  have hs1_pow : s1 ^ 2 = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
  have hs2_pow : s2 ^ 2 = 1 := by rcases hs2 with h | h <;> rw [h] <;> norm_num
  have hueq : u = e3 (s0 / Real.sqrt 3) (s1 / Real.sqrt 3) (s2 / Real.sqrt 3) := by
    apply e3_ext
    · dsimp [s0]; split_ifs with h
      · rw [← hu0, abs_of_nonneg h]
      · rw [neg_div, ← hu0, abs_of_neg (not_le.mp h), neg_neg]
    · dsimp [s1]; split_ifs with h
      · rw [← hu1, abs_of_nonneg h]
      · rw [neg_div, ← hu1, abs_of_neg (not_le.mp h), neg_neg]
    · dsimp [s2]; split_ifs with h
      · rw [← hu2, abs_of_nonneg h]
      · rw [neg_div, ← hu2, abs_of_neg (not_le.mp h), neg_neg]
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  have hprod : s0 * s1 * s2 = 1 ∨ s0 * s1 * s2 = -1 := by
    rcases hs0 with h0 | h0 <;> rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;>
      rw [h0, h1, h2] <;> norm_num
  rcases hprod with hp | hp
  · let c := e3 (5 / 3 * s0) (5 / 3 * s1) (5 / 3 * s2)
    let V : Finset E3 := {e3 (3 * s0) s1 s2, e3 s0 (3 * s1) s2, e3 s0 s1 (3 * s2)}
    have hfaceV : face P0 u = convexHull ℝ (V : Set E3) := by
      rw [hueq, face_eq_convexHull, tri_face_filter hs0 hs1 hs2 hp]
    refine ⟨c, ?_, ?_⟩
    · rw [hfaceV, image_convexHull_affine (rotAbout_affine c u (2 * Real.pi / 3))]
      congr 1
      obtain ⟨h1, h2, h3⟩ := tri_rot_vertices s0 s1 s2 hs0 hs1 hs2 hp
      rw [← hueq] at h1 h2 h3
      ext x
      simp only [Set.mem_image, Finset.mem_coe, V, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, rfl | rfl | rfl, rfl⟩
        · right; left; exact h1
        · right; right; exact h2
        · left; exact h3
      · rintro (rfl | rfl | rfl)
        · exact ⟨e3 s0 s1 (3 * s2), Or.inr (Or.inr rfl), h3⟩
        · exact ⟨e3 (3 * s0) s1 s2, Or.inl rfl, h1⟩
        · exact ⟨e3 s0 (3 * s1) s2, Or.inr (Or.inl rfl), h2⟩
    · have hrefl_V : ∀ v ∈ V, ⟪v - c, u⟫ = 0 := by
        intro v hv
        rw [hueq]
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl <;>
        · simp only [e3_inner, PiLp.sub_apply, c, e3_zero, e3_one, e3_two]
          field_simp [hsq3]
          ring_nf
          simp only [hs0_pow, hs1_pow, hs2_pow]
          ring
      have hrefl_face : ∀ x ∈ face P0 u, reflPlane c u x = x := by
        intro x hx
        rw [hfaceV, Finset.convexHull_eq] at hx
        obtain ⟨w, _, hw1, hwx⟩ := hx
        apply reflPlane_eq_self_of_orth
        rw [← hwx, finset_centerMass_id hw1]
        have hdiff : ∑ t ∈ V, w t • t - c = ∑ t ∈ V, w t • (t - c) := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
        rw [hdiff, sum_inner]
        exact Finset.sum_eq_zero fun t ht => by
          rw [real_inner_smul_left, hrefl_V t ht, mul_zero]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hrefl_face y hy]
      · intro hx
        exact ⟨x, hx, hrefl_face x hx⟩
  · let c := e3 s0 s1 s2
    let V : Finset E3 :=
      {e3 (3 * s0) s1 (-s2), e3 s0 (3 * s1) (-s2), e3 (-s0) (3 * s1) s2,
       e3 (-s0) s1 (3 * s2), e3 s0 (-s1) (3 * s2), e3 (3 * s0) (-s1) s2}
    have hfaceV : face P0 u = convexHull ℝ (V : Set E3) := by
      rw [hueq, face_eq_convexHull, hex_face_filter hs0 hs1 hs2 hp]
    refine ⟨c, ?_, ?_⟩
    · rw [hfaceV, image_convexHull_affine (rotAbout_affine c u (2 * Real.pi / 3))]
      congr 1
      obtain ⟨h1, h5, h3, h2, h6, h4⟩ := hex_rot_vertices s0 s1 s2 hs0 hs1 hs2 hp
      rw [← hueq] at h1 h5 h3 h2 h6 h4
      ext x
      simp only [Set.mem_image, Finset.mem_coe, V, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨y, rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩
        · right; right; right; right; left; exact h1
        · right; right; right; right; right; exact h2
        · left; exact h3
        · right; left; exact h4
        · right; right; left; exact h5
        · right; right; right; left; exact h6
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨_, Or.inr (Or.inr (Or.inl rfl)), h3⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inl rfl))), h4⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h5⟩
        · exact ⟨_, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), h6⟩
        · exact ⟨_, Or.inl rfl, h1⟩
        · exact ⟨_, Or.inr (Or.inl rfl), h2⟩
    · have hrefl_V : ∀ v ∈ V, ⟪v - c, u⟫ = 0 := by
        intro v hv
        rw [hueq]
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp only [e3_inner, PiLp.sub_apply, c, e3_zero, e3_one, e3_two]
          field_simp [hsq3]
          ring_nf
          simp only [hs0_pow, hs1_pow, hs2_pow]
          ring
      have hrefl_face : ∀ x ∈ face P0 u, reflPlane c u x = x := by
        intro x hx
        rw [hfaceV, Finset.convexHull_eq] at hx
        obtain ⟨w, _, hw1, hwx⟩ := hx
        apply reflPlane_eq_self_of_orth
        rw [← hwx, finset_centerMass_id hw1]
        have hdiff : ∑ t ∈ V, w t • t - c = ∑ t ∈ V, w t • (t - c) := by
          simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul]
        rw [hdiff, sum_inner]
        exact Finset.sum_eq_zero fun t ht => by
          rw [real_inner_smul_left, hrefl_V t ht, mul_zero]
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        rwa [hrefl_face y hy]
      · intro hx
        exact ⟨x, hx, hrefl_face x hx⟩

private lemma twist_P0_eq (cen : Set E3 → E3) (hcen : IsCentreRule cen) :
    twist cen (2 * Real.pi / 3) P0 = P0 := by
  have hpiece : ∀ u : E3, IsFaceNormal P0 u →
      rotAbout (cen (face P0 u)) u (2 * Real.pi / 3) '' face P0 u = face P0 u := by
    intro u hu
    obtain ⟨c, hrot, hrefl⟩ := face_rot_and_refl hu
    have hc := cen_eq_from_symms hu hrot hrefl cen hcen
    rwa [hc]
  apply Set.eq_of_subset_of_subset
  · rw [twist]
    refine convexHull_min ?_ (convex_convexHull ℝ (S0 : Set E3))
    rintro x hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨u, hx⟩ := hx
    rw [Set.mem_iUnion] at hx
    obtain ⟨hu, hx⟩ := hx
    rw [hpiece u hu] at hx
    exact hx.1
  · rw [P0]
    refine convexHull_mono ?_
    intro s hs
    have hsS : s ∈ S0 := hs
    let s0 : ℝ := if 0 ≤ s 0 then 1 else -1
    let s1 : ℝ := if 0 ≤ s 1 then 1 else -1
    let s2 : ℝ := if 0 ≤ s 2 then 1 else -1
    have hs0 : s0 = 1 ∨ s0 = -1 := by dsimp [s0]; split_ifs <;> simp
    have hs1 : s1 = 1 ∨ s1 = -1 := by dsimp [s1]; split_ifs <;> simp
    have hs2 : s2 = 1 ∨ s2 = -1 := by dsimp [s2]; split_ifs <;> simp
    have hprod_sgn : s0 * s1 * s2 = 1 := by
      rcases S0_mem_or_cases hsS with h | h | h | h | h | h | h | h | h | h | h | h <;>
      · have h0 := congrArg (fun z => z 0) h
        have h1 := congrArg (fun z => z 1) h
        have h2 := congrArg (fun z => z 2) h
        simp only [e3_zero, e3_one, e3_two] at h0 h1 h2
        simp only [s0, s1, s2, h0, h1, h2]
        norm_num
    let u := e3 (s0 / Real.sqrt 3) (s1 / Real.sqrt 3) (s2 / Real.sqrt 3)
    have hu_norm : ‖u‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), e3_norm_sq]
      simp only [u, e3_zero, e3_one, e3_two, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hs02 : s0 ^ 2 = 1 := by rcases hs0 with h | h <;> rw [h] <;> norm_num
      have hs12 : s1 ^ 2 = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
      have hs22 : s2 ^ 2 = 1 := by rcases hs2 with h | h <;> rw [h] <;> norm_num
      rw [hs02, hs12, hs22]
      norm_num
    have hu_face : face P0 u =
        convexHull ℝ ({e3 (3 * s0) s1 s2, e3 s0 (3 * s1) s2, e3 s0 s1 (3 * s2)} : Set E3) := by
      rw [face_eq_convexHull, tri_face_filter hs0 hs1 hs2 hprod_sgn]
      simp only [Finset.coe_insert, Finset.coe_singleton]
    have hu_fn : IsFaceNormal P0 u := by
      refine ⟨hu_norm, fun hcol => ?_⟩
      rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
      obtain ⟨p0, v, hv⟩ := hcol
      have hm : ∀ x ∈ ({e3 (3 * s0) s1 s2, e3 s0 (3 * s1) s2, e3 s0 s1 (3 * s2)} : Set E3),
          x ∈ face P0 u := fun x hx => hu_face ▸ subset_convexHull ℝ _ hx
      obtain ⟨r0, hr0⟩ := hv (e3 (3 * s0) s1 s2) (hm _ (by simp))
      obtain ⟨r1, hr1⟩ := hv (e3 s0 (3 * s1) s2) (hm _ (by simp))
      obtain ⟨r2, hr2⟩ := hv (e3 s0 s1 (3 * s2)) (hm _ (by simp))
      have h10 : e3 s0 (3 * s1) s2 - e3 (3 * s0) s1 s2 = (r1 - r0) • v := by
        rw [hr1, hr0]; simp [vadd_eq_add, sub_smul]
      have h20 : e3 s0 s1 (3 * s2) - e3 (3 * s0) s1 s2 = (r2 - r0) • v := by
        rw [hr2, hr0]; simp [vadd_eq_add, sub_smul]
      have h10_2 := congrArg (fun x => x 2) h10
      have h10_0 := congrArg (fun x => x 0) h10
      have h20_2 := congrArg (fun x => x 2) h20
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e3_zero, e3_two] at h10_2 h10_0 h20_2
      rcases mul_eq_zero.mp (by linarith : (r1 - r0) * v 2 = 0) with hr | hv2
      · rw [hr, zero_mul] at h10_0
        rcases hs0 with h | h <;> rw [h] at h10_0 <;> norm_num at h10_0
      · rw [hv2, mul_zero] at h20_2
        rcases hs2 with h | h <;> rw [h] at h20_2 <;> norm_num at h20_2
    have hs_in_face : s ∈ face P0 u := by
      rw [hu_face]
      refine subset_convexHull ℝ _ ?_
      rcases S0_mem_or_cases hsS with h | h | h | h | h | h | h | h | h | h | h | h <;>
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, s0, s1, s2, h, e3_zero, e3_one, e3_two]
        first
          | { left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;> norm_num }
          | { right; left; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;> norm_num }
          | { right; right; apply e3_ext <;> simp only [e3_zero, e3_one, e3_two] <;> norm_num }
    rw [Set.mem_iUnion]
    refine ⟨u, ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨hu_fn, ?_⟩
    change s ∈ rotAbout (cen (face P0 u)) u (2 * Real.pi / 3) '' face P0 u
    rw [hpiece u hu_fn]
    exact hs_in_face

theorem proof_main :
    ∃ P₀ : Set E3, IsConvexPolyhedron P₀ ∧ ¬ IsDeltahedron P₀ ∧
      ∀ cen : Set E3 → E3, IsCentreRule cen →
        ∃ k : ℕ, 1 ≤ k ∧ IsSimilar P₀ ((twist cen (2 * Real.pi / 3))^[k] P₀) := by
  refine ⟨P0, P0_isConvexPolyhedron, P0_not_deltahedron, fun cen hcen => ?_⟩
  refine ⟨1, le_rfl, 1, one_pos, AffineIsometryEquiv.refl ℝ E3, ?_, ?_⟩
  · change LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3) = 1
    simp
  · simp [twist_P0_eq cen hcen]

end RotationInvariance

end OMA.P_mo_336522

theorem OMA.solution : type_of% @OMA.S_mo_336522.main := @OMA.P_mo_336522.proof_main

