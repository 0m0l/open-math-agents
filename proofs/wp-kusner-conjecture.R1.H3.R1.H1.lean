import OMAReductions.R_wp_kusner_conjecture_R1_H3_R1
import Mathlib

/-!
# Kusner's Conjecture in `ℓ₁^5`: Equilateral Sets Have Size at Most `10`

Proves `OMA.R_wp_kusner_conjecture_R1_H3_R1.H1`: every finite equilateral subset of `(ℝ^5, l1dist)` has
cardinality at most `10`.

Proof architecture (ported from D. Gallinger, *Kusner's Conjecture in ℓ₁⁵ and ℓ₁⁶*,
Zenodo record 22984024, github.com/kusner-l1/kusnerl1-lean, Apache-2.0 license):
1. Metric normalization (`Metric`) reducing a finite equilateral set of size `2n + 1` to a
   unit-equilateral family in `PiLp 1 (fun _ : Fin n => ℝ)`.
2. Geometric terminal clipping (`Clipping`) producing a star metric `Star y r` with controlled
   coordinate spans and radii `r i ∈ [1/2, 1]`.
3. Reciprocal weighted energy (`Energy`, `Cuts`, `Accounting`) converting the star inequality
   into a total cut-energy lower bound `2n ≤ ∑ j, cutEnergy j`.
4. Dirichlet test-function estimates (`CoordinateTest`, `Dirichlet`, `TestFunctions`,
   `EndpointTest`, `SpanTest`) upper-bounding each coordinate's cut energy in terms of its span
   and endpoint masses.
5. Residual accounting and averaging (`CoordinateBounds`, `ResidualAccounting`, `Averaging`,
   `ScalarReduction`) producing a point `(M, w)` in the two-parameter scalar region, which is
   ruled out for `2 ≤ n ≤ 6` (`Scalar`).
-/

namespace OMA.P_wp_kusner_conjecture_R1_H3_R1_H1

-- ===== Metric =====
section Module_Metric
-- The ambient space has the `PiLp 1` metric, not the sup metric on functions.
namespace KusnerL1
open scoped BigOperators

abbrev L1 (n : ℕ) := PiLp 1 (fun _ : Fin n => ℝ)

theorem l1_dist {n : ℕ} (x y : L1 n) : dist x y = ∑ j, |x j - y j| := by
  simp only [PiLp.dist_eq_of_L1, Real.dist_eq]

def Equilateral {n : ℕ} (S : Set (L1 n)) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → dist x y = ρ

def UnitEquilateral {ι : Type*} {n : ℕ} (x : ι → L1 n) : Prop :=
  ∀ i k, i ≠ k → dist (x i) (x k) = 1

theorem unitEquilateral_injective {ι : Type*} {n : ℕ} {x : ι → L1 n}
    (hx : UnitEquilateral x) : Function.Injective x := by
  intro i k hik
  by_contra h
  have H := hx i k h
  rw [hik, dist_self] at H
  norm_num at H

noncomputable def signedBasis {n : ℕ} (p : Fin n × Bool) : L1 n :=
  PiLp.single 1 p.1 (if p.2 then (1 / 2 : ℝ) else -(1 / 2 : ℝ))

theorem signedBasis_unit {n : ℕ} : UnitEquilateral (@signedBasis n) := by
  intro ⟨i, s⟩ ⟨k, t⟩ hik
  by_cases h : i = k
  · subst k
    have hst : s ≠ t := by intro h; exact hik (by simp [h])
    cases s <;> cases t <;> norm_num [signedBasis, PiLp.dist_single_same, Real.dist_eq] at *
  · rw [l1_dist]
    have H : ∀ j : Fin n,
        |signedBasis (i, s) j - signedBasis (k, t) j| =
          (if j = i then (1 / 2 : ℝ) else 0) + (if j = k then (1 / 2 : ℝ) else 0) := by
      intro j
      by_cases hji : j = i
      · subst j
        cases s <;> cases t <;> simp [signedBasis, h]
      · by_cases hjk : j = k
        · subst j
          cases s <;> cases t <;> simp [signedBasis, hji]
        · simp [signedBasis, hji, hjk]
    simp_rw [H, Finset.sum_add_distrib]
    norm_num

/-- The lower bound construction in the Introduction and the main theorem's proof. -/
theorem exists_equilateral_card (n : ℕ) :
    ∃ S : Finset (L1 n), S.card = 2 * n ∧ Equilateral (S : Set (L1 n)) := by
  classical
  let S := Finset.univ.image (@signedBasis n)
  refine ⟨S, ?_, 1, by norm_num, ?_⟩
  · rw [Finset.card_image_of_injective _ (unitEquilateral_injective signedBasis_unit)]
    simp [mul_comm]
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact signedBasis_unit i k (by intro h; exact hxy (congrArg signedBasis h))

/-- Rescaling a positive common distance introduces no restriction on the family. -/
theorem normalize_family {ι : Type*} {n : ℕ} {x : ι → L1 n} {ρ : ℝ}
    (hρ : 0 < ρ) (hx : ∀ i k, i ≠ k → dist (x i) (x k) = ρ) :
    UnitEquilateral (fun i => ρ⁻¹ • x i) := by
  intro i k hik
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hρ), hx i k hik,
    inv_mul_cancel₀ hρ.ne']

end KusnerL1
end Module_Metric

-- ===== Clipping =====
section Module_Clipping
-- Simultaneous terminal clipping, as in Definition `def:clipping`.
namespace KusnerL1
open scoped BigOperators

noncomputable def clamp (l u t : ℝ) : ℝ := min u (max l t)

theorem clamp_mem {l u t : ℝ} (hlu : l ≤ u) : l ≤ clamp l u t ∧ clamp l u t ≤ u := by
  exact ⟨le_min hlu (le_max_left _ _), min_le_left _ _⟩

theorem clamp_eq {l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) : clamp l u t = t := by
  simp [clamp, max_eq_right hl, min_eq_right hu]

theorem clamp_low {l u t : ℝ} (hlu : l ≤ u) (ht : t ≤ l) : clamp l u t = l := by
  simp [clamp, max_eq_left ht, min_eq_right hlu]

theorem clamp_high {l u t : ℝ} (hlu : l ≤ u) (ht : u ≤ t) : clamp l u t = u := by
  simp [clamp, max_eq_right (hlu.trans ht), min_eq_left ht]

/-- A pair loses exactly the displacements of its two ends, provided the pair
cannot lie together strictly outside either terminal threshold. -/
theorem clamp_distance {l u s t : ℝ} (hlu : l ≤ u)
    (hl : l ≤ max s t) (hu : min s t ≤ u) :
    |clamp l u s - clamp l u t| = |s - t| - |s - clamp l u s| - |t - clamp l u t| := by
  unfold clamp
  grind [abs_eq_max_neg]

section Ordered
variable {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ)

noncomputable def order : Equiv.Perm (Fin m) := Tuple.sort v
noncomputable def low : ℝ := v (order v ⟨1, by omega⟩)
noncomputable def high : ℝ := v (order v ⟨m - 2, by omega⟩)
noncomputable def clipped (i : Fin m) : ℝ := clamp (low hm v) (high hm v) (v i)

theorem low_le_high : low hm v ≤ high hm v := by
  apply Tuple.monotone_sort v
  change 1 ≤ m - 2
  omega

theorem clipped_mem (i : Fin m) : low hm v ≤ clipped hm v i ∧ clipped hm v i ≤ high hm v :=
  clamp_mem (low_le_high hm v)

theorem low_le_of_rank {i : Fin m} (hi : 1 ≤ ((order v).symm i).val) : low hm v ≤ v i := by
  have H := Tuple.monotone_sort v (show (⟨1, by omega⟩ : Fin m) ≤ (order v).symm i from hi)
  simpa [low, order] using H

theorem le_high_of_rank {i : Fin m} (hi : ((order v).symm i).val ≤ m - 2) : v i ≤ high hm v := by
  have H := Tuple.monotone_sort v (show (order v).symm i ≤ (⟨m - 2, by omega⟩ : Fin m) from hi)
  simpa [high, order] using H

theorem clipped_eq_of_not_terminal {i : Fin m}
    (hi0 : i ≠ order v ⟨0, by omega⟩) (hil : i ≠ order v ⟨m - 1, by omega⟩) :
    clipped hm v i = v i := by
  have hr0 : ((order v).symm i).val ≠ 0 := by
    intro H
    apply hi0
    apply (order v).symm.injective
    simpa using (Fin.ext H)
  have hrl : ((order v).symm i).val ≠ m - 1 := by
    intro H
    apply hil
    apply (order v).symm.injective
    simpa using (Fin.ext H)
  exact clamp_eq (low_le_of_rank hm v (by omega)) (le_high_of_rank hm v (by omega))

theorem clipped_distance {i k : Fin m} (hik : i ≠ k) :
    |clipped hm v i - clipped hm v k| = |v i - v k| -
      |v i - clipped hm v i| - |v k - clipped hm v k| := by
  apply clamp_distance (low_le_high hm v)
  · by_cases hi : 1 ≤ ((order v).symm i).val
    · exact (low_le_of_rank hm v hi).trans (le_max_left _ _)
    · have hk : 1 ≤ ((order v).symm k).val := by
        by_contra H
        apply hik
        apply (order v).symm.injective
        apply Fin.ext
        omega
      exact (low_le_of_rank hm v hk).trans (le_max_right _ _)
  · by_cases hi : ((order v).symm i).val ≤ m - 2
    · exact (min_le_left _ _).trans (le_high_of_rank hm v hi)
    · have hk : ((order v).symm k).val ≤ m - 2 := by
        by_contra H
        apply hik
        apply (order v).symm.injective
        apply Fin.ext
        have := ((order v).symm i).isLt
        have := ((order v).symm k).isLt
        omega
      exact (min_le_right _ _).trans (le_high_of_rank hm v hk)

theorem clipped_low_twice : ∃ i k : Fin m, i ≠ k ∧
    clipped hm v i = low hm v ∧ clipped hm v k = low hm v := by
  refine ⟨order v ⟨0, by omega⟩, order v ⟨1, by omega⟩, ?_, ?_, ?_⟩
  · exact (order v).injective.ne (by intro H; have := congrArg Fin.val H; norm_num at this)
  · apply clamp_low (low_le_high hm v)
    exact Tuple.monotone_sort v (by change (0 : ℕ) ≤ 1; omega)
  · exact clamp_low (low_le_high hm v) le_rfl

theorem clipped_high_twice : ∃ i k : Fin m, i ≠ k ∧
    clipped hm v i = high hm v ∧ clipped hm v k = high hm v := by
  refine ⟨order v ⟨m - 2, by omega⟩, order v ⟨m - 1, by omega⟩, ?_, ?_, ?_⟩
  · apply (order v).injective.ne
    intro H
    have := congrArg Fin.val H
    dsimp at this
    omega
  · exact clamp_high (low_le_high hm v) le_rfl
  · apply clamp_high (low_le_high hm v)
    exact Tuple.monotone_sort v (by change m - 2 ≤ m - 1; omega)

theorem original_min_stays {i : Fin m} (hi : ∀ k, v i ≤ v k) :
    clipped hm v i = low hm v := clamp_low (low_le_high hm v) (hi _)

theorem original_max_stays {i : Fin m} (hi : ∀ k, v k ≤ v i) :
    clipped hm v i = high hm v := clamp_high (low_le_high hm v) (hi _)
end Ordered

section Family
variable {m n : ℕ} (hm : 3 ≤ m) (x : Fin m → L1 n)

noncomputable def terminalClipping (i : Fin m) : L1 n :=
  WithLp.toLp 1 (fun j => clipped hm (fun k => x k j) i)
noncomputable def displacement (i : Fin m) : ℝ :=
  ∑ j, |x i j - terminalClipping hm x i j|
noncomputable def radius (i : Fin m) : ℝ := 1 / 2 - displacement hm x i

@[simp] theorem terminalClipping_apply (i : Fin m) (j : Fin n) :
    terminalClipping hm x i j = clipped hm (fun k => x k j) i := rfl

theorem clipping_star (hx : UnitEquilateral x) {i k : Fin m} (hik : i ≠ k) :
    dist (terminalClipping hm x i) (terminalClipping hm x k) = radius hm x i + radius hm x k := by
  have H := hx i k hik
  rw [l1_dist] at H ⊢
  simp_rw [terminalClipping_apply, clipped_distance hm _ hik,
    Finset.sum_sub_distrib]
  rw [H]
  unfold radius displacement
  simp only [terminalClipping_apply]
  ring

theorem radius_le_half (i : Fin m) : radius hm x i ≤ 1 / 2 := by
  have : 0 ≤ displacement hm x i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  unfold radius
  linarith

theorem radius_nonneg (hx : UnitEquilateral x) (i : Fin m) : 0 ≤ radius hm x i := by
  obtain ⟨a, ha, _⟩ := Fin.exists_ne_and_ne_of_two_lt i i (by omega)
  obtain ⟨b, hbi, hba⟩ := Fin.exists_ne_and_ne_of_two_lt i a (by omega)
  have H := dist_triangle (terminalClipping hm x a) (terminalClipping hm x i)
    (terminalClipping hm x b)
  rw [clipping_star hm x hx (Ne.symm hba), clipping_star hm x hx ha,
    clipping_star hm x hx (Ne.symm hbi)] at H
  linarith

/-- A coordinate triangle excess is bounded by the full triangle excess. -/
theorem coordinate_excess_le (y : Fin m → L1 n) (i a b : Fin m) (j : Fin n) :
    |y i j - y a j| + |y i j - y b j| - |y a j - y b j| ≤
      dist (y i) (y a) + dist (y i) (y b) - dist (y a) (y b) := by
  simp_rw [l1_dist]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.single_le_sum (f := fun k : Fin n =>
    |y i k - y a k| + |y i k - y b k| - |y a k - y b k|)
  · intro k _
    have H := abs_sub_le (y a k) (y i k) (y b k)
    rw [abs_sub_comm (y a k) (y i k)] at H
    linarith
  · simp

theorem coordinate_to_end_le_radius (hx : UnitEquilateral x) (i : Fin m) (j : Fin n)
    {c : ℝ} (he : ∃ a b : Fin m, a ≠ b ∧ terminalClipping hm x a j = c ∧
      terminalClipping hm x b j = c) :
    |terminalClipping hm x i j - c| ≤ radius hm x i := by
  by_cases hi : terminalClipping hm x i j = c
  · rw [hi, sub_self, abs_zero]
    exact radius_nonneg hm x hx i
  obtain ⟨a, b, hab, ha, hb⟩ := he
  have hia : i ≠ a := by intro h; subst a; exact hi ha
  have hib : i ≠ b := by intro h; subst b; exact hi hb
  have H := coordinate_excess_le (terminalClipping hm x) i a b j
  rw [clipping_star hm x hx hia, clipping_star hm x hx hib,
    clipping_star hm x hx hab, ha, hb, sub_self, abs_zero] at H
  linarith

theorem coordinate_le_radius (hx : UnitEquilateral x) (i k : Fin m) (j : Fin n) :
    |terminalClipping hm x i j - terminalClipping hm x k j| ≤ radius hm x i := by
  have Hl := coordinate_to_end_le_radius hm x hx i j (clipped_low_twice hm (fun k => x k j))
  have Hu := coordinate_to_end_le_radius hm x hx i j (clipped_high_twice hm (fun k => x k j))
  have Hi := clipped_mem hm (fun k => x k j) i
  have Hk := clipped_mem hm (fun k => x k j) k
  rw [abs_le] at Hl Hu ⊢
  change _ ≤ _ ∧ _ ≤ _ at Hi Hk
  simp only [terminalClipping_apply] at Hl Hu ⊢
  constructor <;> linarith

/-- Part (4) of Proposition `prop:clipping`. -/
theorem clipping_coordinate_bound (hx : UnitEquilateral x) (i k : Fin m) (j : Fin n) :
    |terminalClipping hm x i j - terminalClipping hm x k j| ≤
      min (radius hm x i) (radius hm x k) := by
  apply le_min (coordinate_le_radius hm x hx i k j)
  rw [abs_sub_comm]
  exact coordinate_le_radius hm x hx k i j
end Family

/-- Part (3) of Proposition `prop:clipping`: the simultaneous removal of at
most two terminal labels per coordinate leaves a label untouched. -/
theorem clipping_untouched {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) :
    ∃ p, terminalClipping (by omega) x p = x p ∧ radius (by omega) x p = 1 / 2 := by
  classical
  let ends : Fin n × Bool → Fin (2 * n + 1) := fun e =>
    order (fun k => x k e.1) (if e.2 then ⟨2 * n, by omega⟩ else ⟨0, by omega⟩)
  have H : ¬ Function.Surjective ends := by
    intro H
    have hc := Fintype.card_le_of_surjective ends H
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hc
    omega
  unfold Function.Surjective at H
  push Not at H
  obtain ⟨p, hp⟩ := H
  have heq : terminalClipping (by omega) x p = x p := by
    apply PiLp.ext
    intro j
    change clipped (by omega) (fun k => x k j) p = x p j
    apply clipped_eq_of_not_terminal
    · intro H
      apply hp (j, false)
      simpa only [ends, Bool.false_eq_true, ↓reduceIte] using H.symm
    · intro H
      apply hp (j, true)
      simpa only [ends, ↓reduceIte, Nat.add_sub_cancel] using H.symm
  refine ⟨p, heq, ?_⟩
  simp [radius, displacement, heq]

/-- Part (5) of Proposition `prop:clipping`, including strict positivity. -/
theorem clipping_radius_bounds {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (i : Fin (2 * n + 1)) :
    1 / (2 * ((n : ℝ) - 1)) ≤ radius (by omega) x i ∧ radius (by omega) x i ≤ 1 / 2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, radius_le_half (by omega) x i⟩
  obtain ⟨p, _, hp⟩ := clipping_untouched hn x
  apply (div_le_iff₀ (by linarith : 0 < 2 * ((n : ℝ) - 1))).2
  by_cases hip : i = p
  · rw [hip, hp]
    linarith
  · have Hd := clipping_star (by omega) x hx hip
    rw [hp, l1_dist] at Hd
    have Hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n)))
      (fun j _ => coordinate_le_radius (by omega) x hx i p j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at Hsum
    rw [Hd] at Hsum
    nlinarith

theorem clipping_radius_pos {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (i : Fin (2 * n + 1)) : 0 < radius (by omega) x i := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : 0 < 2 * ((n : ℝ) - 1) := by linarith
  exact (one_div_pos.mpr hd).trans_le (clipping_radius_bounds hn hx i).1

end KusnerL1
end Module_Clipping

-- ===== Energy =====
section Module_Energy
-- Pairwise forms of the energy identities in Section 3. Ordered pairs are
-- used with a factor of two; diagonal contributions vanish.
namespace KusnerL1
open scoped BigOperators
open Finset

section Star
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable (y : ι → L1 n) (r : ι → ℝ)

noncomputable def mass (i : ι) : ℝ := (r i)⁻¹
noncomputable def totalMass : ℝ := ∑ i, mass r i
noncomputable def pairEnergy (j : Fin n) : ℝ :=
  (∑ i, ∑ k, mass r i * mass r k * |y i j - y k j|) / (2 * totalMass r)

def Star : Prop := ∀ i k, i ≠ k → dist (y i) (y k) = r i + r k

omit [DecidableEq ι] in
theorem totalMass_pos [Nonempty ι] (hr : ∀ i, 0 < r i) : 0 < totalMass r := by
  apply sum_pos
  · intro i _
    exact inv_pos.mpr (hr i)
  · exact univ_nonempty

omit [Fintype ι] in
theorem weighted_distance (hr : ∀ i, 0 < r i) (hs : Star y r) (i k : ι) :
    mass r i * mass r k * dist (y i) (y k) =
      mass r i + mass r k - (if i = k then 2 * mass r i else 0) := by
  by_cases hik : i = k
  · subst k
    simp
    ring
  · rw [if_neg hik, hs i k hik]
    unfold mass
    field_simp [(hr i).ne', (hr k).ne']
    ring

/-- Pairwise form of Proposition `prop:total-energy`. -/
theorem total_pairEnergy [Nonempty ι] (hr : ∀ i, 0 < r i) (hs : Star y r) :
    ∑ j, pairEnergy y r j = Fintype.card ι - 1 := by
  have ht := totalMass_pos r hr
  have H : (∑ i, ∑ k, mass r i * mass r k * dist (y i) (y k)) =
      2 * ((Fintype.card ι : ℝ) - 1) * totalMass r := by
    simp_rw [weighted_distance y r hr hs]
    simp [sum_add_distrib, sum_sub_distrib, ← mul_sum, totalMass]
    ring
  simp only [pairEnergy, ← sum_div]
  rw [sum_comm]
  conv_lhs => arg 1; arg 2; ext i; rw [sum_comm]
  simp_rw [← mul_sum, ← l1_dist]
  rw [H]
  field_simp

/-- The signed pairwise calculation in Lemma `lem:weighted-quadratic`. -/
theorem weighted_pair_quadratic (hr : ∀ i, 0 < r i) (hs : Star y r)
    (f : ι → ℝ) (hf : ∑ i, mass r i * f i = 0) :
    (∑ i, ∑ k, mass r i * mass r k * f i * f k * dist (y i) (y k)) =
      -2 * ∑ i, mass r i * f i ^ 2 := by
  have hp (i k : ι) : mass r i * mass r k * f i * f k * dist (y i) (y k) =
      f i * (mass r k * f k) + (mass r i * f i) * f k -
        (if i = k then 2 * mass r i * f i ^ 2 else 0) := by
    have H := weighted_distance y r hr hs i k
    by_cases hik : i = k
    · subst k
      simp
      ring
    · rw [if_neg hik] at H ⊢
      calc
        _ = (mass r i * mass r k * dist (y i) (y k)) * (f i * f k) := by ring
        _ = _ := by rw [H]; ring

  simp_rw [hp, sum_sub_distrib, sum_add_distrib]
  simp only [← mul_sum, ← sum_mul, hf, mul_zero, zero_mul,
    sum_ite_eq, mem_univ, if_true, sum_const_zero]
  simp only [mul_assoc, ← mul_sum]
  ring
end Star

/-- A cut separates exactly those labels with unequal indicators. -/
noncomputable def cutDistance {ι : Type*} [DecidableEq ι] (C : Finset ι) (i k : ι) : ℝ :=
  |(if i ∈ C then (1 : ℝ) else 0) - (if k ∈ C then (1 : ℝ) else 0)|

theorem cutDistance_polynomial {ι : Type*} [DecidableEq ι] (C : Finset ι) (i k : ι) :
    cutDistance C i k = (if i ∈ C then (1 : ℝ) else 0) + (if k ∈ C then (1 : ℝ) else 0) -
      2 * (if i ∈ C then (1 : ℝ) else 0) * (if k ∈ C then (1 : ℝ) else 0) := by
  unfold cutDistance
  split_ifs <;> norm_num

/-- The total weight of the ordered pairs separated by a cut. -/
theorem cut_pair_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset ι) (v : ι → ℝ) :
    (∑ i, ∑ k, v i * v k * cutDistance C i k) =
      2 * (∑ i ∈ C, v i) * ((∑ i, v i) - ∑ i ∈ C, v i) := by
  simp_rw [cutDistance_polynomial]
  have H (i k : ι) : v i * v k *
      ((if i ∈ C then (1 : ℝ) else 0) + (if k ∈ C then (1 : ℝ) else 0) -
      2 * (if i ∈ C then (1 : ℝ) else 0) * (if k ∈ C then (1 : ℝ) else 0)) =
      (if i ∈ C then v i else 0) * v k + v i * (if k ∈ C then v k else 0) -
        2 * (if i ∈ C then v i else 0) * (if k ∈ C then v k else 0) := by
    split_ifs <;> ring
  simp_rw [H, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul]
  simp only [sum_ite_mem, univ_inter, ← mul_sum]
  ring

/-- The zero-mean specialization used in the weighted quadratic identity. -/
theorem cut_pair_sum_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Finset ι) (v : ι → ℝ) (hv : ∑ i, v i = 0) :
    (∑ i, ∑ k, v i * v k * cutDistance C i k) = -2 * (∑ i ∈ C, v i) ^ 2 := by
  rw [cut_pair_sum, hv]
  ring

end KusnerL1
end Module_Energy

-- ===== Accounting =====
section Module_Accounting
-- Accounting for reciprocal masses at original coordinate ends.
namespace KusnerL1
open scoped BigOperators
open Finset

/-- A strict first or last gap is precisely a unique original signed end.
`false` denotes the minimum and `true` the maximum. -/
noncomputable def terminalOwner {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) (s : Bool) : Option (Fin m) :=
  if s then
    if high hm v < v (order v ⟨m - 1, by omega⟩) then some (order v ⟨m - 1, by omega⟩) else none
  else
    if v (order v ⟨0, by omega⟩) < low hm v then some (order v ⟨0, by omega⟩) else none

theorem owner_of_below {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) {i : Fin m}
    (hi : v i < low hm v) : terminalOwner hm v false = some i := by
  have hr : ((order v).symm i).val = 0 := by
    by_contra H
    have := low_le_of_rank hm v (i := i) (by omega)
    linarith
  have heq : order v ⟨0, by omega⟩ = i := by
    apply (order v).symm.injective
    simp only [Equiv.symm_apply_apply]
    exact Fin.ext hr.symm
  simp [terminalOwner, heq, hi]

theorem owner_of_above {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) {i : Fin m}
    (hi : high hm v < v i) : terminalOwner hm v true = some i := by
  have hr : ((order v).symm i).val = m - 1 := by
    have hiLt := ((order v).symm i).isLt
    by_contra H
    have := le_high_of_rank hm v (i := i) (by omega)
    linarith
  have heq : order v ⟨m - 1, by omega⟩ = i := by
    apply (order v).symm.injective
    simp only [Equiv.symm_apply_apply]
    exact Fin.ext hr.symm
  simp [terminalOwner, heq, hi]

/-- The strict first gap is equivalent to a unique original minimum. -/
theorem terminalOwner_min_iff {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) (i : Fin m) :
    terminalOwner hm v false = some i ↔ ∀ k, k ≠ i → v i < v k := by
  constructor
  · intro hi k hki
    simp only [terminalOwner, Bool.false_eq_true, ↓reduceIte] at hi
    split_ifs at hi with h
    have he := Option.some.inj hi
    have hr : 1 ≤ ((order v).symm k).val := by
      by_contra H
      have hk : (order v).symm k = ⟨0, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hk' := congrArg (order v) hk
      simp only [Equiv.apply_symm_apply] at hk'
      exact hki (hk'.trans he)
    rw [← he]
    exact h.trans_le (low_le_of_rank hm v hr)
  · intro hi
    have hi0 : i = order v ⟨0, by omega⟩ := by
      by_contra H
      have H₁ := hi (order v ⟨0, by omega⟩) (Ne.symm H)
      have H₂ : v (order v ⟨0, by omega⟩) ≤ v i := by
        calc
          _ ≤ v (order v ((order v).symm i)) := Tuple.monotone_sort v (by
            change 0 ≤ ((order v).symm i).val; omega)
          _ = _ := congrArg v ((order v).apply_symm_apply i)
      linarith
    apply owner_of_below hm v
    apply hi
    rw [hi0]
    exact (order v).injective.ne (by intro H; have := congrArg Fin.val H; norm_num at this)

/-- The strict last gap is equivalent to a unique original maximum. -/
theorem terminalOwner_max_iff {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) (i : Fin m) :
    terminalOwner hm v true = some i ↔ ∀ k, k ≠ i → v k < v i := by
  constructor
  · intro hi k hki
    simp only [terminalOwner, ↓reduceIte] at hi
    split_ifs at hi with h
    have he := Option.some.inj hi
    have hr : ((order v).symm k).val ≤ m - 2 := by
      by_contra H
      have hlt := ((order v).symm k).isLt
      have hk : (order v).symm k = ⟨m - 1, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hk' := congrArg (order v) hk
      simp only [Equiv.apply_symm_apply] at hk'
      exact hki (hk'.trans he)
    rw [← he]
    exact (le_high_of_rank hm v hr).trans_lt h
  · intro hi
    have hil : i = order v ⟨m - 1, by omega⟩ := by
      by_contra H
      have H₁ := hi (order v ⟨m - 1, by omega⟩) (Ne.symm H)
      have H₂ : v i ≤ v (order v ⟨m - 1, by omega⟩) := by
        calc
          _ = v (order v ((order v).symm i)) := congrArg v ((order v).apply_symm_apply i).symm
          _ ≤ _ := Tuple.monotone_sort v (by
            change ((order v).symm i).val ≤ m - 1
            have := ((order v).symm i).isLt
            omega)
      linarith
    apply owner_of_above hm v
    apply hi
    rw [hil]
    apply (order v).injective.ne
    intro H
    have := congrArg Fin.val H
    dsimp at this
    omega

theorem moved_owns_end {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) {i : Fin m}
    (hi : clipped hm v i ≠ v i) : ∃ s, terminalOwner hm v s = some i := by
  by_cases hl : v i < low hm v
  · exact ⟨false, owner_of_below hm v hl⟩
  · have hu : high hm v < v i := by
      by_contra H
      exact hi (clamp_eq (by linarith) (by linarith))
    exact ⟨true, owner_of_above hm v hu⟩

/-- The accounting inequality for an assignment of exceptional labels to ends.
An end has at most one owner, but a label may own several ends. -/
theorem owner_accounting {ι ε : Type*} [Fintype ι] [Fintype ε] [DecidableEq ι]
    (μ : ι → ℝ) (owner : ε → Option ι) (hμ : ∀ i, 2 ≤ μ i)
    (hcover : ∀ i, 2 < μ i → ∃ e, owner e = some i) :
    (∑ i, μ i) ≤ 2 * Fintype.card ι +
      ∑ e, ((match owner e with | none => 2 | some i => μ i) - 2) := by
  classical
  let u := fun e => match owner e with | none => (2 : ℝ) | some i => μ i
  have hu (e : ε) : 0 ≤ u e - 2 := by
    dsimp [u]
    split
    · norm_num
    · exact sub_nonneg.mpr (hμ _)
  have H (i : ι) : μ i - 2 ≤ ∑ e, if owner e = some i then u e - 2 else 0 := by
    by_cases hi : μ i = 2
    · rw [hi, sub_self]
      exact sum_nonneg fun e _ => by split_ifs <;> first | exact hu e | exact le_rfl
    · obtain ⟨e, he⟩ := hcover i (lt_of_le_of_ne (hμ i) (Ne.symm hi))
      have He : u e = μ i := by simp [u, he]
      calc
        μ i - 2 = (if owner e = some i then u e - 2 else 0) := by rw [if_pos he, He]
        _ ≤ _ := Finset.single_le_sum (f := fun e => if owner e = some i then u e - 2 else 0)
          (fun e _ => by split_ifs <;> first | exact hu e | exact le_rfl) (mem_univ e)
  have Hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => H i)
  rw [sum_comm] at Hsum
  have He (e : ε) : (∑ i, if owner e = some i then u e - 2 else 0) = u e - 2 := by
    cases h : owner e with
    | none => simp [h, u]
    | some i => simp
  simp_rw [He] at Hsum
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at Hsum
  change (∑ i, μ i) ≤ 2 * (Fintype.card ι : ℝ) + (∑ e, (u e - 2))
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

theorem clipped_mass_bounds {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (i : Fin (2 * n + 1)) :
    2 ≤ mass (radius (by omega) x) i ∧
      mass (radius (by omega) x) i ≤ 2 * ((n : ℝ) - 1) := by
  have hp := clipping_radius_pos hn hx i
  have hb := clipping_radius_bounds hn hx i
  have hm : 0 < mass (radius (by omega) x) i := inv_pos.mpr hp
  have he : mass (radius (by omega) x) i * radius (by omega) x i = 1 := inv_mul_cancel₀ hp.ne'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · nlinarith
  · have hlow := (div_le_iff₀ (by linarith : 0 < 2 * ((n : ℝ) - 1))).mp hb.1
    have H := mul_le_mul_of_nonneg_left hlow hm.le
    nlinarith [mul_nonneg (sub_nonneg.mpr hb.1) hm.le]

/-- Every label of reciprocal mass greater than two owns an original end. -/
theorem heavy_label_owns_end {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (i : Fin (2 * n + 1))
    (hi : 2 < mass (radius (by omega) x) i) :
    ∃ e : Fin n × Bool, terminalOwner (by omega) (fun k => x k e.1) e.2 = some i := by
  have hp := clipping_radius_pos hn hx i
  have he : mass (radius (by omega) x) i * radius (by omega) x i = 1 := inv_mul_cancel₀ hp.ne'
  have hs : 0 < displacement (by omega) x i := by
    have : radius (by omega) x i < 1 / 2 := by nlinarith
    unfold radius at this
    linarith
  have hm : ∃ j, terminalClipping (by omega) x i j ≠ x i j := by
    by_contra H
    push Not at H
    have : displacement (by omega) x i = 0 := by simp only [displacement, H, sub_self, abs_zero, sum_const_zero]
    linarith
  obtain ⟨j, hj⟩ := hm
  obtain ⟨s, howner⟩ := moved_owns_end (by omega) (fun k => x k j) hj
  exact ⟨(j, s), howner⟩

noncomputable def assignedMass {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n)
    (e : Fin n × Bool) : ℝ :=
  match terminalOwner (by omega) (fun k => x k e.1) e.2 with
  | none => 2
  | some i => mass (radius (by omega) x) i

/-- Equation `eq:mass-accounting`, before replacing the endpoint sum by `2 n z`. -/
theorem mass_accounting {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) :
    totalMass (radius (by omega) x) ≤ (∑ e, assignedMass hn x e) + 2 := by
  have H := owner_accounting (mass (radius (by omega) x))
    (fun e : Fin n × Bool => terminalOwner (by omega) (fun k => x k e.1) e.2)
    (fun i => (clipped_mass_bounds hn hx i).1) (heavy_label_owns_end hn hx)
  unfold totalMass assignedMass
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
    Nat.cast_ofNat] at H
  convert H using 1
  ring_nf
  congr 1
  apply sum_congr rfl
  intro e _
  split <;> split <;> simp_all

end KusnerL1
end Module_Accounting

-- ===== Cuts =====
section Module_Cuts
-- Ordered coordinate gaps and their nested prefix cuts. We include one final
-- zero gap after the last ordered value; this makes the index type `Fin m`.
-- Removing that zero term gives exactly Definition `def:energies`.
namespace KusnerL1
open scoped BigOperators
open Finset

theorem partial_gap_sum (v : ℕ → ℝ) {m i : ℕ} (hi : i ≤ m) :
    (∑ k ∈ range m, (v (k + 1) - v k) * (if k < i then 1 else 0)) = v i - v 0 := by
  rw [← sum_subset (range_mono hi)]
  · calc
      _ = ∑ k ∈ range i, (v (k + 1) - v k) := by
        apply sum_congr rfl
        intro k hk
        simp [mem_range.mp hk]
      _ = _ := sum_range_sub v i
  · intro k hk hki
    simp only [mem_range, not_lt] at hki
    simp [not_lt.mpr hki]

private theorem ordered_distance (v : ℕ → ℝ) (hv : Monotone v) {m i j : ℕ}
    (hi : i ≤ m) (hj : j ≤ m) :
    |v i - v j| = ∑ k ∈ range m, (v (k + 1) - v k) *
      |(if i ≤ k then (1 : ℝ) else 0) - (if j ≤ k then (1 : ℝ) else 0)| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    simp_rw [abs_sub_comm (if i ≤ _ then (1 : ℝ) else 0)]
    exact this hj hi (by omega)
  have H (k : ℕ) : |(if i ≤ k then (1 : ℝ) else 0) - (if j ≤ k then (1 : ℝ) else 0)| =
      (if k < j then (1 : ℝ) else 0) - (if k < i then (1 : ℝ) else 0) := by
    split_ifs <;> norm_num <;> omega
  simp_rw [H, mul_sub, sum_sub_distrib, partial_gap_sum v hi, partial_gap_sum v hj]
  rw [abs_of_nonpos (sub_nonpos.mpr (hv hij))]
  ring

noncomputable def orderedValue {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (k : ℕ) : ℝ :=
  v (order v ⟨min k (m - 1), by omega⟩)

theorem orderedValue_mono {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    Monotone (orderedValue hm v) := by
  intro i j hij
  apply Tuple.monotone_sort v
  change min i (m - 1) ≤ min j (m - 1)
  exact min_le_min_right _ hij

theorem orderedValue_rank {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) :
    orderedValue hm v ((order v).symm i).val = v i := by
  unfold orderedValue
  have h : min ((order v).symm i).val (m - 1) = ((order v).symm i).val := min_eq_left (by omega)
  simp only [h, Fin.eta, Equiv.apply_symm_apply]

noncomputable def gap {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (k : Fin m) : ℝ :=
  orderedValue hm v (k.val + 1) - orderedValue hm v k.val

noncomputable def prefixCut {m : ℕ} (v : Fin m → ℝ) (k : Fin m) : Finset (Fin m) :=
  univ.filter (fun i => ((order v).symm i).val ≤ k.val)

theorem gap_nonneg {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (k : Fin m) :
    0 ≤ gap hm v k := sub_nonneg.mpr (orderedValue_mono hm v (Nat.le_succ _))

theorem last_gap_zero {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    gap hm v ⟨m - 1, by omega⟩ = 0 := by
  simp [gap, orderedValue]

theorem prefixCut_nested {m : ℕ} (v : Fin m → ℝ) {k l : Fin m} (hkl : k ≤ l) :
    prefixCut v k ⊆ prefixCut v l := by
  intro i hi
  simp only [prefixCut, mem_filter, mem_univ, true_and] at hi ⊢
  exact hi.trans hkl

/-- The coordinate nested-cut representation used in Section 3. -/
theorem coordinate_cut_representation {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (i l : Fin m) :
    |v i - v l| = ∑ k, gap hm v k * cutDistance (prefixCut v k) i l := by
  have H := ordered_distance (orderedValue hm v) (orderedValue_mono hm v)
    (m := m) (Nat.le_of_lt ((order v).symm i).isLt) (Nat.le_of_lt ((order v).symm l).isLt)
  rw [orderedValue_rank, orderedValue_rank] at H
  rw [H]
  simp only [gap, cutDistance, prefixCut, mem_filter, mem_univ, true_and]
  exact (Fin.sum_univ_eq_sum_range _ _).symm

/-- The span is the sum of the coordinate gaps. -/
theorem sum_gaps {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    ∑ k, gap hm v k = orderedValue hm v (m - 1) - orderedValue hm v 0 := by
  unfold gap
  rw [Fin.sum_univ_eq_sum_range (fun k => orderedValue hm v (k + 1) - orderedValue hm v k) m, sum_range_sub]
  simp [orderedValue]

section Identities
variable {m n : ℕ} (hm : 0 < m) (y : Fin m → L1 n) (r : Fin m → ℝ)

noncomputable def cutMass (j : Fin n) (k : Fin m) : ℝ :=
  ∑ i ∈ prefixCut (fun i => y i j) k, mass r i

noncomputable def cutEnergy (j : Fin n) : ℝ :=
  ∑ k, gap hm (fun i => y i j) k *
    (cutMass y r j k * (totalMass r - cutMass y r j k) / totalMass r)

/-- Proposition `prop:total-energy`: the cut and pairwise definitions agree. -/
theorem cutEnergy_eq_pairEnergy (hr : ∀ i, 0 < r i) (j : Fin n) :
    cutEnergy hm y r j = pairEnergy y r j := by
  have ht : 0 < totalMass r := by
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact totalMass_pos r hr
  have H : (∑ i, ∑ l, mass r i * mass r l * |y i j - y l j|) =
      ∑ k, gap hm (fun i => y i j) k *
        (2 * cutMass y r j k * (totalMass r - cutMass y r j k)) := by
    simp_rw [coordinate_cut_representation hm (fun i => y i j), mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext l; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    have H := cut_pair_sum (prefixCut (fun i => y i j) k) (mass r)
    dsimp [cutMass, totalMass]
    rw [← H, mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro l _
    ring
  unfold pairEnergy
  rw [H]
  unfold cutEnergy
  rw [sum_div]
  apply sum_congr rfl
  intro k _
  field_simp

/-- The exact total energy in the manuscript's cut definition. -/
theorem total_cutEnergy (hr : ∀ i, 0 < r i) (hs : Star y r) :
    ∑ j, cutEnergy hm y r j = m - 1 := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simp_rw [cutEnergy_eq_pairEnergy hm y r hr]
  simpa using total_pairEnergy y r hr hs

/-- Lemma `lem:weighted-quadratic`, for the actual coordinate prefix cuts. -/
theorem weighted_quadratic (hr : ∀ i, 0 < r i) (hs : Star y r)
    (f : Fin m → ℝ) (hf : ∑ i, mass r i * f i = 0) :
    (∑ j, ∑ k, gap hm (fun i => y i j) k *
      (∑ i ∈ prefixCut (fun i => y i j) k, mass r i * f i) ^ 2) =
        ∑ i, mass r i * f i ^ 2 := by
  have H := weighted_pair_quadratic y r hr hs f hf
  have He (j : Fin n) : (∑ i, ∑ l, mass r i * mass r l * f i * f l * |y i j - y l j|) =
      -2 * ∑ k, gap hm (fun i => y i j) k *
        (∑ i ∈ prefixCut (fun i => y i j) k, mass r i * f i) ^ 2 := by
    simp_rw [coordinate_cut_representation hm (fun i => y i j), mul_sum]
    rw [sum_comm]
    conv_lhs => arg 2; ext l; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro k _
    rw [sum_comm]
    have Hc := cut_pair_sum_zero (prefixCut (fun i => y i j) k) (fun i => mass r i * f i) hf
    calc
      _ = gap hm (fun i => y i j) k *
          (∑ i, ∑ l, (mass r i * f i) * (mass r l * f l) *
            cutDistance (prefixCut (fun i => y i j) k) i l) := by
        simp_rw [mul_sum]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro l _
        ring
      _ = _ := by rw [Hc]; ring
  simp_rw [l1_dist, mul_sum] at H
  rw [sum_comm] at H
  conv_lhs at H => arg 2; ext l; rw [sum_comm]
  rw [sum_comm] at H
  conv_lhs at H => arg 2; ext j; rw [sum_comm]
  simp_rw [He, ← mul_sum] at H
  linarith
/-- The nonnegative-coordinate consequence of the weighted quadratic identity. -/
theorem coordinate_quadratic_le (hr : ∀ i, 0 < r i) (hs : Star y r)
    (f : Fin m → ℝ) (hf : ∑ i, mass r i * f i = 0) (j : Fin n) :
    (∑ k, gap hm (fun i => y i j) k *
      (∑ i ∈ prefixCut (fun i => y i j) k, mass r i * f i) ^ 2) ≤
        ∑ i, mass r i * f i ^ 2 := by
  rw [← weighted_quadratic hm y r hr hs f hf]
  apply Finset.single_le_sum (f := fun j => ∑ k, gap hm (fun i => y i j) k *
    (∑ i ∈ prefixCut (fun i => y i j) k, mass r i * f i) ^ 2)
  · intro j _
    exact sum_nonneg fun k _ => mul_nonneg (gap_nonneg hm _ _) (sq_nonneg _)
  · simp
end Identities

end KusnerL1
end Module_Cuts

-- ===== CoordinateTest =====
section Module_CoordinateTest
-- The discrete part of Lemma `lem:coordinate-test`.
namespace KusnerL1
open scoped BigOperators
open Finset

noncomputable def cumulative {m : ℕ} (v μ : Fin m → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin m, if i.val < k then μ (order v i) else 0

@[simp] theorem cumulative_zero {m : ℕ} (v μ : Fin m → ℝ) : cumulative v μ 0 = 0 := by
  simp [cumulative]

theorem cumulative_end {m : ℕ} (v μ : Fin m → ℝ) : cumulative v μ m = ∑ i, μ i := by
  simp only [cumulative, Fin.is_lt, ↓reduceIte]
  exact Equiv.sum_comp (order v) μ

theorem cumulative_succ {m : ℕ} (v μ : Fin m → ℝ) (k : Fin m) :
    cumulative v μ (k.val + 1) - cumulative v μ k.val = μ (order v k) := by
  unfold cumulative
  rw [← sum_sub_distrib]
  have H (i : Fin m) : (if i.val < k.val + 1 then μ (order v i) else 0) -
      (if i.val < k.val then μ (order v i) else 0) = if i = k then μ (order v k) else 0 := by
    by_cases hik : i = k
    · subst i
      simp
    · have : i.val ≠ k.val := fun h => hik (Fin.ext h)
      split_ifs <;> simp_all <;> omega
  simp_rw [H]
  simp

theorem cumulative_bounds {m : ℕ} (v μ : Fin m → ℝ) (hμ : ∀ i, 0 ≤ μ i) (k : ℕ) :
    0 ≤ cumulative v μ k ∧ cumulative v μ k ≤ ∑ i, μ i := by
  constructor
  · apply sum_nonneg
    intro i _
    split_ifs
    · exact hμ _
    · exact le_rfl
  · calc
      cumulative v μ k ≤ ∑ i, μ (order v i) := by
        apply sum_le_sum
        intro i _
        split_ifs <;> first | exact le_rfl | exact hμ _
      _ = _ := Equiv.sum_comp (order v) μ

/-- Reindexing a sum over a coordinate prefix by its sorting permutation. -/
theorem sum_prefix {m : ℕ} (v q : Fin m → ℝ) (k : Fin m) :
    (∑ i ∈ prefixCut v k, q i) =
      ∑ i : Fin m, if i.val < k.val + 1 then q (order v i) else 0 := by
  unfold prefixCut
  rw [sum_filter]
  rw [← Equiv.sum_comp (order v) (fun i => if ((order v).symm i).val ≤ k.val then q i else 0)]
  apply sum_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply, Nat.lt_add_one_iff]

noncomputable def testSlope {m : ℕ} (v μ : Fin m → ℝ) (F : ℝ → ℝ) (i : Fin m) : ℝ :=
  (F (cumulative v μ (((order v).symm i).val + 1)) -
    F (cumulative v μ ((order v).symm i).val)) / μ i

theorem mass_testSlope {m : ℕ} (v μ : Fin m → ℝ) (F : ℝ → ℝ)
    (hμ : ∀ i, 0 < μ i) (i : Fin m) :
    μ (order v i) * testSlope v μ F (order v i) =
      F (cumulative v μ (i.val + 1)) - F (cumulative v μ i.val) := by
  simp only [testSlope, Equiv.symm_apply_apply]
  exact mul_div_cancel₀ _ (hμ _).ne'

theorem testSlope_mean_zero {m : ℕ} (v μ : Fin m → ℝ) (F : ℝ → ℝ)
    (hμ : ∀ i, 0 < μ i) (hF0 : F 0 = 0) (hFT : F (∑ i, μ i) = 0) :
    ∑ i, μ i * testSlope v μ F i = 0 := by
  rw [← Equiv.sum_comp (order v) (fun i => μ i * testSlope v μ F i)]
  simp_rw [mass_testSlope v μ F hμ]
  rw [Fin.sum_univ_eq_sum_range (fun k => F (cumulative v μ (k + 1)) - F (cumulative v μ k)) m,
    sum_range_sub (fun k => F (cumulative v μ k)), cumulative_end, cumulative_zero, hF0, hFT, sub_self]

theorem testSlope_prefix {m : ℕ} (v μ : Fin m → ℝ) (F : ℝ → ℝ)
    (hμ : ∀ i, 0 < μ i) (hF0 : F 0 = 0) (k : Fin m) :
    (∑ i ∈ prefixCut v k, μ i * testSlope v μ F i) = F (cumulative v μ (k.val + 1)) := by
  rw [sum_prefix]
  simp_rw [mass_testSlope v μ F hμ]
  have H (i : Fin m) : (if i.val < k.val + 1 then
      F (cumulative v μ (i.val + 1)) - F (cumulative v μ i.val) else 0) =
      (F (cumulative v μ (i.val + 1)) - F (cumulative v μ i.val)) *
        (if i.val < k.val + 1 then 1 else 0) := by split_ifs <;> simp
  simp_rw [H]
  rw [Fin.sum_univ_eq_sum_range (fun i => (F (cumulative v μ (i + 1)) - F (cumulative v μ i)) *
    (if i < k.val + 1 then 1 else 0)) m,
    partial_gap_sum (fun i => F (cumulative v μ i)) (by omega), cumulative_zero, hF0, sub_zero]

theorem testSlope_energy {m : ℕ} (v μ : Fin m → ℝ) (F : ℝ → ℝ)
    (hμ : ∀ i, 0 < μ i) :
    (∑ i, μ i * testSlope v μ F i ^ 2) =
      ∑ k : Fin m, (F (cumulative v μ (k.val + 1)) - F (cumulative v μ k.val)) ^ 2 /
        (cumulative v μ (k.val + 1) - cumulative v μ k.val) := by
  rw [← Equiv.sum_comp (order v) (fun i => μ i * testSlope v μ F i ^ 2)]
  apply sum_congr rfl
  intro k _
  rw [cumulative_succ]
  simp only [testSlope, Equiv.symm_apply_apply]
  field_simp [(hμ _).ne']

/-- The first inequality of Lemma `lem:coordinate-test`; no differentiability
is needed for this finite statement. -/
theorem coordinate_test_discrete {m n : ℕ} (hm : 0 < m) (y : Fin m → L1 n) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hs : Star y r) (j : Fin n) (F : ℝ → ℝ)
    (hF0 : F 0 = 0) (hFT : F (totalMass r) = 0) :
    (∑ k : Fin m, gap hm (fun i => y i j) k *
      F (cumulative (fun i => y i j) (mass r) (k.val + 1)) ^ 2) ≤
    ∑ k : Fin m, (F (cumulative (fun i => y i j) (mass r) (k.val + 1)) -
      F (cumulative (fun i => y i j) (mass r) k.val)) ^ 2 /
      (cumulative (fun i => y i j) (mass r) (k.val + 1) -
        cumulative (fun i => y i j) (mass r) k.val) := by
  have hμ : ∀ i, 0 < mass r i := fun i => inv_pos.mpr (hr i)
  have H := coordinate_quadratic_le hm y r hr hs
    (testSlope (fun i => y i j) (mass r) F)
    (testSlope_mean_zero _ _ _ hμ hF0 hFT) j
  simp_rw [testSlope_prefix _ _ _ hμ hF0] at H
  rw [testSlope_energy _ _ _ hμ] at H
  exact H

end KusnerL1
end Module_CoordinateTest

-- ===== Dirichlet =====
section Module_Dirichlet
-- The Cauchy–Schwarz step underlying the Dirichlet estimate.
namespace KusnerL1
open MeasureTheory intervalIntegral Set

/-- The squared integral is bounded by interval length times quadratic energy.
The proof integrates the square of the deviation from the interval mean. -/
theorem integral_square_bound {a b : ℝ} (hab : a < b) (D : ℝ → ℝ)
    (hD : IntervalIntegrable D volume a b)
    (hD2 : IntervalIntegrable (fun t => D t ^ 2) volume a b) :
    (∫ t in a..b, D t) ^ 2 / (b - a) ≤ ∫ t in a..b, D t ^ 2 := by
  let c : ℝ := (∫ t in a..b, D t) / (b - a)
  have H := integral_nonneg_of_forall (μ := volume) hab.le (fun t => sq_nonneg (D t - c))
  have He : (fun t => (D t - c) ^ 2) = (fun t => D t ^ 2 - (2 * c) * D t + c ^ 2) := by
    funext t
    ring
  rw [He, integral_add (hD2.sub (hD.const_mul (2 * c))) intervalIntegrable_const,
    integral_sub hD2 (hD.const_mul (2 * c)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const] at H
  simp only [smul_eq_mul] at H
  have hba : 0 < b - a := by linarith
  apply (div_le_iff₀ hba).2
  have hc : c * (b - a) = ∫ t in a..b, D t := div_mul_cancel₀ _ hba.ne'
  nlinarith [mul_nonneg hba.le H]

/-- The fundamental-theorem-of-calculus form of the one-interval test estimate.
One-sided derivatives allow junctions of piecewise differentiable functions. -/
theorem dirichlet_secant_bound {a b : ℝ} (hab : a < b) (F D : ℝ → ℝ)
    (hF : ContinuousOn F (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivWithinAt F (D t) (Ioi t) t)
    (hD : IntervalIntegrable D volume a b)
    (hD2 : IntervalIntegrable (fun t => D t ^ 2) volume a b) :
    (F b - F a) ^ 2 / (b - a) ≤ ∫ t in a..b, D t ^ 2 := by
  rw [← integral_eq_sub_of_hasDeriv_right_of_le hab.le hF hderiv hD]
  exact integral_square_bound hab D hD hD2

/-- The integral estimate in Lemma `lem:coordinate-test`, with continuity,
one-sided derivatives and integrability made explicit. The two concrete test
functions in Section 4 still require their own analytic verification. -/
theorem coordinate_test_integral {m n : ℕ} (hm : 0 < m) (y : Fin m → L1 n) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hs : Star y r) (j : Fin n) (F D : ℝ → ℝ)
    (hF0 : F 0 = 0) (hFT : F (totalMass r) = 0)
    (hF : ContinuousOn F (Icc 0 (totalMass r)))
    (hderiv : ∀ t ∈ Ioo 0 (totalMass r), HasDerivWithinAt F (D t) (Ioi t) t)
    (hD : IntervalIntegrable D volume 0 (totalMass r))
    (hD2 : IntervalIntegrable (fun t => D t ^ 2) volume 0 (totalMass r)) :
    (∑ k : Fin m, gap hm (fun i => y i j) k *
      F (cumulative (fun i => y i j) (mass r) (k.val + 1)) ^ 2) ≤
        ∫ t in 0..totalMass r, D t ^ 2 := by
  let v := fun i => y i j
  let t := cumulative v (mass r)
  have hμ : ∀ i, 0 < mass r i := fun i => inv_pos.mpr (hr i)
  have ht (k : ℕ) : 0 ≤ t k ∧ t k ≤ totalMass r := cumulative_bounds v (mass r) (fun i => (hμ i).le) k
  have hstep (k : Fin m) : t k.val < t (k.val + 1) := by
    have H := cumulative_succ v (mass r) k
    have := hμ (order v k)
    dsimp [t]
    linarith
  have hsub (k : Fin m) : uIcc (t k.val) (t (k.val + 1)) ⊆ uIcc 0 (totalMass r) := by
    rw [uIcc_of_le (hstep k).le, uIcc_of_le (le_trans (ht 0).1 (ht 0).2)]
    exact Icc_subset_Icc (ht _).1 (ht _).2
  calc
    _ ≤ ∑ k : Fin m, (F (t (k.val + 1)) - F (t k.val)) ^ 2 / (t (k.val + 1) - t k.val) :=
      coordinate_test_discrete hm y r hr hs j F hF0 hFT
    _ ≤ ∑ k : Fin m, ∫ u in t k.val..t (k.val + 1), D u ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      apply dirichlet_secant_bound (hstep k) F D
      · exact hF.mono (Icc_subset_Icc (ht _).1 (ht _).2)
      · intro u hu
        exact hderiv u ⟨lt_of_le_of_lt (ht _).1 hu.1, lt_of_lt_of_le hu.2 (ht _).2⟩
      · exact hD.mono_set (hsub k)
      · exact hD2.mono_set (hsub k)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => ∫ u in t k..t (k + 1), D u ^ 2) m,
        sum_integral_adjacent_intervals (fun k hk => hD2.mono_set (hsub ⟨k, hk⟩))]
      simp only [t, cumulative_zero, cumulative_end, totalMass]

end KusnerL1
end Module_Dirichlet

-- ===== TestFunctions =====
section Module_TestFunctions
-- Branchwise Dirichlet estimates for the manuscript's two test functions.
-- Energy primitives record the integrals of squared derivatives. Joining at a
-- junction uses the same Cauchy–Schwarz inequality on the two subintervals.
namespace KusnerL1
open Set MeasureTheory intervalIntegral
open scoped BigOperators

/-- The integral test estimate, with the integral expressed by its primitive. -/
def SecantBound (F E : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
    (F y - F x) ^ 2 / (y - x) ≤ E y - E x

theorem square_div_add (x y a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (x + y) ^ 2 / (a + b) ≤ x ^ 2 / a + y ^ 2 / b := by
  apply (div_le_iff₀ (add_pos ha hb)).2
  have H : (x ^ 2 / a + y ^ 2 / b) * (a + b) - (x + y) ^ 2 =
      (b * x - a * y) ^ 2 / (a * b) := by field_simp; ring
  have hp := div_nonneg (sq_nonneg (b * x - a * y)) (mul_pos ha hb).le
  linarith

theorem SecantBound.glue {F E : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hl : SecantBound F E a c) (hr : SecantBound F E c b) : SecantBound F E a b := by
  intro x hx y hy hxy
  by_cases hyc : y ≤ c
  · exact hl x ⟨hx.1, hxy.le.trans hyc⟩ y ⟨hy.1, hyc⟩ hxy
  by_cases hcx : c ≤ x
  · exact hr x ⟨hcx, hx.2⟩ y ⟨hcx.trans hxy.le, hy.2⟩ hxy
  have hxc : x < c := lt_of_not_ge hcx
  have hcy : c < y := lt_of_not_ge hyc
  have Hl := hl x ⟨hx.1, hxc.le⟩ c ⟨hac, le_rfl⟩ hxc
  have Hr := hr c ⟨le_rfl, hcb⟩ y ⟨hcy.le, hy.2⟩ hcy
  have H := square_div_add (F c - F x) (F y - F c) (c - x) (y - c)
    (by linarith) (by linarith)
  have hf : F c - F x + (F y - F c) = F y - F x := by ring
  have he : c - x + (y - c) = y - x := by ring
  rw [hf, he] at H
  linarith

noncomputable def join (c : ℝ) (f g : ℝ → ℝ) (t : ℝ) : ℝ := if t ≤ c then f t else g t

theorem join_left {a c : ℝ} (f g : ℝ → ℝ) : EqOn (join c f g) f (Icc a c) := by
  intro x hx
  exact if_pos hx.2

theorem join_right {c b : ℝ} (f g : ℝ → ℝ) (he : f c = g c) :
    EqOn (join c f g) g (Icc c b) := by
  intro x hx
  by_cases h : x ≤ c
  · have : x = c := le_antisymm h hx.1
    subst x
    simpa [join] using he
  · exact if_neg h

theorem SecantBound.congr {F E F' E' : ℝ → ℝ} {a b : ℝ}
    (h : SecantBound F E a b) (hf : EqOn F' F (Icc a b)) (he : EqOn E' E (Icc a b)) :
    SecantBound F' E' a b := by
  intro x hx y hy hxy
  rw [hf hx, hf hy, he hx, he hy]
  exact h x hx y hy hxy

theorem secant_join {F₁ F₂ E₁ E₂ : ℝ → ℝ} {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b)
    (hl : SecantBound F₁ E₁ a c) (hr : SecantBound F₂ E₂ c b)
    (hF : F₁ c = F₂ c) (hE : E₁ c = E₂ c) :
    SecantBound (join c F₁ F₂) (join c E₁ E₂) a b :=
  (hl.congr (join_left _ _) (join_left _ _)).glue hac hcb
    (hr.congr (join_right _ _ hF) (join_right _ _ hE))

theorem secant_of_deriv {F D E : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (D t) t)
    (hE : ∀ t ∈ Icc a b, HasDerivAt E (D t ^ 2) t)
    (hD : ContinuousOn D (Icc a b)) : SecantBound F E a b := by
  intro x hx y hy hxy
  have hsub : uIcc x y ⊆ Icc a b := by
    rw [uIcc_of_le hxy.le]
    exact Icc_subset_Icc hx.1 hy.2
  have hi : IntervalIntegrable D volume x y := (hD.mono hsub).intervalIntegrable
  have hi2 : IntervalIntegrable (fun t => D t ^ 2) volume x y := ((hD.pow 2).mono hsub).intervalIntegrable
  have H := integral_square_bound hxy D hi hi2
  rw [integral_eq_sub_of_hasDerivAt (fun t ht => hF t (hsub ht)) hi,
    integral_eq_sub_of_hasDerivAt (fun t ht => hE t (hsub ht)) hi2] at H
  exact H

theorem secant_affine (s u v a b : ℝ) :
    SecantBound (fun t => s * t + u) (fun t => s ^ 2 * t + v) a b := by
  intro x hx y hy hxy
  have hne : y - x ≠ 0 := by linarith
  apply le_of_eq
  field_simp
  ring

/-- Summing the interval estimates gives exactly the integral test argument,
with the total Dirichlet energy written as `E T - E 0`. -/
theorem coordinate_test_secant {m n : ℕ} (hm : 0 < m) (y : Fin m → L1 n) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hs : Star y r) (j : Fin n) (F E : ℝ → ℝ)
    (hF0 : F 0 = 0) (hFT : F (totalMass r) = 0)
    (hFE : SecantBound F E 0 (totalMass r)) :
    (∑ k : Fin m, gap hm (fun i => y i j) k *
      F (cumulative (fun i => y i j) (mass r) (k.val + 1)) ^ 2) ≤ E (totalMass r) - E 0 := by
  let v := fun i => y i j
  let t := cumulative v (mass r)
  have hμ : ∀ i, 0 < mass r i := fun i => inv_pos.mpr (hr i)
  have ht (k : ℕ) : t k ∈ Icc 0 (totalMass r) := cumulative_bounds v (mass r) (fun i => (hμ i).le) k
  have hstep (k : Fin m) : t k.val < t (k.val + 1) := by
    have H := cumulative_succ v (mass r) k
    have := hμ (order v k)
    dsimp [t]
    linarith
  calc
    _ ≤ ∑ k : Fin m, (F (t (k.val + 1)) - F (t k.val)) ^ 2 / (t (k.val + 1) - t k.val) :=
      coordinate_test_discrete hm y r hr hs j F hF0 hFT
    _ ≤ ∑ k : Fin m, (E (t (k.val + 1)) - E (t k.val)) := by
      exact Finset.sum_le_sum fun k _ => hFE _ (ht _) _ (ht _) (hstep k)
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k => E (t (k + 1)) - E (t k)) m,
        Finset.sum_range_sub (fun k => E (t k))]
      simp only [t, cumulative_zero, cumulative_end, totalMass]

end KusnerL1
end Module_TestFunctions

-- ===== EndpointTest =====
section Module_EndpointTest
-- The endpoint-sensitive test function of Proposition `prop:endpoint-bound`.
-- The central interval is denoted `[A,C]`, with `C = T-B` in the manuscript.
namespace KusnerL1
open Real Set

noncomputable def q (T t : ℝ) : ℝ := t * (T - t) / T

lemma q_pos {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (htT : t < T) : 0 < q T t := by
  exact div_pos (mul_pos ht (sub_pos.mpr htT)) hT

lemma hasDerivAt_q (T t : ℝ) : HasDerivAt (q T) ((T - 2 * t) / T) t := by
  have H := ((hasDerivAt_id t).mul ((hasDerivAt_const t T).sub (hasDerivAt_id t))).div_const T
  apply H.congr_deriv
  dsimp
  ring

noncomputable def sqrtQDeriv (T t : ℝ) : ℝ := ((T - 2 * t) / T) / (2 * sqrt (q T t))
noncomputable def endpointPrimitive (T t : ℝ) : ℝ := (1 / 4) * (log t - log (T - t)) - t / T

lemma hasDerivAt_sqrtQ {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (htT : t < T) :
    HasDerivAt (fun t => sqrt (q T t)) (sqrtQDeriv T t) t :=
  (hasDerivAt_q T t).sqrt (q_pos hT ht htT).ne'

lemma sqrtQDeriv_sq {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (htT : t < T) :
    sqrtQDeriv T t ^ 2 = 1 / (4 * t) + 1 / (4 * (T - t)) - 1 / T := by
  unfold sqrtQDeriv
  rw [div_pow, mul_pow, Real.sq_sqrt (q_pos hT ht htT).le]
  unfold q
  field_simp [hT.ne', ht.ne', show T - t ≠ 0 by linarith]
  ring

lemma hasDerivAt_endpointPrimitive {T t : ℝ} (hT : 0 < T) (ht : 0 < t) (htT : t < T) :
    HasDerivAt (endpointPrimitive T) (sqrtQDeriv T t ^ 2) t := by
  rw [sqrtQDeriv_sq hT ht htT]
  have H := (((Real.hasDerivAt_log ht.ne').sub
    (((hasDerivAt_const t T).sub (hasDerivAt_id t)).log (by change T - t ≠ 0; linarith))).const_mul (1 / 4)).sub
      ((hasDerivAt_id t).div_const T)
  apply H.congr_deriv
  dsimp
  field_simp [hT.ne', ht.ne', show T - t ≠ 0 by linarith]
  ring

lemma continuousOn_sqrtQDeriv {T A C : ℝ} (hT : 0 < T) (hA : 0 < A) (hC : C < T) :
    ContinuousOn (sqrtQDeriv T) (Icc A C) := by
  unfold sqrtQDeriv q
  apply ContinuousOn.div
  · fun_prop
  · fun_prop
  · intro t ht
    apply mul_ne_zero (by norm_num)
    apply Real.sqrt_ne_zero'.mpr
    exact q_pos hT (hA.trans_le ht.1) (ht.2.trans_lt hC)

/-- The central Dirichlet integral is the difference of the logarithmic primitive. -/
lemma endpoint_central_secant {T A C : ℝ} (hT : 0 < T) (hA : 0 < A) (hC : C < T) :
    SecantBound (fun t => sqrt (q T t)) (endpointPrimitive T) A C := by
  apply secant_of_deriv (D := sqrtQDeriv T)
  · intro t ht
    exact hasDerivAt_sqrtQ hT (hA.trans_le ht.1) (ht.2.trans_lt hC)
  · intro t ht
    exact hasDerivAt_endpointPrimitive hT (hA.trans_le ht.1) (ht.2.trans_lt hC)
  · exact continuousOn_sqrtQDeriv hT hA hC

/-- The prescribed endpoint test and its exact total Dirichlet energy.
The degenerate central interval `A = C` is included. -/
theorem endpoint_test {T A C : ℝ} (hT : 0 < T) (hA : 0 < A) (hAC : A ≤ C) (hC : C < T) :
    ∃ F E : ℝ → ℝ, F 0 = 0 ∧ F T = 0 ∧ SecantBound F E 0 T ∧
      (∀ t ∈ Icc A C, F t ^ 2 = q T t) ∧
      E T - E 0 = 1 + (1 / 4) * log ((T - A) * C / (A * (T - C))) := by
  let s := sqrt (q T A) / A
  let u := sqrt (q T C) / (T - C)
  let f₁ := fun t => s * t + 0
  let f₂ := fun t => sqrt (q T t)
  let f₃ := fun t => u * (T - t)
  let e₁ := fun t => s ^ 2 * t + 0
  let e₂ := fun t => e₁ A + endpointPrimitive T t - endpointPrimitive T A
  let e₃ := fun t => e₂ C + u ^ 2 * (t - C)
  have hFA : f₁ A = f₂ A := by dsimp [f₁, f₂, s]; field_simp; ring
  have hEA : e₁ A = e₂ A := by dsimp [e₂]; ring
  have hFC : f₂ C = f₃ C := by dsimp [f₂, f₃, u]; field_simp [show T - C ≠ 0 by linarith]
  have hEC : e₂ C = e₃ C := by dsimp [e₃]; ring
  have hs₁ : SecantBound f₁ e₁ 0 A := secant_affine s 0 0 0 A
  have hs₂ : SecantBound f₂ e₂ A C := by
    intro x hx y hy hxy
    have H := endpoint_central_secant hT hA hC x hx y hy hxy
    dsimp [f₂, e₂]
    linarith
  have hs₃ : SecantBound f₃ e₃ C T := by
    apply (secant_affine (-u) (u * T) (e₂ C - u ^ 2 * C) C T).congr
    · intro t ht; dsimp [f₃]; ring
    · intro t ht; dsimp [e₃]; ring
  let F := join C (join A f₁ f₂) f₃
  let E := join C (join A e₁ e₂) e₃
  have hFCC : join A f₁ f₂ C = f₃ C :=
    (join_right f₁ f₂ hFA ⟨hAC, le_rfl⟩).trans hFC
  have hECC : join A e₁ e₂ C = e₃ C :=
    (join_right e₁ e₂ hEA ⟨hAC, le_rfl⟩).trans hEC
  refine ⟨F, E, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F, join, show 0 ≤ C by linarith, hA.le, f₁]
  · simp [F, join, not_le.mpr hC, f₃]
  · exact secant_join (by linarith) hC.le (secant_join hA.le hAC hs₁ hs₂ hFA hEA) hs₃ hFCC hECC
  · intro t ht
    have heq : F t = f₂ t := by
      dsimp [F]
      rw [join, if_pos ht.2]
      exact join_right f₁ f₂ hFA ht
    rw [heq]
    exact Real.sq_sqrt (q_pos hT (hA.trans_le ht.1) (ht.2.trans_lt hC)).le
  · have hTA : 0 < T - A := by linarith
    have hTC : 0 < T - C := by linarith
    have hCp : 0 < C := hA.trans_le hAC
    have hsqA := Real.sq_sqrt (q_pos hT hA (by linarith)).le
    have hsqC := Real.sq_sqrt (q_pos hT hCp hC).le
    simp only [E, join, if_neg (not_le.mpr hC), if_pos (show 0 ≤ C by linarith), if_pos hA.le,
      e₃, e₂, e₁, add_zero, mul_zero, sub_zero]
    rw [log_div (mul_ne_zero hTA.ne' hCp.ne') (mul_ne_zero hA.ne' hTC.ne'),
      log_mul hTA.ne' hCp.ne', log_mul hA.ne' hTC.ne']
    dsimp [s, u, endpointPrimitive]
    rw [div_pow, div_pow, hsqA, hsqC]
    unfold q
    field_simp
    ring

end KusnerL1
end Module_EndpointTest

-- ===== Scalar =====
section Module_Scalar
-- Scalar quantities in Sections 5–6 of the recorded manuscript.
namespace KusnerL1
open Real

noncomputable def h (w : ℝ) : ℝ := min 2 (3 - 2 * w)
noncomputable def a (R : ℝ) : ℝ := (R - 1) / (2 * (R + 1)) * log R
noncomputable def b (R : ℝ) : ℝ := R / (R + 1) ^ 2
noncomputable def alpha (M : ℝ) : ℝ :=
  if M = 2 then 1 / 4 else log ((M + 2) / 4) / (M - 2)
noncomputable def Phi (n : ℕ) (M w : ℝ) : ℝ := (2 * n * w + 2 / M) * h w
noncomputable def G (n : ℕ) (M z : ℝ) : ℝ :=
  log ((2 * n - 1) * z / 4) - (z - 2) * alpha M

def Admissible (n : ℕ) (M w : ℝ) : Prop :=
  2 ≤ M ∧ M ≤ 2 * ((n : ℝ) - 1) ∧ 2 / M ≤ w ∧ w ≤ 1

theorem log_twenty_lt : log (20 : ℝ) < 3 := by
  apply (log_lt_iff_lt_exp (by norm_num)).2
  have H := Real.sum_le_exp_of_nonneg (x := 3) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at H
  linarith

theorem log_twenty_two_thirds_lt : log (22 / 3 : ℝ) < 2 := by
  apply (log_lt_iff_lt_exp (by norm_num)).2
  have H := Real.sum_le_exp_of_nonneg (x := 2) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at H
  linarith

theorem log_ninety_nine_tenths_lt : log (99 / 10 : ℝ) < 23 / 10 := by
  apply (log_lt_iff_lt_exp (by norm_num)).2
  have H := Real.sum_le_exp_of_nonneg (x := 23 / 10) (by norm_num) 9
  norm_num [Finset.sum_range_succ] at H
  linarith

theorem log_thirteen_eighths_gt : (10 / 21 : ℝ) < log (13 / 8 : ℝ) := by
  have H := Real.sum_range_le_log_div (x := 5 / 21) (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at H
  linarith

theorem alpha_le_quarter {M : ℝ} (hM : 2 ≤ M) : alpha M ≤ 1 / 4 := by
  rcases eq_or_lt_of_le hM with rfl | hM
  · norm_num [alpha]
  · rw [alpha, if_neg (ne_of_gt hM), div_le_iff₀ (by linarith)]
    have H := log_le_sub_one_of_pos (x := (M + 2) / 4) (by positivity)
    linarith

theorem alpha_pos {M : ℝ} (hM : 2 ≤ M) : 0 < alpha M := by
  rcases eq_or_lt_of_le hM with rfl | hM
  · norm_num [alpha]
  · rw [alpha, if_neg (ne_of_gt hM)]
    exact div_pos (log_pos (by linarith)) (by linarith)

theorem alpha_antitone {M N : ℝ} (hM : 2 ≤ M) (hMN : M ≤ N) : alpha N ≤ alpha M := by
  rcases eq_or_lt_of_le hM with rfl | hM
  · simpa [alpha] using alpha_le_quarter hMN
  have hN : 2 < N := hM.trans_le hMN
  have H := strictConcaveOn_log_Ioi.concaveOn.antitoneOn_slope_gt
    (x := (4 : ℝ)) (by norm_num)
    (a := M + 2) (b := N + 2)
    ⟨by change 0 < M + 2; linarith, by linarith⟩ ⟨by change 0 < N + 2; linarith, by linarith⟩
    (by linarith)
  simpa [alpha, ne_of_gt hM, ne_of_gt hN, slope_def_field,
    log_div (by linarith : M + 2 ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    log_div (by linarith : N + 2 ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    show M + 2 - 4 = M - 2 by ring, show N + 2 - 4 = N - 2 by ring] using H

theorem logarithmic_chord {M u : ℝ} (hu : 2 ≤ u) (huM : u ≤ M) :
    log 4 + (u - 2) * alpha M ≤ log (u + 2) := by
  rcases eq_or_lt_of_le hu with rfl | hu
  · norm_num
  have H := mul_le_mul_of_nonneg_left (alpha_antitone hu.le huM) (by linarith : 0 ≤ u - 2)
  have E : (u - 2) * alpha u = log (u + 2) - log 4 := by
    rw [alpha, if_neg (ne_of_gt hu), mul_div_cancel₀ _ (by linarith),
      log_div (by linarith) (by norm_num)]
  rw [E] at H
  linarith

/-- A finite-difference form of the derivative comparison used in Section 6. -/
theorem G_mono_z {M x y : ℝ} (hM : 2 ≤ M) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 4) : G 6 M x ≤ G 6 M y := by
  have hyp : 0 < y := hx.trans_le hxy
  have H := log_le_sub_one_of_pos (x := x / y) (div_pos hx hyp)
  rw [log_div hx.ne' hyp.ne'] at H
  have H' : log x - log y ≤ (x - y) / y := by
    simpa [sub_div, div_self hyp.ne'] using H
  have H'' : (x - y) / y ≤ (x - y) / 4 := by
    apply (div_le_div_iff₀ hyp (by norm_num)).2
    nlinarith
  have ha := alpha_le_quarter hM
  have Hmul := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hxy)
  have Ex : (11 : ℝ) * x / 4 = (11 / 4) * x := by ring
  have Ey : (11 : ℝ) * y / 4 = (11 / 4) * y := by ring
  simp only [G, Nat.cast_ofNat]
  norm_num
  rw [Ex, Ey, log_mul (by norm_num) hx.ne', log_mul (by norm_num) hyp.ne']
  linarith

theorem G_mono_M {M N z : ℝ} (hM : 2 ≤ M) (hMN : M ≤ N) (hz : 2 ≤ z) :
    G 6 M z ≤ G 6 N z := by
  unfold G
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (alpha_antitone hM hMN)
    (sub_nonneg.mpr hz)) _

theorem G_diagonal {M : ℝ} (hM : 2 ≤ M) : G 6 M M = log (11 * M / (M + 2)) := by
  have hMp : 0 < M := by linarith
  rcases eq_or_lt_of_le hM with rfl | hM
  · norm_num [G, alpha]
  have H : (M - 2) * alpha M = log ((M + 2) / 4) := by
    rw [alpha, if_neg (ne_of_gt hM), mul_div_cancel₀ _ (by linarith)]
  simp only [G, Nat.cast_ofNat]
  norm_num
  rw [H, ← log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- The square-completion bound of Proposition `prop:average-span`. -/
theorem Phi_envelope {n : ℕ} (hn : 0 < n) {M w : ℝ} (hM : 0 < M) (hw : 0 ≤ w) :
    Phi n M w ≤ (3 * n + 2 / M) ^ 2 / (4 * n) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have H : Phi n M w ≤ (2 * n * w + 2 / M) * (3 - 2 * w) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hnr
  have E : (2 * n * w + 2 / M) * (3 - 2 * w) =
      (3 * n + 2 / M) ^ 2 / (4 * n) -
        4 * n * (w - (3 * n - 2 / M) / (4 * n)) ^ 2 := by field_simp; ring
  rw [E] at H
  nlinarith [sq_nonneg (w - (3 * n - 2 / M) / (4 * n))]

theorem span_threshold {q : ℝ} (hq : q ≤ 3969 / 280) : a 20 + b 20 * q < 2 := by
  have H := log_twenty_lt
  norm_num [a, b]
  linarith

/-- Proposition `prop:scalar-exclusion`, with the actual logarithmic functions. -/
theorem scalar_exclusion_six {M w : ℝ} (H : Admissible 6 M w) :
    a 20 + b 20 * Phi 6 M w < 2 ∨ 1 + (1 / 2) * G 6 M (M * w) < 2 := by
  rcases H with ⟨hM, hMu, hwl, hwu⟩
  have hMp : 0 < M := by linarith
  have hwp : 0 < w := (div_pos (by norm_num) hMp).trans_le hwl
  have hz : 2 ≤ M * w := by nlinarith [(div_le_iff₀ hMp).mp hwl]
  have hzM : M * w ≤ M := by nlinarith
  by_cases hc1 : M ≤ 4
  · right
    have H1 := G_mono_z hM (by positivity : 0 < M * w) hzM hc1
    rw [G_diagonal hM] at H1
    have H2 : 11 * M / (M + 2) ≤ (22 / 3 : ℝ) := by
      apply (div_le_iff₀ (by linarith)).2
      linarith
    have H3 := log_le_log (by positivity : 0 < 11 * M / (M + 2)) H2
    linarith [log_twenty_two_thirds_lt]
  by_cases hc4 : 9 / 2 ≤ M
  · left
    apply span_threshold
    have Hi : 2 / M ≤ (4 / 9 : ℝ) := by
      apply (div_le_iff₀ hMp).2
      linarith
    have He := Phi_envelope (n := 6) (by norm_num) hMp hwp.le
    norm_num at He
    have Hi0 : 0 ≤ 2 / M := by positivity
    nlinarith
  by_cases hc2 : w ≤ 4 / 5
  · right
    have hz18 : M * w ≤ 18 / 5 := by nlinarith
    have H1 := G_mono_M hM (by linarith : M ≤ 9 / 2) hz
    have H2 := G_mono_z (M := 9 / 2) (by norm_num)
      (by positivity : 0 < M * w) hz18 (by norm_num : (18 / 5 : ℝ) ≤ 4)
    have E : G 6 (9 / 2) (18 / 5) = log (99 / 10) - 16 / 25 * log (13 / 8) := by
      norm_num [G, alpha]
      ring
    rw [E] at H2
    linarith [log_ninety_nine_tenths_lt, log_thirteen_eighths_gt]
  · left
    apply span_threshold
    have Hi : 2 / M ≤ (1 / 2 : ℝ) := by
      apply (div_le_iff₀ hMp).2
      linarith
    have H1 : Phi 6 M w ≤ (12 * w + 2 / M) * (3 - 2 * w) := by
      simpa only [Phi, h, Nat.cast_ofNat, show (2 : ℝ) * 6 = 12 by norm_num] using mul_le_mul_of_nonneg_left (min_le_right (2 : ℝ) (3 - 2 * w))
        (by positivity : 0 ≤ 12 * w + 2 / M)
    have H2 : (12 * w + 2 / M) * (3 - 2 * w) ≤ (12 * w + 1 / 2) * (3 - 2 * w) := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have H3 : (12 * w + 1 / 2) * (3 - 2 * w) ≤ (707 / 50 : ℝ) := by
      nlinarith [sq_nonneg (w - 4 / 5)]
    linarith

/-- The necessary inequalities as stated in Corollary `cor:scalar-obstruction`. -/
def ScalarConditions (n : ℕ) (M w : ℝ) : Prop :=
  Admissible n M w ∧ (∀ R : ℝ, 1 < R → 2 ≤ a R + b R * Phi n M w) ∧
    2 ≤ 1 + (1 / 2) * G n M (M * w)

theorem admissible_mono {n N : ℕ} (hnN : n ≤ N) {M w : ℝ}
    (H : Admissible n M w) : Admissible N M w := by
  have hcast : (n : ℝ) ≤ N := by exact_mod_cast hnN
  rcases H with ⟨h1, h2, h3, h4⟩
  exact ⟨h1, by linarith, h3, h4⟩

theorem Phi_dimension_mono {n N : ℕ} (hnN : n ≤ N) {M w : ℝ}
    (hw : 0 ≤ w) (hw1 : w ≤ 1) : Phi n M w ≤ Phi N M w := by
  have hcast : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hh : 0 ≤ h w := le_min (by norm_num) (by linarith)
  exact mul_le_mul_of_nonneg_right (by nlinarith) hh

theorem G_dimension_mono {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N) {M z : ℝ}
    (hz : 0 < z) : G n M z ≤ G N M z := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : (n : ℝ) ≤ N := by exact_mod_cast hnN
  have hp : 0 < 2 * (n : ℝ) - 1 := by linarith
  unfold G
  apply sub_le_sub_right
  apply log_le_log
  · positivity
  · nlinarith

/-- The first exact difference in Lemma `lem:dimension-monotonicity`. -/
theorem Phi_dimension_step (n : ℕ) (M w : ℝ) :
    Phi (n + 1) M w - Phi n M w = 2 * w * h w := by
  unfold Phi
  push_cast
  ring

/-- The second exact difference in Lemma `lem:dimension-monotonicity`. -/
theorem G_dimension_step {n : ℕ} (hn : 2 ≤ n) (M : ℝ) {z : ℝ} (hz : 0 < z) :
    G (n + 1) M z - G n M z = log ((2 * n + 1 : ℝ) / (2 * n - 1)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 2 * (n : ℝ) - 1 := by linarith
  have hq : 0 < 2 * (n : ℝ) + 1 := by positivity
  unfold G
  push_cast
  rw [show (2 : ℝ) * (n + 1) - 1 = 2 * n + 1 by ring]
  rw [log_div (mul_pos hq hz).ne' (by norm_num : (4 : ℝ) ≠ 0),
    log_div (mul_pos hp hz).ne' (by norm_num : (4 : ℝ) ≠ 0),
    log_mul hq.ne' hz.ne', log_mul hp.ne' hz.ne', log_div hq.ne' hp.ne']
  ring

/-- Both energy estimates strictly weaken when the dimension increases by one. -/
theorem dimension_bounds_strict {n : ℕ} (hn : 2 ≤ n) {M w R : ℝ}
    (H : Admissible n M w) (hR : 1 < R) :
    a R + b R * Phi n M w < a R + b R * Phi (n + 1) M w ∧
      1 + 1 / 2 * G n M (M * w) < 1 + 1 / 2 * G (n + 1) M (M * w) := by
  have hM : 0 < M := by linarith [H.1]
  have hw : 0 < w := (div_pos (by norm_num) hM).trans_le H.2.2.1
  have hh : 0 < h w := lt_min (by norm_num) (by linarith [H.2.2.2])
  have hb : 0 < b R := by unfold b; positivity
  have hP := Phi_dimension_step n M w
  have hPd : 0 < 2 * w * h w := by positivity
  have hG := G_dimension_step hn M (mul_pos hM hw)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hGd : 0 < log ((2 * n + 1 : ℝ) / (2 * n - 1)) := by
    apply log_pos
    exact (one_lt_div (by linarith)).mpr (by linarith)
  constructor
  · nlinarith [mul_pos hb hPd]
  · linarith

/-- Corollary `cor:downward-exclusion`, expressed as upward propagation of a
hypothetical solution to the necessary scalar inequalities. -/
theorem scalarConditions_mono {n N : ℕ} (hn : 2 ≤ n) (hnN : n ≤ N)
    {M w : ℝ} (H : ScalarConditions n M w) : ScalarConditions N M w := by
  rcases H with ⟨ha, hs, he⟩
  have hMp : 0 < M := by linarith [ha.1]
  have hwp : 0 < w := (div_pos (by norm_num) hMp).trans_le ha.2.2.1
  refine ⟨admissible_mono hnN ha, ?_, ?_⟩
  · intro R hR
    have hb : 0 ≤ b R := by unfold b; positivity
    have hp := mul_le_mul_of_nonneg_left (Phi_dimension_mono hnN (M := M) hwp.le ha.2.2.2) hb
    linarith [hs R hR]
  · have H := G_dimension_mono hn hnN (M := M) (mul_pos hMp hwp)
    linarith

theorem no_scalar_solution {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6) (M w : ℝ) :
    ¬ ScalarConditions n M w := by
  intro H
  obtain ⟨ha, hs, he⟩ := scalarConditions_mono hn hn6 H
  rcases scalar_exclusion_six ha with h | h
  · exact (not_lt_of_ge (hs 20 (by norm_num))) h
  · exact (not_lt_of_ge he) h

end KusnerL1
end Module_Scalar

-- ===== SpanTest =====
section Module_SpanTest
-- The span-sensitive test function of Proposition `prop:span-bound`.
namespace KusnerL1
open Real Set

noncomputable def spanLambda (T d : ℝ) : ℝ := T * (1 - d ^ 2) / 4
noncomputable def spanLeft (T d : ℝ) : ℝ := T * (1 - d) / 2
noncomputable def spanRight (T d : ℝ) : ℝ := T * (1 + d) / 2
noncomputable def spanPrimitive (T d t : ℝ) : ℝ :=
  (d / 4) * (log (t - spanLeft T d) - log (spanRight T d - t)) - t / T
noncomputable def spanDeriv (T d t : ℝ) : ℝ :=
  ((T - 2 * t) / T) / (2 * sqrt (q T t - spanLambda T d))

lemma span_parameters {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (hd1 : d < 1) :
    0 < spanLambda T d ∧ 2 * spanLambda T d < T - 2 * spanLambda T d ∧
      spanLeft T d < 2 * spanLambda T d ∧ T - 2 * spanLambda T d < spanRight T d := by
  have hs : 0 < 1 - d ^ 2 := by nlinarith
  have hp := mul_pos (mul_pos hT hd) (sub_pos.mpr hd1)
  have hq := mul_pos hT (sq_pos_of_pos hd)
  dsimp [spanLambda, spanLeft, spanRight]
  constructor
  · positivity
  constructor
  · nlinarith
  constructor <;> nlinarith

lemma span_factor {T d t : ℝ} (hT : 0 < T) :
    q T t - spanLambda T d = (t - spanLeft T d) * (spanRight T d - t) / T := by
  unfold q spanLambda spanLeft spanRight
  field_simp
  ring

lemma span_rad_pos {T d t : ℝ} (hT : 0 < T) (htl : spanLeft T d < t)
    (htr : t < spanRight T d) : 0 < q T t - spanLambda T d := by
  rw [span_factor hT]
  exact div_pos (mul_pos (sub_pos.mpr htl) (sub_pos.mpr htr)) hT

lemma hasDerivAt_spanSqrt {T d t : ℝ} (hT : 0 < T) (htl : spanLeft T d < t)
    (htr : t < spanRight T d) :
    HasDerivAt (fun t => sqrt (q T t - spanLambda T d)) (spanDeriv T d t) t :=
  ((hasDerivAt_q T t).sub_const (spanLambda T d)).sqrt (span_rad_pos hT htl htr).ne'

lemma spanDeriv_sq {T d t : ℝ} (hT : 0 < T) (htl : spanLeft T d < t)
    (htr : t < spanRight T d) :
    spanDeriv T d t ^ 2 = (d / 4) * (1 / (t - spanLeft T d) + 1 / (spanRight T d - t)) - 1 / T := by
  unfold spanDeriv
  rw [div_pow, mul_pow, Real.sq_sqrt (span_rad_pos hT htl htr).le, span_factor hT]
  have h₁ : t - spanLeft T d ≠ 0 := sub_ne_zero.mpr (ne_of_gt htl)
  have h₂ : spanRight T d - t ≠ 0 := sub_ne_zero.mpr (ne_of_gt htr)
  field_simp [hT.ne', h₁, h₂]
  unfold spanLeft spanRight
  ring

lemma hasDerivAt_spanPrimitive {T d t : ℝ} (hT : 0 < T) (htl : spanLeft T d < t)
    (htr : t < spanRight T d) :
    HasDerivAt (spanPrimitive T d) (spanDeriv T d t ^ 2) t := by
  rw [spanDeriv_sq hT htl htr]
  have H := ((((hasDerivAt_id t).sub_const (spanLeft T d)).log (by dsimp; linarith)).sub
    (((hasDerivAt_const t (spanRight T d)).sub (hasDerivAt_id t)).log (by dsimp; linarith))).const_mul (d / 4)
  apply (H.sub ((hasDerivAt_id t).div_const T)).congr_deriv
  dsimp
  ring

lemma span_central_secant {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (hd1 : d < 1) :
    SecantBound (fun t => sqrt (q T t - spanLambda T d)) (spanPrimitive T d)
      (2 * spanLambda T d) (T - 2 * spanLambda T d) := by
  obtain ⟨hlam, hmid, hl, hr⟩ := span_parameters hT hd hd1
  apply secant_of_deriv (D := spanDeriv T d)
  · intro t ht
    exact hasDerivAt_spanSqrt hT (hl.trans_le ht.1) (ht.2.trans_lt hr)
  · intro t ht
    exact hasDerivAt_spanPrimitive hT (hl.trans_le ht.1) (ht.2.trans_lt hr)
  · unfold spanDeriv q
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht
      exact mul_ne_zero (by norm_num) (Real.sqrt_ne_zero'.mpr
        (span_rad_pos hT (hl.trans_le ht.1) (ht.2.trans_lt hr)))

lemma span_junction_square {T d : ℝ} (hT : 0 < T) :
    q T (2 * spanLambda T d) - spanLambda T d = spanLambda T d * d ^ 2 := by
  unfold q spanLambda
  field_simp
  ring

lemma q_reflect (T t : ℝ) : q T (T - t) = q T t := by unfold q; ring

lemma span_primitive_difference {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (hd1 : d < 1) :
    spanPrimitive T d (T - 2 * spanLambda T d) - spanPrimitive T d (2 * spanLambda T d) =
      d / 2 * log ((1 + d) / (1 - d)) - d ^ 2 := by
  let K := T * d / 2
  have hK : 0 < K := by dsimp [K]; positivity
  have h₁ : 2 * spanLambda T d - spanLeft T d = K * (1 - d) := by
    dsimp [spanLambda, spanLeft, K]; ring
  have h₂ : spanRight T d - 2 * spanLambda T d = K * (1 + d) := by
    dsimp [spanLambda, spanRight, K]; ring
  have h₃ : (T - 2 * spanLambda T d) - spanLeft T d = K * (1 + d) := by
    dsimp [spanLambda, spanLeft, K]; ring
  have h₄ : spanRight T d - (T - 2 * spanLambda T d) = K * (1 - d) := by
    dsimp [spanLambda, spanRight, K]; ring
  unfold spanPrimitive
  rw [h₁, h₂, h₃, h₄, log_mul hK.ne' (by linarith : 1 - d ≠ 0),
    log_mul hK.ne' (by linarith : 1 + d ≠ 0), log_div (by linarith : 1 + d ≠ 0) (by linarith : 1 - d ≠ 0)]
  unfold spanLambda
  field_simp
  ring

lemma span_terminal_error {T d t : ℝ} (hT : 0 < T) (hlam : 0 < spanLambda T d) :
    (d / (2 * sqrt (spanLambda T d)) * t) ^ 2 + spanLambda T d - q T t =
      (t - 2 * spanLambda T d) ^ 2 / (4 * spanLambda T d) := by
  rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hlam.le]
  unfold q
  field_simp [hT.ne', hlam.ne']
  unfold spanLambda
  ring

/-- The prescribed span test and its total Dirichlet energy, parametrized by
`d = (R-1)/(R+1)` as in the proof. -/
theorem span_test {T d : ℝ} (hT : 0 < T) (hd : 0 < d) (hd1 : d < 1) :
    ∃ F E : ℝ → ℝ, F 0 = 0 ∧ F T = 0 ∧ SecantBound F E 0 T ∧
      (∀ t ∈ Icc 0 T, q T t ≤ F t ^ 2 + spanLambda T d) ∧
      E T - E 0 = d / 2 * log ((1 + d) / (1 - d)) := by
  obtain ⟨hlam, hmid, hl, hr⟩ := span_parameters hT hd hd1
  let τ := 2 * spanLambda T d
  let C := T - τ
  let s := d / (2 * sqrt (spanLambda T d))
  let f₁ := fun t => s * t + 0
  let f₂ := fun t => sqrt (q T t - spanLambda T d)
  let f₃ := fun t => s * (T - t)
  let e₁ := fun t => s ^ 2 * t + 0
  let e₂ := fun t => e₁ τ + spanPrimitive T d t - spanPrimitive T d τ
  let e₃ := fun t => e₂ C + s ^ 2 * (t - C)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hC : C < T := by dsimp [C]; linarith
  have hτC : τ ≤ C := hmid.le
  have hsqrt : sqrt (q T τ - spanLambda T d) = d * sqrt (spanLambda T d) := by
    rw [span_junction_square hT, Real.sqrt_mul hlam.le, Real.sqrt_sq_eq_abs, abs_of_pos hd, mul_comm]
  have hFA : f₁ τ = f₂ τ := by
    dsimp [f₁, f₂]
    rw [hsqrt]
    dsimp [s, τ]
    have hsq := Real.sq_sqrt hlam.le
    field_simp [Real.sqrt_ne_zero'.mpr hlam]
    nlinarith
  have hFC : f₂ C = f₃ C := by
    dsimp [f₂, f₃, C]
    rw [q_reflect, hsqrt]
    dsimp [s, τ]
    have hsq := Real.sq_sqrt hlam.le
    field_simp [Real.sqrt_ne_zero'.mpr hlam]
    nlinarith
  have hEA : e₁ τ = e₂ τ := by dsimp [e₂]; ring
  have hEC : e₂ C = e₃ C := by dsimp [e₃]; ring
  have hs₁ : SecantBound f₁ e₁ 0 τ := secant_affine s 0 0 0 τ
  have hs₂ : SecantBound f₂ e₂ τ C := by
    intro x hx y hy hxy
    have H := span_central_secant hT hd hd1 x hx y hy hxy
    dsimp [f₂, e₂]
    linarith
  have hs₃ : SecantBound f₃ e₃ C T := by
    apply (secant_affine (-s) (s * T) (e₂ C - s ^ 2 * C) C T).congr
    · intro t ht; dsimp [f₃]; ring
    · intro t ht; dsimp [e₃]; ring
  let F := join C (join τ f₁ f₂) f₃
  let E := join C (join τ e₁ e₂) e₃
  have hFCC : join τ f₁ f₂ C = f₃ C := (join_right f₁ f₂ hFA ⟨hτC, le_rfl⟩).trans hFC
  have hECC : join τ e₁ e₂ C = e₃ C := (join_right e₁ e₂ hEA ⟨hτC, le_rfl⟩).trans hEC
  refine ⟨F, E, ?_, ?_, ?_, ?_, ?_⟩
  · simp [F, join, show 0 ≤ C by linarith, hτ.le, f₁]
  · simp [F, join, not_le.mpr hC, f₃]
  · exact secant_join (by linarith) hC.le (secant_join hτ.le hτC hs₁ hs₂ hFA hEA) hs₃ hFCC hECC
  · intro t ht
    by_cases htC : t ≤ C
    · by_cases htτ : t ≤ τ
      · have He := span_terminal_error (t := t) hT hlam
        have Hp := div_nonneg (sq_nonneg (t - 2 * spanLambda T d)) (by positivity : 0 ≤ 4 * spanLambda T d)
        simp only [F, join, if_pos htC, if_pos htτ, f₁, add_zero, s]
        linarith
      · simp only [F, join, if_pos htC, if_neg htτ, f₂]
        rw [Real.sq_sqrt (span_rad_pos hT (by linarith) (by linarith)).le]
        linarith
    · have He := span_terminal_error (t := T - t) hT hlam
      have Hp := div_nonneg (sq_nonneg (T - t - 2 * spanLambda T d)) (by positivity : 0 ≤ 4 * spanLambda T d)
      rw [q_reflect] at He
      simp only [F, join, if_neg htC, f₃, s]
      linarith
  · simp only [E, join, if_neg (not_le.mpr hC), if_pos (show 0 ≤ C by linarith), if_pos hτ.le,
      e₃, e₂, e₁, add_zero, mul_zero, sub_zero]
    have HP := span_primitive_difference hT hd hd1
    change spanPrimitive T d C - spanPrimitive T d τ = _ at HP
    have Hs : 2 * s ^ 2 * τ = d ^ 2 := by
      dsimp [s, τ]
      rw [div_pow, mul_pow, Real.sq_sqrt hlam.le]
      field_simp
    dsimp [C]
    linarith

end KusnerL1
end Module_SpanTest

-- ===== CoordinateBounds =====
section Module_CoordinateBounds
-- Coordinate extrema, positive-gap support, and the endpoint energy bound.
namespace KusnerL1
open scoped BigOperators
open Finset Set Real

noncomputable def minValue {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) : ℝ := orderedValue hm v 0
noncomputable def maxValue {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) : ℝ := orderedValue hm v (m - 1)
noncomputable def minMass {m : ℕ} (hm : 0 < m) (v μ : Fin m → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => v i = minValue hm v), μ i
noncomputable def maxMass {m : ℕ} (hm : 0 < m) (v μ : Fin m → ℝ) : ℝ :=
  ∑ i ∈ univ.filter (fun i => v i = maxValue hm v), μ i

lemma minValue_le {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) : minValue hm v ≤ v i := by
  rw [← orderedValue_rank hm v i]
  exact orderedValue_mono hm v (Nat.zero_le _)

lemma le_maxValue {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (i : Fin m) : v i ≤ maxValue hm v := by
  rw [← orderedValue_rank hm v i]
  apply orderedValue_mono hm v
  have := ((order v).symm i).isLt
  omega

lemma orderedValue_le_max {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (k : ℕ) :
    orderedValue hm v k ≤ maxValue hm v := by
  unfold orderedValue maxValue
  apply Tuple.monotone_sort v
  change min k (m - 1) ≤ min (m - 1) (m - 1)
  simp

lemma minMass_pos {m : ℕ} (hm : 0 < m) (v μ : Fin m → ℝ) (hμ : ∀ i, 0 < μ i) :
    0 < minMass hm v μ := by
  unfold minMass
  apply sum_pos
  · intro i hi; exact hμ i
  · refine ⟨order v ⟨0, hm⟩, ?_⟩
    simp [minValue, orderedValue]

lemma maxMass_pos {m : ℕ} (hm : 0 < m) (v μ : Fin m → ℝ) (hμ : ∀ i, 0 < μ i) :
    0 < maxMass hm v μ := by
  unfold maxMass
  apply sum_pos
  · intro i hi; exact hμ i
  · refine ⟨order v ⟨m - 1, by omega⟩, ?_⟩
    simp [maxValue, orderedValue]

lemma endpointMass_sum_le {m : ℕ} (hm : 0 < m) (v μ : Fin m → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (hv : minValue hm v < maxValue hm v) :
    minMass hm v μ + maxMass hm v μ ≤ ∑ i, μ i := by
  unfold minMass maxMass
  rw [sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  split_ifs with h₁ h₂ <;> simp_all

lemma minimum_in_positive_cut {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (k : Fin m)
    (hk : 0 < gap hm v k) {i : Fin m} (hi : v i = minValue hm v) : i ∈ prefixCut v k := by
  simp only [prefixCut, Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra H
  have H₁ := orderedValue_mono hm v (show k.val + 1 ≤ ((order v).symm i).val by omega)
  rw [orderedValue_rank, hi] at H₁
  have H₂ := orderedValue_mono hm v (Nat.zero_le k.val)
  dsimp only [gap, minValue] at hk hi H₁
  linarith

lemma maximum_not_in_positive_cut {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) (k : Fin m)
    (hk : 0 < gap hm v k) {i : Fin m} (hi : v i = maxValue hm v) : i ∉ prefixCut v k := by
  intro H
  simp only [prefixCut, Finset.mem_filter, Finset.mem_univ, true_and] at H
  have H₁ := orderedValue_mono hm v H
  rw [orderedValue_rank, hi] at H₁
  have H₂ := orderedValue_le_max hm v (k.val + 1)
  unfold gap at hk
  linarith

lemma positive_cut_mass_bounds {m : ℕ} (hm : 0 < m) (v μ : Fin m → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (k : Fin m) (hk : 0 < gap hm v k) :
    minMass hm v μ ≤ (∑ i ∈ prefixCut v k, μ i) ∧
      (∑ i ∈ prefixCut v k, μ i) ≤ (∑ i, μ i) - maxMass hm v μ := by
  constructor
  · apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      exact minimum_in_positive_cut hm v k hk (mem_filter.mp hi).2
    · intro i hi hn; exact hμ i
  · have H : (∑ i ∈ prefixCut v k, μ i) + maxMass hm v μ ≤ ∑ i, μ i := by
      rw [show (∑ i ∈ prefixCut v k, μ i) = ∑ i, if i ∈ prefixCut v k then μ i else 0 by simp,
        maxMass, sum_filter, ← sum_add_distrib]
      apply sum_le_sum
      intro i _
      by_cases hc : i ∈ prefixCut v k
      · have he : v i ≠ maxValue hm v := fun hi => maximum_not_in_positive_cut hm v k hk hi hc
        simp [hc, he]
      · simp [hc]
        split_ifs <;> first | exact le_rfl | exact hμ i
    linarith

lemma cutMass_eq_cumulative {m n : ℕ} (y : Fin m → L1 n) (r : Fin m → ℝ) (j : Fin n) (k : Fin m) :
    cutMass y r j k = cumulative (fun i => y i j) (mass r) (k.val + 1) :=
  sum_prefix _ _ _

/-- Proposition `prop:endpoint-bound` for an arbitrary positive star metric. -/
theorem endpoint_energy_bound {m n : ℕ} (hm : 0 < m) (y : Fin m → L1 n) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hs : Star y r) (j : Fin n)
    (hv : minValue hm (fun i => y i j) < maxValue hm (fun i => y i j)) :
    cutEnergy hm y r j ≤ 1 + (1 / 4) *
      log (((totalMass r - minMass hm (fun i => y i j) (mass r)) *
        (totalMass r - maxMass hm (fun i => y i j) (mass r))) /
        (minMass hm (fun i => y i j) (mass r) * maxMass hm (fun i => y i j) (mass r))) := by
  let v := fun i => y i j
  let A := minMass hm v (mass r)
  let B := maxMass hm v (mass r)
  let T := totalMass r
  have hμ : ∀ i, 0 < mass r i := fun i => inv_pos.mpr (hr i)
  have hT : 0 < T := by
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact totalMass_pos r hr
  have hA : 0 < A := minMass_pos hm v (mass r) hμ
  have hB : 0 < B := maxMass_pos hm v (mass r) hμ
  have hAB : A + B ≤ T := endpointMass_sum_le hm v (mass r) (fun i => (hμ i).le) hv
  obtain ⟨F, E, hF0, hFT, hFE, hFq, hE⟩ := endpoint_test hT hA (by linarith : A ≤ T - B)
    (by linarith : T - B < T)
  have H := coordinate_test_secant hm y r hr hs j F E hF0 hFT hFE
  have Heq : cutEnergy hm y r j = ∑ k : Fin m, gap hm v k *
      F (cumulative v (mass r) (k.val + 1)) ^ 2 := by
    unfold cutEnergy
    apply sum_congr rfl
    intro k _
    rcases (gap_nonneg hm v k).eq_or_lt with hk | hk
    · rw [← hk]
      simp
    · have hc := positive_cut_mass_bounds hm v (mass r) (fun i => (hμ i).le) k hk
      have hc' : cutMass y r j k ∈ Icc A (T - B) := hc
      rw [← cutMass_eq_cumulative, hFq _ hc']
      rfl
  rw [← Heq, hE] at H
  simpa only [sub_sub_cancel] using H

/-- Proposition `prop:span-bound`, including constant coordinates. -/
theorem span_energy_bound {m n : ℕ} (hm : 0 < m) (y : Fin m → L1 n) (r : Fin m → ℝ)
    (hr : ∀ i, 0 < r i) (hs : Star y r) (j : Fin n) {R : ℝ} (hR : 1 < R) :
    cutEnergy hm y r j ≤ a R + b R * totalMass r *
      (maxValue hm (fun i => y i j) - minValue hm (fun i => y i j)) := by
  let d := (R - 1) / (R + 1)
  have hRp : 0 < R + 1 := by linarith
  have hd : 0 < d := div_pos (by linarith) hRp
  have hd1 : d < 1 := (div_lt_one hRp).mpr (by linarith)
  have hT : 0 < totalMass r := by
    let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact totalMass_pos r hr
  have hratio : (1 + d) / (1 - d) = R := by
    dsimp [d]
    field_simp
    ring
  have ha : d / 2 * log ((1 + d) / (1 - d)) = a R := by
    rw [hratio]; unfold d a; field_simp
  have hb : spanLambda (totalMass r) d = b R * totalMass r := by
    unfold spanLambda d b
    field_simp
    ring
  obtain ⟨F, E, hF0, hFT, hFE, hFq, hE⟩ := span_test hT hd hd1
  have H := coordinate_test_secant hm y r hr hs j F E hF0 hFT hFE
  rw [hE, ha] at H
  let v := fun i => y i j
  have Hq : cutEnergy hm y r j ≤
      (∑ k : Fin m, gap hm v k * F (cumulative v (mass r) (k.val + 1)) ^ 2) +
        spanLambda (totalMass r) d * (∑ k : Fin m, gap hm v k) := by
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hc := cumulative_bounds v (mass r) (fun i => (inv_pos.mpr (hr i)).le) (k.val + 1)
    have Hp := mul_le_mul_of_nonneg_left (hFq _ hc) (gap_nonneg hm v k)
    change gap hm v k * q (totalMass r) (cutMass y r j k) ≤ _
    rw [cutMass_eq_cumulative]
    dsimp only [v] at Hp ⊢
    nlinarith only [Hp]
  rw [sum_gaps, hb] at Hq
  change _ ≤ a R + b R * totalMass r * (orderedValue hm v (m - 1) - orderedValue hm v 0)
  linarith

end KusnerL1
end Module_CoordinateBounds

-- ===== ResidualAccounting =====
section Module_ResidualAccounting
-- Residual endpoint groups and spans in Lemma `lem:endpoint-accounting`.
namespace KusnerL1
open scoped BigOperators
open Finset

lemma clipped_minValue {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) :
    minValue (by omega) (clipped hm v) = low hm v := by
  obtain ⟨i, k, hik, hi, hk⟩ := clipped_low_twice hm v
  apply le_antisymm
  · exact hi ▸ minValue_le (by omega) (clipped hm v) i
  · exact (clipped_mem hm v _).1

lemma clipped_maxValue {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) :
    maxValue (by omega) (clipped hm v) = high hm v := by
  obtain ⟨i, k, hik, hi, hk⟩ := clipped_high_twice hm v
  apply le_antisymm
  · exact (clipped_mem hm v _).2
  · exact hi ▸ le_maxValue (by omega) (clipped hm v) i

noncomputable def residualEnd {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) (s : Bool) : ℝ :=
  if s then high hm v else low hm v

lemma residualEnd_twice {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) (s : Bool) :
    ∃ i k, i ≠ k ∧ clipped hm v i = residualEnd hm v s ∧
      clipped hm v k = residualEnd hm v s := by
  cases s
  · exact clipped_low_twice hm v
  · exact clipped_high_twice hm v

lemma owner_stays {m : ℕ} (hm : 3 ≤ m) (v : Fin m → ℝ) (s : Bool) {i : Fin m}
    (hi : terminalOwner hm v s = some i) : clipped hm v i = residualEnd hm v s := by
  cases s
  · simp only [terminalOwner, Bool.false_eq_true, ↓reduceIte] at hi
    split_ifs at hi with h
    · have he := Option.some.inj hi
      rw [← he]
      exact clamp_low (low_le_high hm v) h.le
  · simp only [terminalOwner, ↓reduceIte] at hi
    split_ifs at hi with h
    · have he := Option.some.inj hi
      rw [← he]
      exact clamp_high (low_le_high hm v) h.le

lemma two_mass_le {m : ℕ} (v μ : Fin m → ℝ) (hμ : ∀ i, 0 ≤ μ i) {c : ℝ}
    {i k : Fin m} (hik : i ≠ k) (hi : v i = c) (hk : v k = c) :
    μ i + μ k ≤ ∑ a ∈ univ.filter (fun a => v a = c), μ a := by
  classical
  have H : ∑ a ∈ ({i, k} : Finset (Fin m)), μ a ≤ ∑ a ∈ univ.filter (fun a => v a = c), μ a := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [hi, hk]
    · intro a _ _; exact hμ a
  simpa [hik] using H

noncomputable def residualMass {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n)
    (e : Fin n × Bool) : ℝ :=
  ∑ i ∈ univ.filter (fun i => clipped (by omega) (fun k => x k e.1) i =
    residualEnd (by omega) (fun k => x k e.1) e.2), mass (radius (by omega) x) i

/-- Both residual endpoint groups contain the assigned mass plus at least two. -/
theorem residualMass_lower {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (e : Fin n × Bool) : assignedMass hn x e + 2 ≤ residualMass hn x e := by
  have hμ := fun i => (clipped_mass_bounds hn hx i).1
  have hp : ∀ i, 0 ≤ mass (radius (by omega) x) i := fun i => by linarith [hμ i]
  obtain ⟨a, b, hab, ha, hb⟩ := residualEnd_twice (by omega) (fun k => x k e.1) e.2
  unfold assignedMass
  split
  · have H := two_mass_le _ _ hp hab ha hb
    change _ ≤ residualMass hn x e at H
    linarith [hμ a, hμ b]
  · rename_i i hi
    have hi' := owner_stays (by omega) (fun k => x k e.1) e.2 hi
    by_cases hia : i = a
    · subst i
      have H := two_mass_le _ _ hp hab ha hb
      change _ ≤ residualMass hn x e at H
      linarith [hμ b]
    · have H := two_mass_le _ _ hp hia hi' ha
      change _ ≤ residualMass hn x e at H
      linarith [hμ a]

lemma residualMass_min {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) (j : Fin n) :
    residualMass hn x (j, false) = minMass (by omega)
      (fun i => terminalClipping (by omega) x i j) (mass (radius (by omega) x)) := by
  simp only [residualMass, minMass, terminalClipping_apply, clipped_minValue, residualEnd, Bool.false_eq_true, ↓reduceIte]

lemma residualMass_max {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) (j : Fin n) :
    residualMass hn x (j, true) = maxMass (by omega)
      (fun i => terminalClipping (by omega) x i j) (mass (radius (by omega) x)) := by
  simp only [residualMass, maxMass, terminalClipping_apply, clipped_maxValue, residualEnd, ↓reduceIte]

noncomputable def maxWeight {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) : ℝ :=
  univ.sup' univ_nonempty (mass (radius (by omega) x))

lemma mass_le_maxWeight {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) (i : Fin (2 * n + 1)) :
    mass (radius (by omega) x) i ≤ maxWeight hn x := le_sup' _ (mem_univ i)

lemma maxWeight_attained {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) :
    ∃ i, maxWeight hn x = mass (radius (by omega) x) i := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_sup' univ_nonempty (mass (radius (by omega) x))
  exact ⟨i, hi⟩

lemma maxWeight_bounds {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n} (hx : UnitEquilateral x) :
    2 ≤ maxWeight hn x ∧ maxWeight hn x ≤ 2 * ((n : ℝ) - 1) := by
  obtain ⟨i, hi⟩ := maxWeight_attained hn x
  rw [hi]
  exact clipped_mass_bounds hn hx i

lemma assignedMass_bounds {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (e : Fin n × Bool) :
    2 ≤ assignedMass hn x e ∧ assignedMass hn x e ≤ maxWeight hn x := by
  unfold assignedMass
  split
  · exact ⟨le_rfl, (maxWeight_bounds hn hx).1⟩
  · exact ⟨(clipped_mass_bounds hn hx _).1, mass_le_maxWeight hn x _⟩

lemma clipped_totalMass_lower {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) : 2 * (2 * (n : ℝ) + 1) ≤ totalMass (radius (by omega) x) := by
  have H := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin (2 * n + 1)))) =>
    (clipped_mass_bounds hn hx i).1)
  simpa [totalMass, mul_comm] using H

lemma assignedMass_lt_half {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (e : Fin n × Bool) :
    assignedMass hn x e + 2 < totalMass (radius (by omega) x) / 2 := by
  have := clipped_totalMass_lower hn hx
  have := (assignedMass_bounds hn hx e).2
  have := (maxWeight_bounds hn hx).2
  linarith

noncomputable def residualSpan {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) (j : Fin n) : ℝ :=
  high (by omega) (fun i => x i j) - low (by omega) (fun i => x i j)

lemma residualSpan_eq {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) (j : Fin n) :
    residualSpan hn x j = maxValue (by omega) (fun i => terminalClipping (by omega) x i j) -
      minValue (by omega) (fun i => terminalClipping (by omega) x i j) := by
  simp only [terminalClipping_apply, clipped_maxValue, clipped_minValue, residualSpan]

lemma residualSpan_nonneg {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) (j : Fin n) :
    0 ≤ residualSpan hn x j := sub_nonneg.mpr (low_le_high (by omega) _)

lemma span_le_radius_of_end {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (e : Fin n × Bool) {i : Fin (2 * n + 1)}
    (hi : clipped (by omega) (fun k => x k e.1) i = residualEnd (by omega) (fun k => x k e.1) e.2) :
    residualSpan hn x e.1 ≤ radius (by omega) x i := by
  obtain ⟨a, b, hab, ha, hb⟩ := clipped_low_twice (by omega) (fun k => x k e.1)
  obtain ⟨c, d, hcd, hc, hd⟩ := clipped_high_twice (by omega) (fun k => x k e.1)
  have H₁ := coordinate_le_radius (by omega) x hx i a e.1
  have H₂ := coordinate_le_radius (by omega) x hx i c e.1
  simp only [terminalClipping_apply, hi, ha, hc] at H₁ H₂
  rcases e with ⟨j, s⟩
  cases s <;> simp only [residualEnd, Bool.false_eq_true, ↓reduceIte] at H₁ H₂
  · exact (le_abs_self _).trans (by simpa only [abs_sub_comm, residualSpan] using H₂)
  · exact (le_abs_self _).trans H₁

/-- The two individual endpoint span bounds in `eq:endpoint-span`. -/
theorem residualSpan_le_assigned {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (e : Fin n × Bool) :
    residualSpan hn x e.1 ≤ 1 / assignedMass hn x e := by
  unfold assignedMass
  split
  · obtain ⟨i, k, hik, hi, hk⟩ := residualEnd_twice (by omega) (fun k => x k e.1) e.2
    exact (span_le_radius_of_end hn hx e hi).trans (radius_le_half (by omega) x i)
  · rename_i i hi
    simpa only [mass, one_div, inv_inv] using
      span_le_radius_of_end hn hx e (owner_stays (by omega) (fun k => x k e.1) e.2 hi)

/-- The maximum-mass span bound in `eq:endpoint-span`. -/
theorem residualSpan_le_maxWeight {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (j : Fin n) : residualSpan hn x j ≤ 2 / maxWeight hn x := by
  obtain ⟨p, hp⟩ := maxWeight_attained hn x
  obtain ⟨a, b, hab, ha, hb⟩ := clipped_low_twice (by omega) (fun k => x k j)
  obtain ⟨c, d, hcd, hc, hd⟩ := clipped_high_twice (by omega) (fun k => x k j)
  have H₁ := coordinate_le_radius (by omega) x hx p a j
  have H₂ := coordinate_le_radius (by omega) x hx p c j
  simp only [terminalClipping_apply, ha, hc, abs_le] at H₁ H₂
  rw [hp, div_eq_mul_inv, mass, inv_inv]
  unfold residualSpan
  linarith

end KusnerL1
end Module_ResidualAccounting

-- ===== Averaging =====
section Module_Averaging
-- The two averaging arguments of Section 5.
namespace KusnerL1
open scoped BigOperators
open Finset Real

lemma sum_ends {n : ℕ} (f : Fin n → ℝ) : (∑ e : Fin n × Bool, f e.1) = 2 * ∑ j, f j := by
  simp [Fintype.sum_prod_type, two_mul, sum_add_distrib]

lemma span_majorant {M u L : ℝ} (hM : 0 < M) (hu : 0 < u) (huM : u ≤ M)
    (hL : L ≤ 1 / u) (hL' : L ≤ 2 / M) : M * L ≤ h (u / M) := by
  apply le_min
  · simpa only [mul_comm] using (le_div_iff₀ hM).mp hL'
  · by_cases hhalf : 2 * u ≤ M
    · have H₁ := (le_div_iff₀ hM).mp hL'
      have H₂ : 2 * (u / M) ≤ 1 := by
        have H := (div_le_one hM).mpr hhalf
        simpa only [mul_div_assoc] using H
      nlinarith
    · have H₁ := (le_div_iff₀ hu).mp hL
      have H₂ := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 2 * u - M) (sub_nonpos.mpr huM)
      have H₃ : M / u ≤ 3 - 2 * (u / M) := by
        apply (div_le_iff₀ hu).mpr
        apply (mul_le_mul_iff_left₀ hM).mp
        field_simp
        nlinarith
      exact (mul_le_mul_of_nonneg_left hL hM.le).trans (by simpa [div_eq_mul_inv] using H₃)

/-- The Jensen step for the minimum of the two affine functions defining `h`. -/
lemma h_sum_le {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    (∑ i, h (v i)) ≤ min (2 * (Fintype.card ι : ℝ))
      (3 * (Fintype.card ι : ℝ) - 2 * ∑ i, v i) := by
  apply le_min
  · have H := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => min_le_left (2 : ℝ) (3 - 2 * v i))
    simpa [h, mul_comm] using H
  · have H := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => min_le_right (2 : ℝ) (3 - 2 * v i))
    simpa [h, sum_sub_distrib, sum_mul, mul_sum, mul_comm] using H

/-- Proposition `prop:average-span`, using precisely the endpoint span and
mass-accounting inequalities. -/
theorem average_span {n : ℕ} (hn : 0 < n) (u : Fin n × Bool → ℝ) (L : Fin n → ℝ)
    {T M z : ℝ} (hT : 0 ≤ T) (hM : 0 < M) (_hz : 2 ≤ z) (hzM : z ≤ M)
    (hu : ∀ e, 0 < u e ∧ u e ≤ M) (huSum : ∑ e, u e = 2 * n * z)
    (haccount : T ≤ 2 * n * z + 2)
    (hspan : ∀ e, L e.1 ≤ 1 / u e) (hmax : ∀ j, L j ≤ 2 / M) :
    T / n * (∑ j, L j) ≤ Phi n M (z / M) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have H := sum_le_sum (fun e (_ : e ∈ (univ : Finset (Fin n × Bool))) =>
    span_majorant hM (hu e).1 (hu e).2 (hspan e) (hmax e.1))
  rw [← mul_sum, sum_ends] at H
  have Hj := h_sum_le (fun e => u e / M)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, ← sum_div, huSum] at Hj
  have H₁ := H.trans (Hj.trans (min_le_left _ _))
  have H₂ := H.trans (Hj.trans (min_le_right _ _))
  simp only [mul_div_assoc] at H₂
  have Hh : M / n * (∑ j, L j) ≤ h (z / M) := by
    rw [show M / n * (∑ j, L j) = M * (∑ j, L j) / n by ring]
    apply le_min
    · apply (div_le_iff₀ hnR).mpr
      nlinarith
    · apply (div_le_iff₀ hnR).mpr
      nlinarith
  have hhp : 0 ≤ h (z / M) := by
    apply le_min (by norm_num)
    have : z / M ≤ 1 := (div_le_one hM).mpr hzM
    linarith
  have Hq := mul_le_mul_of_nonneg_left Hh (div_nonneg hT hM.le)
  have Ht := mul_le_mul_of_nonneg_right ((div_le_div_iff_of_pos_right hM).mpr haccount) hhp
  have heq : T / M * (M / n * (∑ j, L j)) = T / n * (∑ j, L j) := by field_simp
  rw [heq] at Hq
  apply Hq.trans
  convert Ht using 1
  unfold Phi
  ring

lemma log_sum_le {ι : Type*} [Fintype ι] [Nonempty ι] (v : ι → ℝ) (hv : ∀ i, 0 < v i) :
    (∑ i, log (v i)) / Fintype.card ι ≤ log ((∑ i, v i) / Fintype.card ι) := by
  have hN : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have H := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹) (p := v)
    (fun _ _ => inv_nonneg.mpr hN.le) (by simp [hN.ne']) (fun i _ => hv i)
  simpa only [smul_eq_mul, ← div_eq_inv_mul, ← sum_div] using H

/-- The numerator Jensen estimate and denominator chord estimate in
Proposition `prop:average-endpoint`. -/
theorem average_endpoint_logs {n : ℕ} (hn : 0 < n) (u : Fin n × Bool → ℝ)
    {T M z : ℝ} (hu : ∀ e, 2 ≤ u e ∧ u e ≤ M)
    (huSum : ∑ e, u e = 2 * n * z) (_hz : 2 ≤ z)
    (haccount : T ≤ 2 * n * z + 2) (hpos : ∀ e, 0 < T - u e - 2) :
    (∑ e, (log (T - u e - 2) - log (u e + 2))) / (2 * n) ≤ G n M z := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have Hnum := log_sum_le (fun e => T - u e - 2) hpos
  have hsum : (∑ e, (T - u e - 2)) = (2 * n : ℝ) * (T - z - 2) := by
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat, huSum]
    ring
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, hsum] at Hnum
  have hden : (2 * n : ℝ) ≠ 0 := by positivity
  have hmean : (2 * n : ℝ) * (T - z - 2) / (n * 2) = T - z - 2 := by field_simp
  rw [hmean] at Hnum
  have hmpos : 0 < T - z - 2 := by
    have H := sum_pos (fun e (_ : e ∈ (univ : Finset (Fin n × Bool))) => hpos e) univ_nonempty
    rw [hsum] at H
    nlinarith
  have Hlog : log (T - z - 2) ≤ log ((2 * n - 1) * z) := by
    apply log_le_log hmpos
    nlinarith
  have Hden := sum_le_sum (fun e (_ : e ∈ (univ : Finset (Fin n × Bool))) =>
    logarithmic_chord (hu e).1 (hu e).2)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul, ← sum_mul, sum_sub_distrib,
    huSum] at Hden
  have Hnum' := (div_le_iff₀ (by positivity : (0 : ℝ) < n * 2)).mp (Hnum.trans Hlog)
  unfold G
  rw [log_div (by nlinarith : (2 * n - 1 : ℝ) * z ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
  rw [sum_sub_distrib]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mpr
  nlinarith

end KusnerL1
end Module_Averaging

-- ===== ScalarReduction =====
section Module_ScalarReduction
-- From an arbitrary unit equilateral family to the scalar obstruction.

namespace KusnerL1
open scoped BigOperators
open Finset Real

noncomputable def logOdds (T a : ℝ) : ℝ := log (T - a) - log a

lemma logOdds_antitone {T a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbT : b < T) :
    logOdds T b ≤ logOdds T a := by
  have H₁ := log_le_log (sub_pos.mpr hbT) (show T - b ≤ T - a by linarith)
  have H₂ := log_le_log ha hab
  unfold logOdds
  linarith

lemma logOdds_nonneg {T a : ℝ} (ha : 0 < a) (haT : a ≤ T / 2) : 0 ≤ logOdds T a :=
  sub_nonneg.mpr (log_le_log ha (by linarith))

lemma constant_cutEnergy {m n : ℕ} (hm : 0 < m) (y : Fin m → L1 n) (r : Fin m → ℝ)
    (j : Fin n) (hc : minValue hm (fun i => y i j) = maxValue hm (fun i => y i j)) :
    cutEnergy hm y r j = 0 := by
  apply sum_eq_zero
  intro k _
  have H₁ := orderedValue_mono hm (fun i => y i j) (Nat.zero_le k.val)
  have H₂ := orderedValue_le_max hm (fun i => y i j) (k.val + 1)
  have Hg := gap_nonneg hm (fun i => y i j) k
  have Hz : gap hm (fun i => y i j) k = 0 := by
    dsimp only [gap, minValue, maxValue] at *
    linarith
  rw [Hz, zero_mul]

set_option maxHeartbeats 800000 in
/-- Equation `eq:assigned-endpoint-energy`, also for constant coordinates. -/
theorem assigned_endpoint_energy {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) (j : Fin n) :
    cutEnergy (by omega) (terminalClipping (by omega) x) (radius (by omega) x) j ≤
      1 + 1 / 4 * (logOdds (totalMass (radius (by omega) x)) (assignedMass hn x (j, false) + 2) +
        logOdds (totalMass (radius (by omega) x)) (assignedMass hn x (j, true) + 2)) := by
  let y := terminalClipping (by omega) x
  let r := radius (by omega) x
  let T := totalMass r
  let A := minMass (by omega) (fun i => y i j) (mass r)
  let B := maxMass (by omega) (fun i => y i j) (mass r)
  have hr : ∀ i, 0 < r i := clipping_radius_pos hn hx
  have hs : Star y r := fun _ _ hik => clipping_star (by omega) x hx hik
  have hu (s : Bool) : 0 < assignedMass hn x (j, s) + 2 := by
    linarith [(assignedMass_bounds hn hx (j, s)).1]
  have hhalf (s : Bool) : assignedMass hn x (j, s) + 2 < T / 2 := assignedMass_lt_half hn hx (j, s)
  have hminmax : minValue (by omega) (fun i => y i j) ≤ maxValue (by omega) (fun i => y i j) :=
    (minValue_le (by omega) (fun i => y i j) ⟨0, by omega⟩).trans (le_maxValue (by omega) (fun i => y i j) _)
  rcases hminmax.eq_or_lt with hc | hc
  · rw [constant_cutEnergy (by omega) y r j hc]
    have H₁ := logOdds_nonneg (hu false) (hhalf false).le
    have H₂ := logOdds_nonneg (hu true) (hhalf true).le
    linarith
  · have hA : 0 < A := minMass_pos (by omega) _ _ (fun i => inv_pos.mpr (hr i))
    have hB : 0 < B := maxMass_pos (by omega) _ _ (fun i => inv_pos.mpr (hr i))
    have hAB : A + B ≤ T := endpointMass_sum_le (by omega) _ _ (fun i => (inv_pos.mpr (hr i)).le) hc
    have hTA : 0 < T - A := by linarith
    have hTB : 0 < T - B := by linarith
    have HA : assignedMass hn x (j, false) + 2 ≤ A := by
      simpa only [residualMass_min] using residualMass_lower hn hx (j, false)
    have HB : assignedMass hn x (j, true) + 2 ≤ B := by
      simpa only [residualMass_max] using residualMass_lower hn hx (j, true)
    have H := endpoint_energy_bound (by omega) y r hr hs j hc
    change _ ≤ 1 + 1 / 4 * log (((T - A) * (T - B)) / (A * B)) at H
    rw [log_div (mul_pos hTA hTB).ne' (mul_pos hA hB).ne', log_mul hTA.ne' hTB.ne',
      log_mul hA.ne' hB.ne'] at H
    have H₁ := logOdds_antitone (hu false) HA (by linarith : A < T)
    have H₂ := logOdds_antitone (hu true) HB (by linarith : B < T)
    unfold logOdds at H₁ H₂ ⊢
    linarith

noncomputable def meanAssigned {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) : ℝ :=
  (∑ e, assignedMass hn x e) / (2 * n)

lemma sum_assignedMass {n : ℕ} (hn : 2 ≤ n) (x : Fin (2 * n + 1) → L1 n) :
    ∑ e, assignedMass hn x e = 2 * n * meanAssigned hn x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  unfold meanAssigned
  field_simp

lemma meanAssigned_bounds {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) : 2 ≤ meanAssigned hn x ∧ meanAssigned hn x ≤ maxWeight hn x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have Hl := sum_le_sum (fun e (_ : e ∈ (univ : Finset (Fin n × Bool))) => (assignedMass_bounds hn hx e).1)
  have Hu := sum_le_sum (fun e (_ : e ∈ (univ : Finset (Fin n × Bool))) => (assignedMass_bounds hn hx e).2)
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, nsmul_eq_mul, sum_assignedMass hn x] at Hl Hu
  constructor <;> nlinarith

set_option maxHeartbeats 800000 in
/-- Proposition `prop:average-endpoint` for the clipped family. -/
theorem average_endpoint {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) :
    (∑ j, cutEnergy (by omega) (terminalClipping (by omega) x) (radius (by omega) x) j) / n ≤
      1 + 1 / 2 * G n (maxWeight hn x) (meanAssigned hn x) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let T := totalMass (radius (by omega) x)
  let u := assignedMass hn x
  have H := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) => assigned_endpoint_energy hn hx j)
  have Hlog := average_endpoint_logs (show 0 < n by omega) u (assignedMass_bounds hn hx)
    (sum_assignedMass hn x) (meanAssigned_bounds hn hx).1
    (by simpa only [← sum_assignedMass] using mass_accounting hn hx)
    (fun e => by have := assignedMass_lt_half hn hx e; have := (assignedMass_bounds hn hx e).1; dsimp [u, T]; linarith)
  have heq : (∑ j, (logOdds T (u (j, false) + 2) + logOdds T (u (j, true) + 2))) =
      ∑ e, (log (T - u e - 2) - log (u e + 2)) := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, logOdds, sub_add_eq_sub_sub, sub_right_comm, add_comm]
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ← mul_sum] at H
  rw [← sum_add_distrib] at H
  change _ ≤ n + 1 / 4 * (∑ j, (logOdds T (u (j, false) + 2) + logOdds T (u (j, true) + 2))) at H
  rw [heq] at H
  have Hlog' := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * n)).mp Hlog
  apply (div_le_iff₀ hnR).mpr
  nlinarith

set_option maxHeartbeats 800000 in
/-- Corollary `cor:scalar-obstruction`, with no extra geometric hypotheses. -/
theorem scalar_obstruction {n : ℕ} (hn : 2 ≤ n) {x : Fin (2 * n + 1) → L1 n}
    (hx : UnitEquilateral x) :
    ScalarConditions n (maxWeight hn x) (meanAssigned hn x / maxWeight hn x) := by
  let M := maxWeight hn x
  let z := meanAssigned hn x
  let r := radius (by omega) x
  let y := terminalClipping (by omega) x
  let T := totalMass r
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hM := maxWeight_bounds hn hx
  have hz := meanAssigned_bounds hn hx
  have hMp : 0 < M := by dsimp [M]; linarith
  have hr : ∀ i, 0 < r i := clipping_radius_pos hn hx
  have hs : Star y r := fun _ _ hik => clipping_star (by omega) x hx hik
  have hT : 0 < T := totalMass_pos r hr
  have hsum : ∑ j, cutEnergy (by omega) y r j = 2 * n := by
    simpa using total_cutEnergy (by omega) y r hr hs
  have hzw : M * (z / M) = z := by field_simp
  refine ⟨⟨hM.1, hM.2, (div_le_div_iff_of_pos_right hMp).mpr hz.1, (div_le_one hMp).mpr hz.2⟩, ?_, ?_⟩
  · intro R hR
    have H := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) => span_energy_bound (by omega) y r hr hs j hR)
    dsimp only [y] at H
    simp_rw [← residualSpan_eq hn x] at H
    rw [hsum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at H
    have Havg := average_span (show 0 < n by omega) (assignedMass hn x) (residualSpan hn x)
      hT.le hMp hz.1 hz.2
      (fun e => ⟨by linarith [(assignedMass_bounds hn hx e).1], (assignedMass_bounds hn hx e).2⟩)
      (sum_assignedMass hn x) (by simpa only [← sum_assignedMass] using mass_accounting hn hx)
      (residualSpan_le_assigned hn hx) (residualSpan_le_maxWeight hn hx)
    have Havg' := (div_le_iff₀ hnR).mp
      (show (T * ∑ j, residualSpan hn x j) / n ≤ Phi n M (z / M) by convert Havg using 1; ring)
    have hb : 0 ≤ b R := by unfold b; positivity
    have Hmul := mul_le_mul_of_nonneg_left Havg' hb
    change 2 ≤ a R + b R * Phi n M (z / M)
    have Hfinal : (2 : ℝ) * n ≤ (a R + b R * Phi n M (z / M)) * n := by
      dsimp only [T, r] at Hmul
      nlinarith
    exact (mul_le_mul_iff_left₀ hnR).mp Hfinal
  · have H := average_endpoint hn hx
    change _ ≤ 1 + 1 / 2 * G n M z at H
    rw [hsum] at H
    have hdiv : (2 * n : ℝ) / n = 2 := by field_simp
    rw [hdiv] at H
    change 2 ≤ 1 + 1 / 2 * G n M (M * (z / M))
    rwa [hzw]

end KusnerL1
end Module_ScalarReduction


namespace KusnerL1

theorem no_unit_equilateral {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6)
    (x : Fin (2 * n + 1) → L1 n) : ¬ UnitEquilateral x := by
  intro hx
  exact no_scalar_solution hn hn6 _ _ (scalar_obstruction hn hx)

end KusnerL1

private theorem card_le_two_mul {n : ℕ} (hn : 2 ≤ n) (hn6 : n ≤ 6)
    (S : Finset (Fin n → ℝ))
    (hS : ∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → OMA.S_wp_kusner_conjecture.l1dist x y = r) :
    S.card ≤ 2 * n := by
  classical
  obtain ⟨r, hr⟩ := hS
  by_contra hgt
  have hge : 2 * n + 1 ≤ S.card := by omega
  have hcard2 : 2 ≤ S.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  have hrpos : 0 < r := by
    have hpos := OMA.R_wp_kusner_conjecture_R1.l1dist_pos hab
    linarith [hr a ha b hb hab]
  let eqv : Fin S.card ≃ S :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let pts : Fin (2 * n + 1) → KusnerL1.L1 n :=
    fun i => WithLp.toLp 1 (eqv (Fin.castLE hge i)).1
  have hdist : ∀ i k : Fin (2 * n + 1), i ≠ k → dist (pts i) (pts k) = r := by
    intro i k hik
    have hne : (eqv (Fin.castLE hge i)).1 ≠ (eqv (Fin.castLE hge k)).1 := by
      intro hval
      apply hik
      exact Fin.castLE_injective hge (eqv.injective (Subtype.ext hval))
    rw [KusnerL1.l1_dist]
    exact hr _ (eqv (Fin.castLE hge i)).2 _ (eqv (Fin.castLE hge k)).2 hne
  have hunit : KusnerL1.UnitEquilateral (fun i => r⁻¹ • pts i) :=
    KusnerL1.normalize_family hrpos hdist
  exact KusnerL1.no_unit_equilateral hn hn6 _ hunit

end OMA.P_wp_kusner_conjecture_R1_H3_R1_H1

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R1_H3_R1.H1 := by
  intro S hS
  exact OMA.P_wp_kusner_conjecture_R1_H3_R1_H1.card_le_two_mul (n := 5) (by norm_num) (by norm_num) S hS
