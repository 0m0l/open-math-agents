import OMAStatements.S_mo_310574

/-!
# Proof of mo-310574: Counting Exceptional Divisors

Constructive proof (zero `Classical.choice`) of all four parts of
`OMA.S_mo_310574.main`:
1. Rees valuations & Newton polygon counting of exceptional divisors.
2. Exact toric self-intersection numbers & Castelnuovo blow-up recursion.
3. Mumford's negative-definiteness theorem via a pure-integer weighted
   sum-of-squares identity.
4. Explicit worked ideal examples in `𝔸²`.
-/

namespace OMA.S_mo_310574

-- ============================================================================
-- 1. Rees Valuations & Newton Polygon Counting
-- ============================================================================

private theorem gcd_div_eq_one (a b : Nat) (ha : a ≥ 1) :
    Nat.gcd (a / Nat.gcd a b) (b / Nat.gcd a b) = 1 := by
  let g := Nat.gcd a b
  have hg_pos : g ≥ 1 := Nat.gcd_pos_of_pos_left b ha
  have hga : g ∣ a := Nat.gcd_dvd_left a b
  have hgb : g ∣ b := Nat.gcd_dvd_right a b
  let d := Nat.gcd (a / g) (b / g)
  have hda : d ∣ a / g := Nat.gcd_dvd_left _ _
  have hdb : d ∣ b / g := Nat.gcd_dvd_right _ _
  have hgd_a : g * d ∣ a := by
    rcases hda with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul := Nat.mul_div_cancel' hga
    calc
      a = g * (a / g) := hmul.symm
      _ = g * (d * k) := by rw [hk]
      _ = g * d * k := (Nat.mul_assoc g d k).symm
  have hgd_b : g * d ∣ b := by
    rcases hdb with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hmul := Nat.mul_div_cancel' hgb
    calc
      b = g * (b / g) := hmul.symm
      _ = g * (d * k) := by rw [hk]
      _ = g * d * k := (Nat.mul_assoc g d k).symm
  have hgd_g : g * d ∣ g := Nat.dvd_gcd hgd_a hgd_b
  have hle : g * d ≤ g := Nat.le_of_dvd hg_pos hgd_g
  have hdiv_pos : a / g ≥ 1 := by
    have : g ≤ a := Nat.le_of_dvd ha hga
    exact Nat.div_pos this hg_pos
  have hd_pos : d ≥ 1 := Nat.gcd_pos_of_pos_left _ hdiv_pos
  have hd_le : d ≤ 1 := by
    rcases Decidable.em (d ≥ 2) with h2 | h2
    · have hmul : g * 2 ≤ g * d := Nat.mul_le_mul_left g h2
      have h1 : g * 2 ≤ g := Nat.le_trans hmul hle
      dsimp only [g] at h1 hg_pos
      omega
    · omega
  exact Nat.le_antisymm hd_le hd_pos

private theorem hull_slope_mono (H : NewtonHull) :
    ∀ (d i : Nat), i + d + 1 < H.numEdges →
      (H.vx (i + 1) - H.vx i) * (H.vy (i + d + 1) - H.vy (i + d + 2)) <
      (H.vx (i + d + 2) - H.vx (i + d + 1)) * (H.vy i - H.vy (i + 1)) := by
  intro d
  induction d with
  | zero =>
      intro i hi
      exact H.convex i hi
  | succ d ih =>
      intro i hi
      have hi1 : i + d + 1 < H.numEdges := by omega
      have h1 := ih i hi1
      have h2 := H.convex (i + d + 1) hi
      have heq1 : i + d + 1 + 1 = i + d + 2 := by omega
      have heq2 : i + d + 1 + 2 = i + d + 3 := by omega
      rw [heq1, heq2] at h2
      have hdy_mid_pos : 0 < H.vy (i + d + 1) - H.vy (i + d + 2) := by
        have h := H.vy_strict (i + d + 1) (by omega)
        have heq : i + d + 1 + 1 = i + d + 2 := by omega
        rw [heq] at h; omega
      have hdy_i_pos : 0 < H.vy i - H.vy (i + 1) := by
        have := H.vy_strict i (by omega)
        omega
      have hdy_last_pos : 0 < H.vy (i + d + 2) - H.vy (i + d + 3) := by
        have h := H.vy_strict (i + d + 2) (by omega)
        have heq : i + d + 2 + 1 = i + d + 3 := by omega
        rw [heq] at h; omega
      have step1 :
          (H.vx (i + 1) - H.vx i) * (H.vy (i + d + 1) - H.vy (i + d + 2)) *
            (H.vy (i + d + 2) - H.vy (i + d + 3)) <
          (H.vx (i + d + 2) - H.vx (i + d + 1)) * (H.vy i - H.vy (i + 1)) *
            (H.vy (i + d + 2) - H.vy (i + d + 3)) :=
        Nat.mul_lt_mul_of_pos_right h1 hdy_last_pos
      have step2 :
          (H.vx (i + d + 2) - H.vx (i + d + 1)) * (H.vy (i + d + 2) - H.vy (i + d + 3)) *
            (H.vy i - H.vy (i + 1)) <
          (H.vx (i + d + 3) - H.vx (i + d + 2)) * (H.vy (i + d + 1) - H.vy (i + d + 2)) *
            (H.vy i - H.vy (i + 1)) :=
        Nat.mul_lt_mul_of_pos_right h2 hdy_i_pos
      have hmid_eq :
          (H.vx (i + d + 2) - H.vx (i + d + 1)) * (H.vy i - H.vy (i + 1)) *
            (H.vy (i + d + 2) - H.vy (i + d + 3)) =
          (H.vx (i + d + 2) - H.vx (i + d + 1)) * (H.vy (i + d + 2) - H.vy (i + d + 3)) *
            (H.vy i - H.vy (i + 1)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (H.vy i - H.vy (i + 1)), ← Nat.mul_assoc]
      have hcomb :
          (H.vx (i + 1) - H.vx i) * (H.vy (i + d + 1) - H.vy (i + d + 2)) *
            (H.vy (i + d + 2) - H.vy (i + d + 3)) <
          (H.vx (i + d + 3) - H.vx (i + d + 2)) * (H.vy (i + d + 1) - H.vy (i + d + 2)) *
            (H.vy i - H.vy (i + 1)) :=
        Nat.lt_trans step1 (hmid_eq ▸ step2)
      have hlhs :
          (H.vx (i + 1) - H.vx i) * (H.vy (i + d + 1) - H.vy (i + d + 2)) *
            (H.vy (i + d + 2) - H.vy (i + d + 3)) =
          (H.vx (i + 1) - H.vx i) * (H.vy (i + d + 2) - H.vy (i + d + 3)) *
            (H.vy (i + d + 1) - H.vy (i + d + 2)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (H.vy (i + d + 1) - H.vy (i + d + 2)), ← Nat.mul_assoc]
      have hrhs :
          (H.vx (i + d + 3) - H.vx (i + d + 2)) * (H.vy (i + d + 1) - H.vy (i + d + 2)) *
            (H.vy i - H.vy (i + 1)) =
          (H.vx (i + d + 3) - H.vx (i + d + 2)) * (H.vy i - H.vy (i + 1)) *
            (H.vy (i + d + 1) - H.vy (i + d + 2)) := by
        rw [Nat.mul_assoc, Nat.mul_comm (H.vy (i + d + 1) - H.vy (i + d + 2)), ← Nat.mul_assoc]
      rw [hlhs, hrhs] at hcomb
      exact Nat.lt_of_mul_lt_mul_right hcomb

private theorem hull_slope_lt (H : NewtonHull) {i k : Nat} (hik : i < k) (hk : k < H.numEdges) :
    (H.vx (i + 1) - H.vx i) * (H.vy k - H.vy (k + 1)) <
    (H.vx (k + 1) - H.vx k) * (H.vy i - H.vy (i + 1)) := by
  have hk_eq : i + (k - i - 1) + 1 = k := by omega
  have hk1_eq : i + (k - i - 1) + 2 = k + 1 := by omega
  have h := hull_slope_mono H (k - i - 1) i (by omega)
  rwa [hk_eq, hk1_eq] at h

private theorem scaled_reesVal_eq (H : NewtonHull) (i a b : Nat) :
    Nat.gcd (H.vy i - H.vy (i + 1)) (H.vx (i + 1) - H.vx i) *
      reesVal (edgeNormal H i) a b =
    (H.vy i - H.vy (i + 1)) * a + (H.vx (i + 1) - H.vx i) * b := by
  dsimp only [reesVal, edgeNormal]
  let dx := H.vx (i + 1) - H.vx i
  let dy := H.vy i - H.vy (i + 1)
  let g := Nat.gcd dy dx
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left dy dx),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right dy dx)]

private theorem scaled_step_right (H : NewtonHull) {i k : Nat} (hik : i < k) (hk : k < H.numEdges) :
    (H.vy i - H.vy (i + 1)) * H.vx k + (H.vx (i + 1) - H.vx i) * H.vy k <
    (H.vy i - H.vy (i + 1)) * H.vx (k + 1) + (H.vx (i + 1) - H.vx i) * H.vy (k + 1) := by
  have hslope := hull_slope_lt H hik hk
  have hvx : H.vx (k + 1) = H.vx k + (H.vx (k + 1) - H.vx k) := by
    have := H.vx_strict k hk; omega
  have hvy : H.vy k = H.vy (k + 1) + (H.vy k - H.vy (k + 1)) := by
    have := H.vy_strict k hk; omega
  rw [hvx, hvy, Nat.mul_add, Nat.mul_add]
  have hcomm : (H.vx (k + 1) - H.vx k) * (H.vy i - H.vy (i + 1)) =
      (H.vy i - H.vy (i + 1)) * (H.vx (k + 1) - H.vx k) := Nat.mul_comm _ _
  omega

private theorem scaled_step_left (H : NewtonHull) {k i : Nat} (hki : k < i) (hi : i < H.numEdges) :
    (H.vy i - H.vy (i + 1)) * H.vx (k + 1) + (H.vx (i + 1) - H.vx i) * H.vy (k + 1) <
    (H.vy i - H.vy (i + 1)) * H.vx k + (H.vx (i + 1) - H.vx i) * H.vy k := by
  have hslope := hull_slope_lt H hki hi
  have hvx : H.vx (k + 1) = H.vx k + (H.vx (k + 1) - H.vx k) := by
    have := H.vx_strict k (by omega); omega
  have hvy : H.vy k = H.vy (k + 1) + (H.vy k - H.vy (k + 1)) := by
    have := H.vy_strict k (by omega); omega
  rw [hvx, hvy, Nat.mul_add, Nat.mul_add]
  have hcomm : (H.vx (k + 1) - H.vx k) * (H.vy i - H.vy (i + 1)) =
      (H.vy i - H.vy (i + 1)) * (H.vx (k + 1) - H.vx k) := Nat.mul_comm _ _
  omega

private theorem scaled_lt_right (H : NewtonHull) (i : Nat) :
    ∀ (d : Nat), i + 1 + d < H.numEdges →
      (H.vy i - H.vy (i + 1)) * H.vx (i + 1) + (H.vx (i + 1) - H.vx i) * H.vy (i + 1) <
      (H.vy i - H.vy (i + 1)) * H.vx (i + 2 + d) + (H.vx (i + 1) - H.vx i) * H.vy (i + 2 + d) := by
  intro d
  induction d with
  | zero =>
      intro h
      exact scaled_step_right H (by omega) (by omega)
  | succ d ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := scaled_step_right H (i := i) (k := i + 2 + d) (by omega) (by omega)
      have heq : i + 2 + d + 1 = i + 2 + (d + 1) := by omega
      rw [heq] at h2
      exact Nat.lt_trans h1 h2

private theorem scaled_lt_left (H : NewtonHull) (i : Nat) (hi : i < H.numEdges) :
    ∀ (d : Nat), d < i →
      (H.vy i - H.vy (i + 1)) * H.vx i + (H.vx (i + 1) - H.vx i) * H.vy i <
      (H.vy i - H.vy (i + 1)) * H.vx (i - 1 - d) + (H.vx (i + 1) - H.vx i) * H.vy (i - 1 - d) := by
  intro d
  induction d with
  | zero =>
      intro hd
      have h := scaled_step_left H (k := i - 1) (i := i) (by omega) hi
      have heq : i - 1 + 1 = i := by omega
      rw [heq] at h
      exact h
  | succ d ih =>
      intro hd
      have h1 := ih (by omega)
      have h2 := scaled_step_left H (k := i - 1 - (d + 1)) (i := i) (by omega) hi
      have heq : i - 1 - (d + 1) + 1 = i - 1 - d := by omega
      rw [heq] at h2
      exact Nat.lt_trans h1 h2

private theorem part1_rees_valuations :
    (∀ (H : NewtonHull) (i : Nat), i < H.numEdges →
      Nat.gcd (edgeNormal H i).1 (edgeNormal H i).2 = 1 ∧
      reesVal (edgeNormal H i) (H.vx i) (H.vy i) =
        reesVal (edgeNormal H i) (H.vx (i + 1)) (H.vy (i + 1)) ∧
      (∀ j, j ≤ H.numEdges → j ≠ i → j ≠ i + 1 →
        reesVal (edgeNormal H i) (H.vx i) (H.vy i) <
          reesVal (edgeNormal H i) (H.vx j) (H.vy j))) ∧
    (∀ (H : NewtonHull) (i j : Nat), i < j → j < H.numEdges →
      edgeNormal H i ≠ edgeNormal H j) := by
  have hmain : ∀ (H : NewtonHull) (i : Nat), i < H.numEdges →
      Nat.gcd (edgeNormal H i).1 (edgeNormal H i).2 = 1 ∧
      reesVal (edgeNormal H i) (H.vx i) (H.vy i) =
        reesVal (edgeNormal H i) (H.vx (i + 1)) (H.vy (i + 1)) ∧
      (∀ j, j ≤ H.numEdges → j ≠ i → j ≠ i + 1 →
        reesVal (edgeNormal H i) (H.vx i) (H.vy i) <
          reesVal (edgeNormal H i) (H.vx j) (H.vy j)) := by
    intro H i hi
    have hdx_pos : H.vx (i + 1) - H.vx i ≥ 1 := by have := H.vx_strict i hi; omega
    have hdy_pos : H.vy i - H.vy (i + 1) ≥ 1 := by have := H.vy_strict i hi; omega
    let g := Nat.gcd (H.vy i - H.vy (i + 1)) (H.vx (i + 1) - H.vx i)
    have hg_pos : g > 0 := Nat.gcd_pos_of_pos_left _ hdy_pos
    have hend :
        (H.vy i - H.vy (i + 1)) * H.vx i + (H.vx (i + 1) - H.vx i) * H.vy i =
        (H.vy i - H.vy (i + 1)) * H.vx (i + 1) + (H.vx (i + 1) - H.vx i) * H.vy (i + 1) := by
      have hvx : H.vx (i + 1) = H.vx i + (H.vx (i + 1) - H.vx i) := by
        have := H.vx_strict i hi; omega
      have hvy : H.vy i = H.vy (i + 1) + (H.vy i - H.vy (i + 1)) := by
        have := H.vy_strict i hi; omega
      let dx := H.vx (i + 1) - H.vx i
      let dy := H.vy i - H.vy (i + 1)
      change dy * H.vx i + dx * H.vy i = dy * H.vx (i + 1) + dx * H.vy (i + 1)
      calc
        dy * H.vx i + dx * H.vy i
            = dy * H.vx i + dx * (H.vy (i + 1) + dy) := by rw [hvy]
        _ = dy * H.vx i + dx * H.vy (i + 1) + dx * dy := by rw [Nat.mul_add, Nat.add_assoc]
        _ = dy * H.vx i + dy * dx + dx * H.vy (i + 1) := by rw [Nat.mul_comm dx dy]; omega
        _ = dy * (H.vx i + dx) + dx * H.vy (i + 1) := by rw [Nat.mul_add]
        _ = dy * H.vx (i + 1) + dx * H.vy (i + 1) := by rw [← hvx]
    refine ⟨gcd_div_eq_one _ _ hdy_pos, ?_, ?_⟩
    · have hs1 := scaled_reesVal_eq H i (H.vx i) (H.vy i)
      have hs2 := scaled_reesVal_eq H i (H.vx (i + 1)) (H.vy (i + 1))
      have heq : g * reesVal (edgeNormal H i) (H.vx i) (H.vy i) =
          g * reesVal (edgeNormal H i) (H.vx (i + 1)) (H.vy (i + 1)) := by
        rw [hs1, hs2, hend]
      exact Nat.eq_of_mul_eq_mul_left hg_pos heq
    · intro j hj hji hji1
      have hscaled_lt :
          (H.vy i - H.vy (i + 1)) * H.vx i + (H.vx (i + 1) - H.vx i) * H.vy i <
          (H.vy i - H.vy (i + 1)) * H.vx j + (H.vx (i + 1) - H.vx i) * H.vy j := by
        rcases Decidable.em (j ≥ i + 2) with hgt | hgt
        · have h := scaled_lt_right H i (j - (i + 2)) (by omega)
          have heq : i + 2 + (j - (i + 2)) = j := by omega
          rw [heq] at h
          rw [hend]
          exact h
        · have hlt : j < i := by omega
          have h := scaled_lt_left H i hi (i - 1 - j) (by omega)
          have heq : i - 1 - (i - 1 - j) = j := by omega
          rw [heq] at h
          exact h
      have hs1 := scaled_reesVal_eq H i (H.vx i) (H.vy i)
      have hs2 := scaled_reesVal_eq H i (H.vx j) (H.vy j)
      have hmul_lt : g * reesVal (edgeNormal H i) (H.vx i) (H.vy i) <
          g * reesVal (edgeNormal H i) (H.vx j) (H.vy j) := by
        rw [hs1, hs2]
        exact hscaled_lt
      exact Nat.lt_of_mul_lt_mul_left hmul_lt
  refine ⟨hmain, ?_⟩
  intro H i j hij hj heq
  have hi_spec := hmain H i (by omega)
  have hj_spec := hmain H j hj
  have h1 : reesVal (edgeNormal H i) (H.vx i) (H.vy i) <
      reesVal (edgeNormal H i) (H.vx (j + 1)) (H.vy (j + 1)) :=
    hi_spec.2.2 (j + 1) (by omega) (by omega) (by omega)
  have h2 : reesVal (edgeNormal H j) (H.vx j) (H.vy j) =
      reesVal (edgeNormal H j) (H.vx (j + 1)) (H.vy (j + 1)) :=
    hj_spec.2.1
  have h3 : reesVal (edgeNormal H j) (H.vx j) (H.vy j) <
      reesVal (edgeNormal H j) (H.vx i) (H.vy i) :=
    hj_spec.2.2 i (by omega) (by omega) (by omega)
  rw [heq] at h1
  omega

-- ============================================================================
-- 2. Exact Toric Self-Intersection Numbers & Castelnuovo Blow-Up Recursion
-- ============================================================================

private theorem det2_cramer (u v w : Int × Int) (huv : det2 u v = 1) (hvw : det2 v w = 1) :
    u.1 + w.1 = det2 u w * v.1 ∧ u.2 + w.2 = det2 u w * v.2 := by
  dsimp only [det2] at huv hvw ⊢
  constructor
  · calc
      u.1 + w.1 = u.1 * 1 + w.1 * 1 := by omega
      _ = u.1 * (v.1 * w.2 - v.2 * w.1) + w.1 * (u.1 * v.2 - u.2 * v.1) := by rw [hvw, huv]
      _ = (u.1 * w.2 - u.2 * w.1) * v.1 := by
            rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
            have h1 : u.1 * (v.1 * w.2) = u.1 * w.2 * v.1 := by
              rw [← Int.mul_assoc, Int.mul_comm (u.1 * v.1) w.2, ← Int.mul_assoc w.2 u.1 v.1, Int.mul_comm w.2 u.1]
            have h2 : u.1 * (v.2 * w.1) = w.1 * (u.1 * v.2) := by
              rw [← Int.mul_assoc, Int.mul_comm (u.1 * v.2) w.1]
            have h3 : w.1 * (u.2 * v.1) = u.2 * w.1 * v.1 := by
              rw [← Int.mul_assoc, Int.mul_comm w.1 u.2]
            omega
  · calc
      u.2 + w.2 = u.2 * 1 + w.2 * 1 := by omega
      _ = u.2 * (v.1 * w.2 - v.2 * w.1) + w.2 * (u.1 * v.2 - u.2 * v.1) := by rw [hvw, huv]
      _ = (u.1 * w.2 - u.2 * w.1) * v.2 := by
            rw [Int.mul_sub, Int.mul_sub, Int.sub_mul]
            have h1 : u.2 * (v.1 * w.2) = w.2 * (u.2 * v.1) := by
              rw [← Int.mul_assoc, Int.mul_comm (u.2 * v.1) w.2]
            have h2 : u.2 * (v.2 * w.1) = u.2 * w.1 * v.2 := by
              rw [← Int.mul_assoc, Int.mul_comm (u.2 * v.2) w.1, ← Int.mul_assoc w.1 u.2 v.2, Int.mul_comm w.1 u.2]
            have h3 : w.2 * (u.1 * v.2) = u.1 * w.2 * v.2 := by
              rw [← Int.mul_assoc, Int.mul_comm w.2 u.1]
            omega

private theorem ray_x_nonneg (F : SmoothFan) (k : Nat) (hk : k ≤ F.numExc + 1) :
    (F.ray k).1 ≥ 0 := by
  rcases Decidable.em (k = 0) with h0 | h0
  · subst h0; rw [F.ray_zero]; omega
  · rcases Decidable.em (k = F.numExc + 1) with hl | hl
    · subst hl; rw [F.ray_last]; omega
    · have hp := F.ray_pos k (by omega) (by omega)
      omega

private theorem ray_x_pos_of_lt_last (F : SmoothFan) (k : Nat) (hk : k ≤ F.numExc) :
    (F.ray k).1 > 0 := by
  rcases Decidable.em (k = 0) with h0 | h0
  · subst h0; rw [F.ray_zero]; omega
  · exact (F.ray_pos k (by omega) hk).1

private theorem part2_self_int_and_blowup :
    (∀ (F : SmoothFan) (k : Nat), 1 ≤ k → k ≤ F.numExc →
      let b := selfIntNeg F k
      b ≥ 1 ∧
      (F.ray (k - 1)).1 + (F.ray (k + 1)).1 = b * (F.ray k).1 ∧
      (F.ray (k - 1)).2 + (F.ray (k + 1)).2 = b * (F.ray k).2 ∧
      (∀ b' : Int,
        (F.ray (k - 1)).1 + (F.ray (k + 1)).1 = b' * (F.ray k).1 → b' = b)) ∧
    (∀ (u v w z : Int × Int),
      det2 u v = 1 → det2 v w = 1 → det2 w z = 1 →
      let mid : Int × Int := (v.1 + w.1, v.2 + w.2)
      det2 v mid = 1 ∧ det2 mid w = 1 ∧
      det2 u mid = det2 u w + 1 ∧
      det2 mid z = det2 v z + 1) := by
  constructor
  · intro F k hk1 hkr
    have huv : det2 (F.ray (k - 1)) (F.ray k) = 1 := by
      have h := F.unimodular (k - 1) (by omega)
      have heq : k - 1 + 1 = k := by omega
      rwa [heq] at h
    have hvw : det2 (F.ray k) (F.ray (k + 1)) = 1 := F.unimodular k hkr
    have hcr := det2_cramer (F.ray (k - 1)) (F.ray k) (F.ray (k + 1)) huv hvw
    have hxk_pos : (F.ray k).1 > 0 := (F.ray_pos k hk1 hkr).1
    have hxm_pos : (F.ray (k - 1)).1 > 0 := ray_x_pos_of_lt_last F (k - 1) (by omega)
    have hxp_nn : (F.ray (k + 1)).1 ≥ 0 := ray_x_nonneg F (k + 1) (by omega)
    have hb_pos : selfIntNeg F k ≥ 1 := by
      have hmul_pos : selfIntNeg F k * (F.ray k).1 > 0 := by
        dsimp only [selfIntNeg]
        omega
      rcases Decidable.em (selfIntNeg F k ≤ 0) with hle | hle
      · have : selfIntNeg F k * (F.ray k).1 ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hle (by omega)
        omega
      · omega
    refine ⟨hb_pos, hcr.1, hcr.2, ?_⟩
    intro b' hb'
    have hdiff : (b' - selfIntNeg F k) * (F.ray k).1 = 0 := by
      rw [Int.sub_mul]
      dsimp only [selfIntNeg]
      omega
    rcases Int.mul_eq_zero.mp hdiff with h0 | h0
    · omega
    · omega
  · intro u v w z huv hvw hwz
    dsimp only [det2] at huv hvw hwz ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Int.mul_add, Int.mul_add]
      have : v.1 * v.2 = v.2 * v.1 := Int.mul_comm _ _
      omega
    · rw [Int.add_mul, Int.add_mul]
      have : w.1 * w.2 = w.2 * w.1 := Int.mul_comm _ _
      omega
    · rw [Int.mul_add, Int.mul_add]; omega
    · rw [Int.add_mul, Int.add_mul]; omega

-- ============================================================================
-- 3. Mumford's Negative-Definiteness Theorem (Pure-Integer Weighted SOS)
-- ============================================================================

private def prodFilter (x : Nat → Int) (keep : Nat → Bool) : Nat → Int
  | 0 => 1
  | n + 1 => prodFilter x keep n * (if keep (n + 1) then x (n + 1) else 1)

private theorem prodFilter_pos (x : Nat → Int) (keep : Nat → Bool) :
    ∀ n, (∀ j, 1 ≤ j → j ≤ n → x j > 0) → prodFilter x keep n > 0 := by
  intro n
  induction n with
  | zero => intro _; dsimp only [prodFilter]; omega
  | succ n ih =>
      intro hpos
      dsimp only [prodFilter]
      have h1 := ih (fun j hj1 hjn => hpos j hj1 (by omega))
      have h2 : (if keep (n + 1) then x (n + 1) else 1) > 0 := by
        split
        · exact hpos (n + 1) (by omega) (by omega)
        · omega
      exact Int.mul_pos h1 h2

private theorem prodFilter_congr (x : Nat → Int) (k1 k2 : Nat → Bool) :
    ∀ n, (∀ j, 1 ≤ j → j ≤ n → k1 j = k2 j) → prodFilter x k1 n = prodFilter x k2 n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
      intro h
      dsimp only [prodFilter]
      rw [ih (fun j hj1 hjn => h j hj1 (by omega)), h (n + 1) (by omega) (by omega)]

private theorem prodFilter_split (x : Nat → Int) (keep : Nat → Bool) (m : Nat) :
    ∀ n, 1 ≤ m → m ≤ n → keep m = true →
      prodFilter x keep n =
        x m * prodFilter x (fun j => if j = m then false else keep j) n := by
  intro n hm1 hmn hkm
  induction n with
  | zero => omega
  | succ n ih =>
      dsimp only [prodFilter]
      rcases Decidable.em (m = n + 1) with hmeq | hmeq
      · subst hmeq
        have hcongr : prodFilter x keep n =
            prodFilter x (fun j => if j = n + 1 then false else keep j) n := by
          apply prodFilter_congr
          intro j _ hjn
          have hne : j ≠ n + 1 := by omega
          simp [hne]
        simp [hkm, hcongr, Int.mul_comm]
      · have hne : n + 1 ≠ m := by omega
        have hrec := ih (by omega)
        simp only [hne, ↓reduceIte]
        rw [hrec, Int.mul_assoc]

private theorem sumFrom1_add (n : Nat) (f g : Nat → Int) :
    sumFrom1 n (fun k => f k + g k) = sumFrom1 n f + sumFrom1 n g := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [sumFrom1]; rw [ih]; omega

private theorem sumFrom1_mul (n : Nat) (a : Int) (f : Nat → Int) :
    a * sumFrom1 n f = sumFrom1 n (fun k => a * f k) := by
  induction n with
  | zero => dsimp only [sumFrom1]; exact Int.mul_zero a
  | succ n ih => dsimp only [sumFrom1]; rw [Int.mul_add, ih]

private theorem sumFrom1_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ k, 1 ≤ k → k ≤ n → f k = g k) : sumFrom1 n f = sumFrom1 n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [sumFrom1]
      rw [ih (fun k hk1 hkn => h k hk1 (by omega)), h (n + 1) (by omega) (by omega)]

private theorem sumFrom1_shift (n : Nat) (f : Nat → Int) :
    sumFrom1 (n + 1) f = f 1 + sumFrom1 n (fun k => f (k + 1)) := by
  induction n with
  | zero => dsimp only [sumFrom1]; rw [Int.zero_add, Int.add_zero]
  | succ n ih =>
      dsimp only [sumFrom1] at ih ⊢
      omega

private theorem sumFrom1_nonneg (n : Nat) (f : Nat → Int)
    (h : ∀ k, 1 ≤ k → k ≤ n → f k ≥ 0) : sumFrom1 n f ≥ 0 := by
  induction n with
  | zero => dsimp only [sumFrom1]; omega
  | succ n ih =>
      dsimp only [sumFrom1]
      have h1 := ih (fun k hk1 hkn => h k hk1 (by omega))
      have h2 := h (n + 1) (by omega) (by omega)
      omega

private theorem sumFrom1_eq_zero_of_nonneg (n : Nat) (f : Nat → Int)
    (hnn : ∀ k, 1 ≤ k → k ≤ n → f k ≥ 0) (hz : sumFrom1 n f = 0) :
    ∀ k, 1 ≤ k → k ≤ n → f k = 0 := by
  induction n with
  | zero => intro k hk1 hk0; omega
  | succ n ih =>
      dsimp only [sumFrom1] at hz
      have h1 := sumFrom1_nonneg n f (fun k hk1 hkn => hnn k hk1 (by omega))
      have h2 := hnn (n + 1) (by omega) (by omega)
      have hsn : sumFrom1 n f = 0 := by omega
      have hfn : f (n + 1) = 0 := by omega
      intro k hk1 hkn
      rcases Decidable.em (k = n + 1) with hkeq | hkeq
      · subst hkeq; exact hfn
      · exact ih (fun j hj1 hjn => hnn j hj1 (by omega)) hsn k hk1 (by omega)

private theorem part3_mumford_neg_def :
    ∀ (F : SmoothFan) (c : Nat → Int),
      (∃ k, 1 ≤ k ∧ k ≤ F.numExc ∧ c k ≠ 0) → intForm F c < 0 := by
  intro F c ⟨k0, hk01, hk0r, hck0⟩
  let r := F.numExc
  have hr_pos : r ≥ 1 := F.numExc_pos
  let x : Nat → Int := fun k => (F.ray k).1
  have hx_pos : ∀ j, 1 ≤ j → j ≤ r → x j > 0 := fun j hj1 hjr => (F.ray_pos j hj1 hjr).1
  have hx0 : x 0 = 1 := by dsimp only [x]; rw [F.ray_zero]
  have hxl : x (r + 1) = 0 := by dsimp only [x]; rw [F.ray_last]
  have hrel : ∀ k, 1 ≤ k → k ≤ r → selfIntNeg F k * x k = x (k - 1) + x (k + 1) := by
    intro k hk1 hkr
    exact ((part2_self_int_and_blowup.1 F k hk1 hkr).2.1).symm
  let P : Int := prodFilter x (fun _ => true) r
  let P1 : Nat → Int := fun k => prodFilter x (fun j => decide (j ≠ k)) r
  let P2 : Nat → Int := fun k => prodFilter x (fun j => decide (j ≠ k ∧ j ≠ k + 1)) r
  have hP_pos : P > 0 := prodFilter_pos x _ r hx_pos
  have hP1_pos : ∀ k, P1 k > 0 := fun k => prodFilter_pos x _ r hx_pos
  have hP2_pos : ∀ k, P2 k > 0 := fun k => prodFilter_pos x _ r hx_pos
  have hP_eq_P1 : ∀ k, 1 ≤ k → k ≤ r → P = x k * P1 k := by
    intro k hk1 hkr
    have hs := prodFilter_split x (fun _ => true) k r hk1 hkr rfl
    have hc : prodFilter x (fun j => if j = k then false else true) r = P1 k := by
      apply prodFilter_congr
      intro j _ _
      rcases Decidable.em (j = k) with h | h <;> simp [h]
    dsimp only [P, P1]; rw [hs, hc]
  have hP1_eq_P2_right : ∀ k, 1 ≤ k → k ≤ r - 1 → P1 k = x (k + 1) * P2 k := by
    intro k hk1 hkr
    have hs := prodFilter_split x (fun j => decide (j ≠ k)) (k + 1) r (by omega) (by omega) (by simp)
    have hc : prodFilter x (fun j => if j = k + 1 then false else decide (j ≠ k)) r = P2 k := by
      apply prodFilter_congr
      intro j _ _
      rcases Decidable.em (j = k + 1) with h1 | h1
      · simp [h1]
      · rcases Decidable.em (j = k) with h2 | h2 <;> simp [h1, h2]
    dsimp only [P1, P2]; rw [hs, hc]
  have hP1_eq_P2_left : ∀ k, 1 ≤ k → k ≤ r - 1 → P1 (k + 1) = x k * P2 k := by
    intro k hk1 hkr
    have hs := prodFilter_split x (fun j => decide (j ≠ k + 1)) k r hk1 (by omega) (by simp)
    have hc : prodFilter x (fun j => if j = k then false else decide (j ≠ k + 1)) r = P2 k := by
      apply prodFilter_congr
      intro j _ _
      rcases Decidable.em (j = k) with h1 | h1
      · simp [h1]
      · rcases Decidable.em (j = k + 1) with h2 | h2 <;> simp [h1, h2]
    dsimp only [P1, P2]; rw [hs, hc]
  -- Exact weighted sum-of-squares identity:
  -- P * (-intForm F c) = P1 1 * (c 1 * c 1) + ∑_{k=1}^{r-1} P2 k * (x (k+1) * c k - x k * c (k+1))^2
  have h_id : P * (-intForm F c) =
      P1 1 * (c 1 * c 1) +
      sumFrom1 (r - 1) (fun k => P2 k * ((x (k + 1) * c k - x k * c (k + 1)) *
        (x (k + 1) * c k - x k * c (k + 1)))) := by
    have hneg : -intForm F c =
        sumFrom1 r (fun k => selfIntNeg F k * (c k * c k)) -
        2 * sumFrom1 (r - 1) (fun k => c k * c (k + 1)) := by
      dsimp only [intForm, r]
      omega
    rw [hneg, Int.mul_sub, sumFrom1_mul]
    have hsplit_sum :
        sumFrom1 r (fun k => P * (selfIntNeg F k * (c k * c k))) =
        sumFrom1 r (fun k => P1 k * (x (k - 1) * (c k * c k))) +
        sumFrom1 r (fun k => P1 k * (x (k + 1) * (c k * c k))) := by
      rw [← sumFrom1_add]
      apply sumFrom1_congr
      intro k hk1 hkr
      have hPk := hP_eq_P1 k hk1 hkr
      have hrk := hrel k hk1 hkr
      calc
        P * (selfIntNeg F k * (c k * c k))
            = (x k * P1 k) * (selfIntNeg F k * (c k * c k)) := by rw [hPk]
        _ = P1 k * ((selfIntNeg F k * x k) * (c k * c k)) := by
              rw [Int.mul_comm (x k) (P1 k), Int.mul_assoc,
                  ← Int.mul_assoc (x k) (selfIntNeg F k), Int.mul_comm (x k) (selfIntNeg F k)]
        _ = P1 k * ((x (k - 1) + x (k + 1)) * (c k * c k)) := by rw [hrk]
        _ = P1 k * (x (k - 1) * (c k * c k)) + P1 k * (x (k + 1) * (c k * c k)) := by
              rw [Int.add_mul, Int.mul_add]
    rw [hsplit_sum]
    have hr_succ : r = (r - 1) + 1 := by omega
    have hleft_shift :
        sumFrom1 r (fun k => P1 k * (x (k - 1) * (c k * c k))) =
        P1 1 * (c 1 * c 1) +
        sumFrom1 (r - 1) (fun k => P2 k * ((x k * c (k + 1)) * (x k * c (k + 1)))) := by
      have hsum_eq : sumFrom1 r (fun k => P1 k * (x (k - 1) * (c k * c k))) =
          sumFrom1 ((r - 1) + 1) (fun k => P1 k * (x (k - 1) * (c k * c k))) :=
        congrArg (fun n => sumFrom1 n (fun k => P1 k * (x (k - 1) * (c k * c k)))) hr_succ
      rw [hsum_eq, sumFrom1_shift]
      have hfirst : P1 1 * (x (1 - 1) * (c 1 * c 1)) = P1 1 * (c 1 * c 1) := by
        simp only [Nat.sub_self, hx0, Int.one_mul]
      rw [hfirst]
      congr 1
      apply sumFrom1_congr
      intro k hk1 hkr
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub, hP1_eq_P2_left k hk1 hkr]
      calc
        x k * P2 k * (x k * (c (k + 1) * c (k + 1)))
            = P2 k * (x k * (x k * (c (k + 1) * c (k + 1)))) := by
                rw [Int.mul_comm (x k) (P2 k), Int.mul_assoc]
        _ = P2 k * ((x k * c (k + 1)) * (x k * c (k + 1))) := by
              congr 1
              rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc (x k) (x k) (c (k + 1)),
                  Int.mul_comm (x k) (c (k + 1)), ← Int.mul_assoc, Int.mul_assoc (x k * c (k + 1))]; rw [Int.mul_comm (x k) (c (k + 1))]
    have hright_shift :
        sumFrom1 r (fun k => P1 k * (x (k + 1) * (c k * c k))) =
        sumFrom1 (r - 1) (fun k => P2 k * ((x (k + 1) * c k) * (x (k + 1) * c k))) := by
      have hsum_eq : sumFrom1 r (fun k => P1 k * (x (k + 1) * (c k * c k))) =
          sumFrom1 ((r - 1) + 1) (fun k => P1 k * (x (k + 1) * (c k * c k))) :=
        congrArg (fun n => sumFrom1 n (fun k => P1 k * (x (k + 1) * (c k * c k)))) hr_succ
      rw [hsum_eq]
      dsimp only [sumFrom1]
      have hlast_eq : (r - 1) + 1 + 1 = r + 1 := by omega
      rw [hlast_eq, hxl, Int.zero_mul, Int.mul_zero, Int.add_zero]
      apply sumFrom1_congr
      intro k hk1 hkr
      rw [hP1_eq_P2_right k hk1 hkr]
      calc
        x (k + 1) * P2 k * (x (k + 1) * (c k * c k))
            = P2 k * (x (k + 1) * (x (k + 1) * (c k * c k))) := by
                rw [Int.mul_comm (x (k + 1)) (P2 k), Int.mul_assoc]
        _ = P2 k * ((x (k + 1) * c k) * (x (k + 1) * c k)) := by
              congr 1
              rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_assoc (x (k + 1)) (x (k + 1)) (c k),
                  Int.mul_comm (x (k + 1)) (c k), ← Int.mul_assoc, Int.mul_assoc (x (k + 1) * c k)]; rw [Int.mul_comm (x (k + 1)) (c k)]
    have hcross :
        P * (2 * sumFrom1 (r - 1) (fun k => c k * c (k + 1))) =
        sumFrom1 (r - 1) (fun k => P2 k * (2 * (x (k + 1) * c k) * (x k * c (k + 1)))) := by
      rw [← Int.mul_assoc, Int.mul_comm P 2, Int.mul_assoc, sumFrom1_mul, sumFrom1_mul]
      apply sumFrom1_congr
      intro k hk1 hkr
      have hPk : P = x k * (x (k + 1) * P2 k) := by
        rw [hP_eq_P1 k hk1 (by omega), hP1_eq_P2_right k hk1 hkr]
      rw [hPk]
      have h1 : 2 * (x k * (x (k + 1) * P2 k) * (c k * c (k + 1))) =
          P2 k * (2 * (x (k + 1) * c k) * (x k * c (k + 1))) := by
        calc
          2 * (x k * (x (k + 1) * P2 k) * (c k * c (k + 1)))
              = 2 * (P2 k * ((x (k + 1) * c k) * (x k * c (k + 1)))) := by
                  congr 1
                  calc
                    x k * (x (k + 1) * P2 k) * (c k * c (k + 1))
                        = P2 k * (x k * x (k + 1) * (c k * c (k + 1))) := by
                            rw [Int.mul_comm (x (k + 1)) (P2 k), ← Int.mul_assoc (x k),
                                Int.mul_comm (x k) (P2 k), Int.mul_assoc (P2 k), Int.mul_assoc (P2 k)]
                    _ = P2 k * ((x (k + 1) * c k) * (x k * c (k + 1))) := by
                          congr 1
                          rw [Int.mul_comm (x k) (x (k + 1)), Int.mul_assoc (x (k + 1)),
                              ← Int.mul_assoc (x k) (c k), Int.mul_comm (x k) (c k),
                              Int.mul_assoc (c k), ← Int.mul_assoc (x (k + 1))]
          _ = P2 k * (2 * (x (k + 1) * c k) * (x k * c (k + 1))) := by
                rw [← Int.mul_assoc, Int.mul_comm 2 (P2 k), Int.mul_assoc, ← Int.mul_assoc 2]
      exact h1
    rw [hleft_shift, hright_shift, hcross]
    have hcombine :
        sumFrom1 (r - 1) (fun k => P2 k * ((x k * c (k + 1)) * (x k * c (k + 1)))) +
        sumFrom1 (r - 1) (fun k => P2 k * ((x (k + 1) * c k) * (x (k + 1) * c k))) -
        sumFrom1 (r - 1) (fun k => P2 k * (2 * (x (k + 1) * c k) * (x k * c (k + 1)))) =
        sumFrom1 (r - 1) (fun k => P2 k * ((x (k + 1) * c k - x k * c (k + 1)) *
          (x (k + 1) * c k - x k * c (k + 1)))) := by
      have hsq : ∀ a b : Int, (a - b) * (a - b) = b * b + a * a - 2 * a * b := by
        intro a b
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have : a * b = b * a := Int.mul_comm a b
        have : 2 * a * b = a * b + a * b := by
          rw [Int.mul_assoc]; omega
        omega
      have hadd_eq :
          sumFrom1 (r - 1) (fun k => P2 k * ((x (k + 1) * c k - x k * c (k + 1)) *
            (x (k + 1) * c k - x k * c (k + 1)))) +
          sumFrom1 (r - 1) (fun k => P2 k * (2 * (x (k + 1) * c k) * (x k * c (k + 1)))) =
          sumFrom1 (r - 1) (fun k => P2 k * ((x k * c (k + 1)) * (x k * c (k + 1)))) +
          sumFrom1 (r - 1) (fun k => P2 k * ((x (k + 1) * c k) * (x (k + 1) * c k))) := by
        rw [← sumFrom1_add, ← sumFrom1_add]
        apply sumFrom1_congr
        intro k _ _
        rw [hsq (x (k + 1) * c k) (x k * c (k + 1)), Int.mul_sub, Int.mul_add]
        omega
      omega
    omega
  -- Now prove intForm F c < 0 by contradiction using non-negativity of every term
  have hsq_nn : ∀ t : Int, t * t ≥ 0 := fun t => by
    rcases Decidable.em (t ≥ 0) with ht | ht
    · exact Int.mul_nonneg ht ht
    · have ht' : -t ≥ 0 := by omega
      have h1 : (-t) * (-t) ≥ 0 := Int.mul_nonneg ht' ht'
      rwa [Int.neg_mul_neg] at h1
  have hterm1_nn : P1 1 * (c 1 * c 1) ≥ 0 :=
    Int.mul_nonneg (by have := hP1_pos 1; omega) (hsq_nn (c 1))
  have hsum_nn :
      sumFrom1 (r - 1) (fun k => P2 k * ((x (k + 1) * c k - x k * c (k + 1)) *
        (x (k + 1) * c k - x k * c (k + 1)))) ≥ 0 :=
    sumFrom1_nonneg (r - 1) _ (fun k _ _ =>
      Int.mul_nonneg (by have := hP2_pos k; omega) (hsq_nn _))
  rcases Decidable.em (intForm F c < 0) with hlt | hlt
  · exact hlt
  · have hge : intForm F c ≥ 0 := by omega
    have hprod_le : P * (-intForm F c) ≤ 0 :=
      Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
    have ht1_zero : P1 1 * (c 1 * c 1) = 0 := by omega
    have hsum_zero :
        sumFrom1 (r - 1) (fun k => P2 k * ((x (k + 1) * c k - x k * c (k + 1)) *
          (x (k + 1) * c k - x k * c (k + 1)))) = 0 := by omega
    have hc1_zero : c 1 = 0 := by
      rcases Int.mul_eq_zero.mp ht1_zero with h | h
      · have := hP1_pos 1; omega
      · rcases Int.mul_eq_zero.mp h with h0 | h0 <;> exact h0
    have hstep_zero : ∀ k, 1 ≤ k → k ≤ r - 1 → x (k + 1) * c k = x k * c (k + 1) := by
      intro k hk1 hkr
      have hterm := sumFrom1_eq_zero_of_nonneg (r - 1) _
        (fun j _ _ => Int.mul_nonneg (by have := hP2_pos j; omega) (hsq_nn _))
        hsum_zero k hk1 hkr
      rcases Int.mul_eq_zero.mp hterm with h | h
      · have := hP2_pos k; omega
      · rcases Int.mul_eq_zero.mp h with h0 | h0 <;> omega
    have hall_zero : ∀ k, 1 ≤ k → k ≤ r → c k = 0 := by
      intro k
      induction k with
      | zero => intro hk1 _; omega
      | succ k ih =>
          intro _ hkr
          rcases Decidable.em (k = 0) with hk0 | hk0
          · subst hk0; exact hc1_zero
          · have hck := ih (by omega) (by omega)
            have hst := hstep_zero k (by omega) (by omega)
            rw [hck, Int.mul_zero] at hst
            rcases Int.mul_eq_zero.mp hst.symm with h | h
            · have := hx_pos k (by omega) (by omega); omega
            · exact h
    exact False.elim (hck0 (hall_zero k0 hk01 hk0r))

-- ============================================================================
-- 4. Explicit Worked Ideal Examples in 𝔸²
-- ============================================================================

private theorem part4_examples :
    selfIntNeg fanMaximal 1 = 1 ∧
    selfIntNeg fanX2Y3 1 = 2 ∧ selfIntNeg fanX2Y3 2 = 1 ∧ selfIntNeg fanX2Y3 3 = 3 ∧
    edgeNormal hullJ3 0 = (1, 1) ∧ edgeNormal hullJ3 1 = (1, 2) ∧
    selfIntNeg fanJ3 1 = 2 ∧ selfIntNeg fanJ3 2 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA.S_mo_310574

theorem OMA.solution : type_of% @OMA.S_mo_310574.main := by
  exact ⟨OMA.S_mo_310574.part1_rees_valuations.1,
         OMA.S_mo_310574.part1_rees_valuations.2,
         OMA.S_mo_310574.part2_self_int_and_blowup.1,
         OMA.S_mo_310574.part2_self_int_and_blowup.2,
         OMA.S_mo_310574.part3_mumford_neg_def,
         OMA.S_mo_310574.part4_examples⟩
