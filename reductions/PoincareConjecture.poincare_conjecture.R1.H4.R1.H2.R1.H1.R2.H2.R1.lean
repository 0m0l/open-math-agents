import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2
import Mathlib

/-!
# Reduction of `PoincareConjecture.poincare_conjecture.R1.H4.R1.H2.R1.H1.R2.H2`

Eliminates the continuous time quantifier `∀ T ≥ 0` via an unconditional truncation theorem for
nonnegative piecewise-continuous width trajectories and unconditional closure of `T = 0`,
splitting the remaining problem cleanly into unit-horizon initialization (`T = 1`, `H1`) and
integer-horizon continuation (`N ≥ 2`, `H2`).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1

open Set Topology
open scoped Manifold ContDiff EuclideanGeometry

/-- Unconditional closure of the `T = 0` horizon for any `a ≥ 0`. -/
private theorem traj_zero (a : ℝ) (ha : 0 ≤ a) :
    let Φ := fun (w : ℝ → ℝ) (t : ℝ) =>
      w t * (4 * t + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * t + 1) ^ (1 / 4 : ℝ)
    ∃ (n : ℕ) (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ),
      t 0 = 0 ∧ t n = 0 ∧ Monotone t ∧ w 0 0 = a ∧ 0 ≤ w n (t n) ∧
      (∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1)))) ∧
      (∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
        ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w i) y - Φ (w i) x) < r) ∧
      (∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1))) := by
  refine ⟨0, fun _ => 0, fun _ _ => a, rfl, rfl, monotone_const, rfl, ha, ?_, ?_, ?_⟩ <;>
    intro i hi <;> omega

/-- Unconditional continuous-time truncation: any nonnegative piecewise-continuous width
trajectory on `[0, T']` truncates cleanly to any intermediate horizon `T ∈ [0, T']`. -/
private theorem truncate_traj {a T T' : ℝ} (hT0 : 0 ≤ T) (hTT' : T ≤ T')
    {n : ℕ} {t : ℕ → ℝ} {w : ℕ → ℝ → ℝ}
    (ht0 : t 0 = 0) (htn : t n = T') (hmono : Monotone t)
    (hw0 : w 0 0 = a) (hwn : 0 ≤ w n (t n))
    (hnonneg : ∀ i < n, ∀ x ∈ Icc (t i) (t (i + 1)), 0 ≤ w i x)
    (hcont : ∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1))))
    (hdini : ∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
      ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ *
        ((w i y * (4 * y + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * y + 1) ^ (1 / 4 : ℝ)) -
         (w i x * (4 * x + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * x + 1) ^ (1 / 4 : ℝ))) < r)
    (hjump : ∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1))) :
    let Φ := fun (w : ℝ → ℝ) (t : ℝ) =>
      w t * (4 * t + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * t + 1) ^ (1 / 4 : ℝ)
    ∃ (n' : ℕ) (t' : ℕ → ℝ) (w' : ℕ → ℝ → ℝ),
      t' 0 = 0 ∧ t' n' = T ∧ Monotone t' ∧ w' 0 0 = a ∧ 0 ≤ w' n' (t' n') ∧
      (∀ i < n', ContinuousOn (w' i) (Icc (t' i) (t' (i + 1)))) ∧
      (∀ i < n', ∀ x ∈ Ico (t' i) (t' (i + 1)), ∀ r > 0,
        ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w' i) y - Φ (w' i) x) < r) ∧
      (∀ i < n', w' (i + 1) (t' (i + 1)) ≤ w' i (t' (i + 1))) := by
  classical
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun i => t i ≤ T)
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ n, by linarith⟩
  have hSne : S.Nonempty := ⟨0, h0S⟩
  let k : ℕ := S.max' hSne
  have hkS : k ∈ S := Finset.max'_mem S hSne
  have hkle_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hkS).1)
  have htk_le : t k ≤ T := (Finset.mem_filter.mp hkS).2
  by_cases htk_eq : t k = T
  · refine ⟨k, t, w, ht0, htk_eq, hmono, hw0, ?_,
      fun i hi => hcont i (lt_of_lt_of_le hi hkle_n),
      fun i hi => hdini i (lt_of_lt_of_le hi hkle_n),
      fun i hi => hjump i (lt_of_lt_of_le hi hkle_n)⟩
    by_cases hkn : k = n
    · rw [hkn]; exact hwn
    · have hklt : k < n := lt_of_le_of_ne hkle_n hkn
      exact hnonneg k hklt (t k) ⟨le_rfl, hmono (Nat.le_succ k)⟩
  · have htk_lt : t k < T := lt_of_le_of_ne htk_le htk_eq
    have hklt : k < n := by
      by_contra hge
      have hkn : k = n := by omega
      rw [hkn, htn] at htk_lt
      linarith
    have hT_lt_next : T < t (k + 1) := by
      by_contra hle
      push Not at hle
      have hmem : k + 1 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, hle⟩
      have hle_max : k + 1 ≤ k := Finset.le_max' S (k + 1) hmem
      omega
    let t' : ℕ → ℝ := fun i => if i ≤ k then t i else T
    let w' : ℕ → ℝ → ℝ := fun i => if i ≤ k then w i else w k
    have ht'0 : t' 0 = 0 := by simp [t', ht0]
    have ht'end : t' (k + 1) = T := by simp [t']
    have hmono' : Monotone t' := by
      intro i j hij
      dsimp only [t']
      split_ifs with hi hj hj
      · exact hmono hij
      · exact (hmono hi).trans htk_le
      · omega
      · exact le_rfl
    have hw'0 : w' 0 0 = a := by simp [w', hw0]
    have hw'end : 0 ≤ w' (k + 1) (t' (k + 1)) := by
      simp only [w', t', show ¬ (k + 1 ≤ k) by omega, ↓reduceIte]
      exact hnonneg k hklt T ⟨htk_le, le_of_lt hT_lt_next⟩
    refine ⟨k + 1, t', w', ht'0, ht'end, hmono', hw'0, hw'end, ?_, ?_, ?_⟩
    · intro i hi
      by_cases hik : i < k
      · have h1 : t' i = t i := by simp [t', le_of_lt hik]
        have h2 : t' (i + 1) = t (i + 1) := by simp [t', Nat.succ_le_of_lt hik]
        have h3 : w' i = w i := by simp [w', le_of_lt hik]
        rw [h1, h2, h3]
        exact hcont i (lt_trans hik hklt)
      · have hieq : i = k := by omega
        subst hieq
        have h1 : t' k = t k := by simp [t']
        have h2 : t' (k + 1) = T := by simp [t']
        have h3 : w' k = w k := by simp [w']
        rw [h1, h2, h3]
        exact (hcont k hklt).mono (Icc_subset_Icc_right (le_of_lt hT_lt_next))
    · intro i hi x hx r hr
      by_cases hik : i < k
      · have h1 : t' i = t i := by simp [t', le_of_lt hik]
        have h2 : t' (i + 1) = t (i + 1) := by simp [t', Nat.succ_le_of_lt hik]
        have h3 : w' i = w i := by simp [w', le_of_lt hik]
        rw [h1, h2] at hx
        rw [h3]
        exact hdini i (lt_trans hik hklt) x hx r hr
      · have hieq : i = k := by omega
        subst hieq
        have h1 : t' k = t k := by simp [t']
        have h2 : t' (k + 1) = T := by simp [t']
        have h3 : w' k = w k := by simp [w']
        rw [h1, h2] at hx
        rw [h3]
        exact hdini k hklt x ⟨hx.1, lt_trans hx.2 hT_lt_next⟩ r hr
    · intro i hi
      by_cases hik : i < k
      · have h1 : t' (i + 1) = t (i + 1) := by simp [t', Nat.succ_le_of_lt hik]
        have h2 : w' (i + 1) = w (i + 1) := by simp [w', Nat.succ_le_of_lt hik]
        have h3 : w' i = w i := by simp [w', le_of_lt hik]
        rw [h1, h2, h3]
        exact hjump i (lt_trans hik hklt)
      · have hieq : i = k := by omega
        subst hieq
        simp only [w', t', show ¬ (k + 1 ≤ k) by omega, le_rfl, ↓reduceIte, le_rfl]

/-- Unit-horizon initialization (`T = 1`): every closed simply connected smooth 3-manifold
admits an initial width `a ≥ 0` together with either a smooth immersion `𝕊³ → M` or a
nonnegative piecewise-continuous width trajectory on `[0, 1]` starting at `a`. -/
def H1 : Prop :=
  let Φ := fun (w : ℝ → ℝ) (t : ℝ) =>
    w t * (4 * t + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * t + 1) ^ (1 / 4 : ℝ)
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M],
    ∃ a : ℝ, 0 ≤ a ∧
      ((∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
          ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) ∨
        ∃ (n : ℕ) (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ),
          t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧ w 0 0 = a ∧ 0 ≤ w n (t n) ∧
          (∀ i < n, ∀ x ∈ Icc (t i) (t (i + 1)), 0 ≤ w i x) ∧
          (∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1)))) ∧
          (∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
            ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w i) y - Φ (w i) x) < r) ∧
          (∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1))))

/-- Integer-horizon continuation (`N ≥ 2`): whenever a closed simply connected smooth
3-manifold admits a nonnegative width trajectory on `[0, 1]` starting at `a ≥ 0`, for every
integer horizon `N ≥ 2` it admits either a smooth immersion `𝕊³ → M` or a nonnegative width
trajectory on `[0, N]` starting at `a`. -/
def H2 : Prop :=
  let Φ := fun (w : ℝ → ℝ) (t : ℝ) =>
    w t * (4 * t + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * t + 1) ^ (1 / 4 : ℝ)
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ^3) M]
    [CompactSpace M] [SecondCountableTopology M] [IsManifold (𝓡 3) ∞ M]
    [SimplyConnectedSpace M] (a : ℝ), 0 ≤ a →
    (∃ (n : ℕ) (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ),
      t 0 = 0 ∧ t n = 1 ∧ Monotone t ∧ w 0 0 = a ∧ 0 ≤ w n (t n) ∧
      (∀ i < n, ∀ x ∈ Icc (t i) (t (i + 1)), 0 ≤ w i x) ∧
      (∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1)))) ∧
      (∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
        ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w i) y - Φ (w i) x) < r) ∧
      (∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1)))) →
    ∀ N : ℕ, 2 ≤ N →
      (∃ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
        ContMDiff (𝓡 3) (𝓡 3) ∞ f ∧ ∀ x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x)) ∨
      ∃ (n : ℕ) (t : ℕ → ℝ) (w : ℕ → ℝ → ℝ),
        t 0 = 0 ∧ t n = (N : ℝ) ∧ Monotone t ∧ w 0 0 = a ∧ 0 ≤ w n (t n) ∧
        (∀ i < n, ∀ x ∈ Icc (t i) (t (i + 1)), 0 ≤ w i x) ∧
        (∀ i < n, ContinuousOn (w i) (Icc (t i) (t (i + 1)))) ∧
        (∀ i < n, ∀ x ∈ Ico (t i) (t (i + 1)), ∀ r > 0,
          ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (Φ (w i) y - Φ (w i) x) < r) ∧
        (∀ i < n, w (i + 1) (t (i + 1)) ≤ w i (t (i + 1)))

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2.H2 := by
  intro hinit hcont M _ _ _ _ _ _ _
  obtain ⟨a, ha, hstep1⟩ := hinit M
  refine ⟨a, ha, fun T hT => ?_⟩
  rcases hstep1 with himm | htraj1
  · exact Or.inl himm
  · by_cases hT0 : T = 0
    · subst hT0
      exact Or.inr (traj_zero a ha)
    · by_cases hT1 : T ≤ 1
      · obtain ⟨n, t, w, ht0, htn, hmono, hw0, hwn, hnn, hc, hd, hj⟩ := htraj1
        exact Or.inr (truncate_traj hT hT1 ht0 htn hmono hw0 hwn hnn hc hd hj)
      · have hN2 : 2 ≤ max 2 (Nat.ceil T) := le_max_left _ _
        have hTN : T ≤ ((max 2 (Nat.ceil T) : ℕ) : ℝ) := by
          have h1 : T ≤ (Nat.ceil T : ℝ) := Nat.le_ceil T
          have h2 : (Nat.ceil T : ℝ) ≤ ((max 2 (Nat.ceil T) : ℕ) : ℝ) := by
            exact_mod_cast le_max_right 2 (Nat.ceil T)
          exact h1.trans h2
        rcases hcont M a ha htraj1 (max 2 (Nat.ceil T)) hN2 with himm | htrajN
        · exact Or.inl himm
        · obtain ⟨n, t, w, ht0, htn, hmono, hw0, hwn, hnn, hc, hd, hj⟩ := htrajN
          exact Or.inr (truncate_traj hT hTN ht0 htn hmono hw0 hwn hnn hc hd hj)

end OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2_H2_R1
