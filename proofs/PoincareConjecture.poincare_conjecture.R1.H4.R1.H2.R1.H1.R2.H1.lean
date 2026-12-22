import OMAReductions.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2

/-!
Retains @minimumnz's scalar comparison proof from open-math-agents PR #11004.
Uses the Mathlib constant-barrier comparison as in @Salofe's pending PR #11192.
This proves only the registered finite-trace scalar bound.
-/

open Filter Set Real
open scoped Topology

private lemma q1 {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc a b))
    (hdini : ∀ x ∈ Ico a b, ∀ r > 0, ∃ᶠ y in 𝓝[>] x, (y - x)⁻¹ * (f y - f x) < r) :
    f b ≤ f a := by
  exact image_le_of_liminf_slope_right_le_deriv_boundary hcont
    (B := fun _ => f a) (B' := fun _ => 0) le_rfl continuousOn_const
    (fun x _ => hasDerivWithinAt_const x _ (f a))
    (by simpa only [slope, vsub_eq_sub, smul_eq_mul] using hdini) ⟨hab, le_rfl⟩

theorem OMA.solution :
    OMA.R_PoincareConjecture_poincare_conjecture_R1_H4_R1_H2_R1_H1_R2.H1 := by
  intro n t w z18 z6 z11 z12 z13 z32 z25
  let Φ : (ℝ → ℝ) → ℝ → ℝ := fun u s =>
    u s * (4 * s + 1) ^ (-(3 / 4) : ℝ) + 2 * Real.pi * (4 * s + 1) ^ (1 / 4 : ℝ)
  have z1 : ∀ k : ℕ, 0 ≤ t k := fun k => z18 ▸ z6 (Nat.zero_le k)
  have z16 : ∀ i < n, Φ (w (i + 1)) (t (i + 1)) ≤ Φ (w i) (t i) := by
    intro i hi
    have z24 : 0 ≤ t i := z1 i
    have z30 : 0 ≤ t (i + 1) := z1 (i + 1)
    have z21 : t i ≤ t (i + 1) := z6 (Nat.le_succ i)
    have z3 : ContinuousOn (Φ (w i)) (Icc (t i) (t (i + 1))) := by
      have z9 : ContinuousOn (fun s : ℝ => 4 * s + 1) (Icc (t i) (t (i + 1))) :=
        (continuousOn_const.mul continuousOn_id).add continuousOn_const
      have z17 : ∀ s ∈ Icc (t i) (t (i + 1)), (4 * s + 1 : ℝ) ≠ 0 := by
        intro s hs
        have : 0 ≤ s := z24.trans hs.1
        linarith
      have z22 : ContinuousOn (fun s : ℝ => (4 * s + 1) ^ (-(3 / 4) : ℝ)) (Icc (t i) (t (i + 1))) :=
        z9.rpow_const fun s hs => Or.inl (z17 s hs)
      have z23 : ContinuousOn (fun s : ℝ => (4 * s + 1) ^ (1 / 4 : ℝ)) (Icc (t i) (t (i + 1))) :=
        z9.rpow_const fun s hs => Or.inl (z17 s hs)
      exact ((z11 i hi).mul z22).add (continuousOn_const.mul z23)
    have z19 : Φ (w i) (t (i + 1)) ≤ Φ (w i) (t i) :=
      q1 z21 z3 (z12 i hi)
    have z28 : 0 ≤ (4 * t (i + 1) + 1) ^ (-(3 / 4) : ℝ) :=
      rpow_nonneg (by linarith) _
    have hj : Φ (w (i + 1)) (t (i + 1)) ≤ Φ (w i) (t (i + 1)) := by
      dsimp [Φ]
      gcongr
      exact z13 i hi
    exact hj.trans z19
  have z20 : ∀ k ≤ n, Φ (w k) (t k) ≤ Φ (w 0) (t 0) := by
    intro k hk
    induction k with
    | zero => exact le_rfl
    | succ m ih =>
      exact (z16 m (by omega)).trans (ih (by omega))
  have z4 : Φ (w n) (t n) ≤ Φ (w 0) (t 0) := z20 n le_rfl
  have z10 : Φ (w 0) (t 0) = w 0 0 + 2 * Real.pi := by
    dsimp [Φ]
    rw [z18]
    norm_num
  have z31 : 0 ≤ t n := z1 n
  have z0 : 0 < 4 * t n + 1 := by linarith
  have z5 : 0 ≤ w n (t n) * (4 * t n + 1) ^ (-(3 / 4) : ℝ) :=
    mul_nonneg z25 (rpow_nonneg z0.le _)
  have z7 : 2 * Real.pi * (4 * t n + 1) ^ (1 / 4 : ℝ) ≤ w 0 0 + 2 * Real.pi := by
    dsimp [Φ] at z4
    linarith [z4, z10, z5]
  have z2 : 0 < 2 * Real.pi := by positivity
  have z8 : (4 * t n + 1) ^ (1 / 4 : ℝ) ≤ 1 + w 0 0 / (2 * Real.pi) := by
    have z26 := div_le_div_of_nonneg_right z7 z2.le
    have z27 : 2 * Real.pi * (4 * t n + 1) ^ (1 / 4 : ℝ) / (2 * Real.pi) =
        (4 * t n + 1) ^ (1 / 4 : ℝ) := by
      field_simp [z2.ne']
    have z29 : (w 0 0 + 2 * Real.pi) / (2 * Real.pi) = 1 + w 0 0 / (2 * Real.pi) := by
      field_simp [z2.ne']
      ring
    linarith
  have z15 : ((4 * t n + 1) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (1 + w 0 0 / (2 * Real.pi)) ^ (4 : ℕ) :=
    pow_le_pow_left₀ (rpow_nonneg z0.le _) z8 4
  have z14 : ((4 * t n + 1) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = 4 * t n + 1 := by
    rw [← rpow_natCast, ← rpow_mul z0.le]
    norm_num
  rw [z14] at z15
  linarith
