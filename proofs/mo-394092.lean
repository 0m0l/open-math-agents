import OMAStatements.S_mo_394092
import Mathlib

open OMA.S_mo_394092

private lemma skew3_add (x y : Fin 3 → ℝ) : skew3 (x + y) = skew3 x + skew3 y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skew3] <;> ring

private lemma skew3_sub (x y : Fin 3 → ℝ) : skew3 (x - y) = skew3 x - skew3 y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skew3] <;> ring

private lemma skew3_smul (a : ℝ) (x : Fin 3 → ℝ) : skew3 (a • x) = a • skew3 x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skew3]

private lemma skew3_cross (x y : Fin 3 → ℝ) :
    skew3 (cross x y) = skew3 x * skew3 y - skew3 y * skew3 x := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [skew3, cross] <;> ring

private lemma gavrilov3_so3_smul (t : ℝ) (v u : Fin 3 → ℝ) :
    gavrilov3 curvSO3 (t • v) (t • u) =
      t • (v + u) + t ^ 3 • ((1 / 6 : ℝ) • curvSO3 u v v + (1 / 3 : ℝ) • curvSO3 u v u) := by
  funext i; fin_cases i <;>
    simp [gavrilov3, curvSO3, cross, Pi.smul_apply, smul_eq_mul] <;>
    simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
      Fin.succ_zero_eq_one, show Fin.succ (1 : Fin 2) = (2 : Fin 3) from rfl] <;>
    ring

private lemma bch_algebra_identity (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    let B2 := -(1 / 2 : ℝ) • (A * B - B * A)
    let B3 := (1 / 8 : ℝ) • (A * (A * B - B * A) - (A * B - B * A) * A)
    let C3 := -(1 / 24 : ℝ) • (A * (A * B - B * A) - (A * B - B * A) * A) -
              (1 / 12 : ℝ) • (B * (A * B - B * A) - (A * B - B * A) * B)
    ∃ Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 : Matrix (Fin 3) (Fin 3) ℝ, ∀ t : ℝ,
      exp3 (t • A) * exp3 (t • B + t ^ 2 • B2 + t ^ 3 • B3) -
      exp3 (t • (A + B) + t ^ 3 • C3) =
      t ^ 4 • (Q0 + t • Q1 + t ^ 2 • Q2 + t ^ 3 • Q3 + t ^ 4 • Q4 +
               t ^ 5 • Q5 + t ^ 6 • Q6 + t ^ 7 • Q7 + t ^ 8 • Q8) := by
  intro B2 B3 C3
  let S2 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (B * B)
  let S3 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (B * B2 + B2 * B)
  let S4 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (B2 * B2 + B * B3 + B3 * B)
  let S5 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (B2 * B3 + B3 * B2)
  let S6 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (B3 * B3)
  let T3 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 6 : ℝ) • (B * B * B)
  let T4 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 6 : ℝ) • (B * B * B2 + B * B2 * B + B2 * B * B)
  let T5 : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 6 : ℝ) • (B * B * B3 + B * B3 * B + B3 * B * B + B * B2 * B2 + B2 * B * B2 + B2 * B2 * B)
  let T6 : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 6 : ℝ) • (B2 * B2 * B2 + B * B2 * B3 + B * B3 * B2 + B2 * B * B3 + B2 * B3 * B + B3 * B * B2 + B3 * B2 * B)
  let T7 : Matrix (Fin 3) (Fin 3) ℝ :=
    (1 / 6 : ℝ) • (B2 * B2 * B3 + B2 * B3 * B2 + B3 * B2 * B2 + B * B3 * B3 + B3 * B * B3 + B3 * B3 * B)
  let T8 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 6 : ℝ) • (B2 * B3 * B3 + B3 * B2 * B3 + B3 * B3 * B2)
  let T9 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 6 : ℝ) • (B3 * B3 * B3)
  let A2 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 2 : ℝ) • (A * A)
  let A3 : Matrix (Fin 3) (Fin 3) ℝ := (1 / 6 : ℝ) • (A * A * A)
  let U : Matrix (Fin 3) (Fin 3) ℝ := A + B
  let L2 := S2
  let L3 := B3 + S3 + T3
  let L4 := S4 + T4
  let L5 := S5 + T5
  let L6 := S6 + T6
  let L7 := T7
  let L8 := T8
  let L9 := T9
  let Q0 := A2 * L2 + A2 * B2 + A * L3 + A3 * B + L4 - (1 / 2 : ℝ) • (U * C3 + C3 * U)
  let Q1 := A2 * L3 + A * L4 + A3 * (B2 + L2) + L5 -
    (1 / 6 : ℝ) • (U * U * C3 + U * C3 * U + C3 * U * U)
  let Q2 := A2 * L4 + A * L5 + A3 * L3 + L6 - (1 / 2 : ℝ) • (C3 * C3)
  let Q3 := A2 * L5 + A * L6 + A3 * L4 + L7 -
    (1 / 6 : ℝ) • (U * C3 * C3 + C3 * U * C3 + C3 * C3 * U)
  let Q4 := A2 * L6 + A * L7 + A3 * L5 + L8
  let Q5 := A2 * L7 + A * L8 + A3 * L6 + L9 - (1 / 6 : ℝ) • (C3 * C3 * C3)
  let Q6 := A2 * L8 + A * L9 + A3 * L7
  let Q7 := A2 * L9 + A3 * L8
  let Q8 := A3 * L9
  refine ⟨Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, fun t => ?_⟩
  have hY2 : (t • B + t ^ 2 • B2 + t ^ 3 • B3) * (t • B + t ^ 2 • B2 + t ^ 3 • B3) =
      t ^ 2 • (B * B) + t ^ 3 • (B * B2 + B2 * B) + t ^ 4 • (B2 * B2 + B * B3 + B3 * B) +
      t ^ 5 • (B2 * B3 + B3 * B2) + t ^ 6 • (B3 * B3) := by
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
    module
  have hY3 : (t • B + t ^ 2 • B2 + t ^ 3 • B3) * (t • B + t ^ 2 • B2 + t ^ 3 • B3) *
        (t • B + t ^ 2 • B2 + t ^ 3 • B3) =
      t ^ 3 • (B * B * B) + t ^ 4 • (B * B * B2 + B * B2 * B + B2 * B * B) +
      t ^ 5 • (B * B * B3 + B * B3 * B + B3 * B * B + B * B2 * B2 + B2 * B * B2 + B2 * B2 * B) +
      t ^ 6 • (B2 * B2 * B2 + B * B2 * B3 + B * B3 * B2 + B2 * B * B3 + B2 * B3 * B + B3 * B * B2 + B3 * B2 * B) +
      t ^ 7 • (B2 * B2 * B3 + B2 * B3 * B2 + B3 * B2 * B2 + B * B3 * B3 + B3 * B * B3 + B3 * B3 * B) +
      t ^ 8 • (B2 * B3 * B3 + B3 * B2 * B3 + B3 * B3 * B2) + t ^ 9 • (B3 * B3 * B3) := by
    rw [hY2]
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_assoc]
    module
  have hR_exp : exp3 (t • U + t ^ 3 • C3) =
      1 + t • U + t ^ 2 • ((1 / 2 : ℝ) • (U * U)) +
      t ^ 3 • ((1 / 6 : ℝ) • (U * U * U) + C3) +
      t ^ 4 • ((1 / 2 : ℝ) • (U * C3 + C3 * U)) +
      t ^ 5 • ((1 / 6 : ℝ) • (U * U * C3 + U * C3 * U + C3 * U * U)) +
      t ^ 6 • ((1 / 2 : ℝ) • (C3 * C3)) +
      t ^ 7 • ((1 / 6 : ℝ) • (U * C3 * C3 + C3 * U * C3 + C3 * C3 * U)) +
      t ^ 9 • ((1 / 6 : ℝ) • (C3 * C3 * C3)) := by
    unfold exp3
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul, mul_assoc]
    module
  have hL_exp : exp3 (t • A) * exp3 (t • B + t ^ 2 • B2 + t ^ 3 • B3) =
      1 + t • U + t ^ 2 • (A2 + A * B + B2 + L2) +
      t ^ 3 • (A3 + A2 * B + A * (B2 + L2) + L3) +
      t ^ 4 • (A2 * L2 + A2 * B2 + A * L3 + A3 * B + L4) +
      t ^ 5 • (A2 * L3 + A * L4 + A3 * (B2 + L2) + L5) +
      t ^ 6 • (A2 * L4 + A * L5 + A3 * L3 + L6) +
      t ^ 7 • (A2 * L5 + A * L6 + A3 * L4 + L7) +
      t ^ 8 • (A2 * L6 + A * L7 + A3 * L5 + L8) +
      t ^ 9 • (A2 * L7 + A * L8 + A3 * L6 + L9) +
      t ^ 10 • Q6 + t ^ 11 • Q7 + t ^ 12 • Q8 := by
    have hYexp : exp3 (t • B + t ^ 2 • B2 + t ^ 3 • B3) =
        1 + t • B + t ^ 2 • (B2 + L2) + t ^ 3 • L3 + t ^ 4 • L4 + t ^ 5 • L5 +
        t ^ 6 • L6 + t ^ 7 • L7 + t ^ 8 • L8 + t ^ 9 • L9 := by
      unfold exp3; rw [hY3, hY2]
      dsimp only [L2, L3, L4, L5, L6, L7, L8, L9, S2, S3, S4, S5, S6, T3, T4, T5, T6, T7, T8, T9]
      simp only [smul_add, smul_smul]
      module
    have hXexp : exp3 (t • A) = 1 + t • A + t ^ 2 • A2 + t ^ 3 • A3 := by
      unfold exp3; dsimp only [A2, A3]
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; module
    rw [hXexp, hYexp]
    dsimp only [U, Q6, Q7, Q8]
    simp only [mul_add, add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul,
      Matrix.one_mul, Matrix.mul_one]
    module
  have h_deg2 : A2 + A * B + B2 + L2 = (1 / 2 : ℝ) • (U * U) := by
    dsimp only [A2, B2, L2, S2, U]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul]; module
  have h_deg3 : A3 + A2 * B + A * (B2 + L2) + L3 = (1 / 6 : ℝ) • (U * U * U) + C3 := by
    dsimp only [A3, A2, B2, B3, L2, L3, S2, S3, T3, C3, U]
    simp only [mul_add, add_mul, mul_sub, sub_mul, Matrix.smul_mul, Matrix.mul_smul, mul_assoc]; module
  rw [hL_exp, hR_exp, h_deg2, h_deg3]
  dsimp only [Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8]
  module

theorem OMA.solution : type_of% @OMA.S_mo_394092.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Abstract Gavrilov skew-symmetry and parallelogram gap
    intro V _ _ R dR hR_skew hR_neg hR_add hR_diag hR_z3 hR_z1 hdR_skew
    have hR_z2 : ∀ u w, R u 0 w = 0 := fun u w => by rw [hR_skew, hR_z1, neg_zero]
    have hR_anti_diag : ∀ v w, R (-v) v w = 0 := fun v w => by
      rw [hR_neg, hR_diag, neg_zero]
    refine ⟨?_, ?_, ?_⟩
    · intro v u
      simp only [gavrilov3, hR_skew u v, hR_add u v u v, smul_neg]
      module
    · intro v
      refine ⟨?_, ?_, ?_⟩
      · simp only [gavrilov3, hR_anti_diag, smul_zero, add_zero, add_neg_cancel]
      · simp only [gavrilov3, hR_z1, smul_zero, add_zero]
      · simp only [gavrilov3, hR_z2, smul_zero, add_zero, zero_add]
    · intro v u
      simp only [gavrilov4, gavrilov3, hR_skew u v, hdR_skew _ u v, hR_add u v u v, smul_neg]
      module
  · -- (2) Curvature properties on 𝔰𝔬(3)
    intro u v w z
    refine ⟨?_, ?_, ?_⟩ <;>
    · first
      | (funext i; fin_cases i <;> simp [curvSO3, cross] <;> ring)
      | (simp [curvSO3, cross, inner3]; ring)
  · -- (3) Exact BCH derivation of Gavrilov's formula in 𝔰𝔬(3)
    intro v u
    funext i; fin_cases i <;> simp [pt3, gavrilov3, curvSO3, cross] <;> ring
  · -- (4) Lie algebra isomorphism skew3 : ℝ³ ≃ 𝔰𝔬(3)
    intro x y
    refine ⟨skew3_cross x y, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [skew3]
  · -- (5) Exact O(t⁴) (hence o(t³)) agreement of matrix double exponential on SO(3)
    intro v u i j LHS RHS
    let A := skew3 v
    let B := skew3 u
    have hAB : skew3 (cross v u) = A * B - B * A := skew3_cross v u
    have hAAB : skew3 (cross v (cross v u)) = A * (A * B - B * A) - (A * B - B * A) * A := by
      rw [skew3_cross, hAB]
    have hBAB : skew3 (cross u (cross v u)) = B * (A * B - B * A) - (A * B - B * A) * B := by
      rw [skew3_cross, hAB]
    have hLHS_eq : ∀ t : ℝ, LHS t =
        exp3 (t • A) * exp3 (t • B + t ^ 2 • (-(1 / 2 : ℝ) • (A * B - B * A)) +
          t ^ 3 • ((1 / 8 : ℝ) • (A * (A * B - B * A) - (A * B - B * A) * A))) := fun t => by
      dsimp only [LHS]
      congr 2
      rw [skew3_add, skew3_sub, skew3_smul, skew3_smul, skew3_smul, hAB, hAAB]
      simp only [smul_smul]; congr 1
      · congr 1; ring_nf; module
      · congr 1; ring
    have hRHS_eq : ∀ t : ℝ, RHS t =
        exp3 (t • (A + B) + t ^ 3 •
          (-(1 / 24 : ℝ) • (A * (A * B - B * A) - (A * B - B * A) * A) -
           (1 / 12 : ℝ) • (B * (A * B - B * A) - (A * B - B * A) * B))) := fun t => by
      dsimp only [RHS]
      rw [gavrilov3_so3_smul]
      congr 1
      rw [skew3_add, skew3_smul, skew3_add, skew3_smul, skew3_add, skew3_smul, skew3_smul]
      -- simplify curvSO3 u v w = -(1/4) cross (cross u v) w
      have hc1 : curvSO3 u v v = -(1 / 4 : ℝ) • cross v (cross v u) := by
        funext k; fin_cases k <;> simp [curvSO3, cross] <;> ring
      have hc2 : curvSO3 u v u = -(1 / 4 : ℝ) • cross u (cross v u) := by
        funext k; fin_cases k <;> simp [curvSO3, cross] <;> ring
      rw [hc1, hc2, skew3_smul, skew3_smul, hAAB, hBAB]
      module
    -- Express (LHS t - RHS t) i j = t ^ 4 * q(t) where q is continuous (a polynomial in t)!
    have hpoly : ∃ c : Fin 9 → ℝ, ∀ t : ℝ,
        LHS t i j - RHS t i j = t ^ 4 * ∑ k : Fin 9, c k * t ^ (k : ℕ) := by
      obtain ⟨Q0, Q1, Q2, Q3, Q4, Q5, Q6, Q7, Q8, hQ⟩ := bch_algebra_identity A B
      refine ⟨![Q0 i j, Q1 i j, Q2 i j, Q3 i j, Q4 i j, Q5 i j, Q6 i j, Q7 i j, Q8 i j], fun t => ?_⟩
      have ht := congrFun (congrFun (hQ t) i) j
      rw [← hLHS_eq t, ← hRHS_eq t] at ht
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at ht
      rw [ht]
      congr 1
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
          Fin.sum_univ_one]
      simp only [Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ]
      ring
    obtain ⟨c, hc⟩ := hpoly
    have hev : (fun t : ℝ => (LHS t i j - RHS t i j) / t ^ 3) =ᶠ[nhdsWithin 0 {0}ᶜ]
        fun t : ℝ => t * ∑ k : Fin 9, c k * t ^ (k : ℕ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [hc t]
      have hne : t ≠ 0 := ht
      field_simp [hne]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hcont : Continuous (fun t : ℝ => t * ∑ k : Fin 9, c k * t ^ (k : ℕ)) :=
      continuous_id'.mul (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_pow _))
    have ht : Filter.Tendsto (fun t : ℝ => t * ∑ k : Fin 9, c k * t ^ (k : ℕ))
        (nhdsWithin 0 {0}ᶜ) (nhds ((0 : ℝ) * ∑ k : Fin 9, c k * (0 : ℝ) ^ (k : ℕ))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul] using ht
  · -- (6) Torsion analogue via un-transported BCH
    intro v u
    constructor <;> (funext i; fin_cases i <;> simp [bch3, gavrilov3, curvSO3, cross] <;> ring)
