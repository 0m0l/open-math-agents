import OMAStatements.S_mo_320359
import Mathlib

/-!
Proof of `OMA.S_mo_320359.main` (explicit contact form on `S¹ × S²` with non-torsion first Chern
class `±2`, from comment [0] of https://mathoverflow.net/q/320359).
-/

namespace MO320359Aux

open Real

private def dot3 (a b : Fin 4 → ℝ) : ℝ := a 1 * b 1 + a 2 * b 2 + a 3 * b 3
private def det3 (a b c : Fin 4 → ℝ) : ℝ :=
  a 1 * (b 2 * c 3 - b 3 * c 2) +
  a 2 * (b 3 * c 1 - b 1 * c 3) +
  a 3 * (b 1 * c 2 - b 2 * c 1)
private def dot4 (a b : Fin 4 → ℝ) : ℝ := a 0 * b 0 + dot3 a b

private noncomputable def α (q v : Fin 4 → ℝ) : ℝ :=
  (1 - 3 * q 3 ^ 2) * v 0 + √6 * q 3 * (q 1 * v 2 - q 2 * v 1)

private noncomputable def dα (q u v : Fin 4 → ℝ) : ℝ :=
  -6 * q 3 * (u 3 * v 0 - v 3 * u 0) +
  √6 * (u 3 * (q 1 * v 2 - q 2 * v 1) - v 3 * (q 1 * u 2 - q 2 * u 1)) +
  2 * √6 * q 3 * (u 1 * v 2 - v 1 * u 2)

private noncomputable def rr (q : Fin 4 → ℝ) : ℝ := √(1 + 3 * q 3 ^ 4)
private noncomputable def aa (q : Fin 4 → ℝ) : ℝ := 1 - 3 * q 3 ^ 2
private noncomputable def bb (q : Fin 4 → ℝ) : ℝ := √6 * q 3

private noncomputable def u1 (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let ρ := √(1 - q 3 ^ 2)
  ![0, q 1 * q 3 / ρ, q 2 * q 3 / ρ, -ρ]

private noncomputable def u2 (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let ρ := √(1 - q 3 ^ 2)
  let r := rr q
  ![-bb q * ρ / r, -aa q * q 2 / (ρ * r), aa q * q 1 / (ρ * r), 0]

private noncomputable def f1p (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if q 3 = 1 then ![0, 1, 0, 0]
  else
    let ρ := √(1 - q 3 ^ 2)
    (q 1 / ρ) • u1 q + (q 2 / ρ) • u2 q

private noncomputable def f2p (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if q 3 = 1 then ![0, 0, -1, 0]
  else
    let ρ := √(1 - q 3 ^ 2)
    (-(q 2 / ρ)) • u1 q + (q 1 / ρ) • u2 q

private noncomputable def f1m (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if q 3 = -1 then ![0, -1, 0, 0]
  else
    let ρ := √(1 - q 3 ^ 2)
    (q 1 / ρ) • u1 q - (q 2 / ρ) • u2 q

private noncomputable def f2m (q : Fin 4 → ℝ) : Fin 4 → ℝ :=
  if q 3 = -1 then ![0, 0, -1, 0]
  else
    let ρ := √(1 - q 3 ^ 2)
    (q 2 / ρ) • u1 q + (q 1 / ρ) • u2 q

private lemma rr_pos (q : Fin 4 → ℝ) : 0 < rr q :=
  sqrt_pos.mpr (by positivity)

private lemma rr_sq (q : Fin 4 → ℝ) : rr q ^ 2 = 1 + 3 * q 3 ^ 4 :=
  sq_sqrt (by positivity)

private lemma ab_sq (q : Fin 4 → ℝ) : aa q ^ 2 + bb q ^ 2 * (1 - q 3 ^ 2) = rr q ^ 2 := by
  have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
  rw [rr_sq, aa, bb]
  linear_combination (q 3 ^ 2 * (1 - q 3 ^ 2)) * h6

private lemma rho_sq {q : Fin 4 → ℝ} (hq : dot3 q q = 1) :
    √(1 - q 3 ^ 2) ^ 2 = q 1 ^ 2 + q 2 ^ 2 := by
  have h1 : q 1 ^ 2 + q 2 ^ 2 = 1 - q 3 ^ 2 := by
    simp only [dot3] at hq; linarith
  rw [sq_sqrt (by linarith [sq_nonneg (q 1), sq_nonneg (q 2)]), h1]

private lemma rho_pos {q : Fin 4 → ℝ} (hq : dot3 q q = 1) (h1 : q 3 ≠ 1) (h2 : q 3 ≠ -1) :
    0 < √(1 - q 3 ^ 2) := by
  have hlt : q 3 ^ 2 < 1 := by
    have hle : q 3 ^ 2 ≤ 1 := by
      simp only [dot3] at hq; linarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    refine lt_of_le_of_ne hle fun heq => ?_
    rcases sq_eq_one_iff.mp heq with h | h <;> contradiction
  exact sqrt_pos.mpr (by linarith)

/-- Algebraic closed form of `f1p` avoiding division by `ρ`. -/
private lemma f1p_eq_alg {q : Fin 4 → ℝ} (hq : dot3 q q = 1) (h0 : 0 ≤ q 3) :
    f1p q =
      ![-bb q * q 2 / rr q,
        q 3 - (if q 3 = 1 then 0 else (q 3 + aa q / rr q) * q 2 ^ 2 / (1 - q 3 ^ 2)),
        if q 3 = 1 then 0 else (q 3 + aa q / rr q) * q 1 * q 2 / (1 - q 3 ^ 2),
        -q 1] := by
  by_cases hz : q 3 = 1
  · have hxy : q 1 = 0 ∧ q 2 = 0 := by
      simp only [dot3] at hq; rw [hz] at hq
      constructor <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    simp only [f1p, if_pos hz, hxy.1, hxy.2, hz]
    ext i; fin_cases i <;> simp
  · have hm : q 3 ≠ -1 := by linarith
    have hρ : 0 < √(1 - q 3 ^ 2) := rho_pos hq hz hm
    have hρ2 : √(1 - q 3 ^ 2) ^ 2 = 1 - q 3 ^ 2 :=
      sq_sqrt (by simp only [dot3] at hq; linarith [sq_nonneg (q 1), sq_nonneg (q 2)])
    have hxy : q 1 ^ 2 + q 2 ^ 2 = 1 - q 3 ^ 2 := by
      simp only [dot3] at hq; linarith
    have h1z : 1 - q 3 ^ 2 ≠ 0 := by nlinarith [hρ, hρ2]
    have hr : rr q ≠ 0 := (rr_pos q).ne'
    simp only [f1p, if_neg hz, u1, u2]
    ext i; fin_cases i
    · simp; field_simp [hρ.ne', hr]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        Matrix.head_cons]
      have hd : q 1 / √(1 - q 3 ^ 2) * (q 1 * q 3 / √(1 - q 3 ^ 2)) +
          q 2 / √(1 - q 3 ^ 2) * (-aa q * q 2 / (√(1 - q 3 ^ 2) * rr q)) =
          (q 3 * (q 1 ^ 2 + q 2 ^ 2) - (q 3 + aa q / rr q) * q 2 ^ 2) / (1 - q 3 ^ 2) := by
        field_simp [hρ.ne', hr, h1z]
        rw [hρ2]; ring
      change q 1 / √(1 - q 3 ^ 2) * (q 1 * q 3 / √(1 - q 3 ^ 2)) +
          q 2 / √(1 - q 3 ^ 2) * (-aa q * q 2 / (√(1 - q 3 ^ 2) * rr q)) =
          q 3 - (q 3 + aa q / rr q) * q 2 ^ 2 / (1 - q 3 ^ 2)
      rw [hd, hxy]; field_simp [h1z]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val, Matrix.head_cons]
      change q 1 / √(1 - q 3 ^ 2) * (q 2 * q 3 / √(1 - q 3 ^ 2)) +
          q 2 / √(1 - q 3 ^ 2) * (aa q * q 1 / (√(1 - q 3 ^ 2) * rr q)) =
          (q 3 + aa q / rr q) * q 1 * q 2 / (1 - q 3 ^ 2)
      field_simp [hρ.ne', hr, h1z]
      rw [hρ2]
    · simp; field_simp [hρ.ne']

private lemma f2p_eq_alg {q : Fin 4 → ℝ} (hq : dot3 q q = 1) (h0 : 0 ≤ q 3) :
    f2p q =
      ![-bb q * q 1 / rr q,
        if q 3 = 1 then 0 else -(q 3 + aa q / rr q) * q 1 * q 2 / (1 - q 3 ^ 2),
        -q 3 + (if q 3 = 1 then 0 else (q 3 + aa q / rr q) * q 1 ^ 2 / (1 - q 3 ^ 2)),
        q 2] := by
  by_cases hz : q 3 = 1
  · have hxy : q 1 = 0 ∧ q 2 = 0 := by
      simp only [dot3] at hq; rw [hz] at hq
      constructor <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    simp only [f2p, if_pos hz, hxy.1, hxy.2, hz]
    ext i; fin_cases i <;> simp
  · have hm : q 3 ≠ -1 := by linarith
    have hρ : 0 < √(1 - q 3 ^ 2) := rho_pos hq hz hm
    have hρ2 : √(1 - q 3 ^ 2) ^ 2 = 1 - q 3 ^ 2 :=
      sq_sqrt (by simp only [dot3] at hq; linarith [sq_nonneg (q 1), sq_nonneg (q 2)])
    have hxy : q 1 ^ 2 + q 2 ^ 2 = 1 - q 3 ^ 2 := by
      simp only [dot3] at hq; linarith
    have h1z : 1 - q 3 ^ 2 ≠ 0 := by nlinarith [hρ, hρ2]
    have hr : rr q ≠ 0 := (rr_pos q).ne'
    simp only [f2p, if_neg hz, u1, u2]
    ext i; fin_cases i
    · simp; field_simp [hρ.ne', hr]
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
      change -(q 2 / √(1 - q 3 ^ 2)) * (q 1 * q 3 / √(1 - q 3 ^ 2)) +
          q 1 / √(1 - q 3 ^ 2) * (-aa q * q 2 / (√(1 - q 3 ^ 2) * rr q)) =
          -(q 3 + aa q / rr q) * q 1 * q 2 / (1 - q 3 ^ 2)
      field_simp [hρ.ne', hr, h1z]
      rw [hρ2]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Matrix.cons_val, Matrix.head_cons]
      change -(q 2 / √(1 - q 3 ^ 2)) * (q 2 * q 3 / √(1 - q 3 ^ 2)) +
          q 1 / √(1 - q 3 ^ 2) * (aa q * q 1 / (√(1 - q 3 ^ 2) * rr q)) =
          -q 3 + (q 3 + aa q / rr q) * q 1 ^ 2 / (1 - q 3 ^ 2)
      have hd : -(q 2 / √(1 - q 3 ^ 2)) * (q 2 * q 3 / √(1 - q 3 ^ 2)) +
          q 1 / √(1 - q 3 ^ 2) * (aa q * q 1 / (√(1 - q 3 ^ 2) * rr q)) =
          (-q 3 * (q 1 ^ 2 + q 2 ^ 2) + (q 3 + aa q / rr q) * q 1 ^ 2) / (1 - q 3 ^ 2) := by
        field_simp [hρ.ne', hr, h1z]
        rw [hρ2]; ring
      rw [hd, hxy]; field_simp [h1z]
    · simp; field_simp [hρ.ne']

/-- Key removable-singularity bound near `z = 1`: `|z + aa(z)/rr(z)| ≤ 3 (1 - z²)`. -/
private lemma bound_plus {q : Fin 4 → ℝ} (hq : dot3 q q = 1) (h0 : 0 ≤ q 3) (hz : q 3 ≠ 1) :
    |q 3 + aa q / rr q| ≤ 3 * (1 - q 3 ^ 2) := by
  have hr : 0 < rr q := rr_pos q
  have hle1 : q 3 ≤ 1 := by
    simp only [dot3] at hq; nlinarith [sq_nonneg (q 1), sq_nonneg (q 2), h0]
  have h1z : 0 < 1 - q 3 ^ 2 := by
    have hlt1 : q 3 < 1 := lt_of_le_of_ne hle1 hz
    nlinarith [h0, hlt1]
  have hr1 : 1 ≤ rr q := by
    calc (1 : ℝ) = √1 := by simp
      _ ≤ √(1 + 3 * q 3 ^ 4) := sqrt_le_sqrt (by nlinarith [sq_nonneg (q 3 ^ 2)])
  have hr_le : rr q ≤ 2 := by
    calc rr q = √(1 + 3 * q 3 ^ 4) := rfl
      _ ≤ √4 := sqrt_le_sqrt (by nlinarith [sq_nonneg (q 3), sq_nonneg (q 3 ^ 2 - 1)])
      _ = 2 := by norm_num
  have hnum : |q 3 * rr q + aa q| ≤ 3 * (1 - q 3 ^ 2) := by
    by_cases hbig : q 3 ^ 2 ≥ 1 / 2
    · have hz_ge : 1 / 2 ≤ q 3 := by nlinarith [h0, hbig]
      have hden_ge : 1 ≤ q 3 * rr q - aa q := by
        rw [aa]; nlinarith [hr1, hz_ge, hbig]
      have hden_pos : 0 < q 3 * rr q - aa q := by linarith
      have hden_ne : q 3 * rr q - aa q ≠ 0 := hden_pos.ne'
      have hdiff : (q 3 * rr q) ^ 2 - aa q ^ 2 = (1 - q 3 ^ 2) * (6 * q 3 ^ 2 - 3 * q 3 ^ 4 - 1) := by
        rw [mul_pow, rr_sq, aa]; ring
      have hfactor : |6 * q 3 ^ 2 - 3 * q 3 ^ 4 - 1| ≤ 2 := by
        rw [abs_le]
        constructor <;> nlinarith [sq_nonneg (q 3 ^ 2 - 1), hbig, hle1, h0]
      have heq : q 3 * rr q + aa q = ((q 3 * rr q) ^ 2 - aa q ^ 2) / (q 3 * rr q - aa q) := by
        field_simp [hden_ne]; ring
      rw [heq, hdiff, abs_div, abs_mul, abs_of_pos h1z, abs_of_pos hden_pos]
      calc (1 - q 3 ^ 2) * |6 * q 3 ^ 2 - 3 * q 3 ^ 4 - 1| / (q 3 * rr q - aa q)
          ≤ (1 - q 3 ^ 2) * 2 / 1 := by gcongr
        _ = 2 * (1 - q 3 ^ 2) := by ring
        _ ≤ 3 * (1 - q 3 ^ 2) := by linarith
    · rw [abs_le, aa]
      constructor <;> nlinarith [h0, hbig, hr_le, hr1, sq_nonneg (q 3)]
  have heq : q 3 + aa q / rr q = (q 3 * rr q + aa q) / rr q := by field_simp [hr.ne']
  rw [heq, abs_div, abs_of_pos hr]
  calc |q 3 * rr q + aa q| / rr q ≤ |q 3 * rr q + aa q| / 1 := by gcongr
    _ = |q 3 * rr q + aa q| := div_one _
    _ ≤ 3 * (1 - q 3 ^ 2) := hnum

/-- Symmetry reflection `S(t, x, y, z) = (-t, -x, y, -z)` converts `f1p, f2p` to `f1m, f2m`. -/
private lemma f1m_eq_neg_f1p {q : Fin 4 → ℝ} :
    f1m q = ![f1p ![q 0, -q 1, q 2, -q 3] 0,
              -(f1p ![q 0, -q 1, q 2, -q 3] 1),
              f1p ![q 0, -q 1, q 2, -q 3] 2,
              -(f1p ![q 0, -q 1, q 2, -q 3] 3)] := by
  by_cases hz : q 3 = -1
  · have hz' : -q 3 = 1 := by linarith
    ext i; fin_cases i <;> simp [f1m, f1p, hz, hz']
  · have hz' : -q 3 ≠ 1 := by intro h; apply hz; linarith
    ext i; fin_cases i <;>
      simp [f1m, f1p, hz, hz', u1, u2, aa, bb, rr] <;> ring

private lemma f2m_eq_f2p {q : Fin 4 → ℝ} :
    f2m q = ![f2p ![q 0, -q 1, q 2, -q 3] 0,
              -(f2p ![q 0, -q 1, q 2, -q 3] 1),
              f2p ![q 0, -q 1, q 2, -q 3] 2,
              -(f2p ![q 0, -q 1, q 2, -q 3] 3)] := by
  by_cases hz : q 3 = -1
  · have hz' : -q 3 = 1 := by linarith
    ext i; fin_cases i <;> simp [f2m, f2p, hz, hz']
  · have hz' : -q 3 ≠ 1 := by intro h; apply hz; linarith
    ext i; fin_cases i <;>
      simp [f2m, f2p, hz, hz', u1, u2, aa, bb, rr] <;> ring

private lemma cont_f1p : ContinuousOn f1p {q : Fin 4 → ℝ | dot3 q q = 1 ∧ 0 ≤ q 3} := by
  intro q ⟨hq, h0⟩
  by_cases hz : q 3 = 1
  · -- Prove continuity at the north pole using bound_plus!
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hxy : q 1 = 0 ∧ q 2 = 0 := by
      simp only [dot3] at hq; rw [hz] at hq
      constructor <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    refine ⟨min (ε / 10) 1, by positivity, fun p ⟨hp, hp0⟩ hdist => ?_⟩
    have hd : ∀ i : Fin 4, |p i - q i| < min (ε / 10) 1 := fun i => by
      have := dist_le_pi_dist p q i
      rw [Real.dist_eq] at this
      exact this.trans_lt hdist
    have h1 : |p 1| < ε / 10 := by simpa [hxy.1] using (hd 1).trans_le (min_le_left _ _)
    have h2 : |p 2| < ε / 10 := by simpa [hxy.2] using (hd 2).trans_le (min_le_left _ _)
    have h3 : |p 3 - 1| < ε / 10 := by simpa [hz] using (hd 3).trans_le (min_le_left _ _)
    have hp_val := f1p_eq_alg hp hp0
    have hq_val : f1p q = ![0, 1, 0, 0] := by simp [f1p, hz]
    rw [dist_pi_lt_iff hε]
    intro i
    rw [hp_val, hq_val, Real.dist_eq]
    have hrem_bd : ∀ a : ℝ, |a| ≤ 1 →
        |(if p 3 = 1 then (0 : ℝ) else (p 3 + aa p / rr p) * a / (1 - p 3 ^ 2))| ≤ 3 := by
      intro a ha
      split_ifs with hpz
      · simp
      · have hp1z : 0 < 1 - p 3 ^ 2 := by
          have hle : p 3 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), hp0]
          have hlt : p 3 < 1 := lt_of_le_of_ne hle hpz
          nlinarith [hp0, hlt]
        rw [abs_div, abs_mul, abs_of_pos hp1z]
        have hb := bound_plus hp hp0 hpz
        calc |p 3 + aa p / rr p| * |a| / (1 - p 3 ^ 2)
            ≤ (3 * (1 - p 3 ^ 2)) * 1 / (1 - p 3 ^ 2) := by gcongr
          _ = 3 := by field_simp [hp1z.ne']
    have hp1_le : |p 1| ≤ 1 := by
      have : p 1 ^ 2 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      rw [abs_le]; constructor <;> nlinarith
    have hp2_le : |p 2| ≤ 1 := by
      have : p 2 ^ 2 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)]
      rw [abs_le]; constructor <;> nlinarith
    fin_cases i
    · change |-bb p * p 2 / rr p - 0| < ε
      rw [sub_zero]
      have h6_le : √6 ≤ 3 := by
        calc √6 ≤ √9 := sqrt_le_sqrt (by norm_num)
          _ = 3 := by norm_num
      have hr1 : 1 ≤ rr p := by
        calc (1 : ℝ) = √1 := by simp
          _ ≤ √(1 + 3 * p 3 ^ 4) := sqrt_le_sqrt (by nlinarith [sq_nonneg (p 3 ^ 2)])
      have hp3_le : |p 3| ≤ 1 := by
        have : p 3 ^ 2 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
        rw [abs_le]; constructor <;> nlinarith
      rw [show -bb p * p 2 = -(√6 * p 3 * p 2) by rw [bb]; ring,
        abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (rr_pos p),
        abs_of_nonneg (sqrt_nonneg 6)]
      calc √6 * |p 3| * |p 2| / rr p ≤ 3 * 1 * |p 2| / 1 := by gcongr
        _ = 3 * |p 2| := by ring
        _ < ε := by linarith
    · change |p 3 - (if p 3 = 1 then 0 else (p 3 + aa p / rr p) * p 2 ^ 2 / (1 - p 3 ^ 2)) - 1| < ε
      have hbound : |p 3 - 1| + |(if p 3 = 1 then (0 : ℝ) else (p 3 + aa p / rr p) * p 2 ^ 2 / (1 - p 3 ^ 2))| < ε := by
        have hrem : |(if p 3 = 1 then (0 : ℝ) else (p 3 + aa p / rr p) * p 2 ^ 2 / (1 - p 3 ^ 2))| ≤ 3 * |p 2| := by
          split_ifs with hpz
          · simp
          · have hp1z : 0 < 1 - p 3 ^ 2 := by
              have hle : p 3 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), hp0]
              have hlt : p 3 < 1 := lt_of_le_of_ne hle hpz
              nlinarith [hp0, hlt]
            rw [abs_div, abs_mul, abs_of_pos hp1z, abs_pow]
            have hb := bound_plus hp hp0 hpz
            calc |p 3 + aa p / rr p| * |p 2| ^ 2 / (1 - p 3 ^ 2)
                ≤ (3 * (1 - p 3 ^ 2)) * (|p 2| * 1) / (1 - p 3 ^ 2) := by
                  gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left hp2_le (abs_nonneg _)
              _ = 3 * |p 2| := by field_simp [hp1z.ne']
        linarith
      calc |p 3 - (if p 3 = 1 then 0 else (p 3 + aa p / rr p) * p 2 ^ 2 / (1 - p 3 ^ 2)) - 1|
          = |(p 3 - 1) - (if p 3 = 1 then 0 else (p 3 + aa p / rr p) * p 2 ^ 2 / (1 - p 3 ^ 2))| := by ring_nf
        _ ≤ |p 3 - 1| + |(if p 3 = 1 then 0 else (p 3 + aa p / rr p) * p 2 ^ 2 / (1 - p 3 ^ 2))| := abs_sub _ _
        _ < ε := hbound
    · change |(if p 3 = 1 then (0 : ℝ) else (p 3 + aa p / rr p) * p 1 * p 2 / (1 - p 3 ^ 2)) - 0| < ε
      rw [sub_zero]
      have hrem : |(if p 3 = 1 then (0 : ℝ) else (p 3 + aa p / rr p) * p 1 * p 2 / (1 - p 3 ^ 2))| ≤ 3 * |p 2| := by
        split_ifs with hpz
        · simp
        · have hp1z : 0 < 1 - p 3 ^ 2 := by
            have hle : p 3 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), hp0]
            have hlt : p 3 < 1 := lt_of_le_of_ne hle hpz
            nlinarith [hp0, hlt]
          rw [abs_div, abs_mul, abs_mul, abs_of_pos hp1z]
          have hb := bound_plus hp hp0 hpz
          calc |p 3 + aa p / rr p| * |p 1| * |p 2| / (1 - p 3 ^ 2)
              ≤ (3 * (1 - p 3 ^ 2)) * 1 * |p 2| / (1 - p 3 ^ 2) := by gcongr
            _ = 3 * |p 2| := by field_simp [hp1z.ne']
      linarith
    · change |-p 1 - 0| < ε; rw [sub_zero, abs_neg]; linarith
  · -- Away from z = 1, the formula with ρ = √(1 - p 3^2) is continuous!
    have hm : q 3 ≠ -1 := by linarith
    have hρ : 0 < √(1 - q 3 ^ 2) := rho_pos hq hz hm
    have hr : 0 < rr q := rr_pos q
    let g : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p =>
      let ρ := √(1 - p 3 ^ 2)
      (p 1 / ρ) • u1 p + (p 2 / ρ) • u2 p
    have hcont_g : ContinuousAt g q := by
      have hc_ρ : ContinuousAt (fun p : Fin 4 → ℝ => √(1 - p 3 ^ 2)) q :=
        (continuous_sqrt.comp (continuous_const.sub ((continuous_apply 3).pow 2))).continuousAt
      have hc_r : ContinuousAt rr q :=
        (continuous_sqrt.comp (continuous_const.add (continuous_const.mul ((continuous_apply 3).pow 4)))).continuousAt
      have hc_a : ContinuousAt aa q := (continuous_const.sub (continuous_const.mul ((continuous_apply 3).pow 2))).continuousAt
      have hc_b : ContinuousAt bb q := (continuous_const.mul (continuous_apply 3)).continuousAt
      have hc_p : ∀ i : Fin 4, ContinuousAt (fun p : Fin 4 → ℝ => p i) q := fun i => (continuous_apply i).continuousAt
      rw [continuousAt_pi]
      intro i
      fin_cases i
      · simp only [g, u1, u2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
        exact ((hc_p 1 |>.div hc_ρ hρ.ne').mul continuousAt_const).add
          ((hc_p 2 |>.div hc_ρ hρ.ne').mul ((hc_b.neg.mul hc_ρ).div hc_r hr.ne'))
      · simp only [g, u1, u2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one,
          Matrix.cons_val_zero, Matrix.head_cons]
        exact ((hc_p 1 |>.div hc_ρ hρ.ne').mul ((hc_p 1 |>.mul (hc_p 3)).div hc_ρ hρ.ne')).add
          ((hc_p 2 |>.div hc_ρ hρ.ne').mul ((hc_a.neg.mul (hc_p 2)).div (hc_ρ.mul hc_r) (mul_ne_zero hρ.ne' hr.ne')))
      · simp only [g, u1, u2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
          Matrix.head_cons]
        exact ((hc_p 1 |>.div hc_ρ hρ.ne').mul ((hc_p 2 |>.mul (hc_p 3)).div hc_ρ hρ.ne')).add
          ((hc_p 2 |>.div hc_ρ hρ.ne').mul ((hc_a.mul (hc_p 1)).div (hc_ρ.mul hc_r) (mul_ne_zero hρ.ne' hr.ne')))
      · simp only [g, u1, u2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val,
          Matrix.head_cons]
        exact ((hc_p 1 |>.div hc_ρ hρ.ne').mul hc_ρ.neg).add
          ((hc_p 2 |>.div hc_ρ hρ.ne').mul continuousAt_const)
    have hnhds : {p : Fin 4 → ℝ | p 3 ≠ 1} ∈ nhds q :=
      (isOpen_ne.preimage (continuous_apply 3)).mem_nhds hz
    refine hcont_g.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [f1p, g, hz])
    exact Filter.eventually_of_mem (nhdsWithin_le_nhds hnhds) fun p hp => by
      change p 3 ≠ 1 at hp; simp [f1p, g, hp]

private lemma cont_f2p : ContinuousOn f2p {q : Fin 4 → ℝ | dot3 q q = 1 ∧ 0 ≤ q 3} := by
  intro q ⟨hq, h0⟩
  by_cases hz : q 3 = 1
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hxy : q 1 = 0 ∧ q 2 = 0 := by
      simp only [dot3] at hq; rw [hz] at hq
      constructor <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    refine ⟨min (ε / 10) 1, by positivity, fun p ⟨hp, hp0⟩ hdist => ?_⟩
    have hd : ∀ i : Fin 4, |p i - q i| < min (ε / 10) 1 := fun i => by
      have := dist_le_pi_dist p q i
      rw [Real.dist_eq] at this
      exact this.trans_lt hdist
    have h1 : |p 1| < ε / 10 := by simpa [hxy.1] using (hd 1).trans_le (min_le_left _ _)
    have h2 : |p 2| < ε / 10 := by simpa [hxy.2] using (hd 2).trans_le (min_le_left _ _)
    have h3 : |p 3 - 1| < ε / 10 := by simpa [hz] using (hd 3).trans_le (min_le_left _ _)
    have hp_val := f2p_eq_alg hp hp0
    have hq_val : f2p q = ![0, 0, -1, 0] := by simp [f2p, hz]
    rw [dist_pi_lt_iff hε]
    intro i
    rw [hp_val, hq_val, Real.dist_eq]
    have hp1_le : |p 1| ≤ 1 := by
      have : p 1 ^ 2 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 2), sq_nonneg (p 3)]
      rw [abs_le]; constructor <;> nlinarith
    have hp2_le : |p 2| ≤ 1 := by
      have : p 2 ^ 2 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 3)]
      rw [abs_le]; constructor <;> nlinarith
    fin_cases i
    · change |-bb p * p 1 / rr p - 0| < ε
      rw [sub_zero]
      have h6_le : √6 ≤ 3 := by
        calc √6 ≤ √9 := sqrt_le_sqrt (by norm_num)
          _ = 3 := by norm_num
      have hr1 : 1 ≤ rr p := by
        calc (1 : ℝ) = √1 := by simp
          _ ≤ √(1 + 3 * p 3 ^ 4) := sqrt_le_sqrt (by nlinarith [sq_nonneg (p 3 ^ 2)])
      have hp3_le : |p 3| ≤ 1 := by
        have : p 3 ^ 2 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]
        rw [abs_le]; constructor <;> nlinarith
      rw [show -bb p * p 1 = -(√6 * p 3 * p 1) by rw [bb]; ring,
        abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos (rr_pos p),
        abs_of_nonneg (sqrt_nonneg 6)]
      calc √6 * |p 3| * |p 1| / rr p ≤ 3 * 1 * |p 1| / 1 := by gcongr
        _ = 3 * |p 1| := by ring
        _ < ε := by linarith
    · change |(if p 3 = 1 then (0 : ℝ) else -(p 3 + aa p / rr p) * p 1 * p 2 / (1 - p 3 ^ 2)) - 0| < ε
      rw [sub_zero]
      have hrem : |(if p 3 = 1 then (0 : ℝ) else -(p 3 + aa p / rr p) * p 1 * p 2 / (1 - p 3 ^ 2))| ≤ 3 * |p 1| := by
        split_ifs with hpz
        · simp
        · have hp1z : 0 < 1 - p 3 ^ 2 := by
            have hle : p 3 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), hp0]
            have hlt : p 3 < 1 := lt_of_le_of_ne hle hpz
            nlinarith [hp0, hlt]
          rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos hp1z]
          have hb := bound_plus hp hp0 hpz
          calc |p 3 + aa p / rr p| * |p 1| * |p 2| / (1 - p 3 ^ 2)
              ≤ (3 * (1 - p 3 ^ 2)) * |p 1| * 1 / (1 - p 3 ^ 2) := by gcongr
            _ = 3 * |p 1| := by field_simp [hp1z.ne']
      linarith
    · change |-p 3 + (if p 3 = 1 then (0 : ℝ) else (p 3 + aa p / rr p) * p 1 ^ 2 / (1 - p 3 ^ 2)) - -1| < ε
      have hrem : |(if p 3 = 1 then (0 : ℝ) else (p 3 + aa p / rr p) * p 1 ^ 2 / (1 - p 3 ^ 2))| ≤ 3 * |p 1| := by
        split_ifs with hpz
        · simp
        · have hp1z : 0 < 1 - p 3 ^ 2 := by
            have hle : p 3 ≤ 1 := by simp only [dot3] at hp; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), hp0]
            have hlt : p 3 < 1 := lt_of_le_of_ne hle hpz
            nlinarith [hp0, hlt]
          rw [abs_div, abs_mul, abs_of_pos hp1z, abs_pow]
          have hb := bound_plus hp hp0 hpz
          calc |p 3 + aa p / rr p| * |p 1| ^ 2 / (1 - p 3 ^ 2)
              ≤ (3 * (1 - p 3 ^ 2)) * (|p 1| * 1) / (1 - p 3 ^ 2) := by
                gcongr; rw [sq]; exact mul_le_mul_of_nonneg_left hp1_le (abs_nonneg _)
            _ = 3 * |p 1| := by field_simp [hp1z.ne']
      calc |-p 3 + (if p 3 = 1 then 0 else (p 3 + aa p / rr p) * p 1 ^ 2 / (1 - p 3 ^ 2)) - -1|
          = |(1 - p 3) + (if p 3 = 1 then 0 else (p 3 + aa p / rr p) * p 1 ^ 2 / (1 - p 3 ^ 2))| := by ring_nf
        _ ≤ |1 - p 3| + |(if p 3 = 1 then 0 else (p 3 + aa p / rr p) * p 1 ^ 2 / (1 - p 3 ^ 2))| := abs_add_le _ _
        _ = |p 3 - 1| + |(if p 3 = 1 then 0 else (p 3 + aa p / rr p) * p 1 ^ 2 / (1 - p 3 ^ 2))| := by rw [abs_sub_comm]
        _ < ε := by linarith
    · change |p 2 - 0| < ε; rw [sub_zero]; linarith
  · have hm : q 3 ≠ -1 := by linarith
    have hρ : 0 < √(1 - q 3 ^ 2) := rho_pos hq hz hm
    have hr : 0 < rr q := rr_pos q
    let g : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun p =>
      let ρ := √(1 - p 3 ^ 2)
      (-(p 2 / ρ)) • u1 p + (p 1 / ρ) • u2 p
    have hcont_g : ContinuousAt g q := by
      have hc_ρ : ContinuousAt (fun p : Fin 4 → ℝ => √(1 - p 3 ^ 2)) q :=
        (continuous_sqrt.comp (continuous_const.sub ((continuous_apply 3).pow 2))).continuousAt
      have hc_r : ContinuousAt rr q :=
        (continuous_sqrt.comp (continuous_const.add (continuous_const.mul ((continuous_apply 3).pow 4)))).continuousAt
      have hc_a : ContinuousAt aa q := (continuous_const.sub (continuous_const.mul ((continuous_apply 3).pow 2))).continuousAt
      have hc_b : ContinuousAt bb q := (continuous_const.mul (continuous_apply 3)).continuousAt
      have hc_p : ∀ i : Fin 4, ContinuousAt (fun p : Fin 4 → ℝ => p i) q := fun i => (continuous_apply i).continuousAt
      rw [continuousAt_pi]
      intro i
      fin_cases i
      · simp only [g, u1, u2, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
          Matrix.cons_val_zero]
        exact ((hc_p 2 |>.div hc_ρ hρ.ne').neg.mul continuousAt_const).add
          ((hc_p 1 |>.div hc_ρ hρ.ne').mul ((hc_b.neg.mul hc_ρ).div hc_r hr.ne'))
      · simp only [g, u1, u2, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons]
        exact ((hc_p 2 |>.div hc_ρ hρ.ne').neg.mul ((hc_p 1 |>.mul (hc_p 3)).div hc_ρ hρ.ne')).add
          ((hc_p 1 |>.div hc_ρ hρ.ne').mul ((hc_a.neg.mul (hc_p 2)).div (hc_ρ.mul hc_r) (mul_ne_zero hρ.ne' hr.ne')))
      · simp only [g, u1, u2, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
          Matrix.cons_val, Matrix.head_cons]
        exact ((hc_p 2 |>.div hc_ρ hρ.ne').neg.mul ((hc_p 2 |>.mul (hc_p 3)).div hc_ρ hρ.ne')).add
          ((hc_p 1 |>.div hc_ρ hρ.ne').mul ((hc_a.mul (hc_p 1)).div (hc_ρ.mul hc_r) (mul_ne_zero hρ.ne' hr.ne')))
      · simp only [g, u1, u2, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
          Matrix.cons_val, Matrix.head_cons]
        exact ((hc_p 2 |>.div hc_ρ hρ.ne').neg.mul hc_ρ.neg).add
          ((hc_p 1 |>.div hc_ρ hρ.ne').mul continuousAt_const)
    have hnhds : {p : Fin 4 → ℝ | p 3 ≠ 1} ∈ nhds q :=
      (isOpen_ne.preimage (continuous_apply 3)).mem_nhds hz
    refine hcont_g.continuousWithinAt.congr_of_eventuallyEq ?_ (by simp [f2p, g, hz])
    exact Filter.eventually_of_mem (nhdsWithin_le_nhds hnhds) fun p hp => by
      change p 3 ≠ 1 at hp; simp [f2p, g, hp]

private lemma props_plus {q : Fin 4 → ℝ} (hq : dot3 q q = 1) (h0 : 0 ≤ q 3) :
    dot3 q (f1p q) = 0 ∧ dot3 q (f2p q) = 0 ∧
    α q (f1p q) = 0 ∧ α q (f2p q) = 0 ∧
    dot4 (f1p q) (f1p q) = 1 ∧ dot4 (f2p q) (f2p q) = 1 ∧
    dot4 (f1p q) (f2p q) = 0 ∧ dα q (f1p q) (f2p q) < 0 := by
  by_cases hz : q 3 = 1
  · have hxy : q 1 = 0 ∧ q 2 = 0 := by
      simp only [dot3] at hq; rw [hz] at hq
      constructor <;> nlinarith [sq_nonneg (q 1), sq_nonneg (q 2)]
    simp only [f1p, f2p, if_pos hz, dot3, dot4, α, dα, hxy.1, hxy.2, hz]
    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
  · have hm : q 3 ≠ -1 := by linarith
    have hρ : 0 < √(1 - q 3 ^ 2) := rho_pos hq hz hm
    have hρ2 : √(1 - q 3 ^ 2) ^ 2 = 1 - q 3 ^ 2 :=
      sq_sqrt (by simp only [dot3] at hq; linarith [sq_nonneg (q 1), sq_nonneg (q 2)])
    have hxy : q 1 ^ 2 + q 2 ^ 2 = 1 - q 3 ^ 2 := by
      simp only [dot3] at hq; linarith
    have hr : 0 < rr q := rr_pos q
    have hr2 : rr q ^ 2 = 1 + 3 * q 3 ^ 4 := rr_sq q
    have h6 : √6 ^ 2 = 6 := sq_sqrt (by norm_num)
    have h1z : 1 - q 3 ^ 2 ≠ 0 := by nlinarith [hρ, hρ2]
    have hu1_dot : dot3 q (u1 q) = 0 := by
      simp only [dot3, u1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      field_simp [hρ.ne']; nlinarith [hρ2, hxy]
    have hu2_dot : dot3 q (u2 q) = 0 := by
      simp only [dot3, u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      field_simp [hρ.ne', hr.ne']; ring
    have hu1_α : α q (u1 q) = 0 := by
      simp only [α, u1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      field_simp [hρ.ne']; ring
    have hu2_α : α q (u2 q) = 0 := by
      simp only [α, u2, aa, bb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      field_simp [hρ.ne', hr.ne']
      linear_combination √6 * q 3 * (1 - 3 * q 3 ^ 2) * (hxy - hρ2)
    have hu1_norm : dot4 (u1 q) (u1 q) = 1 := by
      simp only [dot4, dot3, u1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      field_simp [hρ.ne']
      nlinarith [hρ2, hxy]
    have hu2_norm : dot4 (u2 q) (u2 q) = 1 := by
      simp only [dot4, dot3, u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      field_simp [hρ.ne', hr.ne']
      rw [show √(1 - q 3 ^ 2) ^ 4 = (√(1 - q 3 ^ 2) ^ 2) ^ 2 by ring, hρ2]
      linear_combination aa q ^ 2 * hxy + (1 - q 3 ^ 2) * (ab_sq q)
    have hu12_orth : dot4 (u1 q) (u2 q) = 0 := by
      simp only [dot4, dot3, u1, u2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      field_simp [hρ.ne', hr.ne']; ring
    have hdα_u : dα q (u1 q) (u2 q) = -√6 * rr q := by
      simp only [dα, u1, u2, aa, bb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      field_simp [hρ.ne', hr.ne']
      have hq12 : q 1 ^ 2 = 1 - q 3 ^ 2 - q 2 ^ 2 := by linarith [hxy]
      ring_nf; simp only [hρ2, hr2, hq12]
      rw [show √(1 - q 3 ^ 2) ^ 4 = (√(1 - q 3 ^ 2) ^ 2) ^ 2 by ring, hρ2]; ring
    have hdot_lin : ∀ c1 c2 d1 d2 : ℝ,
        dot4 (c1 • u1 q + c2 • u2 q) (d1 • u1 q + d2 • u2 q) = c1 * d1 + c2 * d2 := by
      intro c1 c2 d1 d2
      have hlin : dot4 (c1 • u1 q + c2 • u2 q) (d1 • u1 q + d2 • u2 q) =
          c1 * d1 * dot4 (u1 q) (u1 q) + c2 * d2 * dot4 (u2 q) (u2 q) +
          (c1 * d2 + c2 * d1) * dot4 (u1 q) (u2 q) := by
        simp only [dot4, dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hlin, hu1_norm, hu2_norm, hu12_orth]; ring
    have hα_lin : ∀ c1 c2 : ℝ, α q (c1 • u1 q + c2 • u2 q) = c1 * α q (u1 q) + c2 * α q (u2 q) := by
      intro c1 c2; simp only [α, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hd3_lin : ∀ c1 c2 : ℝ,
        dot3 q (c1 • u1 q + c2 • u2 q) = c1 * dot3 q (u1 q) + c2 * dot3 q (u2 q) := by
      intro c1 c2; simp only [dot3, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hdα_lin : ∀ c1 c2 d1 d2 : ℝ,
        dα q (c1 • u1 q + c2 • u2 q) (d1 • u1 q + d2 • u2 q) =
          (c1 * d2 - c2 * d1) * dα q (u1 q) (u2 q) := by
      intro c1 c2 d1 d2; simp only [dα, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcs : (q 1 / √(1 - q 3 ^ 2)) ^ 2 + (q 2 / √(1 - q 3 ^ 2)) ^ 2 = 1 := by
      field_simp [hρ.ne']; rw [hρ2, hxy]
    simp only [f1p, f2p, if_neg hz]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hd3_lin, hu1_dot, hu2_dot]; ring
    · rw [hd3_lin, hu1_dot, hu2_dot]; ring
    · rw [hα_lin, hu1_α, hu2_α]; ring
    · rw [hα_lin, hu1_α, hu2_α]; ring
    · rw [hdot_lin]; linarith [hcs]
    · rw [hdot_lin]; linarith [hcs]
    · rw [hdot_lin]; ring
    · rw [hdα_lin, hdα_u]
      have hdet : q 1 / √(1 - q 3 ^ 2) * (q 1 / √(1 - q 3 ^ 2)) -
          q 2 / √(1 - q 3 ^ 2) * -(q 2 / √(1 - q 3 ^ 2)) = 1 := by linarith [hcs]
      rw [hdet, one_mul]
      have h6p : 0 < √6 := sqrt_pos.mpr (by norm_num)
      nlinarith [h6p, hr]

private lemma main_proof : type_of% @OMA.S_mo_320359.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Spherical coordinate pullback
    intro t θ φ
    refine ⟨by simp, ?_, ?_⟩
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      ring
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.head_cons]
      have hcs : cos φ ^ 2 + sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      linear_combination √6 * cos θ * sin θ ^ 2 * hcs
  · -- 2. Smoothness, periodicity, dα = exterior derivative, contact volume formula
    have hcd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) =>
          (1 - 3 * p.1 3 ^ 2) * p.2 0 + √6 * p.1 3 * (p.1 1 * p.2 2 - p.1 2 * p.2 1)) := by
      have hp1 : ∀ i : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.1 i) :=
        fun i => (contDiff_apply ℝ ℝ i).comp contDiff_fst
      have hp2 : ∀ i : Fin 4, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => p.2 i) :=
        fun i => (contDiff_apply ℝ ℝ i).comp contDiff_snd
      exact ((contDiff_const.sub (contDiff_const.mul ((hp1 3).pow 2))).mul (hp2 0)).add
        ((contDiff_const.mul (hp1 3)).mul (((hp1 1).mul (hp2 2)).sub ((hp1 2).mul (hp2 1))))
    have hper : ∀ q v : Fin 4 → ℝ,
        (1 - 3 * (q + (2 * π) • (![1, 0, 0, 0] : Fin 4 → ℝ)) 3 ^ 2) * v 0 +
          √6 * (q + (2 * π) • (![1, 0, 0, 0] : Fin 4 → ℝ)) 3 *
            ((q + (2 * π) • (![1, 0, 0, 0] : Fin 4 → ℝ)) 1 * v 2 -
             (q + (2 * π) • (![1, 0, 0, 0] : Fin 4 → ℝ)) 2 * v 1) =
        (1 - 3 * q 3 ^ 2) * v 0 + √6 * q 3 * (q 1 * v 2 - q 2 * v 1) := by
      intro q v; simp
    have hdα_eq : ∀ q u v : Fin 4 → ℝ,
        dα q u v = fderiv ℝ (fun r => α r v) q u - fderiv ℝ (fun r => α r u) q v := by
      intro q u v
      have hfd : ∀ w : Fin 4 → ℝ,
          HasFDerivAt (fun r : Fin 4 → ℝ => α r w)
            ((-6 * q 3 * w 0 + √6 * (q 1 * w 2 - q 2 * w 1)) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3 +
              (√6 * q 3 * w 2) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1 +
              (-√6 * q 3 * w 1) •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) q := by
        intro w
        have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).hasFDerivAt (x := q)
        have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2).hasFDerivAt (x := q)
        have h3 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3).hasFDerivAt (x := q)
        have h := (((hasFDerivAt_const (1 : ℝ) q).sub ((h3.pow 2).const_mul 3)).mul_const (w 0)).add
          ((h3.const_mul √6).mul ((h1.mul_const (w 2)).sub (h2.mul_const (w 1))))
        refine h.congr_fderiv ?_
        ext x
        simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply,
          Pi.sub_apply, zero_apply, smul_eq_mul, nsmul_eq_mul]
        ring
      rw [(hfd v).fderiv, (hfd u).fderiv]
      simp only [dα, add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
    have hwedge : ∀ q : Fin 4 → ℝ, dot3 q q = 1 → ∀ v₁ v₂ : Fin 4 → ℝ,
        dot3 q v₁ = 0 → dot3 q v₂ = 0 →
        α q ![1, 0, 0, 0] * dα q v₁ v₂ - α q v₁ * dα q ![1, 0, 0, 0] v₂ +
          α q v₂ * dα q ![1, 0, 0, 0] v₁ =
        -√6 * (1 + 3 * q 3 ^ 4) * det3 q v₁ v₂ := by
      intro q hq v₁ v₂ hv1 hv2
      have hcross : v₁ 1 * v₂ 2 - v₂ 1 * v₁ 2 = q 3 * det3 q v₁ v₂ := by
        simp only [dot3, det3] at hq hv1 hv2 ⊢
        linear_combination (v₁ 1 * v₂ 2 - v₂ 1 * v₁ 2) * (-hq) +
          (q 1 * v₂ 2 - q 2 * v₂ 1) * hv1 - (q 1 * v₁ 2 - q 2 * v₁ 1) * hv2
      have he0 : (![1, 0, 0, 0] : Fin 4 → ℝ) 0 = 1 := rfl
      have he1 : (![1, 0, 0, 0] : Fin 4 → ℝ) 1 = 0 := rfl
      have he2 : (![1, 0, 0, 0] : Fin 4 → ℝ) 2 = 0 := rfl
      have he3 : (![1, 0, 0, 0] : Fin 4 → ℝ) 3 = 0 := rfl
      simp only [α, dα, he0, he1, he2, he3]
      have hT : v₁ 3 * (q 1 * v₂ 2 - q 2 * v₂ 1) - v₂ 3 * (q 1 * v₁ 2 - q 2 * v₁ 1) =
          (q 3 ^ 2 - 1) * det3 q v₁ v₂ := by
        have hdet : det3 q v₁ v₂ =
            q 3 * (v₁ 1 * v₂ 2 - v₂ 1 * v₁ 2) -
              (v₁ 3 * (q 1 * v₂ 2 - q 2 * v₂ 1) - v₂ 3 * (q 1 * v₁ 2 - q 2 * v₁ 1)) := by
          simp only [det3]; ring
        linear_combination hdet + q 3 * hcross
      linear_combination √6 * (1 + 3 * q 3 ^ 2) * hT + 2 * √6 * q 3 * (1 - 3 * q 3 ^ 2) * hcross
    refine ⟨hcd, hper, hdα_eq, hwedge, ?_, fun q _ => by linarith [pow_nonneg (sq_nonneg (q 3)) 2]⟩
    intro q hq v₁ v₂ hv1 hv2 hdet
    have hw := hwedge q hq v₁ v₂ hv1 hv2
    exact fun h0 => mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (sqrt_pos.mpr (by norm_num)).ne')
      (ne_of_gt (by nlinarith [sq_nonneg (q 3 ^ 2)]))) hdet (hw.symm.trans h0)
  · -- 3. Overtwisted upper hemisphere disk
    refine ⟨?_, ?_⟩
    · intro q _ hz
      exact ⟨fun v hv0 _ => by simp [hz, hv0], by simp [hz]⟩
    · intro q _ hz0 hz1 v hv0 _
      have h6 : √6 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
      simp only [hv0, mul_zero, zero_add]
      constructor
      · intro h
        have : q 1 * v 2 - q 2 * v 1 = 0 :=
          (mul_eq_zero.mp h).resolve_left (mul_ne_zero h6 hz0.ne')
        linarith
      · intro h; rw [show q 1 * v 2 - q 2 * v 1 = 0 by linarith, mul_zero]
  · -- 4. Frames on U_+ and U_-, equatorial clutching map φ ↦ exp(2 i φ), winding number 2
    let refl : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun q => ![q 0, -q 1, q 2, -q 3]
    let neg3 : (Fin 4 → ℝ) → (Fin 4 → ℝ) := fun v => ![v 0, -v 1, v 2, -v 3]
    have hrefl_cont : Continuous refl := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_apply 0
      · exact (continuous_apply 1).neg
      · exact continuous_apply 2
      · exact (continuous_apply 3).neg
    have hneg3_cont : Continuous neg3 := by
      rw [continuous_pi_iff]; intro i; fin_cases i
      · exact continuous_apply 0
      · exact (continuous_apply 1).neg
      · exact continuous_apply 2
      · exact (continuous_apply 3).neg
    have hrefl_maps : Set.MapsTo refl {q | dot3 q q = 1 ∧ q 3 ≤ 0}
        {q | dot3 q q = 1 ∧ 0 ≤ q 3} := by
      rintro q ⟨hq, hle⟩
      refine ⟨?_, by simp [refl]; linarith⟩
      simp only [refl, dot3, Matrix.cons_val, Matrix.head_cons] at hq ⊢; linarith
    have hcm1 : ContinuousOn f1m {q | dot3 q q = 1 ∧ q 3 ≤ 0} := by
      have : f1m = neg3 ∘ f1p ∘ refl := funext fun q => f1m_eq_neg_f1p
      rw [this]
      exact hneg3_cont.comp_continuousOn (cont_f1p.comp hrefl_cont.continuousOn hrefl_maps)
    have hcm2 : ContinuousOn f2m {q | dot3 q q = 1 ∧ q 3 ≤ 0} := by
      have : f2m = neg3 ∘ f2p ∘ refl := funext fun q => f2m_eq_f2p
      rw [this]
      exact hneg3_cont.comp_continuousOn (cont_f2p.comp hrefl_cont.continuousOn hrefl_maps)
    have hpm : ∀ q, dot3 q q = 1 → q 3 ≤ 0 →
        dot3 q (f1m q) = 0 ∧ dot3 q (f2m q) = 0 ∧
        α q (f1m q) = 0 ∧ α q (f2m q) = 0 ∧
        dot4 (f1m q) (f1m q) = 1 ∧ dot4 (f2m q) (f2m q) = 1 ∧
        dot4 (f1m q) (f2m q) = 0 ∧ dα q (f1m q) (f2m q) < 0 := by
      intro q hq hle
      have hrm := hrefl_maps ⟨hq, hle⟩
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := props_plus hrm.1 hrm.2
      rw [f1m_eq_neg_f1p, f2m_eq_f2p]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [dot3, refl, Matrix.cons_val, Matrix.head_cons] at h1 ⊢; linarith
      · simp only [dot3, refl, Matrix.cons_val, Matrix.head_cons] at h2 ⊢; linarith
      · simp only [α, refl, Matrix.cons_val, Matrix.head_cons] at h3 ⊢; linarith
      · simp only [α, refl, Matrix.cons_val, Matrix.head_cons] at h4 ⊢; linarith
      · simp only [dot4, dot3, Matrix.cons_val, Matrix.head_cons] at h5 ⊢; linarith
      · simp only [dot4, dot3, Matrix.cons_val, Matrix.head_cons] at h6 ⊢; linarith
      · simp only [dot4, dot3, Matrix.cons_val, Matrix.head_cons] at h7 ⊢; linarith
      · have hd_eq : dα q
            ![f1p (refl q) 0, -(f1p (refl q) 1), f1p (refl q) 2, -(f1p (refl q) 3)]
            ![f2p (refl q) 0, -(f2p (refl q) 1), f2p (refl q) 2, -(f2p (refl q) 3)] =
            dα (refl q) (f1p (refl q)) (f2p (refl q)) := by
          simp only [dα, refl, Matrix.cons_val, Matrix.head_cons]; ring
        rw [hd_eq]; exact h8
    have hclutch : ∀ φ : ℝ,
        let q : Fin 4 → ℝ := ![0, cos φ, sin φ, 0]
        f1m q = cos (2 * φ) • f1p q - sin (2 * φ) • f2p q ∧
        f2m q = sin (2 * φ) • f1p q + cos (2 * φ) • f2p q := by
      intro φ q
      have hz1 : q 3 ≠ 1 := by simp [q]
      have hzm : q 3 ≠ -1 := by simp [q]
      have hcs : cos φ ^ 2 + sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hc : cos (2 * φ) = cos φ ^ 2 - sin φ ^ 2 := by
        rw [Real.cos_two_mul]; linear_combination hcs
      have hs : sin (2 * φ) = 2 * sin φ * cos φ := Real.sin_two_mul φ
      have hρ : √(1 - q 3 ^ 2) = 1 := by simp [q]
      have h1 : q 1 = cos φ := rfl
      have h2 : q 2 = sin φ := rfl
      simp only [f1m, f2m, f1p, f2p, if_neg hz1, if_neg hzm, hρ, h1, h2, div_one]
      constructor
      · ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hc, hs]
        linear_combination -(cos φ * u1 q i - sin φ * u2 q i) * hcs
      · ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hc, hs]
        linear_combination -(sin φ * u1 q i + cos φ * u2 q i) * hcs
    have hwind :
        let γ : ℝ → ℂ := fun φ => Complex.exp ((2 * φ : ℝ) * Complex.I)
        γ (2 * π) = γ 0 ∧
        (∫ φ in (0 : ℝ)..(2 * π), (deriv γ φ / (Complex.I * γ φ))) = (2 : ℂ) * (2 * π) := by
      intro γ
      refine ⟨?_, ?_⟩
      · simp only [γ, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
        rw [show ((2 * (2 * π) : ℝ) : ℂ) * Complex.I = (2 : ℕ) * (2 * π * Complex.I) by push_cast; ring]
        exact Complex.exp_nat_mul_two_pi_mul_I 2
      · have hd : ∀ φ : ℝ, deriv γ φ = (2 * Complex.I) * γ φ := by
          intro φ
          have hlin : HasDerivAt (fun x : ℝ => ((2 * x : ℝ) : ℂ) * Complex.I)
              (2 * Complex.I) φ := by
            have h1 : HasDerivAt (fun x : ℝ => (2 * x : ℝ)) 2 φ := by
              simpa using (hasDerivAt_id φ).const_mul 2
            have h2 := h1.ofReal_comp.mul_const Complex.I
            simpa using h2
          have h := hlin.cexp
          have heq : γ = fun x : ℝ => Complex.exp (((2 * x : ℝ) : ℂ) * Complex.I) := rfl
          rw [heq, h.deriv]; ring
        have hquot : ∀ φ : ℝ, deriv γ φ / (Complex.I * γ φ) = (2 : ℂ) := by
          intro φ
          rw [hd φ]
          have hne : γ φ ≠ 0 := Complex.exp_ne_zero _
          field_simp [Complex.I_ne_zero, hne]
        simp_rw [hquot]
        rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        push_cast; ring
    refine ⟨f1p, f2p, f1m, f2m, cont_f1p, cont_f2p, hcm1, hcm2,
      fun q hq h0 => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := props_plus hq h0
        exact ⟨h1, h2, h3, h4, by simpa only [dot4, dot3, sq] using h5,
          by simpa only [dot4, dot3, sq] using h6, h7, h8⟩,
      fun q hq hle => by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hpm q hq hle
        exact ⟨h1, h2, h3, h4, by simpa only [dot4, dot3, sq] using h5,
          by simpa only [dot4, dot3, sq] using h6, h7, h8⟩,
      hclutch, hwind, fun n hn => by simp [hn]⟩

end MO320359Aux

theorem OMA.solution : type_of% @OMA.S_mo_320359.main :=
  MO320359Aux.main_proof
