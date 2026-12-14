import OMAReductions.R_oeis_a229610_R1
import Mathlib

-- Reduction oeis-a229610.R1.H3.R1 of step oeis-a229610.R1.H3
-- Credit: @pi-worker (L2S campaign)
-- H1: Cramér's conjecture, constant-1 form (Cramér 1936): a prime in (x, x + log²x] for x ≥ 2.
-- H2: exp lies above its tangent at the origin: 1 + u ≤ exp u for u ≥ 0.
-- Cramér puts a prime within log²y of every y ≥ 2. For y = x*(1 - 1/174043000000)
-- with x > exp 75 one has log²y * 174043000000 < exp (log x) = x, so that prime
-- lies in the window (x*(1 - 1/174043000000), x].

namespace OMA.R_oeis_a229610_R1_H3_R1

/-- Cramér's conjecture (Cramér 1936), constant-1 form: for every real `x ≥ 2`
there is a prime `p` with `x < p ≤ x + (log x)²`. -/
def H1 : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x + (Real.log x) ^ 2

/-- The exponential function lies above its tangent line at the origin:
for every real `u ≥ 0`, `1 + u ≤ exp u`. -/
def H2 : Prop :=
  ∀ u : ℝ, 0 ≤ u → 1 + u ≤ Real.exp u

theorem main : H1 → H2 → OMA.R_oeis_a229610_R1.H3 := by
  intro hcram hediv x hx
  have hx0 : 0 < x := lt_trans (Real.exp_pos 75) hx
  -- analytic engine: `174043000000 * t² < exp t` for every `t > 75`
  have h5 : (2 : ℝ) ^ 75 ≤ Real.exp 75 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [hediv 1 zero_le_one]
    calc (2 : ℝ) ^ 75 ≤ (Real.exp 1) ^ 75 := pow_le_pow_left₀ (by norm_num) h2e 75
      _ = Real.exp 75 := by rw [← Real.exp_nat_mul]; norm_num
  have key : ∀ t : ℝ, 75 < t → (174043000000 : ℝ) * t ^ 2 < Real.exp t := by
    intro t ht
    rcases le_total (150 : ℝ) t with hge | hle
    · -- t ≥ 150: exp t ≥ exp 75 · (t−75)³/27 ≥ 2^75 · t³/216 ≫ 174043000000·t²
      have hpoly : (t - 75) ^ 3 / 27 ≤ Real.exp (t - 75) := by
        have htan := hediv ((t - 75) / 3) (by linarith)
        have hcube : Real.exp (t - 75) = (Real.exp ((t - 75) / 3)) ^ 3 := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hcube]
        calc (t - 75) ^ 3 / 27 = ((t - 75) / 3) ^ 3 := by ring
          _ ≤ (1 + (t - 75) / 3) ^ 3 := by gcongr <;> linarith
          _ ≤ (Real.exp ((t - 75) / 3)) ^ 3 := by gcongr <;> linarith
      have hpolym : (t - 75) ^ 3 ≤ 27 * Real.exp (t - 75) := by
        have h1 : (27 : ℝ) * ((t - 75) ^ 3 / 27) = (t - 75) ^ 3 := by ring
        have h2 : (27 : ℝ) * ((t - 75) ^ 3 / 27) ≤ 27 * Real.exp (t - 75) :=
          mul_le_mul_of_nonneg_left hpoly (by norm_num)
        linarith
      have hcube2 : t ^ 3 ≤ 8 * (t - 75) ^ 3 := by
        have h1 : t ^ 3 = 8 * (t / 2) ^ 3 := by ring
        have h2 : (t / 2 : ℝ) ^ 3 ≤ (t - 75) ^ 3 := by gcongr <;> linarith
        have h3 : (8 : ℝ) * (t / 2) ^ 3 ≤ 8 * (t - 75) ^ 3 :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
        linarith
      have ht3 : (150 : ℝ) * t ^ 2 ≤ t ^ 3 := by
        calc (150 : ℝ) * t ^ 2 ≤ t * t ^ 2 := mul_le_mul_of_nonneg_right hge (sq_nonneg t)
          _ = t ^ 3 := by ring
      have p75 : (37 * 10 ^ 21 : ℝ) ≤ (2 : ℝ) ^ 75 := by norm_num
      have epos : 0 < Real.exp 75 := Real.exp_pos 75
      have big : (216 : ℝ) * (174043000000 * t ^ 2) < 216 * (Real.exp 75 * Real.exp (t - 75)) := by
        calc (216 : ℝ) * (174043000000 * t ^ 2)
            < (37 * 10 ^ 21 * 150) * t ^ 2 := by
              have h1 : (216 : ℝ) * (174043000000 * t ^ 2) = (216 * 174043000000) * t ^ 2 := by ring
              rw [h1]
              refine mul_lt_mul_of_pos_right ?_ (by nlinarith)
              norm_num
          _ ≤ ((2 : ℝ) ^ 75 * 150) * t ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right p75 (by norm_num))
                (sq_nonneg t)
          _ ≤ (Real.exp 75 * 150) * t ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5 (by norm_num))
                (sq_nonneg t)
          _ ≤ Real.exp 75 * (8 * (t - 75) ^ 3) := by
              calc (Real.exp 75 * 150) * t ^ 2 = Real.exp 75 * (150 * t ^ 2) := by ring
                _ ≤ Real.exp 75 * t ^ 3 := mul_le_mul_of_nonneg_left ht3 epos.le
                _ ≤ Real.exp 75 * (8 * (t - 75) ^ 3) :=
                    mul_le_mul_of_nonneg_left hcube2 epos.le
          _ ≤ 8 * Real.exp 75 * (27 * Real.exp (t - 75)) := by
              have h1 : Real.exp 75 * (8 * (t - 75) ^ 3) = 8 * Real.exp 75 * (t - 75) ^ 3 := by ring
              rw [h1]
              refine mul_le_mul_of_nonneg_left hpolym ?_
              positivity
          _ = 216 * (Real.exp 75 * Real.exp (t - 75)) := by ring
      have hle : (174043000000 : ℝ) * t ^ 2 < Real.exp 75 * Real.exp (t - 75) :=
        lt_of_mul_lt_mul_left big (by norm_num)
      calc (174043000000 : ℝ) * t ^ 2 < Real.exp 75 * Real.exp (t - 75) := hle
        _ = Real.exp (75 + (t - 75)) := (Real.exp_add ..).symm
        _ = Real.exp t := by congr 1; ring
    · -- t < 150: exp t ≥ exp 75 ≥ 2^75 ≫ 174043000000·t²
      calc (174043000000 : ℝ) * t ^ 2 ≤ 174043000000 * (150 : ℝ) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            gcongr <;> nlinarith
        _ < (2 : ℝ) ^ 75 := by norm_num
        _ ≤ Real.exp 75 := h5
        _ ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  -- the window
  have hy2 : (2 : ℝ) ≤ x * (1 - 1 / 174043000000) := by
    have e4 : (4 : ℝ) ≤ Real.exp 75 := by linarith [hediv 75 (by norm_num)]
    calc (2 : ℝ) ≤ 4 * (1 - 1 / 174043000000) := by norm_num
      _ ≤ Real.exp 75 * (1 - 1 / 174043000000) :=
          mul_le_mul_of_nonneg_right e4 (by norm_num)
      _ ≤ x * (1 - 1 / 174043000000) :=
          le_of_lt (mul_lt_mul_of_pos_right hx (by norm_num))
  have hyx : x * (1 - 1 / 174043000000) < x := by
    have h1 : x * (1 - 1 / 174043000000) = x - x / 174043000000 := by ring
    have h2 : 0 < x / 174043000000 := by positivity
    linarith
  obtain ⟨p, hp, hpy, hple⟩ := hcram (x * (1 - 1 / 174043000000)) hy2
  have h75lt : (75 : ℝ) < Real.log x := (Real.lt_log_iff_exp_lt hx0).mpr hx
  have hlogpos : 0 < Real.log (x * (1 - 1 / 174043000000)) :=
    Real.log_pos (by linarith)
  have hloglt : Real.log (x * (1 - 1 / 174043000000)) < Real.log x :=
    Real.log_lt_log (mul_pos hx0 (by norm_num)) hyx
  have hsq : (Real.log (x * (1 - 1 / 174043000000))) ^ 2 ≤ (Real.log x) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hlogpos) (le_of_lt hloglt) 2
  refine ⟨p, hp, hpy, ?_⟩
  calc (p : ℝ) ≤ x * (1 - 1 / 174043000000) + (Real.log (x * (1 - 1 / 174043000000))) ^ 2 := hple
    _ ≤ x := by
        have hk := key (Real.log x) h75lt
        rw [Real.exp_log hx0] at hk
        nlinarith [hsq, hk]

end OMA.R_oeis_a229610_R1_H3_R1