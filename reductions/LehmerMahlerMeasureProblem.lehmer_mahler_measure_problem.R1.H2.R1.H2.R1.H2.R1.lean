import OMAReductions.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1
import Mathlib

/-!
# A quantitative exclusion near the real axis

For every integer r ≥ 1 with (r+1)^r ≥ 2^n, exclude polynomials of degree n
having at least r complex roots in the strip 4(r+1)|Im z| ≤ 1.
The auxiliary polynomial is X^(4r+2) (X²-1). Its product over all roots
has absolute value at least one by evaluation at 0, 1 and -1.
Each root in the strip saves a factor 2(r+1) over the general upper bound.
These two estimates give a gap of 21/20 throughout the excluded region.
The sparse case H3 is still open.
-/

open Polynomial LehmerMahlerMeasureProblem

namespace OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1_H2_R1

private lemma small_power (x : ℝ) (hx : 1 < x) (h : x < 21/20)
    (r : ℕ) (hr : 1 ≤ r) : x ^ (8*r+6) < 2 ^ r := by
  have hc : x ^ 14 < 2 := by
    exact (pow_le_pow_left₀ (by linarith : 0 ≤ x) h.le 14).trans_lt (by norm_num)
  calc
    _ ≤ x ^ (14*r) := pow_le_pow_right₀ hx.le (by omega)
    _ = (x ^ 14) ^ r := pow_mul x 14 r
    _ < _ := pow_lt_pow_left₀ hc (by positivity) (by omega)

/-- The auxiliary product cannot vanish or have absolute value below one. -/
def H1 : Prop :=
  ∀ f : ℤ[X], f.Monic → Irreducible f → 2 ≤ f.natDegree → ∀ k : ℕ,
    1 ≤ ((f.map (algebraMap ℤ ℂ)).roots.map
      (fun z => ‖z ^ 2 - 1‖ * (‖z‖ ^ 2) ^ k)).prod

/-- An upper bound for any finite multiset with at least r roots in the strip. -/
def H2 : Prop :=
  ∀ (s : Multiset ℂ) (r : ℕ),
    r ≤ (s.filter (fun z => 4 * (r + 1 : ℝ) * |z.im| ≤ 1)).card →
    (2 * (r + 1 : ℝ)) ^ r *
      (s.map (fun z => ‖z ^ 2 - 1‖ * (‖z‖ ^ 2) ^ (2*r+1))).prod ≤
    2 ^ s.card * (s.map (fun z => max 1 ‖z‖)).prod ^ (8*r+6)

/-- The remaining gap problem, restricted by all the strip counts at once. -/
def H3 : Prop :=
  ∃ c : ℝ, 1 < c ∧ ∀ f : ℤ[X], f.Monic → Irreducible f → f.reverse = f →
    f.coeff 0 = 1 → Even f.natDegree → 6 ≤ f.natDegree →
    1 < mahlerMeasureZ f →
    (∀ r : ℕ, 1 ≤ r → (2 : ℝ) ^ f.natDegree ≤ (r + 1 : ℝ) ^ r →
      ((f.map (algebraMap ℤ ℂ)).roots.filter
        (fun z => 4 * (r + 1 : ℝ) * |z.im| ≤ 1)).card < r) →
    c ≤ mahlerMeasureZ f

theorem main : H1 → H2 → H3 → OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1.H2 := by
  rintro lower upper ⟨c, hc, gap⟩
  refine ⟨min (21/20) c, lt_min (by norm_num) hc, ?_⟩
  intro f mon irr rev unit even deg hm
  by_cases big : 21 / 20 ≤ mahlerMeasureZ f
  · exact (min_le_left _ _).trans big
  refine (min_le_right _ _).trans (gap f mon irr rev unit even deg hm ?_)
  intro r hr hn
  by_contra! hcount
  let s := (f.map (algebraMap ℤ ℂ)).roots
  have hcard : s.card = f.natDegree := by
    dsimp [s]
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots, mon.natDegree_map]
  have hM : (s.map (fun z => max 1 ‖z‖)).prod = mahlerMeasureZ f := by
    unfold mahlerMeasureZ LehmerMahlerMeasureProblem.mahlerMeasure
    rw [(mon.map _).leadingCoeff, norm_one, one_mul]
  have hi := upper s r hcount
  rw [hcard, hM] at hi
  have lo := lower f mon irr (by omega) (2*r+1)
  have impossible : (2 : ℝ) ^ f.natDegree * 2 ^ r < 2 ^ f.natDegree * 2 ^ r := by
    calc
      _ ≤ (r + 1 : ℝ) ^ r * 2 ^ r := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (2 * (r + 1 : ℝ)) ^ r * 1 := by rw [mul_pow, mul_one, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left lo (by positivity)
      _ ≤ _ := hi
      _ < _ := mul_lt_mul_of_pos_left (small_power _ hm (lt_of_not_ge big) r hr) (by positivity)
  exact lt_irrefl _ impossible

end OMA.R_LehmerMahlerMeasureProblem_lehmer_mahler_measure_problem_R1_H2_R1_H2_R1_H2_R1
