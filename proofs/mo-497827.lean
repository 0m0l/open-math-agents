import OMAStatements.S_mo_497827
import Mathlib.Analysis.MeanInequalities

open OMA.S_mo_497827
open Finset

namespace OMA.P_mo_497827

lemma finiteMinkowski {m n : ℕ} {r : ℝ} (hr : 1 ≤ r)
    (a : Fin m → Fin n → ℝ) (ha : ∀ j x, 0 ≤ a j x) (s : Finset (Fin m)) :
    (∑ x, (∑ j ∈ s, a j x) ^ r) ^ (1 / r) ≤
      ∑ j ∈ s, (∑ x, a j x ^ r) ^ (1 / r) := by
  induction s using Finset.induction_on with
  | empty =>
    have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
    simp [Real.zero_rpow hr0.ne', Real.zero_rpow (inv_pos.mpr hr0).ne']
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    refine (Real.Lp_add_le_of_nonneg Finset.univ hr
      (fun x _ => ha j x) (fun x _ => Finset.sum_nonneg fun k _ => ha k x)).trans ?_
    exact add_le_add_right ih _

lemma comparison {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℝ)
    (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p) (hf : ∀ j x, 0 ≤ f j x) :
    tlNorm p q f ≤ besovNorm p q f := by
  have hr : 1 ≤ p / q := (le_div_iff₀ hq).2 (by simpa using hqp)
  have hmul : q * (p / q) = p := by field_simp
  have hinv : 1 / (p / q) = q / p := by field_simp
  have houter : (q / p) * (1 / q) = 1 / p := by field_simp
  have hentry (j x : _) : (f j x ^ q) ^ (p / q) = f j x ^ p := by
    rw [← Real.rpow_mul (hf j x), hmul]
  have hbase (x : Fin n) : 0 ≤ ∑ j, f j x ^ q :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hf j x) _
  have hsum : 0 ≤ ∑ x, (∑ j, f j x ^ q) ^ (p / q) :=
    Finset.sum_nonneg fun x _ => Real.rpow_nonneg (hbase x) _
  have hm := finiteMinkowski hr (fun j x => f j x ^ q)
    (fun j x => Real.rpow_nonneg (hf j x) q) Finset.univ
  simp only [hinv, hentry] at hm
  have hraised := Real.rpow_le_rpow (Real.rpow_nonneg hsum (q / p)) hm
    (one_div_pos.mpr hq).le
  rw [← Real.rpow_mul hsum, houter] at hraised
  exact hraised

lemma diagPower (r : ℝ) (hr : 0 < r) (j x : Fin 2) :
    (if j = x then (1 : ℝ) else 0) ^ r = if j = x then 1 else 0 := by
  split <;> simp [Real.zero_rpow hr.ne']

end OMA.P_mo_497827

open OMA.P_mo_497827

theorem OMA.solution : type_of% @OMA.S_mo_497827.main := by
  have reverseComparison {m n : ℕ} (p q : ℝ) (f : Fin m → Fin n → ℝ)
      (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q) (hf : ∀ j x, 0 ≤ f j x) :
      besovNorm p q f ≤ tlNorm p q f :=
    comparison q p (fun x j => f j x) hq hp hpq (fun x j => hf j x)
  refine ⟨comparison, ?_, reverseComparison, ?_⟩
  · intro m n p f hp hf
    exact le_antisymm (comparison p p f hp hp le_rfl hf)
      (reverseComparison p p f hp hp le_rfl hf)
  · intro p q hp hq
    dsimp only
    have htl :
        tlNorm p q (fun j x : Fin 2 => if j = x then 1 else 0) = (2 : ℝ) ^ (1 / p) := by
      unfold tlNorm
      simp [diagPower q hq]
    have hb :
        besovNorm p q (fun j x : Fin 2 => if j = x then 1 else 0) = (2 : ℝ) ^ (1 / q) := by
      unfold besovNorm
      simp [diagPower p hp]
    rw [htl, hb]
    exact ⟨rfl, rfl,
      fun h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (one_div_lt_one_div_of_lt hq h),
      fun h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (one_div_lt_one_div_of_lt hp h)⟩
