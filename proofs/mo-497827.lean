import OMAStatements.S_mo_497827
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

open OMA.S_mo_497827

private lemma minkowski_finset_sum {ι : Type*} {n : ℕ} [DecidableEq ι]
    (s : Finset ι) {r : ℝ} (hr : 1 ≤ r) (g : ι → Fin n → ℝ)
    (hg : ∀ j ∈ s, ∀ x : Fin n, 0 ≤ g j x) :
    (∑ x : Fin n, (∑ j ∈ s, g j x) ^ r) ^ (1 / r) ≤
      ∑ j ∈ s, (∑ x : Fin n, (g j x) ^ r) ^ (1 / r) := by
  have hr0 : r ≠ 0 := by linarith
  have h1r0 : (1 / r : ℝ) ≠ 0 := div_ne_zero one_ne_zero hr0
  induction s using Finset.induction_on with
  | empty =>
    simp [Real.zero_rpow hr0, Real.zero_rpow (inv_ne_zero hr0)]
  | insert a s ha ih =>
    have ha_nonneg : ∀ x : Fin n, 0 ≤ g a x := fun x => hg a (Finset.mem_insert_self a s) x
    have hs_nonneg : ∀ j ∈ s, ∀ x : Fin n, 0 ≤ g j x := fun j hj x =>
      hg j (Finset.mem_insert_of_mem hj) x
    have hsum_nonneg : ∀ x : Fin n, 0 ≤ ∑ j ∈ s, g j x := fun x =>
      Finset.sum_nonneg fun j hj => hs_nonneg j hj x
    rw [Finset.sum_insert ha]
    have hstep :
        (∑ x : Fin n, (g a x + ∑ j ∈ s, g j x) ^ r) ^ (1 / r) ≤
          (∑ x : Fin n, (g a x) ^ r) ^ (1 / r) +
            (∑ x : Fin n, (∑ j ∈ s, g j x) ^ r) ^ (1 / r) :=
      Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := fun x => g a x)
        (g := fun x => ∑ j ∈ s, g j x) hr (fun x _ => ha_nonneg x) (fun x _ => hsum_nonneg x)
    have hrewrite :
        (∑ x : Fin n, (∑ j ∈ insert a s, g j x) ^ r) ^ (1 / r) =
          (∑ x : Fin n, (g a x + ∑ j ∈ s, g j x) ^ r) ^ (1 / r) := by
      congr 1
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_insert ha]
    rw [hrewrite]
    linarith [hstep, ih hs_nonneg]

private lemma tlNorm_le_besovNorm {m n : ℕ} {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hqp : q ≤ p)
    (f : Fin m → Fin n → ℝ) (hf : ∀ j x, 0 ≤ f j x) :
    tlNorm p q f ≤ besovNorm p q f := by
  have hr : 1 ≤ p / q := (one_le_div hq).mpr hqp
  have hM := minkowski_finset_sum (Finset.univ : Finset (Fin m)) hr
    (fun j x => (f j x) ^ q) (fun j _ x => Real.rpow_nonneg (hf j x) q)
  have hL_nonneg : 0 ≤ (∑ x : Fin n, (∑ j : Fin m, (f j x) ^ q) ^ (p / q)) ^ (1 / (p / q)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hf j x) q) _) _
  have hR_eq :
      ∑ j : Fin m, (∑ x : Fin n, ((f j x) ^ q) ^ (p / q)) ^ (1 / (p / q)) =
        ∑ j : Fin m, (∑ x : Fin n, (f j x) ^ p) ^ (q / p) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [one_div_div]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Real.rpow_mul (hf j x), mul_div_cancel₀ p (ne_of_gt hq)]
  rw [hR_eq] at hM
  have hpow := Real.rpow_le_rpow hL_nonneg hM (div_nonneg zero_le_one (le_of_lt hq))
  have hL_eq :
      ((∑ x : Fin n, (∑ j : Fin m, (f j x) ^ q) ^ (p / q)) ^ (1 / (p / q))) ^ (1 / q) =
        tlNorm p q f := by
    rw [tlNorm, ← Real.rpow_mul (Finset.sum_nonneg fun x _ =>
      Real.rpow_nonneg (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (hf j x) q) _)]
    congr 1
    field_simp [ne_of_gt hp, ne_of_gt hq]
  rw [hL_eq] at hpow
  exact hpow

theorem OMA.solution : type_of% @OMA.S_mo_497827.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n p q f hp hq hqp hf
    exact tlNorm_le_besovNorm hp hq hqp f hf
  · intro m n p f hp hf
    simp only [tlNorm, besovNorm, div_self (ne_of_gt hp), Real.rpow_one]
    congr 1
    exact Finset.sum_comm
  · intro m n p q f hp hq hpq hf
    have h := tlNorm_le_besovNorm hq hp hpq (fun x j => f j x) (fun x j => hf j x)
    exact h
  · intro p q hp hq
    dsimp only
    have htl : tlNorm p q (fun j x : Fin 2 => if j = x then 1 else 0) = (2 : ℝ) ^ (1 / p) := by
      simp only [tlNorm, Fin.sum_univ_two, ite_true]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [h01, h10, Real.one_rpow, Real.zero_rpow (ne_of_gt hq)]
      norm_num
    have hbes : besovNorm p q (fun j x : Fin 2 => if j = x then 1 else 0) = (2 : ℝ) ^ (1 / q) := by
      simp only [besovNorm, Fin.sum_univ_two, ite_true]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp [h01, h10, Real.one_rpow, Real.zero_rpow (ne_of_gt hp)]
      norm_num
    refine ⟨htl, hbes, ?_, ?_⟩
    · intro hqp
      rw [htl, hbes]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (one_div_lt_one_div_of_lt hq hqp)
    · intro hpq
      rw [htl, hbes]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (one_div_lt_one_div_of_lt hp hpq)
