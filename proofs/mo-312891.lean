import OMAStatements.S_mo_312891
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_312891.main := by
  intro n X _ _ μ _ K e diam pos mass har trace mono _ he k hk
  have hp : 0 < e k := he.trans_le (mono hk)
  let t := (e k)⁻¹
  let s := Real.pi ^ 2
  have ht : 0 < t := by unfold t; positivity
  have hs : 0 < s := by unfold s; positivity
  let A := Real.sqrt ((1 + s / t)^n)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  obtain ⟨hi, hsum⟩ := trace t ht
  have bound (x : X) : K t x x ≤ A * Real.exp (1/4) := by
    obtain ⟨hi', hm⟩ := mass (t+s) (by positivity) x
    calc
      K t x x = ∫ _y : X, K t x x ∂μ := by simp
      _ ≤ ∫ y, A * Real.exp (1/4) * K (t+s) x y ∂μ := by
        refine integral_mono (integrable_const _) (hi'.const_mul _) fun y => ?_
        refine (har t s ht hs x y).trans ?_
        apply mul_le_mul_of_nonneg_right _ (pos _ (by positivity) x y)
        apply mul_le_mul_of_nonneg_left _ hA
        apply Real.exp_le_exp.mpr
        rw [div_le_iff₀ (by positivity : 0 < 4*s)]
        have hd : dist x y ^ 2 ≤ s := pow_le_pow_left₀ dist_nonneg (diam x y) 2
        linarith
      _ = _ := by rw [integral_const_mul, hm, mul_one]
  have low : ((k : ℝ) + 1) * Real.exp (-1) ≤ A * Real.exp (1/4) := by
    calc
      _ = ∑ _j ∈ Finset.range (k+1), Real.exp (-1) := by simp
      _ ≤ ∑ j ∈ Finset.range (k+1), Real.exp (-(t * e j)) := by
        refine Finset.sum_le_sum fun j hj => Real.exp_le_exp.mpr (neg_le_neg ?_)
        have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        exact (mul_le_mul_of_nonneg_left (mono hjk) ht.le).trans_eq (inv_mul_cancel₀ hp.ne')
      _ ≤ ∫ x, K t x x ∂μ := by
        rw [← hsum.tsum_eq]
        exact hsum.summable.sum_le_tsum _ (fun j _ => (Real.exp_pos _).le)
      _ ≤ ∫ _x : X, A * Real.exp (1/4) ∂μ := integral_mono hi (integrable_const _) bound
      _ = _ := by simp
  have up : (k : ℝ) + 1 ≤ A * Real.exp (5/4) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-1))
    rw [mul_assoc, ← Real.exp_add, show (5:ℝ)/4 + -1 = 1/4 by norm_num]
    exact low
  have res := pow_le_pow_left₀ (by positivity) up 2
  have ha : A ^ 2 = (1 + Real.pi^2 * e k)^n := by
    unfold A
    rw [Real.sq_sqrt (by positivity)]
    simp [s, t, div_eq_mul_inv]
  rw [mul_pow, ha, sq (Real.exp _), ← Real.exp_add,
    show (5:ℝ)/4 + 5/4 = 5/2 by norm_num, mul_comm _ (Real.exp _)] at res
  exact res
