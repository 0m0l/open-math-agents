import OMAStatements.S_mo_316816
import Mathlib

open OMA.S_mo_316816 Filter Asymptotics

theorem OMA.solution : type_of% @OMA.S_mo_316816.main := by
  intro T b c hb
  have hinj : Set.InjOn (node (T := T)) (Finset.univ : Finset (Fin (T+1))) := by
    intro i _ j _ h
    simp only [node, inv_inj, Nat.cast_inj] at h
    exact Fin.ext (by omega)
  have key : ∀ t : Fin (T+1), ∑ i : Fin (T+1), weight i * node i ^ t.val = (0:ℝ) ^ t.val := by
    intro t
    have hdeg : (Polynomial.X ^ t.val : Polynomial ℝ).degree < (Finset.univ : Finset (Fin (T+1))).card := by
      rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast t.isLt
    have h := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate hinj hdeg)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h
    rw [h]
    simp [Lagrange.interpolate, Polynomial.eval_finsetSum, weight, mul_comm]
  set L : ℕ → ℝ := fun g => (Real.log (g : ℝ))⁻¹ with hL
  have hP : ∀ g : ℕ, ∑ i : Fin (T+1), weight i *
      (∑ t : Fin (T+1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val) = c 0 := by
    intro g
    have e : ∀ i : Fin (T+1), ∀ t : Fin (T+1),
        c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val =
          (c t * L g ^ t.val) * node i ^ t.val := by
      intro i t
      rw [Nat.cast_pow, Real.log_pow, mul_inv, mul_pow, hL, node]
      ring
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    have e2 : ∀ t : Fin (T+1), ∑ i : Fin (T+1), weight i * (c t * L g ^ t.val * node i ^ t.val) =
        c t * L g ^ t.val * (0:ℝ) ^ t.val := by
      intro t
      rw [← key t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    simp_rw [e2]
    rw [Fin.sum_univ_succ]
    simp
  have hterm : ∀ i : Fin (T+1), (fun g : ℕ => b (g ^ (i.val + 1)) -
      ∑ t : Fin (T+1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val)
        =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    intro i
    have h1 := hb.comp_tendsto (tendsto_pow_atTop (Nat.succ_ne_zero i.val))
    refine h1.trans ?_
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with g hg
    simp only [Function.comp, Nat.cast_pow, norm_inv, norm_pow, Real.norm_natCast, one_mul]
    have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
    exact inv_anti₀ (by positivity) (le_self_pow₀ hg' (Nat.succ_ne_zero _))
  have hsum : (fun g : ℕ => ∑ i : Fin (T+1), weight i * (b (g ^ (i.val + 1)) -
      ∑ t : Fin (T+1), c t * (Real.log ((g ^ (i.val + 1) : ℕ) : ℝ))⁻¹ ^ t.val))
        =O[atTop] (fun g : ℕ => (g : ℝ)⁻¹) := by
    have := IsBigO.sum (s := Finset.univ) fun i _ => (hterm i).const_mul_left (weight i)
    refine this.congr_left fun g => ?_
    simp
  refine hsum.congr_left fun g => ?_
  rw [← hP g, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
