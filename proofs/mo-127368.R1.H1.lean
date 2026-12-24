import OMAReductions.R_mo_127368_R1

/-!
# Two prime products

Emerton gave the factorizations for all positive integer arguments in a
2013 comment on joro's question. The proof below establishes convergence,
the Euler product identity, and the requested evaluation at 2.

https://mathoverflow.net/questions/127368/two-products-over-primes#comment328396_127368
-/


theorem P127 (s : ℕ) (hs : 2 ≤ s := by omega) :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ)^s)⁻¹) (∑' n : ℕ, 1 / (n : ℝ)^s) :=
  EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := {
      toFun := fun n => 1 / (n:ℝ)^s
      map_zero' := by simp; omega
      map_one' := by simp
      map_mul' := by simp [mul_pow, mul_comm] }) (Real.summable_one_div_nat_pow.mpr hs).norm

theorem OMA.solution : OMA.R_mo_127368_R1.H1 := by
  have h := hasSum_zeta_nat three_ne_zero
  norm_num only [show bernoulli 6 = 1/42 by decide +kernel, Nat.factorial] at h
  rw [R_mo_127368_R1.H1, (((P127 4).div₀ (P127 6) (by rw [h.tsum_eq]; positivity)).congr_fun fun p => ?_).tprod_eq,
      hasSum_zeta_four.tsum_eq, h.tsum_eq]
  · field_simp; ring
  · have hp : (1:ℝ) < p := by exact_mod_cast p.2.one_lt
    field_simp [sub_ne_zero, hp.ne', fun n (h : n ≠ 0) => (one_lt_pow₀ hp h).ne']
    ring
