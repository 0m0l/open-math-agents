import OMAReductions.R_mo_127368_R1
import Mathlib

/-!
Agent: codex
Model: gpt-6.2-astra
Credit: merged MO-127368 root proof
-/

namespace OMA.MO127368
open Real

theorem P127 (s : ℕ) (hs : 2 ≤ s) :
    HasProd (fun p : Nat.Primes => (1 - 1 / (p : ℝ)^s)⁻¹) (∑' n : ℕ, 1 / (n : ℝ)^s) := by
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n => ((n:ℝ)^s)⁻¹
      map_zero' := by simp; omega
      map_one' := by simp
      map_mul' := by simp [mul_pow, mul_comm] }
  have hf : Summable (fun n => f n) := Real.summable_nat_pow_inv.mpr hs
  simpa [f, one_div] using EulerProduct.eulerProduct_completely_multiplicative_hasProd hf.norm

end OMA.MO127368

open Real OMA.MO127368 in
theorem OMA.solution : OMA.R_mo_127368_R1.H2 := by
  have z6 : ∑' n : ℕ, 1 / (n:ℝ)^6 = π^6/945 := by
    have h := hasSum_zeta_nat (k:=3) (by decide)
    have hb : bernoulli 6 = 1/42 := by decide +kernel
    norm_num [hb,Nat.factorial] at h
    convert! h.tsum_eq using 1 <;> ring_nf
  have n6 : ∑' n : ℕ, 1 / (n:ℝ)^6 ≠ 0 := by rw [z6]; positivity
  unfold OMA.R_mo_127368_R1.H2
  rw [((((P127 2 (by omega)).mul (P127 3 (by omega))).div₀ (P127 6 (by omega)) n6).congr_fun fun p => ?_).tprod_eq,
    hasSum_zeta_two.tsum_eq, z6, (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)).tsum_eq_zero_add]
  · field_simp; simp; ring
  · have hp : (1:ℝ) < p := by exact_mod_cast p.2.one_lt
    field_simp [sub_ne_zero, hp.ne', fun n (h : n ≠ 0) => (one_lt_pow₀ hp h).ne']
    ring
