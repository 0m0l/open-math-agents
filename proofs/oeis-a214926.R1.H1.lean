import OMAReductions.R_oeis_a214926_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Real.Sqrt
section
open Finset Nat Filter Real
open scoped BigOperators Topology

private theorem fullBound (n : ℕ) (hn : 2 < n) (k : ℕ)
    (hk : Nat.primeCounting (2*n) - Nat.primeCounting n ≤ k) :
    n.centralBinom ≤ (2*n)^k * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3)) := by
  have hBC : Nat.primesLE n ⊆ Nat.primesLE (2*n) := Nat.primesLE_mono (by omega)
  have hprod : (∏ p ∈ Nat.primesLE (2*n), p ^ n.centralBinom.factorization p) = n.centralBinom :=
    (Finset.prod_filter_of_ne fun p _ hf => of_not_not fun hp =>
      hf (by simp [Nat.factorization_eq_zero_of_not_prime _ hp])).trans
      n.prod_pow_factorization_centralBinom
  rw [← hprod, ← Finset.prod_sdiff hBC,
    ← Finset.prod_subset (Nat.primesLE_mono (by omega : 2*n/3 ≤ n)) fun p hp hna => ?_,
    ← Finset.prod_filter_mul_prod_filter_not (Nat.primesLE (2*n/3)) (· ≤ Nat.sqrt (2*n))]
  · refine mul_le_mul' ((Finset.prod_le_pow_card _ _ _ fun p _ =>
      Nat.pow_factorization_choose_le (by omega : 0 < 2*n)).trans (pow_right_mono₀ (by omega) (by
        rw [Finset.card_sdiff_of_subset hBC]; simpa [Nat.primesLE_card_eq_primeCounting] using hk)))
      (mul_le_mul' ((Finset.prod_le_pow_card _ _ _ fun p _ =>
      Nat.pow_factorization_choose_le (by omega : 0 < 2*n)).trans (pow_right_mono₀ (by omega)
      ((Finset.card_le_card fun p hp => Finset.mem_Icc.2
        ⟨(Nat.prime_of_mem_primesLE (Finset.mem_filter.1 hp).1).one_le,
          (Finset.mem_filter.1 hp).2⟩).trans (by simp))))
      (((Finset.prod_le_prod' fun p hp => ?_).trans (Finset.prod_le_prod_of_subset_of_one_le'
      (Finset.filter_subset _ _) fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_le)).trans
      (primorial_le_four_pow _)))
    obtain ⟨hp, hs⟩ := Finset.mem_filter.1 hp
    exact (pow_right_mono₀ (Nat.prime_of_mem_primesLE hp).one_le
      (Nat.factorization_choose_le_one (Nat.sqrt_lt'.1 (not_le.1 hs)))).trans_eq (pow_one p)
  · have hb := Nat.mem_primesLE.1 hp
    rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hb.1
      (by by_contra hh; exact hna (Nat.mem_primesLE.2 ⟨by omega, hb.2⟩)), pow_zero]

private theorem gapEventually (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    k ≤ Nat.primeCounting (2*n) - Nat.primeCounting n := by
  let L := Real.log 4
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hu : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt ((2*n : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' two_pos)))
  filter_upwards [hu.eventually_ge_atTop 1, hu.eventually_ge_atTop (k+1),
    hu.eventually_ge_atTop (48/L), eventually_ge_atTop 4] with n hu1 huk hul h4n
  by_contra hgoal
  set t : ℝ := ((2*n : ℕ) : ℝ)
  set u := Real.sqrt (Real.sqrt t)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ 2*n by omega)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsu : u ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have htu : u ^ 4 = t := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, hsu, Real.sq_sqrt ht.le]
  have hlog : Real.log t ≤ 4*u := by
    rw [← htu, Real.log_pow]; push_cast; linarith [Real.log_le_self (show 0 ≤ u by linarith)]
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hs : (Nat.sqrt (2*n) : ℝ) ≤ u^2 := hsu ▸ Real.nat_sqrt_le_real_sqrt
  have hku : (k : ℝ)+1 + (Nat.sqrt (2*n) : ℝ) ≤ 2*u^2 := by nlinarith
  have hh : (4 : ℝ)^n < (n : ℝ) * (t^k * (t^Nat.sqrt (2*n) * 4^(2*n/3 : ℕ))) := by
    dsimp [t]
    exact_mod_cast (Nat.four_pow_lt_mul_centralBinom n h4n).trans_le
      (Nat.mul_le_mul_left n (fullBound n (by omega) k (by omega)))
  have hlogN := Real.log_lt_log (by positivity) hh
  rw [Real.log_pow, Real.log_mul hnp.ne' (by positivity),
    Real.log_mul (by positivity : t^k ≠ 0) (by positivity),
    Real.log_mul (by positivity : t^Nat.sqrt (2*n) ≠ 0) (by positivity)] at hlogN
  simp only [Real.log_pow] at hlogN
  have hlogn : Real.log n ≤ Real.log t := Real.log_le_log hnp (by dsimp [t]; exact_mod_cast (show n ≤ 2*n by omega))
  have hthird : (↑(2*n/3 : ℕ) : ℝ) * L ≤ t/3 * L :=
    mul_le_mul_of_nonneg_right (Nat.cast_div_le.trans_eq (by simp [t])) hL.le
  linarith [show t * L = 2 * n * L by simp [t], mul_le_mul hku hlog hlt (by positivity),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).1 hul) (by positivity : (0:ℝ) ≤ u^3),
    show L * u^4 = L * t by rw [htu]]

theorem OMA.solution : OMA.R_oeis_a214926_R1.H1 := by
  intro k
  obtain ⟨N, hN⟩ := eventually_atTop.mp (gapEventually k)
  refine ⟨2*N, fun x hx => ?_⟩
  have h := hN (x/2) (by omega)
  have hm := Nat.monotone_primeCounting (show 2*(x/2) ≤ x by omega)
  omega

end
