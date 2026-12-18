import OMAReductions.R_oeis_a214926_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Real.Sqrt
open Finset Nat Filter Real
open scoped BigOperators Topology

private theorem lowBound (n : ℕ) :
    (∏ p ∈ Nat.primesLE (2*n/3), p ^ n.centralBinom.factorization p) ≤
      (2*n) ^ Nat.sqrt (2*n) * 4 ^ (2*n/3) := by
  by_cases hn : n = 0
  · subst n
    simp [Nat.primesLE_eq_filter_range]
  have h2 : 1 ≤ 2*n := by omega
  let S := Nat.primesLE (2*n/3)
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  change (∏ p ∈ S, f p) ≤ _
  rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
  apply mul_le_mul'
  · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    have hb : (S.filter (· ≤ Nat.sqrt (2*n))).card ≤ Nat.sqrt (2*n) := by
      calc
        _ ≤ (Finset.Icc 1 (Nat.sqrt (2*n))).card := by
          apply Finset.card_le_card
          intro p hp
          obtain ⟨hp, hps⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).one_le, hps⟩
        _ = _ := by simp
    rw [Finset.prod_const]
    exact pow_right_mono₀ h2 hb
  · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
    rw [primorial_eq_prod_primesLE]
    change (∏ p ∈ S.filter (fun p => ¬p ≤ Nat.sqrt (2*n)), f p) ≤ ∏ p ∈ S, p
    refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨hp, hs⟩ := Finset.mem_filter.mp hp
      refine (pow_right_mono₀ (Nat.prime_of_mem_primesLE hp).one_le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp hs))
    exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => (Nat.prime_of_mem_primesLE hp).one_le)

private theorem fullBound (n : ℕ) (hn : 2 < n) (k : ℕ)
    (hk : Nat.primeCounting (2*n) - Nat.primeCounting n ≤ k) :
    n.centralBinom ≤ (2*n)^k * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3)) := by
  let A := Nat.primesLE (2*n/3)
  let B := Nat.primesLE n
  let C := Nat.primesLE (2*n)
  let f := fun p : ℕ => p ^ n.centralBinom.factorization p
  have hAB : A ⊆ B := Nat.primesLE_mono (by omega)
  have hBC : B ⊆ C := Nat.primesLE_mono (by omega)
  have hprod : (∏ p ∈ C, f p) = n.centralBinom := by
    change (∏ p ∈ (Finset.range (2*n+1)).filter Nat.Prime, f p) = _
    rw [Finset.prod_filter_of_ne (fun p _ hf => Classical.byContradiction fun hp => hf (by
      simp [f, Nat.factorization_eq_zero_of_not_prime _ hp]))]
    exact Nat.prod_pow_factorization_centralBinom n
  have hB : (∏ p ∈ B, f p) = ∏ p ∈ A, f p := by
    refine (Finset.prod_subset hAB ?_).symm
    intro p hp hna
    have hb := Nat.mem_primesLE.mp hp
    have hl : 2*n < 3*p := by
      by_contra hh
      exact hna (Nat.mem_primesLE.mpr ⟨by omega, hb.2⟩)
    rw [show f p = p ^ n.centralBinom.factorization p from rfl,
      Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hb.1 hl, pow_zero]
  have hcard : (C \ B).card ≤ k := by
    rw [Finset.card_sdiff_of_subset hBC]
    exact_mod_cast (show (Nat.primesLE (2*n)).card - (Nat.primesLE n).card ≤ k by
      simpa only [Nat.primesLE_card_eq_primeCounting] using hk)
  have hC : (∏ p ∈ C \ B, f p) ≤ (2*n)^k := by
    refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
    · exact Nat.pow_factorization_choose_le (by omega)
    rw [Finset.prod_const]
    exact pow_right_mono₀ (by omega) hcard
  rw [← hprod, ← Finset.prod_sdiff hBC, hB]
  exact mul_le_mul' hC (lowBound n)

private theorem gapEventually (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    k ≤ Nat.primeCounting (2*n) - Nat.primeCounting n := by
  let L := Real.log 4
  have hL : 0 < L := Real.log_pos (by norm_num)
  let c : ℝ := max 1 (max ((k : ℝ)+1) (48/L))
  have hu : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt ((2*n : ℕ) : ℝ))) atTop atTop := by
    have ht : Tendsto (fun n : ℕ => ((2*n : ℕ) : ℝ)) atTop atTop := by
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using
        (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ht)
  filter_upwards [hu.eventually_ge_atTop c, eventually_ge_atTop 4] with n hn h4n
  by_contra hgoal
  have hb := fullBound n (by omega) k (by omega)
  have hN : n * ((2*n)^k * ((2*n)^Nat.sqrt (2*n) * 4^(2*n/3))) > 4^n :=
    (Nat.four_pow_lt_mul_centralBinom n h4n).trans_le (Nat.mul_le_mul_left n hb)
  let t : ℝ := ((2*n : ℕ) : ℝ)
  let u := Real.sqrt (Real.sqrt t)
  have ht : 0 < t := by dsimp [t]; positivity
  have ht1 : 1 ≤ t := by dsimp [t]; exact_mod_cast (show 1 ≤ 2*n by omega)
  have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hn
  have huk : (k : ℝ)+1 ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hul : 48/L ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hsu : u ^ 2 = Real.sqrt t := Real.sq_sqrt (Real.sqrt_nonneg t)
  have htu : u ^ 4 = t := by rw [show (4:ℕ) = 2*2 from rfl, pow_mul, hsu, Real.sq_sqrt ht.le]
  have hlog : Real.log t ≤ 4*u := by
    have h := Real.log_le_sub_one_of_pos (show 0 < u by linarith)
    rw [← htu, Real.log_pow]
    norm_num
    linarith
  have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
  have hs : (Nat.sqrt (2*n) : ℝ) ≤ u^2 := by
    rw [hsu]
    exact Real.nat_sqrt_le_real_sqrt
  have hsmall : ((k : ℝ)+1 + (Nat.sqrt (2*n) : ℝ)) * Real.log t ≤ (L/6)*t := by
    have hku : (k : ℝ)+1 + (Nat.sqrt (2*n) : ℝ) ≤ 2*u^2 := by nlinarith [mul_nonneg (show 0 ≤ u by linarith) (show 0 ≤ u - 1 by linarith)]
    have h8 : 8 ≤ (L/6)*u := by have := (div_le_iff₀ hL).mp hul; nlinarith
    calc
      _ ≤ (2*u^2)*(4*u) := mul_le_mul hku hlog hlt (by positivity)
      _ = 8*u^3 := by ring
      _ ≤ ((L/6)*u)*u^3 := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = _ := by rw [← htu]; ring
  have hh : (4 : ℝ)^n < (n : ℝ) * (t^k * (t^Nat.sqrt (2*n) * 4^(2*n/3 : ℕ))) := by
    dsimp [t]
    exact_mod_cast hN
  have hlogN := Real.log_lt_log (by positivity) hh
  rw [Real.log_pow, Real.log_mul hnp.ne' (by positivity),
    Real.log_mul (by positivity : t^k ≠ 0) (by positivity),
    Real.log_mul (by positivity : t^Nat.sqrt (2*n) ≠ 0) (by positivity)] at hlogN
  simp only [Real.log_pow] at hlogN
  change (↑n : ℝ)*L < Real.log n + (↑k * Real.log t + (↑(Nat.sqrt (2*n)) * Real.log t + ↑(2*n/3 : ℕ) * L)) at hlogN
  have hlogn : Real.log n ≤ Real.log t := Real.log_le_log hnp (by dsimp [t]; exact_mod_cast (show n ≤ 2*n by omega))
  have hthird : (↑(2*n/3 : ℕ) : ℝ) * L ≤ t/3 * L := by
    apply mul_le_mul_of_nonneg_right _ hL.le
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).mpr
    dsimp [t]
    exact_mod_cast (show 2*n/3*3 ≤ 2*n by omega)
  have hteq : t = 2*(n : ℝ) := by simp [t]
  apply (not_lt_of_ge ?_) hlogN
  calc
    _ ≤ Real.log t + (↑k * Real.log t + (↑(Nat.sqrt (2*n)) * Real.log t + (t/3)*L)) :=
      add_le_add hlogn (add_le_add_right (add_le_add_right hthird _) _)
    _ = ((k : ℝ)+1 + (Nat.sqrt (2*n) : ℝ)) * Real.log t + (t/3)*L := by ring
    _ ≤ (L/6)*t + (t/3)*L := add_le_add_left hsmall _
    _ = (n : ℝ)*L := by rw [hteq]; ring

set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_oeis_a214926_R1.H1 := by
  intro k
  obtain ⟨N, hN⟩ := eventually_atTop.mp (gapEventually k)
  refine ⟨2*N, fun x hx => ?_⟩
  have h := hN (x/2) (by omega)
  have hm := Nat.monotone_primeCounting (show 2*(x/2) ≤ x by omega)
  omega
