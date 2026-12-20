import OMAStatements.S_oeis_a062208
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Tactic

open Finset OMA.S_oeis_a062208

theorem OMA.solution : type_of% @OMA.S_oeis_a062208.main := fun k hk => by
  have cz {n j : ℕ} (hj : 3 * n < j) : coefficient n j = 0 := by
    have hdeg : ((descPochhammer ℤ 3) ^ n).natDegree < j := by
      have := Polynomial.natDegree_pow_le (p := descPochhammer ℤ 3) (n := n)
      rw [descPochhammer_natDegree] at this; omega
    have hz := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) 0
    rw [fwdDiff_iter_eq_sum_shift, Pi.zero_apply] at hz
    have hv (i : ℕ) : ((descPochhammer ℤ 3) ^ n).eval ((0 : ℤ) + (i : ℕ) • (1 : ℤ)) = 6 ^ n * (i.choose 3 : ℤ) ^ n := by
      rw [Polynomial.eval_pow]; simp only [nsmul_eq_mul, mul_one, zero_add]
      rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; rw [mul_pow]; norm_num [Nat.factorial]
    simp only [hv] at hz
    have h6 : (6 : ℤ) ^ n * coefficient n j = 0 := by
      rw [coefficient, mul_sum, ← hz]; exact sum_congr rfl fun i _ => by rw [smul_eq_mul]; ring
    exact (mul_eq_zero.mp h6).resolve_left (pow_ne_zero _ (by norm_num))
  have sc {n J : ℕ} (hJ : 3 * n ≤ J) : ∑ j ∈ range (J + 1), coefficient n j = sequence n :=
    (sum_subset (fun j hj => by simp only [mem_range] at hj ⊢; omega) fun j _ hj => by
      simp only [mem_range, not_lt] at hj; exact cz (by omega)).symm
  refine ⟨k, fun n hn => (Int.modEq_iff_dvd.mpr ?_).symm⟩
  rw [← sc (n := n) (J := 3 * (n + k.totient)) (by omega),
    ← sc (n := n + k.totient) (J := 3 * (n + k.totient)) (by omega), ← sum_sub_distrib]
  refine dvd_sum fun j _ => ?_
  rw [coefficient, coefficient, ← sum_sub_distrib]
  refine dvd_sum fun i _ => ?_
  rw [← mul_sub]
  refine Dvd.dvd.mul_left ?_ _
  rw [← Int.dvd_natAbs, Int.natCast_dvd_natCast, Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p j hp hpj
  rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs, pow_add, ← mul_sub_one]; push_cast
  by_cases hpx : (p : ℤ) ∣ (i.choose 3 : ℤ)
  · exact ((pow_dvd_pow_of_dvd hpx j).trans (pow_dvd_pow _ (((hp.pow_dvd_iff_le_factorization hk.ne').mp hpj).trans
      (((Nat.factorization_lt p hk.ne').le).trans hn)))).mul_right _
  · let x : ℤ := i.choose 3
    refine Dvd.dvd.mul_left ?_ _
    have hcop : IsCoprime x ((p ^ j : ℕ) : ℤ) := by
      push_cast; exact ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd.mpr hpx).symm.pow_right
    obtain ⟨c, hc⟩ := Nat.totient_dvd_of_dvd hpj
    have hx1 : (x : ZMod (p ^ j)) ^ (p ^ j).totient = 1 := by
      simpa only [Units.val_pow_eq_pow_val, ZMod.coe_unitOfIsCoprime, Units.val_one] using
        congrArg (fun u : (ZMod (p ^ j))ˣ => (u : ZMod (p ^ j))) (ZMod.pow_totient (ZMod.unitOfIsCoprime x hcop))
    have hx : ((x ^ k.totient - 1 : ℤ) : ZMod (p ^ j)) = 0 := by push_cast; rw [hc, pow_mul, hx1, one_pow, sub_self]
    haveI : NeZero (p ^ j) := ⟨pow_ne_zero _ hp.ne_zero⟩
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
