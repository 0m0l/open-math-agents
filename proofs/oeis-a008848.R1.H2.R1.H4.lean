import OMAReductions.R_oeis_a008848_R1_H2_R1

/- The geometric factorization argument follows the sketch in the reduction.
The multiplicity calculation is Mathlib's lifting-the-exponent lemma. -/
namespace RepunitLength008848
open Finset

private def rep (x n : ℕ) := ∑ i ∈ range n, x ^ i

private theorem split (x u v : ℕ) : rep x (u*v) = rep x u * rep (x^u) v := by
  induction v with
  | zero => simp [rep]
  | succ v ih =>
    rw [Nat.mul_succ]
    unfold rep at *
    rw [sum_range_add, ih, sum_range_succ, mul_add, mul_comm (∑ i ∈ range u, x ^ i), mul_sum]
    simp only [pow_add, pow_mul]
    congr 1
    rw [← mul_sum, mul_comm]

private theorem big {x n : ℕ} (hx : 1 < x) (hn : 1 < n) : n < rep x n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
  induction k with
  | zero => simp [rep, sum_range_succ]; omega
  | succ k ih =>
    change 2+k+1 < ∑ i ∈ range (2+k+1), x^i
    rw [sum_range_succ]
    unfold rep at ih
    have : 0 < x^(2+k) := by positivity
    omega

private theorem dvd_nontriv {x q a : ℕ} (hq : q.Prime) (h : x ∣ q^a) (hx : 1<x) : q ∣ x := by
  obtain ⟨b,_,rfl⟩ := (Nat.dvd_prime_pow hq).mp h
  cases b with
  | zero => simp at hx
  | succ b => exact dvd_pow_self _ (by omega)

private theorem congrPow {x q u : ℕ} (h : q ∣ rep x u) : (x : ZMod q)^u = 1 := by
  have hz := (ZMod.natCast_eq_zero_iff (rep x u) q).mpr h
  simp [rep] at hz
  have s := geom_sum_mul (x : ZMod q) u
  rw [hz, zero_mul] at s
  exact sub_eq_zero.mp s.symm

private theorem length_prime {x q n a : ℕ} (hx : 1 < x) (hq : q.Prime) (hn : 1<n)
    (ho : Odd n) (hh : rep x n = q^a) : n.Prime := by
  by_contra hc
  obtain ⟨u,v,hu',hv',hprod⟩ := (Nat.not_prime_iff_exists_mul_eq hn).mp hc
  have hnuv := hprod.symm
  have hu : 1 < u := by
    by_contra! h
    interval_cases u <;> simp at hprod <;> omega
  have hv : 1 < v := by
    by_contra! h
    interval_cases v <;> simp at hprod <;> omega
  have get {i j : ℕ} (hij : n=i*j) (hi : 1 < i) (hj : 1 < j) :
      q ∣ rep x i ∧ q ∣ rep (x^i) j := by
    have hsplit : rep x i * rep (x^i) j = q^a := (split x i j).symm.trans (hij ▸ hh)
    have hxi : 1 < x^i := Nat.one_lt_pow (by omega) hx
    exact ⟨dvd_nontriv hq (hsplit ▸ dvd_mul_right _ _) (lt_trans hi (big hx hi)),
      dvd_nontriv hq (hsplit ▸ dvd_mul_left _ _) (lt_trans hj (big hxi hj))⟩
  have ⟨h₁,h₂⟩ := get hnuv hu hv
  have hvq : q ∣ v := by
    apply (ZMod.natCast_eq_zero_iff v q).mp
    have hz := (ZMod.natCast_eq_zero_iff _ q).mpr h₂
    simpa [rep, congrPow h₁] using hz
  have hqn : q ∣ n := hnuv ▸ dvd_mul_of_dvd_right hvq u
  have hodd : Odd q := Odd.of_dvd_nat ho hqn
  obtain ⟨t,ht⟩ := hqn
  have ht' : n=t*q := ht.trans (Nat.mul_comm _ _)
  have hto : 1 < t := by
    by_contra! h
    interval_cases t <;> simp at ht
    · omega
    · exact hc (ht ▸ hq)
  have ⟨hp,_⟩ := get ht' hto hq.one_lt
  have hquo : rep (x^t) q ∣ q^a := by
    rw [← hh, ht', split]
    exact dvd_mul_left _ _
  obtain ⟨b,_,hb⟩ := (Nat.dvd_prime_pow hq).mp hquo
  have hxt : 1 < x^t := Nat.one_lt_pow (by omega) hx
  have hlarge := big hxt hq.one_lt
  have hq₂ := hq.two_le
  have hb₂ : 2 ≤ b := by
    by_contra! h
    interval_cases b <;> simp at hb <;> omega
  have hdiv : q^2 ∣ rep (x^t) q := hb ▸ pow_dvd_pow q hb₂
  have hz : (q : ℤ) ∣ ((x^t : ℕ) : ℤ) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [congrPow hp]
  have hnot : ¬ (q : ℤ) ∣ ((x^t : ℕ) : ℤ) := by
    intro d
    have h : (q : ℤ) ∣ 1 := by
      have e := dvd_sub d hz
      simpa only [sub_sub_cancel] using e
    exact hq.not_dvd_one (by exact_mod_cast h)
  have he := emultiplicity_geom_sum₂_eq_one (R:=ℤ) (x:=((x^t : ℕ) : ℤ)) (y:=1)
    (Int.prime_iff_natAbs_prime.mpr (by simpa)) hodd hz hnot
  simp only [one_pow,mul_one] at he
  have hnq : ¬ (q:ℤ)^2 ∣ ∑ i ∈ range q, ((x^t : ℕ):ℤ)^i :=
    (emultiplicity_eq_coe.mp (show emultiplicity (q:ℤ) _ = (1:ℕ) from he)).2
  apply hnq
  unfold rep at hdiv
  exact_mod_cast hdiv

end RepunitLength008848

theorem OMA.solution : OMA.R_oeis_a008848_R1_H2_R1.H4 := by
  intro p q e a hp hq he h
  rw [OMA.R_oeis_a008848_R1_H2_R1.sigma_prime_pow_eq hp] at h
  exact RepunitLength008848.length_prime hp.one_lt hq (by omega) ⟨e,by omega⟩ h
