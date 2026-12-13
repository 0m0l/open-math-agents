import OMAStatements.S_oeis_a258899
import Mathlib

open Finset OMA.S_oeis_a258899

private lemma middle {n m k : ℕ} (hk : 1 ≤ k) (hn : 2*k+4 ≤ n)
    (hdvd : m ∣ n) (hm : 1 < m) (hlt : m < n) :
    k ∣ n.factorial / (m.factorial * (n/m).factorial) := by
  let d := n/m
  have hmd : m*d = n := Nat.mul_div_cancel' hdvd
  have hd : 2 ≤ d := by
    by_contra! h
    have : m*d ≤ m := by simpa using Nat.mul_le_mul_left m (show d ≤ 1 by omega)
    omega
  have hsum : m+d+k ≤ n := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ m by omega)
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hd
    rw [hu, hv] at hmd ⊢
    nlinarith
  have h := Nat.factorial_mul_factorial_dvd_factorial_add m d
  have H := (Nat.mul_dvd_mul h (Nat.dvd_factorial hk (le_refl k))).trans
    ((Nat.factorial_mul_factorial_dvd_factorial_add (m+d) k).trans
      (Nat.factorial_dvd_factorial hsum))
  exact (Nat.dvd_div_iff_mul_dvd ((dvd_mul_right _ _).trans H)).2 H

private lemma residue {n k : ℕ} (hk : 1 ≤ k) (hn : 2*k+4 ≤ n) :
    a n ≡ 2 + 2^n [MOD k] := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold a
  push_cast
  have hsub : ({1,n+1} : Finset ℕ) ⊆ (n+1).divisors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [Nat.mem_divisors]
  rw [← sum_subset hsub]
  · rw [sum_pair (by omega : 1 ≠ n+1)]
    simp [Nat.div_self (Nat.succ_pos n), Nat.div_self (Nat.factorial_pos _)]
  · intro m hd hx
    obtain ⟨hm, hpos⟩ := Nat.mem_divisors.mp hd
    have := Nat.pos_of_dvd_of_pos hm (by omega)
    have := Nat.le_of_dvd (by omega) hm
    simp only [mem_insert, mem_singleton, not_or] at hx
    exact mul_eq_zero_of_right _ ((ZMod.natCast_eq_zero_iff _ _).2
      (middle hk hn hm (by omega) (by omega)))

private lemma period {k n : ℕ} (hk : k ≠ 0) (hn : k ≤ n) :
    2^(n+k.totient) ≡ 2^n [MOD k] := by
  have hcop := Nat.coprime_ordCompl Nat.prime_two hk
  suffices 2^(n+k.totient) ≡ 2^n [MOD ordProj[2] k * ordCompl[2] k] by
    rwa [Nat.ordProj_mul_ordCompl_eq_self] at this
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hcop.pow_left (k.factorization 2))).mp
  constructor
  · have he := ((Nat.lt_pow_self (n := k.factorization 2) (by decide : 1 < 2)).le.trans
      (Nat.ordProj_le 2 hk)).trans hn
    exact (Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 (he.trans (Nat.le_add_right ..)))).trans
      (Nat.modEq_zero_iff_dvd.2 (pow_dvd_pow 2 he)).symm
  · obtain ⟨t, ht⟩ := Nat.totient_dvd_of_dvd (Nat.ordCompl_dvd k 2)
    rw [ht, pow_add, pow_mul]
    simpa using (Nat.ModEq.refl (2^n)).mul ((Nat.ModEq.pow_totient hcop).pow t)

theorem OMA.solution : type_of% @OMA.S_oeis_a258899.main := by
  intro k hk
  refine ⟨2*k+4, fun n hn => ?_⟩
  exact (residue hk (show 2*k+4 ≤ n+k.totient by omega)).trans
    (((Nat.ModEq.refl 2).add (period (by omega) (by omega))).trans (residue hk hn).symm)
