import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
import Mathlib

/-! Each shallow exponent phase forces a simple prime with a forbidden odd divisor in its shift. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.Erdos1052H2H2R2
  (component_dvd lift_odd_dvd)

private theorem prime_14379237889 : Nat.Prime 14379237889 := by
  refine lucas_primality 14379237889 (29 : ZMod 14379237889) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 14379237889-1 = [2^9, 3^1, 23^1, 191^1, 2131^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^7189618944 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^4793079296 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^625184256 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^75283968 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2131)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (29 : ZMod 14379237889)^6747648 ≠ 1
    reduce_mod_char
    decide

private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  refine lucas_primality 2478250459649 (3 : ZMod 2478250459649) (by reduce_mod_char) (fun q hq hd => ?_)
  rw [show 2478250459649-1 = [2^9, 47^1, 241^1, 427327^1].prod by decide] at hd
  obtain ⟨x,hx,hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^1239125229824 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^52728733184 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^10283196928 ≠ 1
    reduce_mod_char
    decide
  · have he := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 427327)).mp (hq.dvd_of_dvd_pow hqx)
    subst q
    change (3 : ZMod 2478250459649)^5799424 ≠ 1
    reduce_mod_char
    decide


set_option maxRecDepth 50000 in
set_option maxHeartbeats 1500000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  intro n hn S spec sieve mem he16 he64 he128
  dsimp only
  intro repeats
  let e := n.factorization 65537
  let k := padicValNat 2 e
  change 10 ≤ k
  change ∀ p ∈ S, p ∣ 65537 ^ (2 ^ k) + 1 → 2 ^ (k + 16) ∣ p - 1 at repeats
  have ⟨baseprime, _, sq⟩ := (spec 65537).mp mem
  have en : e ≠ 0 := by
    have := (baseprime.pow_dvd_iff_le_factorization hn.2.ne').mp sq
    exact ne_of_gt (by change 0 < n.factorization 65537; omega)
  have basedvd : 65537 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans sq
  have k4 : 4 ≤ k := (padicValNat_dvd_iff_le (p := 2) en).mp (by exact he16)
  let u := ordCompl[2] e
  have he : 2 ^ k * u = e := by
    simpa [u, k, Nat.factorization_def _ Nat.prime_two] using Nat.ordProj_mul_ordCompl_eq_self e 2
  have odd : Odd u := Nat.not_even_iff_odd.mp (fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two en (even_iff_two_dvd.mp h))
  have phase : e % (2 * 2 ^ k) = 2 ^ k := by
    obtain ⟨t, ht⟩ := odd
    have equation : e = (2 * 2 ^ k) * t + 2 ^ k := by rw [← he, ht]; ring
    rw [equation, Nat.mul_add_mod_self_left]
    have hpos : 0 < (2:ℕ)^k := by positivity
    exact Nat.mod_eq_of_lt (by omega)
  have no (q r : ℕ) (pq : q.Prime) (q2 : q ≠ 2) (pr : r.Prime) (r2 : r ≠ 2)
      (raw : q ∣ 65537 ^ (2 ^ k) + 1) (miss : ¬ 2 ^ (k+16) ∣ q-1)
      (shift : r ∣ q+1) (lt : r < 5057)
      (bad : ¬ (r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607 ∨ r=3967)) :
      False := by
    have qdvd := component_dvd hn baseprime basedvd pq q2 (lift_odd_dvd phase raw)
    have qout : q ∉ S := fun hq => miss (repeats q hq raw)
    have lo := pq.factorization_pos_of_dvd hn.2.ne' qdvd
    have hi : ¬ 2 ≤ n.factorization q := fun hv =>
      qout ((spec q).mpr ⟨pq,q2,(pq.pow_dvd_iff_le_factorization hn.2.ne').mpr hv⟩)
    have one : n.factorization q = 1 := by omega
    have rdvd := component_dvd hn pq qdvd pr r2 (by simpa [one] using shift)
    exact bad (sieve r pr rdvd lt)
  by_contra! small
  interval_cases k
  · exact no 4365089 17 (by norm_num) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact he64 (by exact phase)
  · exact he128 (by exact phase)
  · exact no 14379237889 83 prime_14379237889 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact no 2478250459649 163 prime_2478250459649 (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
  · exact no 70657 103 (by norm_num) (by decide) (by decide) (by decide)
      (by decide +kernel) (by decide) (by decide) (by decide) (by decide)
