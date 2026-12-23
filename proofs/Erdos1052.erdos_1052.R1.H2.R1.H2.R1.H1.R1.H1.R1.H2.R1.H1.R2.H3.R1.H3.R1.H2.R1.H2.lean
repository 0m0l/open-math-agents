import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1
import Mathlib

/-!
Proof of hypothesis H2 of Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H3.R1.H3.R1.H2.R1:
count the required ordinary supplies to 166303 in phase nine of P.
-/

open Finset
open scoped BigOperators

namespace PhaseNine166303

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | k + 1, b, e, p =>
    let half := powModFuel k ((b * b) % p) (e / 2) p
    if e % 2 = 1 then (b * half) % p else half

private theorem powModFuel_zmod (p : ℕ) : ∀ (k b e : ℕ), e < 2 ^ k →
    ((powModFuel k b e p : ℕ) : ZMod p) = (b : ZMod p) ^ e
  | 0, b, e, he => by
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModFuel]
  | k + 1, b, e, he => by
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ] at he; omega
    have ih := powModFuel_zmod p k ((b * b) % p) (e / 2) he2
    have hbb : (((b * b) % p : ℕ) : ZMod p) = (b : ZMod p) ^ 2 := by simp [sq]
    rw [hbb, ← pow_mul] at ih
    dsimp [powModFuel]
    split_ifs with hodd
    · simp only [ZMod.natCast_mod, Nat.cast_mul, ih]
      conv_rhs => rw [show e = 2 * (e / 2) + 1 by omega, pow_succ, mul_comm]
    · rw [ih]
      congr 1
      omega

private theorem pow_mod_eq_one {p g k : ℕ} (hlt : p - 1 < 2 ^ k)
    (hmod : powModFuel k g (p - 1) p = 1 % p) : (g : ZMod p) ^ (p - 1) = 1 := by
  have hz := powModFuel_zmod p k g (p - 1) hlt
  rw [hmod] at hz
  simpa using hz.symm

private theorem pow_mod_ne_one {p g e k : ℕ} (hlt : e < 2 ^ k)
    (hmod : powModFuel k g e p % p ≠ 1 % p) : (g : ZMod p) ^ e ≠ 1 := by
  intro heq
  apply hmod
  have hz := (powModFuel_zmod p k g e hlt).trans heq
  have hz' : ((powModFuel k g e p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using hz
  exact (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hz'

private def iterSqMod (b p : ℕ) : ℕ → ℕ
  | 0 => b % p
  | k + 1 => (iterSqMod b p k * iterSqMod b p k) % p

private theorem pow_two_pow_mod (b p : ℕ) : ∀ k : ℕ, (b ^ (2 ^ k)) % p = iterSqMod b p k % p
  | 0 => by simp [iterSqMod]
  | k + 1 => by
    have ih := pow_two_pow_mod b p k
    have hexp : b ^ (2 ^ (k + 1)) = (b ^ (2 ^ k)) * (b ^ (2 ^ k)) := by
      rw [pow_succ, pow_mul, sq]
    rw [hexp, Nat.mul_mod, ih, ← Nat.mul_mod]
    simp [iterSqMod]

private theorem dvd_pow_two_pow_add_one {b p k : ℕ} (hchk : (iterSqMod b p k + 1) % p = 0) :
    p ∣ b ^ (2 ^ k) + 1 := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, pow_two_pow_mod b p k]
  simpa [Nat.add_mod] using hchk

private theorem pr_75270673 : Nat.Prime 75270673 := by
  refine lucas_primality 75270673 ((5 : ℕ) : ZMod 75270673) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 75270673) (g := 5) (k := 30) (by decide) (by decide +kernel)
  · have e : 75270673 - 1 = ([2 ^ 4, 3 ^ 2, 719 ^ 1, 727 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 75270673) (g := 5) (e := (75270673 - 1) / 2) (k := 30) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 75270673) (g := 5) (e := (75270673 - 1) / 3) (k := 30) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 75270673) (g := 5) (e := (75270673 - 1) / 719) (k := 30) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 75270673) (g := 5) (e := (75270673 - 1) / 727) (k := 30) (by decide) (by decide +kernel)

private theorem pr_201891841 : Nat.Prime 201891841 := by
  refine lucas_primality 201891841 ((13 : ℕ) : ZMod 201891841) ?_ (fun q hq hd => ?_)
  · exact pow_mod_eq_one (p := 201891841) (g := 13) (k := 30) (by decide) (by decide +kernel)
  · have e : 201891841 - 1 = ([2 ^ 13, 3 ^ 1, 5 ^ 1, 31 ^ 1, 53 ^ 1] : List ℕ).prod := by decide +kernel
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 201891841) (g := 13) (e := (201891841 - 1) / 2) (k := 30) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 201891841) (g := 13) (e := (201891841 - 1) / 3) (k := 30) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 201891841) (g := 13) (e := (201891841 - 1) / 5) (k := 30) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 201891841) (g := 13) (e := (201891841 - 1) / 31) (k := 30) (by decide) (by decide +kernel)
    · have hq_eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      exact pow_mod_ne_one (p := 201891841) (g := 13) (e := (201891841 - 1) / 53) (k := 30) (by decide) (by decide +kernel)

private theorem seed_avoid_seven (a s : ℕ) (hs : s.Prime) (h8 : s % 8 = 7) :
    ¬ s ∣ 1 + 2 ^ a := by
  intro hd
  rw [add_comm] at hd
  have : Fact s.Prime := ⟨hs⟩
  have hsq := (ZMod.exists_sq_eq_two_iff (p := s) (by omega)).2 (Or.inr h8)
  have hz : (2 : ZMod s) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ s).2 hd
  have he : (2 : ZMod s) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := s)).1 (he ▸ hsq.pow a)
  omega

private theorem even_pow_avoid_three_mod_four (base m s : ℕ) (hs : s.Prime) (h4 : s % 4 = 3)
    (heven : 2 ∣ m) : ¬ s ∣ 1 + base ^ m := by
  intro hd
  obtain ⟨k, rfl⟩ := heven
  have : Fact s.Prime := ⟨hs⟩
  have hz : ((1 + base ^ (2 * k) : ℕ) : ZMod s) = 0 := (ZMod.natCast_eq_zero_iff _ s).mpr hd
  have hsq : IsSquare (-1 : ZMod s) := ⟨(base : ZMod s) ^ k, by
    symm
    rw [← sq, ← pow_mul, mul_comm k 2]
    push_cast at hz
    linear_combination hz⟩
  have hmod := (ZMod.exists_sq_eq_neg_one_iff (p := s)).1 hsq
  omega

private theorem layer_dvd_pow_add_one (b m : ℕ) (hm : m ≠ 0) :
    b ^ (2 ^ m.factorization 2) + 1 ∣ 1 + b ^ m := by
  have hsplit : 2 ^ m.factorization 2 * ordCompl[2] m = m :=
    Nat.ordProj_mul_ordCompl_eq_self m 2
  have hodd : Odd (ordCompl[2] m) := by
    rw [Nat.odd_iff]
    have hnd := Nat.not_dvd_ordCompl Nat.prime_two hm
    omega
  have h := hodd.nat_add_dvd_pow_add_pow (b ^ (2 ^ m.factorization 2)) 1
  rw [one_pow, ← pow_mul, hsplit, Nat.add_comm (b ^ m) 1] at h
  exact h

private theorem z_val_split {n P Q z w : ℕ} (hn0 : n ≠ 0) (hnd2 : ¬ z ∣ 2)
    (hbal : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n)
    (hB_sub : ({2, P, Q, z, w} : Finset ℕ) ⊆ n.primeFactors)
    (hd1 : 2 ∉ ({P, Q, z, w} : Finset ℕ))
    (hd2 : P ∉ ({Q, z, w} : Finset ℕ))
    (hd3 : Q ∉ ({z, w} : Finset ℕ))
    (hd4 : z ≠ w)
    (hU_e1 : ∀ r ∈ n.primeFactors.filter (fun r => r ∉ ({2, P, Q, z, w} : Finset ℕ)),
      n.factorization r = 1)
    (hv2 : ¬ z ∣ 1 + 2 ^ n.factorization 2)
    (hvP : ¬ z ∣ 1 + P ^ n.factorization P)
    (hvQ : ¬ z ∣ 1 + Q ^ n.factorization Q)
    (hvz : ¬ z ∣ 1 + z ^ n.factorization z)
    (hvw : (1 + w ^ n.factorization w).factorization z = 1) :
    (∑ r ∈ n.primeFactors.filter (fun r => r ∉ ({2, P, Q, z, w} : Finset ℕ)),
      (r + 1).factorization z) + 1 = n.factorization z := by
  let B : Finset ℕ := {2, P, Q, z, w}
  let U : Finset ℕ := n.primeFactors.filter (fun r => r ∉ B)
  have hU_eq : U = n.primeFactors \ B := by
    ext x
    simp [U, B, mem_sdiff]
  have hlhs : (∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r)).factorization z =
      (∑ r ∈ U, (r + 1).factorization z) +
      (∑ r ∈ B, (1 + r ^ n.factorization r).factorization z) := by
    rw [Nat.factorization_prod (g := fun r => 1 + r ^ n.factorization r) (fun r _ => by omega),
      Finsupp.finsetSum_apply]
    have hsplit := Finset.sum_sdiff hB_sub (f := fun r => (1 + r ^ n.factorization r).factorization z)
    rw [← hU_eq] at hsplit
    rw [← hsplit]
    congr 1
    refine Finset.sum_congr rfl (fun r hrU => ?_)
    rw [hU_e1 r hrU, pow_one, add_comm]
  have hB_sum : (∑ r ∈ B, (1 + r ^ n.factorization r).factorization z) = 1 := by
    dsimp [B]
    rw [sum_insert hd1, sum_insert hd2, sum_insert hd3, sum_pair hd4,
      Nat.factorization_eq_zero_of_not_dvd hv2,
      Nat.factorization_eq_zero_of_not_dvd hvP,
      Nat.factorization_eq_zero_of_not_dvd hvQ,
      Nat.factorization_eq_zero_of_not_dvd hvz,
      hvw]
    rfl
  have hrhs : (2 * n).factorization z = n.factorization z := by
    rw [Nat.factorization_mul (by decide) hn0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd2, zero_add]
  have heq := congrArg (fun x : ℕ => x.factorization z) hbal
  rw [hlhs, hB_sum, hrhs] at heq
  exact heq

end PhaseNine166303

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1_H2_R1.H2
  dsimp only
  intro n S hn hS _hfloor h5 hloc _hQS hQ4096 hS_eq hvP
  let P : ℕ := 59649589127497217
  let Q : ℕ := 5704689200685129054721
  let z : ℕ := 166303
  let w : ℕ := 201891841
  let F : Finset ℕ := {3, 5, 7, 19, 31, 223, 607, 3967, 8191}
  obtain ⟨hn_pos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  have hn0 : n ≠ 0 := hn_pos.ne'
  have hbal : ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) = 2 * n :=
    (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn0).symm.trans hsum
  have hz_in_S : z ∈ S := by rw [hS_eq]; exact mem_insert_self _ _
  have hP_in_S : P ∈ S := by rw [hS_eq]; exact mem_insert_of_mem (mem_insert_self _ _)
  have hQ_in_S : Q ∈ S := by
    rw [hS_eq]; exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨hz_pr, _, hz_sq⟩ := (hS z).mp hz_in_S
  obtain ⟨hP_pr, _, hP_sq⟩ := (hS P).mp hP_in_S
  obtain ⟨hQ_pr, _, hQ_sq⟩ := (hS Q).mp hQ_in_S
  have hz_mem_pf : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hz_pr, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hz_sq, hn0⟩
  have hP_mem_pf : P ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hP_pr, (dvd_pow_self P (by decide : 2 ≠ 0)).trans hP_sq, hn0⟩
  have hQ_mem_pf : Q ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hQ_pr, (dvd_pow_self Q (by decide : 2 ≠ 0)).trans hQ_sq, hn0⟩
  have hez_ge2 : 2 ≤ n.factorization z := (hz_pr.pow_dvd_iff_le_factorization hn0).mp hz_sq
  have heP_ge2 : 2 ≤ n.factorization P := (hP_pr.pow_dvd_iff_le_factorization hn0).mp hP_sq
  have h_shift_dvd : ∀ r ∈ n.primeFactors, 1 + r ^ n.factorization r ∣ 2 * n := fun r hr => by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem (fun x => 1 + x ^ n.factorization x) hr
  have h_odd_mem : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 * n →
      q ∈ n.primeFactors ∧ (q ∉ S → n.factorization q = 1) := by
    intro q hqp hq2 hq2n
    have hqn : q ∣ n := (hqp.coprime_iff_not_dvd.mpr (fun h =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h))).dvd_of_dvd_mul_left hq2n
    have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqn, hn0⟩
    refine ⟨hqpf, fun hqnotS => ?_⟩
    have hnot_sq : ¬ q ^ 2 ∣ n := fun hsq => hqnotS ((hS q).mpr ⟨hqp, hq2, hsq⟩)
    have hlt2 : n.factorization q < 2 := by
      by_contra hge2
      exact hnot_sq ((hqp.pow_dvd_iff_le_factorization hn0).mpr (by omega))
    have hge1 : 1 ≤ n.factorization q := hqp.factorization_pos_of_dvd hn0 hqn
    omega
  have h_forbid_small : ∀ q : ℕ, q.Prime → q ≠ 2 → q < 50000 → q ∉ insert 16381 F →
      ¬ q ∣ 2 * n := by
    intro q hqp hq2 hqlt hqnotF hq2n
    have hqnotS : q ∉ S := by
      rw [hS_eq]
      intro hmem
      rcases mem_insert.mp hmem with h1 | h2
      · change q = 166303 at h1; omega
      · rcases mem_insert.mp h2 with h3 | h4
        · change q = 59649589127497217 at h3; omega
        · have h5' := mem_singleton.mp h4
          change q = 5704689200685129054721 at h5'; omega
    obtain ⟨hqpf, heq1_imp⟩ := h_odd_mem q hqp hq2 hq2n
    exact hqnotF (hloc q hqp hq2 (Nat.dvd_of_mem_primeFactors hqpf) (heq1_imp hqnotS) hqlt)
  -- 1. 256 ∣ n.factorization 166303
  have h256_ez : 256 ∣ n.factorization z := by
    by_contra hnot256
    have hez0 : n.factorization z ≠ 0 := by omega
    have hk_lt : (n.factorization z).factorization 2 < 8 := by
      by_contra hge8
      have hd : 2 ^ 8 ∣ n.factorization z :=
        (Nat.pow_dvd_pow 2 (show 8 ≤ (n.factorization z).factorization 2 by omega)).trans
          (Nat.ordProj_dvd (n.factorization z) 2)
      exact hnot256 (by simpa using hd)
    have hlayer : z ^ (2 ^ (n.factorization z).factorization 2) + 1 ∣ 2 * n :=
      (PhaseNine166303.layer_dvd_pow_add_one z (n.factorization z) hez0).trans
        (h_shift_dvd z hz_mem_pf)
    have hcases : (n.factorization z).factorization 2 = 0 ∨
        (n.factorization z).factorization 2 = 1 ∨
        (n.factorization z).factorization 2 = 2 ∨
        (n.factorization z).factorization 2 = 3 ∨
        (n.factorization z).factorization 2 = 4 ∨
        (n.factorization z).factorization 2 = 5 ∨
        (n.factorization z).factorization 2 = 6 ∨
        (n.factorization z).factorization 2 = 7 := by omega
    rcases hcases with hk | hk | hk | hk | hk | hk | hk | hk <;> rw [hk] at hlayer
    · exact h_forbid_small 5197 (by norm_num) (by decide) (by decide) (by decide)
        ((PhaseNine166303.dvd_pow_two_pow_add_one (b := z) (p := 5197) (k := 0) (by decide +kernel)).trans hlayer)
    · exact h_forbid_small 29 (by norm_num) (by decide) (by decide) (by decide)
        ((PhaseNine166303.dvd_pow_two_pow_add_one (b := z) (p := 29) (k := 1) (by decide +kernel)).trans hlayer)
    · exact h_forbid_small 17 (by norm_num) (by decide) (by decide) (by decide)
        ((PhaseNine166303.dvd_pow_two_pow_add_one (b := z) (p := 17) (k := 2) (by decide +kernel)).trans hlayer)
    · have hp_2n : 75270673 ∣ 2 * n :=
        (PhaseNine166303.dvd_pow_two_pow_add_one (b := z) (p := 75270673) (k := 3) (by decide +kernel)).trans hlayer
      have hp_notS : 75270673 ∉ S := by rw [hS_eq]; decide
      obtain ⟨hp_pf, hp_e1_imp⟩ := h_odd_mem 75270673 PhaseNine166303.pr_75270673 (by decide) hp_2n
      have hp_e1 : n.factorization 75270673 = 1 := hp_e1_imp hp_notS
      have hshift_p : 1 + 75270673 ∣ 2 * n := by
        simpa [hp_e1] using h_shift_dvd 75270673 hp_pf
      have h23_p : 23 ∣ 1 + 75270673 := by decide
      exact h_forbid_small 23 (by norm_num) (by decide) (by decide) (by decide) (h23_p.trans hshift_p)
    · exact h_forbid_small 97 (by norm_num) (by decide) (by decide) (by decide)
        ((PhaseNine166303.dvd_pow_two_pow_add_one (b := z) (p := 97) (k := 4) (by decide +kernel)).trans hlayer)
    · exact h_forbid_small 1153 (by norm_num) (by decide) (by decide) (by decide)
        ((PhaseNine166303.dvd_pow_two_pow_add_one (b := z) (p := 1153) (k := 5) (by decide +kernel)).trans hlayer)
    · exact h_forbid_small 40193 (by norm_num) (by decide) (by decide) (by decide)
        ((PhaseNine166303.dvd_pow_two_pow_add_one (b := z) (p := 40193) (k := 6) (by decide +kernel)).trans hlayer)
    · exact h_forbid_small 257 (by norm_num) (by decide) (by decide) (by decide)
        ((PhaseNine166303.dvd_pow_two_pow_add_one (b := z) (p := 257) (k := 7) (by decide +kernel)).trans hlayer)
  -- 2 & 3. 201891841 ∈ n.primeFactors ∧ n.factorization 201891841 = 1
  have heP_fac2 : (n.factorization P).factorization 2 = 9 := by
    rw [Nat.factorization_def (n.factorization P) Nat.prime_two]
    exact hvP
  have hw_2n : w ∣ 2 * n := by
    have hlayerP : P ^ (2 ^ (n.factorization P).factorization 2) + 1 ∣ 2 * n :=
      (PhaseNine166303.layer_dvd_pow_add_one P (n.factorization P) (by omega)).trans
        (h_shift_dvd P hP_mem_pf)
    rw [heP_fac2] at hlayerP
    exact (PhaseNine166303.dvd_pow_two_pow_add_one (b := P) (p := w) (k := 9) (by decide +kernel)).trans hlayerP
  have hw_notS : w ∉ S := by rw [hS_eq]; decide
  obtain ⟨hw_pf, hw_e1_imp⟩ := h_odd_mem w PhaseNine166303.pr_201891841 (by decide) hw_2n
  have hw_e1 : n.factorization w = 1 := hw_e1_imp hw_notS
  -- 4. Exact valuation of z = 166303 across primeFactors
  have h2_mem_pf : 2 ∈ n.primeFactors := by
    have h5_pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hn0⟩
    have hsub : ({5, Q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx'
      · exact h5_pf
      · rw [mem_singleton.mp hx']; exact hQ_mem_pf
    have hprod_dvd : (1 + 5 ^ n.factorization 5) * (1 + Q ^ n.factorization Q) ∣ 2 * n := by
      rw [← hbal]
      simpa [show (5 : ℕ) ≠ Q by decide] using
        Finset.prod_dvd_prod_of_subset ({5, Q} : Finset ℕ) n.primeFactors
          (fun r => 1 + r ^ n.factorization r) hsub
    have h2_5 : 2 ∣ 1 + 5 ^ n.factorization 5 := by
      have hodd : Odd (5 ^ n.factorization 5) := Odd.pow (by decide)
      obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
    have h2_Q : 2 ∣ 1 + Q ^ n.factorization Q := by
      have hodd : Odd (Q ^ n.factorization Q) := (hQ_pr.odd_of_ne_two (by decide)).pow
      obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
    have h4_2n : 4 ∣ 2 * n := (Nat.mul_dvd_mul h2_5 h2_Q).trans hprod_dvd
    have h2n : 2 ∣ n := by omega
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hB_sub : ({2, P, Q, z, w} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx1
    · exact h2_mem_pf
    · rcases mem_insert.mp hx1 with rfl | hx2
      · exact hP_mem_pf
      · rcases mem_insert.mp hx2 with rfl | hx3
        · exact hQ_mem_pf
        · rcases mem_insert.mp hx3 with rfl | hx4
          · exact hz_mem_pf
          · rw [mem_singleton.mp hx4]; exact hw_pf
  have hU_e1 : ∀ r ∈ n.primeFactors.filter (fun r => r ∉ ({2, P, Q, z, w} : Finset ℕ)),
      n.factorization r = 1 := by
    intro r hrU
    have hr_pf : r ∈ n.primeFactors := (mem_filter.mp hrU).1
    have hr_notB : r ∉ ({2, P, Q, z, w} : Finset ℕ) := (mem_filter.mp hrU).2
    have hr_ne2 : r ≠ 2 := fun h => hr_notB (by rw [h]; exact mem_insert_self _ _)
    have hr_notS : r ∉ S := by
      rw [hS_eq]
      intro hmem
      apply hr_notB
      rcases mem_insert.mp hmem with rfl | h1
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
      · rcases mem_insert.mp h1 with rfl | h2
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · rw [mem_singleton.mp h2]
          exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
    have hr_2n : r ∣ 2 * n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr_pf) 2
    exact (h_odd_mem r (Nat.prime_of_mem_primeFactors hr_pf) hr_ne2 hr_2n).2 hr_notS
  have hevenP : 2 ∣ n.factorization P := by
    have hd : 2 ^ 9 ∣ n.factorization P := heP_fac2 ▸ Nat.ordProj_dvd (n.factorization P) 2
    exact (show 2 ∣ 2 ^ 9 by decide).trans hd
  have hevenQ : 2 ∣ n.factorization Q := (show 2 ∣ 4096 by decide).trans hQ4096
  have hvz : ¬ z ∣ 1 + z ^ n.factorization z := by
    intro hd
    have hpow : z ∣ z ^ n.factorization z := dvd_pow_self z (by omega)
    exact hz_pr.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  have hvw : (1 + w ^ n.factorization w).factorization z = 1 := by
    have hmul_w : 1 + w ^ n.factorization w = z * 1214 := by rw [hw_e1]; decide
    have hnd_w : ¬ z ∣ 1214 := by decide
    rw [hmul_w, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      hz_pr.factorization, Finsupp.single_eq_same,
      Nat.factorization_eq_zero_of_not_dvd hnd_w, add_zero]
  have hsum_eq := PhaseNine166303.z_val_split hn0 (by decide) hbal hB_sub
    (by decide) (by decide) (by decide) (by decide) hU_e1
    (PhaseNine166303.seed_avoid_seven (n.factorization 2) z hz_pr (by decide))
    (PhaseNine166303.even_pow_avoid_three_mod_four P (n.factorization P) z hz_pr (by decide) hevenP)
    (PhaseNine166303.even_pow_avoid_three_mod_four Q (n.factorization Q) z hz_pr (by decide) hevenQ)
    hvz hvw
  have hez_ge256 : 256 ≤ n.factorization z := Nat.le_of_dvd (by omega) h256_ez
  have h255 : 255 ≤ ∑ r ∈ n.primeFactors.filter (fun r => r ∉ ({2, P, Q, z, w} : Finset ℕ)),
      (r + 1).factorization z := by omega
  have hex_U : ∃ r ∈ n.primeFactors.filter (fun r => r ∉ ({2, P, Q, z, w} : Finset ℕ)),
      z ∣ r + 1 := by
    by_contra! hall
    have hzero : (∑ r ∈ n.primeFactors.filter (fun r => r ∉ ({2, P, Q, z, w} : Finset ℕ)),
        (r + 1).factorization z) = 0 :=
      Finset.sum_eq_zero (fun r hr => Nat.factorization_eq_zero_of_not_dvd (hall r hr))
    omega
  exact ⟨h256_ez, hw_pf, hw_e1, hsum_eq, h255, hex_U⟩
