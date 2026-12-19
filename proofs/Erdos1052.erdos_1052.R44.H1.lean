import OMAReductions.R_Erdos1052_erdos_1052_R44
import Mathlib

-- Step Erdos1052.erdos_1052.R44.H1 by faddat (claude-code, claude-opus-5-5)
-- Euler and Lucas: modulo a prime r dividing 1 + b ^ (2 ^ k) the class of b has order 2 ^ (k + 1);
-- for b = 2 and k at least 2, r is 1 mod 8, so 2 is a square s ^ 2 and s has order 2 ^ (k + 2).

namespace O6e1052r44

theorem ordz {r : ℕ} [Fact r.Prime] (h2 : r ≠ 2) (y : ZMod r) (k : ℕ) (hm1 : y ^ 2 ^ k = -1) :
    2 ^ (k + 1) ∣ r - 1 := by
  have hne1 : ¬ y ^ 2 ^ k = 1 := by
    rw [hm1]
    intro h
    have h0 : ((2 : ℕ) : ZMod r) = 0 := by push_cast; linear_combination -h
    exact h2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ r).mp h0))
  have hfin : y ^ 2 ^ (k + 1) = 1 := by
    rw [pow_succ, pow_mul, hm1]; norm_num
  have hord := orderOf_eq_prime_pow hne1 hfin
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by positivity)] at hfin
    exact zero_ne_one hfin
  have := ZMod.orderOf_dvd_card_sub_one hy0
  rwa [hord] at this

theorem ordb (b r k : ℕ) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ 1 + b ^ 2 ^ k) :
    2 ^ (k + 1) ∣ r - 1 := by
  haveI := Fact.mk hr
  have h0 := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at h0
  exact ordz h2 (b : ZMod r) k (by linear_combination h0)

theorem odd_ne_two (r k : ℕ) (hd : r ∣ 1 + 2 ^ 2 ^ k) : r ≠ 2 := by
  rintro rfl
  have h1 : 2 ∣ 2 ^ 2 ^ k := dvd_pow_self 2 (by positivity)
  have : 2 ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
  omega

theorem ord2 (r k : ℕ) (hr : r.Prime) (hk : 2 ≤ k) (hd : r ∣ 1 + 2 ^ 2 ^ k) :
    2 ^ (k + 2) ∣ r - 1 := by
  have h2 := odd_ne_two r k hd
  have h1 := ordb 2 r k hr h2 hd
  have h8 : 8 ∣ r - 1 :=
    dvd_trans (by rw [show 8 = 2 ^ 3 by norm_num]; exact pow_dvd_pow 2 (by omega)) h1
  haveI := Fact.mk hr
  have := hr.two_le
  obtain ⟨s, hs⟩ := (ZMod.exists_sq_eq_two_iff h2).mpr (Or.inl (by omega))
  have h0 := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at h0
  apply ordz h2 s (k + 1)
  rw [pow_succ', pow_mul, sq, ← hs]
  linear_combination h0

theorem part1 (a : ℕ) (ha : 1 ≤ a) :
    Odd (a / 2 ^ a.factorization 2) ∧ 1 + 2 ^ 2 ^ a.factorization 2 ∣ 1 + 2 ^ a := by
  have hodd : Odd (a / 2 ^ a.factorization 2) :=
    Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by omega))
  refine ⟨hodd, ?_⟩
  have he := Nat.ordProj_mul_ordCompl_eq_self a 2
  generalize a.factorization 2 = k at hodd he ⊢
  generalize a / 2 ^ k = m at hodd he
  subst he
  rw [pow_mul]
  have := hodd.nat_add_dvd_pow_add_pow (2 ^ 2 ^ k) 1
  rw [one_pow] at this
  rwa [add_comm 1, add_comm 1]

end O6e1052r44

open O6e1052r44 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R44.H1 := by
  refine ⟨fun a ha => ?_, fun k => ⟨fun b r hr h2 hd => ordb b r k hr h2 hd,
    fun hk r hr hd => ?_⟩, ?_⟩
  · dsimp only
    exact part1 a ha
  · have h := ord2 r k hr hk hd
    refine ⟨h, ?_⟩
    have := Nat.le_of_dvd (by have := hr.two_le; omega) h
    omega
  · intro n hn h1 hP
    dsimp only
    have hdiv := (part1 _ h1).2
    generalize (n.factorization 2).factorization 2 = k at hdiv ⊢
    have h2mem : 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), by omega⟩
    have hfac : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
      rw [← hP]; exact Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) h2mem
    have hne1 : 1 + 2 ^ 2 ^ k ≠ 1 := by
      have := Nat.one_le_two_pow (n := 2 ^ k)
      omega
    obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd hne1
    have hr2 := odd_ne_two r k hd
    have hmem : r ∈ n.primeFactors := by
      rcases (Nat.Prime.dvd_mul hr).mp (dvd_trans (dvd_trans hd hdiv) hfac) with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact Nat.mem_primeFactors.mpr ⟨hr, h, by omega⟩
    have := hr.two_le
    refine ⟨fun _ => ⟨r, hmem, ordb 2 r k hr hr2 hd, ?_, hd⟩,
      fun hk => ⟨r, hmem, ord2 r k hr hk hd, ?_, hd⟩⟩
    · have := Nat.le_of_dvd (by omega) (ordb 2 r k hr hr2 hd)
      omega
    · have := Nat.le_of_dvd (by omega) (ord2 r k hr hk hd)
      omega
