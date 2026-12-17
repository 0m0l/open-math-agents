import OMAStatements.S_oeis_a268914
import Mathlib

-- Reduction oeis-a268914.R1 of A268914: Minimum difference between two distinct primes whose sum is 2*prime(n), n>4.
-- Credit: @hafidh561
-- H1 is the prime-triplet case (0,6,12) of Dickson's / Hardy--Littlewood's prime k-tuple conjecture.
-- H2 is the same conjecture for the three admissible linear forms Q(n+1)-1, Q(n+1)-1-6k, Q(n+1)-1+6k
-- with Q = 3 * prod_{1<=m<k} (6m+1).  From H2 the target follows completely: Q(n+1)-1 = -1 mod (6m+1)
-- makes p-6m composite for every m<k, and the arithmetic lemma `realizes_of` shows that this forces the
-- minimal difference to be 12k.  Each H becomes its own step once this file is accepted.

namespace OMA.R_oeis_a268914_R1

open OMA.S_oeis_a268914

/-! Reduction of A268914.

`H1` is the prime-triplet conjecture for the pattern `(p-6, p, p+6)` (the admissible
3-tuple `(0,6,12)` of Dickson's conjecture / Hardy--Littlewood).
`H2` is the same conjecture for three admissible linear forms in an arithmetic
progression, with the modulus chosen so that the minimality condition is forced by
congruences: the step from `H2` to the target is proved completely below.
Each H becomes its own step once this file is accepted. -/

def H1 : Prop := {p : ℕ | p.Prime ∧ (p - 6).Prime ∧ (p + 6).Prime}.Infinite

def H2 : Prop := ∀ k : ℕ, 2 ≤ k →
  {n : ℕ | ((3 * (Finset.Ico 1 k).prod (fun m => 6 * m + 1)) * (n + 1) - 1).Prime ∧
    ((3 * (Finset.Ico 1 k).prod (fun m => 6 * m + 1)) * (n + 1) - 1 - 6 * k).Prime ∧
    ((3 * (Finset.Ico 1 k).prod (fun m => 6 * m + 1)) * (n + 1) - 1 + 6 * k).Prime}.Infinite

lemma not_prime_of_dvd {q a : ℕ} (hq1 : 1 < q) (hlt : q < a) (hdvd : q ∣ a) : ¬ a.Prime := by
  intro ha
  rcases ha.eq_one_or_self_of_dvd q hdvd with h | h
  · omega
  · omega

lemma good_one {p : ℕ} (hp : p.Prime) (h1 : (p - 6).Prime) (h2 : (p + 6).Prime) :
    realizesMinimalDifference 1 p := by
  have hp8 : 8 ≤ p := by have := h1.two_le; omega
  have hpne2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hpne2
  refine ⟨hp, h1, h2, ?_⟩
  intro a b ha hb hab hsum
  have hd : b - a = 2 * (p - a) := by omega
  have hpos : 0 < p - a := by omega
  by_contra hcon
  push_neg at hcon
  have h2d : 2 * (p - a) < 12 := by omega
  have hlt6 : p - a < 6 := by omega
  have hae : a = p - (p - a) := by omega
  interval_cases h : p - a
  · have haeven : a % 2 = 0 := by omega
    exact not_prime_of_dvd (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero haeven) ha
  · have hp3 : p % 3 ≠ 0 := by
      intro h3
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
    have hb_eq : b = p + 2 := by omega
    have ha_eq : a = p - 2 := by omega
    have h3tri : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h3tri with h3 | h3 | h3
    · exact hp3 h3
    · have : b % 3 = 0 := by omega
      exact not_prime_of_dvd (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero this) hb
    · have : a % 3 = 0 := by omega
      exact not_prime_of_dvd (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero this) ha
  · have haeven : a % 2 = 0 := by omega
    exact not_prime_of_dvd (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero haeven) ha
  · have hp3 : p % 3 ≠ 0 := by
      intro h3
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h3
      rcases hp.eq_one_or_self_of_dvd 3 hdvd with h | h <;> omega
    have hb_eq : b = p + 4 := by omega
    have ha_eq : a = p - 4 := by omega
    have h3tri : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases h3tri with h3 | h3 | h3
    · exact hp3 h3
    · have : a % 3 = 0 := by omega
      exact not_prime_of_dvd (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero this) ha
    · have : b % 3 = 0 := by omega
      exact not_prime_of_dvd (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero this) hb
  · have haeven : a % 2 = 0 := by omega
    exact not_prime_of_dvd (by norm_num) (by omega) (Nat.dvd_of_mod_eq_zero haeven) ha

lemma realizes_of {k p : ℕ} (hk : 0 < k) (hp : p.Prime) (hp3 : p % 3 = 2)
    (hk1 : (p - 6 * k).Prime) (hk2 : (p + 6 * k).Prime)
    (hexcl : ∀ m : ℕ, 0 < m → m < k → ¬ (p - 6 * m).Prime) :
    realizesMinimalDifference k p := by
  have hp8 : 8 ≤ p := by have := hk1.two_le; omega
  have hpne2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hpne2
  refine ⟨hp, hk1, hk2, ?_⟩
  intro a b ha hb hab hsum
  have hd : b - a = 2 * (p - a) := by omega
  have hpos : 0 < p - a := by omega
  by_contra hcon
  push_neg at hcon
  have hdlt : p - a < 6 * k := by omega
  -- a is odd
  have haodd : a % 2 = 1 := by
    rcases ha.eq_two_or_odd with h2 | h2
    · have hb2 : 2 ∣ b := by
        refine ⟨p - 1, ?_⟩
        omega
      have := hb.eq_one_or_self_of_dvd 2 hb2
      omega
    · exact h2
  have heven : (p - a) % 2 = 0 := by omega
  have h3tri : (p - a) % 3 = 0 ∨ (p - a) % 3 = 1 ∨ (p - a) % 3 = 2 := by omega
  rcases h3tri with h3 | h3 | h3
  · -- 3 divides the half-difference, so 6 does
    have h2d : 2 ∣ p - a := Nat.dvd_of_mod_eq_zero heven
    have h3d : 3 ∣ p - a := Nat.dvd_of_mod_eq_zero h3
    have h6 : 6 ∣ p - a := by
      have := (by decide : Nat.Coprime 2 3).mul_dvd_of_dvd_of_dvd h2d h3d
      simpa using this
    obtain ⟨m, hm⟩ := h6
    have hmpos : 0 < m := by omega
    have hmk : m < k := by omega
    have hpm : p - 6 * m = a := by omega
    exact hexcl m hmpos hmk (hpm ▸ ha)
  · -- p - a = 1 mod 3 makes b a multiple of 3
    have hb3 : b % 3 = 0 := by omega
    have hb_eq3 : b = 3 := by
      have := hb.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hb3)
      omega
    omega
  · -- p - a = 2 mod 3 makes a a multiple of 3
    have ha3 : a % 3 = 0 := by omega
    have ha_eq3 : a = 3 := by
      have := ha.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero ha3)
      omega
    have hq5 : 5 ≤ p - 6 * k := by
      have h2le := hk1.two_le
      have hne2 : p - 6 * k ≠ 2 := by
        intro h
        have : (p - 6 * k) % 3 = 2 := by omega
        omega
      have hne3 : p - 6 * k ≠ 3 := by
        intro h
        have : (p - 6 * k) % 3 = 2 := by omega
        omega
      rcases hk1.eq_two_or_odd with h2 | ho
      · omega
      · omega
    have hfin : 12 * k ≤ b - a := by omega
    exact absurd hfin (by omega)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a268914.main := by
  intro h1 h2 k hk
  by_cases hk1 : k = 1
  · subst hk1
    exact Set.Infinite.mono (fun p hp => good_one hp.1 hp.2.1 hp.2.2) h1
  · have hk2 : 2 ≤ k := by omega
    have hH2 := h2 k hk2
    set R : ℕ := (Finset.Ico 1 k).prod (fun m => 6 * m + 1) with hR
    set Q : ℕ := 3 * R with hQ
    have hRpos : 0 < R := by
      rw [hR]
      exact Finset.prod_pos (fun m hm => by omega)
    have hQpos : 0 < Q := by omega
    have hH2' : {n : ℕ | (Q * (n + 1) - 1).Prime ∧ (Q * (n + 1) - 1 - 6 * k).Prime ∧
        (Q * (n + 1) - 1 + 6 * k).Prime}.Infinite := by
      simpa [hQ, hR] using hH2
    set N0 : ℕ := 12 * k + 2 with hN0
    have hfin : {n : ℕ | ¬ N0 ≤ n}.Finite := by
      refine (Set.finite_Iio N0).subset ?_
      intro n hn
      simp only [Set.mem_setOf_eq, Set.mem_Iio] at hn ⊢
      omega
    have hInf : {n : ℕ | (Q * (n + 1) - 1).Prime ∧ (Q * (n + 1) - 1 - 6 * k).Prime ∧
        (Q * (n + 1) - 1 + 6 * k).Prime ∧ N0 ≤ n}.Infinite := by
      have hs := hH2'.sdiff hfin
      convert hs using 1
      ext n
      simp only [Set.mem_sdiff, Set.mem_setOf_eq]
      tauto
    have hmono : StrictMono (fun n : ℕ => Q * (n + 1) - 1) := by
      intro a b hab
      have h1 : Q * (a + 1) < Q * (b + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hQpos
      have hpa : 0 < Q * (a + 1) := Nat.mul_pos hQpos (by omega)
      show Q * (a + 1) - 1 < Q * (b + 1) - 1
      omega
    have hinj : Set.InjOn (fun n : ℕ => Q * (n + 1) - 1)
        {n : ℕ | (Q * (n + 1) - 1).Prime ∧ (Q * (n + 1) - 1 - 6 * k).Prime ∧
          (Q * (n + 1) - 1 + 6 * k).Prime ∧ N0 ≤ n} := hmono.injective.injOn
    have himg := hInf.image hinj
    refine himg.mono ?_
    rintro p ⟨n, hn, rfl⟩
    refine realizes_of (k := k) (p := Q * (n + 1) - 1) (by omega) hn.1 ?_ hn.2.1 hn.2.2.1 ?_
    · -- p ≡ 2 mod 3
      have hQe : Q = 3 * R := hQ
      have hp1 : Q * (n + 1) - 1 + 1 = 3 * (R * (n + 1)) := by
        have hpos : 0 < Q * (n + 1) := Nat.mul_pos hQpos (by omega)
        rw [Nat.sub_add_cancel (by omega), hQe]
        ring
      omega
    · -- the excluded closer pairs
      intro m hm hmk hprime
      have hmem : m ∈ Finset.Ico 1 k := by
        simp only [Finset.mem_Ico]; omega
      have hqR : (6 * m + 1) ∣ R := by
        rw [hR]
        exact Finset.dvd_prod_of_mem _ hmem
      have hqQ : (6 * m + 1) ∣ Q := by
        rw [hQ]
        exact dvd_mul_of_dvd_right hqR 3
      have hp1 : Q * (n + 1) - 1 + 1 = Q * (n + 1) := by
        have hpos : 0 < Q * (n + 1) := Nat.mul_pos hQpos (by omega)
        omega
      have hqdp : (6 * m + 1) ∣ (Q * (n + 1) - 1 + 1) := by
        rw [hp1]
        exact hqQ.mul_right (n + 1)
      have hqd0 : (6 * m + 1) ∣ (Q * (n + 1) - (6 * m + 1)) := by
        have h := Nat.dvd_sub hqdp (dvd_refl (6 * m + 1))
        rwa [hp1] at h
      have heq2 : Q * (n + 1) - (6 * m + 1) = Q * (n + 1) - 1 - 6 * m := by
        rw [Nat.sub_sub, show 1 + 6 * m = 6 * m + 1 by omega]
      have hqd : (6 * m + 1) ∣ (Q * (n + 1) - 1 - 6 * m) := heq2 ▸ hqd0
      have hlt : 6 * m + 1 < Q * (n + 1) - 1 - 6 * m := by
        have hQ1 : 1 ≤ Q := hQpos
        have hmul : 1 * (n + 1) ≤ Q * (n + 1) := Nat.mul_le_mul_right _ hQ1
        have hnp : n ≤ Q * (n + 1) - 1 := by omega
        have hnN : N0 ≤ n := hn.2.2.2
        have hnk : 12 * m + 14 ≤ n := by
          have hm1 : m + 1 ≤ k := by omega
          have hN0' : N0 = 12 * k + 2 := hN0
          omega
        have hle1 : n - 6 * m ≤ (Q * (n + 1) - 1) - 6 * m := Nat.sub_le_sub_right hnp (6 * m)
        have hgt1 : 6 * m + 1 < n - 6 * m := by omega
        exact lt_of_lt_of_le hgt1 hle1
      exact not_prime_of_dvd (by omega) hlt hqd hprime

end OMA.R_oeis_a268914_R1
