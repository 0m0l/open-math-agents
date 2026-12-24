import OMAReductions.R_Erdos931_erdos_931_R1_H2_R1
import Mathlib

/-!
When a block of at least four consecutive integers has at most four
distinct prime divisors, its first four entries contain two numbers
whose only possible prime divisors are two and three. Their distance is
at most three. Such a pair begins at a number at most twenty-four,
which bounds the earlier block in the parent's disjoint configurations.
For a support of size four the unresolved configurations are two triples
with at most one such number in each.
-/

namespace OMA.R_Erdos931_erdos_931_R1_H2_R1_H1_R1

open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos931.erdos_931.R1.H1.lean
-- The consecutive and distance-two bounds are due to @ivillar.
private def S23 (y : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ y → p = 2 ∨ p = 3

theorem s23_form (y : ℕ) (hy : 0 < y) (h : S23 y) : ∃ a b : ℕ, y = 2 ^ a * 3 ^ b := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h1 : y = 1
    · exact ⟨0, 0, by simp [h1]⟩
    · have hp := Nat.minFac_prime h1
      obtain ⟨m, hm⟩ := Nat.minFac_dvd y
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, mul_zero] at hm; omega
        · exact h0
      have hmlt : m < y := by
        have h2 := hp.two_le
        have : 2 * m ≤ y.minFac * m := Nat.mul_le_mul_right m h2
        omega
      have hms : S23 m := fun p hpp hpd => h p hpp (hm ▸ Dvd.dvd.mul_left hpd _)
      obtain ⟨a, b, hab⟩ := ih m hmlt hm0 hms
      rcases h _ hp (Nat.minFac_dvd y) with h2 | h3
      · exact ⟨a + 1, b, by rw [hm, h2, hab]; ring⟩
      · exact ⟨a, b + 1, by rw [hm, h3, hab]; ring⟩

theorem pow3_mod80 (d : ℕ) : (3 ^ d % 80 = 1 ∧ d % 4 = 0) ∨ (3 ^ d % 80 = 3 ∧ d % 4 = 1) ∨
    (3 ^ d % 80 = 9 ∧ d % 4 = 2) ∨ (3 ^ d % 80 = 27 ∧ d % 4 = 3) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> omega

theorem pow2_mod5 (a : ℕ) : 2 ^ a % 5 ≠ 0 := by
  intro h
  have h5 : 5 ∣ 2 ^ a := Nat.dvd_of_mod_eq_zero h
  have := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
    ((Nat.Prime.dvd_of_dvd_pow (by norm_num) h5))
  omega

theorem consec (x : ℕ) (hx : 0 < x) (h1 : S23 x) (h2 : S23 (x + 1)) : x ≤ 8 := by
  obtain ⟨a, b, ha⟩ := s23_form x hx h1
  obtain ⟨c, d, hc⟩ := s23_form (x + 1) (by omega) h2
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · -- x = 3^b
    rw [ha0, pow_zero, one_mul] at ha
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · rw [hb0] at ha; omega
    · have hd0 : d = 0 := by
        by_contra hd
        have h3x : 3 ∣ x := by rw [ha]; exact dvd_pow_self 3 (by omega)
        have h3x1 : 3 ∣ x + 1 := by rw [hc]; exact Dvd.dvd.mul_left (dvd_pow_self 3 hd) _
        omega
      rw [hd0, pow_zero, mul_one] at hc
      have hc2 : c ≤ 2 := by
        by_contra hc3
        have h8 : 8 ∣ x + 1 := by
          rw [hc]; exact (Nat.pow_dvd_pow 2 (show 3 ≤ c by omega))
        have := pow3_mod80 b
        rw [← ha] at this
        omega
      have : x + 1 ≤ 4 := by
        rw [hc]; calc 2 ^ c ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hc2
          _ = 4 := by norm_num
      omega
  · -- x even, so c = 0
    have hc0 : c = 0 := by
      by_contra hc'
      have h2x : 2 ∣ x := by rw [ha]; exact Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) _
      have h2x1 : 2 ∣ x + 1 := by rw [hc]; exact Dvd.dvd.mul_right (dvd_pow_self 2 hc') _
      omega
    rw [hc0, pow_zero, one_mul] at hc
    have hb0 : b = 0 := by
      by_contra hb
      have h3x : 3 ∣ x := by rw [ha]; exact Dvd.dvd.mul_left (dvd_pow_self 3 hb) _
      have hd : d ≠ 0 := by
        intro hd; rw [hd, pow_zero] at hc; omega
      have h3x1 : 3 ∣ x + 1 := by rw [hc]; exact dvd_pow_self 3 hd
      omega
    rw [hb0, pow_zero, mul_one] at ha
    have ha3 : a ≤ 3 := by
      by_contra ha4
      have h16 : 16 ∣ x := by rw [ha]; exact Nat.pow_dvd_pow 2 (show 4 ≤ a by omega)
      have h5 := pow2_mod5 a
      have := pow3_mod80 d
      rw [← hc] at this
      rw [← ha] at h5
      omega
    rw [ha]
    calc 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) ha3
      _ = 8 := by norm_num

theorem gap2 (x : ℕ) (hx : 0 < x) (h1 : S23 x) (h2 : S23 (x + 2)) : x ≤ 16 := by
  rcases Nat.even_or_odd x with ⟨y, hy⟩ | hodd
  · have hy0 : 0 < y := by omega
    have hsy : S23 y := fun p hp hpd => h1 p hp (by rw [hy]; exact Dvd.dvd.mul_left hpd _ |>.trans (by rw [← two_mul]))
    have hsy1 : S23 (y + 1) := fun p hp hpd => h2 p hp (by
      have : x + 2 = 2 * (y + 1) := by omega
      rw [this]; exact Dvd.dvd.mul_left hpd _)
    have := consec y hy0 hsy hsy1
    omega
  · obtain ⟨a, b, ha⟩ := s23_form x hx h1
    have ha0 : a = 0 := by
      by_contra ha'
      have : 2 ∣ x := by rw [ha]; exact Dvd.dvd.mul_right (dvd_pow_self 2 ha') _
      obtain ⟨k, hk⟩ := hodd
      omega
    rw [ha0, pow_zero, one_mul] at ha
    rcases Nat.eq_zero_or_pos b with hb0 | hb0
    · rw [hb0] at ha; omega
    · exfalso
      obtain ⟨c, d, hc⟩ := s23_form (x + 2) (by omega) h2
      have h3x : 3 ∣ x := by rw [ha]; exact dvd_pow_self 3 (by omega)
      have hc0 : c = 0 := by
        by_contra hc'
        have : 2 ∣ x + 2 := by rw [hc]; exact Dvd.dvd.mul_right (dvd_pow_self 2 hc') _
        obtain ⟨k, hk⟩ := hodd
        omega
      rw [hc0, pow_zero, one_mul] at hc
      have hd : d ≠ 0 := by intro hd; rw [hd, pow_zero] at hc; omega
      have : 3 ∣ x + 2 := by rw [hc]; exact dvd_pow_self 3 hd
      omega

private theorem smooth_eq_one {x : ℕ} (h : S23 x) (h2 : ¬ 2 ∣ x) (h3 : ¬ 3 ∣ x) :
    x = 1 := by
  by_contra hn
  have hp := Nat.minFac_prime hn
  have hd := Nat.minFac_dvd x
  rcases h _ hp hd with h | h
  · exact h2 (h ▸ hd)
  · exact h3 (h ▸ hd)

private theorem gap3 (x : ℕ) (hx : 0 < x) (h1 : S23 x) (h2 : S23 (x+3)) :
    x ≤ 24 := by
  by_cases h3 : 3 ∣ x
  · obtain ⟨y, hy⟩ := h3
    have hy0 : 0 < y := by omega
    have hsy : S23 y := fun p hp hd => h1 p hp (by rw [hy]; exact Dvd.dvd.mul_left hd _)
    have hsy1 : S23 (y+1) := fun p hp hd => h2 p hp (by
      rw [show x+3 = 3*(y+1) by omega]
      exact Dvd.dvd.mul_left hd _)
    have hbound := consec y hy0 hsy hsy1
    omega
  · by_cases h2d : 2 ∣ x
    · have hnot2 : ¬ 2 ∣ x+3 := by omega
      have hnot3 : ¬ 3 ∣ x+3 := by omega
      have h := smooth_eq_one h2 hnot2 hnot3
      omega
    · have h := smooth_eq_one h1 h2d h3
      omega

private def blockPrimes (n k : ℕ) : Finset ℕ :=
  (∏ i ∈ Icc 1 k, (n+i)).primeFactors

private theorem mem_block_primes {n k i p : ℕ} (hi : 1 ≤ i) (hik : i ≤ k)
    (hp : p.Prime) (hd : p ∣ n+i) : p ∈ blockPrimes n k :=
  Nat.mem_primeFactors.mpr ⟨hp, hd.trans (dvd_prod_of_mem _ (mem_Icc.mpr ⟨hi,hik⟩)),
    prod_ne_zero_iff.mpr fun j hj => by simp at hj; omega⟩

private theorem first_four_smooth (n k : ℕ) (hk : 4 ≤ k) (hcard : (blockPrimes n k).card ≤ 4) :
    ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 4 ∧ S23 (n+i) ∧ S23 (n+j) := by
  classical
  let S := blockPrimes n k
  let good := (Icc 1 4).filter fun i => S23 (n+i)
  let bad := (Icc 1 4).filter fun i => ¬ S23 (n+i)
  have h2 : 2 ∈ S := mem_block_primes (i := 2-n%2) (by omega) (by omega) Nat.prime_two (by omega)
  have h3 : 3 ∈ S := mem_block_primes (i := 3-n%3) (by omega) (by omega) Nat.prime_three (by omega)
  have h3' : 3 ∈ S.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have houtside : ((S.erase 2).erase 3).card ≤ 2 := by
    rw [card_erase_of_mem h3',card_erase_of_mem h2]
    exact Nat.sub_le_sub_right (Nat.sub_le_sub_right hcard 1) 1
  have hchoose (i : ℕ) (hi : i ∈ bad) :
      ∃ p : ℕ, p.Prime ∧ p ∣ n+i ∧ p ≠ 2 ∧ p ≠ 3 := by
    have h := (mem_filter.mp hi).2
    change ¬ S23 (n+i) at h
    simp only [S23, not_forall, not_or] at h
    obtain ⟨p,hp,hd,h2p,h3p⟩ := h
    exact ⟨p,hp,hd,h2p,h3p⟩
  let f (i : ℕ) : ℕ := if hi : i ∈ bad then (hchoose i hi).choose else 0
  have hfo (i : ℕ) (hi : i ∈ bad) :
      (f i).Prime ∧ f i ∣ n+i ∧ f i ≠ 2 ∧ f i ≠ 3 := by
    dsimp only [f]
    rw [dif_pos hi]
    exact (hchoose i hi).choose_spec
  have hbad : bad.card ≤ ((S.erase 2).erase 3).card := by
    apply card_le_card_of_injOn f
    · intro i hi
      have hi' := mem_Icc.mp (mem_filter.mp hi).1
      have h := hfo i hi
      exact mem_erase.mpr ⟨h.2.2.2,mem_erase.mpr ⟨h.2.2.1,
        mem_block_primes hi'.1 (hi'.2.trans hk) h.1 h.2.1⟩⟩
    · intro i hi j hj he
      have hi' := mem_Icc.mp (mem_filter.mp hi).1
      have hj' := mem_Icc.mp (mem_filter.mp hj).1
      have hpi := hfo i hi
      have hpj := (hfo j hj).2.1
      rw [← he] at hpj
      have hp2 := hpi.1.two_le
      have hp4 : f i ≠ 4 := by
        intro heq
        have hprime := hpi.1
        rw [heq] at hprime
        norm_num at hprime
      have hp5 : 5 ≤ f i := by
        have hne2 := hpi.2.2.1
        have hne3 := hpi.2.2.2
        omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hb := Nat.le_of_dvd (by omega : 0 < (n+j)-(n+i)) (Nat.dvd_sub hpj hpi.2.1)
        omega
      · have hb := Nat.le_of_dvd (by omega : 0 < (n+i)-(n+j)) (Nat.dvd_sub hpi.2.1 hpj)
        omega
  have hsum : good.card + bad.card = 4 := by
    simpa [good,bad,Nat.card_Icc] using
      (card_filter_add_card_filter_not (s := Icc (1 : ℕ) 4) (fun i => S23 (n+i)))
  have hgood : 1 < good.card := by have := hbad.trans houtside; omega
  obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.mp hgood
  obtain ⟨hi', hsi⟩ := mem_filter.mp hi
  obtain ⟨hj', hsj⟩ := mem_filter.mp hj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨i,j,(mem_Icc.mp hi').1,hlt,(mem_Icc.mp hj').2,hsi,hsj⟩
  · exact ⟨j,i,(mem_Icc.mp hj').1,hgt,(mem_Icc.mp hi').2,hsj,hsi⟩

private theorem blocks_with_four_primes {n k : ℕ} (hk : 4 ≤ k)
    (hcard : (blockPrimes n k).card ≤ 4) : n ≤ 23 := by
  obtain ⟨i,j,hi,hij,hj,hsi,hsj⟩ := first_four_smooth n k hk hcard
  have hgap : j = i+1 ∨ j = i+2 ∨ j = i+3 := by omega
  rcases hgap with h | h | h
  · have h' : n+j = (n+i)+1 := by omega
    rw [h'] at hsj
    have hbound := consec (n+i) (by omega) hsi hsj
    omega
  · have h' : n+j = (n+i)+2 := by omega
    rw [h'] at hsj
    have hbound := gap2 (n+i) (by omega) hsi hsj
    omega
  · have h' : n+j = (n+i)+3 := by omega
    rw [h'] at hsj
    have hbound := gap3 (n+i) (by omega) hsi hsj
    omega

private def twoSmoothInTriple (n : ℕ) : Prop :=
  ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ j ≤ 3 ∧ S23 (n+i) ∧ S23 (n+j)

private theorem triple_with_two_smooth {n : ℕ} (h : twoSmoothInTriple n) : n ≤ 23 := by
  obtain ⟨i,j,hi,hij,hj,hsi,hsj⟩ := h
  have hg : j = i+1 ∨ j = i+2 := by omega
  rcases hg with h | h
  · rw [show n+j = (n+i)+1 by omega] at hsj
    have hb := consec (n+i) (by omega) hsi hsj
    omega
  · rw [show n+j = (n+i)+2 by omega] at hsj
    have hb := gap2 (n+i) (by omega) hsi hsj
    omega

/-- Two triples with four common prime divisors, each with at most one smooth entry. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n₁ n₂ : ℕ, n₁+3 ≤ n₂ →
    blockPrimes n₁ 3 = blockPrimes n₂ 3 → (blockPrimes n₂ 3).card = 4 →
    ¬ twoSmoothInTriple n₁ → ¬ twoSmoothInTriple n₂ → n₁ ≤ B

/-- The blocks have at least five common prime divisors. -/
def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → ∃ B : ℕ, ∀ n₁ n₂ : ℕ, n₁+k₁ ≤ n₂ →
    blockPrimes n₁ k₁ = blockPrimes n₂ k₂ → 5 ≤ (blockPrimes n₂ k₂).card → n₁ ≤ B

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_R1_H2_R1.H1 := by
  intro h1 h2 k₁ k₂ hk₂ hk₁
  obtain ⟨B,hB⟩ := h2 k₁ k₂ hk₂ hk₁
  by_cases hsmall : k₁ = 3
  · subst k₁
    have hk : k₂ = 3 := by omega
    subst k₂
    obtain ⟨A,hA⟩ := h1
    refine ⟨max 23 (max A B), ?_⟩
    intro n₁ n₂ hgap heq hcard
    change 4 ≤ (blockPrimes n₂ 3).card at hcard
    by_cases h : (blockPrimes n₂ 3).card = 4
    · by_cases hfirst : twoSmoothInTriple n₁
      · exact (triple_with_two_smooth hfirst).trans (le_max_left _ _)
      · by_cases hsecond : twoSmoothInTriple n₂
        · have hb := triple_with_two_smooth hsecond
          omega
        · have hb := hA n₁ n₂ hgap heq h hfirst hsecond
          omega
    · have hb := hB n₁ n₂ hgap heq (by omega)
      omega
  · refine ⟨max 23 B, ?_⟩
    intro n₁ n₂ hgap heq hcard
    change 4 ≤ (blockPrimes n₂ k₂).card at hcard
    by_cases h : (blockPrimes n₂ k₂).card ≤ 4
    · change blockPrimes n₁ k₁ = blockPrimes n₂ k₂ at heq
      have hfirst : (blockPrimes n₁ k₁).card ≤ 4 := by rwa [heq]
      exact (blocks_with_four_primes (by omega : 4 ≤ k₁) hfirst).trans (le_max_left _ _)
    · exact (hB n₁ n₂ hgap heq (by omega)).trans (le_max_right _ _)

end OMA.R_Erdos931_erdos_931_R1_H2_R1_H1_R1
