import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2

/-!
# Forced primes (41, 7) and 3-divisible vs squarefree binary-factor split for composite half-shifts

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R2.H2.R2.H2`
(bounding primes `q ∈ n.primeFactors` with `¬ 4 ∣ q + 1` and `¬ ((q + 1) / 2).Prime` in the
sole-repeated-prime-`3` branch with `800 < n.factorization 3` and `n.factorization 3 % 8 = 4`).

We prove unconditionally:
1. `forced_41_and_7`: since `n.factorization 3 % 8 = 4`, `41 ∣ 1 + 3 ^ 4 ∣ 1 + 3 ^ e` forces
   `41 ∈ P` (`41 ∣ n`), and `7 ∣ 41 + 1` forces `7 ∈ P` (`7 ∣ n`).
2. `composite_half_dichotomy`: every `q > 5` in `n.primeFactors` with `¬ 4 ∣ q + 1` and
   `¬ ((q + 1) / 2).Prime` is a simple prime of `n` (`n.factorization q = 1`) satisfying either:
   - `H1` (`3`-divisible composite half-shifts): `q % 12 = 5` and `3 ∣ (q + 1) / 2`, or
   - `H2` (`3`-free squarefree composite half-shifts): `q % 12 = 1`, `¬ 3 ∣ q + 1`, and there
     exist two distinct simple prime factors `r₁ < r₂` of `n` (`r₁ ≠ 2, 3`, `r₂ ≠ 2, 3`) with
     `2 * (r₁ * r₂) ∣ q + 1`.

Credit: @dguera
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8 = 4 →
    41 ∣ n → 7 ∣ n →
    (∀ d ∈ ({916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, 5 < q → q % 12 = 5 → 3 ∣ (q + 1) / 2 → ¬ ((q + 1) / 2).Prime → q ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8 = 4 →
    41 ∣ n → 7 ∣ n →
    (∀ d ∈ ({916, 932, 1028, 1084, 1108, 1228, 1388, 1396, 1412, 1468, 1532, 1604, 1684, 1724, 1732, 1772, 1796} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ q ∈ n.primeFactors, 5 < q → q % 12 = 1 → ¬ 3 ∣ q + 1 → ¬ ((q + 1) / 2).Prime →
      (∃ r₁ ∈ n.primeFactors, ∃ r₂ ∈ n.primeFactors,
        5 ≤ r₁ ∧ r₁ < r₂ ∧ 2 * (r₁ * r₂) ∣ q + 1) → q ≤ A

theorem forced_41_and_7 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ q ∈ P, (q + 1) = 2 ^ (a + 1) * 3 ^ e * ∏ q ∈ P, q)
    (he : e % 8 = 4) : 41 ∈ P ∧ 7 ∈ P := by
  obtain ⟨closed, _, _, _, _, _, roots, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have h41dvd : 41 ∣ 1 + 3 ^ e :=
    (by decide : 41 ∣ 1 + 3 ^ 4).trans (one_add_pow_dvd_of_odd_mul (z := 3) (e0 := 4) he)
  have m41 : 41 ∈ P := roots 41 (by norm_num) (by decide) (by simp) h41dvd
  have m7 : 7 ∈ P := closed 7 (by norm_num) (by decide) (by simp) 41 m41 (by decide)
  exact ⟨m41, m7⟩

theorem composite_half_dichotomy {a e q : ℕ} {P : Finset ℕ}
    (hP : ∀ r ∈ P, r.Prime ∧ r ≠ 2)
    (E : (2 ^ a + 1) * (1 + 3 ^ e) * ∏ r ∈ P, (r + 1) = 2 ^ (a + 1) * 3 ^ e * ∏ r ∈ P, r)
    (hqP : q ∈ P) (hq5 : 5 < q) (h4 : ¬ 4 ∣ q + 1) (hhalf : ¬ ((q + 1) / 2).Prime) :
    (q % 12 = 5 ∧ 3 ∣ (q + 1) / 2) ∨
      (q % 12 = 1 ∧ ¬ 3 ∣ q + 1 ∧ ∃ r₁ ∈ P, ∃ r₂ ∈ P,
        5 ≤ r₁ ∧ r₁ < r₂ ∧ 2 * (r₁ * r₂) ∣ q + 1) := by
  obtain ⟨closed, _, _, _, _, noSquare, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  have hqp : q.Prime := (hP q hqP).1
  have hq_odd : q % 2 = 1 := hqp.eq_two_or_odd.resolve_left (hP q hqP).2
  have hq3_ne0 : q % 3 ≠ 0 := fun h0 => by
    have heq := (hqp.dvd_iff_eq (by decide : 3 ≠ 1)).mp (Nat.dvd_iff_mod_eq_zero.mpr h0)
    omega
  set u := (q + 1) / 2
  have hu_eq : q + 1 = 2 * u := by dsimp [u]; omega
  have hu_odd : u % 2 = 1 := by omega
  have hu_ge3 : 3 ≤ u := by omega
  by_cases h3q : 3 ∣ q + 1
  · left
    have h3u : 3 ∣ u := by obtain ⟨k, hk⟩ := h3q; exact ⟨k / 2, by omega⟩
    exact ⟨by omega, h3u⟩
  · right
    have hq12 : q % 12 = 1 := by
      have hnot2 : q % 3 ≠ 2 := fun h2 => h3q (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
      omega
    let r₁ := u.minFac
    have hr₁p : r₁.Prime := Nat.minFac_prime (by omega : u ≠ 1)
    have hr₁u : r₁ ∣ u := Nat.minFac_dvd u
    have hr₁q : r₁ ∣ q + 1 := hr₁u.trans ⟨2, by rw [hu_eq, mul_comm]⟩
    have hr₁_ne2 : r₁ ≠ 2 := fun h2 => by
      obtain ⟨k, hk⟩ := h2 ▸ hr₁u; omega
    have hr₁_ne3 : r₁ ≠ 3 := fun h3 => h3q (h3 ▸ hr₁q)
    have hr₁_odd : r₁ % 2 = 1 := hr₁p.eq_two_or_odd.resolve_left hr₁_ne2
    have hr₁_ge5 : 5 ≤ r₁ := by have := hr₁p.two_le; omega
    have hr₁P : r₁ ∈ P := closed r₁ hr₁p hr₁_ne2 (by simp [hr₁_ne3]) q hqP hr₁q
    obtain ⟨v, hv⟩ := hr₁u
    have hv_ne0 : v ≠ 0 := by rintro rfl; rw [mul_zero] at hv; omega
    have hv_ne1 : v ≠ 1 := by
      rintro rfl; rw [mul_one] at hv; exact hhalf (hv ▸ hr₁p)
    let r₂ := v.minFac
    have hr₂p : r₂.Prime := Nat.minFac_prime hv_ne1
    have hr₂v : r₂ ∣ v := Nat.minFac_dvd v
    have hr₂u : r₂ ∣ u := hr₂v.trans ⟨r₁, by rw [hv, mul_comm]⟩
    have hr₂q : r₂ ∣ q + 1 := hr₂u.trans ⟨2, by rw [hu_eq, mul_comm]⟩
    have hr₂_ne2 : r₂ ≠ 2 := fun h2 => by
      obtain ⟨k, hk⟩ := h2 ▸ hr₂u; omega
    have hr₂_ne3 : r₂ ≠ 3 := fun h3 => h3q (h3 ▸ hr₂q)
    have hr₂P : r₂ ∈ P := closed r₂ hr₂p hr₂_ne2 (by simp [hr₂_ne3]) q hqP hr₂q
    have hr₁_le_r₂ : r₁ ≤ r₂ := Nat.minFac_le_of_dvd hr₂p.two_le hr₂u
    have hr₁_ne_r₂ : r₁ ≠ r₂ := fun heq => by
      obtain ⟨w, hw⟩ := heq ▸ hr₂v
      have hsq : r₁ * r₁ ∣ q + 1 := ⟨2 * w, by rw [hu_eq, hv, hw]; ring⟩
      exact noSquare r₁ hr₁p hr₁_ne2 (by simp [hr₁_ne3]) q hqP hsq
    have hmul_dvd : 2 * (r₁ * r₂) ∣ q + 1 := by
      obtain ⟨w, hw⟩ := hr₂v
      exact ⟨w, by rw [hu_eq, hv, hw]; ring⟩
    exact ⟨hq12, h3q, r₁, hr₁P, r₂, hr₂P, hr₁_ge5, lt_of_le_of_ne hr₁_le_r₂ hr₁_ne_r₂, hmul_dvd⟩

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 5 (max A1 A2), ?_⟩
  intro n hn hrep hlo hmod hd1 hd2 ha1 ha2 q hq h4 hhalf
  by_cases hq5 : q ≤ 5
  · exact hq5.trans (le_max_left 5 _)
  have hqgt5 : 5 < q := by omega
  have hn0 : n ≠ 0 := hn.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hprime := Nat.prime_of_mem_primeFactors hr
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun h =>
      hr3 ((hrep r).mp ⟨hprime, hr2, (hprime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3pos : 0 < n.factorization 3 := by omega
  have h3mem : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, Nat.dvd_of_factorization_pos h3pos.ne', hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3mem (by decide) hs
  obtain ⟨m41, m7⟩ := forced_41_and_7 hP balance hmod
  have h41n : 41 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp m41).1)
  have h7n : 7 ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp m7).1)
  have hqP : q ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by omega, hq⟩, by simp [show q ≠ 3 by omega]⟩
  rcases composite_half_dichotomy hP balance hqP hqgt5 h4 hhalf with
    ⟨hq12, h3u⟩ | ⟨hq12, hn3q, r₁, hr₁P, r₂, hr₂P, hr₁5, hlt, hmul⟩
  · exact (h1 n hn hrep hlo hmod h41n h7n hd1 hd2 ha1 ha2 q hq hqgt5 hq12 h3u hhalf).trans
      ((le_max_left A1 A2).trans (le_max_right 5 _))
  · have hr₁M : r₁ ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hr₁P).1
    have hr₂M : r₂ ∈ n.primeFactors := Finset.mem_of_mem_erase (Finset.mem_filter.mp hr₂P).1
    exact (h2 n hn hrep hlo hmod h41n h7n hd1 hd2 ha1 ha2 q hq hqgt5 hq12 hn3q hhalf
      ⟨r₁, hr₁M, r₂, hr₂M, hr₁5, hlt, hmul⟩).trans
      ((le_max_right A1 A2).trans (le_max_right 5 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R2_H2_R2_H2_R1
