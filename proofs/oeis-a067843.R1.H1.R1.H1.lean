import OMAReductions.R_oeis_a067843_R1_H1_R1
import Mathlib

/-!
Step oeis-a067843.R1.H1.R1.H1 (credit: @lennyRug).
If `N = 2 φ(N) + 3` with `N` squarefree then `∏_{p ∣ N} p / (p - 1) > 2`.  Any set of at most 32
primes `≡ 2 (mod 3)`, none equal to `2`, has product of `p / (p - 1)` at most that of the 32
smallest such primes `5, …, 293` (exchange argument), and that product is below `2`.
-/

namespace OMA.A067843

/-- The 32 smallest odd primes congruent to 2 modulo 3. -/
def Q : Finset ℕ :=
  {5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179,
    191, 197, 227, 233, 239, 251, 257, 263, 269, 281, 293}

/-- The local factor `p / (p - 1)`. -/
def f (p : ℕ) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

lemma Q_card : Q.card = 32 := by decide

lemma Q_bounds : ∀ q ∈ Q, 5 ≤ q ∧ q ≤ 293 := by decide

lemma Q_prod : ∏ q ∈ Q, f q < 2 := by
  simp only [Q, f]
  norm_num [Finset.prod_insert]

lemma small_comp : ∀ p ∈ Finset.range 294, p % 3 = 2 → p ≠ 2 → p ∉ Q →
    ∃ d ∈ Finset.range 18, 2 ≤ d ∧ d ∣ p ∧ d < p := by
  decide +kernel

lemma prod_le (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p % 3 = 2 ∧ p ≠ 2) (hc : T.card ≤ 32) :
    ∏ p ∈ T, f p ≤ ∏ q ∈ Q, f q := by
  have hfpos : ∀ p : ℕ, 2 ≤ p → 0 < f p := by
    intro p hp
    have : (2 : ℚ) ≤ p := by exact_mod_cast hp
    exact div_pos (by linarith) (by linarith)
  have hbig : ∀ p ∈ T \ Q, f p ≤ 293 / 292 := by
    intro p hp
    obtain ⟨hpT, hpQ⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpr, h3, h2⟩ := hT p hpT
    have hgt : 293 < p := by
      by_contra hle
      obtain ⟨d, -, hd2, hdv, hlt⟩ := small_comp p (Finset.mem_range.mpr (by omega)) h3 h2 hpQ
      rcases (Nat.dvd_prime hpr).1 hdv with h | h <;> omega
    have : (293 : ℚ) < p := by exact_mod_cast hgt
    rw [f, div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hsmall : ∀ q ∈ Q \ T, (293 / 292 : ℚ) ≤ f q := by
    intro q hq
    obtain ⟨h5, h293⟩ := Q_bounds q (Finset.mem_sdiff.mp hq).1
    have a1 : (5 : ℚ) ≤ q := by exact_mod_cast h5
    have a2 : (q : ℚ) ≤ 293 := by exact_mod_cast h293
    rw [f, div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have hcard : (T \ Q).card ≤ (Q \ T).card := by
    have e1 := Finset.card_sdiff_add_card_inter T Q
    have e2 := Finset.card_sdiff_add_card_inter Q T
    rw [Finset.inter_comm] at e2
    have := Q_card
    omega
  have h1 : ∏ p ∈ T \ Q, f p ≤ (293 / 292 : ℚ) ^ (T \ Q).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun p hp => (hfpos p (hT p (Finset.mem_sdiff.mp hp).1).1.two_le).le) hbig
  have h2 : (293 / 292 : ℚ) ^ (Q \ T).card ≤ ∏ q ∈ Q \ T, f q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun _ _ => by norm_num) hsmall
  have h3 : (293 / 292 : ℚ) ^ (T \ Q).card ≤ (293 / 292 : ℚ) ^ (Q \ T).card :=
    pow_le_pow_right₀ (by norm_num) hcard
  have hI : 0 ≤ ∏ p ∈ T ∩ Q, f p :=
    Finset.prod_nonneg (fun p hp => (hfpos p (hT p (Finset.mem_inter.mp hp).1).1.two_le).le)
  calc ∏ p ∈ T, f p = (∏ p ∈ T ∩ Q, f p) * ∏ p ∈ T \ Q, f p :=
        (Finset.prod_inter_mul_prod_sdiff T Q f).symm
    _ ≤ (∏ p ∈ T ∩ Q, f p) * ∏ q ∈ Q \ T, f q :=
        mul_le_mul_of_nonneg_left (h1.trans (h3.trans h2)) hI
    _ = (∏ p ∈ Q ∩ T, f p) * ∏ q ∈ Q \ T, f q := by rw [Finset.inter_comm]
    _ = ∏ q ∈ Q, f q := Finset.prod_inter_mul_prod_sdiff Q T f

theorem main_lemma (N : ℕ) (hsq : Squarefree N) (hco : Nat.Coprime N 6)
    (h3 : ∀ p ∈ N.primeFactors, p % 3 = 2) (hc : N.primeFactors.card < 33) :
    N ≠ 2 * Nat.totient N + 3 := by
  intro hN
  have hN0 : N ≠ 0 := hsq.ne_zero
  have hT : ∀ p ∈ N.primeFactors, p.Prime ∧ p % 3 = 2 ∧ p ≠ 2 := by
    intro p hp
    refine ⟨Nat.prime_of_mem_primeFactors hp, h3 p hp, ?_⟩
    rintro rfl
    have h2 : 2 ∣ N := Nat.dvd_of_mem_primeFactors hp
    have h6 : 2 ∣ Nat.gcd N 6 := Nat.dvd_gcd h2 (by norm_num)
    rw [hco.gcd_eq_one] at h6
    exact absurd h6 (by norm_num)
  have hphi : Nat.totient N = ∏ p ∈ N.primeFactors, (p - 1) := by
    have h := Nat.totient_mul_prod_primeFactors N
    rw [Nat.prod_primeFactors_of_squarefree hsq] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hN0) (by rw [← h]; ring)
  have hNp : (N : ℚ) = ∏ p ∈ N.primeFactors, (p : ℚ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  have hNprod : (N : ℚ) = (∏ p ∈ N.primeFactors, f p) * (Nat.totient N : ℚ) := by
    rw [hphi, Nat.cast_prod, ← Finset.prod_mul_distrib, hNp]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 := (hT p hp).1.two_le
    have e : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p)]
      simp
    have hne : (p : ℚ) - 1 ≠ 0 := by
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp2
      linarith
    rw [e, f]
    field_simp
  have hle := prod_le N.primeFactors hT (by omega)
  have hlt := Q_prod
  have hpos : (0 : ℚ) < Nat.totient N := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN0)
  have hNq : (N : ℚ) = 2 * (Nat.totient N : ℚ) + 3 := by exact_mod_cast hN
  nlinarith

end OMA.A067843

open OMA.A067843 in
theorem OMA.solution : OMA.R_oeis_a067843_R1_H1_R1.H1 := by
  intro N hsq hco h3 hc
  exact main_lemma N hsq hco h3 hc
