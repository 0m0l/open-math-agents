import OMAReductions.R_Erdos1052_erdos_1052_R43
import Mathlib

-- Step Erdos1052.erdos_1052.R43.H1 by faddat (claude-code, claude-opus-5-5)
-- Unitary divisors pair up as d and n / d (never equal for n at least 2), so half of them lie
-- below the square root; each pair with 3 at most d satisfies (d - 3) (n / d - 3) nonnegative.

namespace O6e1052r43

open OMA.R_Erdos1052_erdos_1052_R43

def UD (n : ℕ) : Finset ℕ := Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors

theorem card_udiv {n : ℕ} (hn : n ≠ 0) : (UD n).card = 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  exact Finset.card_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))

theorem compl_mem {n d : ℕ} (hd : d ∈ UD n) : n / d ∈ UD n := by
  obtain ⟨hdv, hn, hc⟩ := mem_udiv.mp hd
  refine mem_udiv.mpr ⟨Nat.div_dvd_of_dvd hdv, hn, ?_⟩
  rw [Nat.div_div_self hdv hn]
  exact hc.symm

theorem compl_compl {n d : ℕ} (hd : d ∈ UD n) : n / (n / d) = d :=
  Nat.div_div_self (mem_udiv.mp hd).1 (mem_udiv.mp hd).2.1

theorem mul_compl {n d : ℕ} (hd : d ∈ UD n) : d * (n / d) = n :=
  Nat.mul_div_cancel' (mem_udiv.mp hd).1

theorem sq_ne {n d : ℕ} (hn : 2 ≤ n) (hd : d ∈ UD n) : d ^ 2 ≠ n := by
  intro heq
  obtain ⟨hdv, -, hc⟩ := mem_udiv.mp hd
  have hm := mul_compl hd
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdv (by omega)
  have he : n / d = d := by
    apply Nat.eq_of_mul_eq_mul_left hdpos
    rw [hm, ← heq, sq]
  rw [he, Nat.coprime_self] at hc
  subst hc
  omega

theorem low_iff {n d : ℕ} (hn : 2 ≤ n) (hd : d ∈ UD n) : d ^ 2 < n ↔ ¬ (n / d) ^ 2 < n := by
  have hm := mul_compl hd
  have hne := sq_ne hn hd
  generalize n / d = e at hm ⊢
  subst hm
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hepos : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rcases lt_trichotomy d e with h | h | h
  · constructor
    · intro _ h2; nlinarith
    · intro _; nlinarith
  · subst h; exact absurd (sq d) hne
  · constructor
    · intro h1 _; nlinarith
    · intro h2; exfalso; apply h2; nlinarith

theorem pair (c d e : ℕ) (h1 : c ≤ d) (h2 : c ≤ e) : c * (d + e) ≤ d * e + c * c := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
  ring_nf
  nlinarith [Nat.zero_le (a * b)]

theorem key (n : ℕ) (hn : 2 ≤ n) :
    (∀ d ∈ UD n, d ^ 2 ≠ n) ∧
    ((UD n).filter (fun d => d ^ 2 < n)).card = 2 ^ (n.primeFactors.card - 1) ∧
    ∑ d ∈ UD n, d = ∑ d ∈ (UD n).filter (fun d => d ^ 2 < n), (d + n / d) ∧
    (4 ≤ n.factorization 2 → ∑ d ∈ UD n, d = 2 * n →
      ∑ d ∈ ((UD n).filter (fun d => d ^ 2 < n)).erase 1, (d + n / d) = n - 1 ∧
      3 * (n - 1) ≤ (2 ^ (n.primeFactors.card - 1) - 1) * (n + 9) ∧
      (¬ 3 ∣ n → 5 * (n - 1) ≤ (2 ^ (n.primeFactors.card - 1) - 1) * (n + 25))) := by
  have hn0 : n ≠ 0 := by omega
  set L := (UD n).filter (fun d => d ^ 2 < n) with hL
  -- the map d ↦ n / d sends L onto the complementary filter
  have hbij : ∀ f : ℕ → ℕ, ∑ d ∈ (UD n).filter (fun d => ¬ d ^ 2 < n), f d =
      ∑ d ∈ L, f (n / d) := by
    intro f
    symm
    apply Finset.sum_nbij' (fun d => n / d) (fun d => n / d)
    · intro d hd
      have hd' := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨compl_mem hd'.1, (low_iff hn hd'.1).mp hd'.2⟩
    · intro d hd
      have hd' := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨compl_mem hd'.1, ?_⟩
      rw [low_iff hn (compl_mem hd'.1), compl_compl hd'.1]
      exact hd'.2
    · intro d hd; exact compl_compl (Finset.mem_filter.mp hd).1
    · intro d hd; exact compl_compl (Finset.mem_filter.mp hd).1
    · intro d hd; rfl
  have hcard : 2 * L.card = 2 ^ n.primeFactors.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := UD n) (fun d => d ^ 2 < n)
    have h2 := hbij (fun _ => 1)
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h2
    rw [← card_udiv hn0, ← h1, h2]
    ring
  have hω : 1 ≤ n.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hLc : L.card = 2 ^ (n.primeFactors.card - 1) := by
    have : 2 ^ n.primeFactors.card = 2 * 2 ^ (n.primeFactors.card - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega
  have hsum : ∑ d ∈ UD n, d = ∑ d ∈ L, (d + n / d) := by
    rw [← Finset.sum_filter_add_sum_filter_not (UD n) (fun d => d ^ 2 < n), hbij (fun d => d),
      Finset.sum_add_distrib]
  refine ⟨fun d hd => sq_ne hn hd, hLc, hsum, ?_⟩
  intro h4 hs2
  have h16 : 2 ^ 4 ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr h4
  obtain ⟨k, hk⟩ := h16
  norm_num at hk
  have h1L : 1 ∈ L := by
    refine Finset.mem_filter.mpr ⟨mem_udiv.mpr ⟨one_dvd n, hn0, Nat.coprime_one_left _⟩, ?_⟩
    show 1 ^ 2 < n
    norm_num
    omega
  have hE : ∑ d ∈ L.erase 1, (d + n / d) = n - 1 := by
    have := Finset.add_sum_erase L (fun d => d + n / d) h1L
    simp only [Nat.div_one] at this
    omega
  have hEc : (L.erase 1).card = 2 ^ (n.primeFactors.card - 1) - 1 := by
    rw [Finset.card_erase_of_mem h1L, hLc]
  -- facts about members of L.erase 1
  have hmem : ∀ d ∈ L.erase 1, 3 ≤ d ∧ d < n / d ∧ (¬ 3 ∣ n → 5 ≤ d) := by
    intro d hd
    obtain ⟨hd1, hdL⟩ := Finset.mem_erase.mp hd
    obtain ⟨hdU, hdsq⟩ := Finset.mem_filter.mp hdL
    obtain ⟨hdv, -, hc⟩ := mem_udiv.mp hdU
    have hm := mul_compl hdU
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdv (by omega)
    have hlt : d < n / d := by
      by_contra hc'
      push Not at hc'
      have : d * (n / d) ≤ d * d := Nat.mul_le_mul_left d hc'
      nlinarith
    have hne2 : d ≠ 2 := by
      rintro rfl
      have h2 : 2 ∣ n / 2 := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hc.gcd_eq_one] at this
      omega
    have hne4 : d ≠ 4 := by
      rintro rfl
      have hc2 : Nat.Coprime 2 (n / 4) := Nat.Coprime.coprime_dvd_left (by norm_num) hc
      have h2 : 2 ∣ n / 4 := Nat.dvd_of_mod_eq_zero (by omega)
      have := Nat.dvd_gcd (dvd_refl 2) h2
      rw [hc2.gcd_eq_one] at this
      omega
    refine ⟨by omega, hlt, fun h3 => ?_⟩
    have hne3 : d ≠ 3 := by rintro rfl; exact h3 hdv
    omega
  refine ⟨hE, ?_, fun h3 => ?_⟩
  · rw [← hE, ← hEc, Finset.mul_sum]
    calc ∑ d ∈ L.erase 1, 3 * (d + n / d) ≤ ∑ d ∈ L.erase 1, (n + 9) := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨h3, hlt, -⟩ := hmem d hd
          have := pair 3 d (n / d) h3 (by omega)
          rw [mul_compl (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).1] at this
          generalize n / d = e at this hlt ⊢
          omega
      _ = (L.erase 1).card * (n + 9) := by rw [Finset.sum_const, smul_eq_mul]
  · rw [← hE, ← hEc, Finset.mul_sum]
    calc ∑ d ∈ L.erase 1, 5 * (d + n / d) ≤ ∑ d ∈ L.erase 1, (n + 25) := by
          apply Finset.sum_le_sum
          intro d hd
          obtain ⟨-, hlt, h5⟩ := hmem d hd
          have h5 := h5 h3
          have := pair 5 d (n / d) h5 (by omega)
          rw [mul_compl (Finset.mem_filter.mp (Finset.mem_erase.mp hd).2).1] at this
          generalize n / d = e at this hlt ⊢
          omega
      _ = (L.erase 1).card * (n + 25) := by rw [Finset.sum_const, smul_eq_mul]

end O6e1052r43

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R43.H1 := by
  intro n hn
  exact O6e1052r43.key n hn
