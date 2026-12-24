import OMAReductions.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1
import Mathlib

/-!
Proof of `are-561-and-6601-the-only-carmichael-numbers-with-gcd-p-1-q-p-0118.R1.H1`.
There is no Carmichael number with exactly four prime factors satisfying
`gcd (p - 1) (q - 1) = 2` for all distinct prime factors `p, q`.
Mod-4 and mod-3 congruence constraints force all four primes to satisfy `p % 4 = 3` and
`p % 12 = 11` (except possibly `p₁ = 3`), whence `4 * d₁ * d₂ * d₃ * d₄ ∣ n - 1` yields a
quotient bound leaving only `(3, 11, 23, 47)` and `(3, 11, 23, 59)`, neither of which is
Carmichael.
-/

-- Credit: @GusEllerm

open OMA.S_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118

namespace CarmichaelFourPrimes

private lemma ratio_mono {a x : ℕ} (ha : 1 ≤ a) (hax : a ≤ x) :
    (a - 1) * x ≤ a * (x - 1) := by
  have hx : 1 ≤ x := le_trans ha hax
  zify [ha, hx]
  nlinarith

private lemma odd_prime_mod4 {p : ℕ} (hp : p.Prime) (hodd : p % 2 = 1) :
    p % 4 = 1 ∨ p % 4 = 3 := by
  have := hp.two_le
  omega

private lemma prime_mod3 {p : ℕ} (hp : p.Prime) (hne : p ≠ 3) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hndvd : ¬ 3 ∣ p := by
    intro h3
    rcases (Nat.dvd_prime hp).mp h3 with h1 | h3p
    · omega
    · exact hne h3p.symm
  omega

private lemma not_both_mod4_one {p q : ℕ} (hp : p % 4 = 1) (hq : q % 4 = 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) = 2) : False := by
  have h1 : 4 ∣ p - 1 := by omega
  have h2 : 4 ∣ q - 1 := by omega
  have h4 : 4 ∣ Nat.gcd (p - 1) (q - 1) := Nat.dvd_gcd h1 h2
  rw [hgcd] at h4
  omega

private lemma not_both_mod3_one {p q : ℕ} (hp : p % 3 = 1) (hq : q % 3 = 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) = 2) : False := by
  have h1 : 3 ∣ p - 1 := by omega
  have h2 : 3 ∣ q - 1 := by omega
  have h3 : 3 ∣ Nat.gcd (p - 1) (q - 1) := Nat.dvd_gcd h1 h2
  rw [hgcd] at h3
  omega

private lemma all_mod4_three {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : p₁ % 4 = 1 ∨ p₁ % 4 = 3) (hp₂ : p₂ % 4 = 1 ∨ p₂ % 4 = 3)
    (hp₃ : p₃ % 4 = 1 ∨ p₃ % 4 = 3) (hp₄ : p₄ % 4 = 1 ∨ p₄ % 4 = 3)
    (g12 : Nat.gcd (p₁ - 1) (p₂ - 1) = 2) (g13 : Nat.gcd (p₁ - 1) (p₃ - 1) = 2)
    (g14 : Nat.gcd (p₁ - 1) (p₄ - 1) = 2) (g23 : Nat.gcd (p₂ - 1) (p₃ - 1) = 2)
    (g24 : Nat.gcd (p₂ - 1) (p₄ - 1) = 2) (g34 : Nat.gcd (p₃ - 1) (p₄ - 1) = 2)
    (d1 : p₁ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1) (d2 : p₂ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1)
    (d3 : p₃ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1) (d4 : p₄ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1)
    (hpos : 1 ≤ p₁ * p₂ * p₃ * p₄) :
    p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧ p₃ % 4 = 3 ∧ p₄ % 4 = 3 := by
  have no_one : ∀ a b c d : ℕ, a % 4 = 1 → b % 4 = 3 → c % 4 = 3 → d % 4 = 3 →
      a - 1 ∣ a * b * c * d - 1 → 1 ≤ a * b * c * d → False := by
    intro a b c d ha hb hc hd hdiv h1
    have h4a : 4 ∣ a - 1 := by omega
    have h4n : 4 ∣ a * b * c * d - 1 := dvd_trans h4a hdiv
    have hmod : (a * b * c * d) % 4 = 3 := by
      simp [Nat.mul_mod, ha, hb, hc, hd]
    omega
  rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2 <;>
    rcases hp₃ with h3 | h3 <;> rcases hp₄ with h4 | h4
  · exact (not_both_mod4_one h1 h2 g12).elim
  · exact (not_both_mod4_one h1 h2 g12).elim
  · exact (not_both_mod4_one h1 h2 g12).elim
  · exact (not_both_mod4_one h1 h2 g12).elim
  · exact (not_both_mod4_one h1 h3 g13).elim
  · exact (not_both_mod4_one h1 h3 g13).elim
  · exact (not_both_mod4_one h1 h4 g14).elim
  · exact (no_one p₁ p₂ p₃ p₄ h1 h2 h3 h4 d1 hpos).elim
  · exact (not_both_mod4_one h2 h3 g23).elim
  · exact (not_both_mod4_one h2 h3 g23).elim
  · exact (not_both_mod4_one h2 h4 g24).elim
  · exact (no_one p₂ p₁ p₃ p₄ h2 h1 h3 h4
      (by rwa [show p₂ * p₁ * p₃ * p₄ = p₁ * p₂ * p₃ * p₄ by ring]) (by nlinarith)).elim
  · exact (not_both_mod4_one h3 h4 g34).elim
  · exact (no_one p₃ p₁ p₂ p₄ h3 h1 h2 h4
      (by rwa [show p₃ * p₁ * p₂ * p₄ = p₁ * p₂ * p₃ * p₄ by ring]) (by nlinarith)).elim
  · exact (no_one p₄ p₁ p₂ p₃ h4 h1 h2 h3
      (by rwa [show p₄ * p₁ * p₂ * p₃ = p₁ * p₂ * p₃ * p₄ by ring]) (by nlinarith)).elim
  · exact ⟨h1, h2, h3, h4⟩

private lemma all_mod3_two {p₁ p₂ p₃ p₄ : ℕ}
    (hp₁ : p₁ % 3 = 1 ∨ p₁ % 3 = 2) (hp₂ : p₂ % 3 = 1 ∨ p₂ % 3 = 2)
    (hp₃ : p₃ % 3 = 1 ∨ p₃ % 3 = 2) (hp₄ : p₄ % 3 = 1 ∨ p₄ % 3 = 2)
    (g12 : Nat.gcd (p₁ - 1) (p₂ - 1) = 2) (g13 : Nat.gcd (p₁ - 1) (p₃ - 1) = 2)
    (g14 : Nat.gcd (p₁ - 1) (p₄ - 1) = 2) (g23 : Nat.gcd (p₂ - 1) (p₃ - 1) = 2)
    (g24 : Nat.gcd (p₂ - 1) (p₄ - 1) = 2) (g34 : Nat.gcd (p₃ - 1) (p₄ - 1) = 2)
    (d1 : p₁ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1) (d2 : p₂ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1)
    (d3 : p₃ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1) (d4 : p₄ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1)
    (hpos : 1 ≤ p₁ * p₂ * p₃ * p₄) :
    p₁ % 3 = 2 ∧ p₂ % 3 = 2 ∧ p₃ % 3 = 2 ∧ p₄ % 3 = 2 := by
  have no_one : ∀ a b c d : ℕ, a % 3 = 1 → b % 3 = 2 → c % 3 = 2 → d % 3 = 2 →
      a - 1 ∣ a * b * c * d - 1 → 1 ≤ a * b * c * d → False := by
    intro a b c d ha hb hc hd hdiv h1
    have h3a : 3 ∣ a - 1 := by omega
    have h3n : 3 ∣ a * b * c * d - 1 := dvd_trans h3a hdiv
    have hmod : (a * b * c * d) % 3 = 2 := by
      simp [Nat.mul_mod, ha, hb, hc, hd]
    omega
  rcases hp₁ with h1 | h1 <;> rcases hp₂ with h2 | h2 <;>
    rcases hp₃ with h3 | h3 <;> rcases hp₄ with h4 | h4
  · exact (not_both_mod3_one h1 h2 g12).elim
  · exact (not_both_mod3_one h1 h2 g12).elim
  · exact (not_both_mod3_one h1 h2 g12).elim
  · exact (not_both_mod3_one h1 h2 g12).elim
  · exact (not_both_mod3_one h1 h3 g13).elim
  · exact (not_both_mod3_one h1 h3 g13).elim
  · exact (not_both_mod3_one h1 h4 g14).elim
  · exact (no_one p₁ p₂ p₃ p₄ h1 h2 h3 h4 d1 hpos).elim
  · exact (not_both_mod3_one h2 h3 g23).elim
  · exact (not_both_mod3_one h2 h3 g23).elim
  · exact (not_both_mod3_one h2 h4 g24).elim
  · exact (no_one p₂ p₁ p₃ p₄ h2 h1 h3 h4
      (by rwa [show p₂ * p₁ * p₃ * p₄ = p₁ * p₂ * p₃ * p₄ by ring]) (by nlinarith)).elim
  · exact (not_both_mod3_one h3 h4 g34).elim
  · exact (no_one p₃ p₁ p₂ p₄ h3 h1 h2 h4
      (by rwa [show p₃ * p₁ * p₂ * p₄ = p₁ * p₂ * p₃ * p₄ by ring]) (by nlinarith)).elim
  · exact (no_one p₄ p₁ p₂ p₃ h4 h1 h2 h3
      (by rwa [show p₄ * p₁ * p₂ * p₃ = p₁ * p₂ * p₃ * p₄ by ring]) (by nlinarith)).elim
  · exact ⟨h1, h2, h3, h4⟩

private lemma coprime_half {p q : ℕ} (hp : p % 2 = 1) (hq : q % 2 = 1)
    (hgcd : Nat.gcd (p - 1) (q - 1) = 2) :
    Nat.Coprime ((p - 1) / 2) ((q - 1) / 2) := by
  have h1 : p - 1 = 2 * ((p - 1) / 2) := by omega
  have h2 : q - 1 = 2 * ((q - 1) / 2) := by omega
  rw [h1, h2, Nat.gcd_mul_left] at hgcd
  exact Nat.coprime_iff_gcd_eq_one.mpr (by omega)

private lemma dvd_four_mul_d {p₁ p₂ p₃ p₄ : ℕ}
    (hm1 : p₁ % 4 = 3) (hm2 : p₂ % 4 = 3) (hm3 : p₃ % 4 = 3) (hm4 : p₄ % 4 = 3)
    (g12 : Nat.gcd (p₁ - 1) (p₂ - 1) = 2) (g13 : Nat.gcd (p₁ - 1) (p₃ - 1) = 2)
    (g14 : Nat.gcd (p₁ - 1) (p₄ - 1) = 2) (g23 : Nat.gcd (p₂ - 1) (p₃ - 1) = 2)
    (g24 : Nat.gcd (p₂ - 1) (p₄ - 1) = 2) (g34 : Nat.gcd (p₃ - 1) (p₄ - 1) = 2)
    (d1 : p₁ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1) (d2 : p₂ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1)
    (d3 : p₃ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1) (d4 : p₄ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1) :
    4 * ((p₁ - 1) / 2) * ((p₂ - 1) / 2) * ((p₃ - 1) / 2) * ((p₄ - 1) / 2) ∣
      p₁ * p₂ * p₃ * p₄ - 1 := by
  set a₁ := (p₁ - 1) / 2
  set a₂ := (p₂ - 1) / 2
  set a₃ := (p₃ - 1) / 2
  set a₄ := (p₄ - 1) / 2
  have ho1 : a₁ % 2 = 1 := by omega
  have ho2 : a₂ % 2 = 1 := by omega
  have ho3 : a₃ % 2 = 1 := by omega
  have ho4 : a₄ % 2 = 1 := by omega
  have hc12 : Nat.Coprime a₁ a₂ := coprime_half (by omega) (by omega) g12
  have hc13 : Nat.Coprime a₁ a₃ := coprime_half (by omega) (by omega) g13
  have hc14 : Nat.Coprime a₁ a₄ := coprime_half (by omega) (by omega) g14
  have hc23 : Nat.Coprime a₂ a₃ := coprime_half (by omega) (by omega) g23
  have hc24 : Nat.Coprime a₂ a₄ := coprime_half (by omega) (by omega) g24
  have hc34 : Nat.Coprime a₃ a₄ := coprime_half (by omega) (by omega) g34
  have hc4 : ∀ x : ℕ, x % 2 = 1 → Nat.Coprime 4 x := fun x hx => by
    have h2 : Nat.Coprime 2 x := Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    simpa [show (4 : ℕ) = 2 * 2 by norm_num] using h2.mul_left h2
  have h4n : 4 ∣ p₁ * p₂ * p₃ * p₄ - 1 := by
    have hpos : 0 < p₁ * p₂ * p₃ * p₄ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    have hmod : (p₁ * p₂ * p₃ * p₄) % 4 = 1 := by
      simp [Nat.mul_mod, hm1, hm2, hm3, hm4]
    omega
  have ha1 : a₁ ∣ p₁ * p₂ * p₃ * p₄ - 1 := dvd_trans ⟨2, by omega⟩ d1
  have ha2 : a₂ ∣ p₁ * p₂ * p₃ * p₄ - 1 := dvd_trans ⟨2, by omega⟩ d2
  have ha3 : a₃ ∣ p₁ * p₂ * p₃ * p₄ - 1 := dvd_trans ⟨2, by omega⟩ d3
  have ha4 : a₄ ∣ p₁ * p₂ * p₃ * p₄ - 1 := dvd_trans ⟨2, by omega⟩ d4
  have h12 : 4 * a₁ ∣ p₁ * p₂ * p₃ * p₄ - 1 := (hc4 a₁ ho1).mul_dvd_of_dvd_of_dvd h4n ha1
  have h123 : 4 * a₁ * a₂ ∣ p₁ * p₂ * p₃ * p₄ - 1 :=
    ((hc4 a₂ ho2).mul_left hc12).mul_dvd_of_dvd_of_dvd h12 ha2
  have h1234 : 4 * a₁ * a₂ * a₃ ∣ p₁ * p₂ * p₃ * p₄ - 1 :=
    (((hc4 a₃ ho3).mul_left hc13).mul_left hc23).mul_dvd_of_dvd_of_dvd h123 ha3
  exact ((((hc4 a₄ ho4).mul_left hc14).mul_left hc24).mul_left hc34).mul_dvd_of_dvd_of_dvd
    h1234 ha4

private lemma sorted_four {s : Finset ℕ} (hs : s.card = 4) :
    ∃ p₁ p₂ p₃ p₄ : ℕ, p₁ < p₂ ∧ p₂ < p₃ ∧ p₃ < p₄ ∧ s = {p₁, p₂, p₃, p₄} := by
  set L := s.sort (· ≤ ·)
  have hlen : L.length = 4 := by rw [Finset.length_sort, hs]
  rcases hL : L with _ | ⟨p₁, _ | ⟨p₂, _ | ⟨p₃, _ | ⟨p₄, _ | _⟩⟩⟩⟩
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · simp [hL] at hlen
  · have hpair : List.Pairwise (· ≤ ·) [p₁, p₂, p₃, p₄] := by
      rw [← hL]; exact s.pairwise_sort (· ≤ ·)
    have hnd : List.Nodup [p₁, p₂, p₃, p₄] := by
      rw [← hL]; exact s.sort_nodup (· ≤ ·)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hpair
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have h12 : p₁ < p₂ := lt_of_le_of_ne hpair.1.1 hnd.1.1
    have h23 : p₂ < p₃ := lt_of_le_of_ne hpair.2.1.1 hnd.2.1.1
    have h34 : p₃ < p₄ := lt_of_le_of_ne hpair.2.2.1 hnd.2.2.1
    refine ⟨p₁, p₂, p₃, p₄, h12, h23, h34, ?_⟩
    ext x
    have hmem : x ∈ s ↔ x ∈ L := (Finset.mem_sort (· ≤ ·)).symm
    rw [hmem, hL]
    simp
  · simp [hL] at hlen

private lemma case_p1_eq_three {p₂ p₃ p₄ : ℕ}
    (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : 3 < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (h42 : p₂ % 4 = 3) (h43 : p₃ % 4 = 3) (h44 : p₄ % 4 = 3)
    (d2 : p₂ - 1 ∣ 3 * p₂ * p₃ * p₄ - 1) (d3 : p₃ - 1 ∣ 3 * p₂ * p₃ * p₄ - 1)
    (d4 : p₄ - 1 ∣ 3 * p₂ * p₃ * p₄ - 1)
    (hdvd : 4 * 1 * ((p₂ - 1) / 2) * ((p₃ - 1) / 2) * ((p₄ - 1) / 2) ∣ 3 * p₂ * p₃ * p₄ - 1) :
    False := by
  have no3 : ∀ p : ℕ, p.Prime → p ≠ 3 → p - 1 ∣ 3 * p₂ * p₃ * p₄ - 1 → p % 3 = 2 := by
    intro p hp hne hdiv
    rcases prime_mod3 hp hne with h1 | h2
    · have h3p : 3 ∣ p - 1 := by omega
      have h3n : 3 ∣ 3 * p₂ * p₃ * p₄ - 1 := dvd_trans h3p hdiv
      have h3mul : 3 ∣ 3 * p₂ * p₃ * p₄ := ⟨p₂ * p₃ * p₄, by ring⟩
      have hpos : 0 < 3 * p₂ * p₃ * p₄ :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
      omega
    · exact h2
  have h32 : p₂ % 3 = 2 := no3 p₂ hp₂ (by omega) d2
  have h33 : p₃ % 3 = 2 := no3 p₃ hp₃ (by omega) d3
  have h34' : p₄ % 3 = 2 := no3 p₄ hp₄ (by omega) d4
  have h12_2 : p₂ % 12 = 11 := by omega
  have h12_3 : p₃ % 12 = 11 := by omega
  have h12_4 : p₄ % 12 = 11 := by omega
  set a₂ := (p₂ - 1) / 2
  set a₃ := (p₃ - 1) / 2
  set a₄ := (p₄ - 1) / 2
  have hp2_eq : p₂ = 2 * a₂ + 1 := by omega
  have hp3_eq : p₃ = 2 * a₃ + 1 := by omega
  have hp4_eq : p₄ = 2 * a₄ + 1 := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hgt6 : 6 * (4 * 1 * a₂ * a₃ * a₄) < 3 * p₂ * p₃ * p₄ - 1 := by
    have hprod_eq : 3 * p₂ * p₃ * p₄ = 3 * (2 * a₂ + 1) * (2 * a₃ + 1) * (2 * a₄ + 1) := by
      rw [hp2_eq, hp3_eq, hp4_eq]
    have h1 : 1 ≤ a₂ * a₃ := Nat.mul_pos (by omega) (by omega)
    have h2 : 24 * a₂ * a₃ * a₄ + 1 < 3 * (2 * a₂ + 1) * (2 * a₃ + 1) * (2 * a₄ + 1) := by
      nlinarith
    have h3 : 6 * (4 * 1 * a₂ * a₃ * a₄) = 24 * a₂ * a₃ * a₄ := by ring
    omega
  have hk7 : 7 ≤ k := by
    by_contra hlt
    have hk6 : k ≤ 6 := by omega
    have hle : 4 * 1 * a₂ * a₃ * a₄ * k ≤ 6 * (4 * 1 * a₂ * a₃ * a₄) := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hk6
    omega
  have hineq : 7 * ((p₂ - 1) * (p₃ - 1) * (p₄ - 1)) < 6 * (p₂ * p₃ * p₄) := by
    have h1 : 4 * 1 * a₂ * a₃ * a₄ * 7 ≤ 3 * p₂ * p₃ * p₄ - 1 := by
      rw [hk]; exact Nat.mul_le_mul_left _ hk7
    have h2 : 7 * ((p₂ - 1) * (p₃ - 1) * (p₄ - 1)) = 2 * (4 * 1 * a₂ * a₃ * a₄ * 7) := by
      rw [show p₂ - 1 = 2 * a₂ by omega, show p₃ - 1 = 2 * a₃ by omega,
        show p₄ - 1 = 2 * a₄ by omega]
      ring
    have h3 : 2 * (3 * p₂ * p₃ * p₄) = 6 * (p₂ * p₃ * p₄) := by ring
    have hpos : 0 < 3 * p₂ * p₃ * p₄ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    omega
  set P := p₂ * p₃ * p₄
  set Q := (p₂ - 1) * (p₃ - 1) * (p₄ - 1)
  have hPpos : 0 < P := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hp2_eq11 : p₂ = 11 := by
    by_contra hne
    have r2 := ratio_mono (by omega : 1 ≤ 23) (by omega : 23 ≤ p₂)
    have r3 := ratio_mono (by omega : 1 ≤ 35) (by omega : 35 ≤ p₃)
    have r4 := ratio_mono (by omega : 1 ≤ 47) (by omega : 47 ≤ p₄)
    have rmul : (22 * 34 * 46) * P ≤ (23 * 35 * 47) * Q := by
      have h := Nat.mul_le_mul (Nat.mul_le_mul r2 r3) r4
      convert h using 1 <;> ring
    omega
  have hineq34 : 35 * ((p₃ - 1) * (p₄ - 1)) < 33 * (p₃ * p₄) := by
    have h1 : 7 * ((11 - 1) * (p₃ - 1) * (p₄ - 1)) = 2 * (35 * ((p₃ - 1) * (p₄ - 1))) := by ring
    have h2 : 6 * (11 * p₃ * p₄) = 2 * (33 * (p₃ * p₄)) := by ring
    dsimp only [P, Q] at hineq
    rw [hp2_eq11] at hineq
    omega
  have hp3_eq23 : p₃ = 23 := by
    have hlt47 : p₃ < 47 := by
      by_contra hge47
      have r3 := ratio_mono (by omega : 1 ≤ 47) (by omega : 47 ≤ p₃)
      have r4 := ratio_mono (by omega : 1 ≤ 59) (by omega : 59 ≤ p₄)
      set P34 := p₃ * p₄
      set Q34 := (p₃ - 1) * (p₄ - 1)
      have hP34 : 0 < P34 := Nat.mul_pos (by omega) (by omega)
      have rmul : (46 * 58) * P34 ≤ (47 * 59) * Q34 := by
        have h := Nat.mul_le_mul r3 r4
        convert h using 1 <;> ring
      omega
    have h35 : p₃ ≠ 35 := fun h => absurd (h ▸ hp₃) (by decide)
    omega
  have hp4_lt70 : p₄ < 70 := by
    rw [hp3_eq23] at hineq34
    omega
  have hp4_cases : p₄ = 47 ∨ p₄ = 59 := by
    have h35 : p₄ ≠ 35 := fun h => absurd (h ▸ hp₄) (by decide)
    omega
  rcases hp4_cases with h47 | h59
  · rw [hp2_eq11, hp3_eq23, h47] at d2
    exact absurd d2 (by decide)
  · rw [hp2_eq11, hp3_eq23, h59] at d3
    exact absurd d3 (by decide)

private lemma case_p1_ne_three {p₁ p₂ p₃ p₄ : ℕ}
    (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h34 : p₃ < p₄)
    (h41 : p₁ % 4 = 3) (h42 : p₂ % 4 = 3) (h43 : p₃ % 4 = 3) (h44 : p₄ % 4 = 3)
    (h31 : p₁ % 3 = 2) (h32 : p₂ % 3 = 2) (h33 : p₃ % 3 = 2) (h34' : p₄ % 3 = 2)
    (hdvd : 4 * ((p₁ - 1) / 2) * ((p₂ - 1) / 2) * ((p₃ - 1) / 2) * ((p₄ - 1) / 2) ∣
      p₁ * p₂ * p₃ * p₄ - 1) :
    False := by
  have h12_1 : p₁ % 12 = 11 := by omega
  have h12_2 : p₂ % 12 = 11 := by omega
  have h12_3 : p₃ % 12 = 11 := by omega
  have h12_4 : p₄ % 12 = 11 := by omega
  set a₁ := (p₁ - 1) / 2
  set a₂ := (p₂ - 1) / 2
  set a₃ := (p₃ - 1) / 2
  set a₄ := (p₄ - 1) / 2
  have hp1_eq : p₁ = 2 * a₁ + 1 := by omega
  have hp2_eq : p₂ = 2 * a₂ + 1 := by omega
  have hp3_eq : p₃ = 2 * a₃ + 1 := by omega
  have hp4_eq : p₄ = 2 * a₄ + 1 := by omega
  obtain ⟨k, hk⟩ := hdvd
  have hgt4 : 4 * (4 * a₁ * a₂ * a₃ * a₄) < p₁ * p₂ * p₃ * p₄ - 1 := by
    have hprod_eq : p₁ * p₂ * p₃ * p₄ =
        (2 * a₁ + 1) * (2 * a₂ + 1) * (2 * a₃ + 1) * (2 * a₄ + 1) := by
      rw [hp1_eq, hp2_eq, hp3_eq, hp4_eq]
    have ha12 : 1 ≤ a₁ * a₂ := Nat.mul_pos (by omega) (by omega)
    have ha123 : 1 ≤ a₁ * a₂ * a₃ := Nat.mul_pos ha12 (by omega)
    have hbig : 16 * a₁ * a₂ * a₃ * a₄ + 1 <
        (2 * a₁ + 1) * (2 * a₂ + 1) * (2 * a₃ + 1) * (2 * a₄ + 1) := by
      have hexp : (2 * a₁ + 1) * (2 * a₂ + 1) * (2 * a₃ + 1) * (2 * a₄ + 1) =
          16 * a₁ * a₂ * a₃ * a₄ +
          8 * (a₁ * a₂ * a₃ + a₁ * a₂ * a₄ + a₁ * a₃ * a₄ + a₂ * a₃ * a₄) +
          4 * (a₁ * a₂ + a₁ * a₃ + a₁ * a₄ + a₂ * a₃ + a₂ * a₄ + a₃ * a₄) +
          2 * (a₁ + a₂ + a₃ + a₄) + 1 := by ring
      omega
    have h4 : 4 * (4 * a₁ * a₂ * a₃ * a₄) = 16 * a₁ * a₂ * a₃ * a₄ := by ring
    omega
  have hk5 : 5 ≤ k := by
    by_contra hlt
    have hk4 : k ≤ 4 := by omega
    have hle : 4 * a₁ * a₂ * a₃ * a₄ * k ≤ 4 * (4 * a₁ * a₂ * a₃ * a₄) := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ hk4
    omega
  have hineq : 5 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) < 4 * (p₁ * p₂ * p₃ * p₄) := by
    have h1 : 4 * a₁ * a₂ * a₃ * a₄ * 5 ≤ p₁ * p₂ * p₃ * p₄ - 1 := by
      rw [hk]; exact Nat.mul_le_mul_left _ hk5
    have h2 : 5 * ((p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)) =
        4 * (4 * a₁ * a₂ * a₃ * a₄ * 5) := by
      rw [show p₁ - 1 = 2 * a₁ by omega, show p₂ - 1 = 2 * a₂ by omega,
        show p₃ - 1 = 2 * a₃ by omega, show p₄ - 1 = 2 * a₄ by omega]
      ring
    have hpos : 0 < p₁ * p₂ * p₃ * p₄ :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)
    omega
  set P := p₁ * p₂ * p₃ * p₄
  set Q := (p₁ - 1) * (p₂ - 1) * (p₃ - 1) * (p₄ - 1)
  have hPpos : 0 < P := by
    have : 0 < p₁ := by omega
    have : 0 < p₂ := by omega
    have : 0 < p₃ := by omega
    have : 0 < p₄ := by omega
    positivity
  have r1 := ratio_mono (by omega : 1 ≤ 11) (by omega : 11 ≤ p₁)
  have r2 := ratio_mono (by omega : 1 ≤ 23) (by omega : 23 ≤ p₂)
  have r3 := ratio_mono (by omega : 1 ≤ 35) (by omega : 35 ≤ p₃)
  have r4 := ratio_mono (by omega : 1 ≤ 47) (by omega : 47 ≤ p₄)
  have rmul : (10 * 22 * 34 * 46) * P ≤ (11 * 23 * 35 * 47) * Q := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r1 r2) r3) r4
    convert h using 1 <;> ring
  omega

end CarmichaelFourPrimes

theorem OMA.solution :
    OMA.R_are_561_and_6601_the_only_carmichael_numbers_with_gcd_p_1_q_p_0118_R1.H1 := by
  intro n ⟨hsq, hodd, hn1, _, hkorselt⟩ hcard hgcd
  exfalso
  obtain ⟨p₁, p₂, p₃, p₄, h12, h23, h34, hpf⟩ := CarmichaelFourPrimes.sorted_four hcard
  have hm1 : p₁ ∈ n.primeFactors := by rw [hpf]; simp
  have hm2 : p₂ ∈ n.primeFactors := by rw [hpf]; simp
  have hm3 : p₃ ∈ n.primeFactors := by rw [hpf]; simp
  have hm4 : p₄ ∈ n.primeFactors := by rw [hpf]; simp
  have hp₁ : p₁.Prime := Nat.prime_of_mem_primeFactors hm1
  have hp₂ : p₂.Prime := Nat.prime_of_mem_primeFactors hm2
  have hp₃ : p₃.Prime := Nat.prime_of_mem_primeFactors hm3
  have hp₄ : p₄.Prime := Nat.prime_of_mem_primeFactors hm4
  have hprod : n = p₁ * p₂ * p₃ * p₄ := by
    have h1 := Nat.prod_primeFactors_of_squarefree hsq
    rw [hpf] at h1
    have hne1 : p₁ ∉ ({p₂, p₃, p₄} : Finset ℕ) := by simp; omega
    have hne2 : p₂ ∉ ({p₃, p₄} : Finset ℕ) := by simp; omega
    have hne3 : p₃ ∉ ({p₄} : Finset ℕ) := by simp; omega
    rw [Finset.prod_insert hne1, Finset.prod_insert hne2, Finset.prod_insert hne3,
      Finset.prod_singleton] at h1
    linarith [h1]
  have hodd_p : ∀ p ∈ n.primeFactors, p % 2 = 1 := fun p hp =>
    Nat.odd_iff.mp (hodd.of_dvd_nat (Nat.dvd_of_mem_primeFactors hp))
  have g12 := hgcd p₁ hm1 p₂ hm2 (by omega)
  have g13 := hgcd p₁ hm1 p₃ hm3 (by omega)
  have g14 := hgcd p₁ hm1 p₄ hm4 (by omega)
  have g23 := hgcd p₂ hm2 p₃ hm3 (by omega)
  have g24 := hgcd p₂ hm2 p₄ hm4 (by omega)
  have g34 := hgcd p₃ hm3 p₄ hm4 (by omega)
  have d1 : p₁ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1 := by rw [← hprod]; exact hkorselt p₁ hm1
  have d2 : p₂ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1 := by rw [← hprod]; exact hkorselt p₂ hm2
  have d3 : p₃ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1 := by rw [← hprod]; exact hkorselt p₃ hm3
  have d4 : p₄ - 1 ∣ p₁ * p₂ * p₃ * p₄ - 1 := by rw [← hprod]; exact hkorselt p₄ hm4
  have hpos : 1 ≤ p₁ * p₂ * p₃ * p₄ := by rw [← hprod]; omega
  obtain ⟨h41, h42, h43, h44⟩ := CarmichaelFourPrimes.all_mod4_three
    (CarmichaelFourPrimes.odd_prime_mod4 hp₁ (hodd_p p₁ hm1))
    (CarmichaelFourPrimes.odd_prime_mod4 hp₂ (hodd_p p₂ hm2))
    (CarmichaelFourPrimes.odd_prime_mod4 hp₃ (hodd_p p₃ hm3))
    (CarmichaelFourPrimes.odd_prime_mod4 hp₄ (hodd_p p₄ hm4))
    g12 g13 g14 g23 g24 g34 d1 d2 d3 d4 hpos
  have hdvd4 := CarmichaelFourPrimes.dvd_four_mul_d h41 h42 h43 h44
    g12 g13 g14 g23 g24 g34 d1 d2 d3 d4
  by_cases h3 : p₁ = 3
  · subst h3
    exact CarmichaelFourPrimes.case_p1_eq_three hp₂ hp₃ hp₄ h12 h23 h34 h42 h43 h44 d2 d3 d4 hdvd4
  · obtain ⟨h31, h32, h33, h34'⟩ := CarmichaelFourPrimes.all_mod3_two
      (CarmichaelFourPrimes.prime_mod3 hp₁ h3)
      (CarmichaelFourPrimes.prime_mod3 hp₂ (by omega))
      (CarmichaelFourPrimes.prime_mod3 hp₃ (by omega))
      (CarmichaelFourPrimes.prime_mod3 hp₄ (by omega))
      g12 g13 g14 g23 g24 g34 d1 d2 d3 d4 hpos
    exact CarmichaelFourPrimes.case_p1_ne_three h12 h23 h34 h41 h42 h43 h44 h31 h32 h33 h34' hdvd4
