import OMAReductions.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Totient density bound for three-prime orders

For any `N = p^(k+1) * q^(e+1) * r^(f+1)` with distinct primes `p, q, r`,
`4 * φ(N) / N = 4 * (1 - 1/p) * (1 - 1/q) * (1 - 1/r) ≥ 4 * (1/2) * (2/3) * (4/5) = 16/15 > 1`,
so `N < 4 * N.totient`.
-/

namespace Density

private lemma ordered_prod_lt {a b c : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b) (hc : 5 ≤ c) :
    a * b * c < 4 * (a - 1) * (b - 1) * (c - 1) := by
  have h1 : a ≤ 2 * (a - 1) := by omega
  have h2 : 2 * b ≤ 3 * (b - 1) := by omega
  have h3 : 4 * c ≤ 5 * (c - 1) := by omega
  have hpos : 0 < (a - 1) * (b - 1) * (c - 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have h12 : 2 * (a * b) ≤ 6 * ((a - 1) * (b - 1)) := by
    calc 2 * (a * b) = a * (2 * b) := by ring
      _ ≤ (2 * (a - 1)) * (3 * (b - 1)) := Nat.mul_le_mul h1 h2
      _ = 6 * ((a - 1) * (b - 1)) := by ring
  have h123 : 8 * (a * b * c) ≤ 30 * ((a - 1) * (b - 1) * (c - 1)) := by
    calc 8 * (a * b * c) = (2 * (a * b)) * (4 * c) := by ring
      _ ≤ (6 * ((a - 1) * (b - 1))) * (5 * (c - 1)) := Nat.mul_le_mul h12 h3
      _ = 30 * ((a - 1) * (b - 1) * (c - 1)) := by ring
  have hlt : 8 * (a * b * c) < 8 * (4 * (a - 1) * (b - 1) * (c - 1)) := by
    have h32 : 30 * ((a - 1) * (b - 1) * (c - 1)) < 32 * ((a - 1) * (b - 1) * (c - 1)) := by omega
    calc 8 * (a * b * c) ≤ 30 * ((a - 1) * (b - 1) * (c - 1)) := h123
      _ < 32 * ((a - 1) * (b - 1) * (c - 1)) := h32
      _ = 8 * (4 * (a - 1) * (b - 1) * (c - 1)) := by ring
  exact Nat.lt_of_mul_lt_mul_left hlt

private lemma distinct_primes_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q < r) :
    p * q * r < 4 * (p - 1) * (q - 1) * (r - 1) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hp4 : p ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hp
  have hq4 : q ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hq
  have hr4 : r ≠ 4 := fun h => by subst h; exact (by decide : ¬ Nat.Prime 4) hr
  rcases lt_or_gt_of_ne hpq with hpq' | hqp'
  · have h := ordered_prod_lt hp2 (by omega : 3 ≤ q) (by omega : 5 ≤ r)
    exact h
  · rcases lt_or_gt_of_ne hpr with hpr' | hrp'
    · have h := ordered_prod_lt hq2 (by omega : 3 ≤ p) (by omega : 5 ≤ r)
      calc
        p * q * r = q * p * r := by ring
        _ < 4 * (q - 1) * (p - 1) * (r - 1) := h
        _ = 4 * (p - 1) * (q - 1) * (r - 1) := by ring
    · have h := ordered_prod_lt hq2 (by omega : 3 ≤ r) (by omega : 5 ≤ p)
      calc
        p * q * r = q * r * p := by ring
        _ < 4 * (q - 1) * (r - 1) * (p - 1) := h
        _ = 4 * (p - 1) * (q - 1) * (r - 1) := by ring

theorem four :
    ∀ p q r k e f N : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q < r →
      N = p ^ (k + 1) * q ^ (e + 1) * r ^ (f + 1) → N < 4 * N.totient := by
  intro p q r k e f N hp hq hr hpq hpr hqr hN
  subst hN
  have hcpq : (p ^ (k + 1)).Coprime (q ^ (e + 1)) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  have hcpr : (p ^ (k + 1)).Coprime (r ^ (f + 1)) :=
    ((Nat.coprime_primes hp hr).mpr hpr).pow _ _
  have hcqr : (q ^ (e + 1)).Coprime (r ^ (f + 1)) :=
    ((Nat.coprime_primes hq hr).mpr hqr.ne).pow _ _
  rw [Nat.totient_mul (hcpr.mul_left hcqr), Nat.totient_mul hcpq,
    Nat.totient_prime_pow_succ hp, Nat.totient_prime_pow_succ hq,
    Nat.totient_prime_pow_succ hr]
  have hlt := distinct_primes_lt hp hq hr hpq hpr hqr
  have hpos : 0 < p ^ k * q ^ e * r ^ f :=
    Nat.mul_pos (Nat.mul_pos (pow_pos hp.pos k) (pow_pos hq.pos e)) (pow_pos hr.pos f)
  calc
    p ^ (k + 1) * q ^ (e + 1) * r ^ (f + 1)
        = (p ^ k * q ^ e * r ^ f) * (p * q * r) := by
          rw [pow_succ, pow_succ, pow_succ]; ring
    _ < (p ^ k * q ^ e * r ^ f) * (4 * (p - 1) * (q - 1) * (r - 1)) :=
          Nat.mul_lt_mul_of_pos_left hlt hpos
    _ = 4 * (p ^ k * (p - 1) * (q ^ e * (q - 1)) * (r ^ f * (r - 1))) := by ring

end Density

theorem OMA.solution : OMA.R_arxiv_1804_06328_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := Density.four
