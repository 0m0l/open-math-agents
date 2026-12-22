import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R2
import Mathlib

/-!
Signatures `(p, p, 3)` and `(p, p, 4)` for prime `p ≥ 5`:
Symmetry Normalization, Exact Binomial `p`-adic Cofactor Splitting, Universal Cyclotomic
`2 * p ∣ q - 1` Support, Chebyshev Height Bounds, Mod-8/Mod-16 Parity Trichotomies, and
Four-Way Descent Reduction of `BealConjecture.beal_conjecture.R3.H3.R2.H2`.

Proves unconditionally in `main`:
1. Excludes `u = v` (since `u.Coprime v` forces `u = v = 1` and `w ^ 3 ≠ 2`, `w ^ 4 ≠ 2`)
   and normalizes to `0 < v < u`.
2. Expands `Q = (u ^ p + v ^ p) / (u + v)` over `ℤ` via `add_pow` to prove
   `Q % 2 = 1`, `p < Q`, `gcd(u + v, Q) ∣ p`, exact `p ∥ Q` when `p ∣ u + v`,
   universal cyclotomic support `∀ q.Prime ∣ Q, q ≠ p → 2 * p ∣ q - 1`, `b % (2 * p) = 1`,
   `2 * p + 1 ≤ b`, and Chebyshev height bounds `Q < (u + v) ^ (p - 1) ≤ 2 ^ (p - 1) * Q`.
3. Splits cleanly into four walls:
   * `H1`: unramified `(p, p, 3)` (`u + v = a ^ 3`, `Q ≠ b ^ 3`, 2-adic parity dichotomy).
   * `H2`: ramified `(p, p, 3)` (`u + v = p ^ 2 * a ^ 3`, `Q ≠ p * b ^ 3`, 2-adic parity dichotomy).
   * `H3`: unramified `(p, p, 4)` (`u + v = a ^ 4`, `Q ≠ b ^ 4`, sharp mod-16 trichotomy forcing
     `16` to divide one of `u + v`, `u`, or `v`).
   * `H4`: ramified `(p, p, 4)` (`u + v = p ^ 3 * a ^ 4`, `Q ≠ p * b ^ 4`, sharp mod-16 trichotomy).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1

/-- Unramified `(p, p, 3)` descent (`p.Prime`, `5 ≤ p`, `¬ p ∣ u + v`, `u + v = a ^ 3`):
cyclotomic support `2 * p ∣ q - 1`, `b % (2 * p) = 1`, `2 * p + 1 ≤ b`, Chebyshev height bounds,
and 2-adic parity dichotomy (`8 ∣ u + v` vs `Odd a`). -/
def H1 : Prop :=
  ∀ p u v a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    2 ≤ a → 2 * p + 1 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    b < a ^ (p - 1) → (a ^ (p - 1)) ^ 3 ≤ 2 ^ (p - 1) * b ^ 3 →
    ((Odd u ∧ Odd v ∧ Even a ∧ 8 ∣ u + v) ∨
     (Odd a ∧ ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v)))) →
    u + v = a ^ 3 → (u ^ p + v ^ p) / (u + v) ≠ b ^ 3

/-- Ramified `(p, p, 3)` descent (`p.Prime`, `5 ≤ p`, `p ∣ u + v`, `u + v = p ^ 2 * a ^ 3`):
cyclotomic support `2 * p ∣ q - 1`, `b % (2 * p) = 1`, `2 * p + 1 ≤ b`, Chebyshev height bounds,
and 2-adic parity dichotomy (`8 ∣ u + v` vs `Odd a`). -/
def H2 : Prop :=
  ∀ p u v a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    0 < a → 2 * p + 1 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ u → ¬ p ∣ v → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    p * b ^ 3 < (p ^ 2 * a ^ 3) ^ (p - 1) →
    (p ^ 2 * a ^ 3) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * b ^ 3) →
    ((Odd u ∧ Odd v ∧ Even a ∧ 8 ∣ u + v) ∨
     (Odd a ∧ ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v)))) →
    u + v = p ^ 2 * a ^ 3 → (u ^ p + v ^ p) / (u + v) ≠ p * b ^ 3

/-- Unramified `(p, p, 4)` descent (`p.Prime`, `5 ≤ p`, `¬ p ∣ u + v`, `u + v = a ^ 4`):
cyclotomic support `2 * p ∣ q - 1`, `b % (2 * p) = 1`, `2 * p + 1 ≤ b`, Chebyshev height bounds,
and sharp mod-16 trichotomy forcing `16` to divide one of `u + v`, `u`, or `v`. -/
def H3 : Prop :=
  ∀ p u v a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    2 ≤ a → 2 * p + 1 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ a → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    b < a ^ (p - 1) → (a ^ (p - 1)) ^ 4 ≤ 2 ^ (p - 1) * b ^ 4 →
    ((Odd u ∧ Odd v ∧ Even a ∧ 16 ∣ u + v) ∨
     (Even u ∧ Odd v ∧ Odd a ∧ 16 ∣ u ∧ v % 16 = 1) ∨
     (Odd u ∧ Even v ∧ Odd a ∧ 16 ∣ v ∧ u % 16 = 1)) →
    u + v = a ^ 4 → (u ^ p + v ^ p) / (u + v) ≠ b ^ 4

/-- Ramified `(p, p, 4)` descent (`p.Prime`, `5 ≤ p`, `p ∣ u + v`, `u + v = p ^ 3 * a ^ 4`):
cyclotomic support `2 * p ∣ q - 1`, `b % (2 * p) = 1`, `2 * p + 1 ≤ b`, Chebyshev height bounds,
and sharp mod-16 trichotomy. -/
def H4 : Prop :=
  ∀ p u v a b : ℕ, p.Prime → 5 ≤ p → 0 < v → v < u → u.Coprime v →
    0 < a → 2 * p + 1 ≤ b → Odd b → b % (2 * p) = 1 →
    a.Coprime b → u.Coprime a → v.Coprime a → ¬ p ∣ u → ¬ p ∣ v → ¬ p ∣ b →
    (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    p * b ^ 4 < (p ^ 3 * a ^ 4) ^ (p - 1) →
    (p ^ 3 * a ^ 4) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * b ^ 4) →
    ((Odd u ∧ Odd v ∧ Even a ∧ 16 ∣ u + v) ∨
     (Even u ∧ Odd v ∧ Odd a ∧ v % 16 = 1 ∧ (u + 1) % 16 = p ^ 3 % 16) ∨
     (Odd u ∧ Even v ∧ Odd a ∧ u % 16 = 1 ∧ (v + 1) % 16 = p ^ 3 % 16)) →
    u + v = p ^ 3 * a ^ 4 → (u ^ p + v ^ p) / (u + v) ≠ p * b ^ 4

section

private theorem equal_or_split {q p : ℕ} [Fact q.Prime] (hp : p.Prime)
    {x y : ZMod q} (hy : y ≠ 0) (he : x ^ p = y ^ p) : x = y ∨ p ∣ q - 1 := by
  have hx : x ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne_zero] at he
    exact pow_ne_zero _ hy he.symm
  have h1 : (x / y) ^ p = 1 := by
    rw [div_pow, he, div_self (pow_ne_zero _ hy)]
  rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one h1) with h | h
  · left
    have hh := pow_orderOf_eq_one (x / y)
    rw [h, pow_one] at hh
    exact (div_eq_one_iff_eq hy).mp hh
  · right
    simpa [h] using ZMod.orderOf_dvd_card_sub_one (div_ne_zero hx hy)

private theorem coprime_mul_eq_pow {x y m n : ℕ} (hn : n ≠ 0)
    (hcop : x.Coprime y) (hmul : x * y = m ^ n) :
    ∃ a b : ℕ, x = a ^ n ∧ y = b ^ n ∧ m = a * b ∧ a.Coprime b := by
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm y x).trans hmul)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · apply (Nat.pow_left_inj hn).mp
    rw [mul_pow, ← ha, ← hb, hmul]
  · rw [ha, hb] at hcop
    exact (hcop.coprime_dvd_left (dvd_pow_self a hn)).coprime_dvd_right (dvd_pow_self b hn)

private theorem prime_pow_dvd_of_not_dvd {p a b : ℕ} (hp : p.Prime) (hb : ¬ p ∣ b) :
    ∀ e : ℕ, p ^ e ∣ a * b → p ^ e ∣ a := by
  intro e
  induction e with
  | zero =>
    intro _
    exact one_dvd a
  | succ e ih =>
    intro h
    have hpe : p ^ e ∣ a * b := dvd_trans (pow_dvd_pow p (Nat.le_succ e)) h
    obtain ⟨a', ha'⟩ := ih hpe
    rw [ha', pow_succ] at h
    obtain ⟨k, hk⟩ := h
    have hpa'b : a' * b = p * k := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos e)
      calc
        p ^ e * (a' * b) = p ^ e * a' * b := by ring
        _ = p ^ e * p * k := hk
        _ = p ^ e * (p * k) := by ring
    have hpa' : p ∣ a' := (hp.dvd_mul.mp ⟨k, hpa'b⟩).resolve_right hb
    obtain ⟨c, hc⟩ := hpa'
    exact ⟨c, by rw [ha', hc, pow_succ]; ring⟩

private theorem dvd_right_of_add_eq {p a b c : ℕ} (hp : p.Prime)
    (ha : p ∣ a) (hc : p ∣ c) (heq : a + b = c) : p ∣ b := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hc
  have hxy : x ≤ y := Nat.le_of_mul_le_mul_left (show p * x ≤ p * y by omega) hp.pos
  obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hxy
  refine ⟨z, ?_⟩
  rw [hz, mul_add] at hy
  omega

private theorem pow_ne_two_of_ge_three {w r : ℕ} (hr : 3 ≤ r) : w ^ r ≠ 2 := by
  intro h
  by_cases hw0 : w = 0
  · rw [hw0, zero_pow (by omega)] at h
    omega
  · by_cases hw1 : w = 1
    · rw [hw1, one_pow] at h
      omega
    · have hw2 : 2 ≤ w := by omega
      have h8 : 2 ^ 3 ≤ w ^ r :=
        le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hr) (Nat.pow_le_pow_left hw2 r)
      norm_num at h8
      omega

private theorem odd_of_pow_odd {x r : ℕ} (hr : 0 < r) (hodd : x ^ r % 2 = 1) : Odd x := by
  have hx2 : x % 2 = 1 := by
    by_contra h
    have hx0 : x % 2 = 0 := by omega
    have hpow0 : x ^ r % 2 = 0 := by
      rw [Nat.pow_mod, hx0, zero_pow (by omega), Nat.zero_mod]
    omega
  exact ⟨x / 2, by omega⟩

private theorem two_mul_le_two_pow_pred : ∀ p : ℕ, 5 ≤ p → 2 * p ≤ 2 ^ (p - 1) := by
  intro p
  induction p with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro h
    by_cases hn4 : n = 4
    · subst hn4
      decide
    · have ih' := ih (by omega)
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        rw [← pow_succ', show n - 1 + 1 = n by omega]
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub, hpow]
      omega

private theorem chebyshev_step {u v : ℕ} (hvu : v < u) (k : ℕ) :
    (u + v) * (u ^ k + v ^ k) ≤ 2 * (u ^ (k + 1) + v ^ (k + 1)) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hvu.le
  have hpow_le : v ^ k ≤ u ^ k := Nat.pow_le_pow_left hvu.le k
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hpow_le
  have hid : 2 * (u ^ (k + 1) + v ^ (k + 1)) =
      (u + v) * (u ^ k + v ^ k) + d * e := by
    rw [pow_succ', pow_succ', he, hd]
    ring
  omega

private theorem chebyshev_pow {u v : ℕ} (hvu : v < u) :
    ∀ k : ℕ, 1 ≤ k → (u + v) ^ k ≤ 2 ^ (k - 1) * (u ^ k + v ^ k) := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro _
    by_cases hn0 : n = 0
    · subst hn0
      simp
    · have ih' := ih (by omega)
      have h1 : (u + v) ^ (n + 1) ≤ (u + v) * (2 ^ (n - 1) * (u ^ n + v ^ n)) := by
        rw [pow_succ']
        exact Nat.mul_le_mul_left (u + v) ih'
      have h2 : 2 ^ (n - 1) * ((u + v) * (u ^ n + v ^ n)) ≤
          2 ^ (n - 1) * (2 * (u ^ (n + 1) + v ^ (n + 1))) :=
        Nat.mul_le_mul_left (2 ^ (n - 1)) (chebyshev_step hvu n)
      have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
        rw [← pow_succ, show n - 1 + 1 = n by omega]
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      calc
        (u + v) ^ (n + 1) ≤ (u + v) * (2 ^ (n - 1) * (u ^ n + v ^ n)) := h1
        _ = 2 ^ (n - 1) * ((u + v) * (u ^ n + v ^ n)) := by ring
        _ ≤ 2 ^ (n - 1) * (2 * (u ^ (n + 1) + v ^ (n + 1))) := h2
        _ = 2 ^ n * (u ^ (n + 1) + v ^ (n + 1)) := by rw [hpow]; ring

private theorem pow_add_pow_lt_add_pow {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    ∀ k : ℕ, 2 ≤ k → u ^ k + v ^ k < (u + v) ^ k := by
  intro k
  induction k with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro hk
    by_cases hn1 : n = 1
    · subst hn1
      have hexp : (u + v) ^ (1 + 1) = u ^ (1 + 1) + 2 * (u * v) + v ^ (1 + 1) := by ring
      have huv_pos : 0 < u * v := Nat.mul_pos hu hv
      omega
    · have hlt := ih (by omega)
      have h1 : u ^ (n + 1) + v ^ (n + 1) ≤ (u + v) * (u ^ n + v ^ n) := by
        have heq : (u + v) * (u ^ n + v ^ n) =
            u ^ (n + 1) + v ^ (n + 1) + u * v ^ n + v * u ^ n := by
          rw [pow_succ', pow_succ']
          ring
        omega
      have h2 : (u + v) * (u ^ n + v ^ n) < (u + v) * (u + v) ^ n :=
        Nat.mul_lt_mul_of_pos_left hlt (by omega)
      rw [pow_succ' (u + v)]
      exact lt_of_le_of_lt h1 h2

private theorem int_add_pow_cofactor {D X : ℤ} {p : ℕ} (hp3 : 3 ≤ p) (hodd : Odd p) :
    (D + (-X)) ^ p + X ^ p =
      D * ((p : ℤ) * X ^ (p - 1) + D * ((p.choose 2 : ℤ) * (-X) ^ (p - 2)) +
        D ^ 2 * ∑ j ∈ Finset.range (p - 2),
          D ^ j * (-X) ^ (p - (j + 3)) * (p.choose (j + 3) : ℤ)) := by
  have hneg_even : (-X) ^ (p - 1) = X ^ (p - 1) := by
    obtain ⟨k, hk⟩ := hodd
    have h2k : p - 1 = 2 * k := by omega
    rw [h2k, pow_mul, pow_mul]
    congr 1
    ring
  have hbinom : (D + (-X)) ^ p =
      (∑ k ∈ Finset.range p, D ^ (k + 1) * (-X) ^ (p - (k + 1)) * (p.choose (k + 1) : ℤ)) +
        D ^ 0 * (-X) ^ (p - 0) * (p.choose 0 : ℤ) := by
    calc
      (D + (-X)) ^ p =
          ∑ m ∈ Finset.range (p + 1), D ^ m * (-X) ^ (p - m) * (p.choose m : ℤ) :=
        add_pow D (-X) p
      _ = _ :=
        Finset.sum_range_succ' (fun m => D ^ m * (-X) ^ (p - m) * (p.choose m : ℤ)) p
  have h0 : D ^ 0 * (-X) ^ (p - 0) * (p.choose 0 : ℤ) = -(X ^ p) := by
    rw [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, Odd.neg_pow hodd X]
    ring
  rw [h0] at hbinom
  have hrf1 : Finset.range p = Finset.range ((p - 1) + 1) := by
    congr 1
    omega
  rw [hrf1, Finset.sum_range_succ'] at hbinom
  have h1 : D ^ (0 + 1) * (-X) ^ (p - (0 + 1)) * (p.choose (0 + 1) : ℤ) =
      D * ((p : ℤ) * X ^ (p - 1)) := by
    have h01 : 0 + 1 = 1 := rfl
    rw [h01, pow_one, Nat.choose_one_right, hneg_even]
    ring
  rw [h1] at hbinom
  have hrf2 : Finset.range (p - 1) = Finset.range ((p - 2) + 1) := by
    congr 1
    omega
  rw [hrf2, Finset.sum_range_succ'] at hbinom
  have h2 : D ^ (0 + 1 + 1) * (-X) ^ (p - (0 + 1 + 1)) * (p.choose (0 + 1 + 1) : ℤ) =
      D * (D * ((p.choose 2 : ℤ) * (-X) ^ (p - 2))) := by
    have h02 : 0 + 1 + 1 = 2 := rfl
    rw [h02]
    ring
  rw [h2] at hbinom
  have htail :
      (∑ j ∈ Finset.range (p - 2),
        D ^ (j + 1 + 1 + 1) * (-X) ^ (p - (j + 1 + 1 + 1)) * (p.choose (j + 1 + 1 + 1) : ℤ)) =
      D * (D ^ 2 * ∑ j ∈ Finset.range (p - 2),
        D ^ j * (-X) ^ (p - (j + 3)) * (p.choose (j + 3) : ℤ)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h3 : j + 1 + 1 + 1 = j + 3 := rfl
    rw [h3, pow_add D j 3]
    ring
  rw [htail] at hbinom
  linear_combination hbinom

private theorem cofactor_binom_int {p u v : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (huv_pos : 0 < u + v) :
    ∃ R : ℤ, (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
      (p : ℤ) * (v : ℤ) ^ (p - 1) +
      ((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
      ((u : ℤ) + (v : ℤ)) ^ 2 * R := by
  let D : ℤ := (u : ℤ) + (v : ℤ)
  let R : ℤ := ∑ j ∈ Finset.range (p - 2),
    D ^ j * (-(v : ℤ)) ^ (p - (j + 3)) * (p.choose (j + 3) : ℤ)
  refine ⟨R, ?_⟩
  have hmul_nat : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
  have hmul_int : D * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
    have hcast : ((u + v : ℕ) : ℤ) * (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) =
        ((u ^ p + v ^ p : ℕ) : ℤ) := by exact_mod_cast hmul_nat
    push_cast at hcast
    exact hcast
  have hexp := int_add_pow_cofactor (D := D) (X := (v : ℤ)) (by omega : 3 ≤ p) hodd
  have hDu : D + -(v : ℤ) = (u : ℤ) := by dsimp [D]; ring
  rw [hDu] at hexp
  have hD_ne : D ≠ 0 := by dsimp [D]; omega
  apply mul_left_cancel₀ hD_ne
  rw [hmul_int]
  exact hexp

private theorem cofactor_odd {p u v : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (hv : 0 < v) (hcop : u.Coprime v) : ((u ^ p + v ^ p) / (u + v)) % 2 = 1 := by
  let Q : ℕ := (u ^ p + v ^ p) / (u + v)
  have hmul : (u + v) * Q = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
  by_cases h2s : (u + v) % 2 = 0
  · have hv_odd : v % 2 = 1 := by
      by_contra hv0
      have hv2 : 2 ∣ v := ⟨v / 2, by omega⟩
      have hu2 : 2 ∣ u := ⟨u / 2, by omega⟩
      have hg2 : 2 ∣ u.gcd v := Nat.dvd_gcd hu2 hv2
      rw [hcop.gcd_eq_one] at hg2
      have h1 : 2 = 1 := Nat.eq_one_of_dvd_one hg2
      omega
    obtain ⟨R, hR⟩ := cofactor_binom_int hp5 hodd (by omega : 0 < u + v)
    change (Q : ℤ) = _ at hR
    have h2S : (2 : ℤ) ∣ (u : ℤ) + (v : ℤ) := ⟨((u + v) / 2 : ℕ), by omega⟩
    obtain ⟨k, hk⟩ := h2S
    have hp_odd : p % 2 = 1 := by obtain ⟨m, hm⟩ := hodd; omega
    have hvp_odd : v ^ (p - 1) % 2 = 1 := by
      rw [Nat.pow_mod, hv_odd, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
    have hpv_odd : (p * v ^ (p - 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hp_odd, hvp_odd]
    have hmod_int : ((Q : ℤ) - ((p * v ^ (p - 1) : ℕ) : ℤ)) % 2 = 0 := by
      have hdiff : (Q : ℤ) - ((p * v ^ (p - 1) : ℕ) : ℤ) =
          2 * (k * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) + 2 * k ^ 2 * R) := by
        push_cast
        rw [hR, hk]
        ring
      rw [hdiff]
      omega
    omega
  · have hs_odd : (u + v) % 2 = 1 := by omega
    have hu_mod : u % 2 = 0 ∨ u % 2 = 1 := by omega
    have hv_mod : v % 2 = 0 ∨ v % 2 = 1 := by omega
    have hsum_odd : (u ^ p + v ^ p) % 2 = 1 := by
      rcases hu_mod with hu2 | hu2 <;> rcases hv_mod with hv2 | hv2
      · omega
      · have hup : u ^ p % 2 = 0 := by rw [Nat.pow_mod, hu2, zero_pow (by omega), Nat.zero_mod]
        have hvp : v ^ p % 2 = 1 := by
          rw [Nat.pow_mod, hv2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        rw [Nat.add_mod, hup, hvp]
      · have hup : u ^ p % 2 = 1 := by
          rw [Nat.pow_mod, hu2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
        have hvp : v ^ p % 2 = 0 := by rw [Nat.pow_mod, hv2, zero_pow (by omega), Nat.zero_mod]
        rw [Nat.add_mod, hup, hvp]
      · omega
    by_contra hQ0
    have hQ2 : Q % 2 = 0 := by omega
    have hmul0 : ((u + v) * Q) % 2 = 0 := by rw [Nat.mul_mod, hQ2]; omega
    rw [hmul] at hmul0
    omega

private theorem cofactor_common_eq_prime {p u v q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hodd : Odd p) (hv : 0 < v) (hcop : u.Coprime v) (hq : q.Prime)
    (hqs : q ∣ u + v) (hqQ : q ∣ (u ^ p + v ^ p) / (u + v)) : q = p := by
  obtain ⟨R, hR⟩ := cofactor_binom_int hp5 hodd (by omega : 0 < u + v)
  have hqS : (q : ℤ) ∣ (u : ℤ) + (v : ℤ) := by exact_mod_cast hqs
  have hqQZ : (q : ℤ) ∣ (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) := by exact_mod_cast hqQ
  have hq_pv_Z : (q : ℤ) ∣ (p : ℤ) * (v : ℤ) ^ (p - 1) := by
    have htail : (q : ℤ) ∣ ((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
        ((u : ℤ) + (v : ℤ)) ^ 2 * R := by
      refine dvd_add (dvd_mul_of_dvd_left hqS _) ?_
      exact dvd_mul_of_dvd_left (dvd_trans hqS (dvd_pow_self _ (by decide : 2 ≠ 0))) R
    have heq : (p : ℤ) * (v : ℤ) ^ (p - 1) =
        (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) -
        (((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
          ((u : ℤ) + (v : ℤ)) ^ 2 * R) := by
      linear_combination -hR
    rw [heq]
    exact dvd_sub hqQZ htail
  have hq_pv : q ∣ p * v ^ (p - 1) := by exact_mod_cast hq_pv_Z
  rcases hq.dvd_mul.mp hq_pv with hqp | hqvpow
  · rcases (Nat.dvd_prime hp).mp hqp with h1 | hEq
    · exact absurd h1 hq.ne_one
    · exact hEq
  · exfalso
    have hqv : q ∣ v := hq.dvd_of_dvd_pow hqvpow
    have hqu : q ∣ u := dvd_right_of_add_eq hq hqv hqs (by ring)
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem cofactor_exact_prime_dvd {p u v : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hodd : Odd p) (hv : 0 < v) (hcop : u.Coprime v) (hps : p ∣ u + v) :
    p ∣ (u ^ p + v ^ p) / (u + v) ∧ ¬ p ^ 2 ∣ (u ^ p + v ^ p) / (u + v) ∧
      ¬ p ∣ u ∧ ¬ p ∣ v := by
  have hnot_v : ¬ p ∣ v := by
    intro hpv
    have hpu : p ∣ u := dvd_right_of_add_eq hp hpv hps (by ring)
    have hpg : p ∣ u.gcd v := Nat.dvd_gcd hpu hpv
    rw [hcop.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
  have hnot_u : ¬ p ∣ u := by
    intro hpu
    have hpv : p ∣ v := dvd_right_of_add_eq hp hpu hps (by ring)
    exact hnot_v hpv
  obtain ⟨R, hR⟩ := cofactor_binom_int hp5 hodd (by omega : 0 < u + v)
  have hpS : (p : ℤ) ∣ (u : ℤ) + (v : ℤ) := by exact_mod_cast hps
  have hp_choose2_nat : p ∣ p.choose 2 := hp.dvd_choose_self (by decide : 2 ≠ 0) (by omega)
  have hp_choose2 : (p : ℤ) ∣ (p.choose 2 : ℤ) := by exact_mod_cast hp_choose2_nat
  have hp2_tail : (p : ℤ) ^ 2 ∣
      ((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
      ((u : ℤ) + (v : ℤ)) ^ 2 * R := by
    refine dvd_add ?_ ?_
    · obtain ⟨s0, hs0⟩ := hpS
      obtain ⟨c0, hc0⟩ := hp_choose2
      exact ⟨s0 * c0 * (-(v : ℤ)) ^ (p - 2), by rw [hs0, hc0]; ring⟩
    · obtain ⟨s0, hs0⟩ := hpS
      exact ⟨s0 ^ 2 * R, by rw [hs0]; ring⟩
  have hpQ_Z : (p : ℤ) ∣ (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) := by
    rw [hR]
    have hp_tail : (p : ℤ) ∣
        ((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
        ((u : ℤ) + (v : ℤ)) ^ 2 * R :=
      dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hp2_tail
    rw [add_assoc]
    exact dvd_add (dvd_mul_right (p : ℤ) _) hp_tail
  have hpQ : p ∣ (u ^ p + v ^ p) / (u + v) := by exact_mod_cast hpQ_Z
  have hnot_p2Q : ¬ p ^ 2 ∣ (u ^ p + v ^ p) / (u + v) := by
    intro hp2Q
    have hp2Q_Z : (p : ℤ) ^ 2 ∣ (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) := by exact_mod_cast hp2Q
    have hp2_pv_Z : (p : ℤ) ^ 2 ∣ (p : ℤ) * (v : ℤ) ^ (p - 1) := by
      have heq : (p : ℤ) * (v : ℤ) ^ (p - 1) =
          (((u ^ p + v ^ p) / (u + v) : ℕ) : ℤ) -
          (((u : ℤ) + (v : ℤ)) * ((p.choose 2 : ℤ) * (-(v : ℤ)) ^ (p - 2)) +
            ((u : ℤ) + (v : ℤ)) ^ 2 * R) := by
        linear_combination -hR
      rw [heq]
      exact dvd_sub hp2Q_Z hp2_tail
    have hp2_pv : p ^ 2 ∣ p * v ^ (p - 1) := by exact_mod_cast hp2_pv_Z
    obtain ⟨k, hk⟩ := hp2_pv
    have hpvpow : p ∣ v ^ (p - 1) := by
      refine ⟨k, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * v ^ (p - 1) = p ^ 2 * k := hk
        _ = p * (p * k) := by ring
    exact hnot_v (hp.dvd_of_dvd_pow hpvpow)
  exact ⟨hpQ, hnot_p2Q, hnot_u, hnot_v⟩

private theorem cofactor_prime_split {p u v q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hodd : Odd p) (hv : 0 < v) (hcop : u.Coprime v) (hq : q.Prime) (hqp : q ≠ p)
    (hqQ : q ∣ (u ^ p + v ^ p) / (u + v)) : 2 * p ∣ q - 1 := by
  have hQ_odd : ((u ^ p + v ^ p) / (u + v)) % 2 = 1 := cofactor_odd hp5 hodd hv hcop
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hqQ
    omega
  have hq_not_s : ¬ q ∣ u + v := fun hqs => hqp (cofactor_common_eq_prime hp hp5 hodd hv hcop hq hqs hqQ)
  have hq_sum : q ∣ u ^ p + v ^ p := by
    have hmul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
      Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
    rw [← hmul]
    exact dvd_mul_of_dvd_right hqQ (u + v)
  have : Fact q.Prime := ⟨hq⟩
  have hsum0 : (u : ZMod q) ^ p + (v : ZMod q) ^ p = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (u ^ p + v ^ p) q).mpr hq_sum
    push_cast at h
    exact h
  have hv_ne : (v : ZMod q) ≠ 0 := by
    intro hv0
    rw [hv0, zero_pow hp.ne_zero, add_zero] at hsum0
    have hu0 : (u : ZMod q) = 0 := by
      by_contra hn
      exact pow_ne_zero p hn hsum0
    have hqu : q ∣ u := (ZMod.natCast_eq_zero_iff u q).mp hu0
    have hqv : q ∣ v := (ZMod.natCast_eq_zero_iff v q).mp hv0
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hne : (u : ZMod q) ≠ -(v : ZMod q) := by
    intro heq
    have hs0 : ((u + v : ℕ) : ZMod q) = 0 := by
      push_cast
      linear_combination heq
    exact hq_not_s ((ZMod.natCast_eq_zero_iff (u + v) q).mp hs0)
  have hpow_eq : (u : ZMod q) ^ p = (-(v : ZMod q)) ^ p := by
    rw [Odd.neg_pow hodd]
    linear_combination hsum0
  have hp_dvd : p ∣ q - 1 :=
    (equal_or_split hp (neg_ne_zero.mpr hv_ne) hpow_eq).resolve_left hne
  have hq_odd : Odd q := hq.odd_of_ne_two hq_ne2
  have h2_dvd : 2 ∣ q - 1 := by
    obtain ⟨k, hk⟩ := hq_odd
    exact ⟨k, by omega⟩
  have h2p_cop : (2 : ℕ).Coprime p := by
    obtain ⟨m, hm⟩ := hodd
    have h2n : ¬ 2 ∣ p := by
      intro h2p
      obtain ⟨t, ht⟩ := h2p
      omega
    exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)).mpr h2n
  exact h2p_cop.mul_dvd_of_dvd_of_dvd h2_dvd hp_dvd

private theorem mod_two_mul_prime_eq_one {p : ℕ} (hp5 : 5 ≤ p) :
    ∀ b : ℕ, 0 < b → (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) → b % (2 * p) = 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb hprimes
    by_cases hb1 : b = 1
    · rw [hb1]
      exact Nat.mod_eq_of_lt (by omega)
    · have hq : b.minFac.Prime := Nat.minFac_prime (by omega)
      have hqb : b.minFac ∣ b := Nat.minFac_dvd b
      obtain ⟨b', hb'⟩ := hqb
      have hb'_pos : 0 < b' := by
        by_contra h0
        have hz : b' = 0 := by omega
        rw [hz, mul_zero] at hb'
        omega
      have hq2 : 2 ≤ b.minFac := hq.two_le
      have hb'_lt : b' < b := by
        have hle : 2 * b' ≤ b.minFac * b' := Nat.mul_le_mul_right b' hq2
        omega
      have hb'_mod : b' % (2 * p) = 1 := by
        apply ih b' hb'_lt hb'_pos
        intro q hqp hqb'
        exact hprimes q hqp (dvd_trans hqb' ⟨b.minFac, by rw [mul_comm]; exact hb'⟩)
      have hq_div : 2 * p ∣ b.minFac - 1 := hprimes b.minFac hq (Nat.minFac_dvd b)
      obtain ⟨k, hk⟩ := hq_div
      have hq_eq : b.minFac = 1 + 2 * p * k := by omega
      have hq_mod : b.minFac % (2 * p) = 1 := by
        rw [hq_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      rw [hb', Nat.mul_mod, hq_mod, hb'_mod, one_mul, Nat.mod_eq_of_lt (by omega)]

private theorem ge_two_mul_prime_succ {p b : ℕ} (_hp5 : 5 ≤ p) (hb2 : 2 ≤ b)
    (hb_mod : b % (2 * p) = 1) : 2 * p + 1 ≤ b := by
  have hdiv := Nat.div_add_mod b (2 * p)
  by_cases h0 : b / (2 * p) = 0
  · rw [h0, mul_zero, zero_add, hb_mod] at hdiv
    omega
  · have hge : 2 * p * 1 ≤ 2 * p * (b / (2 * p)) :=
      Nat.mul_le_mul_left (2 * p) (Nat.pos_of_ne_zero h0)
    omega

private theorem cofactor_gt_prime {p u v : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (hv : 0 < v) (hvu : v < u) : p < (u ^ p + v ^ p) / (u + v) := by
  have hmul : (u + v) * ((u ^ p + v ^ p) / (u + v)) = u ^ p + v ^ p :=
    Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
  have hu2 : 2 ≤ u := by omega
  have h2p : 2 * p ≤ 2 ^ (p - 1) := two_mul_le_two_pow_pred p hp5
  have hpow : 2 ^ (p - 1) ≤ u ^ (p - 1) := Nat.pow_le_pow_left hu2 (p - 1)
  have hlt1 : (u + v) * p < (2 * u) * p := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have hle2 : u * (2 * p) ≤ u * u ^ (p - 1) := Nat.mul_le_mul_left u (le_trans h2p hpow)
  have hup : u * u ^ (p - 1) = u ^ p := by
    rw [← pow_succ', show p - 1 + 1 = p by omega]
  have hvp_pos : 0 < v ^ p := pow_pos hv p
  have hprod_lt : (u + v) * p < (u + v) * ((u ^ p + v ^ p) / (u + v)) := by
    calc
      (u + v) * p < (2 * u) * p := hlt1
      _ = u * (2 * p) := by ring
      _ ≤ u * u ^ (p - 1) := hle2
      _ = u ^ p := hup
      _ < u ^ p + v ^ p := by omega
      _ = (u + v) * ((u ^ p + v ^ p) / (u + v)) := hmul.symm
  exact Nat.lt_of_mul_lt_mul_left hprod_lt

private theorem odd_pow_four_mod_sixteen {x : ℕ} (hx : Odd x) : x ^ 4 % 16 = 1 := by
  obtain ⟨k, hk⟩ := hx
  have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
      x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
  rcases h16 with h | h | h | h | h | h | h | h <;> rw [Nat.pow_mod, h]

private theorem odd_pow_four_mul_mod_sixteen {x : ℕ} (hx : Odd x) (m : ℕ) :
    x ^ (4 * m) % 16 = 1 := by
  rw [pow_mul, Nat.pow_mod, odd_pow_four_mod_sixteen hx, one_pow,
    Nat.mod_eq_of_lt (by decide : 1 < 16)]

private theorem odd_pow_odd_mod_sixteen_eq_one {x p : ℕ} (hx : Odd x) (hp : Odd p)
    (hxp : x ^ p % 16 = 1) : x % 16 = 1 := by
  have hp_div : p = 4 * (p / 4) + p % 4 := (Nat.div_add_mod p 4).symm
  have hp4 : p % 4 = 1 ∨ p % 4 = 3 := by
    obtain ⟨k, hk⟩ := hp
    omega
  rw [hp_div, pow_add, Nat.mul_mod, odd_pow_four_mul_mod_sixteen hx (p / 4),
    one_mul, Nat.mod_mod] at hxp
  rcases hp4 with h1 | h3
  · rw [h1, pow_one] at hxp
    exact hxp
  · rw [h3] at hxp
    obtain ⟨k, hk⟩ := hx
    have h16 : x % 16 = 1 ∨ x % 16 = 3 ∨ x % 16 = 5 ∨ x % 16 = 7 ∨
        x % 16 = 9 ∨ x % 16 = 11 ∨ x % 16 = 13 ∨ x % 16 = 15 := by omega
    rcases h16 with h | h | h | h | h | h | h | h
    · exact h
    · rw [Nat.pow_mod, h] at hxp; norm_num at hxp
    · rw [Nat.pow_mod, h] at hxp; norm_num at hxp
    · rw [Nat.pow_mod, h] at hxp; norm_num at hxp
    · rw [Nat.pow_mod, h] at hxp; norm_num at hxp
    · rw [Nat.pow_mod, h] at hxp; norm_num at hxp
    · rw [Nat.pow_mod, h] at hxp; norm_num at hxp
    · rw [Nat.pow_mod, h] at hxp; norm_num at hxp

private theorem even_pow_ge_five_mod_sixteen {x p : ℕ} (hx : Even x) (hp5 : 5 ≤ p) :
    x ^ p % 16 = 0 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hp5
  have h16 : 16 ∣ x ^ p := by
    rw [hd, pow_add, hk]
    exact dvd_mul_of_dvd_left ⟨2 * k ^ 5, by ring⟩ ((k + k) ^ d)
  exact Nat.mod_eq_zero_of_dvd h16

private theorem coprime_of_dvd_add {u v a : ℕ} (hcop : u.Coprime v) (ha : a ∣ u + v) :
    u.Coprime a ∧ v.Coprime a := by
  constructor
  · by_contra hnot
    obtain ⟨q, hq, hqu, hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqv : q ∣ v := dvd_right_of_add_eq hq hqu (dvd_trans hqa ha) rfl
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  · by_contra hnot
    obtain ⟨q, hq, hqv, hqa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hqu : q ∣ u := dvd_right_of_add_eq hq hqv (dvd_trans hqa ha) (by ring)
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [hcop.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem parity_r3 {u v a : ℕ} (hcop : u.Coprime v)
    (ha_odd_iff : (u + v) % 2 = 0 ↔ a % 2 = 0) (ha3_dvd : a ^ 3 ∣ u + v) :
    (Odd u ∧ Odd v ∧ Even a ∧ 8 ∣ u + v) ∨
    (Odd a ∧ ((Even u ∧ Odd v) ∨ (Odd u ∧ Even v))) := by
  have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases hu2 with hu | hu <;> rcases hv2 with hv | hv
  · exfalso
    have h2g : 2 ∣ u.gcd v := Nat.dvd_gcd ⟨u / 2, by omega⟩ ⟨v / 2, by omega⟩
    rw [hcop.gcd_eq_one] at h2g
    have h1 : 2 = 1 := Nat.eq_one_of_dvd_one h2g
    omega
  · right
    have ha_odd : a % 2 = 1 := by
      by_contra h
      have ha0 : a % 2 = 0 := by omega
      have hs0 := ha_odd_iff.mpr ha0
      omega
    exact ⟨⟨a / 2, by omega⟩, Or.inl ⟨⟨u / 2, by omega⟩, ⟨v / 2, by omega⟩⟩⟩
  · right
    have ha_odd : a % 2 = 1 := by
      by_contra h
      have ha0 : a % 2 = 0 := by omega
      have hs0 := ha_odd_iff.mpr ha0
      omega
    exact ⟨⟨a / 2, by omega⟩, Or.inr ⟨⟨u / 2, by omega⟩, ⟨v / 2, by omega⟩⟩⟩
  · left
    have ha0 : a % 2 = 0 := ha_odd_iff.mp (by omega)
    have h2a : 2 ∣ a := ⟨a / 2, by omega⟩
    obtain ⟨k, hk⟩ := h2a
    have h8a3 : 8 ∣ a ^ 3 := ⟨k ^ 3, by rw [hk]; ring⟩
    exact ⟨⟨u / 2, by omega⟩, ⟨v / 2, by omega⟩, ⟨k, by omega⟩, dvd_trans h8a3 ha3_dvd⟩

private theorem r4_even_base_mod16 {p u v w : ℕ} (hp5 : 5 ≤ p) (hodd : Odd p)
    (heven : Even u) (hodd_v : Odd v) (heq : u ^ p + v ^ p = w ^ 4) : v % 16 = 1 := by
  have hu0 : u ^ p % 16 = 0 := even_pow_ge_five_mod_sixteen heven hp5
  have hv_mod2 : v % 2 = 1 := by obtain ⟨k, hk⟩ := hodd_v; omega
  have hu_mod2 : u % 2 = 0 := by obtain ⟨k, hk⟩ := heven; omega
  have hup2 : u ^ p % 2 = 0 := by rw [Nat.pow_mod, hu_mod2, zero_pow (by omega), Nat.zero_mod]
  have hvp2 : v ^ p % 2 = 1 := by
    rw [Nat.pow_mod, hv_mod2, one_pow, Nat.mod_eq_of_lt (by decide : 1 < 2)]
  have hw4_odd : w ^ 4 % 2 = 1 := by
    have hmod := congrArg (fun x : ℕ => x % 2) heq
    rw [Nat.add_mod, hup2, hvp2] at hmod
    omega
  have hw_odd : Odd w := odd_of_pow_odd (by decide : 0 < 4) hw4_odd
  have hw4_16 : w ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen hw_odd
  have hvp16 : v ^ p % 16 = 1 := by
    have hmod := congrArg (fun x : ℕ => x % 16) heq
    rw [Nat.add_mod, hu0, zero_add, Nat.mod_mod, hw4_16] at hmod
    exact hmod
  exact odd_pow_odd_mod_sixteen_eq_one hodd_v hodd hvp16

private theorem descent_r {p r u v w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hr3 : 3 ≤ r)
    (hv : 0 < v) (hvu : v < u) (hcop : u.Coprime v) (heq : u ^ p + v ^ p = w ^ r) :
    (∃ a b : ℕ, 2 ≤ a ∧ 2 * p + 1 ≤ b ∧ Odd b ∧ b % (2 * p) = 1 ∧
      a.Coprime b ∧ u.Coprime a ∧ v.Coprime a ∧ ¬ p ∣ a ∧ ¬ p ∣ b ∧
      (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
      b < a ^ (p - 1) ∧ (a ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * b ^ r ∧
      u + v = a ^ r ∧ (u ^ p + v ^ p) / (u + v) = b ^ r) ∨
    (∃ a b : ℕ, 0 < a ∧ 2 * p + 1 ≤ b ∧ Odd b ∧ b % (2 * p) = 1 ∧
      a.Coprime b ∧ u.Coprime a ∧ v.Coprime a ∧ ¬ p ∣ u ∧ ¬ p ∣ v ∧ ¬ p ∣ b ∧
      (∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) ∧
      p * b ^ r < (p ^ (r - 1) * a ^ r) ^ (p - 1) ∧
      (p ^ (r - 1) * a ^ r) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * b ^ r) ∧
      u + v = p ^ (r - 1) * a ^ r ∧ (u ^ p + v ^ p) / (u + v) = p * b ^ r) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  let s : ℕ := u + v
  let Q : ℕ := (u ^ p + v ^ p) / (u + v)
  have hs_pos : 0 < s := by dsimp [s]; omega
  have hprod : s * Q = w ^ r := by
    have hmul : s * Q = u ^ p + v ^ p :=
      Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
    rw [hmul, heq]
  have hQ_odd : Q % 2 = 1 := cofactor_odd hp5 hodd hv hcop
  have hQ_gt_p : p < Q := cofactor_gt_prime hp5 hodd hv hvu
  have hQ_lt : Q < s ^ (p - 1) := by
    have hlt := pow_add_pow_lt_add_pow (by omega : 0 < u) hv p (by omega)
    have hsp : s * s ^ (p - 1) = s ^ p := by
      rw [← pow_succ', show p - 1 + 1 = p by omega]
    have hmul : s * Q = u ^ p + v ^ p :=
      Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
    have hprod_lt : s * Q < s * s ^ (p - 1) := by
      rw [hmul, hsp]
      exact hlt
    exact Nat.lt_of_mul_lt_mul_left hprod_lt
  have hcheb : s ^ (p - 1) ≤ 2 ^ (p - 1) * Q := by
    have hle := chebyshev_pow hvu p (by omega)
    have hsp : s * s ^ (p - 1) = s ^ p := by
      rw [← pow_succ', show p - 1 + 1 = p by omega]
    have hmul : s * Q = u ^ p + v ^ p :=
      Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
    have hprod_le : s * s ^ (p - 1) ≤ s * (2 ^ (p - 1) * Q) := by
      calc
        s * s ^ (p - 1) = s ^ p := hsp
        _ ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := hle
        _ = 2 ^ (p - 1) * (s * Q) := by rw [← hmul]
        _ = s * (2 ^ (p - 1) * Q) := by ring
    exact Nat.le_of_mul_le_mul_left hprod_le hs_pos
  by_cases hps : p ∣ s
  · -- Ramified: p ∣ u + v
    right
    obtain ⟨hpQ, hnot_p2Q, hnot_u, hnot_v⟩ := cofactor_exact_prime_dvd hp hp5 hodd hv hcop hps
    obtain ⟨Q1, hQ1⟩ := hpQ
    have hnot_pQ1 : ¬ p ∣ Q1 := by
      intro hpQ1
      obtain ⟨k, hk⟩ := hpQ1
      exact hnot_p2Q ⟨k, by rw [hQ1, hk]; ring⟩
    have hpw : p ∣ w := by
      have hpwr : p ∣ w ^ r := by rw [← hprod]; exact dvd_mul_of_dvd_left hps Q
      exact hp.dvd_of_dvd_pow hpwr
    obtain ⟨w1, hw1⟩ := hpw
    have hsQ1_eq : s * Q1 = p ^ (r - 1) * w1 ^ r := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * (s * Q1) = s * (p * Q1) := by ring
        _ = s * Q := by rw [← hQ1]
        _ = w ^ r := hprod
        _ = (p * w1) ^ r := by rw [hw1]
        _ = p ^ r * w1 ^ r := mul_pow p w1 r
        _ = p * (p ^ (r - 1) * w1 ^ r) := by
          rw [show p ^ r = p * p ^ (r - 1) by
            rw [← pow_succ', show r - 1 + 1 = r by omega]]
          ring
    have hpr1_s : p ^ (r - 1) ∣ s :=
      prime_pow_dvd_of_not_dvd hp hnot_pQ1 (r - 1) ⟨w1 ^ r, hsQ1_eq⟩
    obtain ⟨s1, hs1⟩ := hpr1_s
    have hs1Q1_eq : s1 * Q1 = w1 ^ r := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (r - 1))
      calc
        p ^ (r - 1) * (s1 * Q1) = p ^ (r - 1) * s1 * Q1 := by ring
        _ = s * Q1 := by rw [← hs1]
        _ = p ^ (r - 1) * w1 ^ r := hsQ1_eq
    have hs1Q1_cop : s1.Coprime Q1 := by
      by_contra hnot
      obtain ⟨q, hq, hqs1, hqQ1⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqs : q ∣ s := dvd_trans hqs1 ⟨p ^ (r - 1), by rw [hs1]; ring⟩
      have hqQ : q ∣ Q := dvd_trans hqQ1 ⟨p, by dsimp only [Q]; rw [hQ1]; ring⟩
      have hqp : q = p := cofactor_common_eq_prime hp hp5 hodd hv hcop hq hqs hqQ
      exact hnot_pQ1 (hqp ▸ hqQ1)
    obtain ⟨a, b, ha, hb, _, hab_cop⟩ := coprime_mul_eq_pow (by omega : r ≠ 0) hs1Q1_cop hs1Q1_eq
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow (by omega)] at ha
      rw [ha, mul_zero] at hs1
      omega
    have hnot_pb : ¬ p ∣ b := by
      intro hpb
      apply hnot_pQ1
      rw [hb]
      exact dvd_trans hpb (dvd_pow_self b (by omega))
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1 := by
      intro q hq hqb
      have hqp : q ≠ p := fun h => hnot_pb (h ▸ hqb)
      have hqQ : q ∣ Q := by
        dsimp only [Q]
        rw [hQ1, hb]
        exact dvd_mul_of_dvd_right (dvd_trans hqb (dvd_pow_self b (by omega))) p
      exact cofactor_prime_split hp hp5 hodd hv hcop hq hqp hqQ
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · rw [zero_pow (by omega)] at hb
        rw [hb, mul_zero] at hQ1
        omega
      · rw [one_pow] at hb
        rw [hb, mul_one] at hQ1
        omega
    have hb_mod : b % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 b (by omega) hb_primes
    have hb_ge : 2 * p + 1 ≤ b := ge_two_mul_prime_succ hp5 hb2 hb_mod
    have hb_odd : Odd b := by
      have hdiv : 2 * p * (b / (2 * p)) + 1 = b := by
        have h := Nat.div_add_mod b (2 * p)
        rw [hb_mod] at h
        exact h
      exact ⟨p * (b / (2 * p)), by
        calc
          b = 2 * p * (b / (2 * p)) + 1 := hdiv.symm
          _ = 2 * (p * (b / (2 * p))) + 1 := by ring⟩
    have ha_dvd_s : a ∣ u + v := by
      change a ∣ s
      rw [hs1, ha]
      exact dvd_mul_of_dvd_right (dvd_pow_self a (by omega)) (p ^ (r - 1))
    obtain ⟨hua, hva⟩ := coprime_of_dvd_add hcop ha_dvd_s
    have hs_eq : u + v = p ^ (r - 1) * a ^ r := by change s = _; rw [hs1, ha]
    have hQ_eq : (u ^ p + v ^ p) / (u + v) = p * b ^ r := by rw [hQ1, hb]
    have hlt_ram : p * b ^ r < (p ^ (r - 1) * a ^ r) ^ (p - 1) := by
      rw [← hQ_eq, ← hs_eq]
      exact hQ_lt
    have hcheb_ram : (p ^ (r - 1) * a ^ r) ^ (p - 1) ≤ 2 ^ (p - 1) * (p * b ^ r) := by
      rw [← hQ_eq, ← hs_eq]
      exact hcheb
    exact ⟨a, b, ha_pos, hb_ge, hb_odd, hb_mod, hab_cop, hua, hva, hnot_u, hnot_v, hnot_pb,
      hb_primes, hlt_ram, hcheb_ram, hs_eq, hQ_eq⟩
  · -- Unramified: ¬ p ∣ u + v
    left
    have hsQ_cop : s.Coprime Q := by
      by_contra hnot
      obtain ⟨q, hq, hqs, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqp : q = p := cofactor_common_eq_prime hp hp5 hodd hv hcop hq hqs hqQ
      exact hps (hqp ▸ hqs)
    obtain ⟨a, b, ha, hb, _, hab_cop⟩ := coprime_mul_eq_pow (by omega : r ≠ 0) hsQ_cop hprod
    have ha2 : 2 ≤ a := by
      by_contra hlt
      have ha01 : a = 0 ∨ a = 1 := by omega
      rcases ha01 with rfl | rfl
      · rw [zero_pow (by omega)] at ha
        dsimp [s] at ha
        omega
      · rw [one_pow] at ha
        dsimp [s] at ha
        omega
    have hb2 : 2 ≤ b := by
      by_contra hlt
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · rw [zero_pow (by omega)] at hb
        omega
      · rw [one_pow] at hb
        omega
    have hnot_pa : ¬ p ∣ a := by
      intro hpa
      apply hps
      rw [ha]
      exact dvd_trans hpa (dvd_pow_self a (by omega))
    have hnot_pQ : ¬ p ∣ Q := by
      intro hpQ
      have hp_sum : p ∣ u ^ p + v ^ p := by
        have hmul : s * Q = u ^ p + v ^ p :=
          Nat.mul_div_cancel' (hodd.nat_add_dvd_pow_add_pow u v)
        rw [← hmul]
        exact dvd_mul_of_dvd_right hpQ s
      have : Fact p.Prime := ⟨hp⟩
      have h0 : ((u ^ p + v ^ p : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp_sum
      push_cast at h0
      rw [ZMod.pow_card, ZMod.pow_card] at h0
      have hs0 : ((u + v : ℕ) : ZMod p) = 0 := by push_cast; exact h0
      exact hps ((ZMod.natCast_eq_zero_iff (u + v) p).mp hs0)
    have hnot_pb : ¬ p ∣ b := by
      intro hpb
      apply hnot_pQ
      rw [hb]
      exact dvd_trans hpb (dvd_pow_self b (by omega))
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1 := by
      intro q hq hqb
      have hqp : q ≠ p := fun h => hnot_pb (h ▸ hqb)
      have hqQ : q ∣ Q := by
        rw [hb]
        exact dvd_trans hqb (dvd_pow_self b (by omega))
      exact cofactor_prime_split hp hp5 hodd hv hcop hq hqp hqQ
    have hb_mod : b % (2 * p) = 1 := mod_two_mul_prime_eq_one hp5 b (by omega) hb_primes
    have hb_ge : 2 * p + 1 ≤ b := ge_two_mul_prime_succ hp5 hb2 hb_mod
    have hb_odd : Odd b := by
      have hdiv : 2 * p * (b / (2 * p)) + 1 = b := by
        have h := Nat.div_add_mod b (2 * p)
        rw [hb_mod] at h
        exact h
      exact ⟨p * (b / (2 * p)), by
        calc
          b = 2 * p * (b / (2 * p)) + 1 := hdiv.symm
          _ = 2 * (p * (b / (2 * p))) + 1 := by ring⟩
    have ha_dvd_s : a ∣ u + v := by
      change a ∣ s
      rw [ha]
      exact dvd_pow_self a (by omega)
    obtain ⟨hua, hva⟩ := coprime_of_dvd_add hcop ha_dvd_s
    have hlt_unram : b < a ^ (p - 1) := by
      have hpow_lt : b ^ r < (a ^ (p - 1)) ^ r := by
        have hrew : (a ^ (p - 1)) ^ r = (a ^ r) ^ (p - 1) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        rw [hrew, ← ha, ← hb]
        exact hQ_lt
      exact (Nat.pow_lt_pow_iff_left (by omega : r ≠ 0)).mp hpow_lt
    have hcheb_unram : (a ^ (p - 1)) ^ r ≤ 2 ^ (p - 1) * b ^ r := by
      have hrew : (a ^ (p - 1)) ^ r = (a ^ r) ^ (p - 1) := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      rw [hrew, ← ha, ← hb]
      exact hcheb
    exact ⟨a, b, ha2, hb_ge, hb_odd, hb_mod, hab_cop, hua, hva, hnot_pa, hnot_pb,
      hb_primes, hlt_unram, hcheb_unram, ha, hb⟩

private theorem solve_r3 (h1 : H1) (h2 : H2) {p u v w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hv : 0 < v) (hvu : v < u) (hcop : u.Coprime v) (heq : u ^ p + v ^ p = w ^ 3) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases descent_r hp hp5 (by decide : 3 ≤ 3) hv hvu hcop heq with
    ⟨a, b, ha2, hb_ge, hb_odd, hb_mod, hab, hua, hva, hpa, hpb, hb_primes, hlt, hcheb, hs, hQ⟩ |
    ⟨a, b, ha_pos, hb_ge, hb_odd, hb_mod, hab, hua, hva, hpu, hpv, hpb, hb_primes, hlt, hcheb, hs, hQ⟩
  · have hpar := parity_r3 hcop (a := a) (by
      rw [hs]
      constructor
      · intro h0
        by_contra h1'
        have ha1 : a % 2 = 1 := by omega
        have ha3 : a ^ 3 % 2 = 1 := by rw [Nat.pow_mod, ha1]
        omega
      · intro ha0
        rw [Nat.pow_mod, ha0, zero_pow (by decide : 3 ≠ 0), Nat.zero_mod]) ⟨1, by rw [hs]; ring⟩
    exact h1 p u v a b hp hp5 hv hvu hcop ha2 hb_ge hb_odd hb_mod hab hua hva hpa hpb
      hb_primes hlt hcheb hpar hs hQ
  · change u + v = p ^ 2 * a ^ 3 at hs
    have hp_odd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hodd; omega
    have hp2_odd : p ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hp_odd]
    have hpar := parity_r3 hcop (a := a) (by
      rw [hs, Nat.mul_mod, hp2_odd, one_mul, Nat.mod_mod]
      constructor
      · intro h0
        by_contra h1'
        have ha1 : a % 2 = 1 := by omega
        have ha3 : a ^ 3 % 2 = 1 := by rw [Nat.pow_mod, ha1]
        omega
      · intro ha0
        rw [Nat.pow_mod, ha0, zero_pow (by decide : 3 ≠ 0), Nat.zero_mod]) ⟨p ^ 2, by rw [hs]; ring⟩
    exact h2 p u v a b hp hp5 hv hvu hcop ha_pos hb_ge hb_odd hb_mod hab hua hva hpu hpv hpb
      hb_primes hlt hcheb hpar hs hQ

private theorem solve_r4 (h3 : H3) (h4 : H4) {p u v w : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hv : 0 < v) (hvu : v < u) (hcop : u.Coprime v) (heq : u ^ p + v ^ p = w ^ 4) : False := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rcases descent_r hp hp5 (by decide : 3 ≤ 4) hv hvu hcop heq with
    ⟨a, b, ha2, hb_ge, hb_odd, hb_mod, hab, hua, hva, hpa, hpb, hb_primes, hlt, hcheb, hs, hQ⟩ |
    ⟨a, b, ha_pos, hb_ge, hb_odd, hb_mod, hab, hua, hva, hpu, hpv, hpb, hb_primes, hlt, hcheb, hs, hQ⟩
  · have htrich : (Odd u ∧ Odd v ∧ Even a ∧ 16 ∣ u + v) ∨
        (Even u ∧ Odd v ∧ Odd a ∧ 16 ∣ u ∧ v % 16 = 1) ∨
        (Odd u ∧ Even v ∧ Odd a ∧ 16 ∣ v ∧ u % 16 = 1) := by
      have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hu2 with hu | hu <;> rcases hv2 with hv2' | hv2'
      · exfalso
        have h2g : 2 ∣ u.gcd v := Nat.dvd_gcd ⟨u / 2, by omega⟩ ⟨v / 2, by omega⟩
        rw [hcop.gcd_eq_one] at h2g
        have h1 : 2 = 1 := Nat.eq_one_of_dvd_one h2g
        omega
      · right; left
        have heu : Even u := ⟨u / 2, by omega⟩
        have hov : Odd v := ⟨v / 2, by omega⟩
        have ha_odd : Odd a := odd_of_pow_odd (by decide : 0 < 4) (by omega)
        have hv16 : v % 16 = 1 := r4_even_base_mod16 hp5 hodd heu hov heq
        have ha4_16 : a ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen ha_odd
        have h16u : 16 ∣ u := ⟨u / 16, by omega⟩
        exact ⟨heu, hov, ha_odd, h16u, hv16⟩
      · right; right
        have hou : Odd u := ⟨u / 2, by omega⟩
        have hev : Even v := ⟨v / 2, by omega⟩
        have ha_odd : Odd a := odd_of_pow_odd (by decide : 0 < 4) (by omega)
        have hu16 : u % 16 = 1 :=
          r4_even_base_mod16 hp5 hodd hev hou (by rw [add_comm]; exact heq)
        have ha4_16 : a ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen ha_odd
        have h16v : 16 ∣ v := ⟨v / 16, by omega⟩
        exact ⟨hou, hev, ha_odd, h16v, hu16⟩
      · left
        have ha0 : a % 2 = 0 := by
          by_contra h1'
          have ha1 : a % 2 = 1 := by omega
          have ha4 : a ^ 4 % 2 = 1 := by rw [Nat.pow_mod, ha1]
          omega
        obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
        have h16s : 16 ∣ u + v := ⟨k ^ 4, by rw [hs, hk]; ring⟩
        exact ⟨⟨u / 2, by omega⟩, ⟨v / 2, by omega⟩, ⟨k, by omega⟩, h16s⟩
    exact h3 p u v a b hp hp5 hv hvu hcop ha2 hb_ge hb_odd hb_mod hab hua hva hpa hpb
      hb_primes hlt hcheb htrich hs hQ
  · change u + v = p ^ 3 * a ^ 4 at hs
    have hp_odd : p % 2 = 1 := by obtain ⟨k, hk⟩ := hodd; omega
    have hp3_odd : p ^ 3 % 2 = 1 := by rw [Nat.pow_mod, hp_odd]
    have htrich : (Odd u ∧ Odd v ∧ Even a ∧ 16 ∣ u + v) ∨
        (Even u ∧ Odd v ∧ Odd a ∧ v % 16 = 1 ∧ (u + 1) % 16 = p ^ 3 % 16) ∨
        (Odd u ∧ Even v ∧ Odd a ∧ u % 16 = 1 ∧ (v + 1) % 16 = p ^ 3 % 16) := by
      have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
      have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      rcases hu2 with hu | hu <;> rcases hv2 with hv2' | hv2'
      · exfalso
        have h2g : 2 ∣ u.gcd v := Nat.dvd_gcd ⟨u / 2, by omega⟩ ⟨v / 2, by omega⟩
        rw [hcop.gcd_eq_one] at h2g
        have h1 : 2 = 1 := Nat.eq_one_of_dvd_one h2g
        omega
      · right; left
        have heu : Even u := ⟨u / 2, by omega⟩
        have hov : Odd v := ⟨v / 2, by omega⟩
        have ha4_odd : a ^ 4 % 2 = 1 := by
          have hmod := congrArg (fun x : ℕ => x % 2) hs
          rw [Nat.mul_mod, hp3_odd, one_mul, Nat.mod_mod] at hmod
          omega
        have ha_odd : Odd a := odd_of_pow_odd (by decide : 0 < 4) ha4_odd
        have hv16 : v % 16 = 1 := r4_even_base_mod16 hp5 hodd heu hov heq
        have ha4_16 : a ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen ha_odd
        have hs16 : (u + v) % 16 = p ^ 3 % 16 := by
          rw [hs, Nat.mul_mod, ha4_16, mul_one, Nat.mod_mod]
        have hu1_16 : (u + 1) % 16 = p ^ 3 % 16 := by
          rw [← hs16, Nat.add_mod u v, hv16, Nat.add_mod u 1, Nat.mod_eq_of_lt (by decide : 1 < 16)]
        exact ⟨heu, hov, ha_odd, hv16, hu1_16⟩
      · right; right
        have hou : Odd u := ⟨u / 2, by omega⟩
        have hev : Even v := ⟨v / 2, by omega⟩
        have ha4_odd : a ^ 4 % 2 = 1 := by
          have hmod := congrArg (fun x : ℕ => x % 2) hs
          rw [Nat.mul_mod, hp3_odd, one_mul, Nat.mod_mod] at hmod
          omega
        have ha_odd : Odd a := odd_of_pow_odd (by decide : 0 < 4) ha4_odd
        have hu16 : u % 16 = 1 :=
          r4_even_base_mod16 hp5 hodd hev hou (by rw [add_comm]; exact heq)
        have ha4_16 : a ^ 4 % 16 = 1 := odd_pow_four_mod_sixteen ha_odd
        have hs16 : (u + v) % 16 = p ^ 3 % 16 := by
          rw [hs, Nat.mul_mod, ha4_16, mul_one, Nat.mod_mod]
        have hv1_16 : (v + 1) % 16 = p ^ 3 % 16 := by
          rw [← hs16, add_comm u v, Nat.add_mod v u, hu16, Nat.add_mod v 1,
            Nat.mod_eq_of_lt (by decide : 1 < 16)]
        exact ⟨hou, hev, ha_odd, hu16, hv1_16⟩
      · left
        have ha0 : a % 2 = 0 := by
          by_contra h1'
          have ha1 : a % 2 = 1 := by omega
          have ha4 : a ^ 4 % 2 = 1 := by rw [Nat.pow_mod, ha1]
          have hmod := congrArg (fun x : ℕ => x % 2) hs
          rw [Nat.mul_mod, hp3_odd, ha4] at hmod
          omega
        obtain ⟨k, hk⟩ : ∃ k, a = 2 * k := ⟨a / 2, by omega⟩
        have h16s : 16 ∣ u + v := ⟨p ^ 3 * k ^ 4, by rw [hs, hk]; ring⟩
        exact ⟨⟨u / 2, by omega⟩, ⟨v / 2, by omega⟩, ⟨k, by omega⟩, h16s⟩
    exact h4 p u v a b hp hp5 hv hvu hcop ha_pos hb_ge hb_odd hb_mod hab hua hva hpu hpv hpb
      hb_primes hlt hcheb htrich hs hQ

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R3_H3_R2.H2 := by
  intro h1 h2 h3 h4 p u v w hp hp5 hu hv huv
  constructor
  · intro heq
    by_cases huv_eq : u = v
    · subst huv_eq
      have hu1 : u = 1 := by
        have hgcd : u.gcd u = 1 := huv.gcd_eq_one
        rw [Nat.gcd_self] at hgcd
        exact hgcd
      rw [hu1, one_pow] at heq
      change 2 = w ^ 3 at heq
      exact pow_ne_two_of_ge_three (by decide : 3 ≤ 3) heq.symm
    · by_cases hvu : v < u
      · exact solve_r3 h1 h2 hp hp5 hv hvu huv heq
      · exact solve_r3 h1 h2 hp hp5 hu (by omega) huv.symm (by rw [add_comm]; exact heq)
  · intro heq
    by_cases huv_eq : u = v
    · subst huv_eq
      have hu1 : u = 1 := by
        have hgcd : u.gcd u = 1 := huv.gcd_eq_one
        rw [Nat.gcd_self] at hgcd
        exact hgcd
      rw [hu1, one_pow] at heq
      change 2 = w ^ 4 at heq
      exact pow_ne_two_of_ge_three (by decide : 3 ≤ 4) heq.symm
    · by_cases hvu : v < u
      · exact solve_r4 h3 h4 hp hp5 hv hvu huv heq
      · exact solve_r4 h3 h4 hp hp5 hu (by omega) huv.symm (by rw [add_comm]; exact heq)

end OMA.R_BealConjecture_beal_conjecture_R3_H3_R2_H2_R1
