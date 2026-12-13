import OMAReductions.R_BealConjecture_beal_conjecture_R2_H2_R1
import Mathlib

/-!
Generalized Fermat Equations `(3, 3, 23)` and `(23, 23, 3)`:
Sign Normalization, 3-adic and 23-adic Ramification Splits, Exact Cyclotomic
Prime-Divisor Restrictions, and Four-Way Descent Reduction of
`BealConjecture.beal_conjecture.R2.H2.R1.H2`.

Proves unconditionally in `main`:
1. Sign normalization of both `X ^ 3 + Y ^ 3 = Z ^ 23` and `X ^ 23 + Y ^ 23 = Z ^ 3`
   to `0 < Z` and `0 < X + Y`.
2. For `X ^ 3 + Y ^ 3 = Z ^ 23`: exact factorization `(X + Y) * (X ^ 2 - X * Y + Y ^ 2) = Z ^ 23`,
   `q % 6 = 1` for every prime `q ∣ X ^ 2 - X * Y + Y ^ 2` with `q ≠ 3`, elimination of `v = 1`,
   and sharp 3-adic split into unramified `H1` (`4 * v ^ 23 ≠ u ^ 46 + 3 * t ^ 2`) and
   ramified `H2` (`4 * v ^ 23 ≠ 3 ^ 43 * u ^ 46 + t ^ 2`).
3. For `X ^ 23 + Y ^ 23 = Z ^ 3`: exact binomial cubic-remainder expansion of `Φ_23(X, Y)`,
   `v_23(Φ_23(X, Y)) = 1` when `23 ∣ X + Y`, `46 ∣ q - 1` for every prime `q ∣ Φ_23(X, Y)` with
   `q ≠ 23`, strict lower bound `23 * (X + Y) < X ^ 23 + Y ^ 23` (ruling out `v = 1`), and
   exact 23-adic split into unramified `H3` and ramified `H4`.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1

/-- Unramified `(3, 3, 23)` descent (`¬ 3 ∣ X + Y`): no positive coprime `u, v` with `1 < v`,
`¬ 3 ∣ u`, every prime divisor of `v` congruent to `1` mod `6`, and `t : ℤ` satisfy
`4 * v ^ 23 = u ^ 46 + 3 * t ^ 2`. -/
def H1 : Prop :=
  ∀ u v : ℕ, ∀ t : ℤ, 0 < u → 1 < v → u.Coprime v → ¬ 3 ∣ u →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) →
    4 * (v : ℤ) ^ 23 ≠ (u : ℤ) ^ 46 + 3 * t ^ 2

/-- Ramified `(3, 3, 23)` descent (`3 ∣ X + Y`): no positive coprime `u, v` with `1 < v`,
`¬ 3 ∣ v`, every prime divisor of `v` congruent to `1` mod `6`, and `t : ℤ` satisfy
`4 * v ^ 23 = 3 ^ 43 * u ^ 46 + t ^ 2`. -/
def H2 : Prop :=
  ∀ u v : ℕ, ∀ t : ℤ, 0 < u → 1 < v → u.Coprime v → ¬ 3 ∣ v →
    (∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1) →
    4 * (v : ℤ) ^ 23 ≠ 3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2

/-- Unramified `(23, 23, 3)` branch (`¬ 23 ∣ X + Y`): primitive normalized equation with
complete cubic factorization `X + Y = u ^ 3`, `X ^ 23 + Y ^ 23 = u ^ 3 * v ^ 3`, `Z = u * v`,
`1 < v`, and `46 ∣ q - 1` for every prime `q ∣ v`. -/
def H3 : Prop :=
  ∀ X Y Z : ℤ, X ≠ 0 → Y ≠ 0 → 0 < X + Y → 0 < Z → IsCoprime X Y → ¬ (23 : ℤ) ∣ X + Y →
    (∃ u v : ℕ, 0 < u ∧ 1 < v ∧ u.Coprime v ∧ X + Y = (u : ℤ) ^ 3 ∧
      X ^ 23 + Y ^ 23 = (u : ℤ) ^ 3 * (v : ℤ) ^ 3 ∧ Z = (u : ℤ) * v ∧
      ∀ q : ℕ, q.Prime → q ∣ v → 46 ∣ q - 1) →
    X ^ 23 + Y ^ 23 ≠ Z ^ 3

/-- Ramified `(23, 23, 3)` branch (`23 ^ 2 ∣ X + Y`): primitive normalized equation with
complete 23-adic cubic factorization `X + Y = 23 ^ 2 * u ^ 3`,
`X ^ 23 + Y ^ 23 = 23 ^ 3 * u ^ 3 * v ^ 3`, `Z = 23 * u * v`, `1 < v`, `¬ 23 ∣ v`,
and `46 ∣ q - 1` for every prime `q ∣ v`. -/
def H4 : Prop :=
  ∀ X Y Z : ℤ, X ≠ 0 → Y ≠ 0 → 0 < X + Y → 0 < Z → IsCoprime X Y → (23 : ℤ) ^ 2 ∣ X + Y →
    (∃ u v : ℕ, 0 < u ∧ 1 < v ∧ u.Coprime v ∧ ¬ 23 ∣ v ∧ X + Y = 23 ^ 2 * (u : ℤ) ^ 3 ∧
      X ^ 23 + Y ^ 23 = 23 ^ 3 * (u : ℤ) ^ 3 * (v : ℤ) ^ 3 ∧ Z = 23 * (u : ℤ) * v ∧
      ∀ q : ℕ, q.Prime → q ∣ v → 46 ∣ q - 1) →
    X ^ 23 + Y ^ 23 ≠ Z ^ 3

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

private theorem coprime_mul_eq_pow {u v w n : ℕ} (hn : n ≠ 0)
    (hcop : u.Coprime v) (hmul : u * v = w ^ n) :
    ∃ r s : ℕ, u = r ^ n ∧ v = s ^ n ∧ w = r * s ∧ r.Coprime s := by
  obtain ⟨r, hr⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨s, hs⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm v u).trans hmul)
  refine ⟨r, s, hr, hs, ?_, ?_⟩
  · apply (Nat.pow_left_inj hn).mp
    rw [mul_pow, ← hr, ← hs, hmul]
  · rw [hr, hs] at hcop
    exact (hcop.coprime_dvd_left (dvd_pow_self r hn)).coprime_dvd_right (dvd_pow_self s hn)

private theorem int_coprime_not_dvd_both {X Y : ℤ} {q : ℕ}
    (hcop : IsCoprime X Y) (hq : q.Prime) (hX : (q : ℤ) ∣ X) (hY : (q : ℤ) ∣ Y) : False := by
  obtain ⟨a, b, hab⟩ := hcop
  have hq1 : (q : ℤ) ∣ 1 := by
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right hX a) (dvd_mul_of_dvd_right hY b)
  have hq1n : q ∣ 1 := by exact_mod_cast hq1
  exact hq.ne_one (Nat.eq_one_of_dvd_one hq1n)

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

private theorem pos_pow_ne_two {Z : ℤ} {n : ℕ} (hZ : 0 < Z) (hn : 3 ≤ n) : Z ^ n ≠ 2 := by
  intro h
  have hnat : Z.natAbs ^ n = 2 := by
    have h1 : ((Z.natAbs ^ n : ℕ) : ℤ) = 2 := by
      push_cast
      rw [abs_of_pos hZ]
      exact h
    exact_mod_cast h1
  by_cases h1 : Z.natAbs = 1
  · rw [h1, one_pow] at hnat
    omega
  · have h2 : 2 ≤ Z.natAbs := by omega
    have h8 : 2 ^ 3 ≤ Z.natAbs ^ n :=
      le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn) (Nat.pow_le_pow_left h2 n)
    norm_num at h8
    omega

private theorem zmod2_phi3 (a b : ZMod 2) (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  revert a b h
  decide

private theorem zmod2_23 : (23 : ZMod 2) = 1 := by decide

private theorem zmod2_pow23 (a b : ZMod 2) (h : a ^ 23 + b ^ 23 = 0) : a + b = 0 := by
  revert a b h
  decide

private theorem phi3_prime_mod_six {X Y : ℤ} {q : ℕ}
    (hcop : IsCoprime X Y) (hq : q.Prime) (hq3 : q ≠ 3)
    (hdvd : (q : ℤ) ∣ X ^ 2 - X * Y + Y ^ 2) : q % 6 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hQ0 : (X : ZMod q) ^ 2 - (X : ZMod q) * (Y : ZMod q) + (Y : ZMod q) ^ 2 = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (X ^ 2 - X * Y + Y ^ 2) q).mpr hdvd
    push_cast at h
    exact h
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨hX0, hY0⟩ := zmod2_phi3 (X : ZMod 2) (Y : ZMod 2) hQ0
    exact int_coprime_not_dvd_both hcop (by decide : Nat.Prime 2)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd X 2).mp hX0)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd Y 2).mp hY0)
  have hY_ne : (Y : ZMod q) ≠ 0 := by
    intro hY0
    rw [hY0] at hQ0
    have hX2 : (X : ZMod q) ^ 2 = 0 := by linear_combination hQ0
    have hX0 : (X : ZMod q) = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn hX2
    exact int_coprime_not_dvd_both hcop hq
      ((ZMod.intCast_zmod_eq_zero_iff_dvd X q).mp hX0)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd Y q).mp hY0)
  have hne : (X : ZMod q) ≠ -(Y : ZMod q) := by
    intro hXY
    rw [hXY] at hQ0
    have h3Y2 : (3 : ZMod q) * (Y : ZMod q) ^ 2 = 0 := by linear_combination hQ0
    have h3z : (3 : ZMod q) = 0 :=
      (mul_eq_zero.mp h3Y2).resolve_right (pow_ne_zero 2 hY_ne)
    have hq_dvd3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq_dvd3 with h1 | h3
    · exact hq.ne_one h1
    · exact hq3 h3
  have hcube : (X : ZMod q) ^ 3 = (-(Y : ZMod q)) ^ 3 := by
    linear_combination ((X : ZMod q) + (Y : ZMod q)) * hQ0
  have h3dvd : 3 ∣ q - 1 :=
    (equal_or_split (by decide : Nat.Prime 3) (neg_ne_zero.mpr hY_ne) hcube).resolve_left hne
  have hodd : Odd q := hq.odd_of_ne_two hq_ne2
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := h3dvd
  omega

private theorem descent_3_3_23 (h1 : H1) (h2 : H2) {X Y Z : ℤ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : 0 < Z) (hcop : IsCoprime X Y)
    (heq : X ^ 3 + Y ^ 3 = Z ^ 23) : False := by
  let s : ℤ := X + Y
  let t : ℤ := X - Y
  let Q : ℤ := X ^ 2 - X * Y + Y ^ 2
  have hprod : s * Q = Z ^ 23 := by
    have hid : s * Q = X ^ 3 + Y ^ 3 := by dsimp [s, Q]; ring
    rw [hid, heq]
  have h4Q : 4 * Q = s ^ 2 + 3 * t ^ 2 := by dsimp [s, t, Q]; ring
  have hQ_alt : Q = s ^ 2 - 3 * X * Y := by dsimp [s, Q]; ring
  have hQ_pos : 0 < Q := by
    by_contra hle
    have h1 : s ^ 2 + 3 * t ^ 2 ≤ 0 := by linarith
    have hs0 : s ^ 2 = 0 := by nlinarith [sq_nonneg t]
    have ht0 : t ^ 2 = 0 := by nlinarith [sq_nonneg s]
    have hs_eq : s = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hs0
    have ht_eq : t = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp ht0
    have : X = 0 := by dsimp [s, t] at hs_eq ht_eq; linarith
    exact hX this
  have hZ23_pos : 0 < Z ^ 23 := pow_pos hZ 23
  have hs_pos : 0 < s := by
    by_contra hle
    have : s * Q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  have hsc : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg (by linarith)
  have hQc : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg (by linarith)
  have hZc : (Z.natAbs : ℤ) = Z := Int.natAbs_of_nonneg (by linarith)
  have hs_nat_pos : 0 < s.natAbs := by
    have : (0 : ℤ) < (s.natAbs : ℤ) := by linarith
    exact_mod_cast this
  have hQ_nat_pos : 0 < Q.natAbs := by
    have : (0 : ℤ) < (Q.natAbs : ℤ) := by linarith
    exact_mod_cast this
  have hmulN : s.natAbs * Q.natAbs = Z.natAbs ^ 23 := by
    have hcast : (s.natAbs : ℤ) * (Q.natAbs : ℤ) = (Z.natAbs : ℤ) ^ 23 := by
      rw [hsc, hQc, hZc]
      exact hprod
    exact_mod_cast hcast
  have hcommon_three : ∀ q : ℕ, q.Prime → q ∣ s.natAbs → q ∣ Q.natAbs → q = 3 := by
    intro q hq hqs hqQ
    have hqsZ : (q : ℤ) ∣ s := by
      have : (q : ℤ) ∣ (s.natAbs : ℤ) := by exact_mod_cast hqs
      rwa [hsc] at this
    have hqQZ : (q : ℤ) ∣ Q := by
      have : (q : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast hqQ
      rwa [hQc] at this
    have : Fact q.Prime := ⟨hq⟩
    have hs0 : (s : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s q).mpr hqsZ
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q q).mpr hqQZ
    have h3XY : (3 : ZMod q) * (X : ZMod q) * (Y : ZMod q) = 0 := by
      have h := congrArg (fun a : ℤ => (a : ZMod q)) hQ_alt
      push_cast at h
      rw [hQ0, hs0] at h
      linear_combination h
    have hX_ne : (X : ZMod q) ≠ 0 := by
      intro hX0
      have hqX : (q : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X q).mp hX0
      have hqY : (q : ℤ) ∣ Y := by
        have hYeq : Y = s - X := by dsimp [s]; ring
        rw [hYeq]
        exact dvd_sub hqsZ hqX
      exact int_coprime_not_dvd_both hcop hq hqX hqY
    have hY_ne : (Y : ZMod q) ≠ 0 := by
      intro hY0
      have hqY : (q : ℤ) ∣ Y := (ZMod.intCast_zmod_eq_zero_iff_dvd Y q).mp hY0
      have hqX : (q : ℤ) ∣ X := by
        have hXeq : X = s - Y := by dsimp [s]; ring
        rw [hXeq]
        exact dvd_sub hqsZ hqY
      exact int_coprime_not_dvd_both hcop hq hqX hqY
    have h3z : (3 : ZMod q) = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h3XY).resolve_right hY_ne)).resolve_right hX_ne
    have hq3 : q ∣ 3 := (ZMod.natCast_eq_zero_iff 3 q).mp h3z
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hq3 with h1' | h3'
    · exact absurd h1' hq.ne_one
    · exact h3'
  by_cases h3s : 3 ∣ s.natAbs
  · -- Ramified case: 3 ∣ s
    have h3sZ : (3 : ℤ) ∣ s := by
      have : (3 : ℤ) ∣ (s.natAbs : ℤ) := by exact_mod_cast h3s
      rwa [hsc] at this
    have h3QZ : (3 : ℤ) ∣ Q := by
      rw [hQ_alt]
      exact dvd_sub (dvd_pow h3sZ (by decide : 2 ≠ 0))
        ⟨X * Y, by ring⟩
    have h3Q : 3 ∣ Q.natAbs := by
      rw [← hQc] at h3QZ
      exact_mod_cast h3QZ
    have hnot9Q : ¬ 9 ∣ Q.natAbs := by
      intro h9Q
      have h9QZ : (9 : ℤ) ∣ Q := by
        have : (9 : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast h9Q
        rwa [hQc] at this
      obtain ⟨s0, hs0⟩ := h3sZ
      have h9s2 : (9 : ℤ) ∣ s ^ 2 := ⟨s0 ^ 2, by rw [hs0]; ring⟩
      have h9_3XY : (9 : ℤ) ∣ 3 * (X * Y) := by
        have h1 : 3 * (X * Y) = s ^ 2 - Q := by rw [hQ_alt]; ring
        rw [h1]
        exact dvd_sub h9s2 h9QZ
      obtain ⟨k, hk⟩ := h9_3XY
      have h3XY : (3 : ℤ) ∣ X * Y := ⟨k, by linarith⟩
      have : Fact (Nat.Prime 3) := ⟨by decide⟩
      have hXY0 : (X : ZMod 3) * (Y : ZMod 3) = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (X * Y) 3).mpr h3XY
        push_cast at h
        exact h
      rcases mul_eq_zero.mp hXY0 with hX0 | hY0
      · have h3X : (3 : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X 3).mp hX0
        have h3Y : (3 : ℤ) ∣ Y := by
          have : Y = s - X := by dsimp [s]; ring
          rw [this]
          exact dvd_sub ⟨s0, hs0⟩ h3X
        exact int_coprime_not_dvd_both hcop (by decide : Nat.Prime 3) h3X h3Y
      · have h3Y : (3 : ℤ) ∣ Y := (ZMod.intCast_zmod_eq_zero_iff_dvd Y 3).mp hY0
        have h3X : (3 : ℤ) ∣ X := by
          have : X = s - Y := by dsimp [s]; ring
          rw [this]
          exact dvd_sub ⟨s0, hs0⟩ h3Y
        exact int_coprime_not_dvd_both hcop (by decide : Nat.Prime 3) h3X h3Y
    obtain ⟨Q1, hQ1⟩ := h3Q
    have hnot3Q1 : ¬ 3 ∣ Q1 := by
      intro h3Q1
      obtain ⟨k, hk⟩ := h3Q1
      exact hnot9Q ⟨k, by rw [hQ1, hk]; ring⟩
    have h3Z : 3 ∣ Z.natAbs := by
      have h3Z23 : 3 ∣ Z.natAbs ^ 23 := by
        rw [← hmulN]
        exact dvd_mul_of_dvd_left h3s Q.natAbs
      exact (by decide : Nat.Prime 3).dvd_of_dvd_pow h3Z23
    obtain ⟨Z1, hZ1⟩ := h3Z
    have hsQ1_eq : s.natAbs * Q1 = 3 ^ 22 * Z1 ^ 23 := by
      have h3eq : 3 * (s.natAbs * Q1) = 3 * (3 ^ 22 * Z1 ^ 23) := by
        calc
          3 * (s.natAbs * Q1) = s.natAbs * (3 * Q1) := by ring
          _ = s.natAbs * Q.natAbs := by rw [← hQ1]
          _ = Z.natAbs ^ 23 := hmulN
          _ = (3 * Z1) ^ 23 := by rw [hZ1]
          _ = 3 * (3 ^ 22 * Z1 ^ 23) := by ring
      omega
    have h322_s : 3 ^ 22 ∣ s.natAbs :=
      prime_pow_dvd_of_not_dvd (by decide : Nat.Prime 3) hnot3Q1 22 ⟨Z1 ^ 23, hsQ1_eq⟩
    obtain ⟨s1, hs1⟩ := h322_s
    have hs1Q1_eq : s1 * Q1 = Z1 ^ 23 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 3 ^ 22)
      calc
        3 ^ 22 * (s1 * Q1) = 3 ^ 22 * s1 * Q1 := by ring
        _ = s.natAbs * Q1 := by rw [← hs1]
        _ = 3 ^ 22 * Z1 ^ 23 := hsQ1_eq
    have hs1Q1_cop : s1.Coprime Q1 := by
      by_contra hnot
      obtain ⟨q, hq, hqs1, hqQ1⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqs : q ∣ s.natAbs := dvd_trans hqs1 ⟨3 ^ 22, by rw [hs1]; ring⟩
      have hqQ : q ∣ Q.natAbs := dvd_trans hqQ1 ⟨3, by rw [hQ1]; ring⟩
      have hq3 : q = 3 := hcommon_three q hq hqs hqQ
      exact hnot3Q1 (hq3 ▸ hqQ1)
    obtain ⟨u, v, hu, hv, _, huv_cop⟩ := coprime_mul_eq_pow (by decide : 23 ≠ 0) hs1Q1_cop hs1Q1_eq
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0] at hu
      simp at hu
      rw [hu] at hs1
      simp at hs1
      omega
    have hnot3v : ¬ 3 ∣ v := by
      intro h3v
      exact hnot3Q1 (hv ▸ dvd_trans h3v (dvd_pow_self v (by decide : 23 ≠ 0)))
    have hv_primes : ∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1 := by
      intro q hq hqv
      have hq3 : q ≠ 3 := fun h => hnot3v (h ▸ hqv)
      have hqQ : q ∣ Q.natAbs := by
        rw [hQ1, hv]
        exact dvd_mul_of_dvd_right (dvd_trans hqv (dvd_pow_self v (by decide : 23 ≠ 0))) 3
      have hqQZ : (q : ℤ) ∣ X ^ 2 - X * Y + Y ^ 2 := by
        have h1 : (q : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast hqQ
        rwa [hQc] at h1
      exact phi3_prime_mod_six hcop hq hq3 hqQZ
    have hs_eq : s = 3 ^ 22 * (u : ℤ) ^ 23 := by
      rw [← hsc, hs1, hu]
      push_cast
      ring
    have hQ_eq : Q = 3 * (v : ℤ) ^ 23 := by
      rw [← hQc, hQ1, hv]
      push_cast
      ring
    have hram_eq : 4 * (v : ℤ) ^ 23 = 3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2 := by
      have h3mul : 3 * (4 * (v : ℤ) ^ 23) = 3 * (3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2) := by
        calc
          3 * (4 * (v : ℤ) ^ 23) = 4 * Q := by rw [hQ_eq]; ring
          _ = s ^ 2 + 3 * t ^ 2 := h4Q
          _ = (3 ^ 22 * (u : ℤ) ^ 23) ^ 2 + 3 * t ^ 2 := by rw [hs_eq]
          _ = 3 * (3 ^ 43 * (u : ℤ) ^ 46 + t ^ 2) := by ring
      linarith
    have hv_gt1 : 1 < v := by
      by_contra hv1
      have hle : (v : ℤ) ^ 23 ≤ 1 := by
        have hv01 : v = 0 ∨ v = 1 := by omega
        rcases hv01 with rfl | rfl <;> norm_num
      have hu1 : (1 : ℤ) ≤ (u : ℤ) ^ 46 := by
        have : 1 ≤ u ^ 46 := pow_pos hu_pos 46
        exact_mod_cast this
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have hbig : (3 : ℤ) ^ 43 ≤ 3 ^ 43 * (u : ℤ) ^ 46 := by nlinarith
      norm_num at hbig
      linarith
    exact h2 u v t hu_pos hv_gt1 huv_cop hnot3v hv_primes hram_eq
  · -- Unramified case: ¬ 3 ∣ s
    have hsQ_cop : s.natAbs.Coprime Q.natAbs := by
      by_contra hnot
      obtain ⟨q, hq, hqs, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hq3 : q = 3 := hcommon_three q hq hqs hqQ
      exact h3s (hq3 ▸ hqs)
    obtain ⟨u, v, hu, hv, _, huv_cop⟩ := coprime_mul_eq_pow (by decide : 23 ≠ 0) hsQ_cop hmulN
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0] at hu
      simp at hu
      omega
    have hnot3u : ¬ 3 ∣ u := by
      intro h3u
      exact h3s (hu ▸ dvd_trans h3u (dvd_pow_self u (by decide : 23 ≠ 0)))
    have hnot3Q : ¬ 3 ∣ Q.natAbs := by
      intro h3Q
      have h3QZ : (3 : ℤ) ∣ Q := by
        have : (3 : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast h3Q
        rwa [hQc] at this
      have h3s2Z : (3 : ℤ) ∣ s ^ 2 := by
        have : s ^ 2 = Q + 3 * (X * Y) := by rw [hQ_alt]; ring
        rw [this]
        exact dvd_add h3QZ ⟨X * Y, by ring⟩
      have h3s2 : 3 ∣ s.natAbs ^ 2 := by
        have : (3 : ℤ) ∣ ((s.natAbs ^ 2 : ℕ) : ℤ) := by
          push_cast
          rw [abs_of_pos hs_pos]
          exact h3s2Z
        exact_mod_cast this
      exact h3s ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3s2)
    have hv_primes : ∀ q : ℕ, q.Prime → q ∣ v → q % 6 = 1 := by
      intro q hq hqv
      have hqQ : q ∣ Q.natAbs := hv ▸ dvd_trans hqv (dvd_pow_self v (by decide : 23 ≠ 0))
      have hq3 : q ≠ 3 := fun h => hnot3Q (h ▸ hqQ)
      have hqQZ : (q : ℤ) ∣ X ^ 2 - X * Y + Y ^ 2 := by
        have h1 : (q : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast hqQ
        rwa [hQc] at h1
      exact phi3_prime_mod_six hcop hq hq3 hqQZ
    have hs_eq : s = (u : ℤ) ^ 23 := by
      rw [← hsc, hu]
      push_cast
      rfl
    have hQ_eq : Q = (v : ℤ) ^ 23 := by
      rw [← hQc, hv]
      push_cast
      rfl
    have hunram_eq : 4 * (v : ℤ) ^ 23 = (u : ℤ) ^ 46 + 3 * t ^ 2 := by
      calc
        4 * (v : ℤ) ^ 23 = 4 * Q := by rw [hQ_eq]
        _ = s ^ 2 + 3 * t ^ 2 := h4Q
        _ = ((u : ℤ) ^ 23) ^ 2 + 3 * t ^ 2 := by rw [hs_eq]
        _ = (u : ℤ) ^ 46 + 3 * t ^ 2 := by ring
    have hv_gt1 : 1 < v := by
      by_contra hv1
      have hv_pos : 0 < v := by
        by_contra h0
        have hv0 : v = 0 := by omega
        rw [hv0] at hv
        simp at hv
        omega
      have hv_eq1 : v = 1 := by omega
      rw [hv_eq1] at hunram_eq
      norm_num at hunram_eq
      have hu46_pos : (1 : ℤ) ≤ (u : ℤ) ^ 46 := by
        have : 1 ≤ u ^ 46 := pow_pos hu_pos 46
        exact_mod_cast this
      by_cases ht0 : t = 0
      · rw [ht0] at hunram_eq
        norm_num at hunram_eq
        have hu2 : 2 ≤ u := by
          by_contra hle
          have hu1 : u = 1 := by omega
          rw [hu1] at hunram_eq
          norm_num at hunram_eq
        have hbig : 2 ^ 46 ≤ u ^ 46 := Nat.pow_le_pow_left hu2 46
        have hbigZ : (2 : ℤ) ^ 46 ≤ (u : ℤ) ^ 46 := by exact_mod_cast hbig
        norm_num at hbigZ
        linarith
      · have ht2_ge1 : 1 ≤ t ^ 2 := by
          have : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
          omega
        have hu46_eq1 : (u : ℤ) ^ 46 = 1 := by linarith
        have ht2_eq1 : t ^ 2 = 1 := by linarith
        have hu1 : u = 1 := by
          have : u ^ 46 = 1 := by exact_mod_cast hu46_eq1
          by_contra hne
          have hu2 : 2 ≤ u := by omega
          have hbig : 2 ^ 46 ≤ u ^ 46 := Nat.pow_le_pow_left hu2 46
          norm_num at hbig
          omega
        rw [hu1] at hs_eq
        norm_num at hs_eq
        have ht_pm : t = 1 ∨ t = -1 := by
          have hfac : (t - 1) * (t + 1) = 0 := by linear_combination ht2_eq1
          rcases mul_eq_zero.mp hfac with h1' | h1' <;> omega
        rcases ht_pm with ht1 | htm1
        · have : Y = 0 := by dsimp [s, t] at hs_eq ht1; linarith
          exact hY this
        · have : X = 0 := by dsimp [s, t] at hs_eq htm1; linarith
          exact hX this
    exact h1 u v t hu_pos hv_gt1 huv_cop hnot3u hv_primes hunram_eq

private theorem sub_pow_cubic (s X : ℤ) : ∀ n : ℕ,
    ∃ C R : ℤ, 2 * C = ((n + 2 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) ∧
      (s - X) ^ (n + 2) =
        (-X) ^ (n + 2) + ((n + 2 : ℕ) : ℤ) * s * (-X) ^ (n + 1) +
        C * s ^ 2 * (-X) ^ n + s ^ 3 * R := by
  intro n
  induction n with
  | zero =>
    exact ⟨1, 0, by norm_num, by ring⟩
  | succ n ih =>
    obtain ⟨C, R, hC, hpow⟩ := ih
    refine ⟨C + ((n + 2 : ℕ) : ℤ), C * (-X) ^ n + (s - X) * R, ?_, ?_⟩
    · push_cast
      push_cast at hC
      linear_combination hC
    · have h1 : (s - X) ^ (n + 1 + 2) = (s - X) ^ (n + 2) * (s - X) := by
        rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
      have h2 : (-X) ^ (n + 1 + 2) = (-X) ^ n * (-X) ^ 3 := by
        rw [show n + 1 + 2 = n + 3 by omega, pow_add]
      have h3 : (-X) ^ (n + 1 + 1) = (-X) ^ n * (-X) ^ 2 := by
        rw [show n + 1 + 1 = n + 2 by omega, pow_add]
      have h5 : (-X) ^ (n + 1) = (-X) ^ n * (-X) := pow_succ (-X) n
      simp only [h1, hpow, h2, h3, h5]
      push_cast
      ring

private theorem pow23_factor (X Y : ℤ) :
    ∃ R : ℤ, X ^ 23 + Y ^ 23 =
      (X + Y) * (23 * X ^ 22 - 253 * (X + Y) * X ^ 21 + (X + Y) ^ 2 * R) := by
  obtain ⟨C, R, hC, hpow⟩ := sub_pow_cubic (X + Y) X 21
  have hCval : C = 253 := by norm_num at hC; omega
  have hsub : X + Y - X = Y := by ring
  rw [hsub, hCval] at hpow
  refine ⟨R, ?_⟩
  have h23 : (-X) ^ 23 = -(X ^ 23) := by ring
  have h22 : (-X) ^ 22 = X ^ 22 := by ring
  have h21 : (-X) ^ 21 = -(X ^ 21) := by ring
  change Y ^ 23 = (-X) ^ 23 + ((21 + 2 : ℕ) : ℤ) * (X + Y) * (-X) ^ 22 +
    253 * (X + Y) ^ 2 * (-X) ^ 21 + (X + Y) ^ 3 * R at hpow
  rw [h23, h22, h21] at hpow
  push_cast at hpow
  linear_combination hpow

private theorem nat_pow_add_le_add_pow (a b : ℕ) :
    ∀ n : ℕ, 1 ≤ n → a ^ n + b ^ n ≤ (a + b) ^ n := by
  intro n
  induction n with
  | zero =>
    intro h
    omega
  | succ n ih =>
    intro _
    cases n with
    | zero =>
      simp
    | succ m =>
      have ha : a ^ (m + 1) ≤ (a + b) ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
      have hb : b ^ (m + 1) ≤ (a + b) ^ (m + 1) := Nat.pow_le_pow_left (by omega) (m + 1)
      have h1 : a ^ (m + 1) * a ≤ (a + b) ^ (m + 1) * a := Nat.mul_le_mul_right a ha
      have h2 : b ^ (m + 1) * b ≤ (a + b) ^ (m + 1) * b := Nat.mul_le_mul_right b hb
      calc
        a ^ (m + 1 + 1) + b ^ (m + 1 + 1) = a ^ (m + 1) * a + b ^ (m + 1) * b := by
          rw [pow_succ a (m + 1), pow_succ b (m + 1)]
        _ ≤ (a + b) ^ (m + 1) * a + (a + b) ^ (m + 1) * b := Nat.add_le_add h1 h2
        _ = (a + b) ^ (m + 1 + 1) := by rw [pow_succ (a + b) (m + 1), mul_add]

private theorem nat_succ_pow_ge (b : ℕ) :
    ∀ n : ℕ, b ^ (n + 2) + (n + 2) * b ^ (n + 1) + 1 ≤ (b + 1) ^ (n + 2) := by
  intro n
  induction n with
  | zero =>
    simp only [zero_add, pow_one]
    have h : (b + 1) ^ 2 = b ^ 2 + 2 * b + 1 := by ring
    omega
  | succ n ih =>
    have hmul := Nat.mul_le_mul_right (b + 1) ih
    have hexp :
        (b ^ (n + 2) + (n + 2) * b ^ (n + 1) + 1) * (b + 1) =
          b ^ (n + 1 + 2) + (n + 1 + 2) * b ^ (n + 1 + 1) + 1 +
            ((n + 2) * b ^ (n + 1) + b) := by
      have h1 : b ^ (n + 1 + 2) = b ^ (n + 2) * b := by
        rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
      have h2 : b ^ (n + 1 + 1) = b ^ (n + 1) * b := by
        rw [show n + 1 + 1 = (n + 1) + 1 by omega, pow_succ]
      simp only [h1, h2]
      ring
    have hlhs : (b + 1) ^ (n + 1 + 2) = (b + 1) ^ (n + 2) * (b + 1) := by
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]
    rw [hlhs]
    omega

private theorem pow23_gt_mul23_pos_neg {X Y : ℤ}
    (hX : 0 < X) (hY : Y < 0) (hs : 0 < X + Y) : 23 * (X + Y) < X ^ 23 + Y ^ 23 := by
  let a : ℕ := X.natAbs
  let b : ℕ := Y.natAbs
  have ha : (a : ℤ) = X := Int.natAbs_of_nonneg (by omega)
  have hb : (b : ℤ) = -Y := by
    have : ((-Y).natAbs : ℤ) = -Y := Int.natAbs_of_nonneg (by omega)
    simpa [b] using this
  have hYeq : Y = -(b : ℤ) := by linarith
  have hb_pos : 0 < b := by omega
  have hba : b < a := by omega
  let d : ℕ := a - b
  have hd_pos : 0 < d := by omega
  have ha_eq : a = b + d := by omega
  have hdiff : b ^ 23 + 23 * d < a ^ 23 := by
    by_cases hd2 : 2 ≤ d
    · have h1 : b ^ 23 + d ^ 23 ≤ (b + d) ^ 23 := nat_pow_add_le_add_pow b d 23 (by decide)
      have h2 : 2 ^ 22 ≤ d ^ 22 := Nat.pow_le_pow_left hd2 22
      have h23 : 23 < d ^ 22 := by norm_num at h2; omega
      have h3 : 23 * d < d * d ^ 22 := by
        rw [mul_comm 23 d]
        exact Nat.mul_lt_mul_of_pos_left h23 hd_pos
      have h4 : d ^ 23 = d * d ^ 22 := by ring
      rw [ha_eq]
      omega
    · have hd1 : d = 1 := by omega
      have ha1 : a = b + 1 := by omega
      have hge := nat_succ_pow_ge b 21
      change b ^ 23 + 23 * b ^ 22 + 1 ≤ (b + 1) ^ 23 at hge
      have hb22 : 1 ≤ b ^ 22 := pow_pos hb_pos 22
      rw [ha1, hd1]
      omega
  have hdiffZ : (b : ℤ) ^ 23 + 23 * (d : ℤ) < (a : ℤ) ^ 23 := by exact_mod_cast hdiff
  have haZ : (a : ℤ) = (b : ℤ) + (d : ℤ) := by exact_mod_cast ha_eq
  have hdZ : (d : ℤ) = X + Y := by linarith
  have hY23 : Y ^ 23 = -((b : ℤ) ^ 23) := by rw [hYeq]; ring
  rw [← hdZ, ← ha, hY23]
  linarith

private theorem pow23_gt_mul23 {X Y : ℤ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hs : 0 < X + Y) (hnot11 : ¬ (X = 1 ∧ Y = 1)) :
    23 * (X + Y) < X ^ 23 + Y ^ 23 := by
  by_cases hXp : 0 < X
  · by_cases hYp : 0 < Y
    · have hM2 : 2 ≤ max X Y := by
        by_contra hle
        have hX1 : X = 1 := by
          have := le_max_left X Y
          omega
        have hY1 : Y = 1 := by
          have := le_max_right X Y
          omega
        exact hnot11 ⟨hX1, hY1⟩
      let M : ℤ := max X Y
      let m : ℕ := M.natAbs
      have hm : (m : ℤ) = M := Int.natAbs_of_nonneg (by omega)
      have hm2 : 2 ≤ m := by omega
      have h22 : 2 ^ 22 ≤ m ^ 22 := Nat.pow_le_pow_left hm2 22
      have h46 : 46 < m ^ 22 := by norm_num at h22; omega
      have hmul : 46 * m < m * m ^ 22 := by
        rw [mul_comm 46 m]
        exact Nat.mul_lt_mul_of_pos_left h46 (by omega)
      have hm23 : m ^ 23 = m * m ^ 22 := by ring
      have hM_bound : 46 * M < M ^ 23 := by
        have h1 : 46 * m < m ^ 23 := by omega
        have h2 : (46 : ℤ) * (m : ℤ) < (m : ℤ) ^ 23 := by exact_mod_cast h1
        rwa [hm] at h2
      have hsum_le : X + Y ≤ 2 * M := by
        have h1 : X ≤ M := le_max_left X Y
        have h2 : Y ≤ M := le_max_right X Y
        omega
      have hX23 : 0 < X ^ 23 := pow_pos hXp 23
      have hY23 : 0 < Y ^ 23 := pow_pos hYp 23
      by_cases hXY : X ≤ Y
      · have hMY : M = Y := max_eq_right hXY
        rw [hMY] at hM_bound hsum_le
        linarith
      · have hMX : M = X := max_eq_left (by omega)
        rw [hMX] at hM_bound hsum_le
        linarith
    · exact pow23_gt_mul23_pos_neg hXp (by omega) hs
  · have hYp : 0 < Y := by omega
    have h := pow23_gt_mul23_pos_neg hYp (by omega : X < 0) (by omega : 0 < Y + X)
    linarith

private theorem phi23_prime_mod_46 {X Y Q R : ℤ} {q : ℕ}
    (hcop : IsCoprime X Y) (hq : q.Prime) (hq23 : q ≠ 23)
    (hprod : X ^ 23 + Y ^ 23 = (X + Y) * Q)
    (hQdef : Q = 23 * X ^ 22 - 253 * (X + Y) * X ^ 21 + (X + Y) ^ 2 * R)
    (hdvd : (q : ℤ) ∣ Q) : 46 ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hQ0 : (Q : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q q).mpr hdvd
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have hQ0' : (Q : ZMod 2) = 0 := hQ0
    by_cases hs2 : ((X + Y : ℤ) : ZMod 2) = 0
    · have hcast := congrArg (fun a : ℤ => (a : ZMod 2)) hQdef
      push_cast at hcast
      push_cast at hs2
      rw [hQ0', hs2] at hcast
      have hX22 : (X : ZMod 2) ^ 22 = 0 := by
        rw [zmod2_23] at hcast
        linear_combination -hcast
      have hX0 : (X : ZMod 2) = 0 := by
        by_contra hn
        exact pow_ne_zero 22 hn hX22
      have hY0 : (Y : ZMod 2) = 0 := by linear_combination hs2 - hX0
      exact int_coprime_not_dvd_both hcop (by decide : Nat.Prime 2)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd X 2).mp hX0)
        ((ZMod.intCast_zmod_eq_zero_iff_dvd Y 2).mp hY0)
    · have hcast := congrArg (fun a : ℤ => (a : ZMod 2)) hprod
      push_cast at hcast
      rw [hQ0'] at hcast
      have hsum0 : (X : ZMod 2) ^ 23 + (Y : ZMod 2) ^ 23 = 0 := by linear_combination hcast
      have hXY0 : (X : ZMod 2) + (Y : ZMod 2) = 0 := zmod2_pow23 (X : ZMod 2) (Y : ZMod 2) hsum0
      apply hs2
      push_cast
      exact hXY0
  have hpowZ : (X : ZMod q) ^ 23 = (-(Y : ZMod q)) ^ 23 := by
    have hcast := congrArg (fun a : ℤ => (a : ZMod q)) hprod
    push_cast at hcast
    rw [hQ0] at hcast
    linear_combination hcast
  have hY_ne : (Y : ZMod q) ≠ 0 := by
    intro hY0
    rw [hY0] at hpowZ
    have hX23 : (X : ZMod q) ^ 23 = 0 := by linear_combination hpowZ
    have hX0 : (X : ZMod q) = 0 := by
      by_contra hn
      exact pow_ne_zero 23 hn hX23
    exact int_coprime_not_dvd_both hcop hq
      ((ZMod.intCast_zmod_eq_zero_iff_dvd X q).mp hX0)
      ((ZMod.intCast_zmod_eq_zero_iff_dvd Y q).mp hY0)
  have hne : (X : ZMod q) ≠ -(Y : ZMod q) := by
    intro hXY
    have hs0 : (X : ZMod q) + (Y : ZMod q) = 0 := by linear_combination hXY
    have hX_ne : (X : ZMod q) ≠ 0 := by
      rw [hXY]
      exact neg_ne_zero.mpr hY_ne
    have hcast := congrArg (fun a : ℤ => (a : ZMod q)) hQdef
    push_cast at hcast
    rw [hQ0, hs0] at hcast
    have h23X : (23 : ZMod q) * (X : ZMod q) ^ 22 = 0 := by linear_combination -hcast
    have h23z : (23 : ZMod q) = 0 :=
      (mul_eq_zero.mp h23X).resolve_right (pow_ne_zero 22 hX_ne)
    have hq_dvd23 : q ∣ 23 := (ZMod.natCast_eq_zero_iff 23 q).mp h23z
    rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp hq_dvd23 with h1' | h23'
    · exact hq.ne_one h1'
    · exact hq23 h23'
  have h23dvd : 23 ∣ q - 1 :=
    (equal_or_split (by decide : Nat.Prime 23) (neg_ne_zero.mpr hY_ne) hpowZ).resolve_left hne
  have hodd : Odd q := hq.odd_of_ne_two hq_ne2
  obtain ⟨k, hk⟩ := hodd
  obtain ⟨m, hm⟩ := h23dvd
  exact ⟨(q - 1) / 46, by omega⟩

private theorem descent_23_23_3 (h3 : H3) (h4 : H4) {X Y Z : ℤ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hZ : 0 < Z) (hcop : IsCoprime X Y)
    (heq : X ^ 23 + Y ^ 23 = Z ^ 3) : False := by
  have hZ3_pos : 0 < Z ^ 3 := pow_pos hZ 3
  have hs_pos : 0 < X + Y := by
    by_contra hle
    have hxy : X ≤ -Y := by omega
    have hpow : X ^ 23 ≤ (-Y) ^ 23 := (by decide : Odd 23).strictMono_pow.monotone hxy
    have hneg : (-Y) ^ 23 = -(Y ^ 23) := by ring
    linarith
  have hnot11 : ¬ (X = 1 ∧ Y = 1) := by
    rintro ⟨rfl, rfl⟩
    have h2 : Z ^ 3 = 2 := by linarith
    exact pos_pow_ne_two hZ (by decide : 3 ≤ 3) h2
  obtain ⟨R, hfac⟩ := pow23_factor X Y
  let s : ℤ := X + Y
  let Q : ℤ := 23 * X ^ 22 - 253 * s * X ^ 21 + s ^ 2 * R
  have hQdef : Q = 23 * X ^ 22 - 253 * (X + Y) * X ^ 21 + (X + Y) ^ 2 * R := rfl
  have hprod_XY : X ^ 23 + Y ^ 23 = s * Q := hfac
  have hprod : s * Q = Z ^ 3 := hprod_XY.symm.trans heq
  have hQ_gt23 : 23 < Q := by
    have hgt : 23 * s < X ^ 23 + Y ^ 23 := pow23_gt_mul23 hX hY hs_pos hnot11
    rw [hprod_XY] at hgt
    nlinarith
  have hQ_pos : 0 < Q := by omega
  have hsc : (s.natAbs : ℤ) = s := Int.natAbs_of_nonneg (by linarith)
  have hQc : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg (by linarith)
  have hZc : (Z.natAbs : ℤ) = Z := Int.natAbs_of_nonneg (by linarith)
  have hs_nat_pos : 0 < s.natAbs := by
    have : (0 : ℤ) < (s.natAbs : ℤ) := by linarith
    exact_mod_cast this
  have hQ_nat_gt23 : 23 < Q.natAbs := by
    have : (23 : ℤ) < (Q.natAbs : ℤ) := by linarith
    exact_mod_cast this
  have hmulN : s.natAbs * Q.natAbs = Z.natAbs ^ 3 := by
    have hcast : (s.natAbs : ℤ) * (Q.natAbs : ℤ) = (Z.natAbs : ℤ) ^ 3 := by
      rw [hsc, hQc, hZc]
      exact hprod
    exact_mod_cast hcast
  have hcommon_23 : ∀ q : ℕ, q.Prime → q ∣ s.natAbs → q ∣ Q.natAbs → q = 23 := by
    intro q hq hqs hqQ
    have hqsZ : (q : ℤ) ∣ s := by
      have : (q : ℤ) ∣ (s.natAbs : ℤ) := by exact_mod_cast hqs
      rwa [hsc] at this
    have hqQZ : (q : ℤ) ∣ Q := by
      have : (q : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast hqQ
      rwa [hQc] at this
    have : Fact q.Prime := ⟨hq⟩
    have hs0 : (s : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd s q).mpr hqsZ
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q q).mpr hqQZ
    have hX_ne : (X : ZMod q) ≠ 0 := by
      intro hX0
      have hqX : (q : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X q).mp hX0
      have hqY : (q : ℤ) ∣ Y := by
        have hYeq : Y = s - X := by dsimp [s]; ring
        rw [hYeq]
        exact dvd_sub hqsZ hqX
      exact int_coprime_not_dvd_both hcop hq hqX hqY
    have h23X : (23 : ZMod q) * (X : ZMod q) ^ 22 = 0 := by
      have hcast := congrArg (fun a : ℤ => (a : ZMod q)) hQdef
      push_cast at hcast
      have hXY0 : (X : ZMod q) + (Y : ZMod q) = 0 := by
        have : ((X + Y : ℤ) : ZMod q) = 0 := hs0
        push_cast at this
        exact this
      rw [hQ0, hXY0] at hcast
      linear_combination -hcast
    have h23z : (23 : ZMod q) = 0 :=
      (mul_eq_zero.mp h23X).resolve_right (pow_ne_zero 22 hX_ne)
    have hq23 : q ∣ 23 := (ZMod.natCast_eq_zero_iff 23 q).mp h23z
    rcases (Nat.dvd_prime (by decide : Nat.Prime 23)).mp hq23 with h1' | h23'
    · exact absurd h1' hq.ne_one
    · exact h23'
  by_cases h23s : 23 ∣ s.natAbs
  · -- Ramified case: 23 ∣ X + Y
    have h23sZ : (23 : ℤ) ∣ s := by
      have : (23 : ℤ) ∣ (s.natAbs : ℤ) := by exact_mod_cast h23s
      rwa [hsc] at this
    obtain ⟨s0, hs0⟩ := h23sZ
    have hQ_ram : Q = 23 * (X ^ 22 + 23 * (s0 ^ 2 * R - 11 * s0 * X ^ 21)) := by
      dsimp [Q]
      rw [hs0]
      ring
    have h23Q : 23 ∣ Q.natAbs := by
      have h1 : (23 : ℤ) ∣ Q := ⟨X ^ 22 + 23 * (s0 ^ 2 * R - 11 * s0 * X ^ 21), hQ_ram⟩
      rw [← hQc] at h1
      exact_mod_cast h1
    have hnot23sqQ : ¬ 23 ^ 2 ∣ Q.natAbs := by
      intro hsq
      have hsqZ : (23 : ℤ) ^ 2 ∣ Q := by
        have : ((23 ^ 2 : ℕ) : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast hsq
        push_cast at this
        rwa [abs_of_pos hQ_pos] at this
      obtain ⟨k, hk⟩ := hsqZ
      have h23X22 : (23 : ℤ) ∣ X ^ 22 := by
        refine ⟨k - (s0 ^ 2 * R - 11 * s0 * X ^ 21), ?_⟩
        have : 23 * (X ^ 22 + 23 * (s0 ^ 2 * R - 11 * s0 * X ^ 21)) = 23 * (23 * k) := by
          rw [← hQ_ram, hk]
          ring
        linarith
      have : Fact (Nat.Prime 23) := ⟨by decide⟩
      have hX22z : (X : ZMod 23) ^ 22 = 0 := by
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (X ^ 22) 23).mpr h23X22
        push_cast at h
        exact h
      have hX0 : (X : ZMod 23) = 0 := by
        by_contra hn
        exact pow_ne_zero 22 hn hX22z
      have h23X : (23 : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X 23).mp hX0
      have h23Y : (23 : ℤ) ∣ Y := by
        have hYeq : Y = s - X := by dsimp [s]; ring
        rw [hYeq]
        exact dvd_sub ⟨s0, hs0⟩ h23X
      exact int_coprime_not_dvd_both hcop (by decide : Nat.Prime 23) h23X h23Y
    obtain ⟨Q1, hQ1⟩ := h23Q
    have hnot23Q1 : ¬ 23 ∣ Q1 := by
      intro h23Q1
      obtain ⟨k, hk⟩ := h23Q1
      exact hnot23sqQ ⟨k, by rw [hQ1, hk]; ring⟩
    have h23Z : 23 ∣ Z.natAbs := by
      have h23Z3 : 23 ∣ Z.natAbs ^ 3 := by
        rw [← hmulN]
        exact dvd_mul_of_dvd_left h23s Q.natAbs
      exact (by decide : Nat.Prime 23).dvd_of_dvd_pow h23Z3
    obtain ⟨Z1, hZ1⟩ := h23Z
    have hsQ1_eq : s.natAbs * Q1 = 23 ^ 2 * Z1 ^ 3 := by
      have h23eq : 23 * (s.natAbs * Q1) = 23 * (23 ^ 2 * Z1 ^ 3) := by
        calc
          23 * (s.natAbs * Q1) = s.natAbs * (23 * Q1) := by ring
          _ = s.natAbs * Q.natAbs := by rw [← hQ1]
          _ = Z.natAbs ^ 3 := hmulN
          _ = (23 * Z1) ^ 3 := by rw [hZ1]
          _ = 23 * (23 ^ 2 * Z1 ^ 3) := by ring
      omega
    have h23sq_s : 23 ^ 2 ∣ s.natAbs :=
      prime_pow_dvd_of_not_dvd (by decide : Nat.Prime 23) hnot23Q1 2 ⟨Z1 ^ 3, hsQ1_eq⟩
    obtain ⟨s1, hs1⟩ := h23sq_s
    have hs1Q1_eq : s1 * Q1 = Z1 ^ 3 := by
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 23 ^ 2)
      calc
        23 ^ 2 * (s1 * Q1) = 23 ^ 2 * s1 * Q1 := by ring
        _ = s.natAbs * Q1 := by rw [← hs1]
        _ = 23 ^ 2 * Z1 ^ 3 := hsQ1_eq
    have hs1Q1_cop : s1.Coprime Q1 := by
      by_contra hnot
      obtain ⟨q, hq, hqs1, hqQ1⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqs : q ∣ s.natAbs := dvd_trans hqs1 ⟨23 ^ 2, by rw [hs1]; ring⟩
      have hqQ : q ∣ Q.natAbs := dvd_trans hqQ1 ⟨23, by rw [hQ1]; ring⟩
      have hq23 : q = 23 := hcommon_23 q hq hqs hqQ
      exact hnot23Q1 (hq23 ▸ hqQ1)
    obtain ⟨u, v, hu, hv, hZ1_eq, huv_cop⟩ :=
      coprime_mul_eq_pow (by decide : 3 ≠ 0) hs1Q1_cop hs1Q1_eq
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0] at hu
      simp at hu
      rw [hu] at hs1
      simp at hs1
      omega
    have hv_gt1 : 1 < v := by
      have hQ1_gt1 : 1 < Q1 := by omega
      by_contra hv1
      have hv01 : v = 0 ∨ v = 1 := by omega
      rcases hv01 with rfl | rfl <;> simp at hv <;> omega
    have hnot23v : ¬ 23 ∣ v := by
      intro h23v
      exact hnot23Q1 (hv ▸ dvd_trans h23v (dvd_pow_self v (by decide : 3 ≠ 0)))
    have hv_primes : ∀ q : ℕ, q.Prime → q ∣ v → 46 ∣ q - 1 := by
      intro q hq hqv
      have hq23 : q ≠ 23 := fun h => hnot23v (h ▸ hqv)
      have hqQ : q ∣ Q.natAbs := by
        rw [hQ1, hv]
        exact dvd_mul_of_dvd_right (dvd_trans hqv (dvd_pow_self v (by decide : 3 ≠ 0))) 23
      have hqQZ : (q : ℤ) ∣ Q := by
        have h1 : (q : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast hqQ
        rwa [hQc] at h1
      exact phi23_prime_mod_46 hcop hq hq23 hprod_XY hQdef hqQZ
    have hs_eq : X + Y = 23 ^ 2 * (u : ℤ) ^ 3 := by
      change s = 23 ^ 2 * (u : ℤ) ^ 3
      rw [← hsc, hs1, hu]
      push_cast
      ring
    have hQ_eq : Q = 23 * (v : ℤ) ^ 3 := by
      rw [← hQc, hQ1, hv]
      push_cast
      ring
    have hZ_eq : Z = 23 * (u : ℤ) * v := by
      rw [← hZc, hZ1, hZ1_eq]
      push_cast
      ring
    have hpow_eq : X ^ 23 + Y ^ 23 = 23 ^ 3 * (u : ℤ) ^ 3 * (v : ℤ) ^ 3 := by
      rw [hprod_XY]
      change (X + Y) * Q = 23 ^ 3 * (u : ℤ) ^ 3 * (v : ℤ) ^ 3
      rw [hs_eq, hQ_eq]
      ring
    have h23sq_dvd : (23 : ℤ) ^ 2 ∣ X + Y := ⟨(u : ℤ) ^ 3, hs_eq⟩
    exact h4 X Y Z hX hY hs_pos hZ hcop h23sq_dvd
      ⟨u, v, hu_pos, hv_gt1, huv_cop, hnot23v, hs_eq, hpow_eq, hZ_eq, hv_primes⟩ heq
  · -- Unramified case: ¬ 23 ∣ X + Y
    have hnot23sZ : ¬ (23 : ℤ) ∣ X + Y := by
      intro h23Z
      have h1 : (23 : ℤ) ∣ (s.natAbs : ℤ) := by rwa [hsc]
      exact h23s (by exact_mod_cast h1)
    have hsQ_cop : s.natAbs.Coprime Q.natAbs := by
      by_contra hnot
      obtain ⟨q, hq, hqs, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hq23 : q = 23 := hcommon_23 q hq hqs hqQ
      exact h23s (hq23 ▸ hqs)
    obtain ⟨u, v, hu, hv, hZ_nat, huv_cop⟩ :=
      coprime_mul_eq_pow (by decide : 3 ≠ 0) hsQ_cop hmulN
    have hu_pos : 0 < u := by
      by_contra h0
      have hu0 : u = 0 := by omega
      rw [hu0] at hu
      simp at hu
      omega
    have hv_gt1 : 1 < v := by
      by_contra hv1
      have hv01 : v = 0 ∨ v = 1 := by omega
      rcases hv01 with rfl | rfl <;> simp at hv <;> omega
    have hnot23Q : ¬ 23 ∣ Q.natAbs := by
      intro h23Q
      have h23QZ : (23 : ℤ) ∣ Q := by
        have : (23 : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast h23Q
        rwa [hQc] at this
      have : Fact (Nat.Prime 23) := ⟨by decide⟩
      have hQ0 : (Q : ZMod 23) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd Q 23).mpr h23QZ
      have hpow0 : (X : ZMod 23) ^ 23 + (Y : ZMod 23) ^ 23 = 0 := by
        have h := congrArg (fun a : ℤ => (a : ZMod 23)) hprod_XY
        push_cast at h
        rw [hQ0] at h
        linear_combination h
      have hX23 : (X : ZMod 23) ^ 23 = (X : ZMod 23) := ZMod.pow_card (X : ZMod 23)
      have hY23 : (Y : ZMod 23) ^ 23 = (Y : ZMod 23) := ZMod.pow_card (Y : ZMod 23)
      rw [hX23, hY23] at hpow0
      have hs0 : ((X + Y : ℤ) : ZMod 23) = 0 := by push_cast; exact hpow0
      exact hnot23sZ ((ZMod.intCast_zmod_eq_zero_iff_dvd (X + Y) 23).mp hs0)
    have hv_primes : ∀ q : ℕ, q.Prime → q ∣ v → 46 ∣ q - 1 := by
      intro q hq hqv
      have hqQ : q ∣ Q.natAbs := hv ▸ dvd_trans hqv (dvd_pow_self v (by decide : 3 ≠ 0))
      have hq23 : q ≠ 23 := fun h => hnot23Q (h ▸ hqQ)
      have hqQZ : (q : ℤ) ∣ Q := by
        have h1 : (q : ℤ) ∣ (Q.natAbs : ℤ) := by exact_mod_cast hqQ
        rwa [hQc] at h1
      exact phi23_prime_mod_46 hcop hq hq23 hprod_XY hQdef hqQZ
    have hs_eq : X + Y = (u : ℤ) ^ 3 := by
      change s = (u : ℤ) ^ 3
      rw [← hsc, hu]
      push_cast
      rfl
    have hQ_eq : Q = (v : ℤ) ^ 3 := by
      rw [← hQc, hv]
      push_cast
      rfl
    have hZ_eq : Z = (u : ℤ) * v := by
      rw [← hZc, hZ_nat]
      push_cast
      rfl
    have hpow_eq : X ^ 23 + Y ^ 23 = (u : ℤ) ^ 3 * (v : ℤ) ^ 3 := by
      rw [hprod_XY]
      change (X + Y) * Q = (u : ℤ) ^ 3 * (v : ℤ) ^ 3
      rw [hs_eq, hQ_eq]
    exact h3 X Y Z hX hY hs_pos hZ hcop hnot23sZ
      ⟨u, v, hu_pos, hv_gt1, huv_cop, hs_eq, hpow_eq, hZ_eq, hv_primes⟩ heq

end

theorem main : H1 → H2 → H3 → H4 → OMA.R_BealConjecture_beal_conjecture_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4 X Y Z hX hY hZ hcop
  constructor
  · intro heq
    by_cases hZp : 0 < Z
    · exact descent_3_3_23 h1 h2 hX hY hZp hcop heq
    · have hZneg : 0 < -Z := by omega
      have heq' : (-X) ^ 3 + (-Y) ^ 3 = (-Z) ^ 23 := by
        calc
          (-X) ^ 3 + (-Y) ^ 3 = -(X ^ 3 + Y ^ 3) := by ring
          _ = -(Z ^ 23) := by rw [heq]
          _ = (-Z) ^ 23 := by ring
      exact descent_3_3_23 h1 h2 (neg_ne_zero.mpr hX) (neg_ne_zero.mpr hY) hZneg
        (hcop.neg_left.neg_right) heq'
  · intro heq
    by_cases hZp : 0 < Z
    · exact descent_23_23_3 h3 h4 hX hY hZp hcop heq
    · have hZneg : 0 < -Z := by omega
      have heq' : (-X) ^ 23 + (-Y) ^ 23 = (-Z) ^ 3 := by
        calc
          (-X) ^ 23 + (-Y) ^ 23 = -(X ^ 23 + Y ^ 23) := by ring
          _ = -(Z ^ 3) := by rw [heq]
          _ = (-Z) ^ 3 := by ring
      exact descent_23_23_3 h3 h4 (neg_ne_zero.mpr hX) (neg_ne_zero.mpr hY) hZneg
        (hcop.neg_left.neg_right) heq'

end OMA.R_BealConjecture_beal_conjecture_R2_H2_R1_H2_R1
