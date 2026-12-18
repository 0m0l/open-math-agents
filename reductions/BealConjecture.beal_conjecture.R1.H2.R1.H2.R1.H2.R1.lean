import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1
import Mathlib

/-!
Even-`B` Darmon-Merel / Ribet Equation `(u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p ≠ w ^ p`:
2-adic Factorization, Exact Binomial Cofactor Analysis, `2 * p ∣ q - 1` Cyclotomic Support,
and Three-Way Descent Reduction of `BealConjecture.beal_conjecture.R1.H2.R1.H2.R1.H2`.

Proves unconditionally in `main` for prime `p ≥ 5`, `1 ≤ k`, positive odd `u, v, w` with
`u.Coprime v`, `w % 8 = 1`, and prime support `q % 4 = 1` on `w`:
1. Full pairwise coprimality `u.Coprime w` and `v.Coprime w`, `u ^ 2 < w`, `16 ∣ w - u ^ 2`,
   `w % 16 = u ^ 2 % 16`, and `17 ≤ w`.
2. Pure `ℕ` binomial factorization `w ^ p - (u ^ 2) ^ p = (w - u ^ 2) * Q` where `Q` is odd
   and `p < Q`, forcing `2 ^ (2 * p * k - 6) ∣ w - u ^ 2` completely.
3. Exact cofactor divisibility: `gcd((w - u ^ 2) / 2 ^ (2 * p * k - 6), Q) ∣ p`, exact
   `p ∥ Q` when `p ∣ w - u ^ 2`, and `2 * p ∣ q - 1` for every prime `q ≠ p` dividing `Q`.
4. Clean three-way `p`-th power descent split:
   * `H1`: fixed prime `p = 5` (both unramified `a ^ 5` and ramified `5 ^ 4 * a ^ 5` branches,
     with `10 ∣ q - 1` on cofactor `b`).
   * `H2`: unramified `7 ≤ p` (`¬ p ∣ w - u ^ 2`, `w - u ^ 2 = 2 ^ (2 * p * k - 6) * a ^ p`,
     `2 * p ∣ q - 1` on cofactor `b`).
   * `H3`: ramified `7 ≤ p` (`p ∣ w - u ^ 2`, `w - u ^ 2 = 2 ^ (2 * p * k - 6) * p ^ (p - 1) * a ^ p`,
     `2 * p ∣ q - 1` on cofactor `b`).
-/

namespace OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1

/-- Fixed prime `p = 5` branch of the even-`B` Darmon-Merel equation, enriched with full
pairwise coprimality, `16 ∣ w - u ^ 2`, `17 ≤ w`, `w % 16 = u ^ 2 % 16`, and the complete
unramified / ramified fifth-power descent (`10 ∣ q - 1` on cofactor `b`). -/
def H1 : Prop :=
  ∀ {u v w k : ℕ}, 1 ≤ k → 0 < u → 0 < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 →
    u.Coprime v → u.Coprime w → v.Coprime w →
    w % 8 = 1 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    u ^ 2 < w → 17 ≤ w → 16 ∣ w - u ^ 2 → w % 16 = u ^ 2 % 16 →
    ((¬ 5 ∣ w - u ^ 2 ∧
        ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
          w - u ^ 2 = 2 ^ (10 * k - 6) * a ^ 5 ∧
          w ^ 5 - (u ^ 2) ^ 5 = 2 ^ (10 * k - 6) * a ^ 5 * b ^ 5 ∧
          v ^ 2 = a * b ∧
          ∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1) ∨
     (5 ∣ w - u ^ 2 ∧
        ∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ 5 ∣ b ∧
          w - u ^ 2 = 2 ^ (10 * k - 6) * 5 ^ 4 * a ^ 5 ∧
          w ^ 5 - (u ^ 2) ^ 5 = 2 ^ (10 * k - 6) * 5 ^ 5 * a ^ 5 * b ^ 5 ∧
          v ^ 2 = 5 * a * b ∧
          ∀ q : ℕ, q.Prime → q ∣ b → 10 ∣ q - 1)) →
    (u ^ 2) ^ 5 + 2 ^ (10 * k - 6) * (v ^ 2) ^ 5 ≠ w ^ 5

/-- Unramified `7 ≤ p` branch (`¬ p ∣ w - u ^ 2`), enriched with full pairwise coprimality,
`16 ∣ w - u ^ 2`, `17 ≤ w`, `w % 16 = u ^ 2 % 16`, and the unramified `p`-th power descent
(`2 * p ∣ q - 1` on cofactor `b`). -/
def H2 : Prop :=
  ∀ {p u v w k : ℕ}, p.Prime → 7 ≤ p → 1 ≤ k → 0 < u → 0 < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 →
    u.Coprime v → u.Coprime w → v.Coprime w →
    w % 8 = 1 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    u ^ 2 < w → 17 ≤ w → 16 ∣ w - u ^ 2 → w % 16 = u ^ 2 % 16 →
    ¬ p ∣ w - u ^ 2 →
    (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧
      w - u ^ 2 = 2 ^ (2 * p * k - 6) * a ^ p ∧
      w ^ p - (u ^ 2) ^ p = 2 ^ (2 * p * k - 6) * a ^ p * b ^ p ∧
      v ^ 2 = a * b ∧
      ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p ≠ w ^ p

/-- Ramified `7 ≤ p` branch (`p ∣ w - u ^ 2`), enriched with full pairwise coprimality,
`16 ∣ w - u ^ 2`, `17 ≤ w`, `w % 16 = u ^ 2 % 16`, and the ramified `p`-th power descent
(`w - u ^ 2 = 2 ^ (2 * p * k - 6) * p ^ (p - 1) * a ^ p`, `2 * p ∣ q - 1` on cofactor `b`). -/
def H3 : Prop :=
  ∀ {p u v w k : ℕ}, p.Prime → 7 ≤ p → 1 ≤ k → 0 < u → 0 < v → 0 < w →
    u % 2 = 1 → v % 2 = 1 → w % 2 = 1 →
    u.Coprime v → u.Coprime w → v.Coprime w →
    w % 8 = 1 → (∀ q : ℕ, q.Prime → q ∣ w → q % 4 = 1) →
    u ^ 2 < w → 17 ≤ w → 16 ∣ w - u ^ 2 → w % 16 = u ^ 2 % 16 →
    p ∣ w - u ^ 2 →
    (∃ a b : ℕ, 0 < a ∧ 1 < b ∧ a.Coprime b ∧ ¬ p ∣ b ∧
      w - u ^ 2 = 2 ^ (2 * p * k - 6) * p ^ (p - 1) * a ^ p ∧
      w ^ p - (u ^ 2) ^ p = 2 ^ (2 * p * k - 6) * p ^ p * a ^ p * b ^ p ∧
      v ^ 2 = p * a * b ∧
      ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1) →
    (u ^ 2) ^ p + 2 ^ (2 * p * k - 6) * (v ^ 2) ^ p ≠ w ^ p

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

private theorem coprime_mul_eq_pow {x y m p : ℕ} (hp : p ≠ 0)
    (hcop : x.Coprime y) (hmul : x * y = m ^ p) :
    ∃ a b : ℕ, x = a ^ p ∧ y = b ^ p ∧ m = a * b ∧ a.Coprime b := by
  obtain ⟨a, ha⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.gcd_eq_one) hmul
  obtain ⟨b, hb⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hcop.symm.gcd_eq_one)
    ((Nat.mul_comm y x).trans hmul)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · apply (Nat.pow_left_inj hp).mp
    rw [mul_pow, ← ha, ← hb, hmul]
  · rw [ha, hb] at hcop
    exact (hcop.coprime_dvd_left (dvd_pow_self a hp)).coprime_dvd_right (dvd_pow_self b hp)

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

private theorem nat_add_pow_factor {D X p : ℕ} (hp2 : 2 ≤ p) :
    (D + X) ^ p = X ^ p + D * (p * X ^ (p - 1) +
      ∑ j ∈ Finset.range (p - 1), D ^ (j + 1) * X ^ (p - (j + 2)) * p.choose (j + 2)) := by
  have hbinom : (D + X) ^ p =
      (∑ k ∈ Finset.range p, D ^ (k + 1) * X ^ (p - (k + 1)) * p.choose (k + 1)) +
        D ^ 0 * X ^ (p - 0) * p.choose 0 := by
    calc
      (D + X) ^ p = ∑ m ∈ Finset.range (p + 1), D ^ m * X ^ (p - m) * p.choose m := add_pow D X p
      _ = _ := Finset.sum_range_succ' (fun m => D ^ m * X ^ (p - m) * p.choose m) p
  have h0 : D ^ 0 * X ^ (p - 0) * p.choose 0 = X ^ p := by simp
  rw [h0] at hbinom
  have hrf : Finset.range p = Finset.range ((p - 1) + 1) := by
    congr 1
    omega
  rw [hrf, Finset.sum_range_succ'] at hbinom
  have h1 : D ^ (0 + 1) * X ^ (p - (0 + 1)) * p.choose (0 + 1) = D * (p * X ^ (p - 1)) := by
    have hc1 : p.choose 1 = p := Nat.choose_one_right p
    have h01 : 0 + 1 = 1 := rfl
    rw [h01, pow_one, hc1]
    ring
  have htail :
      (∑ j ∈ Finset.range (p - 1),
        D ^ (j + 1 + 1) * X ^ (p - (j + 1 + 1)) * p.choose (j + 1 + 1)) =
      D * ∑ j ∈ Finset.range (p - 1),
        D ^ (j + 1) * X ^ (p - (j + 2)) * p.choose (j + 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h12 : j + 1 + 1 = j + 2 := rfl
    rw [pow_succ D (j + 1), h12]
    ring
  rw [h1, htail] at hbinom
  rw [hbinom]
  ring

private theorem sum_dvd_by_D (D X p : ℕ) :
    D ∣ ∑ j ∈ Finset.range (p - 1), D ^ (j + 1) * X ^ (p - (j + 2)) * p.choose (j + 2) := by
  apply Finset.dvd_sum
  intro j _
  have hD : D ∣ D ^ (j + 1) := dvd_pow_self D (Nat.succ_ne_zero j)
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hD _) _

private theorem sum_dvd_by_p_sq {D X p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpD : p ∣ D) :
    p ^ 2 ∣ ∑ j ∈ Finset.range (p - 1), D ^ (j + 1) * X ^ (p - (j + 2)) * p.choose (j + 2) := by
  apply Finset.dvd_sum
  intro j _
  by_cases hj0 : j = 0
  · subst hj0
    have hch : p ∣ p.choose 2 := hp.dvd_choose_self (by decide : 2 ≠ 0) (by omega : 2 < p)
    obtain ⟨a, ha⟩ := hpD
    obtain ⟨c, hc⟩ := hch
    refine ⟨a * X ^ (p - 2) * c, ?_⟩
    have h01 : 0 + 1 = 1 := rfl
    have h02 : 0 + 2 = 2 := rfl
    rw [h01, h02, pow_one, ha, hc]
    ring
  · have hj2 : 2 ≤ j + 1 := by omega
    have hp2 : p ^ 2 ∣ D ^ (j + 1) :=
      dvd_trans (pow_dvd_pow_of_dvd hpD 2) (pow_dvd_pow D hj2)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hp2 _) _

private theorem coprime_uw_and_vw {p u v w e : ℕ} (hp : p.Prime)
    (hw_odd : w % 2 = 1) (hcop_uv : u.Coprime v)
    (heq : (u ^ 2) ^ p + 2 ^ e * (v ^ 2) ^ p = w ^ p) :
    u.Coprime w ∧ v.Coprime w := by
  constructor
  · by_contra hnot
    obtain ⟨q, hq, hqu, hqw⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hq_ne2 : q ≠ 2 := by
      rintro rfl
      obtain ⟨m, hm⟩ := hqw
      omega
    have hqup : q ∣ (u ^ 2) ^ p :=
      dvd_trans (dvd_trans hqu (dvd_pow_self u (by decide : 2 ≠ 0))) (dvd_pow_self (u ^ 2) hp.ne_zero)
    have hqwp : q ∣ w ^ p := dvd_trans hqw (dvd_pow_self w hp.ne_zero)
    have hq2vp : q ∣ 2 ^ e * (v ^ 2) ^ p := dvd_right_of_add_eq hq hqup hqwp heq
    have hnot_q2 : ¬ q ∣ 2 ^ e := by
      intro hq2e
      have hq2 : q ∣ 2 := hq.dvd_of_dvd_pow hq2e
      rcases (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hq2 with h1 | h2
      · exact hq.ne_one h1
      · exact hq_ne2 h2
    have hqvp : q ∣ (v ^ 2) ^ p := (hq.dvd_mul.mp hq2vp).resolve_left hnot_q2
    have hqv : q ∣ v := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqvp)
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [hcop_uv.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  · by_contra hnot
    obtain ⟨q, hq, hqv, hqw⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    have hq2vp : q ∣ 2 ^ e * (v ^ 2) ^ p :=
      dvd_mul_of_dvd_right
        (dvd_trans (dvd_trans hqv (dvd_pow_self v (by decide : 2 ≠ 0)))
          (dvd_pow_self (v ^ 2) hp.ne_zero))
        (2 ^ e)
    have hqwp : q ∣ w ^ p := dvd_trans hqw (dvd_pow_self w hp.ne_zero)
    have hqup : q ∣ (u ^ 2) ^ p :=
      dvd_right_of_add_eq hq hq2vp hqwp (by rw [add_comm]; exact heq)
    have hqu : q ∣ u := hq.dvd_of_dvd_pow (hq.dvd_of_dvd_pow hqup)
    have hqg : q ∣ u.gcd v := Nat.dvd_gcd hqu hqv
    rw [hcop_uv.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)

private theorem prime_dvd_Q_split {p u w D Q q : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hcop_uw : u.Coprime w)
    (hwD : w = D + u ^ 2) (hprod : w ^ p = (u ^ 2) ^ p + D * Q)
    (hQ_odd : Q % 2 = 1) (hcommon : ∀ r : ℕ, r.Prime → r ∣ D → r ∣ Q → r = p)
    (hq : q.Prime) (hqp : q ≠ p) (hqQ : q ∣ Q) : 2 * p ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    obtain ⟨m, hm⟩ := hqQ
    omega
  have hpowZ : (w : ZMod q) ^ p = ((u ^ 2 : ℕ) : ZMod q) ^ p := by
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    have hcast := congrArg (fun n : ℕ => (n : ZMod q)) hprod
    push_cast at hcast ⊢
    rw [hQ0] at hcast
    linear_combination hcast
  have hu2_ne : ((u ^ 2 : ℕ) : ZMod q) ≠ 0 := by
    intro hu2z
    have hqu2 : q ∣ u ^ 2 := (ZMod.natCast_eq_zero_iff (u ^ 2) q).mp hu2z
    have hqu : q ∣ u := hq.dvd_of_dvd_pow hqu2
    rw [hu2z, zero_pow hp.ne_zero] at hpowZ
    have hw0 : (w : ZMod q) = 0 := by
      by_contra hn
      exact pow_ne_zero p hn hpowZ
    have hqw : q ∣ w := (ZMod.natCast_eq_zero_iff w q).mp hw0
    have hqg : q ∣ u.gcd w := Nat.dvd_gcd hqu hqw
    rw [hcop_uw.gcd_eq_one] at hqg
    exact hq.ne_one (Nat.eq_one_of_dvd_one hqg)
  have hne : (w : ZMod q) ≠ ((u ^ 2 : ℕ) : ZMod q) := by
    intro hwu
    have hD0 : (D : ZMod q) = 0 := by
      have hcast := congrArg (fun n : ℕ => (n : ZMod q)) hwD
      push_cast at hcast
      push_cast at hwu
      linear_combination hwu - hcast
    have hqD : q ∣ D := (ZMod.natCast_eq_zero_iff D q).mp hD0
    exact hqp (hcommon q hq hqD hqQ)
  have hpdvd : p ∣ q - 1 := (equal_or_split hp hu2_ne hpowZ).resolve_left hne
  have h2dvd : 2 ∣ q - 1 := by
    obtain ⟨m, hm⟩ := hq.odd_of_ne_two hq_ne2
    exact ⟨m, by omega⟩
  have hcop2p : (2 : ℕ).Coprime p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro h2p
      obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
      obtain ⟨c, hc⟩ := h2p
      omega)
  exact hcop2p.mul_dvd_of_dvd_of_dvd h2dvd hpdvd

end

theorem main : H1 → H2 → H3 → OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 p u v w k hp hp5 hk hu hv hw hu_odd hv_odd hw_odd hcop_uv hw8 hqw heq
  let e : ℕ := 2 * p * k - 6
  have he4 : 4 ≤ e := by
    have h10 : 10 ≤ 2 * p * k := by nlinarith
    dsimp [e]
    omega
  obtain ⟨hcop_uw, hcop_vw⟩ := coprime_uw_and_vw hp hw_odd hcop_uv heq
  have hu2_lt_w : u ^ 2 < w := by
    have hpos : 0 < 2 ^ e * (v ^ 2) ^ p :=
      Nat.mul_pos (pow_pos (by decide : 0 < 2) e) (pow_pos (pow_pos hv 2) p)
    have hpow : (u ^ 2) ^ p < w ^ p := by
      change (u ^ 2) ^ p + 2 ^ e * (v ^ 2) ^ p = w ^ p at heq
      omega
    exact (Nat.pow_lt_pow_iff_left hp.ne_zero).mp hpow
  let D : ℕ := w - u ^ 2
  have hD_pos : 0 < D := by dsimp [D]; omega
  have hwD : w = D + u ^ 2 := by dsimp [D]; omega
  have hu2_odd : u ^ 2 % 2 = 1 := by
    rw [Nat.pow_mod, hu_odd]
  have h2D : 2 ∣ D := ⟨D / 2, by omega⟩
  let S : ℕ := ∑ j ∈ Finset.range (p - 1),
    D ^ (j + 1) * (u ^ 2) ^ (p - (j + 2)) * p.choose (j + 2)
  let Q : ℕ := p * (u ^ 2) ^ (p - 1) + S
  have hprod_add : w ^ p = (u ^ 2) ^ p + D * Q := by
    rw [hwD]
    exact nat_add_pow_factor (by omega : 2 ≤ p)
  have hDQ_eq : D * Q = 2 ^ e * (v ^ 2) ^ p := by
    change (u ^ 2) ^ p + 2 ^ e * (v ^ 2) ^ p = w ^ p at heq
    omega
  have hDS : D ∣ S := sum_dvd_by_D D (u ^ 2) p
  have hQ_odd : Q % 2 = 1 := by
    have h2S : 2 ∣ S := dvd_trans h2D hDS
    obtain ⟨m, hm⟩ := h2S
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
    have hu2p : (u ^ 2) ^ (p - 1) % 2 = 1 := by
      rw [Nat.pow_mod, hu2_odd, one_pow]
      rfl
    have hterm : (p * (u ^ 2) ^ (p - 1)) % 2 = 1 := by
      rw [Nat.mul_mod, hp_odd, hu2p]
    dsimp [Q]
    omega
  have hnot2Q : ¬ 2 ∣ Q := by
    intro h2Q
    obtain ⟨m, hm⟩ := h2Q
    omega
  have h2e_D : 2 ^ e ∣ D :=
    prime_pow_dvd_of_not_dvd (by decide : Nat.Prime 2) hnot2Q e ⟨(v ^ 2) ^ p, hDQ_eq⟩
  have h16_D : 16 ∣ D :=
    dvd_trans (dvd_trans (by decide : 16 ∣ 2 ^ 4) (pow_dvd_pow 2 he4)) h2e_D
  have hw17 : 17 ≤ w := by
    have hD16 : 16 ≤ D := Nat.le_of_dvd hD_pos h16_D
    have hu2_1 : 1 ≤ u ^ 2 := pow_pos hu 2
    omega
  have hw16_eq : w % 16 = u ^ 2 % 16 := by
    obtain ⟨m, hm⟩ := h16_D
    omega
  obtain ⟨d, hd_def⟩ := h2e_D
  have hd_pos : 0 < d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, mul_zero] at hd_def
    omega
  have hdQ_eq : d * Q = (v ^ 2) ^ p := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) e)
    calc
      2 ^ e * (d * Q) = 2 ^ e * d * Q := by ring
      _ = D * Q := by rw [← hd_def]
      _ = 2 ^ e * (v ^ 2) ^ p := hDQ_eq
  have hp_lt_Q : p < Q := by
    have hu2_pos : 0 < u ^ 2 := pow_pos hu 2
    have hfirst : p ≤ p * (u ^ 2) ^ (p - 1) := by
      have h1 : 1 ≤ (u ^ 2) ^ (p - 1) := pow_pos hu2_pos (p - 1)
      have h2 : p * 1 ≤ p * (u ^ 2) ^ (p - 1) := Nat.mul_le_mul_left p h1
      omega
    have hmem0 : 0 ∈ Finset.range (p - 1) := Finset.mem_range.mpr (by omega)
    have hterm0_le : D ^ (0 + 1) * (u ^ 2) ^ (p - (0 + 2)) * p.choose (0 + 2) ≤ S := by
      dsimp only [S]
      exact Finset.single_le_sum
        (f := fun j => D ^ (j + 1) * (u ^ 2) ^ (p - (j + 2)) * p.choose (j + 2))
        (fun _ _ => Nat.zero_le _) hmem0
    have hterm0_pos : 0 < D ^ (0 + 1) * (u ^ 2) ^ (p - (0 + 2)) * p.choose (0 + 2) := by
      have hch : 0 < p.choose 2 := Nat.choose_pos (by omega : 2 ≤ p)
      exact Nat.mul_pos (Nat.mul_pos (pow_pos hD_pos 1) (pow_pos hu2_pos (p - 2))) hch
    dsimp [Q]
    omega
  have hcommon : ∀ r : ℕ, r.Prime → r ∣ D → r ∣ Q → r = p := by
    intro r hr hrD hrQ
    have hrS : r ∣ S := dvd_trans hrD hDS
    have hr_first : r ∣ p * (u ^ 2) ^ (p - 1) :=
      dvd_right_of_add_eq hr hrS hrQ (by dsimp [Q]; rw [add_comm])
    rcases hr.dvd_mul.mp hr_first with hrp | hru2
    · rcases (Nat.dvd_prime hp).mp hrp with h1' | hp'
      · exact absurd h1' hr.ne_one
      · exact hp'
    · exfalso
      have hru : r ∣ u := hr.dvd_of_dvd_pow (hr.dvd_of_dvd_pow hru2)
      have hrw : r ∣ w := by
        rw [hwD]
        exact dvd_add hrD (dvd_trans hru (dvd_pow_self u (by decide : 2 ≠ 0)))
      have hrg : r ∣ u.gcd w := Nat.dvd_gcd hru hrw
      rw [hcop_uw.gcd_eq_one] at hrg
      exact hr.ne_one (Nat.eq_one_of_dvd_one hrg)
  have hdiff_sub : w ^ p - (u ^ 2) ^ p = D * Q := by omega
  by_cases hpD : p ∣ D
  · -- Ramified case: p ∣ w - u ^ 2
    have hp2_S : p ^ 2 ∣ S := sum_dvd_by_p_sq hp hp5 hpD
    have hp_Q : p ∣ Q := by
      dsimp [Q]
      exact dvd_add (dvd_mul_right p _) (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hp2_S)
    have hnot_p2_Q : ¬ p ^ 2 ∣ Q := by
      intro hp2_Q
      have hp2_first : p ^ 2 ∣ p * (u ^ 2) ^ (p - 1) := by
        obtain ⟨x, hx⟩ := hp2_S
        obtain ⟨y, hy⟩ := hp2_Q
        have hxy : x ≤ y :=
          Nat.le_of_mul_le_mul_left (show p ^ 2 * x ≤ p ^ 2 * y by dsimp [Q] at hy; omega)
            (pow_pos hp.pos 2)
        obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hxy
        refine ⟨z, ?_⟩
        rw [hz, mul_add] at hy
        dsimp [Q] at hy
        omega
      obtain ⟨z, hz⟩ := hp2_first
      have hp_u2 : p ∣ (u ^ 2) ^ (p - 1) := by
        refine ⟨z, ?_⟩
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        calc
          p * (u ^ 2) ^ (p - 1) = p ^ 2 * z := hz
          _ = p * (p * z) := by ring
      have hpu : p ∣ u := hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hp_u2)
      have hpw : p ∣ w := by
        rw [hwD]
        exact dvd_add hpD (dvd_trans hpu (dvd_pow_self u (by decide : 2 ≠ 0)))
      have hpg : p ∣ u.gcd w := Nat.dvd_gcd hpu hpw
      rw [hcop_uw.gcd_eq_one] at hpg
      exact hp.ne_one (Nat.eq_one_of_dvd_one hpg)
    obtain ⟨Q1, hQ1⟩ := hp_Q
    have hnot_pQ1 : ¬ p ∣ Q1 := by
      intro hpQ1
      obtain ⟨c, hc⟩ := hpQ1
      exact hnot_p2_Q ⟨c, by rw [hQ1, hc]; ring⟩
    have hp_v2 : p ∣ v ^ 2 := by
      have hp_v2p : p ∣ (v ^ 2) ^ p := by
        rw [← hdQ_eq, hQ1]
        exact ⟨d * Q1, by ring⟩
      exact hp.dvd_of_dvd_pow hp_v2p
    obtain ⟨m, hm⟩ := hp_v2
    have hdQ1_eq : d * Q1 = p ^ (p - 1) * m ^ p := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * (d * Q1) = d * (p * Q1) := by ring
        _ = d * Q := by rw [← hQ1]
        _ = (v ^ 2) ^ p := hdQ_eq
        _ = (p * m) ^ p := by rw [hm]
        _ = p ^ p * m ^ p := mul_pow p m p
        _ = p * (p ^ (p - 1) * m ^ p) := by
          rw [show p ^ p = p * p ^ (p - 1) by
            rw [← pow_succ', show p - 1 + 1 = p by omega]]
          ring
    have hpp1_d : p ^ (p - 1) ∣ d :=
      prime_pow_dvd_of_not_dvd hp hnot_pQ1 (p - 1) ⟨m ^ p, hdQ1_eq⟩
    obtain ⟨d1, hd1⟩ := hpp1_d
    have hd1Q1_eq : d1 * Q1 = m ^ p := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (p - 1))
      calc
        p ^ (p - 1) * (d1 * Q1) = p ^ (p - 1) * d1 * Q1 := by ring
        _ = d * Q1 := by rw [← hd1]
        _ = p ^ (p - 1) * m ^ p := hdQ1_eq
    have hd1Q1_cop : d1.Coprime Q1 := by
      by_contra hnot
      obtain ⟨q, hq, hqd1, hqQ1⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqD : q ∣ D :=
        dvd_trans hqd1 ⟨2 ^ e * p ^ (p - 1), by rw [hd_def, hd1]; ring⟩
      have hqQ : q ∣ Q := dvd_trans hqQ1 ⟨p, by rw [hQ1]; ring⟩
      have hqp : q = p := hcommon q hq hqD hqQ
      exact hnot_pQ1 (hqp ▸ hqQ1)
    obtain ⟨a, b, ha, hb, hm_eq, hab_cop⟩ := coprime_mul_eq_pow hp.ne_zero hd1Q1_cop hd1Q1_eq
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow hp.ne_zero] at ha
      rw [ha, mul_zero] at hd1
      omega
    have hb_gt1 : 1 < b := by
      have hQ1_gt1 : 1 < Q1 := by
        by_contra hle
        have hQ1_le : Q1 ≤ 1 := by omega
        have hQle : p * Q1 ≤ p * 1 := Nat.mul_le_mul_left p hQ1_le
        omega
      by_contra hb1
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · rw [zero_pow hp.ne_zero] at hb
        omega
      · rw [one_pow] at hb
        omega
    have hnot_pb : ¬ p ∣ b := by
      intro hpb
      exact hnot_pQ1 (hb ▸ dvd_trans hpb (dvd_pow_self b hp.ne_zero))
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1 := by
      intro q hq hqb
      have hqp : q ≠ p := fun h => hnot_pb (h ▸ hqb)
      have hqQ : q ∣ Q := by
        rw [hQ1, hb]
        exact dvd_mul_of_dvd_right (dvd_trans hqb (dvd_pow_self b hp.ne_zero)) p
      exact prime_dvd_Q_split hp hp5 hcop_uw hwD hprod_add hQ_odd hcommon hq hqp hqQ
    have hD_eq : w - u ^ 2 = 2 ^ e * p ^ (p - 1) * a ^ p := by
      change D = 2 ^ e * p ^ (p - 1) * a ^ p
      rw [hd_def, hd1, ha]
      ring
    have hdiff_eq : w ^ p - (u ^ 2) ^ p = 2 ^ e * p ^ p * a ^ p * b ^ p := by
      rw [hdiff_sub, hd_def, hd1, ha, hQ1, hb]
      have hpp : p ^ (p - 1) * p = p ^ p := by
        rw [← pow_succ, show p - 1 + 1 = p by omega]
      calc
        2 ^ e * (p ^ (p - 1) * a ^ p) * (p * b ^ p) =
            2 ^ e * (p ^ (p - 1) * p) * a ^ p * b ^ p := by ring
        _ = 2 ^ e * p ^ p * a ^ p * b ^ p := by rw [hpp]
    have hv2_eq : v ^ 2 = p * a * b := by
      rw [hm, hm_eq]
      ring
    by_cases hp_eq5 : p = 5
    · subst hp_eq5
      have he5 : e = 10 * k - 6 := rfl
      rw [he5] at hD_eq hdiff_eq
      have heq5 : (u ^ 2) ^ 5 + 2 ^ (10 * k - 6) * (v ^ 2) ^ 5 = w ^ 5 := heq
      exact h1 hk hu hv hw hu_odd hv_odd hw_odd hcop_uv hcop_uw hcop_vw hw8 hqw
        hu2_lt_w hw17 h16_D hw16_eq
        (Or.inr ⟨hpD, a, b, ha_pos, hb_gt1, hab_cop, hnot_pb, hD_eq, hdiff_eq, hv2_eq, hb_primes⟩)
        heq5
    · have hp7 : 7 ≤ p := by
        have hp_ne6 : p ≠ 6 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 6) hp
        omega
      exact h3 hp hp7 hk hu hv hw hu_odd hv_odd hw_odd hcop_uv hcop_uw hcop_vw hw8 hqw
        hu2_lt_w hw17 h16_D hw16_eq hpD
        ⟨a, b, ha_pos, hb_gt1, hab_cop, hnot_pb, hD_eq, hdiff_eq, hv2_eq, hb_primes⟩ heq
  · -- Unramified case: ¬ p ∣ w - u ^ 2
    have hdQ_cop : d.Coprime Q := by
      by_contra hnot
      obtain ⟨q, hq, hqd, hqQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
      have hqD : q ∣ D := dvd_trans hqd ⟨2 ^ e, by rw [hd_def]; ring⟩
      have hqp : q = p := hcommon q hq hqD hqQ
      exact hpD (hqp ▸ hqD)
    obtain ⟨a, b, ha, hb, hv2_eq, hab_cop⟩ := coprime_mul_eq_pow hp.ne_zero hdQ_cop hdQ_eq
    have ha_pos : 0 < a := by
      by_contra h0
      have ha0 : a = 0 := by omega
      rw [ha0, zero_pow hp.ne_zero] at ha
      omega
    have hb_gt1 : 1 < b := by
      by_contra hb1
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases hb01 with rfl | rfl
      · rw [zero_pow hp.ne_zero] at hb
        omega
      · rw [one_pow] at hb
        omega
    have hnot_pQ : ¬ p ∣ Q := by
      intro hpQ
      have : Fact p.Prime := ⟨hp⟩
      have hQ0 : (Q : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff Q p).mpr hpQ
      have hpow0 : (w : ZMod p) ^ p = ((u ^ 2 : ℕ) : ZMod p) ^ p := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hprod_add
        push_cast at hcast ⊢
        rw [hQ0] at hcast
        linear_combination hcast
      rw [ZMod.pow_card, ZMod.pow_card] at hpow0
      have hD0 : (D : ZMod p) = 0 := by
        have hcast := congrArg (fun n : ℕ => (n : ZMod p)) hwD
        push_cast at hcast
        push_cast at hpow0
        linear_combination hpow0 - hcast
      exact hpD ((ZMod.natCast_eq_zero_iff D p).mp hD0)
    have hb_primes : ∀ q : ℕ, q.Prime → q ∣ b → 2 * p ∣ q - 1 := by
      intro q hq hqb
      have hqQ : q ∣ Q := hb ▸ dvd_trans hqb (dvd_pow_self b hp.ne_zero)
      have hqp : q ≠ p := fun h => hnot_pQ (h ▸ hqQ)
      exact prime_dvd_Q_split hp hp5 hcop_uw hwD hprod_add hQ_odd hcommon hq hqp hqQ
    have hD_eq : w - u ^ 2 = 2 ^ e * a ^ p := by
      change D = 2 ^ e * a ^ p
      rw [hd_def, ha]
    have hdiff_eq : w ^ p - (u ^ 2) ^ p = 2 ^ e * a ^ p * b ^ p := by
      rw [hdiff_sub, hd_def, ha, hb]
    by_cases hp_eq5 : p = 5
    · subst hp_eq5
      have he5 : e = 10 * k - 6 := rfl
      rw [he5] at hD_eq hdiff_eq
      have heq5 : (u ^ 2) ^ 5 + 2 ^ (10 * k - 6) * (v ^ 2) ^ 5 = w ^ 5 := heq
      exact h1 hk hu hv hw hu_odd hv_odd hw_odd hcop_uv hcop_uw hcop_vw hw8 hqw
        hu2_lt_w hw17 h16_D hw16_eq
        (Or.inl ⟨hpD, a, b, ha_pos, hb_gt1, hab_cop, hD_eq, hdiff_eq, hv2_eq, hb_primes⟩)
        heq5
    · have hp7 : 7 ≤ p := by
        have hp_ne6 : p ≠ 6 := fun h => by rw [h] at hp; exact (by decide : ¬ Nat.Prime 6) hp
        omega
      exact h2 hp hp7 hk hu hv hw hu_odd hv_odd hw_odd hcop_uv hcop_uw hcop_vw hw8 hqw
        hu2_lt_w hw17 h16_D hw16_eq hpD
        ⟨a, b, ha_pos, hb_gt1, hab_cop, hD_eq, hdiff_eq, hv2_eq, hb_primes⟩ heq

end OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H2_R1_H2_R1
