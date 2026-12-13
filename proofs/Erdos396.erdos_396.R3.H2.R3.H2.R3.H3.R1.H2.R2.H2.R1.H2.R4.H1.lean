import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R4

-- Step: Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H2.R4.H1
-- Credit: @markgoho

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R1.H2.R2.H2.R1.H2.R4.H1`

Carries in doubling `n` in base `p` from base-`p^e` block bounds.
-/

open Finset

private lemma carry_count_ge_of_high_middle {p e n : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    (hhigh : 2 * (p ^ e - (n / p ^ e) % p ^ e) ≤ p) :
    e ≤ ((Ico 1 (Nat.log p (2 * n) + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card := by
  have hp0 : 0 < p := by omega
  have hq0 : 0 < p ^ e := pow_pos hp0 e
  set q := p ^ e
  set u := n / q / q
  set v := (n / q) % q
  set w := n % q
  have hvlt : v < q := Nat.mod_lt _ hq0
  have hwlt : w < q := Nat.mod_lt _ hq0
  have hrep : n = u * p ^ (2 * e) + v * q + w := by
    have h1 : q * (n / q) + w = n := Nat.div_add_mod n q
    have h2 : q * u + v = n / q := Nat.div_add_mod (n / q) q
    have hqq : p ^ (2 * e) = q * q := by rw [two_mul, pow_add]
    rw [hqq, ← h1, ← h2]
    ring
  set d := q - v
  have hd1 : 1 ≤ d := by omega
  have hrepr : n + d * q = (u + 1) * p ^ (2 * e) + w := by
    have hqq : p ^ (2 * e) = q * q := by rw [two_mul, pow_add]
    have hmul : d * q = q * q - v * q := Nat.sub_mul q v q
    have hvq : v * q ≤ q * q := Nat.mul_le_mul_right q hvlt.le
    rw [hrep, hqq, hmul]
    have hexp : (u + 1) * (q * q) = u * (q * q) + q * q := by ring
    omega
  have hsub : Ioc e (2 * e) ⊆ (Ico 1 (Nat.log p (2 * n) + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j) := by
    intro j hj
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hj
    have h2dq : 2 * (d * q) ≤ p ^ j := by
      calc 2 * (d * q) = (2 * d) * p ^ e := by ring
        _ ≤ p * p ^ e := Nat.mul_le_mul_right _ hhigh
        _ = p ^ (e + 1) := by rw [pow_succ]; ring
        _ ≤ p ^ j := Nat.pow_le_pow_right hp0 hlo
    have hwd : w < d * q := lt_of_lt_of_le hwlt (by nlinarith [Nat.mul_le_mul_right q hd1])
    set r := p ^ j - d * q + w
    have hrlt : r < p ^ j := by dsimp [r]; omega
    have hradd : r + d * q = p ^ j + w := by dsimp [r]; omega
    have hudvd : p ^ j ∣ (u + 1) * p ^ (2 * e) := dvd_mul_of_dvd_right (pow_dvd_pow p hhi) (u + 1)
    have hmod : n ≡ r [MOD p ^ j] := by
      apply Nat.ModEq.add_right_cancel' (d * q)
      rw [hrepr, hradd]
      exact ((Nat.modEq_zero_iff_dvd.mpr hudvd).add_right w).trans
        (((Nat.modEq_zero_iff_dvd.mpr (dvd_refl (p ^ j))).add_right w).symm)
    have hres : n % p ^ j = r := Eq.trans hmod (Nat.mod_eq_of_lt hrlt)
    have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by rw [hres]; dsimp [r]; omega
    have hjlog : j ≤ Nat.log p (2 * n) :=
      Nat.le_log_of_pow_le hp (hcarry.trans (Nat.mul_le_mul_left 2 (Nat.mod_le n (p ^ j))))
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hcarry⟩
  have hcard := card_le_card hsub
  rw [Nat.card_Ioc] at hcard
  omega

private lemma carry_count_zero_of_small_blocks {p e n : ℕ} (hp : 2 ≤ p) (he : 1 ≤ e)
    (hw : 2 * (n % p ^ e) < p) (hv : 2 * ((n / p ^ e) % p ^ e) < p) (hu : 2 * (n / p ^ e / p ^ e) < p) :
    ((Ico 1 (Nat.log p (2 * n) + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)).card = 0 := by
  have hp0 : 0 < p := by omega
  set q := p ^ e
  set u := n / q / q
  set v := (n / q) % q
  set w := n % q
  have hrep : n = u * p ^ (2 * e) + v * q + w := by
    have h1 : q * (n / q) + w = n := Nat.div_add_mod n q
    have h2 : q * u + v = n / q := Nat.div_add_mod (n / q) q
    have hqq : p ^ (2 * e) = q * q := by rw [two_mul, pow_add]
    rw [hqq, ← h1, ← h2]
    ring
  have hpq : p ≤ q := by simpa [q] using Nat.pow_le_pow_right hp0 he
  have hshort : 2 * (v * q + w) < p ^ (e + 1) := by
    rw [pow_succ, show p ^ e = q from rfl]
    have h2v : (2 * v + 1) * q ≤ p * q := Nat.mul_le_mul_right q (by omega)
    nlinarith
  have hmid : p ^ (e + 1) ≤ p ^ (2 * e) := Nat.pow_le_pow_right hp0 (by omega)
  have hlarge : 2 * n < p ^ (2 * e + 1) := by
    rw [hrep, pow_succ]
    have h2u : (2 * u + 1) * p ^ (2 * e) ≤ p * p ^ (2 * e) := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨hbounds, hcarry⟩ := mem_filter.mp hj
  obtain ⟨hj1, _⟩ := mem_Ico.mp hbounds
  by_cases hje : j ≤ e
  · have hdvd : p ^ j ∣ u * p ^ (2 * e) + v * q :=
      dvd_add (dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) u)
        (dvd_mul_of_dvd_right (pow_dvd_pow p hje) v)
    have hpj : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right hp0 hj1
    have hmod : n % p ^ j = w := by
      rw [hrep, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (by omega)]
    omega
  · by_cases hj2e : j ≤ 2 * e
    · have hdvd : p ^ j ∣ u * p ^ (2 * e) := dvd_mul_of_dvd_right (pow_dvd_pow p hj2e) u
      have hpj : p ^ (e + 1) ≤ p ^ j := Nat.pow_le_pow_right hp0 (by omega)
      have hmod : n % p ^ j = v * q + w := by
        rw [hrep, Nat.add_assoc, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod,
          Nat.mod_eq_of_lt (by omega)]
      omega
    · have hpj : p ^ (2 * e + 1) ≤ p ^ j := Nat.pow_le_pow_right hp0 (by omega)
      have hle : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
      omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R2_H2_R1_H2_R4.H1 := by
  intro p e n hp he
  exact ⟨carry_count_ge_of_high_middle hp he, fun ⟨hw, hv, hu⟩ =>
    carry_count_zero_of_small_blocks hp he hw hv hu⟩
