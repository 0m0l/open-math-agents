import OMAReductions.R_Erdos288_erdos_288_R3_H2_R2

namespace OMA.R_Erdos288_erdos_288_R3_H2_R2_H2_R1

open Finset

/-- Long blocks. This is the large-length case of Hanson's strengthening
of Sylvester's theorem, since the length exceeds 2b/3 and c exceeds b. -/
def H1 : Prop :=
  ∀ b c d : ℕ, 50 ≤ b → 2 * b < c → d - c < b → 2 * b < 3 * (d - c) →
    ∃ y ∈ Icc c d, ∃ p : ℕ, p.Prime ∧ p ∣ y ∧ b < p

/-- Short blocks. Among consecutive divisors of lcm(1,...,b), some prime
in the top third misses its prescribed residue class modulo its square.
The divisor condition is expressed through the maximal prime powers. -/
def H2 : Prop :=
  ∀ b c d : ℕ, 50 ≤ b → 2 * b < c → c ≤ d → 3 * (d - c) ≤ 2 * b →
    (∀ y ∈ Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p y ≤ b) →
    ∃ p : ℕ, p.Prime ∧ 2 * b < 3 * p ∧ p ≤ b ∧
      ∀ y ∈ Icc c d, ¬ p ^ 2 ∣ p + y

lemma lower_start {a b c d N : ℕ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hb : 50 ≤ b) (hc : 2 * b < c) (hcd : c ≤ d) (hl : d - c < b - a)
    (hs : (∑ x ∈ Icc a b, (x : ℚ)⁻¹) + (∑ x ∈ Icc c d, (x : ℚ)⁻¹) = (N : ℚ)) :
    3 * a ≤ 2 * b := by
  by_contra h
  have hc1 : 1 ≤ c := by omega
  have hn : (0 : ℚ) < N := by
    rw [← hs]
    exact add_pos (Erdos288.H_pos_nl2 a b ha hab) (Erdos288.H_pos_nl2 c d hc1 hcd)
  have hn' : 1 ≤ N := by exact_mod_cast (show 0 < N by exact_mod_cast hn)
  have hnq : (1 : ℚ) ≤ N := by exact_mod_cast hn'
  have lo := Erdos288.H_le_card_div a b ha
  have up := Erdos288.H_le_card_div c d hc1
  have l : ((b + 1 - a : ℕ) : ℚ) / a < 2 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (b + 1 - a) * 3 < 2 * a by omega)
  have u : ((d + 1 - c : ℕ) : ℚ) / c < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show (d + 1 - c) * 3 < 1 * c by omega)
  linarith

theorem main : H1 → H2 → OMA.R_Erdos288_erdos_288_R3_H2_R2.H2 := by
  intro h1 h2 a b c d N sol sep hl hb hc
  have data := sol
  obtain ⟨ha, hab, hbc, hcd, hs⟩ := data
  have smooth : ∀ y ∈ Icc c d, ∀ p : ℕ, p.Prime → p ^ padicValNat p y ≤ b := by
    intro y hy p hp
    by_cases small : p ^ padicValNat p y ≤ b
    · exact small
    have pos : 1 ≤ padicValNat p y := by
      by_contra he
      rw [show padicValNat p y = 0 by omega, pow_zero] at small
      omega
    exact E288R3H2A.upper_ppow_factor_le sol sep hp pos hy rfl (by omega)
  have short : 3 * (d - c) ≤ 2 * b := by
    by_contra h
    obtain ⟨y, hy, p, hp, hd, big⟩ := h1 b c d hb hc (by omega) (by omega)
    haveI : Fact p.Prime := ⟨hp⟩
    have hy0 : y ≠ 0 := by have := (mem_Icc.mp hy).1; omega
    have hv : 1 ≤ padicValNat p y :=
      (padicValNat_dvd_iff_le hy0).mp (by simpa using hd)
    have bound := smooth y hy p hp
    have le : p ^ 1 ≤ p ^ padicValNat p y := Nat.pow_le_pow_right hp.pos hv
    rw [pow_one] at le
    omega
  obtain ⟨p, hp, high, top, miss⟩ := h2 b c d hb hc hcd short smooth
  have start := lower_start ha hab hb hc hcd hl hs
  have ap : a ≤ p := by omega
  have bp : b < 2 * p := by omega
  obtain ⟨y, hy, hd⟩ := E288R3H2D.band_prime_covered hp
    (a := a) (b := b) (c := c) (d := d) (N := N) ⟨ha, hab, hbc, hcd, hs⟩ ap top bp
  exfalso
  apply miss y hy
  exact E288R3H2D.matched_square hp (a := a) (b := b) (c := c) (d := d) (N := N)
    ⟨ha, hab, hbc, hcd, hs⟩ ap top bp hy hd
    (fun _ hz hz' => Erdos288.NL5.uniq_of_short hz hy (by omega) hz' hd)

end OMA.R_Erdos288_erdos_288_R3_H2_R2_H2_R1
