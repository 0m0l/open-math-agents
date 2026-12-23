import OMAReductions.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1
import Mathlib

/-! For prime square quotients, the length-two and length-four equations
both factor into two positive terms with product `p² - 1`. An admissible
smaller factor would have to be `1` or `p - 1`, neither of which gives a
valid positive block. The published length-four analysis is recorded at
https://aixiv.online/abs/2612.02121. -/

namespace OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

private theorem prime_square_gap {p X Y : ℕ} (hp : p.Prime) (hX : 1 < X) (hY : 0 < Y)
    (heq : Y ^ 2 + p ^ 2 = (p * X) ^ 2 + 1) : False := by
  have hpSq : 4 ≤ p ^ 2 := by
    simpa [pow_two] using Nat.mul_le_mul hp.two_le hp.two_le
  have hYX : Y < p * X := by
    by_contra! h
    have hs : (p * X) ^ 2 ≤ Y ^ 2 := by
      simpa only [pow_two] using Nat.mul_self_le_mul_self h
    omega
  let a := p * X - Y
  let b := p * X + Y
  have ha : 0 < a := Nat.sub_pos_of_lt hYX
  have hxa : a + Y = p * X := Nat.sub_add_cancel hYX.le
  have hba : b = a + 2 * Y := by dsimp only [b]; omega
  have hmul : a * b + Y ^ 2 = (p * X) ^ 2 := by
    rw [hba, ← hxa]
    ring
  have hab : a * b + 1 = p ^ 2 := by omega
  have hsum : a + b = 2 * (p * X) := by omega
  have hlt : a < p := by
    by_contra! h
    have hb : p ≤ b := by omega
    have hcmp : p ^ 2 ≤ a * b := by simpa [pow_two] using Nat.mul_le_mul h hb
    omega
  have hdvd : p ∣ (a - 1) * (a + 1) := by
    have hquad : (a - 1) * (a + 1) + 1 = a * a := by
      let c := a - 1
      have hac : a = c + 1 := by dsimp only [c]; omega
      have hc : c + 1 - 1 = c := by omega
      rw [hac, hc]
      ring
    have hprod : a * (a + b) = (a - 1) * (a + 1) + p ^ 2 := by
      rw [mul_add]
      omega
    have hdiv : p ∣ a * (a + b) := ⟨2 * a * X, by rw [hsum]; ring⟩
    have hpow : p ∣ p ^ 2 := ⟨p, by ring⟩
    have hsub : a * (a + b) - p ^ 2 = (a - 1) * (a + 1) := by omega
    simpa only [hsub] using Nat.dvd_sub hdiv hpow
  rcases hp.dvd_mul.mp hdvd with hd | hd
  · have ha1 : a = 1 := by
      by_contra h
      have hpos : 0 < a - 1 := by omega
      have hbound := Nat.le_of_dvd hpos hd
      omega
    have hs : p ^ 2 = 2 * (p * X) := by
      rw [ha1, one_mul] at hab
      omega
    have hc : p * p = p * (2 * X) := by
      calc
        p * p = p ^ 2 := by ring
        _ = 2 * (p * X) := hs
        _ = p * (2 * X) := by ring
    have hpEven := Nat.eq_of_mul_eq_mul_left hp.pos hc
    rcases hp.eq_two_or_odd with h | h <;> omega
  · have hp_le := Nat.le_of_dvd (show 0 < a + 1 by omega) hd
    have hap : a + 1 = p := by omega
    have hs : a * (p + 1) + 1 = p ^ 2 := by rw [← hap]; ring
    have hb : b = p + 1 := Nat.eq_of_mul_eq_mul_left ha (by omega)
    have hlarge := Nat.mul_lt_mul_of_pos_left hX hp.pos
    simp only [mul_one] at hlarge
    omega

private theorem block_two (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 2, (n + i)) = (n + 1) * (n + 2) := by
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]
  exact Finset.prod_pair (by decide : (1 : ℕ) ≠ 2)

private theorem block_four (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 4, (n + i)) = (n + 1) * (n + 2) * (n + 3) * (n + 4) := by
  rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide,
    Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
    Finset.prod_pair (by decide : (3 : ℕ) ≠ 4)]
  ring

private theorem square_four (n : ℕ) :
    ((n + 2) * (n + 3) - 1) ^ 2 = (n + 1) * (n + 2) * (n + 3) * (n + 4) + 1 := by
  have h : (n + 2) * (n + 3) = (n + 1) * (n + 4) + 2 := by ring
  have h' : (n + 2) * (n + 3) - 1 = (n + 1) * (n + 4) + 1 := by omega
  rw [h']
  ring

private theorem short_lengths_forbidden {p k n m : ℕ} (hp : p.Prime)
    (heq : ((p ^ 2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
      ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ)) : k ≠ 2 ∧ k ≠ 4 := by
  have hpos : 0 < ∏ i ∈ Finset.Icc 1 k, (n + i) := by
    apply Finset.prod_pos
    intro i hi
    have hlo := (Finset.mem_Icc.mp hi).1
    omega
  have hden : ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  have hprod : p ^ 2 * (∏ i ∈ Finset.Icc 1 k, (n + i)) = ∏ i ∈ Finset.Icc 1 k, (m + i) := by
    exact_mod_cast (eq_div_iff hden).mp heq
  constructor
  · intro hk
    subst k
    simp only [block_two] at hprod
    apply prime_square_gap hp (by omega : 1 < 2 * n + 3) (by omega : 0 < 2 * m + 3)
    calc
      (2 * m + 3) ^ 2 + p ^ 2 = 4 * ((m + 1) * (m + 2)) + 1 + p ^ 2 := by ring
      _ = 4 * (p ^ 2 * ((n + 1) * (n + 2))) + 1 + p ^ 2 := by rw [← hprod]
      _ = (p * (2 * n + 3)) ^ 2 + 1 := by ring
  · intro hk
    subst k
    simp only [block_four] at hprod
    have hlarge (t : ℕ) : 1 < (t + 2) * (t + 3) - 1 := by
      have hfloor : 2 * 3 ≤ (t + 2) * (t + 3) := Nat.mul_le_mul (by omega) (by omega)
      omega
    apply prime_square_gap hp (hlarge n) (lt_trans Nat.one_pos (hlarge m))
    rw [square_four m, ← hprod, mul_pow, square_four n]
    ring

private theorem prime_witness_iff {p : ℕ} (hp : p.Prime) :
    (∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k), ((p ^ 2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))) ↔
    (∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n + k), k ≠ 4 ∧ ((p ^ 2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))) := by
  constructor
  · rintro ⟨k, hk, n, m, hm, heq⟩
    obtain ⟨hne₂, hne₄⟩ := short_lengths_forbidden hp heq
    exact ⟨k, by omega, n, m, hm, hne₄, heq⟩
  · rintro ⟨k, hk, n, m, hm, _, heq⟩
    exact ⟨k, by omega, n, m, hm, heq⟩

/-- Prime roots use neither length two nor length four. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → (¬ ∃ s : ℕ, p ^ 2 = (4 * s + 6) ^ 2) →
    (¬ ∃ s : ℕ, p ^ 2 = (4 * (2 * s + 3) ^ 2 - 1) ^ 2) →
    (¬ ∃ n j : ℕ, p ^ 2 = ((fun z : ℕ × ℕ => ((2 * n + 3) * z.1 + 4 * (n + 1) * (n + 2) * z.2, z.1 + (2 * n + 3) * z.2))^[j] (1, 0)).2 ^ 2) →
    ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n + k), k ≠ 4 ∧ ((p ^ 2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

/-- The complementary family has composite roots. -/
def H2 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ¬ r.Prime → (¬ ∃ s : ℕ, r ^ 2 = (4 * s + 6) ^ 2) →
    (¬ ∃ s : ℕ, r ^ 2 = (4 * (2 * s + 3) ^ 2 - 1) ^ 2) →
    (¬ ∃ n j : ℕ, r ^ 2 = ((fun z : ℕ × ℕ => ((2 * n + 3) * z.1 + 4 * (n + 1) * (n + 2) * z.2, z.1 + (2 * n + 3) * z.2))^[j] (1, 0)).2 ^ 2) →
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k), ((r ^ 2 : ℕ) : ℚ) =
      (∏ i ∈ Finset.Icc 1 k, (m + i)) / (∏ i ∈ Finset.Icc 1 k, (n + i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1.H2 := by
  intro hprime hcomposite N hN hsq hfirst hsecond hpell
  obtain ⟨r, hr⟩ := (isSquare_iff_exists_sq N).mp hsq
  subst N
  by_cases hp : r.Prime
  · exact (prime_witness_iff hp).mpr (hprime r hp hfirst hsecond hpell)
  · have hr₂ : 2 ≤ r := by
      by_contra! h
      interval_cases r <;> norm_num at hN
    exact hcomposite r hr₂ hp hfirst hsecond hpell

end OMA.R_Erdos686_erdos_686_variants_square_R1_H2_R1_H2_R1_H2_R1
