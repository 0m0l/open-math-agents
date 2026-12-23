import OMAStatements.S_oeis_a090534

-- Credit: @TheBeems
-- Uses: #537387, #2726483
namespace OMA.R_oeis_a090534_R1

open OMA.S_oeis_a090534

private theorem card_nonprime_prime_powers_le
    (m : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, x < 10 ^ (3 * m) ∧ x % 4 = 3 ∧
      ¬ Nat.Prime x ∧ ∃ p e : ℕ, Nat.Prime p ∧ 1 ≤ e ∧ p ^ e = x) :
    S.card ≤ 10 ^ m * (12 * m) := by
  let R := (Finset.range (10 ^ m)).product (Finset.range (12 * m))
  let f : ℕ × ℕ → ℕ := fun pe => pe.1 ^ pe.2
  have hsub : S ⊆ R.image f := by
    intro x hx
    obtain ⟨hsize, hmod, hnprime, p, e, hp, he, rfl⟩ := hS x hx
    have hne1 : e ≠ 1 := by
      intro he1
      apply hnprime
      simpa [he1] using hp
    have hne2 : e ≠ 2 := by
      intro he2
      have hsq : (p * p) % 4 = 3 := by
        simpa [he2, pow_two] using hmod
      rw [Nat.mul_mod p p 4] at hsq
      have hr : p % 4 < 4 := Nat.mod_lt p (by decide)
      generalize p % 4 = r at hr hsq
      interval_cases r <;> norm_num at hsq
    have he3 : 3 ≤ e := by omega
    have hp2 : 2 ≤ p := hp.two_le
    have hp_pos : 0 < p := by omega
    have hp_bound : p < 10 ^ m := by
      by_contra! hlarge
      have hle : 10 ^ (3 * m) ≤ p ^ e := calc
        10 ^ (3 * m) = (10 ^ m) ^ 3 := by
          rw [← pow_mul, Nat.mul_comm m 3]
        _ ≤ p ^ 3 := Nat.pow_le_pow_left hlarge _
        _ ≤ p ^ e := Nat.pow_le_pow_right hp_pos he3
      exact (Nat.not_lt_of_ge hle) hsize
    have he_bound : e < 12 * m := by
      by_contra! hlarge
      have hle : 10 ^ (3 * m) ≤ p ^ e := calc
        10 ^ (3 * m) ≤ (2 ^ 4 : ℕ) ^ (3 * m) :=
          Nat.pow_le_pow_left (by decide) _
        _ = 2 ^ (12 * m) := by
          rw [← pow_mul, ← Nat.mul_assoc]
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) hlarge
        _ ≤ p ^ e := Nat.pow_le_pow_left hp2 _
      exact (Nat.not_lt_of_ge hle) hsize
    apply Finset.mem_image.mpr
    refine ⟨(p, e), ?_, rfl⟩
    change (p, e) ∈ (Finset.range (10 ^ m)).product (Finset.range (12 * m))
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hp_bound, Finset.mem_range.mpr he_bound⟩
  calc
    S.card ≤ (R.image f).card := Finset.card_le_card hsub
    _ ≤ R.card := Finset.card_image_le
    _ = 10 ^ m * (12 * m) := by simp [R]

-- Growth of the regular language. Six-step loops from 1 to 1 give 148 choices.
def H1 : Prop :=
  ∃ T : ℕ, ∀ m : ℕ, T ≤ m → ∃ A : Finset ℕ,
    (∀ x ∈ A, x < 10 ^ (3 * m) ∧ x % 4 = 3 ∧
        (Nat.digits 10 x).reverse.length = 3 * m ∧
        ∀ i : ℕ, i + 1 < 3 * m →
          Nat.Prime (10 * (Nat.digits 10 x).reverse.getD i 0 +
            (Nat.digits 10 x).reverse.getD (i + 1) 0)) ∧
    m ^ 2 * (10 ^ m * (12 * m)) < A.card

-- At unbounded lengths at least a 1/m^2 fraction are prime powers.
-- Quantify over all finite subsets A to avoid fixing an enumeration.
def H2 : Prop :=
  ∀ B : ℕ, ∃ m : ℕ, B < m ∧ ∃ S : Finset ℕ,
    (∀ x ∈ S, (x < 10 ^ (3 * m) ∧ x % 4 = 3 ∧
        (Nat.digits 10 x).reverse.length = 3 * m ∧
        ∀ i : ℕ, i + 1 < 3 * m →
          Nat.Prime (10 * (Nat.digits 10 x).reverse.getD i 0 +
            (Nat.digits 10 x).reverse.getD (i + 1) 0)) ∧
        ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ p ^ e = x) ∧
    ∀ A : Finset ℕ, (∀ x ∈ A, x < 10 ^ (3 * m) ∧ x % 4 = 3 ∧
        (Nat.digits 10 x).reverse.length = 3 * m ∧
        ∀ i : ℕ, i + 1 < 3 * m →
          Nat.Prime (10 * (Nat.digits 10 x).reverse.getD i 0 +
            (Nat.digits 10 x).reverse.getD (i + 1) 0)) →
      A.card ≤ m ^ 2 * S.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a090534.main := by
  intro h1 h2 hfin
  obtain ⟨B, hb⟩ := hfin.bddAbove
  obtain ⟨T, ht⟩ := h1
  obtain ⟨m, hm, S, hs, hd⟩ := h2 (B + T)
  obtain ⟨A, ha, hlarge⟩ := ht m (by omega)
  have hsmall : S.card ≤ 10 ^ m * (12 * m) := by
    apply card_nonprime_prime_powers_le
    intro x hx
    obtain ⟨⟨hl, hr, hlen, hw⟩, hpow⟩ := hs x hx
    refine ⟨hl, hr, ?_, hpow⟩
    intro hp
    have hu : 3 * m ≤ B :=
      hb (show 3 * m ∈ {n : ℕ | 2 ≤ n ∧ ∃ p : ℕ, isTwoDigitPrimeString n p} from
        ⟨by omega, x, hp, hlen, hw⟩)
    omega
  exact (not_lt_of_ge ((hd A ha).trans (Nat.mul_le_mul_left _ hsmall))) hlarge

end OMA.R_oeis_a090534_R1
