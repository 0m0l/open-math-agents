import OMAReductions.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1

-- Reduction Erdos931.erdos_931.variants.exists_prime.R2.H2.R1.H2.R1 of step Erdos931.erdos_931.variants.exists_prime.R2.H2.R1.H2
-- Credit: @MacChan1203

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1_H2_R1

open Finset

/- Write e = m * p for a prime p and replace the base by its m-th power.
   At p = 2 the norm removes the outer power altogether. The two blocks
   then start at x² - 1 and x² - 1 + d, and smoothness is tested on 4xy.
   At odd primes the new base need not be fundamental. -/

def H1 : Prop :=
  ∀ d : ℕ, 38 < d → ∀ k₂ ∈ Icc 3 d,
    let S := insert 2 (∏ j ∈ Icc 0 k₂, (d - 1 + j)).primeFactors
    ∀ D : ℕ, D ∈ (∏ p ∈ S, p).divisors → ¬IsSquare (D : ℤ) →
      ∀ b : Pell.Solution₁ (D : ℤ), 2 ≤ b.x → 1 ≤ b.y →
        (4 * b.x * b.y).toNat.primeFactors ⊆ S →
        let n := b.x.toNat ^ 2 - 2
        d < n → ∀ k₁ ∈ Icc k₂ d,
          (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors =
            (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors →
          ∃ q ∈ Icc n (n + d), q.Prime

def H2 : Prop :=
  ∀ d : ℕ, 38 < d → ∀ k₂ ∈ Icc 3 d,
    let S := insert 2 (∏ j ∈ Icc 0 k₂, (d - 1 + j)).primeFactors
    ∀ D : ℕ, D ∈ (∏ p ∈ S, p).divisors → ¬IsSquare (D : ℤ) →
      ∀ b : Pell.Solution₁ (D : ℤ), 2 ≤ b.x → 1 ≤ b.y →
        ∀ p : ℕ, p.Prime → 2 < p →
          (2 * (b ^ p).y).toNat.primeFactors ⊆ S →
          let n := ((b ^ p).x.toNat - 3) / 2
          d < n → ∀ k₁ ∈ Icc k₂ d,
            (∏ i ∈ Icc 1 k₁, (n + i)).primeFactors =
              (∏ j ∈ Icc 1 k₂, (n + d + j)).primeFactors →
            ∃ q ∈ Icc n (n + d), q.Prime

private lemma positive_power {D : ℤ} (hd : 0 < D) (a : Pell.Solution₁ D)
    (hx : 2 ≤ a.x) (hy : 1 ≤ a.y) (m : ℕ) (hm : 0 < m) :
    2 ≤ (a ^ m).x ∧ 1 ≤ (a ^ m).y := by
  cases m with
  | zero => omega
  | succ n =>
    clear hm
    induction n with
    | zero => simpa using And.intro hx hy
    | succ n ih =>
      obtain ⟨ix, iy⟩ := ih
      rw [pow_succ a (n + 1), Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
      have ht := mul_nonneg (mul_nonneg hd.le (show 0 ≤ (a ^ (n + 1)).y by omega))
        (show 0 ≤ a.y by omega)
      constructor <;> nlinarith

private lemma square_start {D : ℤ} (b : Pell.Solution₁ D) (hx : 2 ≤ b.x) :
    ((b ^ 2).x.toNat - 3) / 2 = b.x.toNat ^ 2 - 2 := by
  have hnorm : b.x ^ 2 - D * b.y ^ 2 = 1 := b.prop
  have hcast : (b.x.toNat : ℤ) = b.x := Int.toNat_of_nonneg (by omega)
  have hsq : (b ^ 2).x = 2 * ((b.x.toNat ^ 2 : ℕ) : ℤ) - 1 := by
    rw [pow_two, Pell.Solution₁.x_mul, Nat.cast_pow, hcast]
    nlinarith
  omega

theorem main : H1 → H2 → OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1.H2 := by
  intro hsq hodd d hd k₂ hk
  dsimp only
  intro D hD hns u v hu hv hnorm e he
  let a : Pell.Solution₁ (D : ℤ) := Pell.Solution₁.mk (u : ℤ) (v : ℤ) hnorm
  have hpow (t : ℕ) : ((a ^ t : Pell.Solution₁ (D : ℤ)) : ℤ√(D : ℤ)) =
      (⟨(u : ℤ), (v : ℤ)⟩ : ℤ√(D : ℤ)) ^ t := by
    induction t with
    | zero => rfl
    | succ n ih =>
      change ((a ^ n : Pell.Solution₁ (D : ℤ)) : ℤ√(D : ℤ)) * (a : ℤ√(D : ℤ)) = _
      have ha : (a : ℤ√(D : ℤ)) = ⟨(u : ℤ), (v : ℤ)⟩ := rfl
      rw [ih, ha, pow_succ]
  obtain ⟨p, hp, hpe⟩ := Nat.exists_prime_and_dvd (show e ≠ 1 by omega)
  obtain ⟨m, hm⟩ := hpe
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, mul_zero] at hm
    omega)
  have hpos : 0 < D := Nat.pos_of_mem_divisors hD
  let b := a ^ m
  obtain ⟨hx, hy⟩ := positive_power (show (0 : ℤ) < D by exact_mod_cast hpos) a
    (by change 2 ≤ (u : ℤ); omega) (by change 1 ≤ (v : ℤ); omega) m hmpos
  have hbase : a ^ e = b ^ p := by
    rw [hm, mul_comm p m, pow_mul]
  rw [← hpow e, hbase]
  rcases eq_or_lt_of_le hp.two_le with h | h
  · subst p
    have hy2 : 2 * (b ^ 2).y = 4 * b.x * b.y := by
      rw [pow_two, Pell.Solution₁.y_mul]
      ring
    intro hs
    have hh := hsq d hd k₂ hk D hD hns b hx hy (by rw [← hy2]; exact hs)
    rw [← square_start b hx] at hh
    exact hh
  · exact hodd d hd k₂ hk D hD hns b hx hy p hp h

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R2_H2_R1_H2_R1
