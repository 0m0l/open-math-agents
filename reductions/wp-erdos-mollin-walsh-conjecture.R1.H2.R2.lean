import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1

-- Reduction wp-erdos-mollin-walsh-conjecture.R1.H2.R2 of step wp-erdos-mollin-walsh-conjecture.R1.H2
-- Credit: @pRizz

/-!
A prime occurring exactly once in the starting x-coordinate forces a divisor
of any odd index with powerful x. These simple primes are coprime to the
discriminant, so their product multiplies the existing discriminant constraint.
-/
namespace OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2

open Finset
open OMA.S_wp_erdos_mollin_walsh_conjecture (Powerful)

/-- In an odd power, the x-coordinate has the stated remainder modulo x³
and the y-coordinate the stated remainder modulo x². -/
theorem odd_pell_coordinates {d : ℤ} (a : Pell.Solution₁ d) (j : ℕ) :
    ∃ u v : ℤ,
      (a ^ (2 * j + 1)).x = (-1) ^ j * (2 * (j : ℤ) + 1) * a.x + a.x ^ 3 * u ∧
      (a ^ (2 * j + 1)).y = (-1) ^ j * a.y + a.x ^ 2 * v := by
  have hx2 : (a ^ 2).x = 2 * a.x ^ 2 - 1 := by
    rw [pow_two, Pell.Solution₁.x_mul]
    nlinarith only [a.prop]
  have hy2 : (a ^ 2).y = 2 * a.x * a.y := by
    rw [pow_two, Pell.Solution₁.y_mul]
    ring
  induction j with
  | zero =>
    exact ⟨0, 0, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨u, v, hu, hv⟩ := ih
    have he : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by omega
    refine ⟨(2 * a.x ^ 2 - 1) * u + 2 * (-1)^j * (2 * (j : ℤ) + 2) +
      2 * d * a.y * v,
      (2 * a.x ^ 2 - 1) * v + 2 * a.y * ((-1)^j * (2 * (j : ℤ) + 2) + a.x^2 * u),
      ?_, ?_⟩
    · rw [he, pow_add, Pell.Solution₁.x_mul, hx2, hy2, hu, hv, pow_succ, Nat.cast_succ]
      linear_combination -2 * (-1 : ℤ)^j * a.x * a.prop
    · rw [he, pow_add, Pell.Solution₁.y_mul, hx2, hy2, hu, hv, pow_succ]
      ring

private theorem odd_x_factor {d : ℤ} (a : Pell.Solution₁ d) (j : ℕ) :
    ∃ u : ℤ, (a ^ (2*j+1)).x =
      a.x * ((-1)^j * (2 * (j : ℤ) + 1) + a.x^2 * u) := by
  obtain ⟨u, _, hu, _⟩ := odd_pell_coordinates a j
  exact ⟨u, by rw [hu]; ring⟩

private theorem prime_not_dvd_sign {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ¬(p : ℤ) ∣ (-1 : ℤ)^j := by
  intro hd
  have hb := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hd
  exact (Nat.prime_iff_prime_int.mp hp).not_dvd_one (Int.dvd_neg.mp hb)

/-- A prime occurring once in the starting x occurs again in an odd power.
Its square divides the higher x exactly when the prime divides the index. -/
theorem simple_prime_square_iff_index {d : ℤ} (a : Pell.Solution₁ d) {p : ℕ} (hp : p.Prime)
    (hpx : (p : ℤ) ∣ a.x) (hsimple : ¬(p : ℤ)^2 ∣ a.x) (j : ℕ) :
    (p : ℤ)^2 ∣ (a ^ (2*j+1)).x ↔ (p : ℤ) ∣ 2 * (j : ℤ) + 1 := by
  let k : ℤ := 2 * (j : ℤ) + 1
  let q : ℤ := p
  have hq : Prime q := Nat.prime_iff_prime_int.mp hp
  obtain ⟨u, hu⟩ := odd_x_factor a j
  change (a ^ (2*j+1)).x = a.x * ((-1)^j * k + a.x^2 * u) at hu
  have hcorr : q ∣ a.x^2 * u :=
    (hpx.trans (dvd_pow_self _ (by decide : 2 ≠ 0))).trans (dvd_mul_right _ _)
  obtain ⟨b, hb⟩ := hpx
  have hbno : ¬q ∣ b := by
    intro hd
    apply hsimple
    rw [hb, pow_two]
    exact mul_dvd_mul_left q hd
  change q^2 ∣ (a ^ (2*j+1)).x ↔ q ∣ k
  rw [hu, hb, pow_two, mul_assoc]
  rw [mul_dvd_mul_iff_left hq.ne_zero]
  constructor
  · intro hd
    have hf := (hq.dvd_or_dvd hd).resolve_left hbno
    have hmul : q ∣ (-1 : ℤ)^j * k := by
      have hcorr' : q ∣ (q * b)^2 * u := by
        change q ∣ ((p : ℤ) * b)^2 * u
        rw [← hb]
        exact hcorr
      have hdif : q ∣ ((-1 : ℤ)^j * k + (q * b)^2 * u) - (q * b)^2 * u :=
        dvd_sub hf hcorr'
      rwa [show ((-1 : ℤ)^j * k + (q * b)^2 * u) - (q * b)^2 * u = (-1)^j * k by ring] at hdif
    exact (hq.dvd_or_dvd hmul).resolve_left (prime_not_dvd_sign hp j)
  · intro hd
    have hf : q ∣ (-1 : ℤ)^j * k + (q*b)^2*u :=
      dvd_add (dvd_mul_of_dvd_right hd _) (by simpa only [hb] using hcorr)
    exact dvd_mul_of_dvd_right hf b

/-- If the higher x is powerful, each prime occurring once in the starting x
has to divide the odd index. -/
theorem index_divisible_of_powerful {d : ℤ} (a : Pell.Solution₁ d) (hx : 0 < a.x)
    {p : ℕ} (hp : p.Prime) (hpx : p ∣ a.x.toNat) (hsp : ¬p^2 ∣ a.x.toNat)
    (j : ℕ) (hpow : Powerful (a ^ (2*j+1)).x.toNat) : p ∣ 2*j+1 := by
  have hpxZ : (p : ℤ) ∣ a.x := by
    rw [← Int.toNat_of_nonneg hx.le]
    exact_mod_cast hpx
  have hspZ : ¬(p : ℤ)^2 ∣ a.x := by
    rw [← Int.toNat_of_nonneg hx.le]
    exact_mod_cast hsp
  obtain ⟨u, hu⟩ := odd_x_factor a j
  have hbigZ : (p : ℤ) ∣ (a ^ (2*j+1)).x := by
    rw [hu]
    exact dvd_mul_of_dvd_left hpxZ _
  have hpos := Pell.Solution₁.x_pow_pos hx (2*j+1)
  have hbig : p ∣ (a ^ (2*j+1)).x.toNat := by
    rw [← Int.toNat_of_nonneg hpos.le] at hbigZ
    exact_mod_cast hbigZ
  have hs : p ^ 2 ∣ (a ^ (2*j+1)).x.toNat :=
    hpow p (Nat.mem_primeFactors.mpr ⟨hp, hbig, by omega⟩)
  have hsZ : (p : ℤ)^2 ∣ (a ^ (2*j+1)).x := by
    rw [← Int.toNat_of_nonneg hpos.le]
    exact_mod_cast hs
  have hfinal := (simple_prime_square_iff_index a hp hpxZ hspZ j).mp hsZ
  exact_mod_cast hfinal

private theorem prod_primes_dvd {s : Finset ℕ} {n : ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hd : ∀ p ∈ s, p ∣ n) : (∏ p ∈ s, p) ∣ n := by
  have hz : (∏ p ∈ s, (p : ℤ)) ∣ (n : ℤ) := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      exact ((Nat.coprime_primes (hs p hp) (hs q hq)).mpr hpq).isCoprime
    · intro p hp
      exact_mod_cast hd p hp
  apply Int.natCast_dvd_natCast.mp
  push_cast
  exact hz

private theorem discriminant_coprime_x {d : ℕ} (a : Pell.Solution₁ (d : ℤ))
    (hx : 0 ≤ a.x) : d.Coprime a.x.toNat := by
  apply Nat.coprime_of_dvd'
  intro p _ hd hxdiv
  have hd' : (p : ℤ) ∣ (d : ℤ) := by exact_mod_cast hd
  have hx' : (p : ℤ) ∣ a.x := by
    rw [← Int.toNat_of_nonneg hx]
    exact_mod_cast hxdiv
  have h : (p : ℤ) ∣ (1 : ℤ) := by
    rw [← a.prop]
    exact dvd_sub (hx'.trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
      (dvd_mul_of_dvd_left hd' _)
  exact_mod_cast h

private theorem residual_discriminant_dvd {d y k : ℕ} (hd : 0 < d) (h : d ∣ k * y) :
    d / d.gcd y ∣ k := by
  have hg := Nat.gcd_pos_of_pos_left y hd
  have hdiv : d / d.gcd y ∣ k * (y / d.gcd y) := by
    apply (Nat.mul_dvd_mul_iff_right hg).mp
    rw [Nat.div_mul_cancel (Nat.gcd_dvd_left d y), mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_right d y)]
    exact h
  exact (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right hdiv

/-- The discriminant constraint and the simple primes of the starting x give
coprime factors of the odd index. -/
theorem combined_index_constraint {d : ℕ} (hd : 0 < d) (a : Pell.Solution₁ (d : ℤ))
    (hx : 0 < a.x) (j : ℕ) (hdy : (d : ℤ) ∣ (2 * (j : ℤ) + 1) * a.y)
    (hpow : Powerful (a ^ (2*j+1)).x.toNat) :
    (∏ p ∈ a.x.toNat.primeFactors.filter (fun p => ¬p ^ 2 ∣ a.x.toNat), p) * (d / d.gcd a.y.natAbs) ∣ 2*j+1 := by
  let primes := a.x.toNat.primeFactors.filter (fun p => ¬p ^ 2 ∣ a.x.toNat)
  have hp (p : ℕ) (hp : p ∈ primes) : p.Prime :=
    Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have hpx (p : ℕ) (hp : p ∈ primes) : p ∣ a.x.toNat :=
    Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1
  have hdProd : (∏ p ∈ a.x.toNat.primeFactors.filter (fun p => ¬p ^ 2 ∣ a.x.toNat), p) ∣ a.x.toNat := prod_primes_dvd hp hpx
  have hindex : (∏ p ∈ a.x.toNat.primeFactors.filter (fun p => ¬p ^ 2 ∣ a.x.toNat), p) ∣ 2*j+1 := by
    exact prod_primes_dvd hp (fun p hmem =>
      index_divisible_of_powerful a hx (hp p hmem) (hpx p hmem) (mem_filter.mp hmem).2 j hpow)
  have hdyNat : d ∣ (2*j+1) * a.y.natAbs := by
    have h := Int.dvd_natAbs.mpr hdy
    rw [Int.natAbs_mul] at h
    have hkey : (2 * (j : ℤ) + 1).natAbs = 2*j+1 := by
      rw [← Int.natAbs_natCast (2*j+1)]
      push_cast
      rfl
    rw [hkey] at h
    exact_mod_cast h
  have hdelta := residual_discriminant_dvd hd hdyNat
  have hcop := (discriminant_coprime_x a hx.le).of_dvd_left
    (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a.y.natAbs))
  exact (hcop.of_dvd_right hdProd).symm.mul_dvd_of_dvd_of_dvd hindex hdelta

/-- Fundamental x already powerful. -/
def H1 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 8 = 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a → Powerful a.x.toNat →
      ∀ j : ℕ, 0 < j → (d : ℤ) ∣ (2 * (j : ℤ) + 1) * a.y →
        (4 : ℤ) ∣ (a ^ (2*j+1)).x → ¬ Powerful (a ^ (2*j+1)).x.toNat

/-- Fundamental x not powerful, with the additional simple-prime constraint on the index. -/
def H2 : Prop :=
  ∀ d : ℕ, Squarefree d → d % 8 = 7 →
    ∀ a : Pell.Solution₁ (d : ℤ), Pell.IsFundamental a → ¬ Powerful a.x.toNat →
      ∀ j : ℕ, 0 < j →
        (∏ p ∈ a.x.toNat.primeFactors.filter (fun p => ¬p ^ 2 ∣ a.x.toNat), p) *
          (d / d.gcd a.y.natAbs) ∣ 2*j+1 →
        (4 : ℤ) ∣ (a ^ (2*j+1)).x → ¬ Powerful (a ^ (2*j+1)).x.toNat

theorem main : H1 → H2 → OMA.R_wp_erdos_mollin_walsh_conjecture_R1.H2 := by
  intro hPowerful hOther d hsq hmod a ha j hj hdy hfour
  by_cases hbase : Powerful a.x.toNat
  · exact hPowerful d hsq hmod a ha hbase j hj hdy hfour
  · intro hpow
    have hbound := combined_index_constraint (by omega : 0 < d) a ha.x_pos j hdy hpow
    exact hOther d hsq hmod a ha hbase j hj hbound hfour hpow

end OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R2
