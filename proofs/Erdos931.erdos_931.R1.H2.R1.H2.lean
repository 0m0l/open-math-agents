import OMAReductions.R_Erdos931_erdos_931_R1_H2_R1
import Mathlib

-- Step Erdos931.erdos_931.R1.H2.R1.H2

/-!
Stormer's theorem (1897) in block form: for k >= 3 and a finite set S, only finitely many n have
the product (n+1)(n+2)...(n+k) with prime support exactly S.

Plan of the proof.
* `pow_form`: for a solution (x, y) of the Pell equation X^2 - d Y^2 = 1 and m = d y^2, the n-th
  power (x_n, y_n) satisfies y_n = y c with x c = n x^n (mod m) and
  6 x^3 c = 6 n x^(n+2) + n (n-1) (n-2) x^n m (mod m^2). Plain induction on n.
* `stormer` (Stormer's lemma): if a is the fundamental solution and k >= 2, some prime of the
  second coordinate of a^k does not divide d. Otherwise a prime q of the cofactor c divides k and
  d; with b = a^(k/q) the cofactor c' of b^q is a power of q, at least 2^q - 1 > q, so q^2
  divides c'. For q = 2, c' = 2 x; for q = 3, c' = (2x-1)(2x+1); for q >= 5 the second order
  congruence gives q | 6 x^(q+2). Each contradicts gcd(x, d) = 1 or x >= 2.
* `finite_blocks`: X = 2n+3 has X^2 - 1 = 4 (n+1)(n+2) = s t^2 with s squarefree. With r the
  radical of t, D = s r^2 and y = t / r, the pair (X, y) solves the Pell equation for D and every
  prime of y divides D, so it is the fundamental solution. D divides (prod S)^3, so n lies in a
  finite union of sets with at most one element.
No table, no kernel computation.
-/

namespace Erdos931Stormer

open Pell

/-- First and second order shape of the powers of a Pell solution, with `m = d * y ^ 2`. -/
theorem pow_form {d : ℤ} (b : Solution₁ d) (n : ℕ) :
    ∃ c T W U V : ℤ, (b ^ n).y = b.y * c ∧ (b ^ n).x = b.x ^ n + d * b.y ^ 2 * T ∧
      b.x * c = n * b.x ^ n + d * b.y ^ 2 * W ∧
      6 * b.x ^ 3 * (b ^ n).x = 6 * b.x ^ (n + 3) + 3 * n * (n - 1) * b.x ^ (n + 1) * (d * b.y ^ 2)
        + (d * b.y ^ 2) ^ 2 * U ∧
      6 * b.x ^ 3 * c = 6 * n * b.x ^ (n + 2) + n * (n - 1) * (n - 2) * b.x ^ n * (d * b.y ^ 2)
        + (d * b.y ^ 2) ^ 2 * V := by
  induction n with
  | zero => exact ⟨0, 0, 0, 0, 0, by simp, by simp, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨c, T, W, U, V, h1, h2, h3, h4, h5⟩ := ih
    have ex : (b ^ (n + 1)).x = (b ^ n).x * b.x + d * ((b ^ n).y * b.y) := by
      rw [pow_succ, Solution₁.x_mul]
    have ey : (b ^ (n + 1)).y = (b ^ n).x * b.y + (b ^ n).y * b.x := by
      rw [pow_succ, Solution₁.y_mul]
    refine ⟨(b ^ n).x + c * b.x, b.x * T + c, b.x * (T + W),
      b.x * U + (d * b.y ^ 2) * V + n * (n - 1) * (n - 2) * b.x ^ n, b.x * V + U, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ey]; linear_combination b.x * h1
    · rw [ex]; linear_combination b.x * h2 + d * b.y * h1
    · push_cast; linear_combination b.x * h2 + b.x * h3
    · rw [ex]; push_cast
      linear_combination b.x * h4 + (d * b.y ^ 2) * h5 + 6 * b.x ^ 3 * d * b.y * h1
    · push_cast; linear_combination h4 + b.x * h5

theorem y_pow_ge {d : ℤ} (b : Solution₁ d) (hx : 2 ≤ b.x) (hy : 0 < b.y) (n : ℕ) :
    (2 ^ n - 1) * b.y ≤ (b ^ n).y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hxp : 0 < (b ^ n).x := Solution₁.x_pow_pos (by linarith) n
    have h2n : (1 : ℤ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h0 : 0 ≤ (b ^ n).y := le_trans (mul_nonneg (by linarith) hy.le) ih
    have h1 : b.y ≤ (b ^ n).x * b.y := by nlinarith
    have h2 : (b ^ n).y * 2 ≤ (b ^ n).y * b.x := by nlinarith
    have ey : (b ^ (n + 1)).y = (b ^ n).x * b.y + (b ^ n).y * b.x := by
      rw [pow_succ, Solution₁.y_mul]
    rw [ey, pow_succ]
    nlinarith

theorem not_dvd_x {d : ℤ} (b : Solution₁ d) {q : ℤ} (hq : Prime q) (hqd : q ∣ d) : ¬ q ∣ b.x := by
  intro h
  have h1 : q ∣ 1 := by
    rw [← b.prop]
    exact dvd_sub (dvd_pow h two_ne_zero) (hqd.mul_right _)
  exact hq.not_isUnit (isUnit_of_dvd_one h1)

theorem two_pow_ge (n : ℕ) (h : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [pow_succ]; omega

/-- Stormer's lemma: a proper power of the fundamental solution has a prime in its second
coordinate that does not divide `d`. -/
theorem stormer {d : ℤ} {a : Solution₁ d} (ha : IsFundamental a) (k : ℕ) (hk : 2 ≤ k)
    (hp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (a ^ k).y → (p : ℤ) ∣ d) : False := by
  have hx1 : 1 < a.x := ha.1
  have hy1 : 0 < a.y := ha.2.1
  have hd : 0 < d := ha.d_pos
  obtain ⟨c, T, W, U, V, h1, h2, h3, h4, h5⟩ := pow_form a k
  have hg := y_pow_ge a (by linarith) hy1 k
  have h4k : (4 : ℤ) ≤ 2 ^ k := by
    calc (4 : ℤ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk
  have hc : 2 ≤ c := by
    by_contra hcon
    have : c ≤ 1 := by omega
    rw [h1] at hg
    nlinarith
  obtain ⟨q, hq, hqc⟩ := Nat.exists_prime_and_dvd (show c.natAbs ≠ 1 by omega)
  have hqc' : (q : ℤ) ∣ c := Int.natCast_dvd.mpr hqc
  have hqd : (q : ℤ) ∣ d := hp q hq (h1 ▸ hqc'.mul_left _)
  have hqP : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
  have hqk : q ∣ k := by
    have h6 : (q : ℤ) ∣ (k : ℤ) * a.x ^ k := by
      have e : (k : ℤ) * a.x ^ k = a.x * c - d * a.y ^ 2 * W := by linarith
      rw [e]
      exact dvd_sub (hqc'.mul_left _) ((hqd.mul_right _).mul_right _)
    rcases hqP.dvd_or_dvd h6 with h | h
    · exact Int.natCast_dvd_natCast.mp h
    · exact absurd (hqP.dvd_of_dvd_pow h) (not_dvd_x a hqP hqd)
  obtain ⟨j, rfl⟩ := hqk
  have hj : j ≠ 0 := by rintro rfl; omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  set b := a ^ (i + 1) with hb
  have hbq : a ^ (q * (i + 1)) = b ^ q := by rw [hb, ← pow_mul, mul_comm]
  have hbx0 : 0 < b.x := Solution₁.x_pow_pos (by linarith) _
  have hby : 0 < b.y := Solution₁.y_pow_succ_pos (by linarith) hy1 i
  have hbx : 2 ≤ b.x := by
    have := b.prop_x
    by_contra hcon
    have h01 : b.x = 1 := by omega
    rw [h01] at this
    have : 0 < d * b.y ^ 2 := by positivity
    linarith
  rw [hbq] at hp
  obtain ⟨c', T', W', U', V', g1, g2, g3, g4, g5⟩ := pow_form b q
  have hg' := y_pow_ge b hbx hby q
  have hq2 : 2 ≤ q := hq.two_le
  have hc'ge : (2 : ℤ) ^ q - 1 ≤ c' := by
    rw [g1] at hg'
    have : ((2 : ℤ) ^ q - 1) * b.y ≤ c' * b.y := by linarith
    exact le_of_mul_le_mul_right this hby
  have h2q : ((q : ℤ) + 2) ≤ 2 ^ q := by exact_mod_cast two_pow_ge q hq2
  have hc'pos : 0 < c' := by linarith
  have honly : ∀ {p : ℕ}, p.Prime → p ∣ c'.natAbs → p = q := by
    intro p hpp hpc
    have hpc' : (p : ℤ) ∣ c' := Int.natCast_dvd.mpr hpc
    have hpd : (p : ℤ) ∣ d := hp p hpp (g1 ▸ hpc'.mul_left _)
    have hpP : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have h6 : (p : ℤ) ∣ (q : ℤ) * b.x ^ q := by
      have e : (q : ℤ) * b.x ^ q = b.x * c' - d * b.y ^ 2 * W' := by linarith
      rw [e]
      exact dvd_sub (hpc'.mul_left _) ((hpd.mul_right _).mul_right _)
    rcases hpP.dvd_or_dvd h6 with h | h
    · exact (Nat.prime_dvd_prime_iff_eq hpp hq).mp (Int.natCast_dvd_natCast.mp h)
    · exact absurd (hpP.dvd_of_dvd_pow h) (not_dvd_x b hpP hpd)
  have hpow := Nat.eq_prime_pow_of_unique_prime_dvd (show c'.natAbs ≠ 0 by omega) honly
  set s := c'.natAbs.primeFactorsList.length
  have hc's : c' = (q : ℤ) ^ s := by
    have : (c'.natAbs : ℤ) = c' := Int.natAbs_of_nonneg hc'pos.le
    rw [← this, hpow]; push_cast; rfl
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hs2 : 2 ≤ s := by
    by_contra hcon
    have : s = 0 ∨ s = 1 := by omega
    rcases this with h | h
    · rw [h, pow_zero] at hc's; linarith
    · rw [h, pow_one] at hc's; linarith
  obtain ⟨f, hf⟩ : (q : ℤ) ^ 2 ∣ c' := hc's ▸ pow_dvd_pow _ hs2
  have hnx : ¬ (q : ℤ) ∣ b.x := not_dvd_x b hqP hqd
  by_cases hq2' : q = 2
  · -- c' = 2 x
    subst hq2'
    have e2 : (b ^ 2).y = b.y * (2 * b.x) := by rw [pow_two, Solution₁.y_mul]; ring
    have : c' = 2 * b.x := by
      have := g1.symm.trans e2
      exact mul_left_cancel₀ hby.ne' this
    apply hnx
    have h7 : ((2 : ℕ) : ℤ) * b.x = ((2 : ℕ) : ℤ) * (((2 : ℕ) : ℤ) * f) := by
      push_cast; rw [← this, hf]; ring
    exact ⟨f, mul_left_cancel₀ hq0 h7⟩
  by_cases hq3 : q = 3
  · subst hq3
    have e3 : (b ^ 3).y = b.y * (4 * b.x ^ 2 - 1) := by
      have e2x : (b ^ 2).x = b.x * b.x + d * (b.y * b.y) := by rw [pow_two, Solution₁.x_mul]
      have e2y : (b ^ 2).y = b.x * b.y + b.y * b.x := by rw [pow_two, Solution₁.y_mul]
      have : (b ^ 3).y = (b ^ 2).x * b.y + (b ^ 2).y * b.x := by
        rw [pow_succ, Solution₁.y_mul]
      rw [this, e2x, e2y]
      linear_combination b.y * b.prop_y
    have hc4 : c' = 4 * b.x ^ 2 - 1 := mul_left_cancel₀ hby.ne' (g1.symm.trans e3)
    obtain ⟨X, hX⟩ : ∃ X : ℕ, b.x = X + 2 := ⟨(b.x - 2).toNat, by omega⟩
    have hnat : (2 * X + 3) * (2 * X + 5) = 3 ^ s := by
      have : ((2 * X + 3 : ℕ) : ℤ) * ((2 * X + 5 : ℕ) : ℤ) = ((3 ^ s : ℕ) : ℤ) := by
        push_cast
        have := hc's
        push_cast at this
        rw [← this, hc4, hX]; ring
      exact_mod_cast this
    obtain ⟨i1, -, hi1⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro _ hnat)
    obtain ⟨i2, -, hi2⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (Dvd.intro_left _ hnat)
    rcases i1 with _ | i1
    · simp at hi1
    rcases i2 with _ | i2
    · simp at hi2
    rw [pow_succ] at hi1 hi2
    omega
  · have hq5 : 5 ≤ q := by
      rcases Nat.lt_or_ge q 5 with h | h
      · interval_cases q <;> first | omega | exact absurd hq (by decide)
      · exact h
    obtain ⟨e, he⟩ := hqd
    have key : ∀ x y : ℤ, 6 * x ^ 3 * c' = 6 * q * x ^ (q + 2)
        + q * (q - 1) * (q - 2) * x ^ q * (d * y ^ 2) + (d * y ^ 2) ^ 2 * V' →
        (q : ℤ) ∣ 6 * x ^ (q + 2) := by
      intro x y g
      rw [he, hf] at g
      refine ⟨6 * x ^ 3 * f - ((q : ℤ) - 1) * ((q : ℤ) - 2) * x ^ q * e * y ^ 2
        - e ^ 2 * y ^ 4 * V', ?_⟩
      apply mul_left_cancel₀ hq0
      linear_combination -g
    have h8 := key b.x b.y g5
    rcases hqP.dvd_or_dvd h8 with h | h
    · have h6 : q ∣ 6 := by exact_mod_cast h
      have := Nat.le_of_dvd (by norm_num) h6
      interval_cases q <;> first | omega | exact absurd hq (by decide)
    · exact hnx (hqP.dvd_of_dvd_pow h)

/-- Stormer's theorem in block form: a block of at least three consecutive numbers with prescribed
prime support starts at one of finitely many places. -/
theorem finite_blocks (S : Finset ℕ) (k : ℕ) (hk : 3 ≤ k) :
    {n : ℕ | (∏ j ∈ Finset.Icc 1 k, (n + j)).primeFactors = S}.Finite := by
  set P := ∏ p ∈ S, p with hP
  let F : Set ℕ := ⋃ D ∈ ((P ^ 3).divisors : Set ℕ),
    {n | ∃ a : Solution₁ ((D : ℕ) : ℤ), IsFundamental a ∧ a.x = 2 * (n : ℤ) + 3}
  have hF : F.Finite := by
    refine Set.Finite.biUnion (Finset.finite_toSet _) (fun D _ => Set.Subsingleton.finite ?_)
    rintro n ⟨a, ha, h⟩ m ⟨a', ha', h'⟩
    have := ha.subsingleton ha'
    subst this
    have : 2 * (n : ℤ) + 3 = 2 * m + 3 := h.symm.trans h'
    omega
  refine hF.subset ?_
  intro n hn
  have hn : (∏ j ∈ Finset.Icc 1 k, (n + j)).primeFactors = S := hn
  have hprod0 : (∏ j ∈ Finset.Icc 1 k, (n + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j hj => by have := (Finset.mem_Icc.mp hj).1; omega)
  have hSmem : ∀ p : ℕ, p.Prime → p ∣ (n + 1) * (n + 2) → p ∈ S := by
    intro p hp hd
    rw [← hn]
    refine Nat.mem_primeFactors.mpr ⟨hp, ?_, hprod0⟩
    rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
    · exact h.trans (Finset.dvd_prod_of_mem (fun j => n + j) (Finset.mem_Icc.mpr ⟨le_refl 1, by omega⟩))
    · exact h.trans (Finset.dvd_prod_of_mem (fun j => n + j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hSprime : ∀ p ∈ S, p.Prime := by
    intro p hp
    rw [← hn] at hp
    exact Nat.prime_of_mem_primeFactors hp
  have h2S : 2 ∈ S := hSmem 2 Nat.prime_two (Nat.even_mul_succ_self (n + 1)).two_dvd
  have hN0 : 4 * ((n + 1) * (n + 2)) ≠ 0 := by positivity
  have hNS : ∀ p : ℕ, p.Prime → p ∣ 4 * ((n + 1) * (n + 2)) → p ∈ S := by
    intro p hp h
    rcases (Nat.Prime.dvd_mul hp).mp h with h4 | hM
    · have h22 : p ∣ 2 ^ 2 := by norm_num; exact h4
      have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h22)
      rw [this]; exact h2S
    · exact hSmem p hp hM
  obtain ⟨s, t, hst, hs⟩ := Nat.sq_mul_squarefree (4 * ((n + 1) * (n + 2)))
  set r := ∏ p ∈ t.primeFactors, p with hr
  have hrt : r ∣ t := Nat.prod_primeFactors_dvd t
  have htN : t ∣ 4 * ((n + 1) * (n + 2)) := ⟨t * s, by rw [← hst]; ring⟩
  have hsN : s ∣ 4 * ((n + 1) * (n + 2)) := ⟨t ^ 2, by rw [← hst]; ring⟩
  have hrP : r ∣ P := Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp =>
    hNS p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans htN))
  have hsP : s ∣ P := by
    rw [← Nat.prod_primeFactors_of_squarefree hs]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (fun p hp =>
      hNS p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hsN))
  obtain ⟨y, hy⟩ := hrt
  have hDP : s * r ^ 2 ∣ P ^ 3 := by
    have := mul_dvd_mul hsP (pow_dvd_pow_of_dvd hrP 2)
    rwa [show P * P ^ 2 = P ^ 3 by ring] at this
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hSprime p hp).ne_zero)
  have hDy : s * r ^ 2 * y ^ 2 = 4 * ((n + 1) * (n + 2)) := by rw [← hst, hy]; ring
  have hpell : (2 * (n : ℤ) + 3) ^ 2 - ((s * r ^ 2 : ℕ) : ℤ) * (y : ℤ) ^ 2 = 1 := by
    have : ((s * r ^ 2 : ℕ) : ℤ) * (y : ℤ) ^ 2 = 4 * (((n : ℤ) + 1) * ((n : ℤ) + 2)) := by
      exact_mod_cast hDy
    rw [this]; ring
  let sol : Solution₁ ((s * r ^ 2 : ℕ) : ℤ) := Solution₁.mk (2 * (n : ℤ) + 3) y hpell
  have hsx : sol.x = 2 * (n : ℤ) + 3 := Solution₁.x_mk _ _ _
  have hsy : sol.y = y := Solution₁.y_mk _ _ _
  have hnsq : ¬ IsSquare (((s * r ^ 2 : ℕ)) : ℤ) :=
    Solution₁.d_nonsquare_of_one_lt_x (a := sol) (by rw [hsx]; omega)
  have hD0 : (0 : ℤ) < ((s * r ^ 2 : ℕ) : ℤ) := by
    have : 0 < s * r ^ 2 := Nat.pos_of_ne_zero (fun h => hN0 (by rw [← hDy, h]; simp))
    exact_mod_cast this
  obtain ⟨a, ha⟩ := IsFundamental.exists_of_not_isSquare hD0 hnsq
  obtain ⟨m, hm⟩ := ha.eq_pow_of_nonneg (a := sol) (by rw [hsx]; omega)
    (by rw [hsy]; exact_mod_cast Nat.zero_le y)
  refine Set.mem_biUnion (x := s * r ^ 2)
    (Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨hDP, pow_ne_zero 3 hP0⟩)) ⟨a, ha, ?_⟩
  rcases m with _ | _ | m
  · have := congrArg Solution₁.x hm
    rw [hsx, pow_zero, Solution₁.x_one] at this
    omega
  · rw [zero_add, pow_one] at hm
    rw [← hm, hsx]
  · exfalso
    apply stormer ha (m + 2) (by omega)
    intro p hp hpy
    rw [← hm, hsy] at hpy
    have hpy' : p ∣ y := Int.natCast_dvd_natCast.mp hpy
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hN0; rw [← hst]; ring
    have hpt : p ∈ t.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp, hy ▸ hpy'.mul_left r, ht0⟩
    have hpr : p ∣ r := Finset.dvd_prod_of_mem (fun p => p) hpt
    have : p ∣ s * r ^ 2 := (hpr.trans (dvd_pow_self r two_ne_zero)).mul_left s
    exact_mod_cast this

end Erdos931Stormer

theorem OMA.solution : OMA.R_Erdos931_erdos_931_R1_H2_R1.H2 :=
  fun S k hk => Erdos931Stormer.finite_blocks S k hk
