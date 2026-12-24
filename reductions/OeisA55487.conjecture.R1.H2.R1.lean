import OMAReductions.R_OeisA55487_conjecture_R1
import Mathlib

/-! Strengthen the cubic bound for competing inverse totients of a factorial,
and handle coprime factorizations with two prime shifted totients. -/

namespace OMA.R_OeisA55487_conjecture_R1_H2_R1

open OeisA55487
open OMA.R_OeisA55487_conjecture_R1 (prime_divisor_loss factorial_gt_square)

/-- A coprime factorization with two prime shifted totients and at least one composite factor. -/
private def coprimeShiftedTotients (m : ℕ) : Prop :=
  ∃ r s : ℕ, 1 < r ∧ 1 < s ∧ r.Coprime s ∧ m = r * s ∧
    (r.totient + 1).Prime ∧ (s.totient + 1).Prime ∧ (¬ r.Prime ∨ ¬ s.Prime)

private theorem totient_succ_lt_of_composite {m : ℕ} (hm : 1 < m) (hnp : ¬ m.Prime) :
    m.totient + 1 < m := by
  have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
  obtain ⟨k, hmk⟩ := Nat.minFac_dvd m
  have hk0 : k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hmk
    exact (ne_of_gt (by omega : 0 < m)) hmk
  have hk1 : k ≠ 1 := by
    intro ho
    rw [ho, mul_one] at hmk
    exact hnp (hmk ▸ hp)
  have hk : 1 < k := by
    exact lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)) hk1.symm
  have hl := prime_divisor_loss hp k
  rw [← hmk] at hl
  omega

private theorem better_of_coprime_totients {n x y m : ℕ}
    (hprod : n.factorial = x * y) (hphi : m.totient = n.factorial)
    (hbetter : m < (x + 1) * (y + 1)) (hsplit : coprimeShiftedTotients m) :
    ∃ u v : ℕ, n.factorial = u * v ∧ (u + 1).Prime ∧ (v + 1).Prime ∧ u + v < x + y := by
  obtain ⟨r, s, hr, hs, hcop, hmul, hpr, hps, hcomp⟩ := hsplit
  have hfac : n.factorial = r.totient * s.totient := by
    rw [← hphi, hmul, Nat.totient_mul hcop]
  have hrle : r.totient + 1 ≤ r := Nat.succ_le_of_lt (Nat.totient_lt r hr)
  have hsle : s.totient + 1 ≤ s := Nat.succ_le_of_lt (Nat.totient_lt s hs)
  have hsmall : (r.totient + 1) * (s.totient + 1) < m := by
    rw [hmul]
    rcases hcomp with hrc | hsc
    · calc
        _ < r * (s.totient + 1) :=
          Nat.mul_lt_mul_of_pos_right (totient_succ_lt_of_composite hr hrc) (by omega)
        _ ≤ r * s := Nat.mul_le_mul_left _ hsle
    · calc
        _ < (r.totient + 1) * s :=
          Nat.mul_lt_mul_of_pos_left (totient_succ_lt_of_composite hs hsc) (by omega)
        _ ≤ r * s := Nat.mul_le_mul_right _ hrle
  refine ⟨r.totient, s.totient, hfac, hpr, hps, ?_⟩
  have h := hsmall.trans hbetter
  rw [show (r.totient + 1) * (s.totient + 1) =
    r.totient * s.totient + (r.totient + s.totient) + 1 by ring,
    show (x + 1) * (y + 1) = x * y + (x + y) + 1 by ring,
    hfac.symm.trans hprod] at h
  omega

private theorem divisor_loss {n m r k : ℕ} (hr : r.Prime) (hm : m = r * k)
    (hphi : m.totient = n.factorial) : n.factorial ≤ (r - 1) * (m - n.factorial) := by
  have h := prime_divisor_loss hr k
  rw [← hm, hphi] at h
  have hk : k ≤ m - n.factorial := by omega
  have hcofactor : n.factorial ≤ (r - 1) * k := by
    rw [Nat.sub_mul, one_mul, ← hm]
    omega
  exact hcofactor.trans (Nat.mul_le_mul_left _ hk)

private theorem scaled_cube_lt_factorial {n : ℕ} (hn : 101 ≤ n) :
    27 * n ^ 3 < n.factorial := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have hpos : 0 < n ^ 2 := Nat.pow_pos (by omega)
    have hsq : (n + 1) ^ 2 < n ^ 3 := by
      calc
        (n + 1) ^ 2 ≤ (2 * n) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * n ^ 2 := by ring
        _ < n * n ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ = n ^ 3 := by ring
    calc
      27 * (n + 1) ^ 3 = (n + 1) * (27 * (n + 1) ^ 2) := by ring
      _ < (n + 1) * (27 * n ^ 3) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hsq (by decide)) (by omega)
      _ < _ := Nat.mul_lt_mul_of_pos_left ih (by omega)

private theorem small_divisor_gap {n loss : ℕ} (hn : 101 ≤ n) (h : n.factorial ≤ n * loss) :
    27 * n.factorial ^ 2 < loss ^ 3 := by
  have hpow := Nat.pow_le_pow_left h 3
  rw [mul_pow] at hpow
  have hpos : 0 < n.factorial ^ 2 := Nat.pow_pos (Nat.factorial_pos n)
  have hstep : n ^ 3 * (27 * n.factorial ^ 2) < n ^ 3 * loss ^ 3 := by
    calc
      _ = (27 * n ^ 3) * n.factorial ^ 2 := by ring
      _ < n.factorial * n.factorial ^ 2 := Nat.mul_lt_mul_of_pos_right (scaled_cube_lt_factorial hn) hpos
      _ = n.factorial ^ 3 := by ring
      _ ≤ _ := hpow
  by_contra! hbad
  exact (not_lt_of_ge (Nat.mul_le_mul_left _ hbad)) hstep

private theorem small_divisor_larger_than_shifted_prime {n m r k x y : ℕ}
    (hn : 101 ≤ n) (hcom : ¬ isFactorialPrime n) (hr : r.Prime) (hrn : r ≤ n)
    (hm : m = r * k) (hphi : m.totient = n.factorial) (hprod : n.factorial = x * y)
    (hy : (y + 1).Prime) (hxy : x ≤ y) (hbetter : m < (x + 1) * (y + 1)) : x + 1 < r := by
  let loss := m - n.factorial
  have htot := Nat.totient_le m
  rw [hphi] at htot
  have hloss : loss < x + y + 1 := by
    have hshift : (x + 1) * (y + 1) = n.factorial + (x + y + 1) := by rw [hprod]; ring
    rw [hshift] at hbetter
    dsimp [loss]
    omega
  have ht : 0 < r - 1 := by have := hr.two_le; omega
  have hdiv := divisor_loss hr hm hphi
  have hbound : x ≤ 2 * (r - 1) := by
    by_contra! h
    have hdiff : 2 * (r - 1) + 1 ≤ x := by omega
    have hstep := Nat.mul_le_mul_right (x + y + 1) hdiff
    have hlt := Nat.mul_lt_mul_of_pos_left hloss (show 0 < 2 * (r - 1) by omega)
    have hsq := Nat.mul_le_mul_left x hxy
    have hxyprod : x * y ≤ (r - 1) * loss := by rw [← hprod]; exact hdiv
    nlinarith only [hstep, hlt, hsq, hxyprod, Nat.zero_le y]
  have hxcube : x ^ 3 < n.factorial := by
    calc
      x ^ 3 ≤ (2 * n) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * n ^ 3 := by ring
      _ ≤ 27 * n ^ 3 := Nat.mul_le_mul_right _ (by decide)
      _ < n.factorial := scaled_cube_lt_factorial hn
  have hxysq : x ^ 2 < y := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left x h
    nlinarith only [hmul, hxcube, hprod]
  have hle : x ≤ r - 1 := by
    by_contra! h
    have hstep := Nat.mul_le_mul_right (x + y + 1) (show (r - 1) + 1 ≤ x by omega)
    have hstrict := Nat.mul_lt_mul_of_pos_left hloss ht
    have hxyprod : x * y ≤ (r - 1) * loss := by rw [← hprod]; exact hdiv
    nlinarith only [hstep, hstrict, hxyprod, hxysq]
  have hr2 := hr.two_le
  by_contra! he
  have hrx : r = x + 1 := by omega
  have hxd : r - 1 = x := by omega
  have hx : 0 < x := by omega
  have hk : k = y := by
    rw [hm, ← hrx] at hbetter
    have hklt : k < y + 1 := by
      by_contra! h
      exact (not_lt_of_ge (Nat.mul_le_mul_left _ h)) hbetter
    have hphi_le := prime_divisor_loss hr k
    rw [← hm, hphi] at hphi_le
    have hF : n.factorial ≤ x * k := by
      rw [← hxd, Nat.sub_mul, one_mul, ← hm]
      omega
    rw [hprod] at hF
    have hyk := Nat.le_of_mul_le_mul_left hF hx
    omega
  have hr3 : 3 ≤ r := by
    by_contra! h
    have h1 : x = 1 := by omega
    have hyF : n.factorial = y := by simpa [h1] using hprod
    exact hcom (by simpa only [isFactorialPrime, hyF] using hy)
  have hyp : 0 < y := lt_of_lt_of_le hx hxy
  have hodd := hy.odd_of_ne_two (by omega)
  obtain ⟨j, hj⟩ := hodd
  have hyj : y = 2 * j := by omega
  have hm2 : m = 2 * (r * j) := by rw [hm, hk, hyj]; ring
  have hhalf := prime_divisor_loss Nat.prime_two (r * j)
  rw [← hm2, hphi] at hhalf
  have hlow : n.factorial + n.factorial ≤ m := by omega
  have hbad : m < n.factorial + n.factorial := by
    rw [hm, hk, hprod]
    calc
      r * y < (x + x) * y := Nat.mul_lt_mul_of_pos_right (by omega) hyp
      _ = x * y + x * y := by ring
  exact (not_lt_of_ge hlow) hbad

private theorem squarefree_of_large_least_factor {n m : ℕ} (hphi : m.totient = n.factorial)
    (hmin : n < m.minFac) : Squarefree m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hsq
  have hdiv : r ∣ m := (dvd_mul_right r r).trans hsq
  have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hdiv
  have htot : (r * r).totient ∣ n.factorial := hphi ▸ Nat.totient_dvd_of_dvd hsq
  have hrt : r ∣ (r * r).totient := by
    rw [← pow_two, Nat.totient_prime_pow_succ hr 1, pow_one]
    exact dvd_mul_right _ _
  have hn : r ≤ n := hr.dvd_factorial.mp (hrt.trans htot)
  omega

private theorem cubic_mean (a b c : ℕ) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  let A : ℤ := a
  let B : ℤ := b
  let C : ℤ := c
  have hA : 0 ≤ A := by positivity
  have hB : 0 ≤ B := by positivity
  have hC : 0 ≤ C := by positivity
  have hsum : 0 ≤ A + B + C := by omega
  have h₁ := mul_nonneg hsum (add_nonneg (add_nonneg (sq_nonneg (A - B)) (sq_nonneg (B - C)))
    (sq_nonneg (C - A)))
  have h₂ := mul_nonneg hA (sq_nonneg (B - C))
  have h₃ := mul_nonneg hB (sq_nonneg (C - A))
  have h₄ := mul_nonneg hC (sq_nonneg (A - B))
  have h : 27 * A * B * C ≤ (A + B + C) ^ 3 := by
    nlinarith only [h₁, h₂, h₃, h₄]
  exact_mod_cast (show 27 * (a : ℤ) * (b : ℤ) * (c : ℤ) ≤
    ((a : ℤ) + (b : ℤ) + (c : ℤ)) ^ 3 from h)

private theorem squarefree_gap {n m r k : ℕ} (hr : r.Prime) (hm : m = r * k) (hk : 1 < k)
    (hcomp : ¬ k.Prime) (hphi : m.totient = n.factorial) (hsf : Squarefree m) :
    27 * n.factorial ^ 2 < (m - n.factorial) ^ 3 := by
  let s := k.minFac
  have hs : s.Prime := Nat.minFac_prime (by omega)
  obtain ⟨l, hl⟩ := Nat.minFac_dvd k
  change k = s * l at hl
  have hlpos : 0 < l := by
    by_contra! h
    have hz : l = 0 := by omega
    rw [hz, mul_zero] at hl
    omega
  have hlone : l ≠ 1 := by
    rintro rfl
    rw [mul_one] at hl
    exact hcomp (hl ▸ hs)
  have hrnd : ¬ r ∣ k := by
    rintro ⟨j, hj⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf r hr) ⟨j, by rw [hm, hj]; ring⟩
  have hsnd : ¬ s ∣ l := by
    rintro ⟨j, hj⟩
    exact (Nat.squarefree_iff_prime_squarefree.mp hsf s hs) ⟨r * j, by rw [hm, hl, hj]; ring⟩
  let a := r - 1
  let b := s - 1
  let c := l.totient
  have ha : a + 1 = r := Nat.sub_add_cancel hr.one_lt.le
  have hb : b + 1 = s := Nat.sub_add_cancel hs.one_lt.le
  have hc : c + 1 ≤ l := Nat.succ_le_of_lt (Nat.totient_lt l (by omega))
  have hprod : n.factorial = a * b * c := by
    rw [← hphi, hm, Nat.totient_mul_of_prime_of_not_dvd hr hrnd, hl,
      Nat.totient_mul_of_prime_of_not_dvd hs hsnd]
    change a * (b * c) = a * b * c
    ring
  have hbound : (a + 1) * (b + 1) * (c + 1) ≤ m := by
    rw [ha, hb, hm, hl, ← mul_assoc]
    exact Nat.mul_le_mul_left _ hc
  have hstrict : a * b * c + (a * b + b * c + c * a) < m := by
    calc
      _ < (a + 1) * (b + 1) * (c + 1) := by
        rw [show (a + 1) * (b + 1) * (c + 1) =
          a * b * c + (a * b + b * c + c * a) + (a + b + c + 1) by ring]
        omega
      _ ≤ m := hbound
  have hgap : a * b + b * c + c * a < m - n.factorial := by omega
  calc
    27 * n.factorial ^ 2 = 27 * (a * b) * (b * c) * (c * a) := by rw [hprod]; ring
    _ ≤ (a * b + b * c + c * a) ^ 3 := cubic_mean _ _ _
    _ < _ := Nat.pow_lt_pow_left hgap (by decide)

/-- A competitor with a prime divisor at most `n` can only improve a shifted pair with
a small shifted factor. Its totient loss satisfies the explicit divisor bound. -/
def H1 : Prop := ∀ n : ℕ, 100 < n → ¬ isFactorialPrime n → ∀ x y m : ℕ,
  n.factorial = x * y → (x + 1).Prime → (y + 1).Prime → m.totient = n.factorial →
  ¬ (m / m.minFac).Prime → ¬ coprimeShiftedTotients m →
  27 * n.factorial ^ 2 < (m - n.factorial) ^ 3 → m < (x + 1) * (y + 1) →
  m.minFac ≤ n → n.factorial ≤ (m.minFac - 1) * (m - n.factorial) → min x y + 1 < m.minFac →
  ∃ u v : ℕ, n.factorial = u * v ∧ (u + 1).Prime ∧ (v + 1).Prime ∧ u + v < x + y

/-- With all prime divisors above `n` the competitor is squarefree, and three factors
force a loss whose cube exceeds `27 * (n!)^2`. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ¬ isFactorialPrime n → ∀ x y m : ℕ,
  n.factorial = x * y → (x + 1).Prime → (y + 1).Prime → m.totient = n.factorial →
  ¬ (m / m.minFac).Prime → ¬ coprimeShiftedTotients m →
  27 * n.factorial ^ 2 < (m - n.factorial) ^ 3 → m < (x + 1) * (y + 1) →
  n < m.minFac → Squarefree m →
  ∃ u v : ℕ, n.factorial = u * v ∧ (u + 1).Prime ∧ (v + 1).Prime ∧ u + v < x + y

theorem main : H1 → H2 → OMA.R_OeisA55487_conjecture_R1.H2 := by
  intro hsmall hlarge n hn hcom x y m hprod hx hy hphi hcomp _ hbetter
  by_cases hsplit : coprimeShiftedTotients m
  · exact better_of_coprime_totients hprod hphi hbetter hsplit
  let r := m.minFac
  let k := m / r
  have hmgt : 1 < m := by
    have hf := factorial_gt_square (by omega : 4 ≤ n)
    have hm := Nat.totient_le m
    rw [hphi] at hm
    have hp : 0 < n ^ 2 := Nat.pow_pos (by omega)
    omega
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hm : m = r * k := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  by_cases hmin : r ≤ n
  · have hloss := divisor_loss hr hm hphi
    have hminxy : min x y + 1 < r := by
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy]
        exact small_divisor_larger_than_shifted_prime (by omega) hcom hr hmin hm hphi hprod hy hxy hbetter
      · rw [min_eq_right hyx]
        exact small_divisor_larger_than_shifted_prime (by omega) hcom hr hmin hm hphi
          (by simpa only [mul_comm y x] using hprod) hx hyx (by simpa only [mul_comm (y + 1) (x + 1)] using hbetter)
    have hnew := small_divisor_gap (by omega : 101 ≤ n)
      (hloss.trans (Nat.mul_le_mul_right _ (show r - 1 ≤ n by omega)))
    exact hsmall n hn hcom x y m hprod hx hy hphi hcomp hsplit hnew hbetter hmin hloss hminxy
  · have hmn : ¬ m.Prime := by
      intro hp
      have htot := Nat.totient_prime hp
      rw [hphi] at htot
      have hm_eq : n.factorial + 1 = m := by omega
      change ¬ (n.factorial + 1).Prime at hcom
      exact hcom (hm_eq ▸ hp)
    have hk : 1 < k := by
      have hk0 : k ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hm
        exact (ne_of_gt (lt_trans Nat.zero_lt_one hmgt)) hm
      have h1 : k ≠ 1 := by
        intro he
        rw [he, mul_one] at hm
        exact hmn (hm ▸ hr)
      exact lt_of_le_of_ne (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk0)) h1.symm
    have hrn : n < r := by omega
    have hsf := squarefree_of_large_least_factor hphi hrn
    have hnew := squarefree_gap hr hm hk hcomp hphi hsf
    exact hlarge n hn hcom x y m hprod hx hy hphi hcomp hsplit hnew hbetter hrn hsf

end OMA.R_OeisA55487_conjecture_R1_H2_R1
