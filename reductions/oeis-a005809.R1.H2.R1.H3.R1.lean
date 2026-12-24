import OMAReductions.R_oeis_a005809_R1_H2_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
In the even branch of Detlefs's A005809 conjecture, each prime-power
cofactor must have a binomial excess large enough to contain its prime cube.
The exact arithmetic also excludes the four pure two-power cofactors
2, 4, 8, and 16. The remaining obligations separate numbers with one
odd prime factor from the other support patterns.
-/

namespace OMA.R_oeis_a005809_R1_H2_R1_H3_R1
open Finset


private theorem choose_gt_three {r : ℕ} (hr : 2 ≤ r) : 3 < (3*r).choose r := by
  have hs : (r+2).choose r = (r+2).choose 2 := Nat.choose_symm_of_eq_add rfl
  calc
    3 < (4:ℕ).choose 2 := by decide
    _ ≤ (r+2).choose 2 := Nat.choose_le_choose 2 (by omega)
    _ = (r+2).choose r := hs.symm
    _ ≤ (3*r).choose r := Nat.choose_le_choose r (by omega)

theorem cofactor_bound {p r : ℕ} (hr : 2 ≤ r)
    (h : (3*r).choose r ≡ 3 [MOD p^3]) : p^3 ≤ (3*r).choose r - 3 := by
  have hh := choose_gt_three hr
  have hd : p^3 ∣ (3*r).choose r - 3 := h.symm.dvd'
  exact Nat.le_of_dvd (by omega) hd

private theorem prime2 : Nat.Prime 2 := by norm_num
private theorem prime3 : Nat.Prime 3 := by norm_num
private theorem prime41 : Nat.Prime 41 := by norm_num
private theorem prime167 : Nat.Prime 167 := by norm_num
private theorem prime367 : Nat.Prime 367 := by norm_num
private theorem prime13367 : Nat.Prime 13367 := by norm_num
private theorem prime14057311 : Nat.Prime 14057311 := by norm_num
private theorem choose2 : (6:ℕ).choose 2 = 15 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  norm_num [Nat.factorial]

private theorem diff2 : (3 * 2 : ℕ).choose 2 - 3 = 12 := by
  norm_num only [Nat.reduceMul, choose2, Nat.reduceSub]

private theorem choose4 : (12:ℕ).choose 4 = 495 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  norm_num [Nat.factorial]

private theorem diff4 : (3 * 4 : ℕ).choose 4 - 3 = 492 := by
  norm_num only [Nat.reduceMul, choose4, Nat.reduceSub]

private theorem choose8 : (24:ℕ).choose 8 = 735471 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  norm_num [Nat.factorial]

private theorem diff8 : (3 * 8 : ℕ).choose 8 - 3 = 735468 := by
  norm_num only [Nat.reduceMul, choose8, Nat.reduceSub]

private theorem choose16 : (48:ℕ).choose 16 = 2254848913647 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide)]
  norm_num [Nat.factorial]

private theorem diff16 : (3 * 16 : ℕ).choose 16 - 3 = 2254848913644 := by
  norm_num only [Nat.reduceMul, choose16, Nat.reduceSub]

theorem excluded_small_cofactor {p r : ℕ} (hp : p.Prime) (hgt : 3 < p)
    (hr : r = 2 ∨ r = 4 ∨ r = 8 ∨ r = 16) :
    ¬ (3*r).choose r ≡ 3 [MOD p^3] := by
  intro h
  rcases hr with rfl | rfl | rfl | rfl
  · have hd : p ∣ 12 := by
      exact dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) (by simpa only [diff2] using h.symm.dvd')
    change p ∣ 2 * (2 * 3) at hd
    simp only [hp.dvd_mul, prime2.dvd_iff_eq hp.ne_one, prime3.dvd_iff_eq hp.ne_one] at hd
    rcases hd with h0 | h1 | h2 <;> subst p <;>
      omega
  · have hd : p ∣ 492 := by
      exact dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) (by simpa only [diff4] using h.symm.dvd')
    change p ∣ 2 * (2 * (3 * 41)) at hd
    simp only [hp.dvd_mul, prime2.dvd_iff_eq hp.ne_one, prime3.dvd_iff_eq hp.ne_one, prime41.dvd_iff_eq hp.ne_one] at hd
    rcases hd with h0 | h1 | h2 | h3 <;> subst p <;>
      first | omega | (simp only [Nat.reduceMul, choose4] at h; exact (show ¬ _ from by decide) h)
  · have hd : p ∣ 735468 := by
      exact dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) (by simpa only [diff8] using h.symm.dvd')
    change p ∣ 2 * (2 * (3 * (167 * 367))) at hd
    simp only [hp.dvd_mul, prime2.dvd_iff_eq hp.ne_one, prime3.dvd_iff_eq hp.ne_one, prime167.dvd_iff_eq hp.ne_one, prime367.dvd_iff_eq hp.ne_one] at hd
    rcases hd with h0 | h1 | h2 | h3 | h4 <;> subst p <;>
      first | omega | (simp only [Nat.reduceMul, choose8] at h; exact (show ¬ _ from by decide) h)
  · have hd : p ∣ 2254848913644 := by
      exact dvd_trans (dvd_pow_self p (by decide : 3 ≠ 0)) (by simpa only [diff16] using h.symm.dvd')
    change p ∣ 2 * (2 * (3 * (13367 * 14057311))) at hd
    simp only [hp.dvd_mul, prime2.dvd_iff_eq hp.ne_one, prime3.dvd_iff_eq hp.ne_one, prime13367.dvd_iff_eq hp.ne_one, prime14057311.dvd_iff_eq hp.ne_one] at hd
    rcases hd with h0 | h1 | h2 | h3 | h4 <;> subst p <;>
      first | omega | (simp only [Nat.reduceMul, choose16] at h; exact (show ¬ _ from by decide) h)


def H1 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n % 2 = 0 → ¬ 3 ∣ n → (¬ ∃ e : ℕ, n = 2 ^ e) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n) + 1)).filter (fun i =>
        p ^ i ≤ n % p ^ i + (2*n) % p ^ i)).card = 0) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, n = r * p ^ (e+1) →
      Nat.choose (3*r) r ≡ 3 [MOD p^3]) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, 2 ≤ r → n = r * p ^ (e+1) →
      p^3 ≤ Nat.choose (3*r) r - 3) →
    (∃ a p e : ℕ, 5 ≤ a ∧ p.Prime ∧ 3 < p ∧ n = 2^a * p^(e+1)) →
    ¬ Nat.choose (3*n) n ≡ 3 [MOD n^3]

def H2 : Prop :=
  ∀ n : ℕ, 102 ≤ n → n % 2 = 0 → ¬ 3 ∣ n → (¬ ∃ e : ℕ, n = 2 ^ e) →
    (∀ p : ℕ, p.Prime → p ∣ n →
      ((Ico 1 (Nat.log p (3*n) + 1)).filter (fun i =>
        p ^ i ≤ n % p ^ i + (2*n) % p ^ i)).card = 0) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, n = r * p ^ (e+1) →
      Nat.choose (3*r) r ≡ 3 [MOD p^3]) →
    (∀ p : ℕ, p.Prime → 3 < p → ∀ e r : ℕ, 2 ≤ r → n = r * p ^ (e+1) →
      p^3 ≤ Nat.choose (3*r) r - 3) →
    (¬ ∃ a p e : ℕ, p.Prime ∧ 3 < p ∧ n = 2^a * p^(e+1)) →
    ¬ Nat.choose (3*n) n ≡ 3 [MOD n^3]

theorem main : H1 → H2 → OMA.R_oeis_a005809_R1_H2_R1.H3 := by
  intro h1 h2 n hn heven hthree htwo hcarry hcongr
  have hbound (p : ℕ) (hp : p.Prime) (hgt : 3 < p) (e r : ℕ)
      (hr : 2 ≤ r) (heq : n = r * p^(e+1)) :
      p^3 ≤ Nat.choose (3*r) r - 3 :=
    cofactor_bound hr (hcongr p hp hgt e r heq)
  by_cases hs : ∃ a p e : ℕ, p.Prime ∧ 3 < p ∧ n = 2^a * p^(e+1)
  · rcases hs with ⟨a,p,e,hp,hgt,heq⟩
    by_cases ha : 5 ≤ a
    · exact h1 n hn heven hthree htwo hcarry hcongr hbound ⟨a,p,e,ha,hp,hgt,heq⟩
    · exfalso
      have ha1 : 1 ≤ a := by
        by_contra! hz
        have hz0 : a = 0 := by omega
        have ho : Odd n := by
          rw [heq,hz0,pow_zero,one_mul]
          exact (hp.odd_of_ne_two (by omega)).pow
        have hh := Nat.odd_iff.mp ho
        omega
      have hr : 2^a = 2 ∨ 2^a = 4 ∨ 2^a = 8 ∨ 2^a = 16 := by
        have ha4 : a ≤ 4 := by omega
        interval_cases a <;> decide
      exact excluded_small_cofactor hp hgt hr (hcongr p hp hgt e (2^a) heq)
  · exact h2 n hn heven hthree htwo hcarry hcongr hbound hs

end OMA.R_oeis_a005809_R1_H2_R1_H3_R1

