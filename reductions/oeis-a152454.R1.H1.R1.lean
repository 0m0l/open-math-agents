import OMAReductions.R_oeis_a152454_R1
import Mathlib

/-!
# Goldbach summands for odd prime-power aliquot preimages

Credit: @drobison00

For k = r^e, write n = 1 + r + ... + r^(e-1). Then k = (r-1)n + 1.
A Goldbach pair u < v for n-1 dominates k whenever r ≤ u, since
n ≥ r²+r+1 and (u-r)(v-r) ≥ 0. A smaller prime summand cannot divide n-1.
This settles bases 3 and 5 outright. For r = 5, the odd exponent forces 3 ∣ n-1.
The remaining tasks seek summands on or above the base for cubes and higher odd powers.
-/

namespace OMA.R_oeis_a152454_R1_H1_R1

open Finset OMA.S_oeis_a152454


lemma row_succ (p e : ℕ) : (∑ i ∈ range (e+1), p^i) = (∑ i ∈ range e, p^i) * p + 1 := by
  simp [Finset.sum_range_succ', pow_succ, Finset.sum_mul]

lemma row_identity (p e : ℕ) : p^e + (∑ i ∈ range e, p^i) = p * (∑ i ∈ range e, p^i) + 1 := by
  induction e with
  | zero => simp
  | succ e ih => rw [row_succ, pow_succ]; nlinarith [congrArg (· * p) ih]

lemma row_parity (p e : ℕ) (ho : Odd p) : (∑ i ∈ range e, p^i) % 2 = e % 2 := by
  have hp := Nat.odd_iff.mp ho
  induction e with
  | zero => simp
  | succ e ih =>
    rw [row_succ, Nat.add_mod, Nat.mul_mod, ih, hp]
    omega

lemma row_five (e : ℕ) : (∑ i ∈ range e, 5^i) % 3 = e % 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [row_succ, Nat.add_mod, Nat.mul_mod, ih]
    rcases Nat.mod_two_eq_zero_or_one e with h | h <;> rw [h] <;> norm_num <;> omega

lemma row_low {p e : ℕ} (he : 3 ≤ e) : p*p + p + 1 ≤ (∑ i ∈ range e, p^i) := by
  calc
    _ = (∑ i ∈ range 3, p^i) := by simp [Finset.sum_range_succ]; ring
    _ ≤ (∑ i ∈ range e, p^i) := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono he) (by intros; positivity)

lemma dominates {p e u v : ℕ} (he : 3 ≤ e) (hpu : p ≤ u) (huv : u ≤ v)
    (hs : u + v + 1 = (∑ i ∈ range e, p^i)) : p^e ≤ u*v := by
  have hid := row_identity p e
  have hlow := row_low (p := p) he
  have hpv := hpu.trans huv
  have hprod := Nat.zero_le ((u-p)*(v-p))
  zify at hprod hid hlow hs ⊢
  push_cast [Int.ofNat_sub hpu, Int.ofNat_sub hpv] at hprod
  nlinarith

lemma factor_excluded {u v N : ℕ} (hu : u.Prime) (hv : v.Prime) (hlt : u < v)
    (hN : u + v = N) : ¬u ∣ N := by
  intro hd
  have hdiv : u ∣ v := by simpa [← hN] using hd
  rcases (Nat.dvd_prime hv).1 hdiv with h | h
  · exact hu.ne_one h
  · omega

/-- For cubes it remains to find a Goldbach summand at least as large as the base. -/
def H1 : Prop := StrongGoldbach → ∀ r : ℕ, r.Prime → 7 ≤ r →
  let n := 1+r+r^2
  100 < n → (∃ w : ℕ, w.Prime ∧ w < r ∧ ¬w ∣ n-1) →
  (¬∃ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u+v=n-1) ∧ (n-4)^3 ≤ (u*v)^2) →
  ∃ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u+v=n-1) ∧ r ≤ u

/-- The same summand criterion for the repunit row of an odd exponent at least five. -/
def H2 : Prop := StrongGoldbach → ∀ r e : ℕ, r.Prime → 7 ≤ r → 5 ≤ e → Odd e →
  let n := ∑ i ∈ range e, r^i
  100 < n → (∃ w : ℕ, w.Prime ∧ w < r ∧ ¬w ∣ n-1) →
  (¬∃ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u+v=n-1) ∧ (n-4)^3 ≤ (u*v)^2) →
  ∃ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u+v=n-1) ∧ r ≤ u

theorem main : H1 → H2 → OMA.R_oeis_a152454_R1.H1 := by
  intro cube higher gold n k hn hbig hrow hodd hpower hnot
  obtain ⟨r,e,hr,he,rfl⟩ := (isPrimePow_nat_iff k).mp hpower
  have hro : Odd r := by
    rcases hr.eq_two_or_odd with h | h
    · subst r
      obtain ⟨f, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
      rw [pow_succ] at hodd
      obtain ⟨j,hj⟩ := hodd
      omega
    · exact Nat.odd_iff.mpr h
  have eqn : (∑ i ∈ range e, r^i) = n := by simpa [s, Nat.properDivisors_prime_pow hr] using hrow
  have hop := Nat.odd_iff.mp hn
  have heo : Odd e := Nat.odd_iff.mpr (by rw [← row_parity r e hro, eqn]; exact hop)
  have he3 : 3 ≤ e := by
    by_contra! h
    have hx := Nat.odd_iff.mp heo
    have he1 : e = 1 := by omega
    simp [he1] at eqn
    omega
  obtain ⟨w,z,hw,hz,hwz,hs⟩ := gold (n-1) (by obtain ⟨i, hi⟩ := hn; exact ⟨i, by omega⟩) (by omega)
  have goal_of_pair : ∀ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u+v=n-1) → r ≤ u →
      ∃ p q : ℕ, (p.Prime ∧ q.Prime ∧ p < q ∧ p + q = n-1) ∧ r^e ≤ p*q := by
    rintro u v h huv
    exact ⟨u,v,h,dominates he3 huv h.2.2.1.le (by rw [eqn]; have := h.2.2.2; omega)⟩
  by_cases h : r ≤ w
  · exact goal_of_pair w z ⟨hw,hz,hwz,hs⟩ h
  have hnd := factor_excluded hw hz hwz hs
  have hor := Nat.odd_iff.mp hro
  have hwodd : Odd w := by
    rcases hw.eq_two_or_odd with h2 | ho
    · subst w
      exact (hnd (by omega)).elim
    · exact Nat.odd_iff.mpr ho
  have hw3 : 3 ≤ w := by have := Nat.odd_iff.mp hwodd; have := hw.two_le; omega
  have hr7 : 7 ≤ r := by
    by_contra! hsmall
    have hr5 : r = 5 := by omega
    have hw3' : w = 3 := by have := Nat.odd_iff.mp hwodd; omega
    have h5 := row_five e
    rw [hr5] at eqn
    rw [eqn, Nat.odd_iff.mp heo] at h5
    exact hnd (by rw [hw3']; omega)
  have obstacle : ∃ w : ℕ, w.Prime ∧ w < r ∧ ¬ w ∣ n-1 := ⟨w,hw,by omega,hnd⟩
  have hres : ∃ u v : ℕ, (u.Prime ∧ v.Prime ∧ u < v ∧ u+v=n-1) ∧ r ≤ u := by
    by_cases h3 : e = 3
    · subst e
      have eq3 : 1+r+r^2 = n := by simpa [Finset.sum_range_succ, add_assoc] using eqn
      specialize cube gold r hr hr7
      dsimp only at cube
      rw [eq3] at cube
      exact cube hbig obstacle hnot
    · specialize higher gold r e hr hr7 (by have := Nat.odd_iff.mp heo; omega) heo
      dsimp only at higher
      rw [eqn] at higher
      exact higher hbig obstacle hnot
  obtain ⟨u,v,huv,hu⟩ := hres
  exact goal_of_pair u v huv hu

end OMA.R_oeis_a152454_R1_H1_R1
