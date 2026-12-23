import FormalConjectures.OEIS.«229969»
import Mathlib

-- Reduction OeisA229969.conjecture_3a.R3
-- Credit: @TheBeems
/-!
A cubic sieve for the quadratic value on ordered linear-prime pairs.
H1 asks for a survivor and H2 bounds the off-diagonal semiprime fraction.
Both are open. The bound is tight at n = 32, counting pairs, not distinct values.
R2 (#120986) also excludes squares by congruences in its prime-power argument.
-/

namespace OMA.R_OeisA229969_conjecture_3a_R3

open scoped Classical

lemma rough_factors (w : ℕ) (hw : 1 < w) (hc : ¬ w.Prime) (hr : w < w.minFac ^ 3) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ q < p ^ 2 ∧ w = p * q := by
  let p := w.minFac
  let q := w / p
  have hp : p.Prime := Nat.minFac_prime (n := w) (by omega)
  have hpq : p ≤ q := Nat.minFac_le_div (n := w) (by omega) hc
  have hw_eq : w = p * q := (Nat.mul_div_cancel' (Nat.minFac_dvd w)).symm
  have hw_lt : w < p * p ^ 2 := calc
    w < p ^ 3 := hr
    _ = p * p ^ 2 := by ring
  have hq_lt : q < p ^ 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_left p h
    rw [← hw_eq] at hmul
    exact (not_le_of_gt hw_lt) hmul
  have hq : q.Prime := by
    by_contra hqc
    have hp_two : 2 ≤ p := hp.two_le
    have hq_pos : 0 < q := by omega
    have hq_min_prime : q.minFac.Prime := Nat.minFac_prime (n := q) (by omega)
    have hdq : q ∣ w := ⟨p, hw_eq.trans (Nat.mul_comm p q)⟩
    have hdm : q.minFac ∣ w := (Nat.minFac_dvd q).trans hdq
    have hpm : p ≤ q.minFac := Nat.minFac_le_of_dvd hq_min_prime.two_le hdm
    have hsq : p ^ 2 ≤ q.minFac ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul hpm hpm
    exact (not_le_of_gt hq_lt) (hsq.trans (Nat.minFac_sq_le_self hq_pos hqc))
  exact ⟨p, q, hp, hq, hpq, hq_lt, hw_eq⟩

lemma no_diagonal (x y z p : ℕ) (hx : 2 ≤ x) (hx' : x ≤ 4) (hy : 2 ≤ y) (hz : 2 ≤ z) :
    2 * x * y * z - 1 ≠ p * p := by
  intro he
  have hlow : 2 * 2 * 2 * 2 ≤ 2 * x * y * z :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hy) hz
  have h : p * p + 1 = 2 * x * y * z := by omega
  have h4 : (p * p) % 4 ≠ 3 := by
    rw [Nat.mul_mod]
    have hr : p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 := by omega
    rcases hr with hr | hr | hr | hr <;> rw [hr] <;> decide
  have h3 : (p * p) % 3 ≠ 2 := by
    rw [Nat.mul_mod]
    have hr : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hr with hr | hr | hr <;> rw [hr] <;> decide
  rw [mul_assoc (2 * x) y z] at h
  interval_cases x <;> norm_num at h <;> omega

def H1 : Prop := ∀ n : ℕ, 6 < n →
  let C := ((Finset.Icc 2 4) ×ˢ (Finset.Icc 2 n)).filter fun (x, y) =>
    let z := n - x - y
    let w := 2 * x * y * z - 1
    x + y + y ≤ n ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ w < w.minFac ^ 3
  C.Nonempty

def H2 : Prop := ∀ n : ℕ, 6 < n →
  let C := ((Finset.Icc 2 4) ×ˢ (Finset.Icc 2 n)).filter fun (x, y) =>
    let z := n - x - y
    let w := 2 * x * y * z - 1
    x + y + y ≤ n ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ w < w.minFac ^ 3
  7 * (C.filter (fun (x, y) =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < p ^ 2 ∧
      2 * x * y * (n - x - y) - 1 = p * q)).card ≤ 6 * C.card

theorem main : H1 → H2 → type_of% @OeisA229969.conjecture_3a := by
  intro h₁ h₂ n hn
  let C := ((Finset.Icc 2 4) ×ˢ (Finset.Icc 2 n)).filter fun (x, y) =>
    let z := n - x - y
    let w := 2 * x * y * z - 1
    x + y + y ≤ n ∧ (2 * y - 1).Prime ∧ (2 * z - 1).Prime ∧ w < w.minFac ^ 3
  let bad : ℕ × ℕ → Prop := (fun (x, y) =>
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ q < p ^ 2 ∧
      2 * x * y * (n - x - y) - 1 = p * q)
  have hpos : 0 < C.card := Finset.card_pos.mpr (h₁ n hn)
  have hb : 7 * (C.filter bad).card ≤ 6 * C.card := h₂ n hn
  by_contra hnone
  have he : C.filter bad = C := by
    apply Finset.filter_eq_self.mpr
    rintro ⟨x, y⟩ hxy
    obtain ⟨hmem, hord, hpy, hpz, hr⟩ := Finset.mem_filter.mp hxy
    change x + y + y ≤ n at hord
    obtain ⟨hxx, hyy⟩ := Finset.mem_product.mp hmem
    obtain ⟨hx, hx'⟩ := Finset.mem_Icc.mp hxx
    have hy := (Finset.mem_Icc.mp hyy).1
    let z := n - x - y
    have hz : 2 ≤ z := by dsimp [z]; omega
    have hsum : x + y + z = n := by dsimp [z]; omega
    have hw : 1 < 2 * x * y * z - 1 := by
      have hlow : 2 * 2 * 2 * 2 ≤ 2 * x * y * z :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hx) hy) hz
      omega
    have hc : ¬ (2 * x * y * z - 1).Prime := by
      intro hp
      apply hnone
      refine ⟨x, y, z, by omega, by omega, by omega, hsum, ?_, ?_, hpy, hpz, hp⟩
      · interval_cases x <;> decide
      · interval_cases x <;> decide
    obtain ⟨p, q, hp, hq, hpq, hsmall, heq⟩ := rough_factors _ hw hc hr
    have hne : p ≠ q := by
      intro h
      subst q
      exact no_diagonal x y z p hx hx' hy hz heq
    exact ⟨p, q, hp, hq, lt_of_le_of_ne hpq hne, hsmall, heq⟩
  rw [he] at hb
  omega

end OMA.R_OeisA229969_conjecture_3a_R3
