import OMAReductions.R_mo_342609_R1_H1_R1_H1_R1

/-!
Proof of `mo-342609.R1.H1.R1.H1.R1.H1`: for any finite set `s` of at most three
primes at least five, writing `a = ∏ p ∈ s, p` and `b = ∏ p ∈ s, (p - 1)`, we
have `a * a ≤ b * (a + b)`.
-/

open Finset

private lemma prime_gt_five_ge_seven {p : ℕ} (hp : p.Prime) (h : 5 < p) : 7 ≤ p := by
  by_contra hlt
  have : p = 6 := by omega
  subst this
  exact absurd hp (by decide)

private lemma prime_gt_seven_ge_eleven {p : ℕ} (hp : p.Prime) (h : 7 < p) : 11 ≤ p := by
  by_contra hlt
  have : p = 8 ∨ p = 9 ∨ p = 10 := by omega
  rcases this with rfl | rfl | rfl <;> exact absurd hp (by decide)

private lemma quad_bound_of_ratio {a b : ℕ} (h : 48 * a ≤ 77 * b) : a * a ≤ b * (a + b) := by
  have h1 : (48 * a : ℤ) ≤ 77 * b := by exact_mod_cast h
  have h2 : (a : ℤ) * a ≤ (b : ℤ) * (a + b) := by nlinarith
  exact_mod_cast h2

private lemma ratio_of_three_ordered {p q r : ℕ}
    (hp5 : 5 ≤ p) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) :
    48 * (p * (q * r)) ≤ 77 * ((p - 1) * ((q - 1) * (r - 1))) := by
  have hq7 : 7 ≤ q := prime_gt_five_ge_seven hq (by omega)
  have hr11 : 11 ≤ r := prime_gt_seven_ge_eleven hr (by omega)
  have h1 : 4 * p ≤ 5 * (p - 1) := by omega
  have h2 : 6 * q ≤ 7 * (q - 1) := by omega
  have h3 : 10 * r ≤ 11 * (r - 1) := by omega
  have h12 : (4 * p) * (6 * q) ≤ (5 * (p - 1)) * (7 * (q - 1)) := Nat.mul_le_mul h1 h2
  have h123 : ((4 * p) * (6 * q)) * (10 * r) ≤ ((5 * (p - 1)) * (7 * (q - 1))) * (11 * (r - 1)) :=
    Nat.mul_le_mul h12 h3
  have hlin : 5 * (48 * (p * (q * r))) ≤ 5 * (77 * ((p - 1) * ((q - 1) * (r - 1)))) := by
    linarith
  omega

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R1_H1_R1.H1 := by
  intro s hs hcard
  dsimp only
  apply quad_bound_of_ratio
  have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 := by omega
  rcases hcases with h0 | h1 | h2 | h3
  · rw [Finset.card_eq_zero.mp h0]
    simp
  · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
    have hp5 : 5 ≤ p := (hs p (by simp)).2
    simp only [Finset.prod_singleton]
    omega
  · obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h2
    have hp5 : 5 ≤ p := (hs p (by simp)).2
    have hq5 : 5 ≤ q := (hs q (by simp)).2
    rw [Finset.prod_pair hpq, Finset.prod_pair hpq]
    have h1 : 4 * p ≤ 5 * (p - 1) := by omega
    have h2 : 4 * q ≤ 5 * (q - 1) := by omega
    have h12 : (4 * p) * (4 * q) ≤ (5 * (p - 1)) * (5 * (q - 1)) := Nat.mul_le_mul h1 h2
    nlinarith
  · obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp h3
    have hp := hs p (by simp)
    have hq := hs q (by simp)
    have hr := hs r (by simp)
    have hprod_a : ∏ x ∈ ({p, q, r} : Finset ℕ), x = p * (q * r) := by
      rw [Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
    have hprod_b : ∏ x ∈ ({p, q, r} : Finset ℕ), (x - 1) = (p - 1) * ((q - 1) * (r - 1)) := by
      rw [Finset.prod_insert (by simp [hpq, hpr]), Finset.prod_pair hqr]
    rw [hprod_a, hprod_b]
    rcases lt_or_gt_of_ne hpq with h1 | h1 <;>
    rcases lt_or_gt_of_ne hpr with h2 | h2 <;>
    rcases lt_or_gt_of_ne hqr with h3 | h3
    · exact ratio_of_three_ordered hp.2 hq.1 hr.1 h1 h3
    · have := ratio_of_three_ordered hp.2 hr.1 hq.1 h2 h3; linarith
    · omega
    · have := ratio_of_three_ordered hr.2 hp.1 hq.1 h2 h1; linarith
    · have := ratio_of_three_ordered hq.2 hp.1 hr.1 h1 h2; linarith
    · omega
    · have := ratio_of_three_ordered hq.2 hr.1 hp.1 h3 h2; linarith
    · have := ratio_of_three_ordered hr.2 hq.1 hp.1 h3 h1; linarith
