import OMAReductions.R_oeis_a337136_R1

/-!
# Strengthened progression and coprime-cofactor reduction for A337136.R1.H1

This reduction improves on `oeis-a337136.R1.H1.R1` by strictly weakening both
hypotheses while keeping the same two-hypothesis structure:

* `H1` allows either a direct appearance `a k = p` or an ordered pair
  `3 ≤ i ≤ n` with `p ∣ a i` and `p ∣ a (n - 2) + a (n - 1)`.
* `H2` only forbids a *missing odd prime* `p > a n` dividing `S n := a (n - 2) + a (n - 1)`
  at a step `n ≥ 3` where:
  1. `2 ≤ a n < p`,
  2. `p` has not yet appeared in `a 1, …, a n`,
  3. `p * Nat.gcd (a n) (S n) ∣ S n` (the gcd factor shared with `a n` is coprime to `p`), and
  4. some earlier index `i` with `3 ≤ i ≤ n` contains a composite multiple `p * q ∣ a i`
     (`q` prime, `q ≠ p`) whose full progression `{m * q : 1 ≤ m < p}` has already appeared
     strictly before `i`.
-/

namespace OMA.R_oeis_a337136_R1_H1_R2
open OMA.S_oeis_a337136

/-- Either `p` appears directly in `a`, or `p` divides some term `a i` and some
generating sum `a (n - 2) + a (n - 1)` with `3 ≤ i ≤ n`. -/
def H1 : Prop := ∀ (a : ℕ → ℕ), IsA337136 a → ∀ (p : ℕ), p.Prime → 2 < p →
  (∃ k : ℕ, 1 ≤ k ∧ a k = p) ∨
  ∃ (i n : ℕ), 3 ≤ i ∧ i ≤ n ∧ p ∣ a i ∧ p ∣ a (n - 2) + a (n - 1)

/-- No step `n ≥ 3` with `2 ≤ a n` admits a still-missing odd prime `p > a n`
dividing `S n := a (n - 2) + a (n - 1)` such that `p * gcd(a n, S n) ∣ S n` and
some earlier term `a i` (`3 ≤ i ≤ n`) is divisible by `p * q` (with `q ≠ p` prime)
whose entire progression `{m * q : 1 ≤ m < p}` appeared strictly before `i`. -/
def H2 : Prop := ∀ (a : ℕ → ℕ), IsA337136 a → ∀ (n : ℕ), 3 ≤ n →
  ∀ (p : ℕ), p.Prime → 2 < p →
  2 ≤ a n → a n < p →
  (∀ k : ℕ, 1 ≤ k → k ≤ n → a k ≠ p) →
  p ∣ a (n - 2) + a (n - 1) →
  p * Nat.gcd (a n) (a (n - 2) + a (n - 1)) ∣ a (n - 2) + a (n - 1) →
  (∃ (i q : ℕ), 3 ≤ i ∧ i ≤ n ∧ q.Prime ∧ q ≠ p ∧ p * q ∣ a i ∧
    ∀ m : ℕ, 1 ≤ m → m < p → ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ a j = m * q) →
  False

lemma common {q x s : ℕ} (hq : q.Prime) (hx : q ∣ x) (hs : q ∣ s) :
    Nat.gcd x s ≠ 1 := by
  intro e
  have d := Nat.dvd_gcd hx hs
  rw [e] at d
  exact hq.ne_one (Nat.eq_one_of_dvd_one d)

lemma below {a : ℕ → ℕ} (ha : IsA337136 a) {p j : ℕ} (hp : p.Prime)
    (hj : 3 ≤ j) (hs : p ∣ a (j - 2) + a (j - 1))
    (miss : ∀ k : ℕ, 1 ≤ k → k ≤ j → a k ≠ p) : a j < p := by
  have unused : ∀ k ∈ Finset.Ico 1 j, a k ≠ p := by
    intro k hk
    obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hk
    exact miss k hl hr.le
  exact lt_of_le_of_ne ((ha.2.2 j hj).2
    ⟨hp.one_le, unused, common hp (dvd_refl _) hs⟩) (miss j (by omega) le_rfl)

lemma two_le_term {a : ℕ → ℕ} (ha : IsA337136 a) {n : ℕ} (hn : 3 ≤ n) :
    2 ≤ a n := by
  have pos : 1 ≤ a n := (ha.2.2 n hn).1.1
  have ne_one : a n ≠ 1 := by
    have hmem : 1 ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    have hne := (ha.2.2 n hn).1.2.1 1 hmem
    rw [ha.1] at hne
    exact Ne.symm hne
  omega

/-- If `p` is missing up to `n`, divides `S n`, and `a n < p`, then `p` is coprime
to `gcd(a n, S n)`, so `p * gcd(a n, S n)` divides `S n`. -/
lemma mul_gcd_dvd_sum {a : ℕ → ℕ} (ha : IsA337136 a) {p n : ℕ} (hp : p.Prime)
    (hn : 3 ≤ n) (hlt : a n < p) (hs : p ∣ a (n - 2) + a (n - 1)) :
    p * Nat.gcd (a n) (a (n - 2) + a (n - 1)) ∣ a (n - 2) + a (n - 1) := by
  have pos : 0 < a n := (ha.2.2 n hn).1.1
  have hndvd : ¬p ∣ a n := Nat.not_dvd_of_pos_of_lt pos hlt
  have hcop_an : Nat.Coprime p (a n) := hp.coprime_iff_not_dvd.mpr hndvd
  have hcop_gcd : Nat.Coprime p (Nat.gcd (a n) (a (n - 2) + a (n - 1))) :=
    hcop_an.coprime_dvd_right (Nat.gcd_dvd_left _ _)
  exact hcop_gcd.mul_dvd_of_dvd_of_dvd hs (Nat.gcd_dvd_right _ _)

/-- A term divisible by a missing prime forces one entire progression
strictly before its index. The same prime `q` is used for every `m`. -/
lemma progression {a : ℕ → ℕ} (ha : IsA337136 a) {p i : ℕ}
    (hp : p.Prime) (hi : 3 ≤ i) (hd : p ∣ a i)
    (miss : ∀ k : ℕ, 1 ≤ k → k ≤ i → a k ≠ p) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ p * q ∣ a i ∧
      ∀ m : ℕ, 1 ≤ m → m < p → ∃ j : ℕ, 1 ≤ j ∧ j < i ∧ a j = m * q := by
  let s := a (i - 2) + a (i - 1)
  let q := (Nat.gcd (a i) s).minFac
  have hq : q.Prime := Nat.minFac_prime (ha.2.2 i hi).1.2.2
  have qs : q ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have qi : q ∣ a i := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have ai : 0 < a i := (ha.2.2 i hi).1.1
  have neq : q ≠ p := by
    intro e
    exact (Nat.not_le_of_lt (below ha hp hi (e ▸ qs) miss)) (Nat.le_of_dvd ai hd)
  have pq : p * q ∣ a i := by
    obtain ⟨k, hk⟩ := hd
    rw [hk] at qi ⊢
    exact Nat.mul_dvd_mul_left p ((hq.dvd_mul.mp qi).resolve_left
      (fun d => neq ((Nat.dvd_prime hp).mp d |>.resolve_left hq.ne_one)))
  refine ⟨q, hq, neq, pq, ?_⟩
  intro m hm lt
  have small : m * q < a i :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt hq.pos) (Nat.le_of_dvd ai pq)
  by_contra h
  have unused : ∀ k ∈ Finset.Ico 1 i, a k ≠ m * q := by
    intro k hmem e
    obtain ⟨hk, hl⟩ := Finset.mem_Ico.mp hmem
    exact h ⟨k, hk, hl, e⟩
  exact (Nat.not_le_of_lt small) ((ha.2.2 i hi).2
    ⟨Nat.mul_pos hm hq.pos, unused, common hq (dvd_mul_left _ _) qs⟩)

theorem main : H1 → H2 → OMA.R_oeis_a337136_R1.H1 := by
  intro h₁ h₂ a ha p hp hodd
  rcases h₁ a ha p hp hodd with hdir | ⟨i, n, hi, hin, hd, hs⟩
  · exact hdir
  · by_contra h
    have miss : ∀ k : ℕ, 1 ≤ k → a k ≠ p := fun k hk e => h ⟨k, hk, e⟩
    have hn : 3 ≤ n := hi.trans hin
    have hlt : a n < p := below ha hp hn hs (fun k hk _ => miss k hk)
    have htwo : 2 ≤ a n := two_le_term ha hn
    have hmul : p * Nat.gcd (a n) (a (n - 2) + a (n - 1)) ∣ a (n - 2) + a (n - 1) :=
      mul_gcd_dvd_sum ha hp hn hlt hs
    obtain ⟨q, hq, hneq, hpq, hprog⟩ := progression ha hp hi hd (fun k hk _ => miss k hk)
    exact h₂ a ha n hn p hp hodd htwo hlt (fun k hk _ => miss k hk) hs hmul
      ⟨i, q, hi, hin, hq, hneq, hpq, hprog⟩

end OMA.R_oeis_a337136_R1_H1_R2
