import OMAReductions.R_oeis_a337136_R1

/-!
# Ordered divisibility and late divisors in A337136

Write S n for the sum generating term n. Ask for a multiple of an odd
prime p in the terms and a multiple of p among the generating sums at
the same or a later step. No recurrence of such sums is required.

Independently, ask for a bound only at steps where the new output
divides an earlier term. At such a step the proposed bound says that
every prime factor of the generating sum is at most the new output.

The bridge is that a multiple of a still missing p forces a whole
progression: the same prime q works for all earlier outputs q*m with
1 <= m < p. Thus a later blocked test of p would have to occur at
one of the steps covered by the bound. Neither hypothesis is proved here.
-/

namespace OMA.R_oeis_a337136_R1_H1_R1
open OMA.S_oeis_a337136

def H1 : Prop := ∀ a, IsA337136 a → ∀ p : ℕ, p.Prime → 2 < p →
  ∃ i n, 3 ≤ i ∧ i ≤ n ∧ p ∣ a i ∧ p ∣ a (n-2) + a (n-1)

def H2 : Prop := ∀ a, IsA337136 a → ∀ n : ℕ, 3 ≤ n →
  (∃ j, 1 ≤ j ∧ j < n ∧ a n ∣ a j) →
  ∀ r : ℕ, r.Prime → r ∣ a (n-2) + a (n-1) → r ≤ a n

lemma common {q x s : ℕ} (hq : q.Prime) (hx : q ∣ x) (hs : q ∣ s) :
    Nat.gcd x s ≠ 1 := by
  intro e
  have d := Nat.dvd_gcd hx hs
  rw [e] at d
  exact hq.ne_one (Nat.eq_one_of_dvd_one d)

lemma below {a : ℕ → ℕ} (ha : IsA337136 a) {p j : ℕ} (hp : p.Prime)
    (hj : 3 ≤ j) (hs : p ∣ a (j-2) + a (j-1))
    (miss : ∀ k, 1 ≤ k → k ≤ j → a k ≠ p) : a j < p := by
  have unused : ∀ k ∈ Finset.Ico 1 j, a k ≠ p := by
    intro k hk
    obtain ⟨hl,hr⟩ := Finset.mem_Ico.mp hk
    exact miss k hl hr.le
  exact lt_of_le_of_ne ((ha.2.2 j hj).2
    ⟨hp.one_le, unused, common hp (dvd_refl _) hs⟩) (miss j (by omega) le_rfl)

/-- A term divisible by a missing prime forces one entire progression
strictly before its index. The same q is used for every m. -/
lemma progression {a : ℕ → ℕ} (ha : IsA337136 a) {p i : ℕ}
    (hp : p.Prime) (hi : 3 ≤ i) (hd : p ∣ a i)
    (miss : ∀ k, 1 ≤ k → k ≤ i → a k ≠ p) :
    ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ p * q ∣ a i ∧
      ∀ m : ℕ, 1 ≤ m → m < p → ∃ j, 1 ≤ j ∧ j < i ∧ a j = m * q := by
  let s := a (i-2) + a (i-1)
  let q := (Nat.gcd (a i) s).minFac
  have hq : q.Prime := Nat.minFac_prime (ha.2.2 i hi).1.2.2
  have qs : q ∣ s := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
  have qi : q ∣ a i := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
  have ai : 0 < a i := (ha.2.2 i hi).1.1
  have neq : q ≠ p := by
    intro e
    exact (Nat.not_le_of_lt (below ha hp hi (e ▸ qs) miss)) (Nat.le_of_dvd ai hd)
  have pq : p * q ∣ a i := by
    obtain ⟨k,hk⟩ := hd
    rw [hk] at qi ⊢
    exact Nat.mul_dvd_mul_left p ((hq.dvd_mul.mp qi).resolve_left
      (fun d => neq ((Nat.dvd_prime hp).mp d |>.resolve_left hq.ne_one)))
  refine ⟨q,hq,neq,pq,?_⟩
  intro m hm lt
  have small : m * q < a i :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt hq.pos) (Nat.le_of_dvd ai pq)
  by_contra h
  have unused : ∀ k ∈ Finset.Ico 1 i, a k ≠ m * q := by
    intro k hmem e
    obtain ⟨hk,hl⟩ := Finset.mem_Ico.mp hmem
    exact h ⟨k,hk,hl,e⟩
  exact (Nat.not_le_of_lt small) ((ha.2.2 i hi).2
    ⟨Nat.mul_pos hm hq.pos, unused, common hq (dvd_mul_left _ _) qs⟩)

theorem main : H1 → H2 → OMA.R_oeis_a337136_R1.H1 := by
  intro h₁ h₂ a ha p hp hodd
  obtain ⟨i,n,hi,hin,hd,hs⟩ := h₁ a ha p hp hodd
  by_contra h
  have miss : ∀ k, 1 ≤ k → a k ≠ p := fun k hk e => h ⟨k,hk,e⟩
  have hn := hi.trans hin
  have lt := below ha hp hn hs (fun k hk _ => miss k hk)
  obtain ⟨q,_,_,_,hprog⟩ := progression ha hp hi hd (fun k hk _ => miss k hk)
  obtain ⟨j,hj,hji,e⟩ := hprog (a n) (ha.2.2 n hn).1.1 lt
  exact (Nat.not_le_of_lt lt) (h₂ a ha n hn
    ⟨j,hj,lt_of_lt_of_le hji hin,q,e⟩ p hp hs)

end OMA.R_oeis_a337136_R1_H1_R1
