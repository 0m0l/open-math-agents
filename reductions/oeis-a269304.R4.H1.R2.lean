import OMAReductions.R_oeis_a269304_R4

/- A269304: descent on even starts by comparing factorizations of step n - 1.
For n = pk with greatest prime factor p, a smaller admissible q in
(q+1)t = (p+1)k gives t > k, hence qt < pk but step (qt) = step (pk).
Only the least admissible prime for each such product needs further work. -/

namespace OMA.R_oeis_a269304_R4_H1_R2

open OMA.S_oeis_a269304

/-- Powers of two above 2: descend from their first image to a smaller even orbit. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → (∀ r ∈ k.primeFactors, r ≤ 2) →
    ∃ m : ℕ, 0 < m ∧ m % 2 = 0 ∧ m < 2*k ∧
      ∃ i j : ℕ, (step^[i]) (3*k+1) = (step^[j]) m

/-- Odd largest prime, with no smaller admissible prime giving an even collision. -/
def H2 : Prop :=
  ∀ p k : ℕ, p.Prime → 2 < p → 0 < k → k % 2 = 0 →
    (∀ r ∈ k.primeFactors, r ≤ p) →
    (∀ q t : ℕ, q.Prime → q < p → 0 < t → t % 2 = 0 →
      (q+1)*t = (p+1)*k → ∃ r ∈ t.primeFactors, q < r) →
    ∃ m : ℕ, 0 < m ∧ m % 2 = 0 ∧ m < p*k ∧
      ∃ i j : ℕ, (step^[i]) ((p+1)*k+1) = (step^[j]) m

lemma image (p k : ℕ) (hp : p.Prime) (hk : 0 < k)
    (smooth : ∀ r ∈ k.primeFactors, r ≤ p) : step (p*k) = (p+1)*k+1 := by
  have mem : p ∈ (p*k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p k, (Nat.mul_pos hp.pos hk).ne'⟩
  have top : (p*k).primeFactors.sup id = p := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := id) mem)
    intro r hr
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hr
    rcases prime.dvd_mul.mp dvd with h | h
    · exact Nat.le_of_dvd hp.pos h
    · exact smooth r (Nat.mem_primeFactors.mpr ⟨prime,h,hk.ne'⟩)
  unfold step
  rw [top, max_eq_right hp.one_lt.le, Nat.mul_div_cancel_left k hp.pos, add_mul, one_mul]

lemma descent (small : H1) (large : H2) (n : ℕ) (hn : 2 < n) (even : n%2 = 0) :
    ∃ m : ℕ, 0 < m ∧ m%2 = 0 ∧ m < n ∧
      ∃ i j : ℕ, (step^[i]) (step n) = (step^[j]) m := by
  have mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero even, by omega⟩
  obtain ⟨p,hp,htop⟩ := Finset.exists_mem_eq_sup _ ⟨2,mem⟩ id
  obtain ⟨prime, k, hk⟩ : p.Prime ∧ ∃ k, n = p*k :=
    ⟨(Nat.mem_primeFactors.mp hp).1, (Nat.mem_primeFactors.mp hp).2.1⟩
  subst n
  have pos : 0 < k := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hn; omega)
  have smooth : ∀ r ∈ k.primeFactors, r ≤ p := by
    intro r hr
    have hr' : r ∈ (p*k).primeFactors := by
      rw [Nat.primeFactors_mul prime.ne_zero pos.ne']
      exact Finset.mem_union_right _ hr
    exact (Finset.le_sup (f := id) hr').trans htop.le
  rw [image p k prime pos smooth]
  rcases prime.eq_two_or_odd with h | h
  · subst p
    exact small k (by omega) smooth
  rw [Nat.mul_mod, h, one_mul, Nat.mod_mod] at even
  by_cases minimal : ∀ q t : ℕ, q.Prime → q < p → 0 < t → t%2 = 0 →
      (q+1)*t = (p+1)*k → ∃ r ∈ t.primeFactors, q < r
  · exact large p k prime (by have := prime.two_le; omega) pos even smooth minimal
  push Not at minimal
  obtain ⟨q,t,hq,lt,ht,et,eq,st⟩ := minimal
  have kt : k < t := by
    by_contra! hle
    have e := Nat.mul_le_mul_left (q+1) hle
    have f : (q+1)*k < (p+1)*k := Nat.mul_lt_mul_of_pos_right (Nat.succ_lt_succ lt) pos
    omega
  have smaller : q*t < p*k := by
    rw [add_mul, add_mul, one_mul, one_mul] at eq
    omega
  refine ⟨q*t, Nat.mul_pos hq.pos ht, ?_, smaller, 0, 1, ?_⟩
  · rw [Nat.mul_mod, et, mul_zero]; rfl
  · change (p+1)*k+1 = step (q*t)
    rw [image q t hq ht st, eq]

theorem main : H1 → H2 → OMA.R_oeis_a269304_R4.H1 := by
  intro small large
  suffices ∀ n : ℕ, 0 < n → n % 2 = 0 →
      ∃ i j : ℕ, (step^[i]) n = (step^[j]) 1 from
    fun n hn _ he => this n hn he
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn he
    by_cases h : n = 2
    · subst n
      exact ⟨2, 3, by decide +kernel⟩
    obtain ⟨m,hm,em,lt,i,j,meet⟩ := descent small large n (by omega) he
    obtain ⟨u,v,eq⟩ := ih m lt hm em
    refine ⟨u+i+1, j+v, ?_⟩
    rw [Function.iterate_succ_apply, Function.iterate_add_apply, meet,
        Function.Commute.iterate_iterate_self step u j m, eq, Function.iterate_add_apply]

end OMA.R_oeis_a269304_R4_H1_R2
