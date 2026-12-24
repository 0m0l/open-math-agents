import OMAStatements.S_oeis_a370115

/-!
Inverse search for OEIS A370115
Credit: @HilbertsProgram42

Fix the derivative d and a repeated prime p. The digit product and p^2
force a common multiple L dividing any candidate. The three obstructions
concern the forced divisor alone, one extra prime, and a composite residual.
In the last case q is bounded by a quadratic inequality and m by d.
The final prime is recovered by division, even if it already divides m.
-/

namespace OMA.R_oeis_a370115_R2

open OMA.S_oeis_a370115
open Finset

theorem widen {m : ℕ} {s : Finset ℕ} (hm : m ≠ 0) (h : m.primeFactors ⊆ s) :
    arithDeriv m = ∑ p ∈ s, m / p * m.factorization p := by
  apply sum_subset h
  intro p _ hp
  have he : m.factorization p = 0 := by
    rw [Nat.factorization_eq_zero_iff]
    by_cases h₁ : Nat.Prime p
    · exact Or.inr (Or.inl fun h₂ => hp (Nat.mem_primeFactors.mpr ⟨h₁,h₂,hm⟩))
    · exact Or.inl h₁
  rw [he, mul_zero]

theorem distribute (a m p : ℕ) :
    a * m / p * m.factorization p = a * (m / p * m.factorization p) := by
  by_cases h : p ∣ m
  · rw [Nat.mul_div_assoc _ h, mul_assoc]
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

theorem product {m t : ℕ} (hm : m ≠ 0) (ht : t ≠ 0) :
    arithDeriv (m*t) = arithDeriv m * t + m * arithDeriv t := by
  rw [widen hm (subset_union_left (s₂ := t.primeFactors)),
      widen ht (subset_union_right (s₁ := m.primeFactors)), sum_mul, mul_sum, ← sum_add_distrib]
  unfold arithDeriv
  rw [Nat.primeFactors_mul hm ht]
  apply sum_congr rfl
  intro p _
  rw [Nat.factorization_mul hm ht, Finsupp.add_apply, mul_add, distribute,
    Nat.mul_comm m t, distribute, Nat.mul_comm t]

theorem at_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  simp [arithDeriv, hp.primeFactors, hp.factorization_self, Nat.div_self hp.pos]

theorem positive {n : ℕ} (h : 1 < n) : 0 < arithDeriv n := by
  have hp := Nat.minFac_prime (n := n) (by omega)
  have hd := Nat.minFac_dvd n
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hd, show n ≠ 0 by omega⟩
  have hdiv := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n) hd) hp.pos
  exact lt_of_lt_of_le (Nat.mul_pos hdiv ((hp.dvd_iff_one_le_factorization (by omega)).mp hd))
    (single_le_sum (f := fun p => n / p * n.factorization p) (fun _ _ => Nat.zero_le _) hm)

/-- The test used to require a second copy, or to forbid it. -/
theorem repeated {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    p ∣ arithDeriv n ↔ p * p ∣ n := by
  obtain ⟨u, rfl⟩ := hd
  rw [product hp.ne_zero (right_ne_zero_of_mul hn), at_prime hp, one_mul,
    Nat.dvd_add_left (dvd_mul_right p (arithDeriv u)), mul_dvd_mul_iff_left hp.ne_zero]

theorem squarefree_test {n : ℕ} (hn : n ≠ 0) :
    Squarefree n ↔ Nat.gcd n (arithDeriv n) = 1 := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h
    by_contra he
    have hp := Nat.minFac_prime he
    have hd := Nat.minFac_dvd (n.gcd (arithDeriv n))
    have ha := hd.trans (Nat.gcd_dvd_left _ _)
    exact h _ hp ((repeated hn hp ha).mp (hd.trans (Nat.gcd_dvd_right _ _)))
  · intro h p hp hd
    have h₁ := (dvd_mul_right p p).trans hd
    exact hp.not_dvd_one (h ▸ Nat.dvd_gcd h₁ ((repeated hn hp h₁).mpr hd) :
      p ∣ 1)

theorem final_factor {m r d : ℕ} (hm : 1 < m) (hr : r.Prime) (h : arithDeriv (m*r) = d) :
    (d-m) % arithDeriv m = 0 ∧ (d-m) / arithDeriv m = r := by
  rw [← h, product (by omega) hr.ne_zero, at_prime hr, mul_one, Nat.add_sub_cancel,
      Nat.mul_comm, Nat.mul_mod_left, Nat.mul_div_cancel _ (positive hm)]
  exact ⟨rfl,rfl⟩

/-- A composite residual factor q*u with 2 ≤ q ≤ u. -/
theorem branch_bound {m q u : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hu : q ≤ u) :
    arithDeriv m * q * q + 2 * m * q ≤ arithDeriv (m * (q * u)) := by
  have h : 1 < u := hq.one_lt.trans_le hu
  rw [product hm (Nat.mul_ne_zero hq.ne_zero (by omega)),
      product hq.ne_zero (by omega), at_prime hq, one_mul]
  calc
    _ = arithDeriv m * (q * q) + m * (q + q * 1) := by ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu))
      (Nat.mul_le_mul_left _ (Nat.add_le_add hu (Nat.mul_le_mul_left q (positive h))))

/-- The forced divisor already accounts for the whole candidate. -/
def H1 : Prop :=
  ∀ d p : ℕ, 0 < d → p.Prime → p ∣ d →
    arithDeriv (Nat.lcm (p*p) (primExp d)) ≠ d

/-- A single extra prime would be uniquely determined by the digits. -/
def H2 : Prop :=
  ∀ d p : ℕ, 0 < d → p.Prime → p ∣ d →
    let m := Nat.lcm (p*p) (primExp d)
    m + 2 * arithDeriv m ≤ d → (d-m) % arithDeriv m = 0 →
    ¬ Nat.Prime ((d-m) / arithDeriv m)

/-- Composite residuals require a small prime q and a bounded multiple m
    of L*q. Only the inverse quotient remains to be tested for primality. -/
def H3 : Prop :=
  ∀ d p : ℕ, 0 < d → p.Prime → p ∣ d →
    let L := Nat.lcm (p*p) (primExp d)
    ∀ q m : ℕ, q.Prime → arithDeriv L * q * q + 2 * L * q ≤ d →
      L * q ∣ m → 1 < m → m + q * arithDeriv m ≤ d →
      (d-m) % arithDeriv m = 0 → ¬ Nat.Prime ((d-m) / arithDeriv m)

theorem lower_estimate {m r q : ℕ} (hm : 1 < m) (hr : r.Prime) (hq : q ≤ r) :
    m + q * arithDeriv m ≤ arithDeriv (m*r) := by
  rw [product (by omega) hr.ne_zero, at_prime hr, mul_one, add_comm, mul_comm q]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a370115.main := by
  intro h₁ h₂ h₃ k hk he
  rw [squarefree_test hk.ne']
  by_contra hn
  let d := arithDeriv k
  let p := Nat.minFac (Nat.gcd k d)
  have hp : p.Prime := Nat.minFac_prime hn
  have hg : p ∣ Nat.gcd k d := Nat.minFac_dvd _
  have hpk := hg.trans (Nat.gcd_dvd_left k d)
  have hpd := hg.trans (Nat.gcd_dvd_right k d)
  have hd : 0 < d := positive (hp.one_lt.trans_le (Nat.le_of_dvd hk hpk))
  have hs := (repeated hk.ne' hp hpk).mp hpd
  let L := Nat.lcm (p*p) (primExp d)
  have hL : L ∣ k := Nat.lcm_dvd hs he
  obtain ⟨t, ht⟩ := hL
  have hk' : 0 < L*t := ht ▸ hk
  have hL0 := left_ne_zero_of_mul hk'.ne'
  have ht0 := right_ne_zero_of_mul hk'.ne'
  have hL1 : 1 < L := hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hL0)
    ((dvd_mul_right p p).trans (Nat.dvd_lcm_left _ _)))
  have heq : arithDeriv (L*t) = d := congrArg arithDeriv ht.symm
  by_cases ht1 : t = 1
  · rw [ht1, mul_one] at heq
    exact h₁ d p hd hp hpd heq
  by_cases htpr : t.Prime
  · obtain ⟨hmod, hr⟩ := final_factor hL1 htpr heq
    have hl := lower_estimate hL1 htpr htpr.two_le
    rw [heq] at hl
    exact h₂ d p hd hp hpd hl hmod (hr.symm ▸ htpr)
  let q := t.minFac
  have hq : q.Prime := Nat.minFac_prime ht1
  obtain ⟨u, hu⟩ : q ∣ t := Nat.minFac_dvd _
  have hu0 : u ≠ 0 := right_ne_zero_of_mul (hu ▸ ht0 : q*u ≠ 0)
  have hu1 : u ≠ 1 := by
    intro he1
    rw [he1, mul_one] at hu
    exact htpr (hu.symm ▸ hq)
  have hqu : q ≤ u := Nat.minFac_le_of_dvd (by omega) (hu ▸ dvd_mul_left u q : u ∣ t)
  have hb := branch_bound hL0 hq hqu
  rw [← hu, heq] at hb
  let r := u.minFac
  have hr : r.Prime := Nat.minFac_prime hu1
  have hru : r ∣ u := Nat.minFac_dvd _
  have hqr : q ≤ r := Nat.minFac_le_of_dvd hr.two_le
    (hru.trans (by rw [hu]; exact dvd_mul_left _ _))
  obtain ⟨v, hv⟩ := hru
  let m := L * q * v
  have hm : m*r = L*t := by
    rw [hu, hv]
    unfold m
    ring
  have hm0 := left_ne_zero_of_mul (hm.symm ▸ hk'.ne' : m*r ≠ 0)
  have hmq : L*q ∣ m := dvd_mul_right _ _
  have hm1 := hL1.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0)
    ((dvd_mul_right L q).trans hmq))
  have hmd : arithDeriv (m*r) = d := by rw [hm, heq]
  obtain ⟨hmod, hval⟩ := final_factor hm1 hr hmd
  have hl := lower_estimate hm1 hr hqr
  rw [hmd] at hl
  exact h₃ d p hd hp hpd q m hq hb hmq hm1 hl hmod (hval.symm ▸ hr)

end OMA.R_oeis_a370115_R2
