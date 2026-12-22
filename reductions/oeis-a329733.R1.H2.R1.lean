import OMAReductions.R_oeis_a329733_R1
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Reduction of the converse of Peter Kagey's record-position conjecture for
OEIS A329733. Restrict comparisons to a finite initial range and the interval
from the previous prime. The exceptional sign is isolated for a family of
three simultaneous twin-prime pairs. The close-prime comparison in the
accompanying argument uses six cube classes and two common multiples.

The binomial certificate below is the even case of M. El Bachraoui, "Primes
in the interval [2n, 3n]", International Journal of Contemporary Mathematical
Sciences 1 (2006), 617–621. The Lean certificate appeared in A329733 PR 218057. -/

namespace OMA.R_oeis_a329733_R1_H2_R1


/-- For t < p ≤ 4t, a base-p carry in 2t + 4t forces a carry in t + 2t. -/
theorem medium_carry {t p : Nat} (lo : t < p) (hi : p ≤ 4*t)
    (carry : p ≤ (2*t)%p + (4*t)%p) : p ≤ t%p+(2*t)%p := by
  rw [Nat.mod_eq_of_lt lo]
  by_cases h : 2*t < p
  · rw [Nat.mod_eq_of_lt h] at carry ⊢
    by_cases h3 : p ≤ 3*t
    · omega
    · rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)] at carry
      omega
  · have h2 : p ≤ 2*t := by omega
    have r2 : (2*t)%p = 2*t-p := by
      rw [Nat.mod_eq_sub_mod h2,Nat.mod_eq_of_lt (by omega)]
    rw [r2] at carry ⊢
    by_cases h3 : 2*p ≤ 3*t
    · omega
    · have s1 : p ≤ 4*t-p := by omega
      have s2 : 4*t-p-p < p := by omega
      rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_sub_mod s1,Nat.mod_eq_of_lt s2] at carry
      omega

theorem dyadic_linear (k : Nat) (hk : 8 ≤ k) : 10*(2*k+5) ≤ 2^k := by
  obtain ⟨j,rfl⟩ := Nat.le.dest hk
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 8+(j+1)=(8+j)+1 by omega, Nat.pow_succ]
    omega

theorem geometric_bracket (t : Nat) (ht : 65536 ≤ t) :
    ∃ k, 8 ≤ k ∧ 4^k ≤ t ∧ t < 4^(k+1) := by
  have covers (n : Nat) : ∃ k, 8 ≤ k ∧ 4^k ≤ 65536+n ∧ 65536+n < 4^(k+1) := by
    induction n with
    | zero => exact ⟨8,by decide,by decide,by decide⟩
    | succ n ih =>
      obtain ⟨k,hk,lo,hi⟩ := ih
      by_cases grow : 65536+(n+1) < 4^(k+1)
      · exact ⟨k,hk,by omega,grow⟩
      · exact ⟨k+1,by omega,by omega,by rw [Nat.pow_succ 4 (k+1)]; omega⟩
  obtain ⟨j,rfl⟩ := Nat.le.dest ht
  exact covers j

theorem exp_comparison {t s : Nat} (ht : 65536 ≤ t) (sq : s*s ≤ 6*t) :
    (6*t)^(2*s) ≤ 2^t := by
  obtain ⟨k,hk,lo,hi⟩ := geometric_bracket t ht
  have pow4 : 4^k = 2^k * 2^k := by
    rw [← Nat.pow_add,← Nat.two_mul, Nat.pow_mul]
  rw [Nat.pow_succ, pow4] at hi
  rw [pow4] at lo
  have small : s ≤ 5*2^k := by
    by_cases h : s ≤ 5*2^k
    · exact h
    · have hs : (5*2^k)*(5*2^k) ≤ s*s := Nat.mul_le_mul (by omega) (by omega)
      have eq : (5*2^k)*(5*2^k) = (2^k*2^k)*(5*5) := by ac_rfl
      rw [eq] at hs
      omega
  have base : 6*t ≤ 2^(2*k+5) := by
    rw [Nat.pow_add, Nat.pow_mul]
    change 6*t ≤ 4^k*32
    rw [pow4]
    omega
  have step := Nat.mul_le_mul_right (2^k) (dyadic_linear k hk)
  have sm := Nat.mul_le_mul_left (2*(2*k+5)) small
  have expo : (2*k+5)*(2*s) ≤ t := by
    calc
      (2*k+5)*(2*s) = (2*(2*k+5))*s := by ac_rfl
      _ ≤ (2*(2*k+5))*(5*2^k) := sm
      _ = (10*(2*k+5))*2^k := by
        change (2*(2*k+5))*(5*2^k) = ((2*5)*(2*k+5))*2^k
        ac_rfl
      _ ≤ 2^k*2^k := step
      _ ≤ t := lo
  exact Nat.le_trans (Nat.pow_le_pow_left base _)
    (by rw [←Nat.pow_mul];exact Nat.pow_le_pow_right (by decide) expo)

/-- The factorial ratio for F(k) = choose (3k) k grows by a factor of at least six. -/
theorem six_step {k : Nat} (hk : 4 ≤ k) :
    6 * ((2*k+1)*(2*k+2)) ≤ 3*((3*k+1)*(3*k+2)) := by
  obtain ⟨u,rfl⟩ := Nat.le.dest hk
  grind

theorem binomial_growth (F : Nat → Nat)
    (ratio : ∀ k, F (k+1) * ((2*k+1)*(2*k+2)) = F k * (3*((3*k+1)*(3*k+2))))
    (t : Nat) (ht : 4 ≤ t) : 6^t*F t ≤ F (2*t) := by
  have step (k : Nat) (hk : 4 ≤ k) : 6*F k ≤ F (k+1) := by
    have h := Nat.mul_le_mul_left (F k) (six_step hk)
    rw [←ratio] at h
    have e : F k*(6*((2*k+1)*(2*k+2))) = (6*F k)*((2*k+1)*(2*k+2)) := by ac_rfl
    rw [e] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.mul_pos (by omega) (by omega))
  have grow (j : Nat) : 6^j*F t ≤ F (t+j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.pow_succ,show (6^j*6)*F t = 6*(6^j*F t) by ac_rfl]
      exact Nat.le_trans (Nat.mul_le_mul_left 6 ih) (step (t+j) (by omega))
  simpa [Nat.two_mul] using grow t

theorem impossible_upper {t s lhs rhs : Nat} (large : 65536 ≤ t) (sqr : s*s ≤ 6*t)
    (pos : 0 < rhs) (lower : 6^t*rhs ≤ lhs)
    (upper : lhs ≤ (6*t)^s*4^t*rhs) : False := by
  have bounded := Nat.le_of_mul_le_mul_right (Nat.le_trans lower upper) pos
  have sqb := Nat.mul_le_mul bounded bounded
  have eqleft : 6^t*6^t = 36^t := by rw [←Nat.mul_pow]
  have eqright : (6*t)^s*4^t*((6*t)^s*4^t)=(6*t)^(2*s)*16^t := by
    rw [Nat.two_mul, Nat.pow_add,show 16=4*4 by decide,Nat.mul_pow 4 4 t]
    ac_rfl
  rw [eqleft,eqright] at sqb
  have h := Nat.le_trans sqb (Nat.mul_le_mul_right (16^t) (exp_comparison large sqr))
  rw [←Nat.mul_pow] at h
  have lt : 32^t < 36^t := Nat.pow_lt_pow_left (by decide) (by omega)
  exact Nat.not_le_of_lt lt h



open Finset


private theorem comparison_of_carries {t p : ℕ} (ht : 6 ≤ t) (hp : p.Prime)
    (lo : t < p) (hi : p ≤ 4*t) :
    ((6*t).choose (2*t)).factorization p ≤ ((3*t).choose t).factorization p := by
  have square : 6*t < p^2 := by nlinarith
  rw [Nat.factorization_choose hp (by omega) (b := 2) (Nat.log_lt_of_lt_pow (by omega) square),
    Nat.factorization_choose hp (by omega) (b := 2) (Nat.log_lt_of_lt_pow (by omega) (by omega : 3*t < p^2))]
  apply Finset.card_le_card
  intro i hi'
  obtain ⟨hin,hcarry⟩ := Finset.mem_filter.mp hi'
  have : i = 1 := by have := Finset.mem_Ico.mp hin; omega
  subst i
  have argB : 6*t-2*t = 4*t := by omega
  have argC : 3*t-t = 2*t := by omega
  refine Finset.mem_filter.mpr ⟨hin,?_⟩
  simpa only [pow_one,argC] using medium_carry lo hi (by simpa only [pow_one,argB] using hcarry)

private theorem padded_factorization {n k u : ℕ} (hk : k ≤ n) (hu : n ≤ u) :
    ∏ p ∈ (Finset.range (u+1)).filter Nat.Prime, p^(n.choose k).factorization p = n.choose k := by
  calc
    _ = ∏ p ∈ Finset.range (u+1), p^(n.choose k).factorization p := by
       apply Finset.prod_filter_of_ne
       intro p hp he
       by_contra h
       exact he (by rw [Nat.factorization_eq_zero_of_not_prime _ h, pow_zero])
    _ = ∏ p ∈ Finset.range (n+1), p^(n.choose k).factorization p := by
       symm
       apply Finset.prod_subset (by intro x hx; apply Finset.mem_range.mpr; have := Finset.mem_range.mp hx; omega)
       intro p hp hpn
       rw [Nat.factorization_choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hpn),pow_zero]
    _ = _ := Nat.prod_pow_factorization_choose _ _ hk

private theorem binomial_no_prime {t : ℕ} (ht : 6 ≤ t)
    (absent : ∀ p, p.Prime → 4*t < p → p ≤ 6*t → False) :
    (6*t).choose (2*t) ≤ (6*t)^((6*t).sqrt)*4^t*((3*t).choose t) := by
  let S := (Finset.range (6*t+1)).filter Nat.Prime
  let f (p : ℕ) := p^((6*t).choose (2*t)).factorization p
  let g (p : ℕ) := p^((3*t).choose t).factorization p
  let m (p : ℕ) := if p ≤ t then p else 1
  let s (p : ℕ) := if p ≤ (6*t).sqrt then 6*t else 1
  have bound (p : ℕ) (member : p ∈ S) : f p ≤ s p * m p * g p := by
    obtain ⟨hp6,hp⟩ := Finset.mem_filter.mp member
    have up := Finset.mem_range.mp hp6
    have gpos : 0 < g p := pow_pos hp.pos _
    have mpos : 0 < m p := by dsimp [m]; split <;> first | exact hp.pos | decide
    by_cases small : p ≤ (6*t).sqrt
    · simp only [s,if_pos small]
      exact (Nat.pow_factorization_choose_le (by omega) : f p ≤ 6*t).trans (Nat.le_trans (Nat.le_mul_of_pos_right _ mpos) (Nat.le_mul_of_pos_right _ gpos))
    have leone := Nat.factorization_choose_le_one (k := 2*t) (Nat.sqrt_lt'.mp (Nat.lt_of_not_ge small))
    simp only [s,if_neg small,one_mul]
    by_cases mid : p ≤ t
    · simp only [m, if_pos mid]
      exact (show f p ≤ p by simpa [f] using Nat.pow_le_pow_right hp.pos leone).trans (by nlinarith)
    · simp only [m,if_neg mid,one_mul]
      exact Nat.pow_le_pow_right hp.pos (comparison_of_carries ht hp (by omega) (by by_contra h; exact absent p hp (by omega) (by omega)))
  have prodSmall : ∏ p ∈ S, s p ≤ (6*t)^((6*t).sqrt) := by
    change (∏ p ∈ S, if p ≤ (6*t).sqrt then 6*t else 1) ≤ _
    rw [← Finset.prod_filter,Finset.prod_const]
    apply Nat.pow_le_pow_right (by omega)
    have sub : S.filter (· ≤ (6*t).sqrt) ⊆ Finset.Icc 1 ((6*t).sqrt) := by
      intro p hp
      obtain ⟨hs,hp'⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hs).2.one_lt.le,hp'⟩
    simpa using Finset.card_le_card sub
  have prodMid : ∏ p ∈ S, m p ≤ 4^t := by
    apply le_trans ?_ (primorial_le_four_pow t)
    change (∏ p ∈ S, if p ≤ t then p else 1) ≤ ∏ p ∈ (Finset.range (t+1)).filter Nat.Prime, p
    rw [← Finset.prod_filter]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hs,hl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),(Finset.mem_filter.mp hs).2⟩
    · intro p hp _
      exact (Finset.mem_filter.mp hp).2.one_lt.le
  have tot := Finset.prod_le_prod' (s := S) bound
  simp only [Finset.prod_mul_distrib] at tot
  have hb : (∏ p ∈ S, f p) = (6*t).choose (2*t) := padded_factorization (by omega) (by omega)
  have hc : (∏ p ∈ S, g p) = (3*t).choose t := padded_factorization (by omega) (by omega)
  rw [hb,hc] at tot
  exact tot.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul prodSmall prodMid))

private theorem factorial_ratio (k : ℕ) :
    (3*(k+1)).choose (k+1) * ((2*k+1)*(2*k+2)) =
    (3*k).choose k * (3*((3*k+1)*(3*k+2))) := by
  have a := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ 3*k)
  have b := Nat.choose_mul_factorial_mul_factorial (by omega : k+1 ≤ 3*(k+1))
  rw [show 3*k-k = 2*k by omega] at a
  rw [show 3*(k+1)-(k+1) = 2*k+2 by omega, show 3*(k+1) = 3*k+3 by omega] at b
  simp only [Nat.factorial_succ] at b
  have c : k.factorial * (2*k).factorial * (k+1) > 0 := by positivity
  apply Nat.eq_of_mul_eq_mul_right c
  rw [show 3*(k+1) = 3*k+3 by omega]
  calc
    _ = (3*k+3).choose (k+1) * ((k+1)*k.factorial) *
        ((2*k+2)*((2*k+1)*(2*k).factorial)) := by ring
    _ = (3*k+3)*((3*k+2)*((3*k+1)*(3*k).factorial)) := b
    _ = _ := by rw [← a]; ring

/-- The even case of El Bachraoui's 2006 prime interval argument. -/
theorem prime_between_four_and_six (t : ℕ) (ht : 65536 ≤ t) :
    ∃ p, p.Prime ∧ 4*t < p ∧ p < 6*t := by
  by_contra! h
  have absent (p : ℕ) (hp : p.Prime) (lo : 4*t < p) (hi : p ≤ 6*t) : False := by
    have eq : p = 6*t := by have := h p hp lo; omega
    subst p
    exact (Nat.not_prime_mul (by decide : 6 ≠ 1) (by omega : t ≠ 1)) hp
  exact impossible_upper ht (Nat.sqrt_le _)
    (Nat.choose_pos (by omega : t ≤ 3*t))
    (by simpa only [show 3*(2*t)=6*t by omega] using binomial_growth (fun i => (3*i).choose i) factorial_ratio t (by omega))
    (binomial_no_prime (by omega) absent)

open OMA.S_oeis_a329733

/-- Verify records at the odd primes in the finite initial range. -/
def H1 : Prop := ∀ q : ℕ, q < 2^22 → q.Prime → q ≠ 2 → ∀ k < q, a k < a q

/-- Compare a large prime with the indices in its final prime gap. The lower-prime
comparison at the simultaneous sextuple is assigned to the third hypothesis. -/
def H2 : Prop := ∀ p q : ℕ, 2^20 ≤ p → 2^22 ≤ q → p.Prime → q.Prime → p < q →
  100*q ≤ 151*p → (∀ r, p < r → r < q → ¬r.Prime) →
  ∀ k, p ≤ k → k < q →
    ¬(k=p ∧ q=p+2 ∧ ((3*p+1)/2).Prime ∧ ((3*p+5)/2).Prime ∧
      (3*p+2).Prime ∧ (3*p+4).Prime) → a k < a q

/-- Settle the sign of the comparison for the one surviving boundary configuration. -/
def H3 : Prop := ∀ p : ℕ, 2^22 ≤ p+2 → p.Prime → (p+2).Prime →
  ((3*p+1)/2).Prime → ((3*p+5)/2).Prime → (3*p+2).Prime → (3*p+4).Prime →
  a p < a (p+2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a329733_R1.H2 := by
  intro finite ordinary special q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro primeOrZero
    obtain rfl | ⟨hq,odd⟩ := primeOrZero
    · intro k hk
      omega
    by_cases small : q < 2^22
    · exact finite q small hq odd
    obtain ⟨s,hs,slow,shigh⟩ := prime_between_four_and_six (q/8) (by omega)
    let p := Nat.findGreatest Nat.Prime (q-1)
    have previous : p.Prime := Nat.findGreatest_spec (m := s) (by omega) hs
    have sp : s ≤ p := Nat.le_findGreatest (by omega) hs
    have pq : p < q := by have := Nat.findGreatest_le (P := Nat.Prime) (q-1); dsimp [p];omega
    have gap (r : ℕ) (pr : p < r) (rq : r < q) : ¬r.Prime :=
      Nat.findGreatest_is_greatest pr (by omega)
    obtain ⟨t,ht,tlow,thigh⟩ := prime_between_four_and_six ((p+3)/4) (by omega)
    have qt : q ≤ t := by
      by_contra! bad
      exact gap t (by omega) bad ht
    have ratio : 100*q ≤ 151*p := by omega
    have last (k : ℕ) (pk : p ≤ k) (kq : k < q) : a k < a q := by
      by_cases except : k=p ∧ q=p+2 ∧ ((3*p+1)/2).Prime ∧
          ((3*p+5)/2).Prime ∧ (3*p+2).Prime ∧ (3*p+4).Prime
      · obtain ⟨kp,qp,h1,h2,h3,h4⟩ := except
        have step := special p (by omega) previous (qp ▸ hq) h1 h2 h3 h4
        calc a k = a p := congrArg a kp
             _ < a (p+2) := step
             _ = a q := congrArg a qp.symm
      · exact ordinary p q (by omega) (by omega) previous hq pq ratio gap k pk kq except
    intro k kq
    by_cases earlier : k < p
    · have rec_p := ih p pq (Or.inr ⟨previous,by omega⟩)
      exact (rec_p k earlier).trans (last p (Nat.le_refl _) pq)
    · exact last k (by omega) kq

end OMA.R_oeis_a329733_R1_H2_R1
