import OMAReductions.R_OeisA245211_conjecture_R2_H4_R2

/-
# Effective finiteness for A245211 at fixed support size

Put `k = ω(n)` and `x = k (τ(n) + 1)`. We prove that every positive fixed
point satisfies `x n rad(n)^2 ≤ x^(6^k)`. For a nonsquarefree
fixed point with k ≥ 4, `x ≤ p^2` for every prime divisor p. Thus every exponent is at most `2 * 6^k`. Substitution
in τ(n) gives an absolute bound on n in terms of k alone. We also prove
finiteness for arbitrary k and arbitrary positive fixed points, including
the squarefree case, by using the weaker inequality `x ≤ p^4`.

The proof makes two successive approximations from below to each normalized
prime-power moment. When the scales p and p^e are arranged in increasing
order, each next scale is bounded by x times the denominator accumulated at
smaller scales. Processing p cubes this bound, while processing p^e squares it.
This gives the exponent `6^k` independently of their order. The denominator
bound at each cut is retained as a further sieve in the two finite searches
for each k, separating squares from nonsquares.

The parent reduction supplies multiplicativity and the divisor-count bound.
The closed geometric identity also occurs in the two- and three-prime
arguments of open-math-agents PRs #275416 and #276790.

Credit: @para1lel
-/

namespace OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1

open Finset OeisA245211 OMA.R_OeisA245211_conjecture_R2_H4_R2

/-- A scale with weight d contributes at most a factor d+1 to the final exponent. -/
private theorem pack {ι : Type} (v d : ι → ℕ) (x : ℕ) (s : Finset ι)
    (pos : ∀ i ∈ s, 0 < v i)
    (step : ∀ i ∈ s, v i ≤ x * ∏ j ∈ s, if v j < v i then v j ^ d j else 1) :
    x * (∏ i ∈ s, v i ^ d i) ≤ x ^ (∏ i ∈ s, (d i + 1)) := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨i, hi, hmax⟩ := s.exists_max_image v h
    have bound (j : ι) (hj : j ∈ s) :
        v j ≤ x * ∏ k ∈ s.erase i, if v k < v j then v k ^ d k else 1 := by
      have hh := step j hj
      rw [← prod_erase_mul _ _ hi, if_neg (not_lt.mpr (hmax _ hj)), mul_one] at hh
      exact hh
    have ha := ih (s.erase i) (erase_ssubset hi)
      (fun j hj => pos j (mem_of_mem_erase hj)) (fun j hj => bound j (mem_of_mem_erase hj))
    have hb : v i ≤ x * ∏ k ∈ s.erase i, v k ^ d k := by
      apply (bound i hi).trans
      apply Nat.mul_le_mul_left
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro k hk
      split
      · exact le_rfl
      · exact Nat.one_le_pow _ _ (pos _ (mem_of_mem_erase hk))
    rw [← prod_erase_mul s (fun j => v j ^ d j) hi,
      ← prod_erase_mul s (fun j => d j + 1) hi, ← mul_assoc, pow_mul, pow_succ']
    exact Nat.mul_le_mul ha (Nat.pow_le_pow_left (hb.trans ha) _)

/-- Product approximation with a relative error of at most `s.card / t`. -/
private theorem total_error (s : Finset ℕ) (f g : ℕ → ℕ) (t : ℕ)
    (h : ∀ i ∈ s, f i ≤ g i ∧ t * g i ≤ t * f i + g i) :
    t * (∏ i ∈ s, g i) ≤ t * (∏ i ∈ s, f i) + s.card * (∏ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hh := h i (mem_insert_self _ _)
    have hs := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    linarith only [Nat.mul_le_mul_right (∏ j ∈ s, g j) hh.2,
      Nat.mul_le_mul_left (f i) hs,
      Nat.mul_le_mul_right (s.card * ∏ j ∈ s, g j) hh.1]

/-- The geometric remainder is exactly 1 after clearing the denominator. -/
private theorem closed (p e : ℕ) (hp : 2 ≤ p) :
    (p-1)^2 * (∑ j ∈ range (e+1), p^j * (j+1)) =
      (p * ((e+1) * (p-1) - 1)) * p^e + 1 := by
  have h0 : 1 ≤ p-1 := by omega
  induction e with
  | zero =>
    simp only [zero_add, sum_range_one, pow_zero, one_mul, mul_one]
    have h1 : p-1-1 + 1 = p-1 := Nat.sub_add_cancel h0
    have h2 : p-1+1 = p := Nat.sub_add_cancel (by omega)
    nlinarith [congrArg (fun z : ℕ => p*z) h1, congrArg (fun z : ℕ => (p-1)*z) h2]
  | succ e ih =>
    have h1 : 1 ≤ (e+1)*(p-1) := Nat.mul_pos (by omega) h0
    have h2 : 1 ≤ (e+1+1)*(p-1) := Nat.mul_pos (by omega) h0
    rw [sum_range_succ, mul_add, ih, pow_succ p e]
    have ht : ((e+1+1)*(p-1)-1) * p = ((e+1)*(p-1)-1) + (p-1)^2 * (e+1+1) := by
      have hh : p-1 + 1 = p := Nat.sub_add_cancel (by omega)
      conv_lhs => rhs; rw [← hh]
      nlinarith only [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2,
        congrArg (fun z => z*(p-1)) (Nat.sub_add_cancel h2)]
    linarith only [congrArg (fun z => z * p^e * p) ht]

/-- Below the first scale retain only the leading term. At the second cut
use the closed form with remainder 1. Beyond both scales use the exact value. -/
private theorem approx (p e t : ℕ) (hp : 2 ≤ p) (he : 0 < e) :
    let M := ∑ j ∈ range (e+1), p^j * (j+1)
    let D := if p^e < t then p^e else if p < t then (p-1)^2 else 1
    ∃ y : ℕ, 0 < y ∧ y * p^e ≤ D * M ∧
      (t ≤ p^e → y * p^e < D * M) ∧ t * (D * M) ≤ t * (y * p^e) + D * M := by
  intro M D
  have hpe : 0 < p^e := pow_pos (by omega) _
  have hM : p^e ≤ M := (Nat.le_mul_of_pos_left _ (Nat.succ_pos e)).trans (top_term_le e p)
  by_cases h : p^e < t
  · have hd : D = p^e := if_pos h
    refine ⟨M, hpe.trans_le hM, ?_⟩
    rw [hd, mul_comm M]
    exact ⟨le_rfl, fun hh => False.elim (by omega), Nat.le_add_right _ _⟩
  by_cases h' : p < t
  · have hd : D = (p-1)^2 := by simp [D, h, h']
    have hy : 0 < p * ((e+1) * (p-1) - 1) := Nat.mul_pos (by omega)
      (by have := Nat.le_mul_of_pos_right (e+1) (by omega : 0 < p-1); omega)
    refine ⟨_, hy, ?_⟩
    have hz : t ≤ D * M := (le_of_not_gt h).trans (hM.trans
      (Nat.le_mul_of_pos_left _ (by rw [hd]; exact pow_pos (by omega) _)))
    have hw : D * M = (p * ((e+1) * (p-1) - 1)) * p^e + 1 := hd.symm ▸ closed p e hp
    rw [hw] at hz ⊢
    rw [mul_add t, mul_one]
    exact ⟨by omega, fun _ => by omega, Nat.add_le_add_left hz _⟩
  · have hd : D = 1 := by simp [D, h, h']
    let R := ∑ j ∈ range e, p^j * (j+1)
    have hr : 0 < R := Finset.sum_pos (fun j _ => Nat.mul_pos (pow_pos (by omega) _) (by omega))
      (nonempty_range_iff.mpr he.ne')
    have hs : M = (e+1) * p^e + R := by rw [show M = R + p^e * (e+1) from sum_range_succ _ _, add_comm, mul_comm _ (e+1)]
    have hshift : p * R ≤ M := by
      dsimp only [M, R]
      rw [sum_range_succ', Finset.mul_sum]
      apply le_trans _ (Nat.le_add_right _ _)
      apply sum_le_sum
      intro j _
      rw [pow_succ', ← mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    refine ⟨e+1, Nat.succ_pos _, ?_⟩
    rw [hd, one_mul]
    have hsmall := (Nat.mul_le_mul_right R (le_of_not_gt h')).trans hshift
    refine ⟨by omega, fun _ => by omega, ?_⟩
    simpa only [hs, mul_add] using Nat.add_le_add_left hsmall (t * ((e+1) * p^e))

/-- The gap inequality used both to prove finiteness and to prune a search.
If any scale is unresolved, at least one approximation is strict. Since the
true product is integral, the numerator of the total error is at least 1. -/
theorem scale_gap {n : ℕ} (hn : 0 < n) (hfix : a n = n) (t : ℕ)
    (ht : ∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) :
    t ≤ n.primeFactors.card * (n.divisors.card + 1) *
        ∏ p ∈ n.primeFactors, if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1 := by
  let s := n.primeFactors
  let u (p : ℕ) := p ^ n.factorization p
  let w (p : ℕ) := ∑ j ∈ range (n.factorization p + 1), p^j * (j+1)
  let D (p : ℕ) := if u p < t then u p else if p < t then (p-1)^2 else 1
  have hap (p : ℕ) (hp : p ∈ s) : ∃ y : ℕ, 0 < y ∧ y * u p ≤ D p * w p ∧
      (t ≤ u p → y * u p < D p * w p) ∧ t * (D p * w p) ≤ t * (y * u p) + D p * w p := by
    exact approx p (n.factorization p) t (Nat.prime_of_mem_primeFactors hp).two_le
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)))
  choose! y hy using hap
  let f p := y p * u p
  let g p := D p * w p
  have hlt : (∏ p ∈ s, f p) < ∏ p ∈ s, g p := by
    apply prod_lt_prod (fun p hp => Nat.mul_pos (hy p hp).1
      (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)) (fun p hp => (hy p hp).2.1)
    obtain ⟨p, hp, hu⟩ := ht
    exact ⟨p, hp, (hy p hp).2.2.1 hu⟩
  have he := total_error s f g t fun p hp => ⟨(hy p hp).2.1, (hy p hp).2.2.2⟩
  have hf : (∏ p ∈ s, f p) = (∏ p ∈ s, y p) * n := by
    rw [show (∏ p ∈ s, f p) = (∏ p ∈ s, y p) * ∏ p ∈ s, u p from prod_mul_distrib,
      show (∏ p ∈ s, u p) = n from (Nat.prod_primeFactors_pow_factorization hn.ne').symm]
  have hg : (∏ p ∈ s, g p) = ((n.divisors.card + 1) * ∏ p ∈ s, D p) * n := by
    have hw : (∏ p ∈ s, w p) = n + n * n.divisors.card :=
      (prod_formula hn.ne').symm.trans ((sum_all_eq n hn).trans (by rw [hfix]))
    rw [show (∏ p ∈ s, g p) = (∏ p ∈ s, D p) * ∏ p ∈ s, w p from prod_mul_distrib, hw]
    ring
  rw [hf, hg] at hlt he
  have h1 := Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
  change t ≤ s.card * (n.divisors.card + 1) * ∏ p ∈ s, D p
  apply Nat.le_of_mul_le_mul_right _ hn
  linarith only [he, Nat.mul_le_mul_right (t * n) h1]

/-- Effective bound in terms of the divisor count, retaining the radical. -/
theorem weighted_bound {n : ℕ} (hn : 0 < n) (hfix : a n = n) :
    let x := n.primeFactors.card * (n.divisors.card + 1)
    x * ((∏ p ∈ n.primeFactors, p^2) * n) ≤ x ^ (6 ^ n.primeFactors.card) := by
  intro x
  let s := n.primeFactors
  let u (p : ℕ) := p ^ n.factorization p
  let v : ℕ ⊕ ℕ → ℕ := Sum.elim id u
  let d : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 2) (fun _ => 1)
  have hrs (i : ℕ ⊕ ℕ) (hi : i ∈ s.disjSum s) : 0 < v i ∧ ∃ p ∈ s, v i ≤ u p := by
    rcases mem_disjSum.mp hi with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact ⟨(Nat.prime_of_mem_primeFactors hp).pos, p, hp,
        Nat.le_self_pow (Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hp)) _⟩
    · exact ⟨pow_pos (Nat.prime_of_mem_primeFactors hp).pos _, p, hp, le_rfl⟩
  have hb (i : ℕ ⊕ ℕ) (hi : i ∈ s.disjSum s) :
      v i ≤ x * ∏ j ∈ s.disjSum s, if v j < v i then v j ^ d j else 1 := by
    apply (scale_gap hn hfix (v i) (hrs i hi).2).trans
    rw [prod_disjSum, ← prod_mul_distrib]
    apply Nat.mul_le_mul_left
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    change (if u p < v i then u p else if p < v i then (p-1)^2 else 1) ≤
      (if p < v i then p ^ 2 else 1) * (if u p < v i then (u p)^1 else 1)
    rw [pow_one]
    by_cases hpu : u p < v i
    · rw [if_pos hpu, if_pos hpu]
      apply Nat.le_mul_of_pos_left
      split
      · exact pow_pos (by omega) _
      · exact Nat.zero_lt_one
    · rw [if_neg hpu, if_neg hpu, mul_one]
      split
      · exact Nat.pow_le_pow_left (Nat.sub_le _ _) _
      · exact le_rfl
  have h := pack v d x (s.disjSum s) (fun i hi => (hrs i hi).1) hb
  rw [prod_disjSum, prod_disjSum] at h
  change x * ((∏ p ∈ s, p^2) * ∏ p ∈ s, (u p)^1) ≤ x ^ ((∏ _p ∈ s, (2+1)) * ∏ _p ∈ s, (1+1)) at h
  simp only [pow_one, prod_const, ← mul_pow, show (2+1)*(1+1) = 6 by decide] at h
  rw [show (∏ p ∈ s, u p) = n from (Nat.prod_primeFactors_pow_factorization hn.ne').symm] at h
  exact h

/-- Remove τ(n) from the bound using the local prime lower bound. -/
private theorem bound_of_cost {n c : ℕ} (hn : 0 < n) (hfix : a n = n)
    (hk : 0 < n.primeFactors.card)
    (hcost : ∀ p ∈ n.primeFactors, n.primeFactors.card * (n.divisors.card + 1) ≤ p^c) :
    let k := n.primeFactors.card
    n ≤ (k * ((c * 6^k + 1)^k + 1)) ^ (6^k) := by
  intro k
  let x := k * (n.divisors.card + 1)
  have hx : 0 < x := Nat.mul_pos hk (Nat.succ_pos _)
  have hn' : n ≤ x ^ (6^k) := by
    have hrad : 0 < ∏ p ∈ n.primeFactors, p^2 :=
      prod_pos (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
    exact (Nat.le_mul_of_pos_left _ hrad).trans ((Nat.le_mul_of_pos_left _ hx).trans
      (weighted_bound hn hfix))
  have he (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≤ c * 6^k := by
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    apply (Nat.pow_le_pow_iff_right hp2).mp
    rw [pow_mul]
    exact (Nat.le_of_dvd hn (Nat.ordProj_dvd n p)).trans
      (hn'.trans (Nat.pow_le_pow_left (hcost p hp) _))
  have hc : n.divisors.card ≤ (c * 6^k + 1)^k := by
    rw [card_divisors_prod hn.ne']
    calc _ ≤ ∏ _p ∈ n.primeFactors, (c * 6^k + 1) :=
              prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => Nat.succ_le_succ (he p hp))
         _ = _ := prod_const _
  exact hn'.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left k (Nat.succ_le_succ hc)) _)

/-- Finiteness for any fixed number of distinct prime divisors. This statement
also includes squarefree integers and makes no assumption on the least prime. -/
theorem finite_fixed_support (k : ℕ) :
    {n : ℕ | 0 < n ∧ n.primeFactors.card = k ∧ a n = n}.Finite := by
  have hfin := Set.finite_Icc 1 ((k * ((4 * 6^k + 1)^k + 1)) ^ (6^k) + 1)
  apply hfin.subset
  rintro n ⟨hn, rfl, hfix⟩
  refine ⟨hn, ?_⟩
  by_cases h : 0 < n.primeFactors.card
  · apply le_trans _ (Nat.le_add_right _ 1)
    apply bound_of_cost hn hfix h
    intro p hp
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have ha := @Nat.lt_two_pow_self n.primeFactors.card
    have hb := pow_card_le_tau hn.ne'
    have hc := prime_le_tau hn hfix hp
    have hv : n.divisors.card + 1 ≤ p^2 + 1 := by nlinarith
    have hw : n.primeFactors.card + 1 ≤ p^2 := by nlinarith
    linarith only [Nat.mul_le_mul_left n.primeFactors.card hv, Nat.mul_le_mul_right (p^2) hw, hw]
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hone := Nat.prod_primeFactors_pow_factorization hn.ne'
    rw [hempty, prod_empty] at hone
    exact hone.le.trans (Nat.le_add_left 1 _)

/-- A stronger explicit bound for the nonsquarefree range of the parent. -/
theorem support_bound {n : ℕ} (hn : 0 < n) (hfix : a n = n) (hk : 4 ≤ n.primeFactors.card)
    (hprime : ∀ p ∈ n.primeFactors, 3 * 2 ^ (n.primeFactors.card - 2) ≤ p) :
    let k := n.primeFactors.card
    n ≤ (k * ((2 * 6^k + 1)^k + 1)) ^ (6^k) := by
  apply bound_of_cost hn hfix (by omega)
  intro p hp
  have hs : ∀ j : ℕ, 4 ≤ j → j ≤ 2 ^ (j - 2) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih =>
      rw [show j+1-2 = (j-2)+1 by omega, pow_succ]
      omega
  have hkp : 3*n.primeFactors.card ≤ p := (Nat.mul_le_mul_left 3 (hs _ hk)).trans (hprime p hp)
  have hc := prime_le_tau hn hfix hp
  calc n.primeFactors.card * (n.divisors.card + 1) ≤ n.primeFactors.card * (3*p) :=
         Nat.mul_le_mul_left _ (by omega)
       _ = (3*n.primeFactors.card)*p := by ring
       _ ≤ p^2 := by rw [pow_two]; exact Nat.mul_le_mul_right p hkp
/-- The squares passing the scale test, in a finite interval for each k. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ∀ n ∈ Icc 1 ((k * ((2 * 6^k + 1)^k + 1)) ^ (6^k)),
      n.primeFactors.card = k → ¬ Squarefree n → IsSquare n →
      (∀ p ∈ n.primeFactors, 3 * 2 ^ (k - 2) ≤ p) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) →
        t ≤ k * (n.divisors.card + 1) * ∏ p ∈ n.primeFactors,
          if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1) →
      a n ≠ n

/-- The nonsquares passing the scale test, in a finite interval for each k. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    ∀ n ∈ Icc 1 ((k * ((2 * 6^k + 1)^k + 1)) ^ (6^k)),
      n.primeFactors.card = k → ¬ Squarefree n → ¬ IsSquare n →
      (∀ p ∈ n.primeFactors, 3 * 2 ^ (k - 2) ≤ p) →
      (∀ t : ℕ, (∃ p ∈ n.primeFactors, t ≤ p ^ n.factorization p) →
        t ≤ k * (n.divisors.card + 1) * ∏ p ∈ n.primeFactors,
          if p ^ n.factorization p < t then p ^ n.factorization p
          else if p < t then (p - 1)^2 else 1) →
      a n ≠ n

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R2_H4_R2.H3 := by
  intro h1 h2 n hn hk hns hp hfix
  have hmem := Finset.mem_Icc.mpr (And.intro hn (support_bound hn hfix hk hp))
  by_cases hs : IsSquare n
  · exact h1 _ hk n hmem rfl hns hs hp (scale_gap hn hfix) hfix
  · exact h2 _ hk n hmem rfl hns hs hp (scale_gap hn hfix) hfix

end OMA.R_OeisA245211_conjecture_R2_H4_R2_H3_R1
