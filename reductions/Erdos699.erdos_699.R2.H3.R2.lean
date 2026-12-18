import OMAReductions.R_Erdos699_erdos_699_R2
import Mathlib

-- Reduction Erdos699.erdos_699.R2.H3.R2 of step Erdos699.erdos_699.R2.H3
-- Credit: @sezryo

/-
The column j disappears from all three infinite hypotheses.

The two digit lemmas credited below are from the merged reduction R3
by @goldjoshua81-dev. The block product method uses the triangular
grid studied by van Doorn and Rocca. The bounds here keep the small
prime contributions, as in the author's work on indices at least 35.

The proofs at 4, 5, 6 and 7 give unconditional lower bounds on the gcd.
Their auxiliary polynomials have degrees 17, 57, 42 and 59, respectively.
We only need the shorter block argument for 8 through 34.
-/

namespace OMA.R_Erdos699_erdos_699_R2_H3_R2

/-- A single finite test of digit inequalities. -/
def H1 : Prop :=
  ∀ n i j : ℕ, 4 ≤ i → i < 35 → Nat.log 2 n < 15000000 → i < j → j ≤ n/2 →
    ∃ p e : ℕ, p.Prime ∧ i ≤ p ∧ 0 < e ∧ i < p^e ∧
      n%p^e < i ∧ n%p^e < j%p^e

/-- A two-prime estimate in an interval of six consecutive integers. -/
def H2 : Prop :=
  ∀ n p q A B : ℕ, 15000000 ≤ Nat.log 2 n → p.Prime → q.Prime → p < q → q ≤ 5 →
    (∃ r : ℕ, r < 6 ∧ p^A ∣ n-r) → (∃ r : ℕ, r < 6 ∧ q^B ∣ n-r) →
    (p^A*q^B)^7 ≤ n^8

/-- A uniform bound on the product of small prime powers. -/
def H3 : Prop :=
  ∀ n i : ℕ, 7 ≤ i → i < 35 → 15000000 ≤ Nat.log 2 n →
    (∏ p ∈ (Finset.range i).filter Nat.Prime,
      p ^ ((Finset.range i).sup fun r => (n-r).factorization p))^13 ≤ n^27

/-- An inequality in just n and i. The witness consists of a block
length and the two exponents used in the three-direction product. -/
def H4 : Prop :=
  ∀ n i : ℕ, 35 ≤ i → 2*i+2 ≤ n →
    (∃ p : ℕ, p.Prime ∧ p ≤ n ∧ n < p+i) ∨
    (∃ K m A : ℕ, K < i ∧ m+i ≤ 3*K+1 ∧ 2*A = K*(K+1) ∧
      let f := fun q : ℕ => if i ≤ q then 0 else if i%q = 0 then m else
        min m (K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
      let g := fun p : ℕ => ∑ d ∈ Finset.Ico 1 (Nat.log p n+1), f (p^d)
      (n^3)^A * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ Nat.log p n)^m <
        (n.choose i ^ m * (∏ p ∈ (Finset.range i).filter Nat.Prime, p ^ g p)) *
          (K.superFactorial ^ 3 * 4 ^ A))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos699.erdos_699.R3.lean (via LTS Wiki, @goldjoshua81-dev)
namespace E699B3

theorem dvd_choose_of_digit {n k p e : ℕ} (hp : p.Prime) (hk : k ≤ n)
    (he : 0 < e) (hw : n % p ^ e < k % p ^ e) : p ∣ n.choose k := by
  have hc : p ^ e ≤ k % p ^ e + (n-k) % p ^ e := by
    by_contra! h
    have hr := Nat.add_mod k (n-k) (p ^ e)
    rw [Nat.add_sub_of_le hk, Nat.mod_eq_of_lt h] at hr
    exact (Nat.not_le_of_lt hw) (hr ▸ Nat.le_add_right _ _)
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose hp hk (b := max e (Nat.log p n) + 1) (by omega)]
  apply Nat.ne_of_gt
  apply Finset.card_pos.mpr
  exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨he, by omega⟩, hc⟩⟩

theorem window {n i j q : ℕ} (_hi : 1 ≤ i) (hij : i < j) (hjn : j ≤ n / 2) (hq : q.Prime)
    (hqn : q ≤ n) (hwin : n < q + i) :
    ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j) := by
  have hjq : j < q := by omega
  have hnq : n % q = n - q := by
    rw [Nat.mod_eq_sub_mod hqn, Nat.mod_eq_of_lt (by omega)]
  refine ⟨q, hq, by omega, Nat.dvd_gcd ?_ ?_⟩
  · refine dvd_choose_of_digit (e := 1) hq (by omega) one_pos ?_
    rw [pow_one, hnq, Nat.mod_eq_of_lt (by omega)]; omega
  · refine dvd_choose_of_digit (e := 1) hq (by omega) one_pos ?_
    rw [pow_one, hnq, Nat.mod_eq_of_lt hjq]; omega

end E699B3

namespace E699Whole
open Finset

/-- The number of residues strictly above a given threshold, including
the incomplete last period. -/
lemma hits (K q t : ℕ) (hq : 1 < q) :
    (∑ k ∈ range (K+1), if t < k % q then 1 else 0) =
      K/q * (q-1-t) + (K%q-t) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, Nat.add_div (by omega : 0 < q), Nat.add_mod K 1 q,
      Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
    have hk := Nat.mod_lt K (by omega : 0 < q)
    by_cases h : q ≤ K%q+1
    · rw [if_pos h, Nat.mod_eq_sub_mod h, show K%q+1-q = 0 by omega,
        Nat.zero_mod, Nat.add_zero, Nat.add_mul, Nat.one_mul, if_neg (Nat.not_lt_zero t)]
      omega
    · rw [if_neg h, Nat.mod_eq_of_lt (by omega : K%q+1 < q)]
      simp only [Nat.add_zero]
      split <;> omega

lemma threshold_block {n K p : ℕ} {x : ℕ → ℕ} (hp : p.Prime)
    (hx : ∀ k ≤ K, k ≤ x k ∧ x k ≤ n) (t : ℕ → ℕ)
    (ht : ∀ k ≤ K, ∀ q, 1 < q → t q < k%q → q ≤ k%q + (x k - k)%q) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-t (p^d)) + (K % p^d-t (p^d)))) ≤
      (∏ k ∈ range (K+1), (x k).choose k).factorization p := by
  rw [Nat.factorization_prod_apply (fun k hk =>
    (Nat.choose_pos (hx k (Nat.le_of_lt_succ (mem_range.mp hk))).1).ne')]
  calc
    _ = ∑ d ∈ Ico 1 (Nat.log p n+1),
        ∑ k ∈ range (K+1), if t (p^d) < k % p^d then 1 else 0 := by
      refine sum_congr rfl fun d hd => (hits K (p^d) (t (p^d)) ?_).symm
      exact one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hd; omega)
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro k hk
      have hK : k ≤ K := Nat.le_of_lt_succ (mem_range.mp hk)
      rw [Nat.factorization_choose hp (hx k hK).1
        (Nat.lt_succ_of_le (Nat.log_mono_right (hx k hK).2)), card_filter]
      apply sum_le_sum
      intro d hd
      have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hd; omega)
      split
      · next h => rw [if_pos (ht k hK _ hq h)]
      · exact Nat.zero_le _

lemma fixed_block {n K p x : ℕ} (hp : p.Prime) (hK : K ≤ x) (hx : x ≤ n) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-x%p^d) + (K % p^d-x%p^d))) ≤
      (∏ k ∈ range (K+1), x.choose k).factorization p := by
  apply threshold_block (x := fun _ => x) hp (fun k hk => ⟨hk.trans hK, hx⟩)
    (fun q => x%q)
  intro k hk q _ h
  by_contra! hlt
  have hh := Nat.add_mod k (x-k) q
  rw [Nat.add_sub_of_le (hk.trans hK), Nat.mod_eq_of_lt hlt] at hh
  omega

lemma rising_block {n K i p : ℕ} (hp : p.Prime) (hK : K ≤ i) (hi : i ≤ n) :
    (∑ d ∈ Ico 1 (Nat.log p n+1),
      (K / p^d * (p^d-1-(p^d-1-(n-i)%p^d)) + (K % p^d-(p^d-1-(n-i)%p^d)))) ≤
      (∏ k ∈ range (K+1), (n-i+k).choose k).factorization p := by
  apply threshold_block (x := fun k => n-i+k) hp (by intro k hk; omega)
    (fun q => q-1-(n-i)%q)
  intro k hk q _ h
  rw [Nat.add_sub_cancel]
  omega

lemma carry_residue {n i q : ℕ} (hi : i ≤ n) (hq : 1 < q)
    (hc : q ≤ i%q + (n-i)%q) : n%q + q = i%q + (n-i)%q := by
  have h₁ := Nat.mod_lt i (by omega : 0 < q)
  have h₂ := Nat.mod_lt (n-i) (by omega : 0 < q)
  have hh := Nat.add_mod i (n-i) q
  rw [Nat.add_sub_of_le hi, Nat.mod_eq_sub_mod hc,
    Nat.mod_eq_of_lt (by omega : i%q + (n-i)%q - q < q)] at hh
  omega

/-- At large primes, badness rules out a simultaneous carry, so the
three thresholds add to i - 1. At smaller primes, the sum is at most
q - 1 + i % q for each prime power q. -/
lemma digit_sum {n i j p d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hij : i ≤ j) (hj : j ≤ n) (hc : p^d ≤ i%p^d + (n-i)%p^d)
    (hbad : i ≤ p → ¬p ∣ n.choose j) :
    j%p^d + (n-j)%p^d + (p^d-1-(n-i)%p^d) ≤
      if p < i then p^d-1+i%p^d else i-1 := by
  have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
  have hr := carry_residue (hij.trans hj) hq hc
  have ha := Nat.mod_lt j (show 0 < p^d by omega)
  have hb := Nat.mod_lt (n-j) (show 0 < p^d by omega)
  have hw := Nat.mod_lt (n-i) (show 0 < p^d by omega)
  have hh := Nat.add_mod j (n-j) (p^d)
  rw [Nat.add_sub_of_le hj] at hh
  by_cases lt : j % p^d + (n-j) % p^d < p^d
  · rw [Nat.mod_eq_of_lt lt] at hh
    have := Nat.mod_le i (p^d)
    split <;> omega
  rw [Nat.mod_eq_sub_mod (le_of_not_gt lt),
    Nat.mod_eq_of_lt (by omega : j%p^d + (n-j)%p^d - p^d < p^d)] at hh
  by_cases hpi : p < i
  · rw [if_pos hpi]; omega
  exact False.elim (hbad (by omega) (E699B3.dvd_choose_of_digit (e := d) hp hj hd (by omega)))

lemma sum_of_hits {K q a b c z : ℕ} (hq : 1 < q) (ha : a < q) (hb : b < q)
    (hc : c < q) (hs : a+b+c ≤ z) :
    K/q * (3*(q-1)-z) + (3*(K%q)-z) ≤
      K/q * (q-1-a) + (K%q-a) + (K/q * (q-1-b) + (K%q-b)) +
        (K/q * (q-1-c) + (K%q-c)) := by
  have h := Nat.mul_le_mul_left (K/q)
    (show 3*(q-1)-z ≤ q-1-a+(q-1-b)+(q-1-c) by omega)
  rw [Nat.mul_add, Nat.mul_add] at h
  omega

lemma digit_gain {n i j p d K m : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (hij : i ≤ j) (hj : j ≤ n) (hK : K < i) (hm : m + i ≤ 3*K+1)
    (f : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (E : ℕ) (he : n%p^d < i → d ≤ E)
    (hf0 : ∀ q, i ≤ q → f q = 0)
    (hbad : i ≤ p → p ∣ n.choose i → ¬p ∣ n.choose j) :
    m * (if p^d ≤ i%p^d + (n-i)%p^d then 1 else 0) + (if p < i then f (p^d) else 0) ≤
      (K / p^d * (p^d-1-j%p^d) + (K % p^d-j%p^d)) +
      (K / p^d * (p^d-1-(n-j)%p^d) + (K % p^d-(n-j)%p^d)) +
      (K / p^d * (p^d-1-(p^d-1-(n-i)%p^d)) + (K % p^d-(p^d-1-(n-i)%p^d))) +
      (if p < i then (if d ≤ E then m else 0) else 0) := by
  have hq : 1 < p^d := one_lt_pow₀ hp.one_lt (by omega)
  by_cases ha : d ≤ E
  case neg =>
    have hr : i ≤ n%p^d := le_of_not_gt (fun h => ha (he h))
    have hm' := Nat.mod_lt n (show 0 < p^d by omega)
    have hn : ¬p^d ≤ i%p^d + (n-i)%p^d := by
      intro hc
      have := carry_residue (hij.trans hj) hq hc
      have := Nat.mod_lt (n-i) (show 0 < p^d by omega)
      have := Nat.mod_le i (p^d)
      omega
    simp only [if_neg hn, hf0 (p^d) (by omega), ite_self, Nat.mul_zero,
      Nat.add_zero, Nat.zero_le]
  rw [if_pos ha]
  by_cases hc : p^d ≤ i%p^d + (n-i)%p^d
  · have hr := carry_residue (hij.trans hj) hq hc
    have hl := Nat.mod_lt (n-i) (show 0 < p^d by omega)
    have h := E699B3.dvd_choose_of_digit (e := d) hp (hij.trans hj) hd (by omega)
    have hs := digit_sum hp hd hij hj hc (fun hpi => hbad hpi h)
    have hh := sum_of_hits (K := K) hq (Nat.mod_lt j (by omega)) (Nat.mod_lt (n-j) (by omega))
      (lt_of_le_of_lt (Nat.sub_le (p^d-1) ((n-i)%p^d)) (by omega)) hs
    rw [if_pos hc, Nat.mul_one]
    by_cases hpi : p < i
    · rw [if_pos hpi] at hh
      rw [if_pos hpi, if_pos hpi, Nat.add_comm m]
      exact Nat.add_le_add_right ((hf' (p^d) hq (by omega)).trans hh) _
    · have ht : K < p^d := lt_of_lt_of_le (show K < p by omega) (Nat.le_self_pow (by omega) p)
      simp only [if_neg hpi, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, Nat.zero_mul, Nat.zero_add] at hh ⊢
      exact Nat.add_le_add_right ((show m ≤ 3*K-(i-1) by omega).trans hh) _
  rw [if_neg hc, Nat.mul_zero, Nat.zero_add]
  split
  · exact (hf _).trans (Nat.le_add_left _ _)
  · exact Nat.zero_le _

lemma gain_count {n i j p K m : ℕ} (hp : p.Prime) (hij : i < j) (hj : 2*j ≤ n)
    (hK : K < i) (hm : m + i ≤ 3*K+1)
    (f g : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (E : ℕ → ℕ) (he : ∀ d ≤ Nat.log p n, n%p^d < i → d ≤ E p)
    (hf0 : ∀ q, i ≤ q → f q = 0)
    (hg : p < i → g p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), f (p^d))
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    m * (n.choose i).factorization p + (if p < i then g p else 0) ≤
      (∏ k ∈ range (K+1), j.choose k).factorization p +
      (∏ k ∈ range (K+1), (n-j).choose k).factorization p +
      (∏ k ∈ range (K+1), (n-i+k).choose k).factorization p +
      (if p < i then m * E p else 0) := by
  have hin : i ≤ n := by omega
  have hn : j ≤ n := by omega
  have hbd : i ≤ p → p ∣ n.choose i → ¬p ∣ n.choose j :=
    fun hpi hi h => hbad ⟨p,hp,hpi,Nat.dvd_gcd hi h⟩
  have h := sum_le_sum (s := Ico 1 (Nat.log p n+1)) (fun d hd =>
    digit_gain hp (mem_Ico.mp hd).1 hij.le hn hK hm f hf hf' (E p) (he d (Nat.le_of_lt_succ (mem_Ico.mp hd).2)) hf0 hbd)
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum,
    ← card_filter, ← Nat.factorization_choose hp hin (Nat.lt_succ_self (Nat.log p n))] at h
  have ha := fixed_block (K := K) hp (by omega) hn
  have hb := fixed_block (K := K) hp (by omega) (Nat.sub_le n j)
  have hc := rising_block (K := K) hp (by omega) hin
  have hle := Nat.add_le_add (Nat.add_le_add ha hb) hc
  by_cases hpi : p < i
  · simp only [if_pos hpi] at h ⊢
    have hsize : ((Ico 1 (Nat.log p n+1)).filter fun d => d ≤ E p).card ≤ E p := by
      calc
        _ ≤ (Ico 1 (E p+1)).card := card_le_card (by
          intro d hd
          simp only [mem_filter, mem_Ico] at hd ⊢
          omega)
        _ = E p := by rw [Nat.card_Ico, Nat.add_sub_cancel]
    rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_comm _ m] at h
    exact (Nat.add_le_add_left (hg hpi) _).trans
      (h.trans (Nat.add_le_add hle (Nat.mul_le_mul_left _ hsize)))
  simp only [if_neg hpi, sum_const_zero, Nat.add_zero] at h ⊢
  exact h.trans hle

-- Source: https://github.com/open-goat/pequalnp-proofs/blob/4db4bf951404b36631eab8311508cfb712268273/lean/PEqualNP/Outside/L_lib_2566.lean#L826-L838 (via LTS Wiki)
lemma prime_product_factorization (P : Finset Nat)
    (primes : ∀ p ∈ P, p.Prime) (exponent : Nat → Nat) (q : Nat) :
    (∏ p ∈ P, p ^ exponent p).factorization q = if q ∈ P then exponent q else 0 := by
  classical
  rw [Nat.factorization_prod_apply (fun p hp => pow_ne_zero _ (primes p hp).ne_zero)]
  calc
    ∑ p ∈ P, (p ^ exponent p).factorization q =
        ∑ p ∈ P, if p=q then exponent p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [(primes p hp).factorization_pow]
      simp [Finsupp.single_apply]
    _ = if q ∈ P then exponent q else 0 := by simp
lemma block_bound_k {K A N : ℕ} {x : ℕ → ℕ} (hA : 2*A = K*(K+1))
    (h : ∀ k ≤ K, x k ≤ N) :
    K.superFactorial * (∏ k ∈ range (K+1), (x k).choose k) ≤ N ^ A := by
  have hd : ∑ k ∈ range (K+1), k = A := by
    apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2)
    rw [Finset.sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm A, hA, Nat.mul_comm K]
  rw [← Nat.prod_range_succ_factorial, ← prod_mul_distrib, ← hd, ← prod_pow_eq_pow_sum]
  exact prod_le_prod (fun _ _ => Nat.zero_le _) fun k hk => by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact (Nat.descFactorial_le_pow _ _).trans
      (Nat.pow_le_pow_left (h k (Nat.le_of_lt_succ (mem_range.mp hk))) _)

lemma block_pos_k {K : ℕ} {x : ℕ → ℕ} (h : ∀ k ≤ K, k ≤ x k) :
    0 < ∏ k ∈ range (K+1), (x k).choose k :=
  prod_pos fun k hk => Nat.choose_pos (h k (Nat.le_of_lt_succ (mem_range.mp hk)))

/-- Retaining the contributions of the small primes in the three directions.
The function g can count just the first period, or all prime-power levels. -/
lemma factorial_gain {n i j K m A : ℕ} (hij : i < j) (hj : 2*j ≤ n)
    (hK : K < i) (hm : m + i ≤ 3*K+1) (hA : 2*A = K*(K+1))
    (f g : ℕ → ℕ) (hf : ∀ q, f q ≤ m)
    (hf' : ∀ q, 1 < q → i%q ≠ 0 →
      f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    (E : ℕ → ℕ) (he : ∀ p : ℕ, p.Prime → ∀ d ≤ Nat.log p n, n%p^d < i → d ≤ E p)
    (hf0 : ∀ q, i ≤ q → f q = 0)
    (hg : ∀ p : ℕ, p.Prime → p < i → g p ≤ ∑ d ∈ Ico 1 (Nat.log p n+1), f (p^d))
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    (n.choose i ^ m * (∏ p ∈ (range i).filter Nat.Prime, p ^ g p)) *
      (K.superFactorial ^ 3 * 4 ^ A) ≤
      (n ^ 3) ^ A * (∏ p ∈ (range i).filter Nat.Prime, p ^ E p) ^ m := by
  let P := (range i).filter Nat.Prime
  let W := K.superFactorial
  let L := ∏ p ∈ P, p ^ E p
  let B := ∏ p ∈ P, p ^ g p
  let X := ∏ k ∈ range (K+1), j.choose k
  let Y := ∏ k ∈ range (K+1), (n-j).choose k
  let Z := ∏ k ∈ range (K+1), (n-i+k).choose k
  have hP : ∀ p ∈ P, p.Prime := fun _ hp => (mem_filter.mp hp).2
  have hL : 0 < L := prod_pos fun p hp => pow_pos (hP p hp).pos _
  have hB : 0 < B := prod_pos fun p hp => pow_pos (hP p hp).pos _
  have hX : 0 < X := block_pos_k (x := fun _ => j) (by intro k hk; omega)
  have hY : 0 < Y := block_pos_k (x := fun _ => n-j) (by intro k hk; omega)
  have hZ : 0 < Z := block_pos_k (x := fun k => n-i+k) (by intro k hk; omega)
  have hC := Nat.choose_pos (by omega : i ≤ n)
  have hle : n.choose i ^ m * B ≤ X*Y*Z * L ^ m := by
    apply Nat.le_of_dvd (by positivity)
    apply (Nat.factorization_prime_le_iff_dvd (by positivity : n.choose i ^ m * B ≠ 0)
      (by positivity : X * Y * Z * L ^ m ≠ 0)).mp
    intro p hp
    rw [Nat.factorization_mul (by positivity : n.choose i ^ m ≠ 0) hB.ne',
      Nat.factorization_mul (by positivity : X*Y*Z ≠ 0) (by positivity : L ^ m ≠ 0),
      Nat.factorization_mul (by positivity : X*Y ≠ 0) hZ.ne',
      Nat.factorization_mul hX.ne' hY.ne', Nat.factorization_pow, Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have h := gain_count hp hij hj hK hm f g hf hf' E (he p hp) hf0 (hg p hp) hbad
    unfold B L
    rw [prime_product_factorization _ hP, prime_product_factorization _ hP]
    simp only [P, mem_filter, mem_range, hp, and_true, mul_ite, Nat.mul_zero]
    exact h
  have ha : W*X ≤ j ^ A := block_bound_k (x := fun _ => j) hA (fun _ _ => le_rfl)
  have hb : W*Y ≤ (n-j) ^ A := block_bound_k (x := fun _ => n-j) hA (fun _ _ => le_rfl)
  have hc : W*Z ≤ n ^ A := block_bound_k (x := fun k => n-i+k) hA (by intro k hk; omega)
  have hquad : j * (n-j) * n * 4 ≤ n ^ 3 := by
    have hsq : j * (n-j) * 4 ≤ n^2 := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hj
      rw [show n-j = j+z by omega, hz]
      nlinarith [Nat.zero_le (z^2)]
    nlinarith only [Nat.mul_le_mul_right n hsq]
  have hv : X*Y*Z * (W^3 * 4^A) ≤ (n^3)^A := by
    calc
      _ = (W*X)*(W*Y)*(W*Z)*4^A := by ring
      _ ≤ j^A * (n-j)^A * n^A * 4^A :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul ha hb) hc)
      _ = (j * (n-j) * n * 4)^A := by rw [mul_pow, mul_pow, mul_pow]
      _ ≤ _ := Nat.pow_le_pow_left hquad _
  apply (Nat.mul_le_mul_right _ hle).trans
  rw [Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ hv

lemma gcd_pos {n i : ℕ} (hi : i ≤ n) (j : ℕ) :
    0 < Nat.gcd (n.choose i) (n.choose j) :=
  Nat.gcd_pos_of_pos_left _ (Nat.choose_pos hi)

theorem shiftProduct_pos (n i : ℕ) : 0 < (∏ p ∈ (range i).filter Nat.Prime, p ^ ((range i).sup fun r => (n-r).factorization p)) :=
  prod_pos fun _ h => pow_pos (mem_filter.mp h).2.pos _

lemma last_carry {n i p : ℕ} (hp : p.Prime) (hi : i ≤ n)
    (he : 0 < (n.choose i).factorization p) :
    ∃ d ∈ Ico 1 (Nat.log p n+1), (n.choose i).factorization p ≤ d ∧
      p^d ≤ i % p^d + (n-i) % p^d := by
  let e := (n.choose i).factorization p
  by_contra! h
  have hs : (Ico 1 (Nat.log p n+1)).filter
      (fun d => p^d ≤ i % p^d + (n-i) % p^d) ⊆ Ico 1 e := by
    intro d hd
    obtain ⟨hmem,hw⟩ := mem_filter.mp hd
    exact mem_Ico.mpr ⟨(mem_Ico.mp hmem).1,
      lt_of_not_ge (fun hl => (h d hmem hl).not_ge hw)⟩
  have hcard := card_le_card hs
  rw [← Nat.factorization_choose hp hi (Nat.lt_succ_self _),Nat.card_Ico] at hcard
  unfold e at hcard
  omega

lemma small_factor {n i p : ℕ} (hi : i ≤ n) (hp : p.Prime)
    (hlt : p < i) :
    p^((n.choose i).factorization p) ∣ (∏ p ∈ (range i).filter Nat.Prime, p ^ ((range i).sup fun r => (n-r).factorization p)) := by
  by_cases hz : (n.choose i).factorization p = 0
  · rw [hz,pow_zero]; exact one_dvd _
  obtain ⟨d,hm,hle,hc⟩ := last_carry hp hi (Nat.pos_of_ne_zero hz)
  let q := p^d
  have hq : 1 < q := one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hm; omega)
  have hr : n%q < i := by
    have ht := carry_residue hi hq hc
    have hlt' := Nat.mod_lt (n-i) (by omega : 0 < q)
    have he := Nat.mod_le i q
    change n%q + q = i%q + (n-i)%q at ht
    omega
  have hd : q ∣ n-n%q := ⟨n/q,by have := Nat.mod_add_div n q; omega⟩
  have he : d ≤ (n-n%q).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by omega : n-n%q ≠ 0)).mp hd
  have hs : d ≤ (range i).sup (fun r => (n-r).factorization p) :=
    he.trans (le_sup (f := fun r => (n-r).factorization p) (mem_range.mpr hr))
  exact (pow_dvd_pow p (hle.trans hs)).trans
    (dvd_prod_of_mem (fun p => p^((range i).sup fun r => (n-r).factorization p))
      (mem_filter.mpr ⟨mem_range.mpr hlt,hp⟩))

theorem gcd_dvd_shiftProduct {n i j : ℕ} (hi : i ≤ n)
    (hmiss : ∀ p : ℕ, p.Prime → i ≤ p → ¬p ∣ (Nat.gcd (n.choose i) (n.choose j))) :
    (Nat.gcd (n.choose i) (n.choose j)) ∣ (∏ p ∈ (range i).filter Nat.Prime, p ^ ((range i).sup fun r => (n-r).factorization p)) := by
  refine (Nat.factorization_prime_le_iff_dvd (gcd_pos (by omega : i ≤ n) j).ne'
    (shiftProduct_pos n i).ne').mp ?_
  intro p hp
  by_cases h : p < i
  · have hd : (Nat.gcd (n.choose i) (n.choose j)) ∣ n.choose i :=
      Nat.gcd_dvd_left _ _
    exact le_trans ((Nat.factorization_le_iff_dvd (gcd_pos (by omega : i ≤ n) j).ne'
      (Nat.choose_pos hi).ne').mpr hd p)
      ((hp.pow_dvd_iff_le_factorization (shiftProduct_pos n i).ne').mp
        (small_factor hi hp h))
  · have ht := hmiss p hp (by omega)
    rw [hp.dvd_iff_one_le_factorization (gcd_pos (by omega : i ≤ n) j).ne'] at ht
    omega

/-- Multiplicities on the triangular grid give divisibility by
the entire hypergeometric content to the same power. -/
theorem grid_divisibility {n i j c m : ℕ} (hn : n = j+c) (hi : i ≤ n)
    (z : ℤ) (hz : z ≠ 0)
    (hgrid : ∀ q : ℕ, 1 < q → j%q + c%q < i → (q:ℤ)^m ∣ z) :
    (n.choose i)^m ∣ (Nat.gcd (n.choose i) (n.choose j))^m * z.natAbs := by
  have hnz := (gcd_pos (by omega : i ≤ n) j).ne'
  have haz := Int.natAbs_ne_zero.mpr hz
  refine (Nat.factorization_prime_le_iff_dvd
    (pow_ne_zero _ (Nat.choose_pos hi).ne') (mul_ne_zero (pow_ne_zero _ hnz) haz)).mp ?_
  intro p hp
  let T := (Ico 1 (Nat.log p n+1)).filter fun d => p^d ≤ i%p^d + (n-i)%p^d
  let C := fun d : ℕ => p^d ≤ j%p^d + (n-j)%p^d

  have htotal : (n.choose i).factorization p =
      #(T.filter C) + #(T.filter fun d => ¬ C d) := by
    rw [Nat.factorization_choose hp hi (Nat.lt_succ_self _)]
    exact (card_filter_add_card_filter_not C).symm
  have hint : #(T.filter C) ≤ (Nat.gcd (n.choose i) (n.choose j)).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization hnz).mp
    apply Nat.dvd_gcd
    · apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hi).ne').mpr
      rw [htotal]
      omega
    · have hj : j ≤ n := by omega
      apply (hp.pow_dvd_iff_le_factorization (Nat.choose_pos hj).ne').mpr
      rw [Nat.factorization_choose hp hj (Nat.lt_succ_self _)]
      apply card_le_card
      intro d hd
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hd).1).1, (mem_filter.mp hd).2⟩
  let k := #(T.filter fun d => ¬ C d)
  have he : m*k ≤ z.natAbs.factorization p := by
    by_cases hk : k = 0
    · simp [hk]
    obtain ⟨d,hm,hle⟩ : ∃ d ∈ T.filter (fun d => ¬C d), k ≤ d := by
      by_contra! h
      have hs : T.filter (fun d => ¬ C d) ⊆ Ico 1 k := by
        intro d hd
        exact mem_Ico.mpr ⟨(mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1,h d hd⟩
      have hu := card_le_card hs
      rw [Nat.card_Ico] at hu
      change k ≤ k-1 at hu
      omega
    obtain ⟨hmem,hnc⟩ := mem_filter.mp hm
    obtain ⟨hidx,hc⟩ := mem_filter.mp hmem
    let q := p^d
    have hq : 1 < q := one_lt_pow₀ hp.one_lt (by have := mem_Ico.mp hidx; omega)
    have hr : n%q < i := by
      have ht := carry_residue hi hq hc
      change n%q + q = i%q + (n-i)%q at ht
      have := Nat.mod_lt (n-i) (by omega : 0 < q)
      have := Nat.mod_le i q
      omega
    have hsum : j%q + c%q < q := by
      unfold C at hnc
      rw [show n-j = c by omega] at hnc
      exact lt_of_not_ge hnc
    rw [hn,Nat.add_mod,Nat.mod_eq_of_lt hsum] at hr
    have hc' := Int.natAbs_dvd_natAbs.mpr (hgrid q hq hr)
    rw [Int.natAbs_pow,Int.natAbs_natCast] at hc'
    rw [← hp.pow_dvd_iff_le_factorization haz,mul_comm,pow_mul]
    exact (pow_dvd_pow_of_dvd (pow_dvd_pow p hle) m).trans hc'
  rw [Nat.factorization_mul (pow_ne_zero _ hnz) haz,Nat.factorization_pow,
    Nat.factorization_pow,Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,htotal,Nat.mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hint) he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem low_bounds :
    (∀ n j : ℕ, 128 ≤ n → 4 < j → j ≤ n/2 → n^7 < (96 * (Nat.gcd (n.choose 4) (n.choose j)))^6) ∧
    (∀ n j : ℕ, 128 ≤ n → 5 < j → j ≤ n/2 → n^23 < (480 * (Nat.gcd (n.choose 5) (n.choose j)))^16) ∧
    (∀ n j : ℕ, 128 ≤ n → 6 < j → j ≤ n/2 → n^18 < (2880 * (Nat.gcd (n.choose 6) (n.choose j)))^10) := by
  let L (h x y r : ℤ) := (x-r)*(y-r)*(h-x-y-r)
  let S (h x y : ℤ) := x*y+(x+y)*(h-x-y)
  let P (h x y : ℤ) := x*y*(h-x-y)

  let W (u v : ℤ) := -2*u^3+20*u^2+u*v-66*u+v^2-3*v+72
  let T (u v : ℤ) := -2*u^3+32*u^2+5*u*v-168*u-v^2-30*v+288

  let B (h x y : ℤ) (d e f : ℕ) :=
    L h x y 0 ^ d * L h x y 1 ^ e * L h x y 2 ^ f

  let hit (x r : ℤ) : ℕ := if x = r then 1 else 0
  let mult (h x y r : ℤ) := hit x r + hit y r + hit (h-x-y) r
  let weight (h x y : ℤ) (d e f : ℕ) :=
    mult h x y 0*d + mult h x y 1*e + mult h x y 2*f

  let F4 (x y : ℤ) := B 3 x y 3 2 0 * (2-S 3 x y)
  let F5 (x y : ℤ) := B 4 x y 8 6 3 * W (S 4 x y) (P 4 x y)
  let F6 (x y : ℤ) := B 5 x y 5 4 3 * T (S 5 x y) (P 5 x y)

  have single {a x q : ℤ} (h : a ≡ x [ZMOD q]) (r : ℤ) :
      q ^ hit a r ∣ x-r := by
    unfold hit
    split
    · next e => rw [pow_one,← e]; exact h.dvd
    · rw [pow_zero]; exact one_dvd _

  have lin {a b x y q : ℤ} (hx : a ≡ x [ZMOD q])
      (hy : b ≡ y [ZMOD q]) (h r : ℤ) : q ^ mult h a b r ∣ L h x y r := by
    unfold mult L
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (single hx r) (single hy r))
      (single ((hx.sub_left h).sub hy) r)

  have base {a b x y q : ℤ} (hx : a ≡ x [ZMOD q])
      (hy : b ≡ y [ZMOD q]) (h : ℤ) (d e f : ℕ) :
      q^(weight h a b d e f) ∣ B h x y d e f := by
    unfold weight B
    rw [pow_add,pow_add,pow_mul,pow_mul,pow_mul]
    exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow_of_dvd (lin hx hy h 0) _)
      (pow_dvd_pow_of_dvd (lin hx hy h 1) _)) (pow_dvd_pow_of_dvd (lin hx hy h 2) _)

  have lift {q x y : ℤ} {a b m : ℕ} (hx : q^a ∣ x)
      (h : m ≤ a+b) (hy : q^b ∣ y) : q^m ∣ x*y := by
    apply (pow_dvd_pow q h).trans
    rw [pow_add]
    exact mul_dvd_mul hx hy

  have coords {a b x y q : ℤ} (hx : a ≡ x [ZMOD q])
      (hy : b ≡ y [ZMOD q]) (h : ℤ) :
      q ∣ S h x y - S h a b ∧ q ∣ P h x y - P h a b := by
    have hz := (hx.sub_left h).sub hy
    exact ⟨((hx.mul hy).add ((hx.add hy).mul hz)).dvd,
      ((hx.mul hy).mul hz).dvd⟩

  have double {q x y u v z : ℤ} (hx : q ∣ x) (hy : q ∣ y)
      (h : z = x^2*u + y*v*x + y^2) : q^2 ∣ z := by
    rw [h]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 2) _)
      (by rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_left hy _) hx)) (pow_dvd_pow_of_dvd hy _)

  have double_neg {q x y u v z : ℤ} (hx : q ∣ x) (hy : q ∣ y)
      (h : z = x^2*u + y*v*x - y^2) : q^2 ∣ z := by
    rw [h]
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hx 2) _)
      (by rw [sq]; exact mul_dvd_mul (dvd_mul_of_dvd_left hy _) hx)) (pow_dvd_pow_of_dvd hy _)

  have grid4 : ∀ a b : Fin 4, a.val+b.val ≤ 3 →
      let t := weight 3 a.val b.val 3 2 0
      6 ≤ t ∨ (5 ≤ t ∧ S 3 a.val b.val = 2) := by
    dsimp only [weight, mult, hit, S]
    decide

  have grid5 : ∀ a b : Fin 5, a.val+b.val ≤ 4 →
      let t := weight 4 a.val b.val 8 6 3
      let u := S 4 a.val b.val
      let v := P 4 a.val b.val
      16 ≤ t ∨ (15 ≤ t ∧ u = 5 ∧ v = 2) ∨ (14 ≤ t ∧ u = 3 ∧ v = 0) ∨
        (14 ≤ t ∧ u = 4 ∧ v = 0 ∧ 2 ≤ mult 4 a.val b.val 2) := by
    dsimp only [weight, mult, hit, S, P]
    decide

  have grid6 : ∀ a b : Fin 6, a.val+b.val ≤ 5 →
      let t := weight 5 a.val b.val 5 4 3
      let u := S 5 a.val b.val
      let v := P 5 a.val b.val
      10 ≤ t ∨ (9 ≤ t ∧ u = 4 ∧ v = 0) ∨ (8 ≤ t ∧ u = 6 ∧ v = 0) ∨
        (8 ≤ t ∧ u = 7 ∧ v = 3 ∧ 2 ≤ mult 5 a.val b.val 1) := by
    dsimp only [weight, mult, hit, S, P]
    decide

  have congr_nat (q n : ℕ) : ((n%q:ℕ):ℤ) ≡ (n:ℤ) [ZMOD (q:ℤ)] := by
    apply Int.modEq_of_dvd
    refine ⟨(n/q:ℕ),?_⟩
    have ht : (n:ℤ) = ↑(n%q)+(q:ℤ)*↑(n/q) := by exact_mod_cast (Nat.mod_add_div n q).symm
    omega

  have cert4 {j c q : ℕ} (hw : j%q + c%q < 4) : (q:ℤ)^6 ∣ F4 j c := by
    have hb := base (congr_nat q j) (congr_nat q c) 3 3 2 0
    have hd := (coords (congr_nat q j) (congr_nat q c) 3).1
    have h := grid4 ⟨j%q, by omega⟩ ⟨c%q, by omega⟩ (Nat.le_of_lt_succ hw)
    change 6 ≤ weight 3 (j%q:ℕ) (c%q:ℕ) 3 2 0 ∨
      (5 ≤ weight 3 (j%q:ℕ) (c%q:ℕ) 3 2 0 ∧ S 3 (j%q:ℕ) (c%q:ℕ) = 2) at h
    unfold F4
    rcases h with h₁ | ⟨h₁,hs⟩
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ h₁).trans hb) _
    · rw [hs] at hd
      apply lift (b := 1) hb (by omega)
      rw [pow_one,← neg_sub]
      exact dvd_neg.mpr hd

  have cert5 {j c q : ℕ} (hw : j%q + c%q < 5) : (q:ℤ)^16 ∣ F5 j c := by
    let a : ℤ := (j%q:ℕ)
    let b : ℤ := (c%q:ℕ)
    let u := S 4 j c
    let v := P 4 j c
    have hb : (q:ℤ)^(weight 4 a b 8 6 3) ∣ B 4 j c 8 6 3 :=
      base (congr_nat q j) (congr_nat q c) 4 8 6 3
    obtain ⟨hx,hy⟩ := coords (congr_nat q j) (congr_nat q c) 4
    change (q:ℤ) ∣ u - S 4 a b at hx
    change (q:ℤ) ∣ v - P 4 a b at hy
    have h := grid5 ⟨j%q, by omega⟩ ⟨c%q, by omega⟩ (Nat.le_of_lt_succ hw)
    change 16 ≤ weight 4 a b 8 6 3 ∨
      (15 ≤ weight 4 a b 8 6 3 ∧ S 4 a b = 5 ∧ P 4 a b = 2) ∨
      (14 ≤ weight 4 a b 8 6 3 ∧ S 4 a b = 3 ∧ P 4 a b = 0) ∨
      (14 ≤ weight 4 a b 8 6 3 ∧ S 4 a b = 4 ∧ P 4 a b = 0 ∧ 2 ≤ mult 4 a b 2) at h
    change (q:ℤ)^16 ∣ B 4 j c 8 6 3 * W u v
    rcases h with h₁ | ⟨h₁,hs,hp⟩ | ⟨h₁,hs,hp⟩ | ⟨h₁,hs,hp,hl⟩
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ h₁).trans hb) _
    · rw [hs] at hx
      rw [hp] at hy
      apply lift (b := 1) hb (by omega)
      rw [pow_one,show W u v = (u-5)*(-2*u^2+10*u+v-16)+(v-2)*(v+4) by unfold W; ring]
      exact dvd_add (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
    · rw [hs] at hx
      rw [hp,sub_zero] at hy
      apply lift (b := 2) hb (by omega)
      exact double (u := 8-2*u) (v := 1) hx hy (by unfold W; ring)
    · rw [hs] at hx
      rw [hp,sub_zero] at hy
      have hd := (pow_dvd_pow (q:ℤ) hl).trans (lin (congr_nat q j) (congr_nat q c) 4 2)
      have he : (q:ℤ)^2 ∣ v - 2*(u-4) := by
        rw [show v - 2*(u-4) = L 4 j c 2 by unfold v u S P L; ring]
        exact hd
      apply lift (b := 2) hb (by omega)
      have ha : (q:ℤ) ∣ v - 2*(u-4) := dvd_sub hy (dvd_mul_of_dvd_right hx _)
      have hh : (q:ℤ)^2 ∣ W u v - (v-2*(u-4)) :=
        double (u := 10-2*u) (v := 5) hx ha (by unfold W; ring)
      have ht := dvd_add hh he
      simpa only [sub_add_cancel] using ht

  have cert6 {j c q : ℕ} (hw : j%q + c%q < 6) : (q:ℤ)^10 ∣ F6 j c := by
    let a : ℤ := (j%q:ℕ)
    let b : ℤ := (c%q:ℕ)
    let u := S 5 j c
    let v := P 5 j c
    have hb : (q:ℤ)^(weight 5 a b 5 4 3) ∣ B 5 j c 5 4 3 :=
      base (congr_nat q j) (congr_nat q c) 5 5 4 3
    obtain ⟨hx,hy⟩ := coords (congr_nat q j) (congr_nat q c) 5
    change (q:ℤ) ∣ u - S 5 a b at hx
    change (q:ℤ) ∣ v - P 5 a b at hy
    have h := grid6 ⟨j%q, by omega⟩ ⟨c%q, by omega⟩ (Nat.le_of_lt_succ hw)
    change 10 ≤ weight 5 a b 5 4 3 ∨
      (9 ≤ weight 5 a b 5 4 3 ∧ S 5 a b = 4 ∧ P 5 a b = 0) ∨
      (8 ≤ weight 5 a b 5 4 3 ∧ S 5 a b = 6 ∧ P 5 a b = 0) ∨
      (8 ≤ weight 5 a b 5 4 3 ∧ S 5 a b = 7 ∧ P 5 a b = 3 ∧ 2 ≤ mult 5 a b 1) at h
    change (q:ℤ)^10 ∣ B 5 j c 5 4 3 * T u v
    rcases h with h₁ | ⟨h₁,hs,hp⟩ | ⟨h₁,hs,hp⟩ | ⟨h₁,hs,hp,hl⟩
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow _ h₁).trans hb) _
    · rw [hs] at hx
      rw [hp,sub_zero] at hy
      apply lift (b := 1) hb (by omega)
      rw [pow_one,show T u v = (u-4)*(-2*u^2+24*u+5*v-72)-v*(v+10) by unfold T; ring]
      exact dvd_sub (dvd_mul_of_dvd_left hx _) (dvd_mul_of_dvd_left hy _)
    · rw [hs] at hx
      rw [hp,sub_zero] at hy
      apply lift (b := 2) hb (by omega)
      exact double_neg (u := 8-2*u) (v := 5) hx hy (by unfold T; ring)
    · rw [hs] at hx
      rw [hp] at hy
      have hd := (pow_dvd_pow (q:ℤ) hl).trans (lin (congr_nat q j) (congr_nat q c) 5 1)
      have he : (q:ℤ)^2 ∣ v-3-(u-7) := by
        rw [show v-3-(u-7) = L 5 j c 1 by unfold v u S P L; ring]
        exact hd
      apply lift (b := 2) hb (by omega)
      have ha : (q:ℤ) ∣ v-3-(u-7) := dvd_sub hy hx
      have hh : (q:ℤ)^2 ∣ T u v + (v-3-(u-7)) :=
        double_neg (u := 8-2*u) (v := 3) hx ha (by unfold T; ring)
      have ht := dvd_sub hh he
      simpa only [add_sub_cancel_right] using ht

  have coordinates {h x y n : ℤ} (hn : n = x+y) (hN : 128 ≤ n)
      (hx : 5 ≤ x) (hy : 5 ≤ y) (hh : 3 ≤ h) (hh' : h ≤ 5) :
      0 < -S h x y ∧ -S h x y ≤ n^2 ∧
      0 < -P h x y ∧ -P h x y ≤ n^3 ∧ (-P h x y)^2 ≤ (-S h x y)^3 := by
    have hxy : 4*(x*y) ≤ n^2 := by rw [hn]; nlinarith [sq_nonneg (x-y)]
    have hxy' : 0 < x*y := mul_pos (by omega) (by omega)
    have hu : -S h x y = n*(n-h)-x*y := by unfold S; rw [hn]; ring
    have hv : -P h x y = (x*y)*(n-h) := by unfold P; rw [hn]; ring
    rw [hu,hv]
    have hu₁ : n^2 ≤ 2*(n*(n-h)-x*y) := by
      nlinarith [show 0 ≤ n*(5-h) from mul_nonneg (by omega) (by omega)]
    have hu₂ : n*(n-h)-x*y ≤ n^2 := by nlinarith
    have hn0 : 0 < n := by omega
    have hv₁ : 0 < x*y*(n-h) := mul_pos hxy' (by omega)
    have hv₂ : 4*(x*y*(n-h)) ≤ n^3 := by
      calc
        _ = 4*(x*y)*(n-h) := by ring
        _ ≤ n^2*n := by
          have h0 : 0 < n-h := by omega
          gcongr
          omega
        _ = n^3 := by ring
    have ht : 0 < n^2 := by positivity
    refine ⟨by omega,hu₂,hv₁,by omega,?_⟩
    have hp : 0 < n*(n-h)-x*y := by omega
    have hs : (4*(x*y*(n-h)))^2 ≤ (2*(n*(n-h)-x*y))^3 := by
      calc
        _ ≤ (n^3)^2 := by gcongr
        _ = (n^2)^3 := by ring
        _ ≤ _ := by gcongr
    nlinarith only [hs,sq_nonneg (x*y*(n-h))]

  have sizes {h x y n : ℤ} (hn : n = x+y) (hN : 128 ≤ n)
      (hx : 5 ≤ x) (hy : 5 ≤ y) (hh : 3 ≤ h) (hh' : h ≤ 5) :
      (0 < 2-S h x y ∧ 2-S h x y ≤ 3*n^2) ∧
      (0 < W (S h x y) (P h x y) ∧ W (S h x y) (P h x y) ≤ 165*n^6) ∧
      (0 < T (S h x y) (P h x y) ∧ T (S h x y) (P h x y) ≤ 526*n^6) := by
    obtain ⟨hu,hu',hv,hv',ht⟩ := coordinates hn hN hx hy hh hh'
    let u := -S h x y
    let v := -P h x y
    have hnp : 1 ≤ n := by omega
    have n2 : 1 ≤ n^2 := one_le_pow₀ hnp
    have n6 : 1 ≤ n^6 := one_le_pow₀ hnp
    have m₁ : u ≤ n^6 := hu'.trans (pow_le_pow_right₀ hnp (by decide : 2 ≤ 6))
    have m₂ : v ≤ n^6 := hv'.trans (pow_le_pow_right₀ hnp (by decide : 3 ≤ 6))
    have m₃ : u^2 ≤ n^6 :=
      calc
        _ ≤ (n^2)^2 := by exact pow_le_pow_left₀ hu.le hu' _
        _ = n^4 := by ring
        _ ≤ _ := pow_le_pow_right₀ hnp (by decide : 4 ≤ 6)
    have m₄ : u^3 ≤ n^6 := by
      calc
        _ ≤ (n^2)^3 := pow_le_pow_left₀ hu.le hu' _
        _ = _ := by ring
    have m₅ : u*v ≤ n^6 :=
      calc
        _ ≤ n^2*n^3 := mul_le_mul hu' hv' hv.le (by positivity)
        _ = n^5 := by ring
        _ ≤ _ := pow_le_pow_right₀ hnp (by decide : 5 ≤ 6)
    have m₆ : v^2 ≤ n^6 := ht.trans m₄
    have hw : W (S h x y) (P h x y) =
        2*u^3+20*u^2+u*v+66*u+v^2+3*v+72 := by unfold W u v; ring
    have ht' : T (S h x y) (P h x y) =
        2*u^3+32*u^2+5*u*v+168*u-v^2+30*v+288 := by unfold T u v; ring
    rw [hw,ht']
    change 0 < u at hu
    change 0 < v at hv
    change v^2 ≤ u^3 at ht
    refine ⟨⟨by unfold u at hu; omega,by omega⟩,⟨by positivity,?_⟩,?_,?_⟩
    · linarith only [m₁,m₂,m₃,m₄,m₅,m₆,n6]
    · linarith only [ht,hu,hv,pow_pos hu 3, sq_nonneg u, mul_pos hu hv]
    · linarith only [m₁,m₂,m₃,m₄,m₅,sq_nonneg v,n6]

  have base_bound {h x y n : ℤ} (hn : n = x+y) (hN : 128 ≤ n)
      (hx : 5 ≤ x) (hy : 5 ≤ y) (hh : 3 ≤ h) (hh' : h ≤ 5) (d e f : ℕ) :
      B h x y d e f ≠ 0 ∧ |B h x y d e f| ≤ n^(3*(d+e+f)) := by
    have hn0 : 0 < n := by omega
    have hl : ∀ r : ℤ, 0 ≤ r → r ≤ 2 → L h x y r ≠ 0 ∧ |L h x y r| ≤ n^3 := by
      intro r hr hr'
      unfold L
      constructor
      · exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
      · rw [abs_mul,abs_mul,show n^3 = n*n*n by ring]
        gcongr <;> rw [abs_le] <;> omega
    obtain ⟨a,ha⟩ := hl 0 (by decide) (by decide)
    obtain ⟨b,hb⟩ := hl 1 (by decide) (by decide)
    obtain ⟨c,hc⟩ := hl 2 (by decide) (by decide)
    unfold B
    constructor
    · exact mul_ne_zero (mul_ne_zero (pow_ne_zero d a) (pow_ne_zero e b)) (pow_ne_zero f c)
    · rw [pow_mul,pow_add,pow_add]
      simp only [abs_mul,abs_pow]
      gcongr

  have product_size {n d e k : ℕ} {x y : ℤ} (hx : x ≠ 0 ∧ |x| ≤ (n:ℤ)^d)
      (hy : 0 < y ∧ y ≤ (k:ℤ)*n^e) : x*y ≠ 0 ∧ (x*y).natAbs ≤ k*n^(d+e) := by
    refine ⟨mul_ne_zero hx.1 hy.1.ne',?_⟩
    rw [← Int.ofNat_le,Int.natCast_natAbs,abs_mul,abs_of_pos hy.1]
    push_cast
    calc
      _ ≤ (n:ℤ)^d * ((k:ℤ)*n^e) := mul_le_mul hx.2 hy.2 hy.1.le (by positivity)
      _ = _ := by rw [pow_add]; ring

  have binomial {n i : ℕ} (hn : 128 ≤ n) (hi : i ≤ 7) :
      n^i ≤ 2*i.factorial*n.choose i := by
    have h : 64^i ≤ 2*61^i := by interval_cases i <;> decide
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 61^i)
    calc
      61^i * n^i = (61*n)^i := (mul_pow _ _ _).symm
      _ ≤ (64*(n+1-i))^i := Nat.pow_le_pow_left (by omega) _
      _ = 64^i * (n+1-i)^i := mul_pow _ _ _
      _ ≤ (2*61^i)*n.descFactorial i := Nat.mul_le_mul h (Nat.pow_sub_le_descFactorial n i)
      _ = 61^i*(2*i.factorial*n.choose i) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]; ring

  have lower {n i j c m d k r : ℕ} {z : ℤ} (hn : 128 ≤ n) (hi : i ≤ 7)
      (hj : n = j+c) (he : r+d=i*m) (hk : k < 2^m)
      (hz : z ≠ 0 ∧ z.natAbs ≤ k*n^d)
      (hgrid : ∀ q : ℕ, 1 < q → j%q + c%q < i → (q:ℤ)^m ∣ z) :
      n^r < (4*i.factorial*(Nat.gcd (n.choose i) (n.choose j)))^m := by
    have hd := grid_divisibility hj (by omega : i ≤ n) z hz.1 hgrid
    have hp := gcd_pos (by omega : i ≤ n) j
    have hs : 0 < z.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hz.1)
    have hc := (Nat.le_of_dvd (by positivity) hd).trans (Nat.mul_le_mul_left _ hz.2)
    have hn' : 0 < n := by omega
    have hfact := Nat.factorial_pos i
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ n^d)
    calc
      n^r * n^d = (n^i)^m := by rw [← pow_add,he,pow_mul]
      _ ≤ (2*i.factorial*n.choose i)^m := Nat.pow_le_pow_left (binomial hn hi) _
      _ ≤ (2*i.factorial)^m * ((Nat.gcd (n.choose i) (n.choose j))^m * (k*n^d)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ hc
      _ < (2*i.factorial)^m * ((Nat.gcd (n.choose i) (n.choose j))^m * (2^m*n^d)) := by
        exact Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_right hk (by positivity)) (by positivity)) (by positivity)
      _ = (4*i.factorial*(Nat.gcd (n.choose i) (n.choose j)))^m*n^d := by
        rw [show 4*i.factorial*(Nat.gcd (n.choose i) (n.choose j)) = 2*i.factorial*(Nat.gcd (n.choose i) (n.choose j))*2 by ring,
          mul_pow (2*i.factorial*(Nat.gcd (n.choose i) (n.choose j))) 2, mul_pow (2*i.factorial) (Nat.gcd (n.choose i) (n.choose j))]
        ring

  have index4 {n j : ℕ} (hn : 128 ≤ n) (hj : 4 < j) (hj' : j ≤ n/2) :
      n^7 < (4*Nat.factorial 4*(Nat.gcd (n.choose 4) (n.choose j)))^6 := by
    let c := n-j
    have hc : 5 ≤ c := by unfold c; omega
    have h : (n:ℤ) = (j:ℤ)+c := by unfold c; omega
    have hb := base_bound (h := 3) h (by omega) (by omega) (by omega)
      (by decide) (by decide) 3 2 0
    have hp := (sizes (h := 3) h (by omega) (by omega) (by omega)
      (by decide) (by decide)).1
    have hsize : F4 j c ≠ 0 ∧ (F4 j c).natAbs ≤ 3*n^(15+2) :=
      product_size (n := n) (d := 15) (e := 2) (k := 3) hb hp
    exact lower (c := c) hn (by decide : 4 ≤ 7) (by omega) (by decide)
      (by decide) hsize (fun _ _ hq => cert4 hq)

  have index5 {n j : ℕ} (hn : 128 ≤ n) (hj : 5 < j) (hj' : j ≤ n/2) :
      n^23 < (4*Nat.factorial 5*(Nat.gcd (n.choose 5) (n.choose j)))^16 := by
    let c := n-j
    have hc : 5 ≤ c := by unfold c; omega
    have h : (n:ℤ) = (j:ℤ)+c := by unfold c; omega
    have hb := base_bound (h := 4) h (by omega) (by omega) (by omega)
      (by decide) (by decide) 8 6 3
    have hp := (sizes (h := 4) h (by omega) (by omega) (by omega)
      (by decide) (by decide)).2.1
    have hsize : F5 j c ≠ 0 ∧ (F5 j c).natAbs ≤ 165*n^(51+6) :=
      product_size (n := n) (d := 51) (e := 6) (k := 165) hb hp
    exact lower (c := c) hn (by decide : 5 ≤ 7) (by omega) (by decide)
      (by decide) hsize (fun _ _ hq => cert5 hq)

  have index6 {n j : ℕ} (hn : 128 ≤ n) (hj : 6 < j) (hj' : j ≤ n/2) :
      n^18 < (4*Nat.factorial 6*(Nat.gcd (n.choose 6) (n.choose j)))^10 := by
    let c := n-j
    have hc : 5 ≤ c := by unfold c; omega
    have h : (n:ℤ) = (j:ℤ)+c := by unfold c; omega
    have hb := base_bound (h := 5) h (by omega) (by omega) (by omega)
      (by decide) (by decide) 5 4 3
    have hp := (sizes (h := 5) h (by omega) (by omega) (by omega)
      (by decide) (by decide)).2.2
    have hsize : F6 j c ≠ 0 ∧ (F6 j c).natAbs ≤ 526*n^(36+6) :=
      product_size (n := n) (d := 36) (e := 6) (k := 526) hb hp
    exact lower (c := c) hn (by decide : 6 ≤ 7) (by omega) (by decide)
      (by decide) hsize (fun _ _ hq => cert6 hq)
  exact ⟨fun n j => index4 (n:=n) (j:=j), fun n j => index5 (n:=n) (j:=j),
    fun n j => index6 (n:=n) (j:=j)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem seventh_bound {n j : ℕ} (hn : 128 ≤ n) (hj : 7 < j) (hj' : j ≤ n/2)
    :
    n^25 < (2^14 * (Nat.gcd (n.choose 7) (n.choose j)))^12 := by
  let U (x y : ℤ) : ℤ := (x-2)^2 + (x-2)*(y-2) + (y-2)^2

  let L (x y r : ℤ) : ℤ := (x-r)*(y-r)*(6-x-y-r)

  let F (x y : ℤ) : ℤ :=
    (4*U x y-13)*(L x y 2)^2 - (U x y-4)^2*(U x y-1)*(3*U x y-11)

  let base (x y : ℤ) : ℤ :=
    (L x y 0)^6 * (L x y 1)^5 * (L x y 2)^4 * (L x y 3)^2

  let phi (x y : ℤ) : ℤ := base x y * F x y

  have alt (x y : ℤ) :
      F x y = (4*U x y-13)*(L x y 1 * L x y 3) -
        3*(U x y-7)*(U x y-3)^2*(U x y-1) := by
    unfold F L U
    ring

  let hit (x r : ℤ) : ℕ := if x = r then 1 else 0

  let mult (a b r : ℤ) : ℕ := hit a r + hit b r + hit (6-a-b) r

  let score (a b : ℤ) : ℕ :=
    mult a b 0 * 6 + mult a b 1 * 5 + mult a b 2 * 4 + mult a b 3 * 2

  have grid : ∀ a b : Fin 7, a.val + b.val ≤ 6 →
      let A : ℤ := a.val
      let B : ℤ := b.val
      let t := score A B
      12 ≤ t ∨
      (10 ≤ t ∧ 1 ≤ mult A B 2 ∧ U A B = 4) ∨
      (12 ≤ t + (mult A B 1 + mult A B 3) ∧
        ((10 ≤ t ∧ U A B = 3) ∨ (11 ≤ t ∧ (U A B = 7 ∨ U A B = 1)))) := by
    dsimp only [score, mult, hit, U]
    decide

  have single {a x q : ℤ} (h : a ≡ x [ZMOD q]) (r : ℤ) :
      q ^ hit a r ∣ x-r := by
    unfold hit
    split
    · next e => rw [pow_one,← e]; exact h.dvd
    · rw [pow_zero]; exact one_dvd _

  have lin {a b x y q : ℤ} (hx : a ≡ x [ZMOD q])
      (hy : b ≡ y [ZMOD q]) (r : ℤ) : q ^ mult a b r ∣ L x y r := by
    unfold mult L
    rw [pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (single hx r) (single hy r))
      (single ((hx.sub_left 6).sub hy) r)

  have grid_power {a b : ℕ} {x y q : ℤ} (ha : a+b ≤ 6)
      (hx : (a:ℤ) ≡ x [ZMOD q]) (hy : (b:ℤ) ≡ y [ZMOD q]) :
      q^12 ∣ phi x y := by
    let A : ℤ := a
    let B : ℤ := b
    have hU : U A B ≡ U x y [ZMOD q] := by
      unfold U
      exact (((hx.sub_right 2).pow 2).add ((hx.sub_right 2).mul
        (hy.sub_right 2))).add ((hy.sub_right 2).pow 2)
    have h : q^(score A B) ∣ base x y := by
      unfold score base
      rw [pow_add,pow_add,pow_add,pow_mul,pow_mul,pow_mul,pow_mul]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul
        (pow_dvd_pow_of_dvd (lin hx hy 0) 6) (pow_dvd_pow_of_dvd (lin hx hy 1) 5))
          (pow_dvd_pow_of_dvd (lin hx hy 2) 4)) (pow_dvd_pow_of_dvd (lin hx hy 3) 2)
    have hg := grid ⟨a, by omega⟩ ⟨b, by omega⟩ ha
    change 12 ≤ score A B ∨ (10 ≤ score A B ∧ 1 ≤ mult A B 2 ∧ U A B = 4) ∨
      (12 ≤ score A B + (mult A B 1 + mult A B 3) ∧
        ((10 ≤ score A B ∧ U A B = 3) ∨ (11 ≤ score A B ∧ (U A B = 7 ∨ U A B = 1)))) at hg
    have lift : ∀ {k : ℕ} {z : ℤ}, 12 ≤ score A B + k → q^k ∣ z →
        q^12 ∣ base x y * z := by
      intro k z hk hz
      apply (pow_dvd_pow q hk).trans
      rw [pow_add]
      exact mul_dvd_mul h hz
    unfold phi
    rcases hg with h₁ | ⟨h₂,hm,hu⟩ | ⟨h₃,h₄⟩
    · exact dvd_mul_of_dvd_left ((pow_dvd_pow q h₁).trans h) _
    · have hl : q ∣ L x y 2 := dvd_trans (dvd_pow_self q (by omega : mult A B 2 ≠ 0))
          (lin hx hy 2)
      rw [hu] at hU
      apply lift (k := 2) (by omega)
      exact dvd_sub (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hl 2) _)
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hU.dvd 2) _) _)
    · rw [alt,mul_sub]
      apply dvd_sub
      · apply lift h₃
        rw [pow_add]
        exact dvd_mul_of_dvd_right (mul_dvd_mul (lin hx hy 1) (lin hx hy 3)) _
      · rcases h₄ with ⟨ht,hu⟩ | ⟨ht,hu|hu⟩ <;> rw [hu] at hU
        · exact lift (k := 2) (by omega)
            (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hU.dvd 2) _) _)
        · apply lift (k := 1) (by omega)
          rw [pow_one]
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hU.dvd _) _) _
        · apply lift (k := 1) (by omega)
          rw [pow_one]
          exact dvd_mul_of_dvd_right hU.dvd _

  have octic_bound {x y : ℤ} (hx : 8 ≤ x) (hy : 8 ≤ y) :
      F x y < 0 ∧ |F x y| ≤ 3*(x+y)^8 := by
    have h : 108 ≤ U x y := by
      unfold U
      nlinarith [sq_nonneg (x-8), sq_nonneg (y-8), mul_nonneg (sub_nonneg.mpr hx)
        (sub_nonneg.mpr hy)]
    have ht : U x y ≤ (x+y)^2 := by
      unfold U
      nlinarith
    let D := (x-y)*(2*x+y-6)*(x+2*y-6)
    have eq : 27 * F x y = -(4*U x y-13)*D^2 -
        (U x y-3)^2*(65*(U x y)^2-584*U x y+528) := by
      unfold F U L D
      ring
    have h₁ : -(4*U x y-13)*D^2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) (sq_nonneg _)
    have h₂ : 0 < (U x y-3)^2*(65*(U x y)^2-584*U x y+528) := by
      apply mul_pos (pow_pos (by omega) _)
      nlinarith [sq_nonneg (U x y-108)]
    have hneg : F x y < 0 := by omega
    refine ⟨hneg,?_⟩
    rw [abs_of_neg hneg]
    have hn : 0 < U x y := by omega
    have hb : 0 ≤ (4*U x y-13)*(L x y 2)^2 :=
      mul_nonneg (by omega) (sq_nonneg _)
    calc
      -F x y ≤ (U x y-4)^2*(U x y-1)*(3*U x y-11) := by unfold F; omega
      _ ≤ (U x y)^2*(U x y)*(3*U x y) := by
        have hpos : 0 ≤ U x y-4 := by omega
        have hpos' : 0 ≤ U x y-1 := by omega
        gcongr <;> omega
      _ = 3*(U x y)^4 := by ring
      _ ≤ 3*((x+y)^2)^4 := by gcongr
      _ = 3*(x+y)^8 := by ring

  have line_bound {x y r : ℤ} (hx : 8 ≤ x) (hy : 8 ≤ y)
      (hr : 0 ≤ r) (hr' : r ≤ 3) : L x y r ≠ 0 ∧ |L x y r| ≤ (x+y)^3 := by
    unfold L
    constructor
    · exact mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
    · rw [abs_mul,abs_mul,show (x+y)^3=(x+y)*(x+y)*(x+y) by ring]
      have h0 : 0 < x+y := by omega
      gcongr <;> rw [abs_le] <;> omega

  have size {j c : ℕ} (hj : 8 ≤ j) (hc : 8 ≤ c) :
      (phi j c).natAbs ≠ 0 ∧ (phi j c).natAbs ≤ 3*(j+c)^59 := by
    have H : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → L j c r ≠ 0 ∧ |L j c r| ≤ ((j:ℤ)+c)^3 :=
      fun _ hr hr' => line_bound (by omega) (by omega) hr hr'
    obtain ⟨hF,hF'⟩ := octic_bound (x := j) (y := c) (by omega) (by omega)
    obtain ⟨a,ha⟩ := H 0 (by decide) (by decide)
    obtain ⟨b,hb⟩ := H 1 (by decide) (by decide)
    obtain ⟨d,hd⟩ := H 2 (by decide) (by decide)
    obtain ⟨e,he⟩ := H 3 (by decide) (by decide)
    constructor
    · apply Int.natAbs_ne_zero.mpr
      unfold phi base
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ a)
        (pow_ne_zero _ b)) (pow_ne_zero _ d)) (pow_ne_zero _ e)) hF.ne
    · rw [← Int.ofNat_le, Int.natCast_natAbs]
      push_cast
      unfold phi base
      simp only [abs_mul,abs_pow]
      let R : ℤ := (j:ℤ)+c
      change _ ≤ 3*R^59
      have hr : 0 ≤ R := by unfold R; omega
      calc
        _ ≤ (R^3)^6 * (R^3)^5 * (R^3)^4 * (R^3)^2 * (3*R^8) := by
          gcongr
        _ = 3*R^59 := by ring
  have certificate {n j c : ℕ} (hn : n = j+c) (hj : 8 ≤ j) (hc : 8 ≤ c)
      :
      (n.choose 7)^12 ≤ (Nat.gcd (n.choose 7) (n.choose j))^12 * (3*n^59) := by
    obtain ⟨h₁,h₂⟩ := size hj hc
    rw [← hn] at h₂
    have hpos := gcd_pos (by omega : 7 ≤ n) j
    have hz : 0 < (phi j c).natAbs := Nat.pos_of_ne_zero h₁
    apply le_trans _ (Nat.mul_le_mul_left _ h₂)
    apply Nat.le_of_dvd (by positivity)
    apply grid_divisibility hn (by omega) _ (Int.natAbs_ne_zero.mp h₁)
    intro q _ hq
    have aux : ∀ t : ℕ, ((t%q:ℕ):ℤ) ≡ (t:ℤ) [ZMOD (q:ℤ)] := by
      intro t
      apply Int.modEq_of_dvd
      refine ⟨(t/q:ℕ),?_⟩
      have ht : (t:ℤ) = ↑(t%q)+(q:ℤ)*↑(t/q) := by exact_mod_cast (Nat.mod_add_div t q).symm
      omega
    exact grid_power (by omega : j%q + c%q ≤ 6) (aux j) (aux c)

  have binomial_lower {n : ℕ} (hn : 128 ≤ n) :
      n^7 ≤ 10080*n.choose 7 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 61^7)
    calc
      61^7 * n^7 = (61*n)^7 := (mul_pow _ _ _).symm
      _ ≤ (64*(n+1-7))^7 := Nat.pow_le_pow_left (by omega) _
      _ = 64^7 * (n+1-7)^7 := mul_pow _ _ _
      _ ≤ 64^7 * n.descFactorial 7 := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n 7)
      _ ≤ 61^7 * (10080*n.choose 7) := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc,← mul_assoc]
        exact Nat.mul_le_mul_right _ (by decide)
  have hc := certificate (j := j) (c := n-j) (n := n) (by omega) hj (by omega)
  have hpos : 0 < n := by omega
  have hp := gcd_pos (by omega : 7 ≤ n) j
  apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ n^59)
  calc
    n^25 * n^59 = (n^7)^12 := by ring
    _ ≤ (10080*n.choose 7)^12 := Nat.pow_le_pow_left (binomial_lower hn) _
    _ ≤ 10080^12 * ((Nat.gcd (n.choose 7) (n.choose j))^12 * (3*n^59)) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ hc
    _ = (10080^12 * 3) * ((Nat.gcd (n.choose 7) (n.choose j))^12*n^59) := by ring
    _ < (2^14)^12 * ((Nat.gcd (n.choose 7) (n.choose j))^12*n^59) :=
      Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ = (2^14*(Nat.gcd (n.choose 7) (n.choose j)))^12*n^59 := by ring

/-- Absorb all the bounded constants into one integral power of n. -/
lemma compare_powers {n P d a m b c D : ℕ} (hn : 0 < n)
    (hheight : 15000000 ≤ Nat.log 2 n)
    (hlo : n^d ≤ (2^D * P)^m * n^a) (hhi : P^b ≤ n^c)
    (hgap : a*b+c*m < d*b) (hcost : D*(m*b) < 15000000) : False := by
  have hconstant : 2^(D*(m*b)) < n :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (lt_of_lt_of_le hcost hheight)) (Nat.pow_log_le_self _ hn.ne')
  have h := calc
    n^(d*b) = (n^d)^b := pow_mul _ _ _
    _ ≤ ((2^D * P)^m * n^a)^b := Nat.pow_le_pow_left hlo _
    _ = 2^(D*(m*b)) * (n^(a*b)*(P^b)^m) := by
      simp only [mul_pow, ← pow_mul]
      rw [Nat.mul_assoc D m b, Nat.mul_comm b m]
      ring
    _ ≤ 2^(D*(m*b)) * (n^(a*b)*(n^c)^m) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hhi _))
    _ < n * (n^(a*b)*(n^c)^m) := Nat.mul_lt_mul_of_pos_right hconstant (by positivity)
    _ = n^(a*b+c*m+1) := by rw [← pow_mul,← pow_add,pow_succ,mul_comm]
    _ ≤ n^(d*b) := Nat.pow_le_pow_right hn hgap
  exact h.false

theorem intermediate {n i j : ℕ} (hi : 8 ≤ i) (hit : i < 35) (hij : i < j)
    (hj : j ≤ n/2) (hheight : 15000000 ≤ Nat.log 2 n)
    (hhi : (∏ p ∈ (range i).filter Nat.Prime,
      p ^ ((range i).sup fun r => (n-r).factorization p))^13 ≤ n^27)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j)) :
    False := by
  let K := 2*i/3
  let A := K*(K+1)/2
  let m := 3*K+1-i
  have opt : ∀ t : Fin 35, 8 ≤ t.val →
      let k := 2*t.val/3
      let u := k*(k+1)/2
      let v := 3*k+1-t.val
      k < t.val ∧ v+t.val ≤ 3*k+1 ∧ 2*u = k*(k+1) ∧
        (3*u)*13+27*v < (t.val*v)*13 ∧ 238*(v*13) < 15000000 ∧
        2^t.val*t.val.factorial ≤ 2^238 := by decide
  obtain ⟨hk,hm,hA,hgap,hcost,hfact⟩ := opt ⟨i,hit⟩ hi
  let E := fun p : ℕ => (range i).sup fun r => (n-r).factorization p
  let P := ∏ p ∈ (range i).filter Nat.Prime, p ^ E p
  have he : ∀ p : ℕ, p.Prime → ∀ d ≤ Nat.log p n, n%p^d < i → d ≤ E p := by
    intro p hp d _ hr
    have hd : p^d ∣ n-n%p^d := ⟨n/p^d,by have := Nat.mod_add_div n (p^d); omega⟩
    have hh : d ≤ (n-n%p^d).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega : n-n%p^d ≠ 0)).mp hd
    exact hh.trans (le_sup (f := fun r => (n-r).factorization p) (mem_range.mpr hr))
  have hu := factorial_gain (K := K) (m := m) (A := A) hij (by omega) hk hm hA
    (fun _ => 0) (fun _ => 0) (fun _ => Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
    E he (fun _ _ => rfl) (fun _ _ _ => Nat.zero_le _) hbad
  have hw : 0 < K.superFactorial := by
    rw [← Nat.prod_range_succ_factorial]
    exact prod_pos fun t _ => Nat.factorial_pos t
  simp only [pow_zero, prod_const_one,mul_one] at hu
  have hL : (n.choose i)^m ≤ (n^3)^A * P^m :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hu
  have hb : n^i ≤ 2^238 * n.choose i := by
    calc
      n^i ≤ (2*(n+1-i))^i := Nat.pow_le_pow_left (by omega) _
      _ ≤ 2^i * n.descFactorial i := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
      _ ≤ _ := by
        rw [Nat.descFactorial_eq_factorial_mul_choose,← mul_assoc]
        exact Nat.mul_le_mul_right _ hfact
  apply compare_powers (P:=P) (d:=i*m) (a:=3*A) (D:=238) (m:=m) (by omega)
    hheight _ hhi hgap hcost
  calc
    n^(i*m) = (n^i)^m := pow_mul _ _ _
    _ ≤ (2^238*n.choose i)^m := Nat.pow_le_pow_left hb _
    _ ≤ (2^238)^m * ((n^3)^A*P^m) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ hL
    _ = (2^238*P)^m*n^(3*A) := by rw [mul_pow, pow_mul]; ring

lemma small_pair (a b c n : ℕ) (hab : (a*b)^7 ≤ n^8) (hac : (a*c)^7 ≤ n^8)
    (hbc : (b*c)^7 ≤ n^8) : (a*b*c)^14 ≤ n^24 := by
  calc
    (a*b*c)^14 = (a*b)^7*(a*c)^7*(b*c)^7 := by ring
    _ ≤ n^8*n^8*n^8 := Nat.mul_le_mul (Nat.mul_le_mul hab hac) hbc
    _ = n^24 := by ring

end E699Whole

open E699Whole Finset

lemma low_cap {n i : ℕ} (hi : i ≤ 6) (hn : 128 ≤ n)
    (hheight : 15000000 ≤ Nat.log 2 n) (h : H2) (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (h₁ : p < q) (h₂ : q ≤ 5) :
    (p^((range i).sup fun r => (n-r).factorization p) *
      q^((range i).sup fun r => (n-r).factorization q))^7 ≤ n^8 := by
  have aux : ∀ t : ℕ, t.Prime → ∃ r : ℕ, r < 6 ∧
      t^((range i).sup fun u => (n-u).factorization t) ∣ n-r := by
    intro t ht
    by_cases h0 : i = 0
    · exact ⟨0,by decide,by simp [h0]⟩
    obtain ⟨r,hr,he⟩ := exists_mem_eq_sup (range i)
      (nonempty_range_iff.mpr h0) (fun u => (n-u).factorization t)
    have hm := mem_range.mp hr
    refine ⟨r,by omega,?_⟩
    rw [he]
    exact (ht.pow_dvd_iff_le_factorization (by omega : n-r ≠ 0)).mpr le_rfl
  exact h n p q _ _ hheight hp hq h₁ h₂ (aux p hp) (aux q hq)

lemma short_comparison {n i j d C b c m : ℕ} (hi : i ≤ n) (hn : 0 < n)
    (hheight : 15000000 ≤ Nat.log 2 n)
    (hbad : ¬ ∃ p : ℕ, p.Prime ∧ i ≤ p ∧ p ∣ Nat.gcd (n.choose i) (n.choose j))
    (hlo : n^d < (C * Nat.gcd (n.choose i) (n.choose j))^m)
    (hhi : (∏ p ∈ (range i).filter Nat.Prime,
      p ^ ((range i).sup fun r => (n-r).factorization p))^b ≤ n^c)
    (hC : C ≤ 2^14) (hgap : 0*b + c*m < d*b) (hcost : 14*(m*b) < 15000000) : False := by
  have hd := gcd_dvd_shiftProduct (j:=j) hi (fun p hp hm h => hbad ⟨p,hp,hm,h⟩)
  refine compare_powers (a:=0) (m:=m) (d:=d) (D:=14) hn hheight ?_ hhi hgap hcost
  rw [pow_zero,mul_one]
  exact hlo.le.trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul hC (Nat.le_of_dvd (shiftProduct_pos n i) hd)) _)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos699_erdos_699_R2.H3 := by
  intro h1 h2 h3 h4 n i j hi hij hj
  by_cases ht : 35 ≤ i
  · rcases h4 n i ht (by omega) with ⟨p,hp,hle,hw⟩ | ⟨K,m,A,hK,hm,hA,hlt⟩
    · exact E699B3.window (by omega) hij hj hp hle hw
    let f := fun q : ℕ => if i ≤ q then 0 else if i%q = 0 then m else
      min m (K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)))
    have hf : ∀ q, f q ≤ m := by
      intro q
      unfold f
      split
      · exact Nat.zero_le _
      split
      · exact le_rfl
      · exact min_le_left _ _
    have hf' : ∀ q, 1 < q → i%q ≠ 0 →
        f q ≤ K/q * (3*(q-1)-(q-1+i%q)) + (3*(K%q)-(q-1+i%q)) := by
      intro q _ hq
      unfold f
      rw [if_neg hq]
      split
      · exact Nat.zero_le _
      · exact min_le_right _ _
    by_contra hb
    exact hlt.not_ge (factorial_gain hij (by omega) hK hm hA f
      (fun p => ∑ d ∈ Ico 1 (Nat.log p n+1), f (p^d)) hf hf'
      (fun p => Nat.log p n) (fun _ _ _ hd _ => hd)
      (fun _ hq => if_pos hq) (fun _ _ _ => le_rfl) hb)
  have hit : i < 35 := by omega
  by_cases hsmall : Nat.log 2 n < 15000000
  · obtain ⟨p,e,hp,hpi,he,hq,hn,hj'⟩ := h1 n i j hi hit hsmall hij hj
    refine ⟨p,hp,hpi,Nat.dvd_gcd ?_ (E699B3.dvd_choose_of_digit hp (by omega) he hj')⟩
    exact E699B3.dvd_choose_of_digit (e:=e) hp (by omega) he (by rwa [Nat.mod_eq_of_lt hq])
  have hheight := le_of_not_gt hsmall
  have hn : 0 < n := by omega
  have hn' : 128 ≤ n := le_trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 7 ≤ Nat.log 2 n by omega))
    (Nat.pow_log_le_self 2 hn.ne')
  by_contra hb
  by_cases h8 : 8 ≤ i
  · exact intermediate h8 hit hij hj hheight (h3 n i (by omega) hit hheight) hb
  by_cases h7 : i = 7
  · subst i
    exact short_comparison (by omega) hn hheight hb (seventh_bound hn' hij hj)
      (h3 n 7 (by decide) (by decide) hheight) le_rfl (by decide) (by decide)
  have hi6 : i ≤ 6 := by omega
  have hc := low_cap hi6 hn' hheight h2
  have h23 := hc 2 3 (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hfour,hfive,hsix⟩ := low_bounds
  interval_cases i
  · apply short_comparison (b:=7) (c:=8) (by omega) hn hheight hb
      (hfour n j hn' hij hj) _ (by decide) (by decide) (by decide)
    rw [show (range 4).filter Nat.Prime = {2,3} by decide,prod_insert (by decide),prod_singleton]
    exact h23
  · apply short_comparison (b:=7) (c:=8) (by omega) hn hheight hb
      (hfive n j hn' hij hj) _ (by decide) (by decide) (by decide)
    rw [show (range 5).filter Nat.Prime = {2,3} by decide,prod_insert (by decide),prod_singleton]
    exact h23
  · have h25 := hc 2 5 (by decide) (by decide) (by decide) (by decide)
    have h35 := hc 3 5 (by decide) (by decide) (by decide) (by decide)
    apply short_comparison (b:=14) (c:=24) (by omega) hn hheight hb
      (hsix n j hn' hij hj) _ (by decide) (by decide) (by decide)
    rw [show (range 6).filter Nat.Prime = {2,3,5} by decide,prod_insert (by decide),
      prod_insert (by decide),prod_singleton,← mul_assoc]
    exact small_pair _ _ _ _ h23 h25 h35

end OMA.R_Erdos699_erdos_699_R2_H3_R2

