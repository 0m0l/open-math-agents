import OMAReductions.R_oeis_a027697_R1
import Mathlib

-- Reduction oeis-a027697.R1.H3.R2 of step oeis-a027697.R1.H3
-- Credit: @minimumnz

namespace OMA.R_oeis_a027697_R1_H3_R2

open OMA.S_oeis_a027697 Filter Finset ArithmeticFunction

-- Write t(n) = (-1)^s2(n).  We first analyze complete and incomplete
-- four-term blocks, keeping the residues modulo 3 separate.
lemma tm0 (n : ℕ) : (-1:ℤ)^s2 (2*n) = (-1:ℤ)^s2 n := by
  by_cases h : n=0
  · simp [h]
  simp [s2, Nat.digits_base_mul (by decide : 1 < 2) (Nat.pos_of_ne_zero h)]

lemma tm1 (n : ℕ) : (-1:ℤ)^s2 (2*n+1) = -(-1:ℤ)^s2 n := by
  rw [add_comm]
  unfold s2
  rw [Nat.digits_add 2 (by decide) 1 n (by decide) (by simp)]
  simp [pow_succ]

lemma tm4 (n : ℕ) :
    (-1:ℤ)^s2 (4*n) = (-1:ℤ)^s2 n ∧
    (-1:ℤ)^s2 (4*n+1) = -(-1:ℤ)^s2 n ∧
    (-1:ℤ)^s2 (4*n+2) = -(-1:ℤ)^s2 n ∧
    (-1:ℤ)^s2 (4*n+3) = (-1:ℤ)^s2 n := by
  rw [show 4*n+3 = 2*(2*n+1)+1 by omega,show 4*n+2 = 2*(2*n+1) by omega,
    show 4*n = 2*(2*n) by omega]
  simp [tm0,tm1]

lemma pm (n : ℕ) : (-1:ℤ)^s2 n = 1 ∨ (-1:ℤ)^s2 n = -1 := by
  rcases Nat.even_or_odd (s2 n) with h|h
  · exact Or.inl h.neg_one_pow
  exact Or.inr h.neg_one_pow

lemma rows (f g : ℕ → ℤ)
    (hf : ∀ n, f n = if n%3 = 0 then (-1:ℤ)^s2 n else if n%3 = 2 then -(-1:ℤ)^s2 n else 0)
    (hg : ∀ n, g n = if n%2 = 1 ∧ n%3 ≠ 0 then -(-1:ℤ)^s2 n else 0) (n : ℕ) :
    f (4*n)+f (4*n+1)+f (4*n+2)+f (4*n+3) = 3 * f n ∧
    g (4*n)+g (4*n+1)+g (4*n+2)+g (4*n+3) = f n ∧
    -2 ≤ f (4*n) ∧ -2 ≤ f (4*n)+f (4*n+1) ∧
    -2 ≤ f (4*n)+f (4*n+1)+f (4*n+2) ∧
    g (4*n) = 0 ∧ -1 ≤ g (4*n+1) ∧ g (4*n+2) = 0 := by
  obtain ⟨a,b,c,d⟩ := tm4 n
  have h := pm n
  simp only [hf,hg,a,b,c,d]
  rcases (show n%3 = 0 ∨ n%3 = 1 ∨ n%3 = 2 by omega) with e|e|e <;>
    simp (disch := omega) only [if_pos,if_neg] <;> rcases h with h|h <;> rw [h] <;> norm_num

lemma blocks (f g : ℕ → ℤ)
    (hf : ∀ n, f n = if n%3 = 0 then (-1:ℤ)^s2 n else if n%3 = 2 then -(-1:ℤ)^s2 n else 0)
    (hg : ∀ n, g n = if n%2 = 1 ∧ n%3 ≠ 0 then -(-1:ℤ)^s2 n else 0) (x : ℕ) :
    3 * (∑ i ∈ range (x/4), f i) - 2 ≤ ∑ i ∈ range x, f i ∧
    (∑ i ∈ range (x/4), f i) - 1 ≤ ∑ i ∈ range x, g i := by
  have full (n : ℕ) : (∑ i ∈ range (4*n), f i) = 3 * ∑ i ∈ range n, f i ∧
      (∑ i ∈ range (4*n), g i) = ∑ i ∈ range n, f i := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨a,b,_⟩ := rows f g hf hg n
      rw [show 4*n.succ = 4*n+1+1+1+1 by omega]
      simp only [sum_range_succ]
      constructor <;> linarith [ih.1,ih.2]
  generalize eq : x / 4 = n
  obtain ⟨a,b⟩ := full n
  obtain ⟨_,_,c,d,e,h,j,l⟩ := rows f g hf hg n
  rcases (show x=4*n ∨ x=4*n+1 ∨ x=4*n+1+1 ∨ x=4*n+1+1+1 by omega)
    with rfl|rfl|rfl|rfl <;> simp only [sum_range_succ,a,b] <;> constructor <;> linarith

set_option maxHeartbeats 900000 in
lemma newman (g : ℕ → ℤ)
    (hg : ∀ n, g n = if n%2 = 1 ∧ n%3 ≠ 0 then -(-1:ℤ)^s2 n else 0)
    (k x : ℕ) (hx : 4^(k+2) ≤ x) (ub : x < 4^(k+3)) :
    (3:ℤ)^k ≤ ∑ i ∈ range x, g i := by
  let f (n : ℕ) := if n%3 = 0 then (-1:ℤ)^s2 n else if n%3 = 2 then -(-1:ℤ)^s2 n else 0
  have aux (j n : ℕ) (lo : 4^(j+1) ≤ n) (hi : n < 4^(j+2)) :
      (3:ℤ)^j + 1 ≤ ∑ i ∈ range n, f i := by
    induction j generalizing n with
    | zero =>
      norm_num at lo hi
      interval_cases n <;> unfold f <;> decide +kernel
    | succ j ih =>
      rw [pow_succ] at lo hi ⊢
      have a := ih (n/4) (by omega) (by omega)
      have b := (blocks f g (fun _ => rfl) hg n).1
      linarith
  rw [pow_succ] at hx ub
  have a := aux k (x/4) (by omega) (by omega)
  have b := (blocks f g (fun _ => rfl) hg x).2
  linarith

lemma quadratic (k : ℕ) (lo : 2 ≤ k) : (k:ℤ)^2 ≤ 3^k := by
  induction k, lo using Nat.le_induction with
  | base => norm_num
  | succ i h ih =>
    rw [pow_succ (3:ℤ),Int.natCast_succ]
    have t : (2:ℤ) ≤ i := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr t) (show (0:ℤ) ≤ i by omega)]

lemma indicator (n : ℕ) : (∑ z ∈ n.divisorsAntidiagonal,
    moebius z.1 * (z.2.primeFactors.card:ℤ)) = if n.Prime then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn,Nat.not_prime_zero]
  have h (k : ℕ) (_ : 0 < k) :
      (∑ i ∈ k.divisors, if i.Prime then (1:ℤ) else 0) = k.primeFactors.card := by
    rw [Nat.primeFactors_eq_to_filter_divisors_prime,←sum_filter]
    simp
  simpa only [zsmul_eq_mul,Int.cast_id] using
    (sum_eq_iff_sum_smul_moebius_eq (f := fun i => if i.Prime then (1:ℤ) else 0)
      (g := fun k => (k.primeFactors.card:ℤ))).mp h n (Nat.pos_of_ne_zero hn)

lemma sieve (g : ℕ → ℤ) (x : ℕ) :
    (∑ n ∈ range x, ∑ z ∈ n.divisorsAntidiagonal with z.1 ≤ z.2,
      g n * moebius z.1 * (z.2.primeFactors.card:ℤ)) +
    (∑ n ∈ range x, ∑ z ∈ n.divisorsAntidiagonal with z.2 < z.1,
      g n * moebius z.1 * (z.2.primeFactors.card:ℤ)) =
    ∑ n ∈ range x, if n.Prime then g n else 0 := by
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun n _ => ?_)
  simp only [←not_le]
  rw [sum_filter_add_sum_filter_not]
  simp only [mul_assoc, ← mul_sum, indicator]
  split <;> simp

lemma compare (g : ℕ → ℤ)
    (hg : ∀ n, g n = if n%2 = 1 ∧ n%3 ≠ 0 then -(-1:ℤ)^s2 n else 0)
    (x : ℕ) (hx : 4 ≤ x) :
    (∑ n ∈ range x, if n.Prime then g n else 0) =
      (Nat.count (fun p => p.Prime ∧ Odd (s2 p)) x : ℤ) -
      Nat.count (fun p => p.Prime ∧ Even (s2 p)) x := by
  induction x, hx using Nat.le_induction with
  | base =>
    simp only [hg]
    decide +kernel
  | succ i hi ih =>
    rw [sum_range_succ, ih,Nat.count_succ,Nat.count_succ]
    by_cases h : i.Prime
    · have a : i % 2 = 1 := h.eq_two_or_odd.resolve_left (by omega)
      have b : i % 3 ≠ 0 := fun e => by
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp (Nat.dvd_of_mod_eq_zero e)
        omega
      rcases Nat.even_or_odd (s2 i) with c|c
      · have d := Nat.not_odd_iff_even.mpr c
        simp only [h,c,d,hg,a,Even.neg_one_pow c, and_self,if_true,true_and,if_false]
        omega
      · have d := Nat.not_even_iff_odd.mpr c
        simp only [h,c,d,hg,a,Odd.neg_one_pow c, and_self,if_true,true_and,if_false]
        omega
    simp [h]

lemma window (p : ℕ → Prop) [DecidablePred p] (x B : ℕ) :
    Nat.count p (x+B) ≤ Nat.count p x + B := by
  induction B with
  | zero => simp
  | succ i ih =>
    rw [←add_assoc, Nat.count_succ]
    split <;> omega

-- Möbius inversion of the number of distinct prime factors gives the
-- prime indicator exactly. Split the hyperbola dm < x along the diagonal.
-- These are separate estimates on the two complementary triangles.
def H1 : Prop :=
  let g (n : ℕ) := if n%2 = 1 ∧ n%3 ≠ 0 then -(-1:ℤ)^s2 n else 0
  ∀ᶠ x : ℕ in atTop,
    7 * (∑ n ∈ range x, g n) ≤
    4 * ((Nat.log 4 x:ℤ)+1) * (∑ n ∈ range x, ∑ z ∈ n.divisorsAntidiagonal with z.1 ≤ z.2,
      g n * moebius z.1 * (z.2.primeFactors.card:ℤ))

def H2 : Prop :=
  let g (n : ℕ) := if n%2 = 1 ∧ n%3 ≠ 0 then -(-1:ℤ)^s2 n else 0
  ∀ᶠ x : ℕ in atTop,
    -3 * (∑ n ∈ range x, g n) ≤
    2 * ((Nat.log 4 x:ℤ)+1) * (∑ n ∈ range x, ∑ z ∈ n.divisorsAntidiagonal with z.2 < z.1,
      g n * moebius z.1 * (z.2.primeFactors.card:ℤ))

lemma transfer (k B : ℕ) (lo : 8*B+3 ≤ k) (b S L : ℤ)
    (a : 7*b ≤ 4*((k:ℤ)+3)*S) (c : -3*b ≤ 2*((k:ℤ)+3)*L) (h : 3^k ≤ b) :
    (B:ℤ) ≤ S+L := by
  have sq := quadratic k (by omega)
  have high : 8*(B:ℤ)+3 ≤ k := by omega
  have lower : 4*((k:ℤ)+3)*B ≤ (k:ℤ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_right high (show 0 ≤ (k:ℤ)+3 by omega)]
  apply le_of_mul_le_mul_left _ (show 0 < 4*((k:ℤ)+3) by omega)
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a027697_R1.H3 := by
  intro small large B
  let g (n : ℕ) := if n%2 = 1 ∧ n%3 ≠ 0 then -(-1:ℤ)^s2 n else 0
  unfold H1 at small
  unfold H2 at large
  filter_upwards [small,large,eventually_ge_atTop (4^(8*B+5)),eventually_ge_atTop 4]
    with x a c lo hx
  intro _
  let k := Nat.log 4 x - 2
  have big : 8*B+5 ≤ Nat.log 4 x := Nat.le_log_of_pow_le (by decide) lo
  have eq : Nat.log 4 x = k+2 := by unfold k; omega
  have p := Nat.pow_log_le_self 4 (show x ≠ 0 by omega)
  have q := Nat.lt_pow_succ_log_self (by decide : 1 < 4) x
  rw [eq] at p q a c
  have bound := newman g (fun _ => rfl) k x p q
  simp only [Int.natCast_add,Int.cast_ofNat,add_assoc,show (2:ℤ)+1=3 by decide] at a c
  have gap := transfer k B (by omega) _ _ _ a c bound
  rw [sieve, compare g (fun _ => rfl) x hx] at gap
  have := window (fun p => p.Prime ∧ Even (s2 p)) x B
  omega

end OMA.R_oeis_a027697_R1_H3_R2
