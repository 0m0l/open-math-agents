import OMAReductions.R_OeisA119591_conjecture_R1
import Mathlib

/-
For k = n!·i each prime divisor of 2n^k−1 exceeds n. If the same prime
divides terms at i and i+d then it divides 2^d−1. Thus a block of length
floor(log₂ n) must use distinct obstructing primes. After removing terms
with a divisor up to their cube root, Liouville distinguishes primes
from products of two primes (including squares).
-/
namespace OMA.R_OeisA119591_conjecture_R1_H2_R2

open Finset ArithmeticFunction

/-- After sieving by primes above n and up to the cube root, the number
of slots left by the distinct least factors is unbounded. -/
def H1 : Prop :=
  ∀ n : ℕ, 19 < n →
    let L := Nat.log 2 n
    let V := fun b j : ℕ => 2 * n^(n.factorial * (b*L+j+1)) - 1
    ∀ B : ℕ, ∃ T : ℕ,
      B + (∑ b ∈ range T, (((range L).filter fun j =>
        n < (V b j).minFac ∧ (V b j).minFac ^ 3 ≤ V b j).image
          (fun j => (V b j).minFac)).card) < T*L

/-- A one-sided bound on the signed sum, with no prescribed dependence on n. -/
def H2 : Prop :=
  ∀ n : ℕ, 19 < n →
    let L := Nat.log 2 n
    let V := fun b j : ℕ => 2 * n^(n.factorial * (b*L+j+1)) - 1
    ∃ B : ℕ, ∀ T : ℕ,
      (∑ b ∈ range T, ∑ j ∈ range L with V b j < (V b j).minFac ^ 3,
        liouville (V b j)) ≤ (B : ℤ)

lemma value_large {n : ℕ} (hn : 19 < n) {k : ℕ} (hk : 0 < k) :
    2 ≤ 2*n^k-1 := by
  have := Nat.le_self_pow hk.ne' n
  omega

lemma hit {n p k : ℕ} (hn : 19 < n) (h : p ∣ 2*n^k-1) :
    2*(n : ZMod p)^k = 1 := by
  have hp : 0 < n^k := by positivity
  have e : 1 ≡ 2*n^k [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr h
  simpa using (ZMod.natCast_eq_natCast_iff ..).mpr e.symm

lemma avoid {n i p : ℕ} (hn : 19 < n) (hi : 0 < i)
    (hp : p.Prime) (h : p ∣ 2*n^(n.factorial*i)-1) : n < p := by
  let : Fact p.Prime := ⟨hp⟩
  have e := hit hn h
  by_contra! hle
  by_cases z : (n : ZMod p) = 0
  · rw [z, zero_pow (Nat.mul_pos (Nat.factorial_pos n) hi).ne', mul_zero] at e
    exact zero_ne_one e
  have ht := hp.two_le
  obtain ⟨a,ha⟩ := Nat.dvd_factorial (show 0 < p-1 by omega) (show p-1 ≤ n by omega)
  rw [ha, Nat.mul_assoc, pow_mul, ZMod.pow_card_sub_one_eq_one z, one_pow, mul_one] at e
  exact one_ne_zero (by linear_combination e)

lemma gap {n i j p A : ℕ} (hn : 19 < n) (lt : i < j) (hp : p.Prime)
    (hi : p ∣ 2*n^(A*i)-1) (hj : p ∣ 2*n^(A*j)-1) : p ∣ 2^(j-i)-1 := by
  let : Fact p.Prime := ⟨hp⟩
  let x := (n : ZMod p)^A
  have ei : 2*x^i = 1 := by rw [← pow_mul]; exact hit hn hi
  have ej : 2*x^j = 1 := by rw [← pow_mul]; exact hit hn hj
  have step : x^(j-i) = 1 := by
    calc
      _ = (2*x^i) * x^(j-i) := by rw [ei,one_mul]
      _ = 1 := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le lt.le, ej]
  have cycle : (x^i)^(j-i) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, step, one_pow]
  have e : (2 : ZMod p)^(j-i) = 1 := by
    simpa only [mul_pow, cycle, mul_one, one_pow] using congrArg (· ^ (j-i)) ei
  have pos : 0 < (2:ℕ)^(j-i) := by positivity
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2:ℕ)^(j-i) from pos)).mp
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  simpa using e.symm

lemma prime_sign {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

lemma parity {m : ℕ} (hm : 2 ≤ m) (hr : m < m.minFac ^ 3) (hc : ¬ m.Prime) :
    liouville m = 1 := by
  let q := m / m.minFac
  have pm := Nat.minFac_prime (by omega : m ≠ 1)
  have pq : m.minFac*q = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hq : m.minFac ≤ q := Nat.minFac_le_div (by omega) hc
  have lo : 2 ≤ q := pm.two_le.trans hq
  have qr : m.minFac ≤ q.minFac := Nat.minFac_le_of_dvd
    (Nat.minFac_prime (by omega : q ≠ 1)).two_le
    ((Nat.minFac_dvd q).trans (dvd_of_mul_left_eq _ pq))
  have qp : q.Prime := by
    by_contra hn
    have le : m.minFac^2 ≤ q :=
      (Nat.pow_le_pow_left qr 2).trans (Nat.minFac_sq_le_self (by omega) hn)
    apply hr.not_ge
    calc
      m.minFac^3 = m.minFac * m.minFac^2 := by ring
      _ ≤ m.minFac*q := Nat.mul_le_mul_left _ le
      _ = m := pq
  calc
    _ = liouville (m.minFac*q) := congrArg liouville pq.symm
    _ = 1 := by rw [liouville_apply_mul, prime_sign pm, prime_sign qp]; norm_num

lemma block {n : ℕ} (hn : 19 < n)
    (none : ∀ k : ℕ, 0 < k → ¬ (2*n^k-1).Prime) (b : ℕ) :
    let L := Nat.log 2 n
    let V := fun j : ℕ => 2 * n^(n.factorial * (b*L+j+1)) - 1
    (∑ j ∈ range L with V j < (V j).minFac ^ 3, liouville (V j)) +
      ((((range L).filter fun j =>
        n < (V j).minFac ∧ (V j).minFac ^ 3 ≤ V j).image
          (fun j => (V j).minFac)).card : ℤ) = L := by
  let L := Nat.log 2 n
  let V := fun j : ℕ => 2 * n^(n.factorial * (b*L+j+1)) - 1
  let f := fun j : ℕ => (V j).minFac
  let S := (range L).filter fun j => n < f j ∧ f j ^ 3 ≤ V j
  let R := (range L).filter fun j => V j < f j ^ 3
  change (∑ j ∈ R, liouville (V j)) + ((S.image f).card : ℤ) = L
  have large (j : ℕ) : 2 ≤ V j :=
    value_large hn (Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _))
  have pr (j : ℕ) : (f j).Prime :=
    Nat.minFac_prime (by have := large j; omega)
  have big (j : ℕ) : n < f j :=
    avoid hn (Nat.succ_pos (b*L+j)) (pr j) (Nat.minFac_dvd (V j))
  have diff : ∀ i j, i < j → j < L → f i ≠ f j := by
    intro i j ij jl e
    have d : f i ∣ V j := by rw [e]; exact Nat.minFac_dvd _
    have g := gap (i := b*L+i+1) (j := b*L+j+1) (A := n.factorial)
      hn (by omega) (pr i) (Nat.minFac_dvd (V i)) d
    rw [show b*L+j+1-(b*L+i+1) = j-i by omega] at g
    have lo := Nat.le_self_pow (by omega : j-i ≠ 0) 2
    have up := (Nat.pow_le_pow_right (by decide : 0 < 2) (show j-i ≤ L by omega)).trans
      (Nat.pow_log_le_self 2 (show n ≠ 0 by omega))
    have := Nat.le_of_dvd (by omega) g
    have := big i
    omega
  have inj : Set.InjOn f (↑S) := by
    intro i hi j hj e
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (diff i j h (mem_range.mp (mem_filter.mp hj).1) e)
    · exact h
    · exact False.elim (diff j i h (mem_range.mp (mem_filter.mp hi).1) e.symm)
  have sign : (∑ j ∈ R, liouville (V j)) = (R.card : ℤ) := by
    calc
      _ = ∑ _j ∈ R, (1 : ℤ) := by
        apply sum_congr rfl
        intro j hj
        exact parity (large j) (mem_filter.mp hj).2
          (none _ (Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)))
      _ = _ := by simp
  have es : S = (range L).filter fun j => ¬ V j < f j ^ 3 := by
    ext j
    simp [S,big j]
  have size : R.card + S.card = L := by
    rw [es]
    exact (card_filter_add_card_filter_not (s := range L) (fun j => V j < f j ^ 3)).trans
      (card_range L)
  rw [sign, card_image_of_injOn inj]
  exact_mod_cast size

/-- For the first input, even one cube-root-rough term per base suffices.
Applying this weaker existence statement to powers of the base forces
new unoccupied slots arbitrarily far along the factorial progression. -/
lemma lower_of_rough (rough : ∀ m : ℕ, 19 < m →
    ∃ k : ℕ, 0 < k ∧ 2*m^k-1 < (2*m^k-1).minFac ^ 3) : H1 := by
  intro n hn
  let L := Nat.log 2 n
  let V := fun b j : ℕ => 2 * n^(n.factorial * (b*L+j+1)) - 1
  let F := fun b => (range L).filter fun j =>
    n < (V b j).minFac ∧ (V b j).minFac ^ 3 ≤ V b j
  let A := fun b => ((F b).image (fun j => (V b j).minFac)).card
  have lp : 0 < L := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^1 ≤ n by omega)
  have bound (b : ℕ) : A b ≤ L := by
    exact card_image_le.trans ((card_le_card (filter_subset _ _)).trans (card_range L).le)
  have fresh_block (t : ℕ) : ∃ b, t ≤ b ∧ A b < L := by
    let d := n.factorial * (t*L+1)
    have dp : 0 < d := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
    obtain ⟨k,hk,h⟩ := rough (n^d) (hn.trans_le (Nat.le_self_pow dp.ne' n))
    let i := (t*L+1)*k-1
    let b := i / L
    let j := i % L
    have jl : j < L := Nat.mod_lt _ lp
    have ij : b*L+j = i := Nat.div_add_mod' i L
    have high : t*L+1 ≤ (t*L+1)*k := Nat.le_mul_of_pos_right _ hk
    have eq : V b j = 2*(n^d)^k-1 := by
      unfold V d
      rw [ij, ← pow_mul, Nat.mul_assoc n.factorial]
      rw [show i+1 = (t*L+1)*k by unfold i; omega]
    refine ⟨b, (Nat.le_div_iff_mul_le lp).mpr (by unfold i; omega), ?_⟩
    have absent : j ∉ F b := by
      intro hj
      have fail := (mem_filter.mp hj).2.2
      rw [eq] at fail
      exact h.not_ge fail
    have strict : F b ⊂ range L :=
      ⟨filter_subset _ _,fun sub => absent (sub (mem_range.mpr jl))⟩
    exact lt_of_le_of_lt card_image_le ((card_lt_card strict).trans_eq (card_range L))
  have interval_bound (t b : ℕ) (tb : t ≤ b) :
      (∑ i ∈ range b, A i) ≤ (∑ i ∈ range t, A i) + (b-t)*L := by
    induction b, tb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [sum_range_succ, show b+1-t = b-t+1 by omega, Nat.succ_mul]
      have := bound b
      omega
  suffices many : ∀ c : ℕ, ∃ t : ℕ, c + (∑ i ∈ range t, A i) ≤ t*L by
    change ∀ B : ℕ, ∃ t, B + (∑ i ∈ range t, A i) < t*L
    intro B
    obtain ⟨t,h⟩ := many (B+1)
    refine ⟨t,?_⟩
    change B + (∑ i ∈ range t, A i) < t*L
    omega
  intro c
  induction c with
  | zero => exact ⟨0, by simp⟩
  | succ c ih =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨b,tb,hb⟩ := fresh_block t
    refine ⟨b+1,?_⟩
    rw [sum_range_succ, Nat.succ_mul]
    have h := interval_bound t b tb
    rw [Nat.sub_mul] at h
    have := Nat.mul_le_mul_right L tb
    omega

theorem main : H1 → H2 → OMA.R_OeisA119591_conjecture_R1.H2 := by
  intro sieve bias n hn
  by_contra! none
  let L := Nat.log 2 n
  let V := fun b j : ℕ => 2 * n^(n.factorial * (b*L+j+1)) - 1
  let A := fun b => (((range L).filter fun j =>
      n < (V b j).minFac ∧ (V b j).minFac ^ 3 ≤ V b j).image
        (fun j => (V b j).minFac)).card
  let W := fun b => ∑ j ∈ range L with V b j < (V b j).minFac ^ 3, liouville (V b j)
  obtain ⟨B,hB⟩ := bias n hn
  obtain ⟨T,hT⟩ := sieve n hn B
  have upper : (∑ b ∈ range T, W b) ≤ (B : ℤ) := hB T
  have lower : (B : ℤ) + (∑ b ∈ range T, (A b : ℤ)) < (T : ℤ)*L := by
    change B + (∑ b ∈ range T, A b) < T*L at hT
    exact_mod_cast hT
  have eq : (∑ b ∈ range T, W b) + (∑ b ∈ range T, (A b : ℤ)) = (T : ℤ)*L := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _b ∈ range T, (L : ℤ) := sum_congr rfl (fun b _ => block hn none b)
      _ = _ := by simp
  omega

end OMA.R_OeisA119591_conjecture_R1_H2_R2
