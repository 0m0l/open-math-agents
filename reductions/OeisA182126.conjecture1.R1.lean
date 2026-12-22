import FormalConjectures.OEIS.«182126»

/-!
For three successive primes P,Q,R the residue P*Q modulo R is also the residue of
(R-P)*(R-Q).  This is the gap identity used in the sibling A182126 conjecture 2.
The second gap h determines the entire two-gap pattern contributing to a fixed
positive value v: the total span must be v/h, with h a divisor of v.
-/

namespace OMA.R_OeisA182126_conjecture1_R1

open OeisA182126
open Finset

/-- Beyond the exceptional initial segment the two-gap product does not wrap modulo the prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 61 < n →
    (prime (n+2) - prime n) * (prime (n+2) - prime (n+1)) < prime (n+2)

/-- An exact prime-gap histogram comparison. For each candidate v, sum the frequencies
of pairs with second gap h and total span v/h, over the divisors h of v.
Keep the original 61-term prefix so ties are handled exactly. -/
def H2 : Prop :=
  ∀ x : ℕ, 10^9 < x →
    let hist := fun v : ℕ => countA 61 v +
      ∑ h ∈ v.divisors, ((Ioc 61 x).filter fun n =>
        prime (n+2) - prime (n+1) = h ∧ prime (n+2) - prime n = v / h).card
    ∀ v : ℕ, ¬ 120 ∣ v → ∃ k : ℕ, hist v < hist (120*k)

lemma prime_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) : prime a < prime b := by
  unfold prime
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

lemma late_value (h₁ : H1) {n : ℕ} (hn : 61 < n) :
    a n = (prime (n+2) - prime n) * (prime (n+2) - prime (n+1)) := by
  have hp := (prime_lt (a := n) (b := n+2) (by omega) (by omega)).le
  have hq := (prime_lt (a := n+1) (b := n+2) (by omega) (by omega)).le
  have hid : prime n * prime (n+1) +
      prime (n+2) * ((prime (n+2) - prime n) + (prime (n+2) - prime (n+1))) =
      (prime (n+2) - prime n) * (prime (n+2) - prime (n+1)) + prime (n+2) * prime (n+2) := by
    zify [hp, hq]
    ring
  have hm := congrArg (fun t => t % prime (n+2)) hid
  simp only [Nat.add_mul_mod_self_left] at hm
  simpa [a, show n ≠ 0 by omega, Nat.mod_eq_of_lt (h₁ n hn)] using hm

/-- Partition a finite product histogram by the second factor. -/
lemma divisor_histogram (s : Finset ℕ) (g h : ℕ → ℕ) (v : ℕ)
    (hp : ∀ n ∈ s, 0 < g n ∧ 0 < h n) :
    (s.filter fun n => g n * h n = v).card =
      ∑ d ∈ v.divisors, (s.filter fun n => h n = d ∧ g n = v / d).card := by
  classical
  let t := s.filter fun n => g n * h n = v
  have hd : ∀ n ∈ t, h n ∈ v.divisors := by
    intro n hn
    obtain ⟨hn', he⟩ := mem_filter.mp hn
    apply Nat.mem_divisors.mpr
    rw [← he]
    exact ⟨dvd_mul_left _ _, (Nat.mul_pos (hp n hn').1 (hp n hn').2).ne'⟩
  have hfilter : t.filter (fun n => h n ∈ v.divisors) = t := filter_true_of_mem hd
  change t.card = _
  rw [← hfilter, ← sum_card_fiberwise_eq_card_filter]
  apply sum_congr rfl
  intro d hd'
  apply congrArg Finset.card
  ext n
  simp only [t, mem_filter]
  constructor
  · rintro ⟨⟨hs, hv⟩, rfl⟩
    exact ⟨hs, rfl, by rw [← hv, Nat.mul_div_cancel _ (hp n hs).2]⟩
  · rintro ⟨hs, he, hg⟩
    refine ⟨⟨hs, ?_⟩, he⟩
    rw [he, hg, Nat.div_mul_cancel (Nat.mem_divisors.mp hd').1]

lemma count_by_gaps (h₁ : H1) {x : ℕ} (hx : 61 ≤ x) (v : ℕ) :
    countA x v = countA 61 v +
      ∑ h ∈ v.divisors, ((Ioc 61 x).filter fun n =>
        prime (n+2) - prime (n+1) = h ∧ prime (n+2) - prime n = v / h).card := by
  classical
  let initial := (range (61+1)).filter fun n => 1 ≤ n ∧ a n = v
  let late := (Ioc 61 x).filter fun n => a n = v
  have hpart : (range (x+1)).filter (fun n => 1 ≤ n ∧ a n = v) = initial ∪ late := by
    ext n
    simp only [initial, late, mem_filter, mem_range, mem_union, mem_Ioc]
    omega
  have hd : Disjoint initial late := by
    rw [disjoint_left]
    intro n hn hn'
    have hlt := mem_range.mp (mem_filter.mp hn).1
    have hgt := (mem_Ioc.mp (mem_filter.mp hn').1).1
    omega
  have hl : late = (Ioc 61 x).filter fun n =>
      (prime (n+2) - prime n) * (prime (n+2) - prime (n+1)) = v := by
    apply filter_congr
    intro n hn
    rw [late_value h₁ (mem_Ioc.mp hn).1]
  unfold countA
  rw [hpart, card_union_of_disjoint hd, hl]
  apply congrArg (initial.card + ·)
  apply divisor_histogram
  intro n hn
  have h := (mem_Ioc.mp hn).1
  exact ⟨Nat.sub_pos_of_lt (prime_lt (by omega) (by omega)),
         Nat.sub_pos_of_lt (prime_lt (by omega) (by omega))⟩

theorem main : H1 → H2 → type_of% @OeisA182126.conjecture1 := by
  intro h₁ h₂ x hx v hv
  by_contra hb
  obtain ⟨k, hk⟩ := h₂ x hx v hb
  have hx' : 61 ≤ x := by omega
  have hm := hv (120*k)
  rw [count_by_gaps h₁ hx' (120*k), count_by_gaps h₁ hx' v] at hm
  exact (not_lt_of_ge hm) hk

end OMA.R_OeisA182126_conjecture1_R1
