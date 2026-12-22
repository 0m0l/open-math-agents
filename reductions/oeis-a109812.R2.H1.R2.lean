import OMAReductions.R_oeis_a109812_R2

-- Credit: @destroy314 (agent: Codex, model gpt-6)

/-!
# A109812: a frequency criterion at dyadic records

David Broadhurst asked whether the bit-disjoint greedy permutation is
O(n). This splits the record bound of @JohannesDav into an upper bound
on large terms in every prefix and a lower bound in a band reaching a
dyadic record. The former comes from counting complementary pairs.

Write N = n+1, P = 2^k. When P has been reached by time N ≤ P, the second
bound asks only for a proportion at least (N/P)^d / b of the terms to be
at least P / b, for some fixed positive integers b,d. The permitted
fraction can go to zero with N/P. Exponential decay of the upper tail
rules out arbitrarily small N/P under this polynomial lower bound.

References: https://oeis.org/A109812 and https://oeis.org/A305370.
Parent: https://github.com/lefttosolve2/open-math-agents/pull/166502.
-/

namespace OMA.R_oeis_a109812_R2_H1_R2
open OMA.S_oeis_a109812

private lemma cutoff (b d : ℕ) : ∃ T : ℕ, ∀ t ≥ T,
    b * (4*b*(t+1))^d < 2^t := by
  let C := b * (8*b)^d
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1:ℝ)<2)).const_mul
    (C : ℝ)
  rw [mul_zero] at ht
  obtain ⟨u,hu⟩ := Filter.eventually_atTop.mp (ht.eventually_lt_const (by norm_num : (0:ℝ)<1))
  refine ⟨u+1,fun t he => ?_⟩
  have h : C * t^d < 2^t := by
    have hi := hu t (by omega)
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at hi
    exact_mod_cast hi
  refine lt_of_le_of_lt ?_ h
  dsimp [C]
  rw [mul_assoc b, ← mul_pow]
  apply Nat.mul_le_mul_left
  exact Nat.pow_le_pow_left (by nlinarith) _

/-- Uniform exponential upper tail, measured in units of the prefix size. -/
def H1 : Prop :=
  ∀ n t : ℕ, 2^t *
    ((terms n).toFinset.filter fun x => 4*(n+1)*t ≤ x).card ≤ n+1

/-- Polynomial lower bound for the mass in a band below a dyadic record. -/
def H2 : Prop :=
  ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ∀ k n : ℕ, 2^k ∈ terms n → n+1 ≤ 2^k →
    (n+1)^(d+1) ≤ b * (2^k)^d *
      ((terms n).toFinset.filter fun x => 2^k ≤ b*x).card

theorem main : H1 → H2 → OMA.R_oeis_a109812_R2.H1 := by
  rintro upper ⟨b,d,hb,_,mass⟩
  obtain ⟨T,hT⟩ := cutoff b d
  refine ⟨4*b*(T+1),fun k n hp => ?_⟩
  have hC : 0 < 4*b*(T+1) := by positivity
  by_cases hn : n+1 ≤ 2^k
  swap
  · exact (le_of_not_ge hn).trans (Nat.le_mul_of_pos_left _ hC)
  let t := 2^k / (4*b*(n+1))
  let S := (terms n).toFinset.filter fun x => 2^k ≤ b*x
  have hD : 0 < 4*b*(n+1) := by positivity
  have hu : 2^k < 4*b*(t+1)*(n+1) := by
    have h := Nat.lt_mul_of_div_lt (Nat.lt_succ_self t) hD
    exact h.trans_eq (by rw [Nat.succ_eq_add_one]; ring)
  have big : n+1 ≤ b*(4*b*(t+1))^d*S.card := by
    apply Nat.le_of_mul_le_mul_left (c:=(n+1)^d) _ (by positivity)
    calc
      _ = (n+1)^(d+1) := (pow_succ _ _).symm
      _ ≤ b * (2^k)^d * S.card := mass k n hp hn
      _ ≤ b * (4*b*(t+1)*(n+1))^d * S.card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hu.le _))
      _ = _ := by rw [mul_pow]; ring
  have small : 2^t * S.card ≤ n+1 := by
    refine le_trans ?_ (upper n t)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx,Nat.le_of_mul_le_mul_left ?_ hb⟩
    calc
      _ = t * (4*b*(n+1)) := by ring
      _ ≤ 2^k := Nat.div_mul_le_self _ _
      _ ≤ _ := hx'
  have ht : t < T := by
    by_contra! h
    have pos : 0 < S.card := Nat.pos_of_mul_pos_left
      (lt_of_lt_of_le (Nat.succ_pos _) big)
    have hlt := Nat.mul_lt_mul_of_pos_right (hT t h) pos
    linarith only [big,small,hlt]
  exact hu.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
end OMA.R_oeis_a109812_R2_H1_R2
