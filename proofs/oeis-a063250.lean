import OMAStatements.S_oeis_a063250
import Mathlib.Tactic

-- Shortening of marcusbuffett's original proof (PR #57344); first-solve credit retained.
-- Replacement credit: @AmfixXx.
/-!
# A063250: the coefficient formula of the generating function

At m = floor(n / 2^j), the consecutive cutoffs isolate the single possible power m+1. Counting that term directly avoids intermediate logarithms.
-/

namespace A063250Proof
open OMA.S_oeis_a063250
open Classical

def M (n : ℕ) : Prop := ∃ t, n + 1 = 2 ^ t

lemma mersenne_iff (n : ℕ) : OMA.S_oeis_a063250.mersenne n ↔ M n := by
  unfold OMA.S_oeis_a063250.mersenne M
  constructor
  · intro h; exact ⟨_, h⟩
  · rintro ⟨t, ht⟩
    rw [ht, Nat.log2_two_pow]

lemma M_half (n : ℕ) (h : M n) : M (n / 2) := by
  obtain ⟨t, ht⟩ := h
  rcases t with _ | t
  · exact ⟨0, by simp at ht; omega⟩
  · refine ⟨t, ?_⟩
    rw [pow_succ] at ht
    omega

lemma a_eq (n : ℕ) : a n = if M n then 0 else 1 + a (n / 2) := by
  rw [a]
  simp only [mersenne_iff]
  split_ifs <;> rfl

lemma a_zero_of_M (n : ℕ) (h : M n) : a n = 0 := by
  rw [a_eq, if_pos h]

lemma sumRange_eq (f : ℕ → ℤ) (B : ℕ) : sumRange f B = ∑ j ∈ Finset.range B, f j := by
  induction B with
  | zero => rfl
  | succ B ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [sumRange, List.range_succ]

lemma countHit (N m : ℕ) (hm : m + 1 ≤ N) :
    ∑ k ∈ Finset.range N, (if 2^(k+1) = m+1 then (1:ℤ) else 0) =
      if 1 ≤ m ∧ M m then 1 else 0 := by
  by_cases h : 1 ≤ m ∧ M m
  · obtain ⟨hm0,t,ht⟩ := h
    cases t with
    | zero => simp at ht; omega
    | succ k =>
      have hk : k ∈ Finset.range N := Finset.mem_range.mpr
        ((Nat.lt_two_pow_self (n := k+1)).trans_le (ht ▸ hm) |> (Nat.lt_succ_self k).trans)
      rw [if_pos ⟨hm0,k+1,ht⟩, Finset.sum_eq_single_of_mem k hk]
      · simp [ht.symm]
      · intro j _ hj
        have hn : (2:ℕ)^(j+1) ≠ m+1 := by
          intro e
          have hpow := Nat.pow_right_injective (by decide : 2 ≤ 2) (e.trans ht)
          exact hj (by omega)
        simp [hn]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    apply if_neg
    intro he
    have := Nat.one_le_two_pow (n := k)
    rw [pow_succ] at he
    exact h ⟨by omega,k+1,by simpa [pow_succ] using he.symm⟩

noncomputable def g (m : ℕ) : ℤ := if 1 ≤ m ∧ ¬ M m then 1 else 0

lemma term_eq (n j : ℕ) :
    coeffGeom n (2 ^ j) -
      sumRange (fun k => coeffGeom n (2 ^ j * (2 ^ (k + 1) - 1)) -
        coeffGeom n (2 ^ j * 2 ^ (k + 1))) (n + 1) = g (n / 2 ^ j) := by
  have hp : 0 < 2 ^ j := by positivity
  set m := n / 2 ^ j with hm
  have hmn : m ≤ n := Nat.div_le_self _ _
  have key (c : ℕ) : 2 ^ j * c ≤ n ↔ c ≤ m := by
    rw [hm, Nat.le_div_iff_mul_le hp, mul_comm]
  have e0 : 2 ^ j ≤ n ↔ 1 ≤ m := by simpa using key 1
  have se (k : ℕ) : 2^j*(2^(k+1)-1) ≤ n ↔ 2^(k+1) ≤ m+1 := by
    rw [key]
    have := Nat.one_le_two_pow (n := k+1)
    omega
  simp only [coeffGeom, e0, se, key, sumRange_eq]
  have one (k : ℕ) :
      (if 2^(k+1) ≤ m+1 then (1:ℤ) else 0) -
        (if 2^(k+1) ≤ m then 1 else 0) =
        (if 2^(k+1) = m+1 then 1 else 0) := by split_ifs <;> omega
  simp only [one, countHit (n+1) m (by omega), g]
  by_cases hp0 : 1 ≤ m <;> by_cases hp1 : M m <;> simp [hp0,hp1]

lemma a_sum : ∀ (B n : ℕ), n < 2 ^ B → (a n : ℤ) = ∑ j ∈ Finset.range B, g (n / 2 ^ j) := by
  intro B
  induction B with
  | zero =>
    intro n hn
    have : n = 0 := by simp at hn; omega
    subst this
    rw [a_zero_of_M 0 ⟨0, by simp⟩]; simp
  | succ B ih =>
    intro n hn
    rw [Finset.sum_range_succ']
    have hs : ∀ j ∈ Finset.range B, g (n / 2 ^ (j + 1)) = g (n / 2 / 2 ^ j) := by
      intro j _
      rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    rw [Finset.sum_congr rfl hs, ← ih (n / 2) (by rw [pow_succ] at hn; omega), pow_zero,
      Nat.div_one, a_eq]
    by_cases hM : M n
    · rw [if_pos hM, a_zero_of_M _ (M_half n hM)]
      simp [g, hM]
    · have h1 : 1 ≤ n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · exact absurd ⟨0, by rw [h]; rfl⟩ hM
        · exact h
      rw [if_neg hM]
      simp [g, hM, h1]
      ring

theorem result : type_of% @OMA.S_oeis_a063250.main := by
  intro n
  rw [a_sum (n + 1) n (by
    have h1 : n < 2 ^ n := Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    omega), sumRange_eq]
  apply Finset.sum_congr rfl
  intro j _
  rw [term_eq]

end A063250Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a063250.main := A063250Proof.result

