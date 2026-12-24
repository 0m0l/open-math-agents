import OMAReductions.R_oeis_a113917_R1_H2_R1
import Mathlib

/-!
# First zero and descent at the first split
Credit: @Zihanbubu
Source: https://oeis.org/A113917

Break each path at the squares which contain a zero. No uniform
bound on the waiting times, or on the number of splits, is assumed.
-/

namespace OMA.R_oeis_a113917_R1_H2_R1_H3_R1
open OMA.S_oeis_a113917
open Relation

/-- Pure iterated squaring from a reachable seed eventually exposes a zero. -/
def H1 : Prop :=
  ∀ b : ℕ, 9 ≤ b → (∀ k : ℕ, b ≠ 2^k) →
    ∀ s : ℕ, 2 ≤ s → ReflTransGen (ZeroSplit b) 2 s →
      ∃ k : ℕ, 0 ∈ Nat.digits b (s^(2^(k+1)))

/-- At the first zero, each retained block is below the starting
value of the stretch, for sufficiently large reachable seeds. -/
def H2 : Prop :=
  ∀ b : ℕ, 9 ≤ b → (∀ k : ℕ, b ≠ 2^k) →
    ∃ C : ℕ, ∀ s : ℕ, C < s → ReflTransGen (ZeroSplit b) 2 s →
      ∀ n : ℕ, (∀ k < n, 0 ∉ Nat.digits b (s^(2^(k+1)))) →
        0 ∈ Nat.digits b (s^(2^(n+1))) →
        ∀ y : ℕ, ZeroSplit b (s^(2^n)) y → y < s

lemma block_bound {b x y : ℕ} (hb : 9 ≤ b) (h : ZeroSplit b x y) : y ≤ x^2 := by
  obtain ⟨l,d,r,hd,_,_,_,_,rfl⟩ := h
  have e := Nat.ofDigits_digits b (x^2)
  rw [hd, List.append_assoc, Nat.ofDigits_append, Nat.ofDigits_append] at e
  have hp : 0 < b := by omega
  have hh := Nat.le_mul_of_pos_left
    (Nat.ofDigits b d + b^d.length * Nat.ofDigits b r) (pow_pos hp l.length)
  omega

lemma intact {b x y : ℕ} (h : ZeroSplit b x y) (hz : 0 ∉ Nat.digits b (x^2)) :
    y = x^2 := by
  obtain ⟨l,d,r,hd,_,_,hl,hr,rfl⟩ := h
  rw [hd] at hz
  simp only [List.mem_append, not_or] at hz
  have el := hl.resolve_right (fun q => hz.1.1 (List.mem_of_getLast? q))
  have er := hr.resolve_right (fun q => hz.2 (List.mem_of_head? q))
  have e := Nat.ofDigits_digits b (x^2)
  simpa [hd, el, er] using e

lemma finite_stretches (b : ℕ)
    (hit : ∀ s : ℕ, 2 ≤ s → ReflTransGen (ZeroSplit b) 2 s →
      ∃ k : ℕ, 0 ∈ Nat.digits b (s^(2^(k+1)))) (M : ℕ) :
    ∃ B : ℕ, ∀ s ≤ M, ReflTransGen (ZeroSplit b) 2 s →
      ∀ n : ℕ, (∀ k < n, 0 ∉ Nat.digits b (s^(2^(k+1)))) → s^(2^n) ≤ B := by
  have one (s : ℕ) : ∃ u : ℕ, ReflTransGen (ZeroSplit b) 2 s →
      ∀ n : ℕ, (∀ k < n, 0 ∉ Nat.digits b (s^(2^(k+1)))) → s^(2^n) ≤ u := by
    by_cases h : 2 ≤ s ∧ ReflTransGen (ZeroSplit b) 2 s
    · obtain ⟨k,hk⟩ := hit s h.1 h.2
      refine ⟨s^(2^k), fun _ n hn => ?_⟩
      have hnk : n ≤ k := le_of_not_gt (fun hl => hn k hl hk)
      exact Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hnk)
    · refine ⟨1, fun hr n _ => ?_⟩
      have hs : s ≤ 1 := by by_contra! hl; exact h ⟨hl,hr⟩
      simpa using Nat.pow_le_pow_left hs (2^n)
  choose u hu using one
  exact ⟨(Finset.range (M+1)).sup u, fun s hs hr n hn =>
    (hu s hr n hn).trans (Finset.le_sup (f := u) (Finset.mem_range.mpr (by omega)))⟩

theorem main : H1 → H2 → OMA.R_oeis_a113917_R1_H2_R1.H3 := by
  intro h₁ h₂ b hb hpow
  obtain ⟨C,drop⟩ := h₂ b hb hpow
  obtain ⟨B,hB⟩ := finite_stretches b (h₁ b hb hpow) C
  let M := B^2 + 2
  have chunk (x : ℕ) (hx : ReflTransGen (ZeroSplit b) 2 x) :
      ∃ s ≤ M, ReflTransGen (ZeroSplit b) 2 s ∧
        ∃ n : ℕ, (∀ k < n, 0 ∉ Nat.digits b (s^(2^(k+1)))) ∧ x = s^(2^n) := by
    induction hx with
    | refl => exact ⟨2,by simp [M],.refl,0,by simp,by simp⟩
    | @tail x y hx hy ih =>
      obtain ⟨s,hs,hr,n,hn,rfl⟩ := ih
      have e : s^(2^(n+1)) = (s^(2^n))^2 := by rw [pow_succ 2 n, pow_mul]
      by_cases hz : 0 ∈ Nat.digits b (s^(2^(n+1)))
      · have hnext : y ≤ M := by
          by_cases hc : C < s
          · exact (drop s hc hr n hn hz y hy).le.trans hs
          · exact (block_bound hb hy).trans
              ((Nat.pow_le_pow_left (hB s (le_of_not_gt hc) hr n hn) 2).trans
                (Nat.le_add_right _ 2))
        exact ⟨y,hnext,hx.tail hy,0,by simp,by simp⟩
      · refine ⟨s,hs,hr,n+1,?_,?_⟩
        · intro k hk
          rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|h
          · exact hz
          · exact hn _ h
        · rw [e]
          exact intact hy (by rwa [e] at hz)
  obtain ⟨D,hD⟩ := finite_stretches b (h₁ b hb hpow) M
  have bd : BddAbove {x | ReflTransGen (ZeroSplit b) 2 x} := by
    refine ⟨D, ?_⟩
    intro x hx
    obtain ⟨s,hs,hr,n,hn,rfl⟩ := chunk x hx
    exact hD s hs hr n hn
  exact bd.exists_isGreatest_of_nonempty ⟨2, .refl⟩

end OMA.R_oeis_a113917_R1_H2_R1_H3_R1
