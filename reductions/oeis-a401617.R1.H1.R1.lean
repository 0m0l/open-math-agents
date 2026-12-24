import OMAReductions.R_oeis_a401617_R1
import Mathlib

/-
  Threshold split for H1 of oeis-a401617.R1 at N = 1000.
  For N ≤ 1000, n = 1177 has no run of 3 equal digits in any base b ≥ 2 (for b ≥ 35, b^2 > 1177 so length < 3; bases 2..34 checked directly).
  The leftover is the same statement for N > 1000.
-/

namespace OMA.R_oeis_a401617_R1_H1_R1

open OMA.S_oeis_a401617

private def hasTriple : List ℕ → Bool
  | a :: b :: c :: rest => (a == b && b == c) || hasTriple (b :: c :: rest)
  | _ => false

private lemma hasTriple_of_infix {d : ℕ} {l : List ℕ} (h : (List.replicate 3 d).IsInfix l) :
    hasTriple l = true := by
  obtain ⟨s, t, rfl⟩ := h
  induction s with
  | nil => simp [hasTriple, List.replicate]
  | cons x xs ih =>
    have hlen : 3 ≤ (xs ++ List.replicate 3 d ++ t).length := by simp; omega
    match hxs : xs ++ List.replicate 3 d ++ t with
    | [] => rw [hxs] at hlen; simp at hlen
    | [y] => rw [hxs] at hlen; simp at hlen
    | y :: z :: zs =>
      have hcons : (x :: xs) ++ List.replicate 3 d ++ t = x :: y :: z :: zs := by
        rw [List.cons_append, List.cons_append, hxs]
      rw [hcons, hasTriple, Bool.or_eq_true]
      right
      rw [← hxs]
      exact ih

private lemma no_run3_1177 : ¬ HasRun 1177 3 := by
  rintro ⟨b, d, hb, hinf⟩
  by_cases hbl : b ≤ 34
  · have ht : hasTriple (Nat.digits b 1177) = true := hasTriple_of_infix hinf
    have hf : ∀ k ∈ Finset.Icc 2 34, hasTriple (Nat.digits k 1177) = false := by decide
    have := hf b (Finset.mem_Icc.mpr ⟨hb, hbl⟩)
    rw [this] at ht
    exact Bool.false_ne_true ht
  · have h35 : 35 ≤ b := by omega
    have hlt : 1177 < b ^ 2 := by nlinarith
    have hlen : (Nat.digits b 1177).length ≤ 2 := by
      rw [Nat.digits_len b 1177 (by omega) (by omega)]
      have hlog : Nat.log b 1177 < 2 := Nat.log_lt_of_lt_pow (by omega) hlt
      omega
    have hlen3 : 3 ≤ (Nat.digits b 1177).length := by
      simpa using hinf.length_le
    omega

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 1000 → ∃ n > N, ¬ HasRun n 3

def H2 : Prop :=
  ∀ N : ℕ, 1000 < N → ∃ n > N, ¬ HasRun n 3

theorem H1_holds : H1 := by
  intro N hN
  exact ⟨1177, by omega, no_run3_1177⟩

theorem main : H1 → H2 → OMA.R_oeis_a401617_R1.H1 := by
  intro h1 h2 N
  rcases Nat.lt_or_ge 1000 N with h | h
  · exact h2 N h
  · exact h1 N h

end OMA.R_oeis_a401617_R1_H1_R1
