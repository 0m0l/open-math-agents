import OMAReductions.R_oeis_a282349_R1_H2_R1

/-!
# Seven octahedral numbers through 1000000

QYshen-0521 contributed this proof of the finite step of
https://oeis.org/A282349 with OpenAI Codex. It extends the upper bound
from 2000 to one million. The bitset argument adapts the shift-and-union
technique of Churchhouse.linear_prefix in reductions/oeis-a129011.R1.lean.
The seven stages allow zero summands by including index 0.
-/

namespace OctaTable

open OMA.S_oeis_a282349

private def extend (u : ℕ → ℕ) (v : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => extend u v k ||| (v <<< u k)

private lemma predecessor (u : ℕ → ℕ) (v k n : ℕ)
    (h : (extend u v k).testBit n) : ∃ i j, v.testBit j ∧ u i + j = n := by
  induction k with
  | zero => simp [extend] at h
  | succ k ih =>
    rw [extend, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ih h
    · simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨k, n-u k, h.2, by omega⟩

private def table (u : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => extend u (table u b k) b

private lemma interval {v a b n : ℕ} (hl : a ≤ n) (hu : n < b)
    (h : (v % 2^b ||| (2^a-1)) = 2^b-1) : v.testBit n := by
  have he := congrArg (fun z : ℕ => z.testBit n) h
  simpa [Nat.testBit_or, Nat.testBit_mod_two_pow, hu, show ¬n < a by omega] using he

private lemma decode (b k n : ℕ) (h : (table octahedral b k).testBit n) :
    ∃ v : Fin k → ℕ, n = ∑ i, octahedral (v i) := by
  induction k generalizing n with
  | zero =>
    change (1:ℕ).testBit n = true at h
    rw [show (1:ℕ)=2^0 by decide, Nat.testBit_two_pow] at h
    simp at h
    exact ⟨fun _ => 0, by simp [← h]⟩
  | succ k ih =>
    obtain ⟨i, j, hj, he⟩ := predecessor octahedral _ b n h
    obtain ⟨v, hv⟩ := ih j hj
    refine ⟨Fin.cons i v, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← hv, he]

theorem through_million (n : ℕ) (hu : n ≤ 1000000) :
    ∃ v : Fin 7 → ℕ, n = ∑ i, octahedral (v i) := by
  apply decode 115 7 n
  exact interval (a:=0) (b:=1000001) (by omega) (by omega) (by decide +kernel)

end OctaTable

theorem OMA.solution : OMA.R_oeis_a282349_R1_H2_R1.H1 := by
  intro n _ hu
  exact OctaTable.through_million n (by omega)
