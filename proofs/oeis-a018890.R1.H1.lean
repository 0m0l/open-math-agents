import OMAReductions.R_oeis_a018890_R1

/-!
# Seven positive cubes from 8043 through 1000000

QYshen-0521 contributed this proof of the finite step of
https://oeis.org/A018890 with OpenAI Codex. It extends the upper bound
from 20000 to one million. The bitset argument adapts the shift-and-union
technique of Churchhouse.linear_prefix in reductions/oeis-a129011.R1.lean.
Each of the seven stages adds a cube from 0³ to 100³. Dropping zero
summands leaves at most seven positive cubes.
-/

namespace CubeTable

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

private lemma decode (b k n : ℕ) (h : (table (· ^ 3) b k).testBit n) :
    ∃ l : List ℕ, l.length ≤ k ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  induction k generalizing n with
  | zero =>
    change (1:ℕ).testBit n = true at h
    rw [show (1:ℕ)=2^0 by decide, Nat.testBit_two_pow] at h
    simp at h
    exact ⟨[], by simp, by simp, by simp [h]⟩
  | succ k ih =>
    obtain ⟨i, j, hj, he⟩ := predecessor (· ^ 3) _ b n h
    obtain ⟨l, hk, hl, hv⟩ := ih j hj
    by_cases hi : i = 0
    · exact ⟨l, by omega, hl, hv.trans (by simpa [hi] using he)⟩
    refine ⟨i::l, by simp [hk], ?_, by simpa [hv] using he⟩
    intro z hz
    rcases List.mem_cons.mp hz with e | e
    · omega
    · exact hl _ e

theorem through_million (n : ℕ) (hl : 8042 < n) (hu : n ≤ 1000000) :
    ∃ l : List ℕ, l.length ≤ 7 ∧ (∀ x ∈ l, 1 ≤ x) ∧ (l.map (· ^ 3)).sum = n := by
  apply decode 101 7 n
  exact interval (a:=8043) (b:=1000001) (by omega) (by omega) (by decide +kernel)

end CubeTable

theorem OMA.solution : OMA.R_oeis_a018890_R1.H1 := by
  intro n hl hu
  exact CubeTable.through_million n hl (by omega)
