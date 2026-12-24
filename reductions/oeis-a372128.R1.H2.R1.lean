import OMAReductions.R_oeis_a372128_R1

/-!
A missing value m can be tested when the first parent equal to a large power
P is processed. If the shifted value P+m was already used, its position in
the history is eventually even: an odd-position occurrence would have had a
parent below P whose bits are contained in m. Each such parent acts only once.
-/
namespace OMA.R_oeis_a372128_R1_H2_R1
open OMA.S_oeis_a372128 OMA.R_oeis_a372128_R1

/-- All sufficiently large shifts that occur in the early window occur on the left. -/
def H1 : Prop := ∀ m : ℕ, ∃ B, ∀ r t i, B < 2^r → a (2*t+2) = 2^r →
    0 < i → i < 2*(2*t+2) → a i = 2^r+m → Even i

/-- It remains to find the missing value only in the case of persistent
left-child obstructions along the entire dyadic family. -/
def H2 : Prop := ∀ m K : ℕ, 0 < m →
    (∀ r : ℕ, m ≠ 2^r) → (∀ r s : ℕ, r < s → m ≠ 2^r+2^s) →
    m ∉ terms K → (∀ u, 0 < u → u < m → u ∈ terms K) →
    (∃ B, ∀ r t, B < 2^r → a (2*t+2) = 2^r →
      ∃ i, 0 < i ∧ i < 2*(2*t+2) ∧ Even i ∧ a i = 2^r+m) →
    ∃ j, m ∈ terms j

/-- A block of unused successors of a binary-aligned parent certifies the
entire lower interval below both the block width and the next left child. -/
theorem aligned_block_coverage {k r W : ℕ}
    (aligned : 2^r ∣ a (k+1)) (width : W < 2^r)
    (fresh : ∀ d, 0 < d → d ≤ W → a (k+1)+d ∉ terms k)
    (leftLarge : W < a (2*k+2)) :
    ∀ d, 0 < d → d ≤ W → d ∈ terms k := by
  intro d hd dW
  by_contra absent
  obtain ⟨q,hq⟩ := aligned
  have hjoin : d ||| a (k+1) = a (k+1)+d := by
    rw [Nat.or_comm, hq, ← Nat.two_pow_add_eq_or_of_lt (by omega : d < 2^r) q]
  have pos := seq_pos (k+1) (by omega)
  have admissible : 0 < d ∧ d ∉ terms k ∧
      (d ||| a (k+1)) ∉ terms k ∧ (d ||| a (k+1)) ≠ d :=
    ⟨hd, absent, by rw [hjoin]; exact fresh d hd dW, by rw [hjoin]; omega⟩
  rw [left_value, parent_eq_value] at leftLarge
  have least := (pick_least (parent_mem k) ((history_valid k).2 _ (parent_mem k))).2
  rw [parent_eq_value] at least
  have := least admissible
  omega

theorem main : H1 → H2 → OMA.R_oeis_a372128_R1.H2 := by
  intro left resolve m K hm notPower notPair missing below
  classical
  by_contra blocked
  have never : ¬ ∃ j, m ∈ terms j :=
    fun occurs => blocked ((gap_iff_fresh_or hm missing below).mp occurs)
  apply never
  apply resolve m K hm notPower notPair missing below
  obtain ⟨B,hB⟩ := left m
  refine ⟨max (max B m) ((terms K).max?.getD 0), fun r t big hp => ?_⟩
  have past : K ≤ 2*t+1 := by
    by_contra! h
    have mem : 2^r ∈ terms K := history_mem.mpr ⟨2*t+1, by omega, hp⟩
    have : 2^r ≤ (terms K).max?.getD 0 := List.le_max?_getD_of_mem mem
    omega
  have join : m ||| a (2*t+1+1) = 2^r+m := by
    rw [hp, Nat.or_two_pow_eq_add_of_lt (by omega : m < 2^r), Nat.add_comm]
  have seen : 2^r+m ∈ terms (2*t+1) := by
    by_contra absent
    exact blocked ⟨2*t+1, past, by rw [join]; omega, by rwa [join]⟩
  obtain ⟨j,hj,eqv⟩ := history_mem.mp seen
  exact ⟨j+1, by omega, by omega, hB r t (j+1) (by omega) hp (by omega) (by omega) eqv, eqv⟩
end OMA.R_oeis_a372128_R1_H2_R1
