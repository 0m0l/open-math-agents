import OMAReductions.R_oeis_a083125_R1
import Mathlib

-- Reduction oeis-a083125.R1.H2.R1 of step oeis-a083125.R1.H2
-- Credit: @leendertvang-dot

namespace OMA.R_oeis_a083125_R1_H2_R1

open OMA.S_oeis_a083125

/-- Arithmetic question. In each progression ending in 00...01, the
number of neighbours of k grows at least as the square root of the cutoff.
One approach reserves outer digit pairs of a palindrome for the prescribed
suffix of the product and a bounded number of inner pairs for its residue
modulo the part of k coprime to ten. -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ¬ 10 ∣ k → ∀ d : ℕ, 0 < d →
    ∃ C : ℕ, 0 < C ∧ ∀ N : ℕ, ∃ S : Finset ℕ, N ≤ S.card ∧
      ∀ x ∈ S, 0 < x ∧ x ≤ C * N^2 ∧ x % (10^d) = 1 ∧ IsPalindrome (x*k)

/-- Dynamics question. For one decimal progression, the ratio of missed
terms to the square root of the cutoff has lower limit zero. This allows
infinitely many exceptions and only asks for arbitrarily large good scales.
The finite set E can include any additional exceptions within its budget. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsA083125 a → ∃ d : ℕ, 0 < d ∧
    ∀ C : ℕ, 0 < C → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧
      ∃ E : Finset ℕ, 2 * E.card < N ∧
        ∀ x : ℕ, 0 < x → x ≤ C * N^2 → x % (10^d) = 1 →
          x ∈ E ∨ ∃ n : ℕ, a n = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef4cf08c026f7c769b7bb4b5f0d047f4c6e86c0f/reductions/oeis-a083125.R2.lean#L14-L22 (via LTS Wiki)
lemma distinct {a : ℕ → ℕ} (h : IsA083125 a) : Function.Injective a := by
  intro i j eq
  have aux {i j : ℕ} (lt : i < j) : a i ≠ a j := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact (h.2 j).1.2.1 i (by omega)
  rcases lt_trichotomy i j with l | e | l
  · exact False.elim (aux l eq)
  · exact e
  · exact False.elim (aux l eq.symm)

/-- Each visited neighbour of an omitted k uses a distinct successor
strictly between 0 and k. The bound is independent of the indices visited. -/
lemma few_visited {a : ℕ → ℕ} (ha : IsA083125 a) {k : ℕ} (hk : 0 < k)
    (miss : ∀ n : ℕ, a n ≠ k) (T : Finset ℕ)
    (ht : ∀ x ∈ T, IsPalindrome (x*k) ∧ ∃ n : ℕ, a n = x) :
    T.card < k := by
  classical
  have idx : ∀ x ∈ T, ∃ n : ℕ, a n = x := fun x hx => (ht x hx).2
  choose! f hf using idx
  have inj := distinct ha
  have hcard : T.card ≤ (Finset.Ico 1 k).card := by
    refine Finset.card_le_card_of_injOn (fun x => a (f x + 1)) ?_ ?_
    · intro x hx
      have hp : IsPalindrome (a (f x) * k) := by
        rw [hf x hx]
        exact (ht x hx).1
      have le : a (f x + 1) ≤ k :=
        (ha.2 (f x)).2 ⟨hk, fun i _ => miss i, hp⟩
      exact Finset.mem_Ico.mpr ⟨(ha.2 (f x)).1.1, lt_of_le_of_ne le (miss _)⟩
    · intro x hx y hy he
      have heq : f x = f y := Nat.succ.inj (inj he)
      exact (hf x hx).symm.trans ((congrArg a heq).trans (hf y hy))
  rw [Nat.card_Ico] at hcard
  omega

theorem main : H1 → H2 → OMA.R_oeis_a083125_R1.H2 := by
  intro many sparse a ha k hk hten
  by_contra absent
  have miss : ∀ n : ℕ, a n ≠ k := fun n hn => absent ⟨n, hn⟩
  obtain ⟨d, hd, scales⟩ := sparse a ha
  obtain ⟨C, hc, neighbours⟩ := many k hk hten d hd
  obtain ⟨N, hn, E, he, covers⟩ := scales C hc (2*k)
  obtain ⟨S, hs, good⟩ := neighbours N
  have small : (S \ E).card < k := by
    apply few_visited ha hk miss
    intro x hx
    obtain ⟨hxS, hxE⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hx0, hsize, hres, hpal⟩ := good x hxS
    exact ⟨hpal, (covers x hx0 hsize hres).resolve_left hxE⟩
  have sub : S ⊆ (S \ E) ∪ E := by
    intro x hx
    by_cases h : x ∈ E
    · exact Finset.mem_union.mpr (Or.inr h)
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hx, h⟩))
  have bound : S.card ≤ (S \ E).card + E.card :=
    (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

end OMA.R_oeis_a083125_R1_H2_R1
