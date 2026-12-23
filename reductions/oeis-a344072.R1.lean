import OMAStatements.S_oeis_a344072

-- uses note #1011303
namespace OMA.R_oeis_a344072_R1

open OMA.S_oeis_a344072

-- Every positive even class number occurs for an odd fundamental discriminant.
def H1 : Prop := ∀ n : ℕ, 1 ≤ n →
  ∃ k : ℕ, Squarefree k ∧ k % 4 = 3 ∧ h k = 2 * n

-- Transfer an odd witness to an even one with the same class number and bounded size.
def H2 : Prop := ∃ C : ℕ, ∀ k : ℕ, Squarefree k → k % 4 = 3 →
  0 < h k → Even (h k) →
  ∃ j : ℕ, Squarefree j ∧ (j % 4 = 1 ∨ j % 4 = 2) ∧ h j = h k ∧ j ≤ C * k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a344072.main := by
  rintro oddReal ⟨C, transfer⟩
  have bounds (n : ℕ) (hn : 1 ≤ n) :
      0 < a n ∧ a n < (4 * C + 1) * b (2 * n) := by
    obtain ⟨k, hk⟩ := oddReal n hn
    have least : Squarefree (b (2 * n)) ∧ b (2 * n) % 4 = 3 ∧ h (b (2 * n)) = 2 * n :=
      Nat.sInf_mem (s := {x : ℕ | Squarefree x ∧ x % 4 = 3 ∧ h x = 2 * n}) ⟨k, hk⟩
    obtain ⟨hs, hm, hh⟩ := least
    obtain ⟨j, js, jm, jh, jb⟩ := transfer _ hs hm (by omega) (by rw [hh]; exact even_two_mul n)
    let S : Set ℕ := {x | ∃ t : ℕ, x = 4 * t ∧ Squarefree t ∧
      (t % 4 = 1 ∨ t % 4 = 2) ∧ h t = 2 * n}
    have mem : 4 * j ∈ S := ⟨j, rfl, js, jm, jh.trans hh⟩
    have le : a n ≤ 4 * j := Nat.sInf_le mem
    obtain ⟨t, ht, _, tm, _⟩ := Nat.sInf_mem (s := S) ⟨_, mem⟩
    change a n = 4 * t at ht
    constructor
    · omega
    · calc
        a n ≤ 4 * (C * b (2 * n)) := le.trans (Nat.mul_le_mul_left 4 jb)
        _ < (4 * C + 1) * b (2 * n) := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
  refine ⟨fun n hn => (bounds n hn).1, ((4 * C + 1 : ℕ) : ℝ), by positivity, ?_⟩
  intro n hn
  exact_mod_cast (bounds n hn).2

end OMA.R_oeis_a344072_R1
