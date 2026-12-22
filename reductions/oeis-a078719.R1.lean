import OMAStatements.S_oeis_a078719

-- Reduction oeis-a078719.R1 of A078719: fixed points of the odd-step count of the Collatz map.
-- Credit: @bepolabs
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- main proves that 1, 3 and 41 are fixed points: their trajectories reach 1 after 0, 7 and 109
-- steps and contain 1, 3 and 41 odd terms (kernel computation).
-- H1, H2: no other odd / even n >= 1 is a fixed point (the open "only these" part).

namespace OMA.R_oeis_a078719_R1

open OMA.S_oeis_a078719

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → a n = n → n = 1 ∨ n = 3 ∨ n = 41

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → a n ≠ n

lemma a_of (n j : ℕ) (hj : collatz^[j] n = 1) (hmin : ∀ i < j, collatz^[i] n ≠ 1) :
    a n = (((Finset.range (j + 1)).filter (fun i => collatz^[i] n % 2 = 1)).card : ℤ) := by
  unfold a
  rw [if_pos ⟨j, hj⟩]
  have hs : sInf {j : ℕ | collatz^[j] n = 1} = j := by
    apply le_antisymm (Nat.sInf_le (show j ∈ {j : ℕ | collatz^[j] n = 1} from hj))
    apply le_csInf ⟨j, hj⟩
    intro i hi
    by_contra hlt
    exact hmin i (by omega) hi
  rw [hs]

set_option maxRecDepth 100000 in
lemma a41 : a 41 = 41 := by
  rw [a_of 41 109 (by decide +kernel) (by decide +kernel)]
  norm_cast

lemma a3 : a 3 = 3 := by
  rw [a_of 3 7 (by decide +kernel) (by decide +kernel)]
  norm_cast

lemma a1 : a 1 = 1 := by
  rw [a_of 1 0 (by decide +kernel) (by decide +kernel)]
  norm_cast

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a078719.main := by
  intro h1 h2 n hn
  constructor
  · intro ha
    rcases Nat.even_or_odd n with he | ho
    · exact absurd ha (h2 n hn he)
    · exact h1 n hn ho ha
  · rintro (rfl | rfl | rfl)
    · exact a1
    · exact a3
    · exact a41

end OMA.R_oeis_a078719_R1
