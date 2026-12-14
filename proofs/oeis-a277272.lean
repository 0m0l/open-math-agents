import OMAStatements.S_oeis_a277272

/-!
David James Sycamore's conjecture for OEIS A277272. Jon E. Schoenfield
recorded the prime inversion and the successor of 37 in the OEIS entry
on November 5, 2016. The first project disproof is #50360, with subsequent
versions #144759 and #208403. Here one induction verifies both failures
directly from the greedy definition.
https://oeis.org/A277272
-/

namespace PrimeSumTrace
open OMA.S_oeis_a277272

def term (i : ℕ) : ℕ :=
  (#[2, 4, 8, 3, 9, 14, 20, 24, 26, 5, 6, 21, 15, 16, 18, 25,
     30, 32, 33, 7, 10, 12, 38, 27, 35, 36, 39, 42, 44, 46, 51, 49,
     50, 55, 57, 11, 28, 40, 45, 48, 54, 62, 60, 64, 65, 66, 69, 13,
     22, 56, 63, 74, 68, 70, 72, 77, 78, 81, 84, 85, 87, 91, 86, 92,
     95, 93, 17, 52, 88, 99, 145, 98, 100, 94, 115, 102, 106, 105, 110, 111,
     112, 114, 116, 119, 120, 121, 123, 128, 122, 124, 125, 126, 130, 129, 23, 76,
     134, 132, 133, 75, 80, 90, 96, 108, 169, 135, 138, 140, 141, 143, 144, 154,
     146, 150, 152, 156, 155, 158, 160, 161, 159, 162, 168, 170, 164, 166, 147, 174,
     175, 188, 180, 171, 192, 185, 177, 31, 58, 345, 356, 186, 182, 183, 187, 178,
     190, 189, 196, 194, 195, 201, 200, 203, 204, 205, 136, 153, 226, 206, 208, 209,
     212, 19, 34, 104, 117, 165, 176, 198, 217, 213, 37, 218] : Array ℕ)[i]?.getD 0

def history : ℕ → List ℕ
  | 0 => [2]
  | i + 1 => term (i + 1) :: history i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem leastTerms : ∀ i < 171,
    Good (term i) (history i) (term (i+1)) ∧
    ∀ j < term (i+1), ¬ Good (term i) (history i) j := by
  unfold Good
  decide +kernel

set_option maxRecDepth 4096 in
theorem state (i : ℕ) (hi : i ≤ 171) : st i = (term i, history i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨good, least⟩ := leastTerms i (by omega)
    have ex : ∃ k, Good (term i) (history i) k := ⟨_, good⟩
    classical
    have found : Nat.find ex = term (i+1) := (Nat.find_eq_iff ex).2 ⟨good, least⟩
    rw [st, ih (by omega)]
    simp only [step, dif_pos ex, found, history]

set_option maxRecDepth 4096 in
theorem witnesses : a 95 = 23 ∧ a 162 = 19 ∧ a 171 = 37 ∧ a 172 = 218 := by
  unfold a
  rw [state _ (by decide), state _ (by decide), state _ (by decide), state _ (by decide)]
  decide

end PrimeSumTrace

open OMA.S_oeis_a277272 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277272.main) := by
  rintro ⟨_, _, succPrime⟩
  obtain ⟨_, _, hp, hn⟩ := PrimeSumTrace.witnesses
  have prev : ∀ q < 37, q.Prime → q ≤ 31 := by decide
  have next := succPrime 171 31 (by decide) (hp ▸ by decide) (hp ▸ by decide)
    (by decide) (hp ▸ by decide) (fun q hq hlt => prev q (hp ▸ hlt) hq)
  rw [show 171 + 1 = 172 by decide, hn, hp] at next
  norm_num at next
