import OMAReductions.R_oeis_a006370_R1_H1_R1

/-! Eighteen halving steps give an exact affine tail for each residue. Of the 2272 lifts
of the parent’s remaining classes, 886 already descend at depth 15, 16 or 18. The two
open families separate the smallest remaining multiplier from the larger multipliers.
Credit: @SaveEnergy; the earlier depth-13 residue split is due to @dogaozden. -/
namespace OMA.R_oeis_a006370_R1_H1_R1_H2_R1
open OMA.S_oeis_a006370

private theorem odd_pair (u r : ℕ) (h : r % 2 ≠ 0) :
    collatzStep (collatzStep (2*u+r)) = 3*u+(3*r+1)/2 := by
  simp only [collatzStep, Nat.even_iff]
  split <;> split <;> omega


/-- A halving step takes one or two ordinary iterations. -/
theorem accelerated_reachable (d n : ℕ) :
    let f := fun x : ℕ => if x % 2 = 0 then x/2 else (3*x+1)/2
    ∃ k, collatzStep^[k] n = f^[d] n := by
  dsimp only
  induction d generalizing n with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    by_cases h : n % 2 = 0
    · simp only [if_pos h]
      obtain ⟨k, hk⟩ := ih (n/2)
      exact ⟨k+1, by simpa [Function.iterate_succ_apply, collatzStep, Nat.even_iff, h] using hk⟩
    · simp only [if_neg h]
      obtain ⟨k, hk⟩ := ih ((3*n+1)/2)
      have hh : collatzStep (collatzStep n) = (3*n+1)/2 := by simpa using odd_pair 0 n h
      exact ⟨k+2, by simpa only [Function.iterate_succ_apply, hh] using hk⟩


/-- Remaining tails whose affine multiplier after 18 halvings is ≤ 3^12. -/
def H1 : Prop :=
  let f := fun x : ℕ => if x % 2 = 0 then x/2 else (3*x+1)/2
  ∀ n : ℕ, n % 32 = 7 → n % 8192 ∉ ([7, 39, 135, 199, 231, 263, 295, 391, 423, 455, 519, 551, 583, 615, 647, 679, 711, 775, 807, 903, 935, 967, 999, 1031, 1063, 1159, 1191, 1223, 1287, 1319, 1415, 1447, 1479, 1543, 1575, 1607, 1671, 1703, 1735, 1799, 1831, 1927, 1991, 2023, 2055, 2087, 2183, 2247, 2311, 2343, 2439, 2471, 2503, 2567, 2599, 2631, 2663, 2695, 2759, 2823, 2855, 2951, 3015, 3047, 3079, 3111, 3143, 3207, 3271, 3335, 3367, 3463, 3495, 3527, 3559, 3591, 3623, 3655, 3687, 3719, 3783, 3847, 3879, 3911, 3975, 4039, 4071, 4103, 4135, 4199, 4231, 4295, 4327, 4359, 4391, 4455, 4487, 4519, 4551, 4615, 4647, 4679, 4711, 4743, 4807, 4871, 4903, 4999, 5031, 5063, 5095, 5127, 5159, 5191, 5255, 5319, 5383, 5415, 5511, 5543, 5575, 5607, 5639, 5671, 5703, 5767, 5799, 5831, 5895, 5927, 5959, 6023, 6087, 6119, 6151, 6183, 6215, 6279, 6343, 6375, 6407, 6439, 6535, 6567, 6599, 6631, 6663, 6695, 6727, 6791, 6855, 6919, 6951, 6983, 7047, 7079, 7111, 7143, 7175, 7207, 7239, 7303, 7367, 7399, 7431, 7463, 7495, 7559, 7591, 7623, 7655, 7687, 7719, 7751, 7815, 7847, 7879, 7911, 7943, 7975, 8007, 8071, 8103, 8135, 8167] : List ℕ) →
    n ≤ f^[15] n → n ≤ f^[16] n → n ≤ f^[18] n →
    f^[18] (262144 + n % 262144) - f^[18] (n % 262144) ≤ 3^12 →
    ∃ k, collatzStep^[k] (f^[18] n) < n

/-- Remaining tails whose affine multiplier after 18 halvings is > 3^12. -/
def H2 : Prop :=
  let f := fun x : ℕ => if x % 2 = 0 then x/2 else (3*x+1)/2
  ∀ n : ℕ, n % 32 = 7 → n % 8192 ∉ ([7, 39, 135, 199, 231, 263, 295, 391, 423, 455, 519, 551, 583, 615, 647, 679, 711, 775, 807, 903, 935, 967, 999, 1031, 1063, 1159, 1191, 1223, 1287, 1319, 1415, 1447, 1479, 1543, 1575, 1607, 1671, 1703, 1735, 1799, 1831, 1927, 1991, 2023, 2055, 2087, 2183, 2247, 2311, 2343, 2439, 2471, 2503, 2567, 2599, 2631, 2663, 2695, 2759, 2823, 2855, 2951, 3015, 3047, 3079, 3111, 3143, 3207, 3271, 3335, 3367, 3463, 3495, 3527, 3559, 3591, 3623, 3655, 3687, 3719, 3783, 3847, 3879, 3911, 3975, 4039, 4071, 4103, 4135, 4199, 4231, 4295, 4327, 4359, 4391, 4455, 4487, 4519, 4551, 4615, 4647, 4679, 4711, 4743, 4807, 4871, 4903, 4999, 5031, 5063, 5095, 5127, 5159, 5191, 5255, 5319, 5383, 5415, 5511, 5543, 5575, 5607, 5639, 5671, 5703, 5767, 5799, 5831, 5895, 5927, 5959, 6023, 6087, 6119, 6151, 6183, 6215, 6279, 6343, 6375, 6407, 6439, 6535, 6567, 6599, 6631, 6663, 6695, 6727, 6791, 6855, 6919, 6951, 6983, 7047, 7079, 7111, 7143, 7175, 7207, 7239, 7303, 7367, 7399, 7431, 7463, 7495, 7559, 7591, 7623, 7655, 7687, 7719, 7751, 7815, 7847, 7879, 7911, 7943, 7975, 8007, 8071, 8103, 8135, 8167] : List ℕ) →
    n ≤ f^[15] n → n ≤ f^[16] n → n ≤ f^[18] n →
    f^[18] (262144 + n % 262144) - f^[18] (n % 262144) > 3^12 →
    ∃ k, collatzStep^[k] (f^[18] n) < n

theorem main : H1 → H2 → OMA.R_oeis_a006370_R1_H1_R1.H2 := by
  intro small large n hn hout
  let f := fun x : ℕ => if x % 2 = 0 then x/2 else (3*x+1)/2
  have early (d : ℕ) (h : f^[d] n < n) : ∃ k, collatzStep^[k] n < n := by
    obtain ⟨k, hk⟩ := accelerated_reachable d n
    exact ⟨k, hk.trans_lt h⟩
  by_cases h15 : n ≤ f^[15] n
  · by_cases h16 : n ≤ f^[16] n
    · by_cases h18 : n ≤ f^[18] n
      · have tail : ∃ j, collatzStep^[j] (f^[18] n) < n := by
          by_cases h : f^[18] (262144+n%262144) - f^[18] (n%262144) ≤ 3^12
          · exact small n hn hout h15 h16 h18 h
          · exact large n hn hout h15 h16 h18 (Nat.lt_of_not_ge h)
        obtain ⟨j, hj⟩ := tail
        obtain ⟨k, hk⟩ := accelerated_reachable 18 n
        exact ⟨j+k, by simpa only [Function.iterate_add_apply, hk] using hj⟩
      · exact early 18 (Nat.lt_of_not_ge h18)
    · exact early 16 (Nat.lt_of_not_ge h16)
  · exact early 15 (Nat.lt_of_not_ge h15)

end OMA.R_oeis_a006370_R1_H1_R1_H2_R1
