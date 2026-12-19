import OMAStatements.S_mo_504693

/- Reduction credit: @bigdegenenergy. -/

namespace OMA.R_mo_504693_R2

open OMA.S_mo_504693 (IsCototient)

/-- The three even integers in this interval are noncototients. -/
def H1 : Prop :=
  ∀ m : ℕ, 532 ≤ m → m ≤ 536 → Even m → ¬ IsCototient m

/-- The complementary case: runs of length at least four, indexed by their offsets. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ x : ℕ, ∀ i : ℕ, i < k → ¬ IsCototient (2 * (x + i + 1))

private theorem totient_double_le (a : ℕ) : Nat.totient (2 * a) ≤ a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hz : a = 0
    · simp [hz]
    rcases Nat.even_or_odd a with he | ho
    · obtain ⟨b, hb⟩ := he
      have hab : a = 2 * b := by omega
      rw [Nat.totient_two_mul_of_even ⟨b, hb⟩, hab]
      have hbound := ih b (by omega)
      omega
    · rw [Nat.totient_two_mul_of_odd ho]
      exact Nat.totient_le a

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem finite_check :
    ∀ j : Fin 271,
      let n := 532 + 2 * j.val
      n - Nat.totient n ≠ 532 ∧ n - Nat.totient n ≠ 534 ∧ n - Nat.totient n ≠ 536 := by
  decide

/-- An even cototient in the indicated interval would have an even preimage between
532 and 1072. A finite check excludes every such preimage. -/
theorem h1_verified : H1 := by
  intro m hlo hhi hm hc
  obtain ⟨n, _, hn⟩ := hc
  have htot := Nat.totient_le n
  have hnlarge : 2 < n := by omega
  obtain ⟨a, ha⟩ := Nat.totient_even hnlarge
  obtain ⟨b, hb⟩ := hm
  have hdouble : n = 2 * (a + b) := by omega
  have hbound := totient_double_le (a + b)
  have hab : a + b ≤ 536 := by
    rw [← hdouble] at hbound
    omega
  let j : Fin 271 := ⟨a + b - 266, by omega⟩
  have hj : 532 + 2 * j.val = n := by
    change 532 + 2 * (a + b - 266) = n
    omega
  have h := finite_check j
  dsimp only at h
  rw [hj, hn] at h
  obtain ⟨_, _, _⟩ := h
  omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_504693.main := by
  intro hshort hlong k
  by_cases hk : k ≤ 3
  · refine ⟨265, ?_⟩
    intro m hlo hhi he
    exact hshort m (by omega) (by omega) he
  · obtain ⟨x, hx⟩ := hlong k (by omega)
    refine ⟨x, ?_⟩
    intro m hlo hhi he
    obtain ⟨a, ha⟩ := he
    let i := a - (x + 1)
    have hi : i < k := by dsimp [i]; omega
    have hm : m = 2 * (x + i + 1) := by dsimp [i]; omega
    rw [hm]
    exact hx i hi

end OMA.R_mo_504693_R2
