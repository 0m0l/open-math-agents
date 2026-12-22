import OMAStatements.S_mo_513787

-- Credit: @bigdegenenergy
namespace OMA.R_mo_513787_R2

open OMA.S_mo_513787 (S s)

-- If an offset is not a multiple of four, none of the possible first
-- coordinates leaves a perfect square as the remainder.
unseal Nat.sqrt.iter in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem gap_check :
    ∀ (t : Fin 17) (x : Fin 55), t.val % 4 ≠ 0 →
      x.val ^ 2 + (Nat.sqrt (2989 + t.val - x.val ^ 2)) ^ 2 ≠ 2989 + t.val := by
  decide

private theorem gap {t : ℕ} (ht : t < 17) (hm : t % 4 ≠ 0) :
    2989 + t ∉ S := by
  rintro ⟨a, b, hab⟩
  have hab' : ((2989 + t : ℕ) : ℤ) = (a.natAbs : ℤ)^2 + (b.natAbs : ℤ)^2 := by
    simpa only [Int.natAbs_pow_two] using hab
  have he : 2989 + t = a.natAbs ^ 2 + b.natAbs ^ 2 := by exact_mod_cast hab'
  have ha : a.natAbs < 55 := by
    by_contra! h
    have hsq : 55 ^ 2 ≤ a.natAbs ^ 2 := Nat.pow_le_pow_left h 2
    omega
  have hd : 2989 + t - a.natAbs ^ 2 = b.natAbs ^ 2 := by omega
  have hn := gap_check ⟨t, ht⟩ ⟨a.natAbs, ha⟩ hm
  change a.natAbs ^ 2 + (Nat.sqrt (2989 + t - a.natAbs ^ 2)) ^ 2 ≠ 2989 + t at hn
  rw [hd, Nat.sqrt_eq'] at hn
  exact hn he.symm

private theorem block_mem (i : ℕ) (hi : i < 5) : 2989 + i * 4 ∈ S := by
  interval_cases i
  · exact ⟨35, 42, by norm_num⟩
  · exact ⟨17, 52, by norm_num⟩
  · exact ⟨9, 54, by norm_num⟩
  · exact ⟨20, 51, by norm_num⟩
  · exact ⟨14, 53, by norm_num⟩

private theorem start_mem (j : ℕ) (hj : j < 8) : 1 + j * 12 ∈ S := by
  interval_cases j
  · exact ⟨0, 1, by norm_num⟩
  · exact ⟨2, 3, by norm_num⟩
  · exact ⟨0, 5, by norm_num⟩
  · exact ⟨1, 6, by norm_num⟩
  · exact ⟨0, 7, by norm_num⟩
  · exact ⟨5, 6, by norm_num⟩
  · exact ⟨3, 8, by norm_num⟩
  · exact ⟨2, 9, by norm_num⟩

/-- The concrete witnesses for all lengths up to five in (a) and eight in (b). -/
def H1 : Prop :=
    (∃ n : ℕ, ∀ i < 5, s (n + i) = 2989 + i * 4) ∧
    (∀ j : ℕ, j < 8 → 1 + j * 12 ∈ S)

/-- The remaining lengths for consecutive terms of the enumeration. -/
def H2 : Prop :=
    ∀ l : ℕ, 6 ≤ l → ∃ n d : ℕ, ∀ i < l, s (n + i) = s n + i * d

/-- The remaining lengths for progressions starting at one. -/
def H3 : Prop :=
    ∀ l : ℕ, 9 ≤ l → ∃ k : ℕ, 1 ≤ k ∧ ∀ j < l, 1 + j * k ∈ S

lemma bounded_cases : H1 := by
  classical
  let C := Nat.count (· ∈ S)
  have step (i : ℕ) (hi : i < 4) : C (2989 + (i + 1) * 4) = C (2989 + i * 4) + 1 := by
    let a := 2989 + i * 4
    have ha : a ∈ S := block_mem i (by omega)
    have hg (r : ℕ) (hr : 0 < r) (hr' : r < 4) : a + r ∉ S := by
      have hgap := gap (t := i * 4 + r) (by omega) (by omega)
      simpa only [a, Nat.add_assoc] using hgap
    have h1 : C (a + 1) = C a + 1 := by
      simp [C, Nat.count_succ, ha]
    have noStep (r : ℕ) (hr : 0 < r) (hr' : r < 4) : C (a + r + 1) = C (a + r) := by
      simp [C, Nat.count_succ, hg r hr hr']
    have h2 := noStep 1 (by decide) (by decide)
    have h3 := noStep 2 (by decide) (by decide)
    have h4 := noStep 3 (by decide) (by decide)
    rw [show 2989 + (i + 1) * 4 = a + 3 + 1 by dsimp [a]; omega, h4]
    change C (a + 2 + 1) = C a + 1
    rw [h3]
    change C (a + 1 + 1) = C a + 1
    rw [h2, h1]
  have hc (i : ℕ) (hi : i < 5) : C (2989 + i * 4) = C 2989 + i := by
    induction i with
    | zero => simp
    | succ i ih => rw [step i (by omega), ih (by omega), Nat.add_assoc]
  refine ⟨⟨C 2989, ?_⟩, start_mem⟩
  intro i hi
  have hn : s (C (2989 + i * 4)) = 2989 + i * 4 := Nat.nth_count (block_mem i hi)
  rwa [hc i hi] at hn

/-- Truncate the concrete witnesses at the small lengths and use the respective
remainder hypothesis at the larger lengths. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_513787.main := by
  intro h₁ h₂ h₃
  obtain ⟨⟨n, hn⟩, hk⟩ := h₁
  constructor
  · intro l
    by_cases hl : l ≤ 5
    · refine ⟨n, 4, fun i hi => ?_⟩
      have hfirst : s n = 2989 := by simpa using hn 0 (by decide)
      rw [hfirst, hn i (by omega)]
    · exact h₂ l (by omega)
  · intro l
    by_cases hl : l ≤ 8
    · exact ⟨12, by decide, fun j hj => hk j (by omega)⟩
    · exact h₃ l (by omega)

end OMA.R_mo_513787_R2
