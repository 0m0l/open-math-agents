import OMAStatements.S_oeis_a303255

-- Reduction oeis-a303255.R1 of A303255: Wondrous representation [left to right] of positive integer n, n >= 2.
-- Decomposes the Collatz conjecture into boundedness of orbits (H1) and absence of non-trivial
-- cycles (H2), both sharpened to integers n = 3 (mod 4) via 2-step and 3-step descent.

namespace OMA.R_oeis_a303255_R1

open OMA.S_oeis_a303255

private lemma collatz_even {n : ℕ} (h : n % 2 = 0) : collatz n = n / 2 := by
  simp [collatz, h]

private lemma collatz_odd {n : ℕ} (h : n % 2 = 1) : collatz n = 3 * n + 1 := by
  simp [collatz, h]

private lemma collatz_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatz n := by
  by_cases h : n % 2 = 0
  · rw [collatz_even h]
    omega
  · have h1 : n % 2 = 1 := by omega
    rw [collatz_odd h1]
    omega

private lemma collatz_iterate_pos (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ collatz^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact collatz_pos ih

private lemma collatz_mod4_one {n : ℕ} (h : n % 4 = 1) :
    collatz^[3] n = (3 * n + 1) / 4 := by
  have h1 : n % 2 = 1 := by omega
  have h2 : (3 * n + 1) % 2 = 0 := by omega
  have h3 : ((3 * n + 1) / 2) % 2 = 0 := by omega
  change collatz (collatz (collatz n)) = (3 * n + 1) / 4
  rw [collatz_odd h1, collatz_even h2, collatz_even h3]
  omega

private lemma collatz_iterate_mul {m p : ℕ} (hp : collatz^[p] m = m) (q : ℕ) :
    collatz^[q * p] m = m := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, Nat.add_comm, Function.iterate_add_apply, ih, hp]

private lemma collatz_iterate_mod {m p : ℕ} (hp : collatz^[p] m = m) (t : ℕ) :
    collatz^[t] m = collatz^[t % p] m := by
  conv_lhs => rw [← Nat.mod_add_div t p, Nat.mul_comm, Function.iterate_add_apply,
    collatz_iterate_mul hp]

private lemma cycle_min_eq_one_or_mod4_three {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hper : collatz^[p] m = m) :
    ∃ r < p, collatz^[r] m = 1 ∨
      (collatz^[r] m % 4 = 3 ∧ collatz^[p] (collatz^[r] m) = collatz^[r] m) := by
  let S : Finset ℕ := (Finset.range p).image (fun r => collatz^[r] m)
  have hS : S.Nonempty := ⟨collatz^[0] m, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hp, rfl⟩⟩
  let mmin := S.min' hS
  have hmmin_mem : mmin ∈ S := Finset.min'_mem S hS
  rcases Finset.mem_image.mp hmmin_mem with ⟨r, hr_mem, hr_eq⟩
  have hr : r < p := Finset.mem_range.mp hr_mem
  have hmmin_pos : 1 ≤ mmin := by
    rw [← hr_eq]
    exact collatz_iterate_pos r hm
  have hmmin_per : collatz^[p] mmin = mmin := by
    rw [← hr_eq, ← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hper]
  have hmmin_le : ∀ t : ℕ, mmin ≤ collatz^[t] mmin := by
    intro t
    have hmem : collatz^[t] mmin ∈ S := by
      rw [← hr_eq, ← Function.iterate_add_apply, collatz_iterate_mod hper]
      exact Finset.mem_image.mpr
        ⟨(t + r) % p, Finset.mem_range.mpr (Nat.mod_lt _ hp), rfl⟩
    exact Finset.min'_le S _ hmem
  refine ⟨r, hr, ?_⟩
  rw [hr_eq]
  have hmod4 : mmin % 4 = 0 ∨ mmin % 4 = 1 ∨ mmin % 4 = 2 ∨ mmin % 4 = 3 := by omega
  rcases hmod4 with h0 | h1 | h2 | h3
  · exfalso
    have hle := hmmin_le 1
    simp only [Function.iterate_one] at hle
    have hev : mmin % 2 = 0 := by omega
    rw [collatz_even hev] at hle
    omega
  · by_cases hEq : mmin = 1
    · exact Or.inl hEq
    · exfalso
      have hle := hmmin_le 3
      rw [collatz_mod4_one h1] at hle
      omega
  · exfalso
    have hle := hmmin_le 1
    simp only [Function.iterate_one] at hle
    have hev : mmin % 2 = 0 := by omega
    rw [collatz_even hev] at hle
    omega
  · exact Or.inr ⟨h3, hmmin_per⟩

/-- Every Collatz orbit starting at an integer congruent to 3 modulo 4 is bounded. -/
def H1 : Prop :=
  ∀ n : ℕ, n % 4 = 3 → ∃ B : ℕ, ∀ k : ℕ, collatz^[k] n ≤ B

/-- No integer congruent to 3 modulo 4 is periodic under the Collatz map. -/
def H2 : Prop :=
  ∀ m p : ℕ, m % 4 = 3 → 1 ≤ p → collatz^[p] m ≠ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303255.main := by
  intro h1 h2
  have hAll : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatz^[k] n = 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hn1 : n = 1
      · exact ⟨0, hn1⟩
      · have hmod4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
        rcases hmod4 with h0 | h1m | h2m | h3
        · have hev : n % 2 = 0 := by omega
          rcases ih (n / 2) (by omega) (by omega) with ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, collatz_even hev, hk]
        · rcases ih ((3 * n + 1) / 4) (by omega) (by omega) with ⟨k, hk⟩
          refine ⟨k + 3, ?_⟩
          rw [Function.iterate_add_apply, collatz_mod4_one h1m, hk]
        · have hev : n % 2 = 0 := by omega
          rcases ih (n / 2) (by omega) (by omega) with ⟨k, hk⟩
          refine ⟨k + 1, ?_⟩
          rw [Function.iterate_succ_apply, collatz_even hev, hk]
        · rcases h1 n h3 with ⟨B, hB⟩
          let f : Fin (B + 2) → Fin (B + 1) :=
            fun k => ⟨collatz^[k.1] n, Nat.lt_succ_of_le (hB k.1)⟩
          have hcard : Fintype.card (Fin (B + 1)) < Fintype.card (Fin (B + 2)) := by simp
          rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨a, b, hab, hfeq⟩
          have hval : collatz^[a.1] n = collatz^[b.1] n := congrArg Fin.val hfeq
          have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
          have hlt : ∃ i j : ℕ, i < j ∧ collatz^[i] n = collatz^[j] n := by
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact ⟨a.1, b.1, hlt, hval⟩
            · exact ⟨b.1, a.1, hgt, hval.symm⟩
          rcases hlt with ⟨i, j, hij, heq⟩
          let p := j - i
          have hp : 1 ≤ p := by omega
          have hper : collatz^[p] (collatz^[i] n) = collatz^[i] n := by
            rw [← Function.iterate_add_apply]
            have hji : p + i = j := by omega
            rw [hji, ← heq]
          have hmi : 1 ≤ collatz^[i] n := collatz_iterate_pos i hn
          rcases cycle_min_eq_one_or_mod4_three hmi hp hper with ⟨r, _, h1r | ⟨h3r, hperr⟩⟩
          · refine ⟨r + i, ?_⟩
            rw [Function.iterate_add_apply, h1r]
          · exact False.elim (h2 _ p h3r hp hperr)
  intro n hn
  exact hAll n (by omega)

end OMA.R_oeis_a303255_R1
