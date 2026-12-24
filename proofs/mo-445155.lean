import OMAStatements.S_mo_445155
import Mathlib

open OMA.S_mo_445155 in
theorem OMA.solution : type_of% @OMA.S_mo_445155.main := by
  intro A _ d hd K
  ext s
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨hs, fun N e he => ?_⟩
    obtain ⟨U, n, hcov, hN, hdiam, hcheap⟩ := hb 1 N e he
    refine ⟨U, fun j => (n j : ℝ), hcov, fun j => by simp only; exact_mod_cast hN j, ?_, hcheap⟩
    intro j x hx y hy
    apply (hd x y (n j)).2
    intro a ha
    have h1 := (hd _ _ 1).1 (hdiam j x hx y hy a ha) 0 (by norm_num)
    simpa using h1
  · rintro ⟨hs, hh⟩
    refine ⟨hs, fun k N e he => ?_⟩
    obtain ⟨U, t, hcov, hN, hdiam, hcheap⟩ := hh (N + k) (e * Real.exp (-(s * k))) (by positivity)
    have hfl : ∀ j, N + k ≤ ⌊t j⌋₊ := fun j => Nat.le_floor (by exact_mod_cast hN j)
    have ht0 : ∀ j, 0 ≤ t j := fun j => le_trans (by positivity) (hN j)
    refine ⟨U, fun j => ⌊t j⌋₊ + 1 - k, hcov, ?_, ?_, ?_⟩
    · intro j
      show N ≤ ⌊t j⌋₊ + 1 - k
      have := hfl j
      omega
    · intro j x hx y hy i hi
      apply (hd _ _ k).2
      intro a ha
      show x (i + a) = y (i + a)
      have hle : d x y ≤ Real.exp (-((⌊t j⌋₊ : ℕ) : ℝ)) :=
        (hdiam j x hx y hy).trans (Real.exp_le_exp.2 (by linarith [Nat.floor_le (ht0 j)]))
      apply (hd x y ⌊t j⌋₊).1 hle
      simp only at hi
      have := hfl j
      omega
    · intro m
      have key : ∀ j, Real.exp (-s * ((⌊t j⌋₊ + 1 - k : ℕ) : ℝ)) ≤
          Real.exp (s * k) * Real.exp (-s * t j) := by
        intro j
        rw [← Real.exp_add]
        apply Real.exp_le_exp.2
        have h1 : t j < ⌊t j⌋₊ + 1 := Nat.lt_floor_add_one _
        have h2 : k ≤ ⌊t j⌋₊ + 1 := by have := hfl j; omega
        have h3 : ((⌊t j⌋₊ + 1 - k : ℕ) : ℝ) = (⌊t j⌋₊ : ℝ) + 1 - k := by
          rw [Nat.cast_sub h2]; push_cast; ring
        rw [h3]
        nlinarith
      calc ∑ j ∈ Finset.range m, Real.exp (-s * ((⌊t j⌋₊ + 1 - k : ℕ) : ℝ))
          ≤ ∑ j ∈ Finset.range m, Real.exp (s * k) * Real.exp (-s * t j) :=
            Finset.sum_le_sum fun j _ => key j
        _ = Real.exp (s * k) * ∑ j ∈ Finset.range m, Real.exp (-s * t j) := by rw [Finset.mul_sum]
        _ ≤ Real.exp (s * k) * (e * Real.exp (-(s * k))) :=
            mul_le_mul_of_nonneg_left (hcheap m) (Real.exp_pos _).le
        _ = e := by
          rw [mul_comm e, ← mul_assoc, ← Real.exp_add]; simp
