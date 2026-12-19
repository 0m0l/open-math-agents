import OMAStatements.S_mo_74976
import Mathlib

/-!
Off the (null) set of natural numbers, for s in (0, t] the harmonic sum up to the floor of s equals
the sum over n from 1 to the floor of t of 1/n minus the indicator of (s <= n) times 1/n. Integrate
term by term: each term gives t/n - n/n = (t - n)/n, and the integral of log is t log t - t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_74976.main := by
  intro t ht
  have key : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.uIoc 0 t → OMA.S_mo_74976.f s =
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
        ((1 : ℝ) / n - Set.indicator {x : ℝ | x ≤ (n : ℝ)} (fun _ => (1 : ℝ) / n) s))
        - Real.log s := by
    filter_upwards [(Set.countable_range (Nat.cast : ℕ → ℝ)).ae_notMem MeasureTheory.volume]
      with s hs hst
    rw [Set.uIoc_of_le ht] at hst
    have hs0 : 0 ≤ s := hst.1.le
    unfold OMA.S_mo_74976.f
    congr 1
    have h1 : ∀ n ∈ Finset.Icc 1 ⌊t⌋₊,
        ((1 : ℝ) / n - Set.indicator {x : ℝ | x ≤ (n : ℝ)} (fun _ => (1 : ℝ) / n) s)
          = if n ≤ ⌊s⌋₊ then (1 : ℝ) / n else 0 := by
      intro n _
      have hne : s ≠ n := fun h => hs ⟨n, h.symm⟩
      by_cases hn : n ≤ ⌊s⌋₊
      · have h2 : (n : ℝ) ≤ s := (Nat.le_floor_iff hs0).1 hn
        have h3 : ¬ s ≤ n := fun h => hne (le_antisymm h h2)
        rw [if_pos hn, Set.indicator_of_notMem (show s ∉ {x : ℝ | x ≤ (n : ℝ)} from h3), sub_zero]
      · have h2 : s < n := by
          rw [Nat.le_floor_iff hs0, not_le] at hn
          exact hn
        rw [if_neg hn, Set.indicator_of_mem (show s ∈ {x : ℝ | x ≤ (n : ℝ)} from h2.le), sub_self]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_Icc, Finset.mem_filter]
    have : ⌊s⌋₊ ≤ ⌊t⌋₊ := Nat.floor_le_floor hst.2
    omega
  have hind : ∀ n : ℕ, IntervalIntegrable
      (fun s => Set.indicator {x : ℝ | x ≤ (n : ℝ)} (fun _ => (1 : ℝ) / n) s)
      MeasureTheory.volume 0 t := fun n =>
    ⟨(intervalIntegrable_const.1).indicator measurableSet_Iic,
      (intervalIntegrable_const.2).indicator measurableSet_Iic⟩
  have hint : ∀ n ∈ Finset.Icc 1 ⌊t⌋₊, IntervalIntegrable
      (fun s => (1 : ℝ) / n - Set.indicator {x : ℝ | x ≤ (n : ℝ)} (fun _ => (1 : ℝ) / n) s)
      MeasureTheory.volume 0 t := fun n _ => intervalIntegrable_const.sub (hind n)
  have hsum : IntervalIntegrable (fun s => ∑ n ∈ Finset.Icc 1 ⌊t⌋₊,
      ((1 : ℝ) / n - Set.indicator {x : ℝ | x ≤ (n : ℝ)} (fun _ => (1 : ℝ) / n) s))
      MeasureTheory.volume 0 t := by
    have := IntervalIntegrable.sum (Finset.Icc 1 ⌊t⌋₊) hint
    rwa [Finset.sum_fn] at this
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊t⌋₊,
      (∫ s in (0 : ℝ)..t,
        ((1 : ℝ) / n - Set.indicator {x : ℝ | x ≤ (n : ℝ)} (fun _ => (1 : ℝ) / n) s))
        = (t - n) / n := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    have hnt : (n : ℝ) ≤ t := (Nat.le_floor_iff ht).1 (Finset.mem_Icc.1 hn).2
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hind n),
      intervalIntegral.integral_const,
      intervalIntegral.integral_indicator ⟨by linarith, hnt⟩, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul]
    ring
  unfold OMA.S_mo_74976.F
  rw [intervalIntegral.integral_congr_ae key,
    intervalIntegral.integral_sub hsum intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_finsetSum hint, Finset.sum_congr rfl hterm, integral_log]
  ring
