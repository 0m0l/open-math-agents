import OMAReductions.R_OeisA105210_conjecture_R1
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Nth

open OeisA105210 OMA.R_OeisA105210_conjecture_R1

theorem OMA.solution : OMA.R_OeisA105210_conjecture_R1.H1 := by
  intro M
  let p (i : ℕ) := Nat.nth Nat.Prime (M + i + 1)
  have hp (i : ℕ) : (p i).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hp_large (i : ℕ) : M + i + 1 ≤ p i :=
    Nat.le_nth (fun hf => False.elim (Nat.infinite_setOfPred_prime hf))
  have hp_inj : Function.Injective p := by
    intro i j h
    have hij := Nat.nth_injective Nat.infinite_setOfPred_prime h
    omega
  -- Moduli are squares so the prime divisor of each positive seed is proper.
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset
    (fun i => p i ^ 2 - (i + 1)) (fun i => p i ^ 2) (Finset.range M)
    (fun i _ => pow_ne_zero _ (hp i).ne_zero)
    (fun i _ j _ hij => Nat.coprime_pow_primes 2 2 (hp i) (hp j)
      (fun h => hij (hp_inj h)))
  let seed (i : ℕ) := x + (i + 1)
  have hSquare (i : ℕ) : p i < p i ^ 2 := by
    rw [pow_two]
    exact lt_mul_of_one_lt_right (hp i).pos (hp i).one_lt
  have hJump (i : ℕ) (hi : i < M) : x + M < nextTermFn (seed i) := by
    have hOffset : i + 1 ≤ p i ^ 2 := by
      have := hp_large i
      have := hSquare i
      omega
    have hCong := (hx i (Finset.mem_range.mpr hi)).add_right (i + 1)
    rw [Nat.sub_add_cancel hOffset] at hCong
    have hDvd : p i ^ 2 ∣ seed i :=
      Nat.modEq_zero_iff_dvd.mp
        (hCong.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
    have hPos : 0 < seed i := by simp [seed]
    have hProper := (hSquare i).trans_le (Nat.le_of_dvd hPos hDvd)
    have hMem := (hp i).mem_primeFactors
      ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hDvd) hPos.ne'
    have hSum : p i ≤ sumRelevantPrimeFactors (seed i) := by
      unfold sumRelevantPrimeFactors
      simpa only [if_pos hProper] using
        (Finset.single_le_sum (f := fun q => if q < seed i then q else 0)
          (fun _ _ => Nat.zero_le _) hMem)
    have := hp_large i
    unfold nextTermFn seed at *
    omega
  have hOnly (i : ℕ) (hi : i < M) {m : ℕ} (hm : m ≤ x + M)
      (hm' : m ∈ sequenceSet (seed i)) : m = seed i := by
    obtain ⟨t, rfl⟩ := (mem_sequenceSet_iff (seed i) m).mp hm'
    cases t with
    | zero => rfl
    | succ t =>
      rw [Function.iterate_succ_apply] at hm
      exact (not_le_of_gt (hJump i hi)
        ((le_iterate_nextTermFn _ t).trans hm)).elim
  refine ⟨x + M, (Finset.range M).image seed, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have := Finset.mem_range.mp hi
    dsimp [seed]
    omega
  · rw [Finset.card_image_of_injective _ (by
          intro i j h
          dsimp [seed] at h
          omega), Finset.card_range]
  · intro j hj k hk hjk m hm hBoth
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hk
    exact hjk ((hOnly i (Finset.mem_range.mp hi) hm hBoth.1).symm.trans
      (hOnly l (Finset.mem_range.mp hl) hm hBoth.2))
