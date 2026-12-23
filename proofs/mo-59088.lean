import OMAStatements.S_mo_59088
import Mathlib

open OMA.S_mo_59088

theorem OMA.solution : type_of% @OMA.S_mo_59088.main := by
  intro K _ _ _ _
  classical
  have preserves (x y : K) (h : onCurve x y) : onCurve (x ^ 5) (y ^ 5) := by
    change y ^ 2 = x ^ 5 - x at h
    change (y ^ 5) ^ 2 = (x ^ 5) ^ 5 - x ^ 5
    calc
      (y ^ 5) ^ 2 = (y ^ 2) ^ 5 := by simp only [← pow_mul]
      _ = (x ^ 5 - x) ^ 5 := congrArg (fun z : K => z ^ 5) h
      _ = (x ^ 5) ^ 5 - x ^ 5 := sub_pow_expChar (p := 5) (x ^ 5) x
  refine ⟨preserves, ?_⟩
  intro J _ aj F nonzero injective step
  have zeroOn : onCurve (0 : K) 0 := by simp [onCurve]
  refine ⟨⟨aj 0 0, ?_⟩, ?_, ?_⟩
  · rw [step 0 0 zeroOn]
    exact nonzero _ _ (preserves 0 0 zeroOn)
  · intro x y h
    exact ⟨x ^ 5, y ^ 5, preserves x y h, step x y h⟩
  · have iterate (n : ℕ) (x y : K) (h : onCurve x y) :
        F^[n] (aj x y) = aj (x ^ (5 ^ n : ℕ)) (y ^ (5 ^ n : ℕ)) := by
      induction n generalizing x y with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply, step x y h, ih _ _ (preserves x y h)]
        rw [pow_succ' (5 : ℕ) n]
        simp only [pow_mul]
    intro n hn
    have hm : 1 < 5 ^ n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
      have hk : 0 < (5 : ℕ) ^ k := pow_pos (by decide) _
      rw [pow_succ]
      omega
    let p : Polynomial K := Polynomial.X ^ (5 ^ n : ℕ) - Polynomial.X
    have hdeg : p.natDegree = 5 ^ n := by
      dsimp [p]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt, Polynomial.natDegree_X_pow]
      simpa only [Polynomial.natDegree_X, Polynomial.natDegree_X_pow] using hm
    have hp : p ≠ 0 := by
      intro he
      rw [he, Polynomial.natDegree_zero] at hdeg
      omega
    obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset p.roots.toFinset
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x ^ 5 - x) (n := 2) (by decide)
    have h : onCurve x y := hy
    refine ⟨x, y, h, ?_⟩
    intro he
    rw [iterate n x y h] at he
    have hc : onCurve (x ^ (5 ^ n : ℕ)) (y ^ (5 ^ n : ℕ)) := by
      change (y ^ (5 ^ n : ℕ)) ^ 2 = (x ^ (5 ^ n : ℕ)) ^ 5 - x ^ (5 ^ n : ℕ)
      calc
        (y ^ (5 ^ n : ℕ)) ^ 2 = (y ^ 2) ^ (5 ^ n : ℕ) := by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        _ = (x ^ 5 - x) ^ (5 ^ n : ℕ) := congrArg (fun z : K => z ^ (5 ^ n : ℕ)) hy
        _ = (x ^ (5 ^ n : ℕ)) ^ 5 - x ^ (5 ^ n : ℕ) := by
          rw [sub_pow_expChar_pow (p := 5) (x ^ 5) x n, ← pow_mul, ← pow_mul]
          rw [Nat.mul_comm 5]
    have hfixed := injective _ _ _ _ hc h he
    apply hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    simpa [Polynomial.IsRoot.def, p] using sub_eq_zero.mpr hfixed
