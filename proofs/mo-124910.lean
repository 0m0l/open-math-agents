import OMAStatements.S_mo_124910

open OMA.S_mo_124910

namespace OMA.S_mo_124910_sol

private theorem eq_of_pairing_eq {n : ℕ}
    {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ}
    (hP : isBilinearNondegen P)
    (u v : Fin n → ℚ) (h : ∀ w, P u w = P v w) : u = v := by
  have hdiff : ∀ w, P (fun i => u i + (-1 : ℚ) * v i) w = 0 := by
    intro w
    rw [hP.1, hP.2.2.1, h w]
    ring
  have hzero := hP.2.2.2.2.1 (fun i => u i + (-1 : ℚ) * v i) hdiff
  funext i
  have hi : u i + (-1 : ℚ) * v i = 0 := congrFun hzero i
  have hcalc : u i = (u i + (-1 : ℚ) * v i) + v i := by ring
  rw [hi] at hcalc
  rw [hcalc]
  ring

private theorem pairing_zero_right {n : ℕ}
    {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ}
    (hP : isBilinearNondegen P) (x : Fin n → ℚ) :
    P x (fun _ => 0) = 0 := by
  simpa using hP.2.2.2.1 0 x (fun _ => 0)

private theorem pairing_zero_left {n : ℕ}
    {P : (Fin n → ℚ) → (Fin n → ℚ) → ℚ}
    (hP : isBilinearNondegen P) (y : Fin n → ℚ) :
    P (fun _ => 0) y = 0 := by
  simpa using hP.2.2.1 0 (fun _ => 0) y

private theorem finProdQ_mul : ∀ (d : ℕ) (u v : Fin d → ℚ),
    finProdQ d (fun i => u i * v i) = finProdQ d u * finProdQ d v
  | 0, _, _ => by simp [finProdQ]
  | d + 1, u, v => by
    simp only [finProdQ, finProdQ_mul d]
    ring

private theorem finProdQ_pow : ∀ (d : ℕ) (u : Fin d → ℚ) (m : ℕ),
    finProdQ d (fun i => (u i) ^ m) = (finProdQ d u) ^ m
  | 0, _, _ => by simp [finProdQ]
  | d + 1, u, m => by
    simp only [finProdQ, finProdQ_pow d]
    rw [mul_pow]

private theorem finProdQ_one : ∀ d : ℕ, finProdQ d (fun _ => 1) = 1
  | 0 => rfl
  | d + 1 => by simp [finProdQ, finProdQ_one d]

private theorem finProdQ_const : ∀ (d : ℕ) (c : ℚ),
    finProdQ d (fun _ => c) = c ^ d
  | 0, _ => by simp [finProdQ]
  | d + 1, c => by
    simp only [finProdQ, finProdQ_const d]
    rw [pow_succ, mul_comm]

private theorem finProdQ_pow_nat : ∀ (d : ℕ) (q : ℚ) (v : Fin d → ℕ),
    finProdQ d (fun i => q ^ (v i)) = q ^ (finSumN d v)
  | 0, _, _ => by simp [finProdQ, finSumN]
  | d + 1, q, v => by
    simp only [finProdQ, finSumN, finProdQ_pow_nat d]
    rw [pow_add]

private theorem finSumZ_const : ∀ (d : ℕ) (k : ℤ),
    finSumZ d (fun _ => k) = (d : ℤ) * k
  | 0, _ => by simp [finSumZ]
  | d + 1, k => by
    simp only [finSumZ, finSumZ_const d]
    rw [Nat.cast_succ]
    ring

private theorem finSumZ_tate : ∀ (d l : ℕ) (xs : Fin d → ℕ → ℤ),
    (∀ i, isTateSystem l (xs i)) →
    isTateSystem l (fun n => finSumZ d (fun i => xs i n))
  | 0, _, _, _ => fun _ => by simp [finSumZ]
  | d + 1, l, xs, h => fun n => by
    dsimp only [finSumZ]
    have hrest := finSumZ_tate d l (fun i => xs i.succ) (fun i => h i.succ) n
    have heq : xs 0 (n + 1) + finSumZ d (fun i => xs i.succ (n + 1)) -
        (xs 0 n + finSumZ d (fun i => xs i.succ n)) =
        (xs 0 (n + 1) - xs 0 n) +
        (finSumZ d (fun i => xs i.succ (n + 1)) -
          finSumZ d (fun i => xs i.succ n)) := by ring
    rw [heq]
    exact Int.dvd_add (h 0 n) hrest

end OMA.S_mo_124910_sol

theorem OMA.solution : type_of% @OMA.S_mo_124910.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b PX PY fPull gPull fPush hPush deg hPX hPY hf
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hh x
      apply OMA.S_mo_124910_sol.eq_of_pairing_eq hPY
      intro y
      rw [hf x y, hh x y]
    · intro _
      refine ⟨fun u v => ?_, fun c u => ?_⟩
      · apply OMA.S_mo_124910_sol.eq_of_pairing_eq hPY
        intro y
        rw [hf, hPX.1, ← hf u y, ← hf v y, hPY.1]
      · apply OMA.S_mo_124910_sol.eq_of_pairing_eq hPY
        intro y
        rw [hf, hPX.2.2.1, ← hf u y, hPY.2.2.1]
    · intro hdeg u
      apply OMA.S_mo_124910_sol.eq_of_pairing_eq hPY
      intro v
      rw [hf, hdeg u v, hPY.2.2.1]
    · intro hg x
      apply OMA.S_mo_124910_sol.eq_of_pairing_eq hPY
      intro y
      rw [hf, hg y, OMA.S_mo_124910_sol.pairing_zero_right hPX,
        OMA.S_mo_124910_sol.pairing_zero_left hPY]
  · intro M
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u v
      simp only [weilPairing, mat2Apply, mat2Det]
      ring
    · intro u v
      simp only [weilPairing, mat2Apply, mat2Dual]
      ring
    · intro N hN
      have h11 : N.1.1 = M.2.2 := by
        simpa [weilPairing, mat2Apply] using hN (1, 0) (0, 1)
      have h12 : N.1.2 = -M.1.2 := by
        simpa [weilPairing, mat2Apply] using hN (0, 1) (0, 1)
      have h21 : -N.2.1 = M.2.1 := by
        simpa [weilPairing, mat2Apply] using hN (1, 0) (1, 0)
      have h22 : -N.2.2 = -M.1.1 := by
        simpa only [weilPairing, mat2Apply, mul_one, mul_zero, one_mul, zero_mul,
          add_zero, zero_add, sub_zero, zero_sub] using hN (0, 1) (1, 0)
      refine Prod.ext (Prod.ext h11 h12) (Prod.ext ?_ ?_)
      · simpa [mat2Dual] using congrArg (fun z : ℚ => -z) h21
      · simpa [mat2Dual] using congrArg (fun z : ℚ => -z) h22
    · intro u
      simp only [mat2Apply, mat2Dual, mat2Det]
      exact Prod.ext (by ring) (by ring)
    · intro u
      simp only [mat2Apply, mat2Dual, mat2Det]
      exact Prod.ext (by ring) (by ring)
  · intro d
    refine ⟨OMA.S_mo_124910_sol.finProdQ_mul d,
      OMA.S_mo_124910_sol.finProdQ_pow d, ?_,
      OMA.S_mo_124910_sol.finProdQ_const d,
      OMA.S_mo_124910_sol.finProdQ_pow_nat d,
      OMA.S_mo_124910_sol.finSumZ_const d⟩
    intro u m hm
    rw [← OMA.S_mo_124910_sol.finProdQ_pow]
    simp only [hm, OMA.S_mo_124910_sol.finProdQ_one]
  · intro l d xs
    refine ⟨OMA.S_mo_124910_sol.finSumZ_tate d l xs, ?_⟩
    intro y hy
    refine ⟨fun n => ?_, fun n => OMA.S_mo_124910_sol.finSumZ_const d (y n)⟩
    have heq : (d : ℤ) * y (n + 1) - (d : ℤ) * y n =
        (d : ℤ) * (y (n + 1) - y n) := by ring
    rw [heq]
    exact dvd_mul_of_dvd_right (hy n) (d : ℤ)
