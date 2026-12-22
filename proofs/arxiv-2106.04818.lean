import OMAStatements.S_arxiv_2106_04818
import Mathlib
open OMA.S_arxiv_2106_04818
private lemma conjM {F : Type} [Field F] {A B C : Matrix (Fin 2) (Fin 2) F} (hd : C.det ≠ 0) (h : C*A=B*C) : ∃ g : Matrix.GeneralLinearGroup (Fin 2) F, (g : Matrix (Fin 2) (Fin 2) F)*A*((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F)=B := by
  let g := Matrix.GeneralLinearGroup.mkOfDetNeZero C hd
  refine ⟨g, ?_⟩
  rw [show (g : Matrix (Fin 2) (Fin 2) F) = C by rfl]
  rw [h, mul_assoc]
  rw [show C * ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 from Units.mul_inv g, mul_one]
private lemma xp {F : Type} [Field F] (a : F) (k : ℕ) : xm a ^ k = xm (a^k) := by
  induction k with
  | zero => simp [xm, Matrix.one_fin_two]
  | succ k ih => rw [pow_succ, ih, pow_succ]; simp [xm]
theorem OMA.solution : type_of% @OMA.S_arxiv_2106_04818.main := by
  classical
  intro F _ _ n ζ hq hd hn hz
  cases n with
  | zero => simp at hn; omega
  | succ n =>
    have hnot : ζ^(2^n) ≠ 1 := by
      intro h
      have hh := orderOf_dvd_iff_pow_eq_one.mpr h
      rw [hz,pow_succ] at hh
      have hp : 0 < 2^n := by positivity
      have := Nat.le_of_dvd hp hh
      omega
    have hm : ζ^(2^n) = -1 := by
      apply (sq_eq_one_iff.mp (by rw [← pow_mul, ← pow_succ, ← hz, pow_orderOf_eq_one])).resolve_left hnot
    let A := xm ζ * (zm : Matrix (Fin 2) (Fin 2) F)
    have hs : A^2 = Matrix.scalar (Fin 2) ζ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A,xm,zm,pow_two,Matrix.scalar_apply]
    have ha : A^(2^(n+1)) = -1 := by
      rw [pow_succ, Nat.mul_comm, pow_mul, hs, ← map_pow, hm, map_neg, map_one]
    have ht : (-1:F) ≠ 1 := by intro e; apply hnot; exact hm.trans e
    refine ⟨?_, ?_, orderOf_eq_prime_pow (x := A) ?_ ?_, ?_, ?_⟩
    · intro g; ext i j; fin_cases i <;> fin_cases j <;> simp [xm,ym,Matrix.mul_apply,Fin.sum_univ_two,mul_comm]
    · simp only [Nat.add_sub_cancel, xp, hm]
      apply conjM (F := F) (C := !![1,-1;1,1])
      · simpa [Matrix.det_fin_two, ← two_mul] using (show (2:F) ≠ 0 from by intro e; apply ht; linear_combination -e)
      · simp [xm,zm]
    · rw [ha]; intro h; apply ht; simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
    · rw [pow_succ, pow_mul, ha]; simp
    · change A^(_+1) = -A; rw [pow_succ,ha]; simp
    · apply conjM (F := F) (C := !![-1,0;0,1])
      · simp [Matrix.det_fin_two]
      · simp [xm,zm]
