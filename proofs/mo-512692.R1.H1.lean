import OMAReductions.R_mo_512692_R1

open OMA.S_mo_512692

private def halfForm {K : Type*} [Field K] (h : BinaryForm K 3) : BinaryForm K 3 :=
  fun i => (2 : K)⁻¹ * h i

private def completed {K : Type*} [Field K] (M : Model K) : BinaryForm K 6 :=
  let r := halfForm M.h
  fun i => M.f i + (![r 0^2, 2*r 0*r 1, r 1^2+2*r 0*r 2,
    2*r 0*r 3+2*r 1*r 2, r 2^2+2*r 1*r 3, 2*r 2*r 3, r 3^2] : Fin 7 → K) i

private theorem eval_completed {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (M : Model K) (x z : L) :
    evalForm ι (completed M) x z = evalForm ι M.f x z + (evalForm ι (halfForm M.h) x z)^2 := by
  simp [evalForm, completed, Fin.sum_univ_succ, map_ofNat]
  ring

private theorem derivX_completed {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (M : Model K) (x z : L) :
    derivativeX ι (completed M) x z = derivativeX ι M.f x z +
      2 * evalForm ι (halfForm M.h) x z * derivativeX ι (halfForm M.h) x z := by
  simp [derivativeX, evalForm, completed, Fin.sum_univ_succ, map_ofNat]
  ring

private theorem derivZ_completed {K L : Type*} [Field K] [Field L] (ι : K →+* L)
    (M : Model K) (x z : L) :
    derivativeZ ι (completed M) x z = derivativeZ ι M.f x z +
      2 * evalForm ι (halfForm M.h) x z * derivativeZ ι (halfForm M.h) x z := by
  simp [derivativeZ, evalForm, completed, Fin.sum_univ_succ, map_ofNat]
  ring

theorem OMA.solution : OMA.R_mo_512692_R1.H1 := by
  intro p hp hp2 M hM
  let K := ZMod p
  let L := AlgebraicClosure K
  let ι := algebraMap K L
  have ht : (2 : K) ≠ 0 := by
    intro hz
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff K p 2).mp hz
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    exact hp2 (by have := hp.out.two_le; omega)
  have mapTwo : ι (2 : K) = (2 : L) := map_ofNat ι 2
  have ht' : (2 : L) ≠ 0 := mapTwo ▸ (map_ne_zero ι).mpr ht
  have scale : ι ((2 : K)⁻¹) = (2 : L)⁻¹ := by rw [map_inv₀, mapTwo]
  let r := halfForm M.h
  have hEval (x z : L) : 2 * evalForm ι r x z = evalForm ι M.h x z := by
    unfold r evalForm halfForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, scale]
    calc
      _ = (2 * (2 : L)⁻¹) * (ι (M.h j) * x ^ j.val * z ^ (3-j.val)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ht', one_mul]
  have hX (x z : L) : 2 * derivativeX ι r x z = derivativeX ι M.h x z := by
    unfold r derivativeX halfForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, scale]
    calc
      _ = (2 * (2 : L)⁻¹) * ((j.val : L) * ι (M.h j) * x ^ (j.val-1) * z ^ (3-j.val)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ht', one_mul]
  have hZ (x z : L) : 2 * derivativeZ ι r x z = derivativeZ ι M.h x z := by
    unfold r derivativeZ halfForm
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul, scale]
    calc
      _ = (2 * (2 : L)⁻¹) * (((3-j.val : ℕ) : L) * ι (M.h j) * x ^ j.val * z ^ (3-j.val-1)) := by ring
      _ = _ := by rw [mul_inv_cancel₀ ht', one_mul]
  have hz (x z : L) : evalForm ι (0 : BinaryForm K 3) x z = 0 := by simp [evalForm]
  have hxz (x z : L) : derivativeX ι (0 : BinaryForm K 3) x z = 0 := by simp [derivativeX]
  have hzz (x z : L) : derivativeZ ι (0 : BinaryForm K 3) x z = 0 := by simp [derivativeZ]
  have shift (x z y : L) : equation ι M x z (y - evalForm ι r x z) =
      equation ι (⟨0, completed M⟩ : Model K) x z y := by
    simp only [equation, hz, zero_mul, add_zero, eval_completed, ← hEval]
    ring
  simp only [ι] at hEval hX hZ hz hxz hzz shift
  refine ⟨completed M, ?_, ?_⟩
  · rcases hM with ⟨mx,mz⟩
    constructor
    · intro x y he
      change 2 * y + evalForm (algebraMap K L) (0 : BinaryForm K 3) x 1 ≠ 0 ∨
        derivativeX (algebraMap K L) 0 x 1 * y - derivativeX (algebraMap K L) (completed M) x 1 ≠ 0
      rw [hz, hxz, add_zero, zero_mul, zero_sub]
      have h := mx x (y - evalForm ι r x 1) ((shift x 1 y).trans he)
      rcases h with h | h
      · left
        convert h using 1
        rw [← hEval]
        ring
      · by_cases hy : y = 0
        · right
          rw [hy, zero_sub, ← hX] at h
          rw [derivX_completed]
          convert h using 1 <;> ring
        · exact Or.inl (mul_ne_zero ht' hy)
    · intro z y he
      change 2 * y + evalForm (algebraMap K L) (0 : BinaryForm K 3) 1 z ≠ 0 ∨
        derivativeZ (algebraMap K L) 0 1 z * y - derivativeZ (algebraMap K L) (completed M) 1 z ≠ 0
      rw [hz, hzz, add_zero, zero_mul, zero_sub]
      have h := mz z (y - evalForm ι r 1 z) ((shift 1 z y).trans he)
      rcases h with h | h
      · left
        convert h using 1
        rw [← hEval]
        ring
      · by_cases hy : y = 0
        · right
          rw [hy, zero_sub, ← hZ] at h
          rw [derivZ_completed]
          convert h using 1 <;> ring
        · exact Or.inl (mul_ne_zero ht' hy)
  · refine ⟨1,0,0,1,1,by simp,one_ne_zero,r,fun x z => ?_⟩
    change _ = _ ∧ _ = _
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero, zero_add, hz, one_pow, eval_completed]
    constructor
    · rw [hz, ← hEval, sub_self]
    · rw [hz, zero_mul, add_zero]
