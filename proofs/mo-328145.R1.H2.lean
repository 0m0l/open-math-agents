import OMAReductions.R_mo_328145_R1

-- Step mo-328145.R1.H2: hypothesis H2 of reduction mo-328145.R1
-- Credit: @Stewasev

namespace OMA.P_mo_328145_R1_H2

open Matrix
open OMA.S_mo_328145 (upperB SpringerFiber IsUnipotent)

private lemma nilpotent_sq_zero (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsNilpotent A) :
    A * A = 0 := by
  have := sub_eq_zero.1 (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA).eq_zero
  simpa [this, pow_two] using Matrix.aeval_self_charpoly A

private def matJ : GeneralLinearGroup (Fin 2) ℂ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private def matSwap : GeneralLinearGroup (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma unipotent_conj_J (u : GeneralLinearGroup (Fin 2) ℂ)
    (hu : IsUnipotent u) (hne : u ≠ 1) : IsConj u matJ := by
  set N : Matrix (Fin 2) (Fin 2) ℂ := (u : Matrix (Fin 2) (Fin 2) ℂ) - 1 with hN
  have e := nilpotent_sq_zero N hu
  have e00 := congrFun₂ e 0 0
  have e11 := congrFun₂ e 1 1
  have e10 := congrFun₂ e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at e00 e11 e10
  obtain ⟨P, hP, hNP⟩ : ∃ P : Matrix (Fin 2) (Fin 2) ℂ, P.det ≠ 0 ∧ N * P = P * !![0, 1; 0, 0] := by
    by_cases h : N 1 0 = 0
    · rw [h] at e00 e11
      have h00 : N 0 0 = 0 := by simpa using e00
      have h11 : N 1 1 = 0 := by simpa using e11
      refine ⟨!![N 0 1, 0; 0, 1], ?_, ?_⟩
      · simp only [Matrix.det_fin_two_of, mul_one, mul_zero, sub_zero]
        intro h01
        exact hne (Units.ext (sub_eq_zero.1 (show N = 0 from Matrix.ext fun i j => by
          fin_cases i <;> fin_cases j <;> simp [h, h00, h01, h11])))
      · ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h, h00, h11]
    · refine ⟨!![N 0 0, 1; N 1 0, 0], by simpa [Matrix.det_fin_two_of] using h, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
        first | linear_combination e00 | linear_combination e10
  refine isConj_iff.2 ⟨(Matrix.GeneralLinearGroup.mkOfDetNeZero P hP)⁻¹, ?_⟩
  rw [inv_inv, mul_assoc, inv_mul_eq_iff_eq_mul]
  ext : 1
  have hJ : (matJ : Matrix (Fin 2) (Fin 2) ℂ) = !![0, 1; 0, 0] + 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [matJ]
  change (u : Matrix (Fin 2) (Fin 2) ℂ) * P = P * matJ
  rw [hJ, show (u : Matrix (Fin 2) (Fin 2) ℂ) = N + 1 by simp [N], add_mul, mul_add, hNP, one_mul, mul_one]

private lemma sub_of_conj {u v : GeneralLinearGroup (Fin 2) ℂ} (h : IsConj u v)
    [Subsingleton (SpringerFiber 2 v)] : Subsingleton (SpringerFiber 2 u) := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  have m (p) (hp : p ∈ SpringerFiber 2 u) : c • p ∈ SpringerFiber 2 v := fun x hx => by
    have := hp (c⁻¹ * x) (by rw [← inv_smul_smul c p, ← hx]; rfl)
    rwa [show (c⁻¹ * x)⁻¹ * u * (c⁻¹ * x) = x⁻¹ * v * x by rw [← hc]; group] at this
  exact ⟨fun p q => Subtype.ext (MulAction.injective c
    (congrArg Subtype.val (Subsingleton.elim (⟨_, m _ p.2⟩ : SpringerFiber 2 v) ⟨_, m _ q.2⟩)))⟩

private lemma springerFiber_J_subsingleton : Subsingleton (SpringerFiber 2 matJ) := by
  have k : ∀ r ∈ SpringerFiber 2 matJ, r = QuotientGroup.mk 1 := by
    rintro ⟨x⟩ hx
    have hB10 : ((x⁻¹ * matJ * x : GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 :=
      hx x rfl (show (0 : Fin 2) < 1 by decide)
    set B : Matrix (Fin 2) (Fin 2) ℂ := ((x⁻¹ * matJ * x : GeneralLinearGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)
    have hJx : (matJ : Matrix (Fin 2) (Fin 2) ℂ) * (x : Matrix (Fin 2) (Fin 2) ℂ) =
        (x : Matrix (Fin 2) (Fin 2) ℂ) * B := by
      simpa [B] using congrArg (fun g : GeneralLinearGroup (Fin 2) ℂ => (g : Matrix (Fin 2) (Fin 2) ℂ))
        (show matJ * x = x * (x⁻¹ * matJ * x) by group)
    have h10 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * B 0 0 := by
      simpa [matJ, Matrix.mul_apply, Fin.sum_univ_two, hB10] using congrFun₂ hJx 1 0
    have h00 : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
        (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * B 0 0 := by
      simpa [matJ, Matrix.mul_apply, Fin.sum_univ_two, hB10] using congrFun₂ hJx 0 0
    have hx10 : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      linear_combination (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * h00 - (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * h10)
    apply QuotientGroup.eq.mpr
    have hx_mem : x ∈ upperB 2 := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij
      exact hx10
    simpa using (upperB 2).inv_mem hx_mem
  exact ⟨fun ⟨p, hp⟩ ⟨q, hq⟩ => Subtype.ext ((k p hp).trans (k q hq).symm)⟩

private lemma springerFiber_one_not_subsingleton : ¬ Subsingleton (SpringerFiber 2 1) := fun _ => by
  have m (p) : p ∈ SpringerFiber 2 1 := fun x _ => by simp [(upperB 2).one_mem]
  have := QuotientGroup.eq.1 (congrArg Subtype.val (Subsingleton.elim (⟨QuotientGroup.mk 1, m _⟩ : SpringerFiber 2 1)
    ⟨QuotientGroup.mk matSwap, m _⟩)) (show (0 : Fin 2) < 1 by decide)
  simp [matSwap] at this

end OMA.P_mo_328145_R1_H2

open OMA.P_mo_328145_R1_H2
open OMA.S_mo_328145 (SpringerFiber)

theorem OMA.solution : OMA.R_mo_328145_R1.H2 := by
  intro g h hg hh _ ⟨e⟩
  have := springerFiber_J_subsingleton
  have N := springerFiber_one_not_subsingleton
  by_cases hg1 : g = 1 <;> by_cases hh1 : h = 1
  · rw [hg1, hh1]
  · subst hg1
    have := sub_of_conj (unipotent_conj_J h hh hh1)
    exact (N e.toEquiv.symm.subsingleton).elim
  · subst hh1
    have := sub_of_conj (unipotent_conj_J g hg hg1)
    exact (N e.toEquiv.subsingleton).elim
  · exact (unipotent_conj_J h hh hh1).trans (unipotent_conj_J g hg hg1).symm
