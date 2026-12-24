import OMAStatements.S_mo_320437
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_320437.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Center of M_2(K) equals scalar matrices
    intro K _ M
    constructor
    · intro hcomm
      have h1 := hcomm !![1, 0; 0, 0]
      have h2 := hcomm !![0, 1; 0, 0]
      have h01 := congrFun (congrFun h1 0) 1
      have h10 := congrFun (congrFun h1 1) 0
      have hd := congrFun (congrFun h2 0) 1
      simp [Matrix.mul_apply, Fin.sum_univ_two] at h01 h10 hd
      refine ⟨M 0 0, ?_⟩
      ext i j; fin_cases i <;> fin_cases j <;> simp [← h01, h10, hd]
    · rintro ⟨c, rfl⟩ N
      simp
  · -- 2. ker(conj) = center(H)
    intro H _
    ext g
    simp only [MonoidHom.mem_ker, Subgroup.mem_center_iff]
    constructor
    · intro hg h
      have := congrArg (fun e : MulAut H ↦ e h) hg
      simp only [MulAut.conj_apply, MulAut.one_apply] at this
      exact eq_mul_inv_iff_mul_eq.mp this.symm
    · intro hg
      ext h
      simp only [MulAut.conj_apply, MulAut.one_apply]
      rw [← hg h, mul_inv_cancel_right]
  · -- 3. Reduced norm on Hamilton quaternions: multiplicative and positive definite
    intro x y nr
    refine ⟨by simp [nr]; ring, ⟨fun h0 ↦ ?_, fun hx ↦ by subst hx; simp [nr]⟩⟩
    dsimp only [nr] at h0
    have hre : x.re = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have hi : x.imI = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have hj : x.imJ = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    have hk : x.imK = 0 := by nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ, sq_nonneg x.imK]
    ext <;> assumption
  · -- 4. L-packet fiberwise count and uniqueness
    intro Reps Params _ _ _ pkt
    refine ⟨?_, fun π ↦ ⟨pkt π, rfl, fun ρ hρ ↦ hρ.symm⟩⟩
    exact (Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _).symm
