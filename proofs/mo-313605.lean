import OMAStatements.S_mo_313605
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Complex.Basic

theorem OMA.solution : type_of% @OMA.S_mo_313605.main := by
  intro N
  dsimp only
  set ip : (Fin N → ℂ) → (Fin N → ℂ) → ℂ := fun u v => ∑ i : Fin N, star (u i) * v i
  set fsProb : (Fin N → ℂ) → (Fin N → ℂ) → ℝ :=
    fun u v => ‖ip u v‖ ^ 2 / ((ip u u).re * (ip v v).re)
  set tau : (Fin N → ℂ) → (Fin N → ℂ) := fun v i => star (v i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro U hU
    have hip : ∀ u v : Fin N → ℂ, ip (U.mulVec u) (U.mulVec v) = ip u v := by
      intro u v
      have hdot : ip (U.mulVec u) (U.mulVec v) = dotProduct (star (U.mulVec u)) (U.mulVec v) := rfl
      rw [hdot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
        Matrix.one_mulVec]
      rfl
    refine ⟨fun u v => ⟨hip u v, by change ‖ip (U.mulVec u) (U.mulVec v)‖ ^ 2 / ((ip (U.mulVec u) (U.mulVec u)).re * (ip (U.mulVec v) (U.mulVec v)).re) = ‖ip u v‖ ^ 2 / ((ip u u).re * (ip v v).re); rw [hip, hip, hip]⟩, ?_⟩
    constructor
    · intro hline
      by_cases hN : N = 0
      · subst hN
        refine ⟨1, by simp, ?_⟩
        ext i j
        exact Fin.elim0 i
      · have hpos : 0 < N := Nat.pos_of_ne_zero hN
        let e : Fin N → (Fin N → ℂ) := fun k i => if i = k then 1 else 0
        have he_mul : ∀ k i : Fin N, U.mulVec (e k) i = U i k := by
          intro k i
          simp [Matrix.mulVec, dotProduct, e]
        have hdiag : ∀ k : Fin N, ∃ c : ℂ, ∀ i : Fin N, U i k = if i = k then c else 0 := by
          intro k
          obtain ⟨c, hc⟩ := hline (e k)
          refine ⟨c, fun i => ?_⟩
          have hi := congrFun hc i
          rw [he_mul] at hi
          simpa [e] using hi
        choose d hd using hdiag
        have hd_const : ∀ k : Fin N, d k = d ⟨0, hpos⟩ := by
          intro k
          by_cases hk : k = ⟨0, hpos⟩
          · rw [hk]
          · obtain ⟨c, hc⟩ := hline (e k + e ⟨0, hpos⟩)
            have h1 := congrFun hc k
            have h2 := congrFun hc ⟨0, hpos⟩
            simp only [Matrix.mulVec_add, Pi.add_apply, he_mul, hd, Pi.smul_apply, smul_eq_mul,
              e, if_true, if_neg hk, if_neg (Ne.symm hk), add_zero, zero_add, mul_one] at h1 h2
            exact h1.trans h2.symm
        set lam : ℂ := d ⟨0, hpos⟩
        have hU_eq : U = lam • (1 : Matrix (Fin N) (Fin N) ℂ) := by
          ext i j
          rw [hd j i, hd_const j, Matrix.smul_apply, smul_eq_mul]
          by_cases hij : i = j
          · subst hij; simp
          · simp [Matrix.one_apply_ne hij, hij]
        have hnorm : ‖lam‖ = 1 := by
          have h00 := congrFun (congrFun hU ⟨0, hpos⟩) ⟨0, hpos⟩
          rw [hU_eq] at h00
          simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one] at h00
          have hsq : ‖lam‖ ^ 2 = 1 := by
            have hre := congrArg Complex.re h00
            have hmul : lam * star lam = ((‖lam‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
            rw [hmul, Complex.ofReal_re, Complex.one_re] at hre
            exact hre
          nlinarith [norm_nonneg lam]
        exact ⟨lam, hnorm, hU_eq⟩
    · rintro ⟨lam, _, rfl⟩ v
      exact ⟨lam, by simp [Matrix.smul_mulVec]⟩
  · intro u v
    constructor
    · funext i
      simp [tau]
    · have hip_tau : ∀ a b : Fin N → ℂ, ip (tau a) (tau b) = star (ip a b) := by
        intro a b
        simp only [ip, tau, star_sum, star_mul', star_star]
      have hre_tau : ∀ w : Fin N → ℂ, (ip (tau w) (tau w)).re = (ip w w).re := by
        intro w
        rw [hip_tau, Complex.star_def, Complex.conj_re]
      change ‖ip (tau u) (tau v)‖ ^ 2 / ((ip (tau u) (tau u)).re * (ip (tau v) (tau v)).re) =
        ‖ip u v‖ ^ 2 / ((ip u u).re * (ip v v).re)
      rw [hip_tau u v, norm_star, hre_tau u, hre_tau v]
  · intro U hU
    constructor
    · ext i j
      have hij := congrFun (congrFun hU i) j
      have hconj := congrArg star hij
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, star_sum,
        star_mul', star_star] at hconj ⊢
      have h1 : (1 : Matrix (Fin N) (Fin N) ℂ) i j = star ((1 : Matrix (Fin N) (Fin N) ℂ) i j) := by
        by_cases h : i = j
        · subst h; simp
        · simp [Matrix.one_apply_ne h]
      rw [h1, ← hconj]
    · intro v
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, star_sum, star_mul', star_star]
  · intro hN
    rintro ⟨M, hM⟩
    let i0 : Fin N := ⟨0, by omega⟩
    let i1 : Fin N := ⟨1, by omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have := congrArg Fin.val h
      simp [i0, i1] at this
    let e0 : Fin N → ℂ := fun i => if i = i0 then 1 else 0
    let e1 : Fin N → ℂ := fun i => if i = i1 then 1 else 0
    obtain ⟨c0, hc0, he0⟩ := hM e0
    obtain ⟨c1, hc1, he1⟩ := hM e1
    obtain ⟨c2, _, he2⟩ := hM (e0 + e1)
    obtain ⟨c3, _, he3⟩ := hM (e0 + Complex.I • e1)
    have hMe0 : M.mulVec e0 = c0⁻¹ • e0 := by
      have htau : tau e0 = e0 := by
        funext i; simp only [tau, e0]; split_ifs <;> simp
      change tau e0 = c0 • M.mulVec e0 at he0
      rw [htau] at he0
      have := congrArg (fun w => c0⁻¹ • w) he0
      simpa [smul_smul, inv_mul_cancel₀ hc0] using this.symm
    have hMe1 : M.mulVec e1 = c1⁻¹ • e1 := by
      have htau : tau e1 = e1 := by
        funext i; simp only [tau, e1]; split_ifs <;> simp
      change tau e1 = c1 • M.mulVec e1 at he1
      rw [htau] at he1
      have := congrArg (fun w => c1⁻¹ • w) he1
      simpa [smul_smul, inv_mul_cancel₀ hc1] using this.symm
    have h2_0 := congrFun he2 i0
    have h2_1 := congrFun he2 i1
    simp only [tau, Pi.add_apply, Matrix.mulVec_add, hMe0, hMe1, Pi.smul_apply, smul_eq_mul,
      e0, e1, if_true, if_neg h01, if_neg h01.symm, add_zero, zero_add, mul_zero, mul_one,
      star_one] at h2_0 h2_1
    have hc01 : c0⁻¹ = c1⁻¹ := by
      have hne2 : c2 ≠ 0 := by
        intro h; rw [h, zero_mul] at h2_0; exact one_ne_zero h2_0
      exact mul_left_cancel₀ hne2 (h2_0.symm.trans h2_1)
    have h3_0 := congrFun he3 i0
    have h3_1 := congrFun he3 i1
    simp only [tau, Pi.add_apply, Matrix.mulVec_add, Matrix.mulVec_smul, hMe0, hMe1,
      Pi.smul_apply, smul_eq_mul, e0, e1, if_true, if_neg h01, if_neg h01.symm,
      add_zero, zero_add, mul_zero, mul_one, star_one, Complex.star_def, Complex.conj_I] at h3_0 h3_1
    rw [← hc01] at h3_1
    have hi_eq : -Complex.I = Complex.I := by
      calc
        -Complex.I = c3 * (Complex.I * c0⁻¹) := h3_1
        _ = Complex.I * (c3 * c0⁻¹) := by ring
        _ = Complex.I * 1 := by rw [← h3_0]
        _ = Complex.I := mul_one _
    have him := congrArg Complex.im hi_eq
    simp at him
    norm_num at him
