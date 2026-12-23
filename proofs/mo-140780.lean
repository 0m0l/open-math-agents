import OMAStatements.S_mo_140780

open OMA.S_mo_140780

namespace OMA.P_mo_140780

abbrev V := Fin 3 → ℝ

lemma deriv_coords (p v : V) :
    fderiv ℝ cat p v 0 = v 2 ∧
    fderiv ℝ cat p v 1 = -2 * ((p 1 + p 2) * v 0 + p 0 * (v 1 + v 2)) ∧
    fderiv ℝ cat p v 2 =
      -(2 * p 0 * v 0 + 6 * p 1 * v 1 + 2 * (p 1 * v 2 + p 2 * v 1)) := by
  have hd : DifferentiableAt ℝ cat p := by
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [cat] <;> fun_prop
  have H := hasFDerivAt_pi'.mp hd.hasFDerivAt
  have hx := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) p
  have hy := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) p
  have ha := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) p
  have h0 := H 0
  have h1 := H 1
  have h2 := H 2
  change HasFDerivAt (fun x : V => x 2) _ p at h0
  change HasFDerivAt (fun x : V => -2 * x 0 * (x 1 + x 2)) _ p at h1
  change HasFDerivAt (fun x : V => -(x 0 ^ 2 + 3 * x 1 ^ 2 + 2 * x 1 * x 2)) _ p at h2
  have e0 := h0.unique ha
  have e1 := h1.unique ((hx.const_mul (-2)).mul (hy.add ha))
  have e2 := h2.unique (((hx.pow 2).add ((hy.pow 2).const_mul 3)).add ((hy.const_mul 2).mul ha)).neg
  have E0 := congrArg (fun L : V →L[ℝ] ℝ => L v) e0
  have E1 := congrArg (fun L : V →L[ℝ] ℝ => L v) e1
  have E2 := congrArg (fun L : V →L[ℝ] ℝ => L v) e2
  simp at E0 E1 E2
  exact ⟨by simpa using E0, by rw [E1]; ring, by rw [E2]; ring⟩

lemma memker (p v : V) :
    v ∈ LinearMap.ker (fderiv ℝ cat p : V →ₗ[ℝ] V) ↔
    v 2 = 0 ∧ (p 1 + p 2) * v 0 + p 0 * v 1 = 0 ∧
      p 0 * v 0 + (3 * p 1 + p 2) * v 1 = 0 := by
  obtain ⟨h0,h1,h2⟩ := deriv_coords p v
  rw [LinearMap.mem_ker]
  change fderiv ℝ cat p v = 0 ↔ _
  constructor
  · intro h
    have t (i : Fin 3) : fderiv ℝ cat p v i = 0 := by rw [h]; rfl
    have t0 := t 0
    have t1 := t 1
    have t2 := t 2
    rw [h0] at t0
    rw [h1,t0,add_zero] at t1
    rw [h2,t0,mul_zero,zero_add] at t2
    exact ⟨t0, by linarith, by linarith⟩
  · rintro ⟨t0,t1,t2⟩
    funext i
    fin_cases i
    · simpa using h0.trans t0
    · change fderiv ℝ cat p v 1 = 0
      rw [h1,t0,add_zero,t1,mul_zero]
    · change fderiv ℝ cat p v 2 = 0
      rw [h2,t0,mul_zero,zero_add]
      linarith

end OMA.P_mo_140780

open OMA.P_mo_140780

theorem OMA.solution : type_of% @OMA.S_mo_140780.main := by
  intro p
  let K := LinearMap.ker (fderiv ℝ cat p : V →ₗ[ℝ] V)
  let P : V →ₗ[ℝ] ℝ := LinearMap.proj 2
  let S := LinearMap.ker P
  change Module.finrank ℝ K ≤ 2 ∧ (Module.finrank ℝ K = 2 ↔ p = 0) ∧ _
  have hS : Module.finrank ℝ S = 2 := by
    have hr : LinearMap.range P = ⊤ := LinearMap.range_eq_top.mpr (by
      intro r
      exact ⟨![0,0,r], rfl⟩)
    have h := P.finrank_range_add_finrank_ker
    rw [hr, finrank_top, Module.finrank_self, Module.finrank_pi] at h
    simp at h
    change 1 + Module.finrank ℝ S = 3 at h
    omega
  have hs : K ≤ S := by
    intro v hv
    exact (memker p v).mp hv |>.1
  have hb := Submodule.finrank_mono hs
  rw [hS] at hb
  refine ⟨hb, ?_, ?_⟩
  · constructor
    · intro h
      have heq : K = S := Submodule.eq_of_le_of_finrank_le hs (by rw [h,hS])
      have e0 : (![1,0,0] : V) ∈ K := by rw [heq]; rfl
      have e1 : (![0,1,0] : V) ∈ K := by rw [heq]; rfl
      have t0 := (memker p ![1,0,0]).mp e0
      have t1 := (memker p ![0,1,0]).mp e1
      simp at t0 t1
      funext i
      fin_cases i
      · change p 0 = 0
        exact t0.2
      · change p 1 = 0
        linarith [t0.1,t1.2]
      · change p 2 = 0
        linarith [t0.1,t1.2]
    · intro h
      have heq : K = S := le_antisymm hs (by
        intro v hv
        have hv' : v 2 = 0 := hv
        apply (memker p v).mpr
        simp [h,hv'])
      rw [heq,hS]
  · change 1 ≤ Module.finrank ℝ K ↔ _
    have hp : 1 ≤ Module.finrank ℝ K ↔ K ≠ ⊥ := by
      have hz : Module.finrank ℝ K = 0 ↔ K = ⊥ := Submodule.finrank_eq_zero
      constructor
      · intro h e
        have := hz.mpr e
        omega
      · intro h
        by_contra hh
        apply h
        apply hz.mp
        omega
    rw [hp, Submodule.ne_bot_iff]
    constructor
    · rintro ⟨v,hv,hne⟩
      obtain ⟨t0,t1,t2⟩ := (memker p v).mp hv
      by_contra h
      have d : (p 1 + p 2) * (3 * p 1 + p 2) - p 0 ^ 2 ≠ 0 := sub_ne_zero.mpr h
      have Z0 : ((p 1 + p 2) * (3 * p 1 + p 2) - p 0 ^ 2) * v 0 = 0 := by
        linear_combination (3 * p 1 + p 2) * t1 - p 0 * t2
      have Z1 : ((p 1 + p 2) * (3 * p 1 + p 2) - p 0 ^ 2) * v 1 = 0 := by
        linear_combination (p 1 + p 2) * t2 - p 0 * t1
      have z0 := (mul_eq_zero.mp Z0).resolve_left d
      have z1 := (mul_eq_zero.mp Z1).resolve_left d
      apply hne
      funext i
      fin_cases i <;> assumption
    · intro h
      by_cases hh : p 0 = 0 ∧ p 1 + p 2 = 0
      · refine ⟨![1,0,0], (memker p _).mpr ?_, ?_⟩
        · simp [hh.1,hh.2]
        · intro e
          have t := congrFun e (0 : Fin 3)
          norm_num at t
      · refine ⟨![p 0,-(p 1+p 2),0], (memker p _).mpr ?_, ?_⟩
        · simp
          constructor
          · ring
          · linear_combination -h
        · intro e
          apply hh
          have t := congrFun e (0 : Fin 3)
          have u := congrFun e (1 : Fin 3)
          simp at t u
          exact ⟨t, by linarith⟩
