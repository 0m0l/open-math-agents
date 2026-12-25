import OMAStatements.S_mo_479247
import Mathlib

namespace OMA.P_mo_479247

open OMA.S_mo_479247

private lemma orthRoots_eq : orthRoots = (explicitRoots : Set (Fin 4 → ℤ)) := by
  ext v
  simp only [Finset.mem_coe]
  constructor
  · rintro ⟨hsq, horth⟩
    simp only [intForm, antiK, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hsq horth
    have hcs : (v 1 + v 2 + v 3) ^ 2 ≤ 3 * (v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      nlinarith [sq_nonneg (v 1 - v 2), sq_nonneg (v 1 - v 3), sq_nonneg (v 2 - v 3)]
    have hsum : v 1 + v 2 + v 3 = -3 * v 0 := by linarith
    have hsq3 : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 0 ^ 2 + 2 := by nlinarith
    have hbd_sq : (-3 * v 0) ^ 2 ≤ 3 * (v 0 ^ 2 + 2) := by
      rw [← hsum, ← hsq3]; exact hcs
    have hv0_bd : v 0 = -1 ∨ v 0 = 0 ∨ v 0 = 1 := by
      have h1 : -1 ≤ v 0 := by nlinarith
      have h2 : v 0 ≤ 1 := by nlinarith
      omega
    rcases hv0_bd with h0 | h0 | h0
    · have hs : v 1 + v 2 + v 3 = 3 := by omega
      have hq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 3 := by nlinarith only [hsq3, h0]
      have heq : (v 1 - 1) ^ 2 + (v 2 - 1) ^ 2 + (v 3 - 1) ^ 2 = 0 := by linarith
      have h1 : v 1 = 1 := by nlinarith only [heq, sq_nonneg (v 1 - 1), sq_nonneg (v 2 - 1), sq_nonneg (v 3 - 1)]
      have h2 : v 2 = 1 := by nlinarith only [heq, sq_nonneg (v 1 - 1), sq_nonneg (v 2 - 1), sq_nonneg (v 3 - 1)]
      have h3 : v 3 = 1 := by nlinarith only [heq, sq_nonneg (v 1 - 1), sq_nonneg (v 2 - 1), sq_nonneg (v 3 - 1)]
      have hveq : v = ![-1, 1, 1, 1] := by funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      rw [hveq]; decide
    · have hs : v 1 + v 2 + v 3 = 0 := by omega
      have hq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 2 := by nlinarith only [hsq3, h0]
      have hb1 : -1 ≤ v 1 ∧ v 1 ≤ 1 := ⟨by nlinarith only [hq, sq_nonneg (v 2), sq_nonneg (v 3)], by nlinarith only [hq, sq_nonneg (v 2), sq_nonneg (v 3)]⟩
      have hb2 : -1 ≤ v 2 ∧ v 2 ≤ 1 := ⟨by nlinarith only [hq, sq_nonneg (v 1), sq_nonneg (v 3)], by nlinarith only [hq, sq_nonneg (v 1), sq_nonneg (v 3)]⟩
      have hb3 : -1 ≤ v 3 ∧ v 3 ≤ 1 := ⟨by nlinarith only [hq, sq_nonneg (v 1), sq_nonneg (v 2)], by nlinarith only [hq, sq_nonneg (v 1), sq_nonneg (v 2)]⟩
      have c1 : v 1 = -1 ∨ v 1 = 0 ∨ v 1 = 1 := by omega
      have c2 : v 2 = -1 ∨ v 2 = 0 ∨ v 2 = 1 := by omega
      have c3 : v 3 = -1 ∨ v 3 = 0 ∨ v 3 = 1 := by omega
      have hveq : v = ![0, v 1, v 2, v 3] := by funext i; fin_cases i <;> simp [h0]
      have h6 : (v 1 = -1 ∧ v 2 = 0 ∧ v 3 = 1) ∨ (v 1 = -1 ∧ v 2 = 1 ∧ v 3 = 0) ∨
          (v 1 = 0 ∧ v 2 = -1 ∧ v 3 = 1) ∨ (v 1 = 0 ∧ v 2 = 1 ∧ v 3 = -1) ∨
          (v 1 = 1 ∧ v 2 = -1 ∧ v 3 = 0) ∨ (v 1 = 1 ∧ v 2 = 0 ∧ v 3 = -1) := by
        rcases c1 with h1 | h1 | h1 <;> rcases c2 with h2 | h2 | h2 <;> rcases c3 with h3 | h3 | h3 <;>
          (try (rw [h1, h2, h3] at hs; norm_num at hs)) <;>
          (try (rw [h1, h2, h3] at hq; norm_num at hq)) <;>
          simp [h1, h2, h3]
      rcases h6 with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
          ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;>
        (rw [hveq, h1, h2, h3]; decide)
    · have hs : v 1 + v 2 + v 3 = -3 := by omega
      have hq : v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 3 := by nlinarith only [hsq3, h0]
      have heq : (v 1 + 1) ^ 2 + (v 2 + 1) ^ 2 + (v 3 + 1) ^ 2 = 0 := by linarith
      have h1 : v 1 = -1 := by nlinarith only [heq, sq_nonneg (v 1 + 1), sq_nonneg (v 2 + 1), sq_nonneg (v 3 + 1)]
      have h2 : v 2 = -1 := by nlinarith only [heq, sq_nonneg (v 1 + 1), sq_nonneg (v 2 + 1), sq_nonneg (v 3 + 1)]
      have h3 : v 3 = -1 := by nlinarith only [heq, sq_nonneg (v 1 + 1), sq_nonneg (v 2 + 1), sq_nonneg (v 3 + 1)]
      have hveq : v = ![1, -1, -1, -1] := by funext i; fin_cases i <;> simp [h0, h1, h2, h3]
      rw [hveq]; decide
  · intro hv
    exact (by decide : ∀ w ∈ explicitRoots, intForm w w = -2 ∧ intForm antiK w = 0) v hv

private lemma finrank_cubicSys : Module.finrank ℂ cubicSys = 7 := by
  let φ : (Fin 10 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) :=
    { toFun := fun c => ![evalCubic c 1 0 0, evalCubic c 0 1 0, evalCubic c 1 1 0]
      map_add' := fun u v => by
        funext i; fin_cases i <;> simp [evalCubic] <;> ring
      map_smul' := fun r u => by
        funext i; fin_cases i <;> simp [evalCubic] <;> ring }
  have hsurj : Function.Surjective φ := fun v => by
    refine ⟨![v 0, v 2 - v 0 - v 1, 0, v 1, 0, 0, 0, 0, 0, 0], ?_⟩
    funext i; fin_cases i <;> simp [φ, evalCubic] <;> ring
  have hr := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, Module.finrank_pi,
      Fintype.card_fin, Fintype.card_fin] at hr
  have hker : cubicSys = LinearMap.ker φ := by
    ext c; simp only [cubicSys, LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨h1, h2, h3⟩; funext i; fin_cases i <;> simp [h1, h2, h3]
    · intro h
      exact ⟨by simpa using congrFun h 0, by simpa using congrFun h 1, by simpa using congrFun h 2⟩
  rw [hker]; omega

end OMA.P_mo_479247

open OMA.P_mo_479247 OMA.S_mo_479247 in
theorem OMA.solution : type_of% @OMA.S_mo_479247.main := by
  refine ⟨fun g hg => by subst hg; norm_num, ?_, ⟨orthRoots_eq, by decide⟩, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, fun d => ?_⟩
    · rw [intMat, Matrix.det_diagonal, Fin.prod_univ_four]; simp [Matrix.cons_val]
    · simp [intForm, antiK]
    · simp [intForm, lineClass]
    · simp [intForm, antiK, lineClass]
    · simp [intForm, antiK]
    · simp [intForm, antiK]
    · simp [intForm, antiK]
    · simp [intForm, lineClass]
    · simp [intForm, lineClass]
    · simp [intForm, lineClass]
    · have : (d : ℤ) * ((d : ℤ) - 1) * 6 = 2 * (3 * (d : ℤ) * ((d : ℤ) - 1)) := by ring
      rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
  · refine ⟨fun d m₁ m₂ m₃ hd hm1 hm2 hm3 hL => ?_, fun k => ?_⟩
    · simp only [intForm, lineClass, antiK, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hL ⊢
      linarith
    · simp only [intForm, antiK, lineClass, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
  · refine ⟨finrank_cubicSys, ?_, ?_⟩
    · intro x y z; constructor
      · intro hall
        have hz3 : evalCubic ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] x y z = 0 :=
          hall _ (by simp [cubicSys, evalCubic])
        have hz : z = 0 := by
          simp only [evalCubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hz3
          exact eq_zero_of_pow_eq_zero (n := 3) (by linear_combination hz3)
        have hxy : evalCubic ![0, 1, -1, 0, 0, 0, 0, 0, 0, 0] x y z = 0 :=
          hall _ (by simp [cubicSys, evalCubic])
        rw [hz] at hxy
        simp only [evalCubic, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hxy
        have hfac : x * y * (x - y) = 0 := by linear_combination hxy
        rcases mul_eq_zero.mp hfac with hxy0 | hsub
        · rcases mul_eq_zero.mp hxy0 with hx | hy
          · exact Or.inr (Or.inl ⟨hx, hz⟩)
          · exact Or.inl ⟨hy, hz⟩
        · exact Or.inr (Or.inr ⟨sub_eq_zero.mp hsub, hz⟩)
      · rintro (⟨hy, hz⟩ | ⟨hx, hz⟩ | ⟨hxy, hz⟩) c hc
        · simp only [cubicSys, evalCubic] at hc
          simp only [evalCubic, hy, hz]; linear_combination x ^ 3 * hc.1
        · simp only [cubicSys, Set.mem_ofPred_eq, evalCubic] at hc
          simp only [evalCubic, hx, hz]; linear_combination y ^ 3 * hc.2.1
        · simp only [cubicSys, Set.mem_ofPred_eq, evalCubic] at hc
          simp only [evalCubic, hxy, hz]; linear_combination y ^ 3 * hc.2.2
    · intro a b hab
      have hne : a ≠ 0 ∨ b ≠ 0 := by
        by_contra h; push Not at h; exact hab (Prod.ext h.1 h.2)
      rcases hne with ha | hb
      · refine ⟨⟨![0, 1, -1, 0, 0, 0, 0, 0, 0, 0], by simp [cubicSys, evalCubic], ?_⟩,
                ⟨![0, 1, -1, 0, 0, 0, 0, 0, 0, 0], by simp [cubicSys, evalCubic], ?_⟩,
                ⟨![0, 1, -1, 0, 0, 0, 0, 0, 0, 0], by simp [cubicSys, evalCubic], ?_⟩⟩
        · simpa using ha
        · simpa using neg_ne_zero.mpr ha
        · simp; exact ⟨by norm_num, ha⟩
      · refine ⟨⟨![0, 0, 0, 0, 1, 0, 0, 0, 0, 0], by simp [cubicSys, evalCubic], ?_⟩,
                ⟨![0, 0, 0, 0, 0, 0, 1, 0, 0, 0], by simp [cubicSys, evalCubic], ?_⟩,
                ⟨![0, 0, 0, 0, 1, 0, 0, 0, 0, 0], by simp [cubicSys, evalCubic], ?_⟩⟩
        · simpa using hb
        · simpa using hb
        · simpa using hb
