import OMAStatements.S_mo_134744
import Mathlib

-- Problem: mo-134744
-- Upstream: https://mathoverflow.net/questions/134744
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open QuadraticMap OMA.S_mo_134744

namespace OMA.Aux_mo_134744

variable {K : Type*} [Field K]

lemma glue [DecidableEq K] (w : Fin 4 → Kˣ) (t : Kˣ) (x y : Fin 3 → K)
    (nx : x ≠ 0) (hx : weightedSumSquares K (ternLeft w t) x = 0)
    (ny : y ≠ 0) (hy : weightedSumSquares K (ternRight w t) y = 0) :
    glueTernarySolutions x y ≠ 0 ∧ weightedSumSquares K w (glueTernarySolutions x y) = 0 := by
  simp [Fin.sum_univ_succ, Units.smul_def, ternLeft, ternRight] at hx hy
  simp [Ne, funext_iff, Fin.forall_fin_succ] at nx ny
  unfold glueTernarySolutions
  split
  next h =>
    simp [Fin.sum_univ_succ, Units.smul_def, Ne, funext_iff, Fin.forall_fin_succ, h] at hx nx ⊢
    exact ⟨nx, hx⟩
  next h =>
    split
    next k =>
      simp [Fin.sum_univ_succ, Units.smul_def, Ne, funext_iff, Fin.forall_fin_succ, k] at hy ny ⊢
      exact ⟨ny, hy⟩
    next k =>
      constructor
      · intro e
        have a := mul_eq_zero.mp (show y 2 * x 0 = 0 from congrFun e 0)
        have b := mul_eq_zero.mp (show y 2 * x 1 = 0 from congrFun e 1)
        simp [a.resolve_left k, b.resolve_left k, h, t.ne_zero] at hx
      · simp [Fin.sum_univ_succ, Units.smul_def]
        linear_combination (y 2)^2 * hx + (x 2)^2 * hy

lemma binary (w : Fin 2 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ∃ c : K, c ^ 2 = -((w 0 : K) * (w 1 : K)) := by
  rw [not_anisotropic_iff_exists]
  constructor
  · rintro ⟨x, nx, hx⟩
    simp [Fin.sum_univ_succ, Units.smul_def] at hx
    have h : x 1 ≠ 0 := by
      intro e
      simp [e, (w 0).ne_zero] at hx
      exact nx (by ext i; fin_cases i <;> simp [hx, e])
    refine ⟨(w 0 : K) * x 0 / x 1, ?_⟩
    field_simp
    linear_combination hx
  · rintro ⟨c, hc⟩
    refine ⟨![c, (w 0 : K)], fun e => (w 0).ne_zero (congrFun e 1), ?_⟩
    simp [Fin.sum_univ_succ, Units.smul_def]
    linear_combination (w 0 : K) * hc

lemma splitting (w : Fin 4 → Kˣ) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ¬ (weightedSumSquares K (binLeft w)).Anisotropic ∨
      ¬ (weightedSumSquares K (binRight w)).Anisotropic ∨
      ∃ t : Kˣ, ¬ (weightedSumSquares K (ternLeft w t)).Anisotropic ∧
        ¬ (weightedSumSquares K (ternRight w t)).Anisotropic := by
  classical
  simp only [not_anisotropic_iff_exists]
  constructor
  · rintro ⟨x, nx, hx⟩
    simp [Fin.sum_univ_succ, Units.smul_def] at hx
    let s := (w 0 : K) * (x 0 * x 0) + (w 1 : K) * (x 1 * x 1)
    by_cases h : s = 0
    · unfold s at h
      by_cases n : ![x 0, x 1] = 0
      · right
        left
        refine ⟨![x 2, x 3], fun m => nx ?_, ?_⟩
        · ext i
          fin_cases i
          · exact congrFun n 0
          · exact congrFun n 1
          · exact congrFun m 0
          · exact congrFun m 1
        · simp [binRight, Fin.sum_univ_succ, Units.smul_def]
          linear_combination hx - h
      · exact Or.inl ⟨_, n, by simpa [binLeft, Fin.sum_univ_succ, Units.smul_def] using h⟩
    · refine Or.inr (Or.inr ⟨Units.mk0 s h, ⟨![x 0, x 1, 1],
        fun e => one_ne_zero (show (1 : K) = 0 from congrFun e 2), ?_⟩,
        ⟨![x 2, x 3, 1], fun e => one_ne_zero (show (1 : K) = 0 from congrFun e 2), ?_⟩⟩)
      · simp [ternLeft, Fin.sum_univ_succ, Units.smul_def, s]
      · simp [ternRight, Fin.sum_univ_succ, Units.smul_def, s]
        linear_combination hx
  · rintro (⟨x, n, h⟩ | ⟨x, n, h⟩ | ⟨t, ⟨x, n, h⟩, ⟨y, m, k⟩⟩)
    · refine ⟨![x 0, x 1, 0, 0], fun e => n ?_, ?_⟩
      · ext i
        fin_cases i
        · exact congrFun e 0
        · exact congrFun e 1
      · simpa [binLeft, Fin.sum_univ_succ, Units.smul_def] using h
    · refine ⟨![0, 0, x 0, x 1], fun e => n ?_, ?_⟩
      · ext i
        fin_cases i
        · exact congrFun e 2
        · exact congrFun e 3
      · simpa [binRight, Fin.sum_univ_succ, Units.smul_def] using h
    · exact ⟨_, glue w t x y n h m k⟩

lemma reduce (w : Fin 4 → Kˣ) (c : Kˣ)
    (hc : (w 0 : K) * (w 1 : K) * (w 2 : K) * (w 3 : K) = (c : K)^2) :
    ¬ (weightedSumSquares K w).Anisotropic ↔
      ¬ (weightedSumSquares K (ternDrop3 w)).Anisotropic := by
  apply not_congr
  constructor
  · intro h x hx
    have e := h ![x 0, x 1, x 2, 0] (by
      simpa [ternDrop3, Fin.sum_univ_succ, Units.smul_def] using hx)
    ext i
    fin_cases i
    · exact congrFun e 0
    · exact congrFun e 1
    · exact congrFun e 2
  · intro h x hx
    simp [Fin.sum_univ_succ, Units.smul_def] at hx
    let a : K := w 0
    let b : K := w 1
    let d : K := w 2
    let f : K := w 3
    have ha : a ≠ 0 := (w 0).ne_zero
    have hb : b ≠ 0 := (w 1).ne_zero
    have hd : d ≠ 0 := (w 2).ne_zero
    have hf : f ≠ 0 := (w 3).ne_zero
    change a * b * d * f = (c : K)^2 at hc
    let B := d * (x 2 * x 2) + f * (x 3 * x 3)
    let p := d * x 2
    let r := (c : K) * x 3 / (a * b)
    have norm : p^2 + a*b*r^2 = d*B := by
      unfold p r B
      rw [div_pow, mul_pow (c : K), ← hc]
      field_simp
    have test (u v z : K) (e : a*u^2 + b*v^2 + d*z^2 = 0) :
        ![u,v,z] = 0 := h _ (by
      simpa [ternDrop3, Fin.sum_univ_succ, Units.smul_def, a, b, d, pow_two, add_assoc] using e)
    have sum : a*(x 0)^2 + b*(x 1)^2 + B = 0 := by
      unfold B a b d f
      linear_combination hx
    have zero : B = 0 := by
      have e := test (p*x 0 - b*r*x 1) (p*x 1 + a*r*x 0) B (by
        linear_combination (a*(x 0)^2 + b*(x 1)^2) * norm + d*B * sum)
      exact congrFun e 2
    have l := test (x 0) (x 1) 0 (by linear_combination sum - zero)
    have m := test p (a*r) 0 (by linear_combination a * norm + a*d * zero)
    have z : x 2 = 0 := (mul_eq_zero.mp (show d * x 2 = 0 from congrFun m 0)).resolve_left hd
    unfold B at zero
    simp [z, hf] at zero
    ext i
    fin_cases i
    · exact congrFun l 0
    · exact congrFun l 1
    · exact z
    · exact zero

end OMA.Aux_mo_134744

open OMA.Aux_mo_134744

theorem OMA.solution : type_of% @OMA.S_mo_134744.main := by
  refine ⟨?_, ?_, binary, splitting, glue, reduce, ?_⟩
  · intro K V _ _ _ _ Q h n
    exact h (Q.separatingLeft_of_anisotropic n)
  · intro K V _ _ _ _ _ Q dim h
    have ex := QuadraticForm.equivalent_weightedSumSquares_units_of_nondegenerate' Q h
    rw [dim] at ex
    obtain ⟨w, ⟨e⟩⟩ := ex
    refine ⟨w, ⟨e⟩, not_congr ⟨?_, ?_⟩⟩
    · intro n x hx
      exact e.symm.toLinearEquiv.map_eq_zero_iff.mp (n _ ((e.symm.map_app x).trans hx))
    · intro n x hx
      exact e.toLinearEquiv.map_eq_zero_iff.mp (n _ ((e.map_app x).trans hx))
  · intro K V _ _ _ Q v hv
    constructor
    · intro u
      rw [secantParam, sub_eq_add_neg, ← neg_smul, QuadraticMap.map_add Q,
        polar_smul_left, polar_smul_right, Q.map_smul, Q.map_smul, hv]
      simp only [smul_eq_mul]
      ring
    · intro u hu hn
      exact ⟨-polar Q v u, neg_ne_zero.mpr hn, by simp [secantParam, hu]⟩
