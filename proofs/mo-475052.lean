import OMAStatements.S_mo_475052
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_475052 Finset

namespace X177w6A

theorem foldl_sum (f : ℕ → ℝ) (n : ℕ) (b : ℝ) :
    (List.range n).foldl (fun acc i => acc + f i) b = b + ∑ i ∈ range n, f i := by
  induction n generalizing b with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.foldl_append, ih]; simp [sum_range_succ]; ring

theorem poly1Eval_eq (d : ℕ) (a : ℕ → ℝ) (t : ℝ) :
    poly1Eval d a t = ∑ i ∈ range (d + 1), a i * t ^ i := by
  unfold poly1Eval; rw [foldl_sum]; simp

theorem poly2Eval_eq (d : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    poly2Eval d c x y = ∑ i ∈ range (d + 1), ∑ j ∈ range (d + 1), c i j * x ^ i * y ^ j := by
  unfold poly2Eval
  rw [foldl_sum]; simp only [zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [foldl_sum]; simp

theorem poly2Eval_swap (d : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    poly2Eval d c x y = poly2Eval d (fun i j => c j i) y x := by
  rw [poly2Eval_eq, poly2Eval_eq, sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem hasDerivAt_x (d : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    HasDerivAt (fun t => poly2Eval d c t y) (poly2Eval d (poly2DerivX d c) x y) x := by
  simp only [poly2Eval_eq]
  have h : ∀ i ∈ range (d + 1), HasDerivAt (fun t => ∑ j ∈ range (d + 1), c i j * t ^ i * y ^ j)
      (∑ j ∈ range (d + 1), c i j * ((i : ℝ) * x ^ (i - 1)) * y ^ j) x := by
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (((hasDerivAt_pow i x).const_mul (c i j)).mul_const (y ^ j))
  have h2 := HasDerivAt.fun_sum h
  refine h2.congr_deriv ?_
  rw [sum_range_succ', sum_range_succ (fun i => ∑ j ∈ range (d + 1), poly2DerivX d c i j * x ^ i * y ^ j)]
  have h0 : ∑ j ∈ range (d + 1), poly2DerivX d c d j * x ^ d * y ^ j = 0 := by
    simp [poly2DerivX]
  rw [h0]
  simp only [Nat.cast_zero, zero_mul, mul_zero, sum_const_zero, add_zero]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j _ => ?_
  have : i < d := by simpa using hi
  simp [poly2DerivX, this]; left; ring

theorem hasDerivAt_y (d : ℕ) (c : ℕ → ℕ → ℝ) (x y : ℝ) :
    HasDerivAt (fun t => poly2Eval d c x t) (poly2Eval d (poly2DerivY d c) x y) y := by
  have h := hasDerivAt_x d (fun i j => c j i) y x
  simp only [← poly2Eval_swap] at h
  convert h using 1
  rw [poly2Eval_swap]
  rfl


theorem part2_core (d : ℕ) (cF cG : ℕ → ℕ → ℝ) (v11 v12 v21 v22 w11 w12 w21 w22 : ℝ)
    (hc : isPolyConjugate d cF cG (linVF v11 v12 v21 v22) (linVF w11 w12 w21 w22)) :
    v11 + v22 = w11 + w22 ∧ v11 * v22 - v12 * v21 = w11 * w22 - w12 * w21 := by
  set p := poly2Eval d (poly2DerivX d cF) 0 0
  set q := poly2Eval d (poly2DerivY d cF) 0 0
  set r := poly2Eval d (poly2DerivX d cG) 0 0
  set s := poly2Eval d (poly2DerivY d cG) 0 0
  have hdet : p * s - q * r ≠ 0 := hc.1 0 0
  have hx : ∀ t : ℝ, _ := fun t => hc.2 t 0
  have hy : ∀ t : ℝ, _ := fun t => hc.2 0 t
  simp only [linVF] at hx hy
  have hid : HasDerivAt (fun t : ℝ => t) 1 0 := hasDerivAt_id' 0
  -- x direction
  have e1 : p * v11 + q * v21 = w11 * p + w12 * r := by
    have hL := ((hasDerivAt_x d (poly2DerivX d cF) 0 0).mul ((hid.const_mul v11).add_const (v12 * 0))).add
      ((hasDerivAt_x d (poly2DerivY d cF) 0 0).mul ((hid.const_mul v21).add_const (v22 * 0)))
    have hR := ((hasDerivAt_x d cF 0 0).const_mul w11).add ((hasDerivAt_x d cG 0 0).const_mul w12)
    have heq := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hx t).1))
    simp at heq; linarith
  have e2 : r * v11 + s * v21 = w21 * p + w22 * r := by
    have hL := ((hasDerivAt_x d (poly2DerivX d cG) 0 0).mul ((hid.const_mul v11).add_const (v12 * 0))).add
      ((hasDerivAt_x d (poly2DerivY d cG) 0 0).mul ((hid.const_mul v21).add_const (v22 * 0)))
    have hR := ((hasDerivAt_x d cF 0 0).const_mul w21).add ((hasDerivAt_x d cG 0 0).const_mul w22)
    have heq := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hx t).2))
    simp at heq; linarith
  have e3 : p * v12 + q * v22 = w11 * q + w12 * s := by
    have hL := ((hasDerivAt_y d (poly2DerivX d cF) 0 0).mul ((hid.const_mul v12).const_add (v11 * 0))).add
      ((hasDerivAt_y d (poly2DerivY d cF) 0 0).mul ((hid.const_mul v22).const_add (v21 * 0)))
    have hR := ((hasDerivAt_y d cF 0 0).const_mul w11).add ((hasDerivAt_y d cG 0 0).const_mul w12)
    have heq := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hy t).1))
    simp at heq; linarith
  have e4 : r * v12 + s * v22 = w21 * q + w22 * s := by
    have hL := ((hasDerivAt_y d (poly2DerivX d cG) 0 0).mul ((hid.const_mul v12).const_add (v11 * 0))).add
      ((hasDerivAt_y d (poly2DerivY d cG) 0 0).mul ((hid.const_mul v22).const_add (v21 * 0)))
    have hR := ((hasDerivAt_y d cF 0 0).const_mul w21).add ((hasDerivAt_y d cG 0 0).const_mul w22)
    have heq := hL.unique (hR.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hy t).2))
    simp at heq; linarith
  constructor
  · apply mul_left_cancel₀ hdet
    linear_combination s * e1 - q * e2 - r * e3 + p * e4
  · apply mul_left_cancel₀ hdet
    linear_combination (r * v12 + s * v22) * e1 + (w11 * p + w12 * r) * e4
      - (r * v11 + s * v21) * e3 - (w11 * q + w12 * s) * e2


theorem vanish (f g : ℝ → ℝ) (g' a b : ℝ) (k m : ℕ) (hf : ContinuousAt f 0)
    (hg : HasDerivAt g g' 0) (hg0 : g 0 = 0) (ha : a ≠ 0) (hkm : k < m)
    (h : ∀ t, f t * (a * t ^ k) = b * g t ^ m) : f 0 = 0 := by
  have hs : Filter.Tendsto (fun t => t⁻¹ * g t) (nhdsWithin 0 {0}ᶜ) (nhds g') := by
    have := hasDerivAt_iff_tendsto_slope.mp hg
    refine this.congr fun t => ?_
    simp [slope_def_field, hg0, div_eq_inv_mul]
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + k := ⟨m - k - 1, by omega⟩
  have hR : Filter.Tendsto (fun t => b / a * (t⁻¹ * g t) ^ (n + 1 + k) * t ^ (n + 1))
      (nhdsWithin 0 {0}ᶜ) (nhds (b / a * g' ^ (n + 1 + k) * 0 ^ (n + 1))) := by
    refine ((hs.pow _).const_mul _).mul ?_
    exact ((continuous_pow (n + 1)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [zero_pow (Nat.succ_ne_zero n), mul_zero] at hR
  have heq : (fun t => b / a * (t⁻¹ * g t) ^ (n + 1 + k) * t ^ (n + 1)) =ᶠ[nhdsWithin 0 {0}ᶜ] f := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t ≠ 0 := ht
    have := h t
    have key : b / a * (t⁻¹ * g t) ^ (n + 1 + k) * t ^ (n + 1) = b * g t ^ (n + 1 + k) / (a * t ^ k) := by
      rw [mul_pow, inv_pow, pow_add t (n + 1) k]
      field_simp
    rw [key, ← this]
    field_simp
  have hf' := hf.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  exact tendsto_nhds_unique hf' (hR.congr' heq)

theorem part5 (d₁ d₂ : ℕ) (h1 : 1 ≤ d₁) (h12 : d₁ < d₂) (D : ℕ) (cF cG : ℕ → ℕ → ℝ) :
    ¬ isPolyConjugate D cF cG (hamVF d₁) (hamVF d₂) := by
  intro hc
  have hk : 2 * d₁ - 1 ≠ 0 := by omega
  have hm : 2 * d₂ - 1 ≠ 0 := by omega
  have h0 := hc.2 0 0
  simp only [hamVF, zero_pow hk, mul_zero, neg_zero, add_zero] at h0
  have hd2 : ((2 * d₂ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd1 : ((2 * d₁ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hG0 : poly2Eval D cG 0 0 = 0 := by
    have := h0.1.symm
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd2
    · exact pow_eq_zero_iff hm |>.mp h
  have hF0 : poly2Eval D cF 0 0 = 0 := by
    have := h0.2.symm
    rw [neg_eq_zero] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd2
    · exact pow_eq_zero_iff hm |>.mp h
  have hFy := vanish (fun t => poly2Eval D (poly2DerivY D cF) t 0) (fun t => poly2Eval D cG t 0)
    _ (-((2 * d₁ : ℕ) : ℝ)) ((2 * d₂ : ℕ) : ℝ) (2 * d₁ - 1) (2 * d₂ - 1)
    (hasDerivAt_x D (poly2DerivY D cF) 0 0).continuousAt (hasDerivAt_x D cG 0 0) hG0
    (neg_ne_zero.mpr hd1) (by omega) (fun t => by
      have := (hc.2 t 0).1
      simp only [hamVF, zero_pow hk, mul_zero] at this
      linear_combination this)
  have hGy := vanish (fun t => poly2Eval D (poly2DerivY D cG) t 0) (fun t => poly2Eval D cF t 0)
    _ (-((2 * d₁ : ℕ) : ℝ)) (-((2 * d₂ : ℕ) : ℝ)) (2 * d₁ - 1) (2 * d₂ - 1)
    (hasDerivAt_x D (poly2DerivY D cG) 0 0).continuousAt (hasDerivAt_x D cF 0 0) hF0
    (neg_ne_zero.mpr hd1) (by omega) (fun t => by
      have := (hc.2 t 0).2
      simp only [hamVF, zero_pow hk, mul_zero] at this
      linear_combination this)
  have := hc.1 0 0
  rw [hFy, hGy] at this
  simp at this

theorem part1 : ((∀ (a b c : ℝ) (d : ℕ) (p : ℕ → ℝ), a ≠ 0 → b ≠ 0 →
        let E : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1 + poly1Eval d p z.2, b * z.2 + c)
        let Einv : ℝ × ℝ → ℝ × ℝ := fun w =>
          (a⁻¹ * (w.1 - poly1Eval d p (b⁻¹ * (w.2 - c))), b⁻¹ * (w.2 - c))
        (∀ z, Einv (E z) = z) ∧ (∀ w, E (Einv w) = w) ∧ a * b ≠ 0) ∧
      (∀ (a b c d e f : ℝ), a * d - b * c ≠ 0 →
        let Δ := a * d - b * c
        let A : ℝ × ℝ → ℝ × ℝ := fun z => (a * z.1 + b * z.2 + e, c * z.1 + d * z.2 + f)
        let Ainv : ℝ × ℝ → ℝ × ℝ := fun w =>
          ((d * (w.1 - e) - b * (w.2 - f)) / Δ, (-c * (w.1 - e) + a * (w.2 - f)) / Δ)
        (∀ z, Ainv (A z) = z) ∧ (∀ w, A (Ainv w) = w)) ∧
      (∀ (d : ℕ) (q : ℕ → ℝ) (y : ℝ),
        let p := fun i => -(poly1Antideriv q i)
        1 * poly1Eval d q y + poly1Eval d (poly1Deriv p) y = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c d p ha hb
    simp only
    refine ⟨fun z => ?_, fun w => ?_, mul_ne_zero ha hb⟩
    · have : b⁻¹ * (b * z.2 + c - c) = z.2 := by field_simp; ring
      rw [this]
      ext
      · simp only; field_simp; try ring
      · simp only
    · ext
      · simp only; field_simp; try ring
      · simp only; field_simp; try ring
  · intro a b c d e f h
    simp only
    refine ⟨fun z => ?_, fun w => ?_⟩
    · ext
      · simp only; rw [div_eq_iff h]; ring
      · simp only; rw [div_eq_iff h]; ring
    · ext
      · simp only; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_add' _ _ _ h, div_eq_iff h]; ring
      · simp only; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_add' _ _ _ h, div_eq_iff h]; ring
  · intro d q y
    simp only [one_mul, poly1Eval_eq, ← sum_add_distrib]
    refine sum_eq_zero fun i _ => ?_
    simp only [poly1Deriv, poly1Antideriv]
    have : ((i + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    field_simp
    ring

theorem part4 (d : ℕ) (hd : 1 ≤ d) :
      (∀ x y : ℝ,
        ((2 * d : ℕ) * x ^ (2 * d - 1)) * (hamVF d (x, y)).1 +
          ((2 * d : ℕ) * y ^ (2 * d - 1)) * (hamVF d (x, y)).2 = 0) ∧
      (∀ x y : ℝ, x ^ (2 * d) ≤ hamPoly d (x, y) ∧ y ^ (2 * d) ≤ hamPoly d (x, y)) ∧
      (∀ x y : ℝ, hamVF d (x, y) = (0, 0) ↔ x = 0 ∧ y = 0) := by
  have hk : 2 * d - 1 ≠ 0 := by omega
  have hd1 : ((2 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · simp only [hamVF]; ring
  · have ex : 0 ≤ x ^ (2 * d) := by rw [pow_mul]; positivity
    have ey : 0 ≤ y ^ (2 * d) := by rw [pow_mul]; positivity
    simp only [hamPoly]; constructor <;> linarith
  · simp only [hamVF, Prod.mk.injEq, neg_eq_zero, mul_eq_zero, hd1, false_or,
      pow_eq_zero_iff hk]
    tauto

end X177w6A

theorem OMA.solution : type_of% @OMA.S_mo_475052.main := by
  refine ⟨X177w6A.part1, fun d cF cG v11 v12 v21 v22 w11 w12 w21 w22 hc _ _ =>
    X177w6A.part2_core d cF cG v11 v12 v21 v22 w11 w12 w21 w22 hc, ⟨?_, ?_, ?_⟩,
    X177w6A.part4, fun d₁ d₂ h1 h12 D cF cG => X177w6A.part5 d₁ d₂ h1 h12 D cF cG⟩
  · intro x y
    simp
  · intro d cF cG hc
    have := X177w6A.part2_core d cF cG _ _ _ _ _ _ _ _ hc
    norm_num at this
  · intro lam mu hl hm hne d cF cG hc
    have := (X177w6A.part2_core d cF cG _ _ _ _ _ _ _ _ hc).2
    have h2 : lam * lam = mu * mu := by linarith
    have : lam = mu := by nlinarith
    exact hne this
