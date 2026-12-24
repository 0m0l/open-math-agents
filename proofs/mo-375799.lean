import OMAStatements.S_mo_375799
import Mathlib

namespace OMA_H_S
open MeasureTheory

lemma scaleInt (n : ℕ) (g : (Fin n → ℝ) → ℝ) (lam : ℝ) (h : 0 < lam) :
    (∫ x : Fin n → ℝ, g (lam • x)) = lam ^ (-(n:ℝ)) * ∫ y, g y := by
  rw [Measure.integral_comp_smul_of_nonneg volume g lam (hR := h.le)]
  simp [Real.rpow_neg h.le]

lemma fd (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (Fin n → ℝ) → F) (lam : ℝ) (h : lam ≠ 0) (x : Fin n → ℝ) :
    fderiv ℝ (fun y => f (lam • y)) x = lam • fderiv ℝ f (lam • x) := by
  let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 lam h)
  have := e.comp_right_fderiv (f := f) (x := x)
  have he : (e : (Fin n → ℝ) → (Fin n → ℝ)) = fun y => lam • y := rfl
  rw [he] at this
  change fderiv ℝ (f ∘ fun y => lam • y) x = _
  rw [this]
  ext v
  have : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v = lam • v := rfl
  simp [this]

lemma normScale (n : ℕ) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : (Fin n → ℝ) → F) (lam c p k : ℝ) (h : 0 < lam) (hp : 0 < p) :
    (∫ x : Fin n → ℝ, ‖(lam ^ k) • g (lam • x)‖ ^ p) ^ (1/p) =
      lam ^ (k - (n:ℝ)/p) * (∫ y, ‖g y‖ ^ p) ^ (1/p) := by
  have hk : 0 < lam ^ k := Real.rpow_pos_of_pos h _
  have e : ∀ x : Fin n → ℝ, ‖(lam ^ k) • g (lam • x)‖ ^ p = lam ^ (k*p) * ‖g (lam • x)‖ ^ p := by
    intro x
    rw [norm_smul, Real.norm_of_nonneg hk.le, Real.mul_rpow hk.le (norm_nonneg _), ← Real.rpow_mul h.le]
  simp_rw [e]
  rw [integral_const_mul, scaleInt n (fun y => ‖g y‖ ^ p) lam h, ← mul_assoc, ← Real.rpow_add h,
    Real.mul_rpow (Real.rpow_nonneg h.le _) (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul h.le]
  congr 2
  field_simp
  ring

lemma expo (a b K M : ℝ) (hK : 0 < K) (hM : 0 < M) (H : ∀ lam : ℝ, 1 ≤ lam → K * lam ^ a ≤ M * lam ^ b) : a ≤ b := by
  by_contra hc
  push Not at hc
  have t := (tendsto_rpow_atTop (sub_pos.2 hc)).eventually_gt_atTop (M/K)
  obtain ⟨l, hl, hl1⟩ := (t.and (Filter.eventually_ge_atTop 1)).exists
  have l0 : 0 < l := by linarith
  have := H l hl1
  rw [div_lt_iff₀ hK] at hl
  have e : l ^ a = l ^ (a-b) * l ^ b := by rw [← Real.rpow_add l0]; ring_nf
  rw [e] at this
  have := mul_lt_mul_of_pos_right hl (Real.rpow_pos_of_pos l0 b)
  nlinarith

lemma rhs (lam C A2 A3 s t eps theta : ℝ) (h : 0 < lam) (h2 : 0 < A2) (h3 : 0 < A3) :
    C * (A2 * lam ^ s) ^ theta * (A3 * lam ^ eps) ^ (1 - theta) =
      (C * A2 ^ theta * A3 ^ (1-theta)) * lam ^ (s * theta + eps * (1-theta)) := by
  rw [Real.mul_rpow h2.le (Real.rpow_nonneg h.le _), Real.mul_rpow h3.le (Real.rpow_nonneg h.le _),
    ← Real.rpow_mul h.le, ← Real.rpow_mul h.le, Real.rpow_add h]
  ring

end OMA_H_S

open MeasureTheory OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_375799.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n a u t x lam hl _ _ _ heq
    have h1 : deriv (fun s => u (lam ^ 2 * s) (lam • x)) t = lam^2 * deriv (fun s => u s (lam • x)) (lam ^ 2 * t) := by
      have := deriv_comp_mul_left (lam^2) (fun s => u s (lam • x)) t
      simpa using this
    rw [h1, heq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have up : ∀ (y : Fin n → ℝ) (w : ℝ), lam • Function.update y i w = Function.update (lam • y) i (lam * w) := by
      intro y w
      funext j
      simp only [Pi.smul_apply, Function.update_apply, smul_eq_mul]
      split_ifs <;> rfl
    have up2 : ∀ w r : ℝ, lam • Function.update (Function.update x i w) i r
        = Function.update (Function.update (lam • x) i (lam * w)) i (lam * r) := by
      intro w r
      rw [up, up]
    simp_rw [up2, up x]
    set G := fun w => a (u (lam ^ 2 * t) (Function.update (lam • x) i w)) *
            deriv (fun r => u (lam ^ 2 * t) (Function.update (Function.update (lam • x) i w) i r)) w with hG
    have : (fun w => a (u (lam ^ 2 * t) (Function.update (lam • x) i (lam * w))) *
        deriv (fun r => u (lam ^ 2 * t) (Function.update (Function.update (lam • x) i (lam * w)) i (lam * r))) w)
        = fun w => lam * G (lam * w) := by
      funext w
      have := deriv_comp_mul_left lam (fun r => u (lam ^ 2 * t) (Function.update (Function.update (lam • x) i (lam * w)) i r)) w
      rw [this, smul_eq_mul, hG]
      ring
    rw [this, deriv_const_mul_field, deriv_comp_mul_left lam G (x i), smul_eq_mul]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · intro n eps q hn he he1 hq
    let i0 : Fin n := ⟨0, hn⟩
    refine ⟨fun x => Real.sin (x i0), ?_, ?_, ?_, ?_⟩
    · refine ⟨0, fun _ => Real.pi/2, ?_⟩
      simp
    · intro x; exact Real.abs_sin_le_one _
    · intro x y
      have d : |x i0 - y i0| ≤ dist x y := by
        rw [← Real.dist_eq]; exact dist_le_pi_dist x y i0
      have l1 : |Real.sin (x i0) - Real.sin (y i0)| ≤ dist x y := by
        have := Real.lipschitzWith_sin.dist_le_mul (x i0) (y i0)
        simp [Real.dist_eq] at this
        exact this.trans d
      have l2 : |Real.sin (x i0) - Real.sin (y i0)| ≤ 2 := by
        have a := Real.abs_sin_le_one (x i0)
        have b := Real.abs_sin_le_one (y i0)
        have := abs_sub (Real.sin (x i0)) (Real.sin (y i0))
        linarith
      have hd : 0 ≤ dist x y := dist_nonneg
      have hp : 0 ≤ dist x y ^ eps := Real.rpow_nonneg hd _
      rcases le_or_gt (dist x y) 1 with h | h
      · have : dist x y ≤ dist x y ^ eps := by
          rcases hd.lt_or_eq with h0 | h0
          · have := Real.rpow_le_rpow_of_exponent_ge h0 h he1.le
            simpa using this
          · rw [← h0, Real.zero_rpow he.ne']
        linarith
      · have := Real.one_le_rpow h.le he.le
        linarith
    · intro hm
      have q0 : ENNReal.ofReal q ≠ 0 := by simp; linarith
      have hi := hm.integrable_norm_rpow q0 ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal (by linarith)] at hi
      have hfin := hi.measure_ge_lt_top (ε := (1/2:ℝ)^q) (by positivity)
      let I : ℕ → Set ℝ := fun k => Set.Icc (Real.pi/6 + k * (2*Real.pi)) (Real.pi/2 + k * (2*Real.pi))
      let B : ℕ → Set (Fin n → ℝ) := fun k => Set.pi Set.univ (fun j => if j = i0 then I k else Set.Icc 0 1)
      let c : ENNReal := ENNReal.ofReal (Real.pi/3)
      have vol : ∀ k, volume (B k) = c := by
        intro k
        simp only [B, volume_pi_pi]
        rw [Finset.prod_eq_single i0]
        · simp only [if_true, I, Real.volume_Icc, c]
          congr 1; ring
        · intro j _ hj; simp [hj]
        · simp
      have disj : Pairwise (Function.onFun Disjoint B) := by
        intro a b hab
        rw [Function.onFun, Set.disjoint_left]
        intro z za zb
        have h1 := za i0 (Set.mem_univ _)
        have h2 := zb i0 (Set.mem_univ _)
        simp only [if_true, I, Set.mem_Icc] at h1 h2
        have pp := Real.pi_pos
        rcases lt_or_gt_of_ne hab with h | h
        · have : (a:ℝ) + 1 ≤ b := by exact_mod_cast h
          nlinarith [h1.2, h2.1]
        · have : (b:ℝ) + 1 ≤ a := by exact_mod_cast h
          nlinarith [h2.2, h1.1]
      have sub : (⋃ k, B k) ⊆ {z | (1/2:ℝ)^q ≤ ‖Real.sin (z i0)‖ ^ q} := by
        intro z hz
        obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hz
        have h1 := hk i0 (Set.mem_univ _)
        simp only [if_true, I, Set.mem_Icc] at h1
        have pp := Real.pi_pos
        have s : 1/2 ≤ Real.sin (z i0) := by
          have e : Real.sin (z i0) = Real.sin (z i0 - k * (2*Real.pi)) := (Real.sin_sub_nat_mul_two_pi _ _).symm
          rw [e, ← Real.sin_pi_div_six]
          apply Real.sin_le_sin_of_le_of_le_pi_div_two
          · linarith
          · linarith [h1.2]
          · linarith [h1.1]
        rw [Set.mem_setOf_eq]
        apply Real.rpow_le_rpow (by norm_num) _ (by linarith)
        rw [Real.norm_eq_abs]; exact s.trans (le_abs_self _)
      have := (measure_mono (μ := volume) sub).trans_lt hfin
      rw [measure_iUnion disj (fun k => MeasurableSet.univ_pi fun j => by
        split_ifs <;> exact measurableSet_Icc)] at this
      simp only [vol] at this
      rw [ENNReal.tsum_const_eq_top_of_ne_zero] at this
      · exact lt_irrefl _ this
      · simp [c, Real.pi_pos]
  · intro n f r lam h
    exact scaleInt n (fun y => |f y| ^ r) lam h
  · intro n f p lam hp h
    have e1 : ∀ x, fderiv ℝ (fun y => f (lam • y)) x = (lam ^ (1:ℝ)) • fderiv ℝ f (lam • x) := by
      intro x; rw [Real.rpow_one]; exact fd n f lam h.ne' x
    have e2 : ∀ x, fderiv ℝ (fderiv ℝ (fun y => f (lam • y))) x = (lam ^ (2:ℝ)) • fderiv ℝ (fderiv ℝ f) (lam • x) := by
      intro x
      have : fderiv ℝ (fun y => f (lam • y)) = lam • fun x => fderiv ℝ f (lam • x) := by
        funext y; exact fd n f lam h.ne' y
      let e : ((Fin n → ℝ) →L[ℝ] ℝ) ≃L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ) := ContinuousLinearEquiv.smulLeft (Units.mk0 lam h.ne')
      have ce : fderiv ℝ (lam • fun x => fderiv ℝ f (lam • x)) x = lam • fderiv ℝ (fun x => fderiv ℝ f (lam • x)) x := by
        have := e.comp_fderiv (f := fun x => fderiv ℝ f (lam • x)) (x := x)
        exact this
      rw [this, ce, fd n (fderiv ℝ f) lam h.ne' x, smul_smul, Real.rpow_two, sq]
    constructor
    · simp_rw [e1]
      exact normScale n (fderiv ℝ f) lam 0 (2*p) 1 h (by linarith)
    · simp_rw [e2]
      exact normScale n (fderiv ℝ (fderiv ℝ f)) lam 0 p 2 h hp
  · intro n p theta eps C A1 A2 A3 hp hC h1 h2 h3 H
    have K : 0 < C * A2 ^ theta * A3 ^ (1-theta) := by
      have := Real.rpow_pos_of_pos h2 theta
      have := Real.rpow_pos_of_pos h3 (1-theta)
      positivity
    set a := 1 - (n:ℝ)/(2*p) with ha
    set b := (2 - (n:ℝ)/p) * theta + eps * (1-theta) with hb
    have H' : ∀ l : ℝ, 0 < l → A1 * l ^ a ≤ (C * A2 ^ theta * A3 ^ (1-theta)) * l ^ b := by
      intro l hl
      have := H l hl
      rwa [rhs l C A2 A3 _ 0 eps theta hl h2 h3] at this
    have u : a ≤ b := expo a b A1 _ h1 K (fun l hl => H' l (by linarith))
    have v : -a ≤ -b := by
      apply expo (-a) (-b) A1 _ h1 K
      intro l hl
      have := H' l⁻¹ (inv_pos.2 (by linarith))
      have l0 : (0:ℝ) ≤ l := by linarith
      rwa [Real.inv_rpow l0, Real.inv_rpow l0, ← Real.rpow_neg l0, ← Real.rpow_neg l0] at this
    have ab : a = b := by linarith
    have ea : a = (2 - (n:ℝ)/p)/2 := by rw [ha]; field_simp
    have main : (1 / 2 - theta) * (2 - (n : ℝ) / p) = (1 - theta) * eps := by
      rw [ea, hb] at ab; linear_combination ab
    refine ⟨main, fun hn t0 t1 => ?_⟩
    have s : 0 < 2 - (n:ℝ)/p := by
      have : (n:ℝ)/p < 2 := by rw [div_lt_iff₀ hp]; linarith
      linarith
    have t : 0 < 1 - theta := by linarith
    constructor
    · constructor
      · intro ht
        rw [ht] at main
        norm_num at main
        exact main
      · intro he
        rw [he, mul_zero] at main
        rcases mul_eq_zero.1 main with h | h
        · linarith
        · linarith
    · constructor
      · intro ht
        have : 0 < (1 - theta) * eps := by rw [← main]; exact mul_pos (by linarith) s
        exact pos_of_mul_pos_right this t.le
      · intro he
        have : 0 < (1/2 - theta) * (2 - (n:ℝ)/p) := by rw [main]; exact mul_pos t he
        have := pos_of_mul_pos_left this s.le
        linarith
  · intro n p theta eps C A1 A2 A3 A4 hn t0 t1 he hC h1 h2 h3 h4 H
    have p0 : 0 < p := lt_of_le_of_lt (by positivity) hn
    have s : 0 < 2 - (n:ℝ)/p := by
      have : (n:ℝ)/p < 2 := by rw [div_lt_iff₀ p0]; linarith
      linarith
    have t : 0 < 1 - theta := by linarith
    have ea : 1 - (n:ℝ)/(2*p) = (2 - (n:ℝ)/p)/2 := by field_simp
    have A : 0 < A4 + A3 := by linarith
    have K : ∀ B : ℝ, 0 < B → 0 < C * A2 ^ theta * B ^ (1-theta) := by
      intro B hB
      have := Real.rpow_pos_of_pos h2 theta
      have := Real.rpow_pos_of_pos hB (1-theta)
      positivity
    have u : 1 - (n:ℝ)/(2*p) ≤ (2 - (n:ℝ)/p) * theta + eps * (1-theta) := by
      apply expo _ _ A1 _ h1 (K _ A)
      intro l hl
      have l0 : 0 < l := by linarith
      refine (H l l0).trans ?_
      rw [← rhs l C A2 (A4+A3) _ 0 eps theta l0 h2 A]
      have : 1 ≤ l ^ eps := Real.one_le_rpow hl he
      have : A4 + A3 * l ^ eps ≤ (A4+A3) * l^eps := by nlinarith
      have := Real.rpow_le_rpow (by positivity) this t.le
      have := Real.rpow_pos_of_pos l0 (2 - (n:ℝ)/p)
      gcongr
    have v : -(1 - (n:ℝ)/(2*p)) ≤ -((2 - (n:ℝ)/p) * theta) := by
      apply expo _ _ A1 _ h1 (K _ A)
      intro l hl
      have l0 : 0 < l := by linarith
      have li : 0 < l⁻¹ := inv_pos.2 l0
      have key := H l⁻¹ li
      have : (l⁻¹) ^ eps ≤ 1 := Real.rpow_le_one li.le (inv_le_one_of_one_le₀ hl) he
      have le1 : A4 + A3 * (l⁻¹) ^ eps ≤ A4 + A3 := by nlinarith
      have le2 := Real.rpow_le_rpow (by have := Real.rpow_nonneg li.le eps; positivity) le1 t.le
      have key2 : A1 * l⁻¹ ^ (1 - (n:ℝ)/(2*p)) ≤ C * (A2 * l⁻¹ ^ (2 - (n:ℝ)/p)) ^ theta * (A4+A3) ^ (1-theta) := by
        refine key.trans ?_
        have := Real.rpow_pos_of_pos li (2 - (n:ℝ)/p)
        gcongr
      have e : C * (A2 * l⁻¹ ^ (2 - (n:ℝ)/p)) ^ theta * (A4+A3) ^ (1-theta)
          = (C * A2 ^ theta * (A4+A3) ^ (1-theta)) * l ^ (-((2 - (n:ℝ)/p) * theta)) := by
        rw [Real.mul_rpow h2.le (Real.rpow_nonneg li.le _), ← Real.rpow_mul li.le, Real.inv_rpow l0.le, ← Real.rpow_neg l0.le]
        ring
      rw [e, Real.inv_rpow l0.le, ← Real.rpow_neg l0.le] at key2
      exact key2
    rw [ea] at u v
    constructor
    · by_contra hc
      push Not at hc
      nlinarith [mul_pos (sub_pos.2 hc) s]
    · nlinarith
