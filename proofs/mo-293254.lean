import OMAStatements.S_mo_293254
import Mathlib.Tactic

open Real OMA.S_mo_293254

namespace BergerProof

lemma circle (r a : ℝ) :
    (r * cos a)^2 + (r * sin a)^2 = r^2 := by
  linear_combination r^2 * sin_sq_add_cos_sq a

lemma unitMap (τ θ φ : ℝ) :
    let p := eulerMap τ θ φ
    p.1 ^ 2 + p.2.1 ^ 2 + p.2.2.1 ^ 2 + p.2.2.2 ^ 2 = 1 := by
  dsimp [eulerMap]
  rw [add_assoc (_ + _), circle, circle, add_comm, sin_sq_add_cos_sq]

lemma polar {r a : ℝ → ℝ} {u v t : ℝ} (hr : HasDerivAt r u t)
    (ha : HasDerivAt a v t) :
    ∃ x y : ℝ, HasDerivAt (fun s => r s * cos (a s)) x t ∧
      HasDerivAt (fun s => r s * sin (a s)) y t ∧
      x^2 + y^2 = u^2 + (r t)^2 * v^2 := by
  refine ⟨_, _, hr.mul ha.cos, hr.mul ha.sin, ?_⟩
  linear_combination (u^2 + (r t)^2 * v^2) * sin_sq_add_cos_sq (a t)

lemma bounds (a b c d x y z w : ℝ)
    (hp : a^2 + b^2 + c^2 + d^2 = 1) (hq : x^2 + y^2 + z^2 + w^2 = 1) :
    -1 ≤ a*x + b*y + c*z + d*w ∧ a*x + b*y + c*z + d*w ≤ 1 := by
  constructor
  · linarith [sq_nonneg (a+x), sq_nonneg (b+y), sq_nonneg (c+z), sq_nonneg (d+w)]
  · linarith [sq_nonneg (a-x), sq_nonneg (b-y), sq_nonneg (c-z), sq_nonneg (d-w)]

lemma lengthEq {a τ h c L : ℝ} (ha : 1 - a^2 ≠ 0)
    (hu : h^2 + a^2*c^2 = 4) (hv : (h^2 + a^4*c^2)*L^2 = 4*π^2)
    (ht : 2*π + (1-a^2)*c*L = τ) :
    L^2 = π^2 + a^2 / (4*(1-a^2)) * (2*π-τ)^2 := by
  rw [← ht, div_mul_eq_mul_div, ← sub_eq_iff_eq_add', eq_div_iff (by exact mul_ne_zero (by norm_num) ha)]
  linear_combination (1-a^2) * hv - (1-a^2)*L^2 * hu

lemma existsTilt {a τ : ℝ} (ha : 1 < a) (ht : τ ≤ 2*π) :
    (∃ h c L : ℝ, 0 < L ∧ h^2 + a^2*c^2 = 4 ∧
      (h^2 + a^4*c^2)*L^2 = 4*π^2 ∧ 2*π + (1-a^2)*c*L = τ) ↔
      2*π / a^2 ≤ τ := by
  have ha2 : 0 < a^2 := by positivity
  have hd : 0 < a^2-1 := by nlinarith
  rw [div_le_iff₀ ha2]
  constructor
  · rintro ⟨h,c,L,_,_,hv,rfl⟩
    have hb : a^2*c*L ≤ 2*π := by
      by_contra! hn
      nlinarith only [hv, sq_nonneg (h*L), mul_self_lt_mul_self (by positivity : 0 ≤ 2*π) hn]
    linarith only [mul_nonneg hd.le (sub_nonneg.mpr hb)]
  · intro hb
    let x := (2*π-τ)/(a^2-1)
    have hx : x*(a^2-1) = 2*π-τ := div_mul_cancel₀ _ hd.ne'
    have hx0 : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht) hd.le
    have hx1 : a^2*x ≤ 2*π := by
      apply le_of_mul_le_mul_right _ hd
      linarith only [hb, congrArg (fun z => a^2*z) hx]
    let y := √(4*π^2-a^4*x^2)
    have hy : y^2 + a^4*x^2 = 4*π^2 := by
      have hs : 0 ≤ 4*π^2-a^4*x^2 := by
        nlinarith only [mul_self_le_mul_self (mul_nonneg ha2.le hx0) hx1]
      unfold y
      rw [Real.sq_sqrt hs, sub_add_cancel]
    have hp : 0 < y^2 + a^2*x^2 := by
      rcases hx0.eq_or_lt with he | he
      · rw [← he] at hy ⊢
        nlinarith [pi_pos]
      · positivity
    let L := √(y^2 + a^2*x^2)/2
    have hl : 0 < L := by unfold L; positivity
    have hl2 : 4*L^2 = y^2 + a^2*x^2 := by
      unfold L
      rw [div_pow, Real.sq_sqrt hp.le]
      ring
    refine ⟨y/L,x/L,L,hl,?_,?_,?_⟩
    · field_simp
      linarith only [hl2]
    · field_simp
      linarith only [hy]
    · rw [mul_assoc, div_mul_cancel₀ _ hl.ne']
      linarith only [hx]

end BergerProof
open BergerProof

theorem OMA.solution : type_of% @OMA.S_mo_293254.main := by
  refine ⟨⟨unitMap, ?_, ?_⟩, ?_, ?_, fun _ _ ha ht => existsTilt ha ht, ?_⟩
  · intro τ θ φ t u v w ht hh hf
    have hr := hh.div_const 2
    obtain ⟨x,y,hx,hy,hxy⟩ := polar hr.cos ((ht.add hf).div_const 2)
    obtain ⟨z,k,hz,hk,hzk⟩ := polar hr.sin ((ht.sub hf).div_const 2)
    refine ⟨x,y,z,k,hx,hy,hz,hk,?_⟩
    rw [add_assoc (_ + _), hxy, hzk]
    change (-sin (θ t / 2) * (v/2))^2 + cos (θ t / 2)^2 * ((u+w)/2)^2 +
      ((cos (θ t / 2) * (v/2))^2 + sin (θ t / 2)^2 * ((u-w)/2)^2) = _
    have hc := Real.cos_two_mul (θ t / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
    unfold bergerQuad
    linear_combination ((v^2 + (u-w)^2)/4) * Real.sin_sq_add_cos_sq (θ t / 2)
      - (u*w/2) * hc - (w^2/4) * Real.sin_sq_add_cos_sq (θ t)
  · intro a b c d e f
    obtain ⟨hl,hu⟩ := bounds _ _ _ _ _ _ _ _ (unitMap a b c) (unitMap d e f)
    refine ⟨?_, hl, hu, Real.cos_arccos hl hu⟩
    dsimp [eulerMap]
    rw [show (d-a+(f-c))/2 = (d+f)/2 - (a+c)/2 by ring,
        show (d-a-(f-c))/2 = (d-f)/2 - (a-c)/2 by ring,
        Real.cos_sub, Real.cos_sub]
    ring
  · intro a θ u v w ha
    unfold bergerQuad
    let x := (u + cos θ*w)^2
    let y := v^2 + sin θ^2*w^2
    have hx : 0 ≤ x := sq_nonneg _
    have hy : 0 ≤ y := by unfold y; positivity
    have hz := mul_nonneg (sq_nonneg a) hx
    dsimp [x,y] at hx hy hz
    refine ⟨?_,?_,by linarith only [hz],?_⟩
    · rcases le_total a 1 with h | h
      · rw [min_eq_right h]
        linarith only [mul_le_mul_of_nonneg_right (show a^2 ≤ 1 by nlinarith) hy]
      · rw [min_eq_left h]
        linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ a^2 by nlinarith) hx]
    · rcases le_total a 1 with h | h
      · rw [max_eq_left h]
        linarith only [mul_le_mul_of_nonneg_right (show a^2 ≤ 1 by nlinarith) hx]
      · rw [max_eq_right h]
        linarith only [mul_le_mul_of_nonneg_right (show 1 ≤ a^2 by nlinarith) hy]
    · constructor
      · intro he
        have h : a^2 * (u + cos θ*w)^2 = 0 := by linarith only [he]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ ha.ne'))
      · intro he
        rw [he]
        ring
  · intro a τ h c L ha hb _ ht hl hu hv he
    have hd : 0 < 1-a^2 := by nlinarith
    have hs := lengthEq hd.ne' hu hv he
    refine ⟨by rw [← hs, Real.sqrt_sq hl.le], ?_⟩
    have hp : π ≤ L := by
      nlinarith only [hl, hs, pi_pos,
        show 0 ≤ a^2 / (4*(1-a^2)) * (2*π-τ)^2 by positivity]
    linarith [mul_le_mul_of_nonneg_left ht ha.le, mul_lt_mul_of_pos_right hb pi_pos]
  · intro a τ h c L ha ht hl hu hv he
    have hd : 0 < a^2-1 := by nlinarith
    have hs := lengthEq (by linarith : 1-a^2 ≠ 0) hu hv he
    rw [show 1-a^2 = -(a^2-1) by ring, mul_neg, div_neg_eq_neg_div,
        neg_mul, ← sub_eq_add_neg] at hs
    have hi : (a*τ/2)^2 - L^2 = (a^2*τ-2*π)^2 / (4*(a^2-1)) := by
      rw [hs]
      field_simp
      <;> ring
    have ht0 : 0 < τ := lt_of_lt_of_le (by positivity) ht
    have hp : 0 < a*τ/2 := by positivity
    refine ⟨by rw [← hs, Real.sqrt_sq hl.le], hi, ?_, ?_⟩
    · have hn : 0 ≤ (a*τ/2)^2 - L^2 := by rw [hi]; positivity
      nlinarith
    · intro hτ
      have hb : 0 < a^2*τ-2*π := by
        linarith only [(div_lt_iff₀ (by positivity : 0 < a^2)).mp hτ]
      have hn : 0 < (a*τ/2)^2 - L^2 := by rw [hi]; positivity
      nlinarith
