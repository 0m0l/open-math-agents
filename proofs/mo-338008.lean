import OMAStatements.S_mo_338008
import Mathlib

namespace OMA_H_S
open OMA.S_mo_338008

lemma root (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (h : 0 < A + B) : ∃ t : ℝ, 0 < t ∧ t^4*A + t^6*B = 1 := by
  set T := 1 + 1/(A+B) with hT
  have h1 : 1 ≤ T := by
    have : 0 ≤ 1/(A+B) := by positivity
    linarith
  have h2 : 1 ≤ T^4*A + T^6*B := by
    have a : T ≤ T^4 := le_self_pow₀ h1 (by norm_num)
    have b : T ≤ T^6 := le_self_pow₀ h1 (by norm_num)
    have c : T*(A+B) = A+B+1 := by rw [hT]; field_simp
    nlinarith [mul_le_mul_of_nonneg_right a hA, mul_le_mul_of_nonneg_right b hB]
  have := intermediate_value_Icc (f := fun t : ℝ => t^4*A + t^6*B) (a := 0) (b := T) (by linarith)
    (Continuous.continuousOn (by fun_prop))
  obtain ⟨t, ht, e⟩ := this (show (1:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num, h2⟩)
  refine ⟨t, lt_of_le_of_ne ht.1 ?_, e⟩
  rintro rfl
  norm_num at e

lemma uniq (A B r s : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hr : 0 < r) (hs : 0 < s)
    (e1 : r^4*A + r^6*B = 1) (e2 : s^4*A + s^6*B = 1) : r = s := by
  have key : ∀ r s : ℝ, 0 < r → r < s → r^4*A + r^6*B = 1 → s^4*A + s^6*B = 1 → False := by
    intro r s hr h e1 e2
    have a : r^4 < s^4 := pow_lt_pow_left₀ h hr.le (by norm_num)
    have b : r^6 < s^6 := pow_lt_pow_left₀ h hr.le (by norm_num)
    rcases hA.lt_or_eq with hA' | hA'
    · nlinarith [mul_lt_mul_of_pos_right a hA', mul_le_mul_of_nonneg_right b.le hB]
    · subst hA'
      have : 0 < B := by
        rcases hB.lt_or_eq with h | h
        · exact h
        · subst h; simp at e1
      nlinarith [mul_lt_mul_of_pos_right b this]
  rcases lt_trichotomy r s with h | h | h
  · exact (key r s hr h e1 e2).elim
  · exact h
  · exact (key s r hs h e2 e1).elim

lemma inv (t : ℝ) (p : ℂ × ℂ) (ht : 0 < t) : wScale t p ∈ cuspSet ↔ p ∈ cuspSet := by
  have h : (t:ℂ)^6 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 ht.ne')
  have a : ((t:ℂ)^3 * p.2)^2 = (t:ℂ)^6 * p.2^2 := by ring
  have b : ((t:ℂ)^2 * p.1)^3 = (t:ℂ)^6 * p.1^3 := by ring
  change ((t:ℂ)^3 * p.2)^2 = ((t:ℂ)^2 * p.1)^3 ↔ p.2^2 = p.1^3
  rw [a, b, mul_right_inj' h]

lemma nrm (t : ℝ) (p : ℂ × ℂ) (ht : 0 < t) :
    ‖(wScale t p).1‖^2 + ‖(wScale t p).2‖^2 = t^4 * ‖p.1‖^2 + t^6 * ‖p.2‖^2 := by
  simp only [wScale, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le]
  ring

lemma comp (s t : ℝ) (p : ℂ × ℂ) : wScale s (wScale t p) = wScale (s*t) p := by
  simp only [wScale, Complex.ofReal_mul]
  ext1 <;> ring

lemma one (p : ℂ × ℂ) : wScale 1 p = p := by simp [wScale]

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_338008.main := by
  refine ⟨⟨OMA_H_S.inv, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · let g : {p : ℂ × ℂ // p ∈ OMA.S_mo_338008.sphere3 ∧ p ∉ OMA.S_mo_338008.cuspSet} × {t : ℝ // 0 < t} →
        {p : ℂ × ℂ // p ∉ OMA.S_mo_338008.cuspSet} := fun q =>
      ⟨OMA.S_mo_338008.wScale q.2.1 q.1.1, fun h => q.1.2.2 ((OMA_H_S.inv _ _ q.2.2).1 h)⟩
    have gb : Function.Bijective g := by
      constructor
      · rintro ⟨⟨q, hq, hq'⟩, ⟨s, hs⟩⟩ ⟨⟨q', hr, hr'⟩, ⟨s', hs'⟩⟩ h
        have h : OMA.S_mo_338008.wScale s q = OMA.S_mo_338008.wScale s' q' := congrArg Subtype.val h
        have e : q = OMA.S_mo_338008.wScale (s⁻¹ * s') q' := by
          have := congrArg (OMA.S_mo_338008.wScale s⁻¹) h
          rwa [OMA_H_S.comp, OMA_H_S.comp, inv_mul_cancel₀ hs.ne', OMA_H_S.one] at this
        have hp : 0 < s⁻¹ * s' := mul_pos (inv_pos.2 hs) hs'
        have n := OMA_H_S.nrm _ q' hp
        rw [← e, hq] at n
        have r1 : s⁻¹ * s' = 1 := OMA_H_S.uniq (‖q'.1‖^2) (‖q'.2‖^2) _ _ (sq_nonneg _) (sq_nonneg _) hp one_pos n.symm
          (by simpa [OMA.S_mo_338008.sphere3] using hr)
        have ss : s = s' := by
          rw [inv_mul_eq_one₀ hs.ne'] at r1; exact r1
        rw [r1, OMA_H_S.one] at e
        subst e ss
        rfl
      · rintro ⟨p, hp⟩
        have pos : 0 < ‖p.1‖^2 + ‖p.2‖^2 := by
          by_contra h
          have a : ‖p.1‖^2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
          have b : ‖p.2‖^2 = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
          simp at a b
          apply hp
          change p.2^2 = p.1^3
          simp [a, b]
        obtain ⟨t, ht, e⟩ := OMA_H_S.root _ _ (sq_nonneg _) (sq_nonneg _) pos
        refine ⟨(⟨OMA.S_mo_338008.wScale t p, ?_, fun h => hp ((OMA_H_S.inv _ _ ht).1 h)⟩, ⟨t⁻¹, inv_pos.2 ht⟩), ?_⟩
        · change _ = (1:ℝ)
          rw [OMA_H_S.nrm _ _ ht, e]
        · apply Subtype.ext
          change OMA.S_mo_338008.wScale t⁻¹ (OMA.S_mo_338008.wScale t p) = p
          rw [OMA_H_S.comp, inv_mul_cancel₀ ht.ne', OMA_H_S.one]
    let E := Equiv.ofBijective g gb
    refine ⟨E.symm, E.symm.bijective, fun p => ?_⟩
    exact congrArg Subtype.val (E.apply_symm_apply p)
  · obtain ⟨a, ha, e⟩ := OMA_H_S.root 1 1 zero_le_one zero_le_one (by norm_num)
    refine ⟨a, ⟨ha, by simpa using e⟩, fun b hb => ?_⟩
    exact OMA_H_S.uniq 1 1 b a zero_le_one zero_le_one hb.1 ha (by simpa using hb.2) e
  · intro a ha e f
    have a0 : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    refine ⟨fun u => ⟨?_, ?_⟩, ?_, ?_⟩
    · change ((a:ℂ)^3 * u.1^3)^2 = ((a:ℂ)^2 * u.1^2)^3
      ring
    · change ‖(a:ℂ)^2 * u.1^2‖^2 + ‖(a:ℂ)^3 * u.1^3‖^2 = 1
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le, u.2]
      linear_combination e
    · intro u v h
      have h1 : (a:ℂ)^2 * u.1^2 = (a:ℂ)^2 * v.1^2 := congrArg Prod.fst h
      have h2 : (a:ℂ)^3 * u.1^3 = (a:ℂ)^3 * v.1^3 := congrArg Prod.snd h
      have k1 := mul_left_cancel₀ (pow_ne_zero 2 a0) h1
      have k2 := mul_left_cancel₀ (pow_ne_zero 3 a0) h2
      have v0 : v.1 ≠ 0 := by
        intro h0
        have := v.2
        rw [h0] at this; simp at this
      apply Subtype.ext
      apply mul_left_cancel₀ (pow_ne_zero 2 v0)
      linear_combination k2 - u.1 * k1
    · rintro ⟨x, y⟩ ⟨hc, hs⟩
      change y^2 = x^3 at hc
      change ‖x‖^2 + ‖y‖^2 = 1 at hs
      have hn : ‖y‖^2 = ‖x‖^3 := by rw [← norm_pow, hc, norm_pow]
      rw [hn] at hs
      have x0 : x ≠ 0 := by
        intro h; rw [h] at hs; simp at hs
      have bp : 0 < ‖x‖ := norm_pos_iff.2 x0
      have sb : Real.sqrt ‖x‖ ^ 2 = ‖x‖ := Real.sq_sqrt bp.le
      have ab : Real.sqrt ‖x‖ = a := by
        refine OMA_H_S.uniq 1 1 _ a zero_le_one zero_le_one (Real.sqrt_pos.2 bp) ha ?_ (by simpa using e)
        have p4 : Real.sqrt ‖x‖ ^ 4 = ‖x‖^2 := by
          rw [show 4 = 2*2 from rfl, pow_mul, sb]
        have p6 : Real.sqrt ‖x‖ ^ 6 = ‖x‖^3 := by
          rw [show 6 = 2*3 from rfl, pow_mul, sb]
        rw [p4, p6]; simpa using hs
      have nx : ‖x‖ = a^2 := by rw [← ab, sb]
      have ny : ‖y‖ = a^3 := by
        refine (pow_left_inj₀ (norm_nonneg _) (pow_nonneg ha.le _) two_ne_zero).1 ?_
        rw [hn, nx]; ring
      have nu : ‖y / (a * x)‖ = 1 := by
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le, nx, ny, div_eq_one_iff_eq (by positivity)]
        ring
      have u2 : (y / (a * x))^2 = x / (a:ℂ)^2 := by
        rw [div_pow, mul_pow, hc]; field_simp
      refine ⟨⟨_, nu⟩, ?_⟩
      change ((a:ℂ)^2 * (y / (a * x))^2, (a:ℂ)^3 * (y / (a * x))^3) = (x, y)
      rw [pow_succ (y / (a * x)) 2, u2]
      ext1
      · field_simp
      · change (a:ℂ)^3 * (x / (a:ℂ)^2 * (y / (a * x))) = y
        field_simp
  · rintro ⟨x, y⟩ h
    change y^2 = x^3 at h
    simp
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_338008.sig1, Matrix.det_fin_two]
    · simp [OMA.S_mo_338008.sig2, Matrix.det_fin_two]
    · decide
    · decide
  · intro G _ u v
    have a : (v⁻¹ * u) * (u⁻¹ * v^2) = v := by group
    have b : (u⁻¹ * v^2) * v = u⁻¹ * v^3 := by group
    constructor
    · intro h
      change _ ∧ _ ∧ _
      have c : (v⁻¹ * u) * (u⁻¹ * v^2) * (v⁻¹ * u) = u := by group
      refine ⟨?_, c, a⟩
      rw [c, mul_assoc, a, b, ← h]; group
    · intro h
      obtain ⟨h1, h2, h3⟩ := h
      rw [h2, mul_assoc, a, b] at h1
      calc u^2 = u * u := pow_two u
        _ = u * (u⁻¹ * v^3) := by rw [← h1]
        _ = v^3 := by group
  · norm_num
  · have s : (Real.sqrt 3)^2 = 3 := Real.sq_sqrt (by norm_num)
    set w := OMA.S_mo_338008.omegaShape with hw
    have h : w^2 - w + 1 = 0 := by
      apply Complex.ext
      · simp [hw, OMA.S_mo_338008.omegaShape, pow_two]; linear_combination (-1/4 : ℝ) * s
      · simp [hw, OMA.S_mo_338008.omegaShape, pow_two]; ring
    have m : w * (1 - w) = 1 := by linear_combination -h
    have c : w^3 = -1 := by linear_combination (w+1) * h
    have c6 : w^6 = 1 := by
      rw [show 6 = 3*2 from rfl, pow_mul, c]; norm_num
    have n1 : ‖w‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 6) (by norm_num)).1 ?_
      rw [← norm_pow, c6, norm_one]
    have i : (1 - w)⁻¹ = w := inv_eq_of_mul_eq_one_left m
    refine ⟨h, m, n1, ?_, ?_, c, c6, ?_⟩
    · have := congrArg norm m
      rwa [norm_mul, n1, one_mul, norm_one] at this
    · simp [hw, OMA.S_mo_338008.omegaShape]
    · rw [i, ← c6]; ring
