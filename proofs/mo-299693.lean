import OMAStatements.S_mo_299693
import Mathlib

open Filter OMA.S_mo_299693

namespace OMA_H_S

lemma scal (d : ℕ) (f : (Fin d → ℝ) → ℝ) (y : Fin d → ℝ) (i : Fin d) (c ε : ℝ) :
    pDeriv d i (fun x => c * f (ε • x)) y = c * ε * pDeriv d i f (ε • y) := by
  unfold pDeriv
  have h : (fun s => c * f (ε • Function.update y i s))
      = fun s => c * (fun t => f (Function.update (ε • y) i t)) (ε * s) := by
    funext s
    have : ε • Function.update y i s = Function.update (ε • y) i (ε * s) := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · simp [Function.update_of_ne hk]
    rw [this]
  rw [h, deriv_const_mul_field, deriv_comp_mul_left ε (fun t => f (Function.update (ε • y) i t))]
  simp [mul_assoc]

lemma sgn (m : ℕ) (a : Fin (2*m)) : simonsSign m a ^ 2 = 1 := by
  unfold simonsSign; split <;> norm_num

lemma sumsgn (m : ℕ) : ∑ a : Fin (2*m), simonsSign m a = 0 := by
  have h : 2 * m = m + m := by omega
  unfold simonsSign
  rw [← Equiv.sum_comp (finCongr h.symm), Fin.sum_univ_add]
  simp

lemma cone (m : ℕ) (z : Fin (2 * m) → ℝ) (hz : z ≠ 0) (hc : ∑ a, simonsSign m a * (z a) ^ 2 = 0) :
    (normSq (2 * m) (simonsNu m z) = 1) ∧ (∑ a, z a * simonsNu m z a = 0) ∧ (∀ a b, simonsA m z a b = simonsA m z b a) ∧ (∀ b, ∑ a, simonsA m z a b * simonsNu m z a = 0) ∧ (∀ b, ∑ a, simonsA m z a b * z a = 0) ∧ (∑ a, simonsA m z a a = 0) ∧ (∑ a, ∑ b, (simonsA m z a b) ^ 2 = 2 * ((m : ℝ) - 1) / normSq (2 * m) z) := by
  have hr2 : ∑ a, (z a)^2 = normSq (2*m) z := rfl
  have hpos : 0 < normSq (2*m) z := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
      have : z i ≠ 0 := hi
      positivity⟩
  set R := normSq (2*m) z with hR
  set r := Real.sqrt R with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hpos
  have hrr : r^2 = R := Real.sq_sqrt hpos.le
  have hA : ∀ a b, simonsA m z a b = ((if a = b then simonsSign m b * R else 0) -
      (simonsSign m a + simonsSign m b) * z a * z b) / r ^ 3 := fun a b => rfl
  have hnu : ∀ a, simonsNu m z a = simonsSign m a * z a / r := fun a => rfl
  have k1 : ∀ b, ∑ a, simonsA m z a b * z a = 0 := by
    intro b
    have e : ∀ a, simonsA m z a b * z a = ((if a = b then simonsSign m b * R * z a else 0)
        - z b / 1 * (simonsSign m a * z a ^2) - simonsSign m b * z b * z a ^2) / r^3 := by
      intro a; rw [hA]; split <;> ring
    simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, hc, hr2]
    ring
  have k2 : ∀ b, ∑ a, simonsA m z a b * simonsNu m z a = 0 := by
    intro b
    have e : ∀ a, simonsA m z a b * simonsNu m z a = ((if a = b then simonsSign m b ^2 * R * z a else 0)
        - z b * z a ^2 - simonsSign m b * z b * (simonsSign m a * z a ^2)) / r^4 := by
      intro a; rw [hA, hnu]
      split
      · subst a
        linear_combination (-(z b^3) / r^4) * sgn m b
      · linear_combination (-(z b * z a^2) / r^4) * sgn m a
    simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true, hc, hr2, sgn]
    ring
  refine ⟨?_, ?_, ?_, k2, k1, ?_, ?_⟩
  · have e : ∀ a, simonsNu m z a ^ 2 = z a ^2 / r^2 := by
      intro a; rw [hnu, div_pow, mul_pow, sgn, one_mul]
    unfold normSq
    simp only [e, ← Finset.sum_div, hr2, hrr]
    exact div_self hpos.ne'
  · have e : ∀ a, z a * simonsNu m z a = simonsSign m a * z a ^2 / r := by
      intro a; rw [hnu]; ring
    simp only [e, ← Finset.sum_div, hc, zero_div]
  · intro a b
    rw [hA, hA]
    by_cases h : a = b
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]; ring
  · have e : ∀ a, simonsA m z a a = (R * simonsSign m a - 2 * (simonsSign m a * z a^2)) / r^3 := by
      intro a; rw [hA, if_pos rfl]; ring
    simp only [e, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, sumsgn, hc]
    ring
  · have e : ∀ a b, simonsA m z a b ^2 = ((if a = b then R^2 - 4 * R * z b^2 else 0)
        + 2 * z a^2 * z b^2 + 2 * (simonsSign m a * z a^2) * (simonsSign m b * z b^2)) / r^6 := by
      intro a b; rw [hA, div_pow, ← pow_mul]
      congr 1
      split
      · subst a
        linear_combination (R^2 - 4 * R * z b^2 + 4 * z b^4 - 2 * z b^4) * sgn m b
      · linear_combination (z a^2 * z b^2) * sgn m a + (z a^2 * z b^2) * sgn m b - 2 * 0 * sgn m a
    have inner : ∀ a, ∑ b, simonsA m z a b ^2 = (R^2 - 4 * R * z a^2 + 2 * z a^2 * R) / r^6 := by
      intro a
      simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, if_true, hc, hr2]
      ring
    have h6 : r^6 = R^3 := by rw [← hrr]; ring
    simp only [inner, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hr2, h6, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_299693.main := by
  refine ⟨?_, ?_⟩
  · intro d u y i j ε C hε
    dsimp only
    set uε := fun x => ε⁻¹ * u (ε • x) with huε
    have h1 : ∀ (k : Fin d) (x), pDeriv d k uε x = pDeriv d k u (ε • x) := by
      intro k x
      have := OMA_H_S.scal d u x k ε⁻¹ ε
      rw [inv_mul_cancel₀ hε.ne', one_mul] at this
      exact this
    have h2 : ∀ (a b : Fin d), pDeriv d a (pDeriv d b uε) y = ε * pDeriv d a (pDeriv d b u) (ε • y) := by
      intro a b
      have e : pDeriv d b uε = fun x => 1 * pDeriv d b u (ε • x) := by
        funext x; rw [h1, one_mul]
      rw [e, OMA_H_S.scal, one_mul]
    refine ⟨⟨h1 i y, h2 i j, ?_⟩, ?_⟩
    · intro hC
      simp only [h2, mul_pow, ← Finset.mul_sum]
      rw [mul_comm (C^2)]
      exact mul_le_mul_of_nonneg_left hC (sq_nonneg _)
    · intro hom
      have key : ∀ δ : ℝ, 0 < δ → pDeriv d i (pDeriv d j u) (δ • y) = δ⁻¹ * pDeriv d i (pDeriv d j u) y := by
        intro δ hδ
        have e : pDeriv d j u = fun x => 1 * pDeriv d j u (δ • x) := by
          funext x
          have := OMA_H_S.scal d u x j δ⁻¹ δ
          rw [inv_mul_cancel₀ hδ.ne', one_mul] at this
          have e2 : (fun x => δ⁻¹ * u (δ • x)) = u := by
            funext w; rw [hom δ hδ, inv_mul_cancel_left₀ hδ.ne']
          rw [e2] at this
          rw [one_mul]; exact this
        have := OMA_H_S.scal d (pDeriv d j u) y i 1 δ
        rw [← e, one_mul] at this
        rw [this, inv_mul_cancel_left₀ hδ.ne']
      refine ⟨key ε hε, fun hne => ?_⟩
      have : Tendsto (fun δ : ℝ => δ⁻¹ * |pDeriv d i (pDeriv d j u) y|) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        Tendsto.atTop_mul_const (abs_pos.2 hne) tendsto_inv_nhdsGT_zero
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      rw [key δ hδ, abs_mul, abs_of_pos (inv_pos.2 (Set.mem_Ioi.1 hδ))]
  · intro m z hm hz hc
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := OMA_H_S.cone m z hz hc
    refine ⟨a1, a2, a3, a4, a5, a6, a7, ?_⟩
    have hpos : 0 < normSq (2*m) z := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hz
      exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by
        have : z i ≠ 0 := hi
        positivity⟩
    have hm' : (0:ℝ) < 2 * ((m:ℝ) - 1) := by
      have : (2:ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have : Tendsto (fun δ : ℝ => (δ⁻¹)^2 * (2 * ((m:ℝ) - 1) / normSq (2*m) z)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
      Tendsto.atTop_mul_const (div_pos hm' hpos) ((tendsto_pow_atTop two_ne_zero).comp tendsto_inv_nhdsGT_zero)
    refine this.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : δ ≠ 0 := (Set.mem_Ioi.1 hδ).ne'
    have hz' : δ • z ≠ 0 := smul_ne_zero hδ0 hz
    have hc' : ∑ a, simonsSign m a * ((δ • z) a) ^ 2 = 0 := by
      have e : ∀ a, simonsSign m a * ((δ • z) a) ^ 2 = δ^2 * (simonsSign m a * z a^2) := by
        intro a; simp only [Pi.smul_apply, smul_eq_mul]; ring
      simp only [e, ← Finset.mul_sum, hc, mul_zero]
    have hn : normSq (2*m) (δ • z) = δ^2 * normSq (2*m) z := by
      unfold normSq
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [(OMA_H_S.cone m (δ • z) hz' hc').2.2.2.2.2.2, hn]
    field_simp
