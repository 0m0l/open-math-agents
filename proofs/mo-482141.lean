import OMAStatements.S_mo_482141

open OMA.S_mo_482141

namespace OMA.P_mo_482141

lemma octic_form (c k : ℂ) :
    octic c k = 16 * (2 * k ^ 2 - 1) ^ 4 + c ^ 4 * k ^ 2 * (k ^ 2 - 1) := by
  unfold octic
  ring

lemma factorization (α c k t : ℂ) (hα : α ^ 4 = -1)
    (ht : t ^ 2 * (k ^ 2 - 1) = k ^ 2) :
    octic c k =
      (k ^ 2 - 1) ^ 4 * (hermiteQuartic (α * c) t * hermiteQuartic (α * c) (-t)) := by
  have hplus : (k ^ 2 - 1) * (1 + t ^ 2) = 2 * k ^ 2 - 1 := by
    linear_combination ht
  have hminus : (k ^ 2 - 1) * (1 - t ^ 2) = -1 := by
    linear_combination -ht
  symm
  calc
    _ = (k ^ 2 - 1) ^ 4 * (16 * (1 + t ^ 2) ^ 4 -
          α ^ 4 * c ^ 4 * t ^ 2 * (1 - t ^ 2) ^ 2) := by
      unfold hermiteQuartic
      ring
    _ = 16 * ((k ^ 2 - 1) * (1 + t ^ 2)) ^ 4 +
        c ^ 4 * (t ^ 2 * (k ^ 2 - 1)) *
          ((k ^ 2 - 1) * (1 - t ^ 2)) ^ 2 * (k ^ 2 - 1) := by
      rw [hα]
      ring
    _ = octic c k := by
      rw [hplus, ht, hminus, octic_form]
      ring

lemma elimination (α c k : ℂ) (hα : α ^ 4 = -1) :
    octic c k = 0 ↔
      ∃ t : ℂ, t ^ 2 * (k ^ 2 - 1) = k ^ 2 ∧ hermiteQuartic (α * c) t = 0 := by
  constructor
  · intro ho
    have hk : k ^ 2 - 1 ≠ 0 := by
      intro h
      have hk' : k ^ 2 = 1 := sub_eq_zero.mp h
      rw [octic_form, hk'] at ho
      norm_num at ho
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (k ^ 2 / (k ^ 2 - 1))
      (n := 2) (by norm_num)
    have hmul := (eq_div_iff hk).mp ht
    have hz := (mul_eq_zero.mp ((factorization α c k t hα hmul).symm.trans ho))
    rcases mul_eq_zero.mp (hz.resolve_left (pow_ne_zero _ hk)) with h | h
    · exact ⟨t, hmul, h⟩
    · exact ⟨-t, by simpa only [neg_sq] using hmul, h⟩
  · rintro ⟨t, ht, hq⟩
    rw [factorization α c k t hα ht, hq, zero_mul, mul_zero]

end OMA.P_mo_482141

theorem OMA.solution : type_of% @OMA.S_mo_482141.main := by
  intro α hα
  refine ⟨?_, ?_, fun c k t ht => OMA.P_mo_482141.factorization α c k t hα ht,
    fun c k => OMA.P_mo_482141.elimination α c k hα⟩
  · intro a b d k hd hk ha hb
    have hdiv : 1 / d ^ 8 = 1 + b ^ 8 := by linear_combination hb
    have hm := (div_eq_iff (pow_ne_zero _ hd)).mp hdiv
    linear_combination -hm - (b ^ 8 + 1) * hk - (b ^ 8 + 1) * ha
  · intro c y
    rw [mul_pow, pow_succ α 4, hα]
    ring
