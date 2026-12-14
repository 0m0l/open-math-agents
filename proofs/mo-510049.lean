import OMAStatements.S_mo_510049
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_510049.main := by
  intro n k f g hn hk hsf hf4 hfk hng p hp hpk s hs x hx hidx
  have := Fact.mk hp
  have hk0 : 0 < k := hk.pos
  have h1 : 2*k ∣ p - 1 := (Nat.modEq_iff_dvd' hp.one_le).1 hpk.symm
  obtain ⟨t, ht⟩ := h1
  have tpos : 0 < t := Nat.pos_of_ne_zero (by
    rintro rfl
    have := hp.two_le
    rw [mul_zero] at ht
    omega)
  have hp3 : 3 ≤ p := by
    have : 1 ≤ k * t := Nat.mul_pos hk0 tpos
    have : 2 * k * t = 2 * (k * t) := by ring
    have := hp.two_le
    omega
  have hpodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp2 : p % 2 = 1 := Nat.odd_iff.1 hpodd
  have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp]
  have hm : orderOf x * k = p - 1 := by
    have := Subgroup.card_mul_index (Subgroup.zpowers x)
    rw [Nat.card_zpowers, hcard, hidx] at this
    exact this
  have hnsq : ¬ IsSquare x := by
    rintro ⟨y, hy⟩
    have e : x ^ (k*t) = 1 := by
      have : x ^ (k*t) = y ^ (p-1) := by
        rw [hy, ← pow_two, ← pow_mul]
        congr 1
        rw [ht]; ring
      rw [this]
      exact ZMod.units_pow_card_sub_one_eq_one p y
    have hd := orderOf_dvd_of_pow_eq_one e
    have h2 : orderOf x = 2*t := by
      have : orderOf x * k = 2*t*k := by rw [hm, ht]; ring
      exact Nat.eq_of_mul_eq_mul_right hk0 this
    rw [h2] at hd
    have : 2 ∣ k := Nat.dvd_of_mul_dvd_mul_right tpos hd
    exact (Nat.not_even_iff_odd.2 hk) (even_iff_two_dvd.2 this)
  have h2 : ((2:ℕ):ZMod p) ≠ 0 := by
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  have h1s : (1 - s) ≠ 0 := by
    intro h
    rw [h] at hx
    have : (1 + s) = 0 := by simpa using hx
    apply h2
    push_cast
    linear_combination this + h
  have hrel : (x : ZMod p) * (-((f:ZMod p) * (g:ZMod p)^2)) = (1-s)^2 := by
    have hn' : (n:ZMod p) - 1 = f * g^2 := by
      have := congrArg (Nat.cast : ℕ → ZMod p) hng
      push_cast [Nat.cast_sub hn.le] at this
      exact this
    rw [← hn', ← hs]
    linear_combination (1 - s) * hx
  have hrhs : (1 - s)^2 ≠ 0 := pow_ne_zero 2 h1s
  have hfne : (-(f:ZMod p)) ≠ 0 := by
    intro h
    apply hrhs
    rw [← hrel]
    have : -((f:ZMod p) * (g:ZMod p)^2) = (-(f:ZMod p)) * (g:ZMod p)^2 := by ring
    rw [this, h]; ring
  have hgne : (g:ZMod p) ≠ 0 := by
    intro h
    apply hrhs
    rw [← hrel, h]; ring
  have hsq : IsSquare (-(f:ZMod p)) := by
    have hfne' : (((-(f:ℤ)) : ℤ) : ZMod p) ≠ 0 := by push_cast; exact hfne
    have hfodd : Odd f := Nat.odd_iff.2 (by omega)
    have hdiv : f ∣ p - 1 := dvd_trans hfk (dvd_trans (dvd_mul_left k 2) ⟨t, ht⟩)
    have hpf : p % f = 1 := by
      obtain ⟨m, hm⟩ := hdiv
      have : p = 1 + f * m := by omega
      rw [this, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    have h1f : 1 % f = 1 := Nat.mod_eq_of_lt (by omega)
    have hJp : jacobiSym (p:ℤ) f = 1 := by
      rw [jacobiSym.mod_left' (a₂ := 1)]
      · exact jacobiSym.one_left f
      · have := congrArg (Nat.cast : ℕ → ℤ) (hpf.trans h1f.symm)
        exact_mod_cast this
    have key : legendreSym p (-(f:ℤ)) = 1 := by
      rw [jacobiSym.legendreSym.to_jacobiSym]
      have : -(f:ℤ) = (-1)*(f:ℤ) := by ring
      rw [this, jacobiSym.mul_left, jacobiSym.at_neg_one hpodd]
      rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h4 | h4
      · rw [ZMod.χ₄_nat_one_mod_four h4]
        have := jacobiSym.quadratic_reciprocity_one_mod_four h4 hfodd
        rw [hJp] at this
        rw [← this]; simp
      · rw [ZMod.χ₄_nat_three_mod_four h4]
        have := jacobiSym.quadratic_reciprocity_three_mod_four hf4 h4
        rw [hJp] at this
        rw [this]; simp
    have := (legendreSym.eq_one_iff p hfne').1 key
    push_cast at this
    exact this
  obtain ⟨c, hc⟩ := hsq
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hfne
    rw [hc]; ring
  have hcg : c * (g:ZMod p) ≠ 0 := mul_ne_zero hc0 hgne
  have hxs : IsSquare (x : ZMod p) := ⟨(1-s)/(c*g), by
    rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hcg hcg)]
    linear_combination hrel - (x:ZMod p)*(g:ZMod p)^2*hc⟩
  obtain ⟨z, hz⟩ := hxs
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact x.ne_zero (by simpa using hz)
  exact hnsq ⟨Units.mk0 z hz0, Units.ext (by simpa using hz)⟩
