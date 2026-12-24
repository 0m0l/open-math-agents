import OMAReductions.R_mo_304251_R1_H2_R1
import Mathlib.Data.Nat.Choose.Lucas

open OMA.S_mo_304251 OMA.R_mo_304251_R1

private def upper (k : ℕ) (x : ℤ) (n : ℕ) : ℤ :=
  ∏ r ∈ Finset.range n, (x + (k : ℤ) + (r : ℤ) + 1)

private def lower (k : ℕ) (x : ℤ) (n : ℕ) : ℤ :=
  ∏ r ∈ Finset.range n, (x - (k : ℤ) - (r : ℤ) - 1)

private def coefficient (k j : ℕ) : ℤ := (-1 : ℤ) ^ (k + j) * (k.choose j : ℤ) ^ 3

private def term (k : ℕ) (x : ℤ) (j : ℕ) : ℤ :=
  coefficient k j * upper k x j * lower k x (k - j)

private def residual (k : ℕ) (x : ℤ) : ℤ := ∑ j ∈ Finset.range (k + 1), term k x j

private theorem product_congr {p n : ℕ} {f g : ℕ → ℤ}
    (h : ∀ j ∈ Finset.range n, f j ≡ g j [ZMOD p]) :
    (∏ j ∈ Finset.range n, f j) ≡ (∏ j ∈ Finset.range n, g j) [ZMOD p] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  exact Finset.prod_congr rfl fun j hj => (ZMod.intCast_eq_intCast_iff _ _ p).mpr (h j hj)

private theorem upper_shift {p k s n : ℕ} {x d : ℤ}
    (h : (k : ℤ) = (s : ℤ) + (p : ℤ) * d) : upper k x n ≡ upper s x n [ZMOD p] := by
  apply product_congr
  intro j _
  rw [Int.modEq_iff_dvd]
  exact ⟨-d, by rw [h]; ring⟩

private theorem lower_shift {p k s n : ℕ} {x d : ℤ}
    (h : (k : ℤ) = (s : ℤ) + (p : ℤ) * d) : lower k x n ≡ lower s x n [ZMOD p] := by
  apply product_congr
  intro j _
  rw [Int.modEq_iff_dvd]
  exact ⟨d, by rw [h]; ring⟩

private theorem upper_add (k a b : ℕ) (x : ℤ) :
    upper k x (a + b) = upper k x a * upper (k + a) x b := by
  unfold upper
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  push_cast
  ring

private theorem lower_add (k a b : ℕ) (x : ℤ) :
    lower k x (a + b) = lower k x a * lower (k + a) x b := by
  unfold lower
  rw [Finset.prod_range_add]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  push_cast
  ring

private theorem product_upper (k p : ℕ) (x : ℤ) :
    upper k x p = ∏ r ∈ Finset.range p, (x + (k : ℤ) + 1 + (r : ℤ)) := by
  exact Finset.prod_congr rfl fun r _ => by ring

private theorem product_lower (k p : ℕ) (x : ℤ) :
    lower k x p = ∏ r ∈ Finset.range p, (x - (k : ℤ) - (p : ℤ) + (r : ℤ)) := by
  unfold lower
  rw [← Finset.prod_range_reflect]
  apply Finset.prod_congr rfl
  intro r hr
  have hr' := Finset.mem_range.mp hr
  rw [Nat.cast_sub (show r ≤ p - 1 by omega), Nat.cast_sub (show 1 ≤ p by omega)]
  push_cast
  ring

private theorem multiply_block {p : ℕ} {b u v : ℤ} (hb : (p : ℤ) ∣ b)
    (h : u ≡ v [ZMOD p]) : b * u ≡ b * v [ZMOD ((p : ℤ) ^ 2)] := by
  obtain ⟨a, ha⟩ := hb
  rw [ha, pow_two]
  simpa only [mul_assoc] using (h.mul_left a).mul_left' (c := (p : ℤ))

private theorem choose_low {p s j : ℕ} (hp : p.Prime) (hs : s < p) (hj : j < p) :
    ((p + s).choose j : ℤ) ≡ (s.choose j : ℤ) [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := p + s) (k := j)
  have hmod : (p + s) % p = s := by
    rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt hs]
  have hdiv : (p + s) / p = 1 := by
    rw [add_comm, Nat.add_div_of_dvd_left (dvd_refl p)]
    rw [Nat.div_eq_of_lt hs, Nat.div_self hp.pos, zero_add]
  simpa only [hmod, hdiv, Nat.mod_eq_of_lt hj, Nat.div_eq_of_lt hj, Nat.choose_zero_right,
    Nat.cast_one, mul_one] using h

private theorem choose_high {p s j : ℕ} (hp : p.Prime) (hs : s < p) (hj : j < p) :
    ((p + s).choose (p + j) : ℤ) ≡ (s.choose j : ℤ) [ZMOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  have hdigit (a : ℕ) (ha : a < p) : (p + a) % p = a := by
    rw [add_comm, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
  have hdiv (a : ℕ) (ha : a < p) : (p + a) / p = 1 := by
    rw [add_comm, Nat.add_div_of_dvd_left (dvd_refl p)]
    rw [Nat.div_eq_of_lt ha, Nat.div_self hp.pos, zero_add]
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (p := p) (n := p + s) (k := p + j)
  simpa only [hdigit s hs, hdigit j hj, hdiv s hs, hdiv j hj, Nat.choose_self,
    Nat.cast_one, mul_one] using h

private theorem coefficient_low {p s j : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hs : s < p) (hj : j < p) :
    coefficient (p + s) j ≡ -coefficient s j [ZMOD p] := by
  have sign : (-1 : ℤ) ^ p = -1 := (hp.odd_of_ne_two (by omega)).neg_one_pow
  unfold coefficient
  rw [add_assoc, pow_add, sign]
  simpa only [neg_one_mul, neg_mul, one_mul] using
    ((choose_low hp hs hj).pow 3).mul_left (-((-1 : ℤ) ^ (s + j)))

private theorem coefficient_high {p s j : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hs : s < p) (hj : j < p) :
    coefficient (p + s) (p + j) ≡ coefficient s j [ZMOD p] := by
  have sign : (-1 : ℤ) ^ p = -1 := (hp.odd_of_ne_two (by omega)).neg_one_pow
  unfold coefficient
  rw [show p + s + (p + j) = p + p + (s + j) by omega, pow_add, pow_add (-1 : ℤ) p p, sign]
  norm_num
  exact ((choose_high hp hs hj).pow 3).mul_left ((-1 : ℤ) ^ (s + j))

private theorem term_low {p s j : ℕ} (x : ℤ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hs : s < p) (hj : j ≤ s) :
    term (p + s) x j ≡ -(lower (p + s) x p) * term s x j [ZMOD ((p : ℤ) ^ 2)] := by
  have hdiv : (p : ℤ) ∣ lower (p + s) x p := by
    rw [product_lower]
    exact prod_consecutive_dvd p hp _
  have hU : upper (p + s) x j ≡ upper s x j [ZMOD p] :=
    upper_shift (d := 1) (by push_cast; ring)
  have hL : lower (p + s + p) x (s - j) ≡ lower s x (s - j) [ZMOD p] :=
    lower_shift (d := 2) (by push_cast; ring)
  calc
    term (p + s) x j =
        lower (p + s) x p *
          (coefficient (p + s) j * upper (p + s) x j * lower (p + s + p) x (s - j)) := by
      unfold term
      rw [show p + s - j = p + (s - j) by omega, lower_add]
      ring
    _ ≡ lower (p + s) x p * (-coefficient s j * upper s x j * lower s x (s - j))
        [ZMOD ((p : ℤ) ^ 2)] :=
      multiply_block hdiv (((coefficient_low hp hp7 hs (by omega)).mul hU).mul hL)
    _ = -(lower (p + s) x p) * term s x j := by unfold term; ring

private theorem term_high {p s j : ℕ} (x : ℤ) (hp : p.Prime) (hp7 : 7 ≤ p)
    (hs : s < p) (hj : j ≤ s) :
    term (p + s) x (p + j) ≡ upper (p + s) x p * term s x j [ZMOD ((p : ℤ) ^ 2)] := by
  have hdiv : (p : ℤ) ∣ upper (p + s) x p := by
    rw [product_upper]
    exact prod_consecutive_dvd p hp _
  have hU : upper (p + s + p) x j ≡ upper s x j [ZMOD p] :=
    upper_shift (d := 2) (by push_cast; ring)
  have hL : lower (p + s) x (s - j) ≡ lower s x (s - j) [ZMOD p] :=
    lower_shift (d := 1) (by push_cast; ring)
  calc
    term (p + s) x (p + j) =
        upper (p + s) x p *
          (coefficient (p + s) (p + j) * upper (p + s + p) x j * lower (p + s) x (s - j)) := by
      unfold term
      rw [upper_add, show p + s - (p + j) = s - j by omega]
      ring
    _ ≡ upper (p + s) x p * (coefficient s j * upper s x j * lower s x (s - j))
        [ZMOD ((p : ℤ) ^ 2)] :=
      multiply_block hdiv (((coefficient_high hp hp7 hs (by omega)).mul hU).mul hL)
    _ = upper (p + s) x p * term s x j := rfl

private theorem term_middle {p s j : ℕ} (x : ℤ) (hp : p.Prime) (hs : s < p)
    (hsj : s < j) (hjp : j < p) : term (p + s) x j ≡ 0 [ZMOD ((p : ℤ) ^ 2)] := by
  have h := choose_low hp hs hjp
  rw [Nat.choose_eq_zero_of_lt hsj, Nat.cast_zero, Int.modEq_zero_iff_dvd] at h
  obtain ⟨q, hq⟩ := h
  rw [Int.modEq_zero_iff_dvd]
  unfold term coefficient
  rw [hq]
  refine ⟨(p : ℤ) * q ^ 3 * ((-1 : ℤ) ^ (p + s + j) *
    upper (p + s) x j * lower (p + s) x (p + s - j)), by ring⟩

private theorem residual_modEq {p s : ℕ} (x : ℤ) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hs : s < p) :
    residual (p + s) x ≡
      (upper (p + s) x p - lower (p + s) x p) * residual s x [ZMOD ((p : ℤ) ^ 2)] := by
  unfold residual
  rw [show p + s + 1 = p + (s + 1) by omega, Finset.sum_range_add]
  have hl := int_modEq_sum (Finset.range (s + 1)) (term (p + s) x)
    (fun j => -(lower (p + s) x p) * term s x j) ((p : ℤ) ^ 2)
    (fun j hj => term_low x hp hp7 hs (by have := Finset.mem_range.mp hj; omega))
  have hu := int_modEq_sum (Finset.range (s + 1)) (fun j => term (p + s) x (p + j))
    (fun j => upper (p + s) x p * term s x j) ((p : ℤ) ^ 2)
    (fun j hj => term_high x hp hp7 hs (by have := Finset.mem_range.mp hj; omega))
  have hm := int_modEq_sum (Finset.range (p - (s + 1)))
    (fun j => term (p + s) x (s + 1 + j)) (fun _ => 0) ((p : ℤ) ^ 2)
    (fun j hj => term_middle x hp hs (by omega) (by have := Finset.mem_range.mp hj; omega))
  simp only [Finset.sum_const_zero] at hm
  have hl' : (∑ j ∈ Finset.range p, term (p + s) x j) ≡
      -(lower (p + s) x p) * ∑ j ∈ Finset.range (s + 1), term s x j [ZMOD ((p : ℤ) ^ 2)] := by
    have hsplit := Finset.sum_range_add (term (p + s) x) (s + 1) (p - (s + 1))
    rw [show s + 1 + (p - (s + 1)) = p by omega] at hsplit
    rw [hsplit, Finset.mul_sum]
    simpa only [add_zero] using hl.add hm
  rw [← Finset.mul_sum] at hu
  convert hl'.add hu using 1 <;> ring

/-- In a consecutive block, the index of the unique multiple lies in the block. -/
private theorem block_multiple (p : ℕ) (hp : p.Prime) (a : ℤ) :
    ∃ r : ℕ, r < p ∧ ∃ q : ℤ, a + (r : ℤ) = q * (p : ℤ) ∧
      (∏ t ∈ Finset.range p, (a + (t : ℤ))) ≡ -(q * (p : ℤ)) [ZMOD ((p : ℤ) ^ 2)] := by
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  let r := ((-a) % (p : ℤ)).toNat
  let q := -((-a) / (p : ℤ))
  have hc : (r : ℤ) = (-a) % (p : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt hp0))
  have hr : r < p := by
    have : (-a) % (p : ℤ) < (p : ℤ) := Int.emod_lt_of_pos _ hp0
    omega
  have he : a + (r : ℤ) = q * (p : ℤ) := by
    have h := Int.emod_add_mul_ediv (-a) (p : ℤ)
    rw [hc]
    dsimp [q]
    linarith
  exact ⟨r, hr, q, he, prod_consecutive_modEq_sq p hp a q r hr he⟩

private theorem block_difference {p k : ℕ} (x : ℤ) (hp : p.Prime)
    (hp7 : 7 ≤ p) (hpk : p ≤ k) (hkp : k < 2 * p) :
    ∃ d : ℤ, 0 < d ∧ d < (p : ℤ) ∧
      upper k x p - lower k x p ≡ -(d * (p : ℤ)) [ZMOD ((p : ℤ) ^ 2)] := by
  obtain ⟨ru, hru, qu, huq, hu⟩ := block_multiple p hp (x + (k : ℤ) + 1)
  obtain ⟨rl, hrl, ql, hlq, hl⟩ := block_multiple p hp (x - (k : ℤ) - (p : ℤ))
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have major : (qu - ql) * (p : ℤ) = 2 * (k : ℤ) + 1 + (p : ℤ) + (ru : ℤ) - (rl : ℤ) := by
    linarith
  have hpos : 0 < (qu - ql) * (p : ℤ) := by omega
  have hlt : (qu - ql) * (p : ℤ) < (p : ℤ) * (p : ℤ) := by
    have hbd : (qu - ql) * (p : ℤ) < 6 * (p : ℤ) := by omega
    have : 6 * (p : ℤ) ≤ (p : ℤ) * (p : ℤ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show 6 ≤ p by omega)) hp0.le
    exact hbd.trans_le this
  refine ⟨qu - ql, (mul_pos_iff_of_pos_right hp0).mp hpos,
    lt_of_mul_lt_mul_right hlt hp0.le, ?_⟩
  rw [product_upper, product_lower]
  convert hu.sub hl using 1 <;> ring

theorem OMA.solution : OMA.R_mo_304251_R1_H2_R1.H1 := by
  intro k m p hkm hp hp7 hpk hkp hz
  let s := k - p
  let x := (m : ℤ) + 1
  have he : p + s = k := by dsimp [s]; omega
  have hs : s < p := by omega
  have hzero : residual k x = 0 := residual_eq_zero_of_racahSum_eq_zero k m hkm hz
  have hmod := residual_modEq (s := s) x hp hp7 hs
  rw [he, hzero] at hmod
  obtain ⟨d, hd0, hdp, hd⟩ := block_difference x hp hp7 hpk hkp
  have hmul := hmod.trans (hd.mul_right (residual s x))
  have hc : (p : ℤ) * 0 ≡ (p : ℤ) * (-(d * residual s x)) [ZMOD (p : ℤ) * p] := by
    convert hmul using 1 <;> ring
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hdiv : (p : ℤ) ∣ d * residual s x := by
    have h := (Int.ModEq.mul_left_cancel' hp0 hc).symm
    exact dvd_neg.mp (Int.modEq_zero_iff_dvd.mp h)
  have : Fact p.Prime := ⟨hp⟩
  have hdne : (d : ZMod p) ≠ 0 := by
    intro h
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp h
    have hpos : 0 < (p : ℤ) := by exact_mod_cast hp.pos
    have hq0 : 0 < q := (mul_pos_iff_of_pos_left hpos).mp (hq ▸ hd0)
    have : (p : ℤ) ≤ (p : ℤ) * q := by
      simpa using mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hpos.le
    linarith
  change (p : ℤ) ∣ residual s x
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv ⊢
  push_cast at hdiv
  exact (mul_eq_zero.mp hdiv).resolve_left hdne
