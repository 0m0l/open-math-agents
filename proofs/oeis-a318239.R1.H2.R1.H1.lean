import OMAReductions.R_oeis_a318239_R1_H2_R1
import Mathlib

namespace A318239Squarefree

open OMA.S_oeis_a318239

/-- Repeated squaring keeps every intermediate residue below the modulus. -/
private def residue (a p e : ℕ) : ℕ :=
  if h : e = 0 then 1%p else
    let r := residue a p (e/2)
    if e%2 = 0 then r*r%p else r*r*a%p
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem residue_eq (a p e : ℕ) : residue a p e = a^e % p := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    rw [residue]
    by_cases hz : e = 0
    · simp [hz]
    have ht : e/2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
    rw [dif_neg hz, ih (e/2) ht]
    have hp : a^e = (a^(e/2)*a^(e/2))*a^(e%2) := by
      conv_lhs => rw [show e = (e/2)+(e/2)+(e%2) by omega]
      rw [pow_add, pow_add]
    have hm : a^(e/2)%p ≡ a^(e/2) [MOD p] := by simp [Nat.ModEq]
    split
    · rw [hp, ‹e%2=0›, pow_zero, mul_one]
      exact hm.mul hm
    · have hodd : e%2=1 := by omega
      rw [hp, hodd, pow_one]
      exact (hm.mul hm).mul (Nat.ModEq.refl a)

private theorem zmod_power {p a e : ℕ} :
    (a : ZMod p)^e = 1 ↔ residue a p e = 1 % p := by
  simpa only [residue_eq, Nat.cast_pow, Nat.cast_one] using ZMod.natCast_eq_natCast_iff' (a^e) 1 p

private def primitiveCheck (p a : ℕ) : Bool :=
  decide (residue a p (p-1) = 1%p) &&
    (Nat.primeFactorsList (p-1)).all fun q => decide (residue a p ((p-1)/q) ≠ 1%p)

private theorem primitive_check_iff {p a : ℕ} (hp : 1 < p) :
    primitiveCheck p a = true ↔ IsPrimitiveRoot (a : ZMod p) (p-1) := by
  have hn : 0 < p-1 := Nat.sub_pos_of_lt hp
  simp only [primitiveCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨h, hf⟩
    apply IsPrimitiveRoot.iff_orderOf.mpr
    apply orderOf_eq_of_pow_and_pow_div_prime hn (zmod_power.mpr h)
    intro q hq hqd he
    exact hf q ((Nat.mem_primeFactorsList (Nat.ne_of_gt hn)).mpr ⟨hq,hqd⟩) (zmod_power.mp he)
  · intro hr
    refine ⟨zmod_power.mp hr.pow_eq_one, ?_⟩
    intro q hq h
    obtain ⟨hpq, hdiv⟩ := (Nat.mem_primeFactorsList (Nat.ne_of_gt hn)).mp hq
    have hl : 0 < (p-1)/q := Nat.div_pos (Nat.le_of_dvd hn hdiv) hpq.pos
    have hu : (p-1)/q < p-1 := Nat.div_lt_self hn hpq.one_lt
    exact ((IsPrimitiveRoot.iff hn).mp hr).2 _ hl hu (zmod_power.mpr h)

private theorem prime_of_primitive {p a : ℕ} (hp : 1 < p)
    (h : IsPrimitiveRoot (a : ZMod p) (p-1)) : p.Prime := by
  have hn : 0 < p-1 := Nat.sub_pos_of_lt hp
  apply lucas_primality p (a : ZMod p) h.pow_eq_one
  intro q hq hdiv
  have hlo : 0 < (p-1)/q := Nat.div_pos (Nat.le_of_dvd hn hdiv) hq.pos
  have hhi : (p-1)/q < p-1 := Nat.div_lt_self hn hq.one_lt
  exact ((IsPrimitiveRoot.iff hn).mp h).2 _ hlo hhi

private def leastCheck (a p : ℕ) : Bool :=
  decide (1 < p ∧ 0 < a) && (primitiveCheck p a &&
    (List.range a).all fun j => (j == 0) || !(primitiveCheck p j))

private theorem least_check_iff {a p : ℕ} : leastCheck a p = true ↔ IsLeastPrimitiveRoot a p := by
  simp only [leastCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    IsLeastPrimitiveRoot]
  constructor
  · rintro ⟨⟨hp, ha⟩, hprim, hmin⟩
    have hp' := (primitive_check_iff hp).mp hprim
    refine ⟨prime_of_primitive hp hp', ha, hp', ?_⟩
    intro j hj hj' hprim'
    have he := hmin j hj'
    simp [(primitive_check_iff hp).mpr hprim', Nat.ne_of_gt hj] at he
  · rintro ⟨hp, ha, hprim, hmin⟩
    refine ⟨⟨hp.one_lt, ha⟩, (primitive_check_iff hp.one_lt).mpr hprim, ?_⟩
    intro j hj
    by_cases hz : j = 0
    · simp [hz]
    · have hnot : primitiveCheck p j ≠ true :=
        fun he => hmin j (Nat.pos_of_ne_zero hz) hj ((primitive_check_iff hp.one_lt).mp he)
      simp [hz, Bool.eq_false_iff.mpr hnot]

private theorem primitive_of_power {p a e : ℕ} (hp : p.Prime) (he : e ≠ 0)
    (h : IsPrimitiveRoot ((a^e : ℕ) : ZMod p) (p-1)) :
    IsPrimitiveRoot (a : ZMod p) (p-1) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.cast_pow] at h
  have ha : (a : ZMod p) ≠ 0 := by
    intro hz
    have hpow := h.pow_eq_one
    rw [hz, zero_pow he, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt)] at hpow
    exact zero_ne_one hpow
  have h₁ : orderOf (a : ZMod p) ∣ p-1 :=
    orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one ha)
  have h₂ : p-1 ∣ orderOf (a : ZMod p) := by
    rw [h.eq_orderOf]
    exact orderOf_pow_dvd e
  exact IsPrimitiveRoot.iff_orderOf.mpr (Nat.dvd_antisymm h₁ h₂)

private theorem not_least_power {p a e : ℕ} (ha : 0 < a) (hlt : a < a^e) (he : e ≠ 0) :
    ¬ IsLeastPrimitiveRoot (a^e) p := by
  intro h
  exact h.2.2.2 a ha hlt (primitive_of_power h.1 he h.2.2.1)

set_option maxRecDepth 3500 in
private theorem at_42 : IsLeastPrimitiveRoot 42 2494381 := least_check_iff.mp (by decide +kernel)

set_option maxRecDepth 3500 in
set_option maxHeartbeats 600000 in
private theorem smaller {j : ℕ} (hj : j < 42) (h : ∃ q, IsLeastPrimitiveRoot j q) :
    ∃ q < 2494381, IsLeastPrimitiveRoot j q := by
  interval_cases j
  · obtain ⟨q, hq⟩ := h
    exact (Nat.lt_irrefl 0 hq.2.1).elim
  · exact ⟨2, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨3, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨7, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 2) (e := 2) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨23, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨41, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨71, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 2) (e := 3) (by decide) (by decide) (by decide) hq).elim
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 3) (e := 2) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨313, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨643, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨4111, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨457, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨1031, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨439, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 2) (e := 4) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨311, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨53173, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨191, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨107227, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨409, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨3361, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨2161, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨533821, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 5) (e := 2) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨12391, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 3) (e := 3) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨133321, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨15791, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨124153, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨5881, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 2) (e := 5) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨268969, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨48889, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨64609, by decide, least_check_iff.mp (by decide +kernel)⟩
  · obtain ⟨q, hq⟩ := h
    exact (not_least_power (a := 6) (e := 2) (by decide) (by decide) (by decide) hq).elim
  · exact ⟨36721, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨55441, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨166031, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨1373989, by decide, least_check_iff.mp (by decide +kernel)⟩
  · exact ⟨156601, by decide, least_check_iff.mp (by decide +kernel)⟩

end A318239Squarefree

theorem OMA.solution : OMA.R_oeis_a318239_R1_H2_R1.H1 := by
  exact ⟨A318239Squarefree.at_42, fun _ hj => A318239Squarefree.smaller hj⟩
