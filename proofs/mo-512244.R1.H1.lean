import OMAReductions.R_mo_512244_R1
import Mathlib

namespace Mo512244H1

open Function OMA.S_mo_512244

variable {p : ℕ} [Fact p.Prime]

theorem sq_zero' : IsSquare (0 : ZMod p) := ⟨0, (mul_zero 0).symm⟩

theorem sq_one' : IsSquare (1 : ZMod p) := ⟨1, (mul_one 1).symm⟩

theorem ne_zero_of_nsq {x : ZMod p} (h : ¬ IsSquare x) : x ≠ 0 := by
  intro h0
  apply h
  rw [h0]
  exact sq_zero'

theorem nsq_iff (hp2 : 2 < p) {x : ZMod p} (hx : x ≠ 0) :
    ¬ IsSquare x ↔ x ^ (p / 2) = -1 := by
  haveI : Fact (2 < p) := ⟨hp2⟩
  rw [ZMod.euler_criterion p hx]
  rcases ZMod.pow_div_two_eq_neg_one_or_one p hx with h | h
  · rw [h]
    exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.symm ZMod.neg_one_ne_one⟩
  · rw [h]
    exact ⟨fun _ => rfl, fun _ => ZMod.neg_one_ne_one⟩

theorem mul_nsq_nsq (hp2 : 2 < p) {x y : ZMod p} (hx : ¬ IsSquare x) (hy : ¬ IsSquare y) :
    IsSquare (x * y) := by
  have hx0 := ne_zero_of_nsq hx
  have hy0 := ne_zero_of_nsq hy
  rw [ZMod.euler_criterion p (mul_ne_zero hx0 hy0), mul_pow, (nsq_iff hp2 hx0).mp hx,
    (nsq_iff hp2 hy0).mp hy]
  simp

theorem mul_nsq_sq (hp2 : 2 < p) {x y : ZMod p} (hx : ¬ IsSquare x) (hy : IsSquare y)
    (hy0 : y ≠ 0) : ¬ IsSquare (x * y) := by
  have hx0 := ne_zero_of_nsq hx
  rw [nsq_iff hp2 (mul_ne_zero hx0 hy0), mul_pow, (nsq_iff hp2 hx0).mp hx,
    (ZMod.euler_criterion p hy0).mp hy, mul_one]

theorem sq_of_mul_sq {b x : ZMod p} (hb : IsSquare b) (hb0 : b ≠ 0) (h : IsSquare (b * x)) :
    IsSquare x := by
  by_cases hx0 : x = 0
  · rw [hx0]
    exact sq_zero'
  · rw [ZMod.euler_criterion p hx0]
    have h1 := (ZMod.euler_criterion p (mul_ne_zero hb0 hx0)).mp h
    rw [mul_pow, (ZMod.euler_criterion p hb0).mp hb, one_mul] at h1
    exact h1

theorem qm_sq (a b : ZMod p) {x : ZMod p} (h : IsSquare x) : quadraticMap a b x = a * x := by
  unfold quadraticMap
  first
  | exact if_pos h
  | simp [h]

theorem qm_nsq (a b : ZMod p) {x : ZMod p} (h : ¬ IsSquare x) : quadraticMap a b x = b * x := by
  unfold quadraticMap
  first
  | exact if_neg h
  | simp [h]

theorem qm_zero (a b : ZMod p) : quadraticMap a b 0 = 0 := by
  rw [qm_sq a b sq_zero', mul_zero]

theorem f2 (hp2 : 2 < p) {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) (x : ZMod p) :
    quadraticMap a b (quadraticMap a b x) = a * b * x := by
  by_cases hx0 : x = 0
  · rw [hx0, qm_zero, qm_zero, mul_zero]
  · by_cases hx : IsSquare x
    · rw [qm_sq a b hx, qm_nsq a b (mul_nsq_sq hp2 ha hx hx0)]
      ring
    · rw [qm_nsq a b hx, qm_sq a b (mul_nsq_nsq hp2 hb hx)]
      ring

theorem iter_even (hp2 : 2 < p) {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b) :
    ∀ j : ℕ, (quadraticMap a b)^[2 * j] 1 = (a * b) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 + 2 * j by ring, Function.iterate_add_apply, ih]
    show quadraticMap a b (quadraticMap a b ((a * b) ^ j)) = (a * b) ^ (j + 1)
    rw [f2 hp2 ha hb, pow_succ]
    ring

theorem iter_odd (hp2 : 2 < p) {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b)
    (j : ℕ) : (quadraticMap a b)^[2 * j + 1] 1 = a * (a * b) ^ j := by
  rw [Function.iterate_succ_apply', iter_even hp2 ha hb j,
    qm_sq a b ((mul_nsq_nsq hp2 ha hb).pow j)]

theorem p_odd : p = 2 ∨ p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd

theorem forward (hp2 : 2 < p) {a b : ZMod p} (h : hasCycleType (quadraticMap a b)) :
    ¬ IsSquare a ∧ ¬ IsSquare b ∧ orderOf (a * b) = (p - 1) / 2 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  haveI : Fact (2 < p) := ⟨hp2⟩
  obtain ⟨hbij, s, hs, hcyc⟩ := id h
  have hf0 : quadraticMap a b 0 = 0 := qm_zero a b
  have hs0 : s = 0 := by
    by_contra hs0
    have hn1 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
    have hy : ∃ y : ZMod p, y ≠ 0 ∧ y ≠ s := by
      by_cases h1s : (1 : ZMod p) = s
      · exact ⟨-1, hn1, fun h' => ZMod.neg_one_ne_one (h'.trans h1s.symm)⟩
      · exact ⟨1, one_ne_zero, h1s⟩
    obtain ⟨y, hy0, hys⟩ := hy
    obtain ⟨k, hk⟩ := hcyc 0 (Ne.symm hs0) y hys
    rw [Function.iterate_fixed hf0] at hk
    exact hy0 hk.symm
  subst hs0
  obtain ⟨n0, hn0⟩ := FiniteField.exists_nonsquare (F := ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; omega)
  have hn00 := ne_zero_of_nsq hn0
  have ha0 : a ≠ 0 := by
    intro ha
    have h10 : quadraticMap a b 1 = quadraticMap a b 0 := by
      rw [hf0, qm_sq a b sq_one', ha, zero_mul]
    exact one_ne_zero (hbij.1 h10)
  have hb0 : b ≠ 0 := by
    intro hb
    have h10 : quadraticMap a b n0 = quadraticMap a b 0 := by
      rw [hf0, qm_nsq a b hn0, hb, zero_mul]
    exact hn00 (hbij.1 h10)
  have hna : ¬ IsSquare a := by
    intro ha
    have hall : ∀ k : ℕ, IsSquare ((quadraticMap a b)^[k] 1) := by
      intro k
      induction k with
      | zero => exact sq_one'
      | succ k ih =>
        rw [Function.iterate_succ_apply', qm_sq a b ih]
        exact ha.mul ih
    obtain ⟨k, hk⟩ := hcyc 1 one_ne_zero n0 hn00
    have := hall k
    rw [hk] at this
    exact hn0 this
  have hnb : ¬ IsSquare b := by
    intro hb
    have hall : ∀ k : ℕ, ¬ IsSquare ((quadraticMap a b)^[k] n0) := by
      intro k
      induction k with
      | zero => exact hn0
      | succ k ih =>
        rw [Function.iterate_succ_apply', qm_nsq a b ih]
        intro hsq
        exact ih (sq_of_mul_sq hb hb0 hsq)
    obtain ⟨k, hk⟩ := hcyc n0 hn00 1 one_ne_zero
    have := hall k
    rw [hk] at this
    exact this sq_one'
  have hab := mul_nsq_nsq hp2 hna hnb
  have hab0 : a * b ≠ 0 := mul_ne_zero ha0 hb0
  have hmove : quadraticMap a b 1 ≠ 1 := by
    rw [qm_sq a b sq_one', mul_one]
    intro h1
    apply hna
    rw [h1]
    exact sq_one'
  have hmp : minimalPeriod (quadraticMap a b) 1 = p - 1 :=
    (OMA.R_mo_512244_R1.cycle_iff_minimalPeriod hbij hf0 hmove).mp h
  have hodd : p % 2 = 1 := by
    rcases p_odd (p := p) with h2 | h2
    · omega
    · exact h2
  have hsqpow : (a * b) ^ ((p - 1) / 2) = 1 := by
    have h1 := (ZMod.euler_criterion p hab0).mp hab
    have hpe : p / 2 = (p - 1) / 2 := by omega
    rw [← hpe]
    exact h1
  have hdvd1 : orderOf (a * b) ∣ (p - 1) / 2 := orderOf_dvd_of_pow_eq_one hsqpow
  have hper : IsPeriodicPt (quadraticMap a b) (2 * orderOf (a * b)) 1 := by
    show (quadraticMap a b)^[2 * orderOf (a * b)] 1 = 1
    rw [iter_even hp2 hna hnb, pow_orderOf_eq_one]
  have hdvd2 : p - 1 ∣ 2 * orderOf (a * b) := by
    rw [← hmp]
    exact hper.minimalPeriod_dvd
  have hm0 : orderOf (a * b) ≠ 0 := by
    intro h0
    rw [h0] at hdvd1
    have := Nat.eq_zero_of_zero_dvd hdvd1
    omega
  have hle1 := Nat.le_of_dvd (by omega) hdvd1
  have hle2 := Nat.le_of_dvd (by omega) hdvd2
  exact ⟨hna, hnb, by omega⟩

theorem backward (hp2 : 2 < p) {a b : ZMod p} (ha : ¬ IsSquare a) (hb : ¬ IsSquare b)
    (hm : orderOf (a * b) = (p - 1) / 2) : hasCycleType (quadraticMap a b) := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hab0 : a * b ≠ 0 := mul_ne_zero (ne_zero_of_nsq ha) (ne_zero_of_nsq hb)
  have hinj : Injective (quadraticMap a b) := by
    intro x y hxy
    have h2 : a * b * x = a * b * y := by
      rw [← f2 hp2 ha hb x, ← f2 hp2 ha hb y, hxy]
    exact mul_left_cancel₀ hab0 h2
  have hbij : Bijective (quadraticMap a b) := Finite.injective_iff_bijective.mp hinj
  have hf0 : quadraticMap a b 0 = 0 := qm_zero a b
  have hmove : quadraticMap a b 1 ≠ 1 := by
    rw [qm_sq a b sq_one', mul_one]
    intro h1
    apply ha
    rw [h1]
    exact sq_one'
  rw [OMA.R_mo_512244_R1.cycle_iff_minimalPeriod hbij hf0 hmove]
  have hodd : p % 2 = 1 := by
    rcases p_odd (p := p) with h2 | h2
    · omega
    · exact h2
  have hper : IsPeriodicPt (quadraticMap a b) (2 * ((p - 1) / 2)) 1 := by
    show (quadraticMap a b)^[2 * ((p - 1) / 2)] 1 = 1
    rw [iter_even hp2 ha hb, ← hm, pow_orderOf_eq_one]
  have hpos : 0 < minimalPeriod (quadraticMap a b) 1 := hper.minimalPeriod_pos (by omega)
  have hdvd : minimalPeriod (quadraticMap a b) 1 ∣ 2 * ((p - 1) / 2) := hper.minimalPeriod_dvd
  have hfix : (quadraticMap a b)^[minimalPeriod (quadraticMap a b) 1] 1 = 1 :=
    isPeriodicPt_minimalPeriod (quadraticMap a b) 1
  have hle := Nat.le_of_dvd (by omega) hdvd
  rcases Nat.mod_two_eq_zero_or_one (minimalPeriod (quadraticMap a b) 1) with he | ho
  · obtain ⟨j, hj⟩ : ∃ j, minimalPeriod (quadraticMap a b) 1 = 2 * j :=
      ⟨minimalPeriod (quadraticMap a b) 1 / 2, by omega⟩
    rw [hj, iter_even hp2 ha hb] at hfix
    have hdj : orderOf (a * b) ∣ j := orderOf_dvd_of_pow_eq_one hfix
    have hj0 : 0 < j := by omega
    have := Nat.le_of_dvd hj0 hdj
    omega
  · exfalso
    obtain ⟨j, hj⟩ : ∃ j, minimalPeriod (quadraticMap a b) 1 = 2 * j + 1 :=
      ⟨minimalPeriod (quadraticMap a b) 1 / 2, by omega⟩
    rw [hj, iter_odd hp2 ha hb] at hfix
    have hsq1 : IsSquare (a * (a * b) ^ j) := by
      rw [hfix]
      exact sq_one'
    exact mul_nsq_sq hp2 ha ((mul_nsq_nsq hp2 ha hb).pow j) (pow_ne_zero j hab0) hsq1

end Mo512244H1

theorem OMA.solution : OMA.R_mo_512244_R1.H1 := by
  unfold OMA.R_mo_512244_R1.H1
  intro p hp hp2 a b
  haveI := Fact.mk hp
  exact ⟨fun h => Mo512244H1.forward hp2 h,
    fun h => Mo512244H1.backward hp2 h.1 h.2.1 h.2.2⟩
