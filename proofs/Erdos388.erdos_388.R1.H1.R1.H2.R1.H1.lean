import OMAReductions.R_Erdos388_erdos_388_R1_H1_R1_H2_R1

/-! Completing a monic polynomial square over the rationals and bounding the gap. -/

open Polynomial Filter

namespace EvenGap

lemma improve (p : ℚ[X]) (d n : ℕ) (q : ℚ[X]) (hq : q.Monic)
    (hd : q.degree = ↑d) (hr : (p - q^2).degree < ↑n) (hn : n ≤ d+d) :
    ∃ a : ℚ[X], a.Monic ∧ a.degree = ↑d ∧ (p - a^2).degree < a.degree := by
  induction n generalizing q with
  | zero =>
    exact ⟨q, hq, hd, hr.trans_le (hd.symm ▸ WithBot.coe_le_coe.mpr (Nat.zero_le d))⟩
  | succ n ih =>
    by_cases h : (p - q^2).degree < ↑n
    · exact ih q hq hd h (by omega)
    have e : (p - q^2).degree = ↑n := by
      apply le_antisymm _ (le_of_not_gt h)
      cases he : (p - q^2).degree with
      | bot => exact bot_le
      | coe k =>
        rw [he] at hr
        have : k < n+1 := WithBot.coe_lt_coe.mp hr
        exact WithBot.coe_le_coe.mpr (show k ≤ n by omega)
    by_cases hnd : n < d
    · exact ⟨q, hq, hd, by rw [e, hd]; exact WithBot.coe_lt_coe.mpr hnd⟩
    let r := p - q^2
    have rn : r ≠ 0 := by intro hz; change r.degree = _ at e; simp [hz] at e
    let t := C (r.leadingCoeff / 2) * X^(n-d)
    have td : t.degree = ↑(n-d) :=
      degree_C_mul_X_pow _ (div_ne_zero (leadingCoeff_ne_zero.mpr rn) (by norm_num))
    have ltq : t.degree < q.degree := by rw [td, hd]; exact WithBot.coe_lt_coe.mpr (show n-d < d by omega)
    have mq : (t + q).Monic := (leadingCoeff_add_of_degree_lt ltq).trans hq
    have dq : (t + q).degree = ↑d := by
      rw [add_comm, degree_add_eq_left_of_degree_lt ltq, hd]
    apply ih (t + q) mq dq _ (by omega)
    have dt : t.degree < (C (2 : ℚ) * q).degree := by
      simpa [degree_mul, degree_C] using ltq
    have cancel : (r - t * (t + C (2 : ℚ) * q)).degree < r.degree := by
      apply degree_sub_lt_left _ rn
      · rw [leadingCoeff_mul, leadingCoeff_add_of_degree_lt dt]
        simp [t, leadingCoeff_mul, hq.leadingCoeff]
      · change r.degree = _ at e
        rw [e, degree_mul, td, add_comm t, degree_add_eq_left_of_degree_lt dt,
          degree_mul, degree_C (by norm_num), zero_add, hd]
        exact congrArg (fun k : ℕ => (k : WithBot ℕ)) (Nat.sub_add_cancel (by omega : d ≤ n)).symm
    rw [show p - (t + q)^2 = r - t * (t + C (2 : ℚ) * q) by
      unfold r; rw [map_ofNat]; ring, ← e]
    exact cancel

lemma denom (q : ℚ[X]) : ∃ D : ℕ, 0 < D ∧ ∀ x : ℕ, ∃ a : ℤ,
    q.eval (x : ℚ) * D = a := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D, hD, u⟩ := hp
    obtain ⟨E, hE, v⟩ := hq
    refine ⟨D*E, by positivity, fun x => ?_⟩
    obtain ⟨a, ha⟩ := u x
    obtain ⟨b, hb⟩ := v x
    refine ⟨a*E+b*D, ?_⟩
    push_cast
    rw [eval_add, ← ha, ← hb]
    ring
  | monomial n a =>
    refine ⟨a.den, a.den_pos, fun x => ⟨a.num * (x : ℤ)^n, ?_⟩⟩
    rw [eval_monomial]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring

lemma negative (n : ℕ) (hn : 6 ≤ n) :
    (∏ i ∈ Finset.Icc 1 n, ((-3/2 : ℚ) + i)) < -1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show Finset.Icc (1 : ℕ) 6 = {1,2,3,4,5,6} by decide]
    norm_num
  | succ n hn ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have h : (1 : ℚ) ≤ -3/2 + ↑(n+1) := by
      have : (6 : ℚ) ≤ n := by exact_mod_cast hn
      push_cast
      linarith
    nlinarith

lemma gap (u v D : ℚ) (hu : 0 < u) (hv : 0 ≤ v) (hd : 0 < D)
    (h : |(v^2-u^2)/u| < 1/D) (a : ℤ) (ha : (v-u)*D = a) : v^2-u^2 = 0 := by
  rw [abs_div, abs_of_pos hu, div_lt_div_iff₀ hu hd, one_mul,
    show v^2-u^2 = (v-u)*(v+u) by ring, abs_mul, abs_of_pos (by linarith : 0 < v+u)] at h
  have small : |(a : ℚ)| < 1 := by
    rw [← ha, abs_mul, abs_of_pos hd]
    by_contra! h'
    nlinarith [mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ v+u)]
  have hi : |a| < (1 : ℤ) := by exact_mod_cast small
  have : a = 0 := by rw [abs_lt] at hi; omega
  rw [this, Int.cast_zero] at ha
  rw [sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_right hd.ne'), sub_self]

end EvenGap

theorem OMA.solution : OMA.R_Erdos388_erdos_388_R1_H1_R1_H2_R1.H1 := by
  intro d hd
  let s := Finset.Icc 1 (2*d)
  let f := fun i : ℕ => X + C (i : ℚ)
  let b := ∏ i ∈ s, f i
  have hm : ∀ i ∈ s, (f i).Monic := fun i _ => monic_X_add_C _
  have mb : b.Monic := monic_prod_of_monic s f hm
  have db : b.degree = ↑(d+d) := by
    rw [degree_eq_natDegree mb.ne_zero, show b.natDegree = _ from natDegree_prod_of_monic s f hm]
    simp only [f, natDegree_X_add_C, Finset.sum_const, smul_eq_mul, mul_one]
    simp [s, Nat.card_Icc, two_mul]
  have lt : (1 : ℚ[X]).degree < b.degree := by
    rw [db, degree_one]
    exact WithBot.coe_lt_coe.mpr (by omega : 0 < d+d)
  let p := b + 1
  have mp : p.Monic := by
    unfold p
    rw [add_comm]
    exact (leadingCoeff_add_of_degree_lt lt).trans mb
  have dp : p.degree = ↑(d+d) := (degree_add_eq_left_of_degree_lt lt).trans db
  have init : (p - (X^d)^2).degree < ↑(d+d) := by
    rw [← dp]
    apply degree_sub_lt_left _ mp.ne_zero (mp.leadingCoeff.trans ((monic_X_pow d).pow 2).leadingCoeff.symm)
    rw [dp, sq, degree_mul, degree_X_pow]
    rfl
  obtain ⟨q, mq, dq, hr⟩ := EvenGap.improve p d _ _ (monic_X_pow d) (degree_X_pow d) init le_rfl
  let r := p - q^2
  have rn : r ≠ 0 := by
    intro hz
    have eq := congrArg (eval (-3/2 : ℚ)) hz
    simp [r, p, b, f, s, eval_prod] at eq
    linarith [EvenGap.negative (2*d) (by omega), sq_nonneg (q.eval (-3/2))]
  obtain ⟨D, hD, den⟩ := EvenGap.denom q
  have pos : 0 < q.degree := by
    rw [dq]
    exact WithBot.coe_lt_coe.mpr (by omega : 0 < d)
  have hp := (q.tendsto_atTop_of_leadingCoeff_nonneg pos
    (by rw [mq.leadingCoeff]; norm_num)).eventually_gt_atTop 0
  have hs := (r.div_tendsto_atTop_zero_of_degree_lt q hr).abs.eventually
    (gt_mem_nhds (show |(0 : ℚ)| < 1 / D by rw [abs_zero]; positivity))
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℚ)).eventually
      ((hp.and hs).and (r.eventually_atTop_not_isRoot rn)))
  apply (Set.finite_Iio N).subset
  rintro x ⟨z, hz⟩
  by_contra! hx
  obtain ⟨⟨hu, small⟩, ne⟩ := hN x (le_of_not_gt hx)
  have ep : p.eval (x : ℚ) = (z : ℚ)^2 := by
    simp [p, b, f, s, eval_prod]
    exact_mod_cast hz
  have er : r.eval (x : ℚ) = (z : ℚ)^2 - (q.eval (x : ℚ))^2 := by
    rw [show r = p - q^2 from rfl, eval_sub, ep, eval_pow]
  change |r.eval (x : ℚ) / q.eval (x : ℚ)| < 1 / D at small
  rw [er] at small
  obtain ⟨a, ha⟩ := den x
  apply ne
  unfold IsRoot
  rw [er]
  apply EvenGap.gap _ _ D hu (by positivity) (by positivity) small ((z : ℤ)*D-a)
  push_cast
  rw [sub_mul, ha]
