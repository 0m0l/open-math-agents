import OMAStatements.S_mo_478065
import Mathlib

-- Credit: @pankajarm

namespace OMA.S_mo_478065

theorem hx_cop_int {a b : ℕ} (h : Nat.Coprime a b) : IsCoprime (a : ℤ) (b : ℤ) :=
  Nat.isCoprime_iff_coprime.2 h

theorem hx_chi_ne (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : PairwiseCoprime p q r) : orbifoldEulerChar p q r ≠ 0 := by
  intro h0
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  have key : ((q * r + p * r + p * q : ℕ) : ℚ) = ((p * q * r : ℕ) : ℚ) := by
    push_cast
    unfold orbifoldEulerChar at h0
    field_simp at h0
    linear_combination h0
  have key' : q * r + p * r + p * q = p * q * r := by exact_mod_cast key
  have hd : p ∣ p * r + p * q + q * r := by
    rw [show p * r + p * q + q * r = p * q * r by rw [← key']; ring]
    exact ⟨q * r, by ring⟩
  have hd2 : p ∣ q * r := (Nat.dvd_add_right ⟨r + q, by ring⟩).1 hd
  have hc : Nat.Coprime p (q * r) := Nat.Coprime.mul_right h.1 h.2.2.symm
  have := Nat.Coprime.eq_one_of_dvd hc hd2
  omega

theorem hx_chi_pos_iff (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    0 < orbifoldEulerChar p q r ↔ p * q * r < q * r + p * r + p * q := by
  have hp0 : (0 : ℚ) < p := by positivity
  have hq0 : (0 : ℚ) < q := by positivity
  have hr0 : (0 : ℚ) < r := by positivity
  have e : orbifoldEulerChar p q r =
      (((q * r + p * r + p * q : ℕ) : ℚ) - ((p * q * r : ℕ) : ℚ)) / ((p : ℚ) * q * r) := by
    unfold orbifoldEulerChar
    push_cast
    field_simp
  rw [e, div_pos_iff_of_pos_right (by positivity), sub_pos]
  exact_mod_cast Iff.rfl

theorem hx_spherical (p q r : ℕ) (hp : 2 ≤ p) (h : PairwiseCoprime p q r)
    (hpq : p < q) (hqr : q < r) (hlt : p * q * r < q * r + p * r + p * q) :
    p = 2 ∧ q = 3 ∧ r = 5 := by
  have hp2 : p = 2 := by
    by_contra hne
    have hp3 : 3 ≤ p := by omega
    have h1 : q * r ≥ p * r := Nat.mul_le_mul_right r hpq.le
    have h2 : q * r ≥ p * q := by nlinarith
    have h3 : p * q * r ≥ 3 * (q * r) := by
      calc p * q * r = p * (q * r) := by ring
        _ ≥ 3 * (q * r) := Nat.mul_le_mul_right _ hp3
    omega
  subst hp2
  have hq3 : q = 3 := by
    by_contra hne
    have hq4 : 4 ≤ q := by omega
    have : q * r ≥ 4 * r := Nat.mul_le_mul_right r hq4
    nlinarith
  subst hq3
  have hr6 : r < 6 := by omega
  refine ⟨rfl, rfl, ?_⟩
  have hc := h.2.2
  interval_cases r
  · exact absurd hc (by decide)
  · rfl

theorem hx_euler_std (e0 : ℤ) (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r) :
    seifertEulerNumber (standardSeifert e0 p q r hp hq hr) * ((p : ℚ) * q * r) =
      -((homologyOrder e0 p q r : ℤ) : ℚ) := by
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  simp only [seifertEulerNumber, standardSeifert, homologyOrder]
  push_cast
  field_simp
  ring

theorem hx_N_cop_p (e0 : ℤ) (p q r : ℕ) (h : PairwiseCoprime p q r) :
    IsCoprime (homologyOrder e0 p q r) (p : ℤ) := by
  have hqr : IsCoprime ((q : ℤ) * r) (p : ℤ) :=
    IsCoprime.mul_left (hx_cop_int h.1.symm) (hx_cop_int h.2.2)
  have e : homologyOrder e0 p q r = (q : ℤ) * r + (p : ℤ) * (e0 * q * r + q + r) := by
    unfold homologyOrder; ring
  rw [e]
  exact hqr.add_mul_left_left _

theorem hx_N_cop_q (e0 : ℤ) (p q r : ℕ) (h : PairwiseCoprime p q r) :
    IsCoprime (homologyOrder e0 p q r) (q : ℤ) := by
  have hqr : IsCoprime ((r : ℤ) * p) (q : ℤ) :=
    IsCoprime.mul_left (hx_cop_int h.2.1.symm) (hx_cop_int h.1)
  have e : homologyOrder e0 p q r = (r : ℤ) * p + (q : ℤ) * (e0 * p * r + p + r) := by
    unfold homologyOrder; ring
  rw [e]
  exact hqr.add_mul_left_left _

theorem hx_N_cop_r (e0 : ℤ) (p q r : ℕ) (h : PairwiseCoprime p q r) :
    IsCoprime (homologyOrder e0 p q r) (r : ℤ) := by
  have hqr : IsCoprime ((p : ℤ) * q) (r : ℤ) :=
    IsCoprime.mul_left (hx_cop_int h.2.2.symm) (hx_cop_int h.2.1)
  have e : homologyOrder e0 p q r = (p : ℤ) * q + (r : ℤ) * (e0 * p * q + p + q) := by
    unfold homologyOrder; ring
  rw [e]
  exact hqr.add_mul_left_left _

theorem hx_N_ne (e0 : ℤ) (p q r : ℕ) (hp : 2 ≤ p) (h : PairwiseCoprime p q r) :
    homologyOrder e0 p q r ≠ 0 := by
  intro h0
  have hc := hx_N_cop_p e0 p q r h
  rw [h0, isCoprime_zero_left, Int.isUnit_iff] at hc
  omega

theorem hx_part1 : ∀ (p q r : ℕ), 2 ≤ p → 2 ≤ q → 2 ≤ r → PairwiseCoprime p q r →
      orbifoldEulerChar p q r ≠ 0 ∧
      ((p < q ∧ q < r) → (0 < orbifoldEulerChar p q r ↔ p = 2 ∧ q = 3 ∧ r = 5)) ∧
      ∀ (e0 : ℤ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r),
        seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 ∧
        homologyOrder e0 p q r ≠ 0 ∧
        Int.gcd (homologyOrder e0 p q r) (p * q * r) = 1 := by
  intro p q r hp hq hr h
  refine ⟨hx_chi_ne p q r hp hq hr h, ?_, ?_⟩
  · rintro ⟨hpq, hqr⟩
    rw [hx_chi_pos_iff p q r hp hq hr]
    constructor
    · exact hx_spherical p q r hp h hpq hqr
    · rintro ⟨rfl, rfl, rfl⟩
      norm_num
  · intro e0 hp hq hr
    have hN := hx_N_ne e0 p q r hp h
    refine ⟨?_, hN, ?_⟩
    · intro h0
      have := hx_euler_std e0 p q r hp hq hr
      rw [h0, zero_mul] at this
      have : ((homologyOrder e0 p q r : ℤ) : ℚ) = 0 := by linarith
      exact hN (by exact_mod_cast this)
    · rw [← Int.isCoprime_iff_gcd_eq_one]
      exact ((hx_N_cop_p e0 p q r h).mul_right (hx_N_cop_q e0 p q r h)).mul_right
        (hx_N_cop_r e0 p q r h)

theorem hx_eq_one_of_dvd {d a b : ℕ} (hc : Nat.Coprime a b) (ha : d ∣ a) (hb : d ∣ b) : d = 1 := by
  have := Nat.dvd_gcd ha hb
  rw [hc] at this
  exact Nat.dvd_one.1 this

theorem hx_card_le {G : Type} [Group G] [Fintype G] (g1 g2 g3 : G)
    (hgen : Subgroup.closure ({g1, g2, g3} : Set G) = ⊤)
    (h1 : g1 = 1) (h2 : g2 = 1) (h3 : g3 = 1) : Fintype.card G ≤ 1 := by
  subst h1 h2 h3
  have hs : ({1, 1, 1} : Set G) = {1} := by simp
  rw [hs, Subgroup.closure_singleton_one] at hgen
  apply Fintype.card_le_one_iff.2
  intro a b
  have ha : a ∈ (⊥ : Subgroup G) := by rw [hgen]; trivial
  have hb : b ∈ (⊥ : Subgroup G) := by rw [hgen]; trivial
  rw [Subgroup.mem_bot] at ha hb
  rw [ha, hb]

theorem hx_six {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : Nat.Coprime a b) : 6 ≤ a * b := by
  by_cases h : a = 2 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := h
    exact absurd hc (by decide)
  · rcases Nat.lt_or_ge a 3 with h' | h'
    · have : a = 2 := by omega
      have : 3 ≤ b := by omega
      nlinarith
    · nlinarith

theorem hx_term {m d e : ℕ} (hdvd : d * e ∣ m) (hm : 0 < m) (hd : 0 < d) (he : 6 ≤ e) :
    6 ≤ m / d := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hm
    · exact h
  rw [show d * e * k = d * (e * k) by ring, Nat.mul_div_cancel_left _ hd]
  nlinarith

theorem hx_part2 : ∀ (p q r : ℕ), 2 ≤ p → 2 ≤ q → 2 ≤ r → PairwiseCoprime p q r →
      ∀ (G : Type) [Group G] [Fintype G] (C : RegularOrbifoldCover p q r G),
        orderOf C.g1 * orderOf C.g2 * orderOf C.g3 ∣ C.degree ∧
        (1 < C.degree →
          2 ≤ orderOf C.g1 ∧ 2 ≤ orderOf C.g2 ∧ 2 ≤ orderOf C.g3 ∧
          (C.numExceptionalFibers = 0 ∨ 6 ≤ C.numExceptionalFibers) ∧
          C.numExceptionalFibers ≠ 3) := by
  intro p q r hp hq hr h G _ _ C
  have d1p : orderOf C.g1 ∣ p := orderOf_dvd_of_pow_eq_one C.hp
  have d2q : orderOf C.g2 ∣ q := orderOf_dvd_of_pow_eq_one C.hq
  have d3r : orderOf C.g3 ∣ r := orderOf_dvd_of_pow_eq_one C.hr
  have c12 : Nat.Coprime (orderOf C.g1) (orderOf C.g2) :=
    Nat.Coprime.coprime_dvd_right d2q (Nat.Coprime.coprime_dvd_left d1p h.1)
  have c23 : Nat.Coprime (orderOf C.g2) (orderOf C.g3) :=
    Nat.Coprime.coprime_dvd_right d3r (Nat.Coprime.coprime_dvd_left d2q h.2.1)
  have c31 : Nat.Coprime (orderOf C.g3) (orderOf C.g1) :=
    Nat.Coprime.coprime_dvd_right d1p (Nat.Coprime.coprime_dvd_left d3r h.2.2)
  have hdvd : orderOf C.g1 * orderOf C.g2 * orderOf C.g3 ∣ C.degree := by
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
    · exact Nat.Coprime.mul_left c31.symm c23
    · exact Nat.Coprime.mul_dvd_of_dvd_of_dvd c12 orderOf_dvd_card orderOf_dvd_card
    · exact orderOf_dvd_card
  refine ⟨hdvd, ?_⟩
  intro hdeg
  have hdeg' : 1 < Fintype.card G := hdeg
  have hprod := C.hprod
  have hgen := C.hgen
  have o1 : 0 < orderOf C.g1 := orderOf_pos _
  have o2 : 0 < orderOf C.g2 := orderOf_pos _
  have o3 : 0 < orderOf C.g3 := orderOf_pos _
  have n1 : orderOf C.g1 ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    rw [h1, one_mul] at hprod
    have e3 : C.g3 = C.g2⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hd3 : orderOf C.g3 = orderOf C.g2 := by rw [e3, orderOf_inv]
    have : orderOf C.g2 = 1 := hx_eq_one_of_dvd h.2.1 d2q (hd3 ▸ d3r)
    rw [orderOf_eq_one_iff] at this
    have h3 : C.g3 = 1 := by rw [e3, this, inv_one]
    have := hx_card_le C.g1 C.g2 C.g3 hgen h1 this h3
    omega
  have n2 : orderOf C.g2 ≠ 1 := by
    intro h2
    rw [orderOf_eq_one_iff] at h2
    rw [h2, mul_one] at hprod
    have e3 : C.g3 = C.g1⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hd3 : orderOf C.g3 = orderOf C.g1 := by rw [e3, orderOf_inv]
    have : orderOf C.g1 = 1 := hx_eq_one_of_dvd h.2.2.symm d1p (hd3 ▸ d3r)
    rw [orderOf_eq_one_iff] at this
    have h3 : C.g3 = 1 := by rw [e3, this, inv_one]
    have := hx_card_le C.g1 C.g2 C.g3 hgen this h2 h3
    omega
  have n3 : orderOf C.g3 ≠ 1 := by
    intro h3
    rw [orderOf_eq_one_iff] at h3
    rw [h3, mul_one] at hprod
    have e2 : C.g2 = C.g1⁻¹ := eq_inv_of_mul_eq_one_right hprod
    have hd2 : orderOf C.g2 = orderOf C.g1 := by rw [e2, orderOf_inv]
    have : orderOf C.g1 = 1 := hx_eq_one_of_dvd h.1 d1p (hd2 ▸ d2q)
    rw [orderOf_eq_one_iff] at this
    have h2 : C.g2 = 1 := by rw [e2, this, inv_one]
    have := hx_card_le C.g1 C.g2 C.g3 hgen this h2 h3
    omega
  have t1 : 2 ≤ orderOf C.g1 := by omega
  have t2 : 2 ≤ orderOf C.g2 := by omega
  have t3 : 2 ≤ orderOf C.g3 := by omega
  have hm : 0 < Fintype.card G := by omega
  have hdvd' : orderOf C.g1 * orderOf C.g2 * orderOf C.g3 ∣ Fintype.card G := hdvd
  have T1 : 6 ≤ Fintype.card G / orderOf C.g1 :=
    hx_term (e := orderOf C.g2 * orderOf C.g3) (by rw [← mul_assoc]; exact hdvd') hm o1
      (hx_six t2 t3 c23)
  have T2 : 6 ≤ Fintype.card G / orderOf C.g2 :=
    hx_term (e := orderOf C.g3 * orderOf C.g1)
      (by rw [show orderOf C.g2 * (orderOf C.g3 * orderOf C.g1) =
        orderOf C.g1 * orderOf C.g2 * orderOf C.g3 by ring]; exact hdvd') hm o2
      (hx_six t3 t1 c31)
  have T3 : 6 ≤ Fintype.card G / orderOf C.g3 :=
    hx_term (e := orderOf C.g1 * orderOf C.g2)
      (by rw [show orderOf C.g3 * (orderOf C.g1 * orderOf C.g2) =
        orderOf C.g1 * orderOf C.g2 * orderOf C.g3 by ring]; exact hdvd') hm o3
      (hx_six t1 t2 c12)
  refine ⟨t1, t2, t3, ?_⟩
  unfold RegularOrbifoldCover.numExceptionalFibers
  split_ifs <;> omega

theorem hx_part4 : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (C : RegularOrbifoldCover 2 5 10 G),
      C.degree = 2 ∧
      C.numExceptionalFibers = 3 ∧
      orbifoldEulerChar 5 5 5 = 2 * orbifoldEulerChar 2 5 10 := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hg2 : g ^ 2 = 1 := by decide
  have hg1 : g ≠ 1 := by decide
  have hord : orderOf g = 2 := orderOf_eq_prime hg2 hg1
  refine ⟨Multiplicative (ZMod 2), inferInstance, inferInstance,
    ⟨g, 1, g, by decide, hg2, one_pow _, by decide, ?_⟩, rfl, ?_, ?_⟩
  · rw [eq_top_iff]
    intro x _
    have hall : ∀ y : Multiplicative (ZMod 2), y = 1 ∨ y = g := by decide
    have hx := hall x
    rcases hx with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (by simp)
  · unfold RegularOrbifoldCover.numExceptionalFibers
    simp only [hord, orderOf_one]
    decide
  · unfold orbifoldEulerChar
    norm_num

theorem hx_zinv (ℓ : ℕ) (n : ℤ) (h : IsCoprime (ℓ : ℤ) n) :
    ∃ a : ZMod ℓ, (n : ZMod ℓ) * a = 1 := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨(v : ZMod ℓ), ?_⟩
  have := congrArg (Int.cast : ℤ → ZMod ℓ) huv
  push_cast at this
  rw [ZMod.natCast_self] at this
  linear_combination this

theorem hx_uniq_inv {ℓ : ℕ} {n a x : ZMod ℓ} (hA : n * a = 1) (hx : n * x + 1 = 0) : x = -a := by
  linear_combination (-x) * hA + a * hx

theorem hx_fwd (e0 : ℤ) (p q r ℓ : ℕ) (φ : PureFiberQuotient e0 p q r ℓ) :
    (ℓ : ℤ) ∣ homologyOrder e0 p q r := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have ha := φ.ha
  have hb := φ.hb
  have hc := φ.hc
  have habc := φ.habc
  unfold homologyOrder
  push_cast
  linear_combination (-((p : ZMod ℓ) * q * r)) * habc + (q : ZMod ℓ) * r * ha +
    (p : ZMod ℓ) * r * hb + (p : ZMod ℓ) * q * hc

theorem hx_cop_ell (e0 : ℤ) (p q r ℓ : ℕ) (h : PairwiseCoprime p q r)
    (hd : (ℓ : ℤ) ∣ homologyOrder e0 p q r) :
    IsCoprime (ℓ : ℤ) p ∧ IsCoprime (ℓ : ℤ) q ∧ IsCoprime (ℓ : ℤ) r :=
  ⟨(hx_N_cop_p e0 p q r h).of_isCoprime_of_dvd_left hd,
    (hx_N_cop_q e0 p q r h).of_isCoprime_of_dvd_left hd,
    (hx_N_cop_r e0 p q r h).of_isCoprime_of_dvd_left hd⟩

theorem hx_bwd (e0 : ℤ) (p q r ℓ : ℕ) (h : PairwiseCoprime p q r)
    (hd : (ℓ : ℤ) ∣ homologyOrder e0 p q r) : Nonempty (PureFiberQuotient e0 p q r ℓ) := by
  obtain ⟨cp, cq, cr⟩ := hx_cop_ell e0 p q r ℓ h hd
  obtain ⟨a, hA⟩ := hx_zinv ℓ p cp
  obtain ⟨b, hB⟩ := hx_zinv ℓ q cq
  obtain ⟨c, hC⟩ := hx_zinv ℓ r cr
  push_cast at hA hB hC
  have hN := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).2 hd
  unfold homologyOrder at hN
  push_cast at hN
  have hN' : -((p : ZMod ℓ) * q + q * r + r * p) = (e0 : ZMod ℓ) * p * q * r := by
    linear_combination -hN
  refine ⟨⟨-a, -b, -c, by linear_combination -hA, by linear_combination -hB,
    by linear_combination -hC, ?_⟩⟩
  calc -a + -b + -c = -((p * a) * (q * b) * c + (q * b) * (r * c) * a + (r * c) * (p * a) * b) := by
        rw [hA, hB, hC]; ring
    _ = -((p : ZMod ℓ) * q + q * r + r * p) * (a * b * c) := by ring
    _ = ((e0 : ZMod ℓ) * p * q * r) * (a * b * c) := by rw [hN']
    _ = (e0 : ZMod ℓ) * (p * a) * (q * b) * (r * c) := by ring
    _ = e0 := by rw [hA, hB, hC]; ring

theorem hx_unique (e0 : ℤ) (p q r ℓ : ℕ) (h : PairwiseCoprime p q r)
    (φ ψ : PureFiberQuotient e0 p q r ℓ) : φ = ψ := by
  have hd := hx_fwd e0 p q r ℓ φ
  obtain ⟨cp, cq, cr⟩ := hx_cop_ell e0 p q r ℓ h hd
  obtain ⟨a, hA⟩ := hx_zinv ℓ p cp
  obtain ⟨b, hB⟩ := hx_zinv ℓ q cq
  obtain ⟨c, hC⟩ := hx_zinv ℓ r cr
  push_cast at hA hB hC
  obtain ⟨fa, fb, fc, ha, hb, hc, habc⟩ := φ
  obtain ⟨fa', fb', fc', ha', hb', hc', habc'⟩ := ψ
  have e1 := hx_uniq_inv hA ha
  have e2 := hx_uniq_inv hB hb
  have e3 := hx_uniq_inv hC hc
  have e1' := hx_uniq_inv hA ha'
  have e2' := hx_uniq_inv hB hb'
  have e3' := hx_uniq_inv hC hc'
  subst e1 e2 e3 e1' e2' e3'
  rfl

theorem hx_inv_int {ℓ n : ℤ} (h : IsCoprime ℓ n) :
    ∃ b : ℤ, (ℓ * b - 1) % n = 0 ∧ Int.gcd b n = 1 ∧ IsCoprime n ℓ ∧ ∃ v : ℤ, ℓ * b + v * n = 1 := by
  obtain ⟨u, v, huv⟩ := h
  refine ⟨u, ?_, ?_, ?_, v, by linear_combination huv⟩
  · exact Int.emod_eq_zero_of_dvd ⟨-v, by linear_combination huv⟩
  · rw [← Int.isCoprime_iff_gcd_eq_one]
    exact ⟨ℓ, v, by linear_combination huv⟩
  · exact ⟨v, u, by linear_combination huv⟩

theorem hx_exists (e0 : ℤ) (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : PairwiseCoprime p q r) (ℓ : ℕ) (hℓ : 1 ≤ ℓ)
    (hd : (ℓ : ℤ) ∣ homologyOrder e0 p q r) :
    ∃ M' : SeifertSpace,
      M'.p = p ∧ M'.q = q ∧ M'.r = r ∧
      ((ℓ : ℤ) * M'.b1 - 1) % (p : ℤ) = 0 ∧
      ((ℓ : ℤ) * M'.b2 - 1) % (q : ℤ) = 0 ∧
      ((ℓ : ℤ) * M'.b3 - 1) % (r : ℤ) = 0 ∧
      IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' 1 ℓ ∧
      (ℓ : ℚ) = seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
        seifertEulerNumber M' := by
  obtain ⟨cp, cq, cr⟩ := hx_cop_ell e0 p q r ℓ h hd
  obtain ⟨b1, hb1, hg1, cp', v1, hv1⟩ := hx_inv_int cp
  obtain ⟨b2, hb2, hg2, cq', v2, hv2⟩ := hx_inv_int cq
  obtain ⟨b3, hb3, hg3, cr', v3, hv3⟩ := hx_inv_int cr
  obtain ⟨N', hN'⟩ := hd
  have hNdef : homologyOrder e0 p q r =
      e0 * (p : ℤ) * q * r + (p : ℤ) * q + (q : ℤ) * r + (r : ℤ) * p := rfl
  set X : ℤ := N' - b1 * q * r - b2 * p * r - b3 * p * q with hX
  have dp : (p : ℤ) ∣ X := by
    apply cp'.dvd_of_dvd_mul_left
    refine ⟨e0 * q * r + q + r + v1 * q * r - ℓ * b2 * r - ℓ * b3 * q, ?_⟩
    rw [hX]
    linear_combination (-1 : ℤ) * hN' + hNdef - (q : ℤ) * r * hv1
  have dq : (q : ℤ) ∣ X := by
    apply cq'.dvd_of_dvd_mul_left
    refine ⟨e0 * p * r + p + r + v2 * p * r - ℓ * b1 * r - ℓ * b3 * p, ?_⟩
    rw [hX]
    linear_combination (-1 : ℤ) * hN' + hNdef - (p : ℤ) * r * hv2
  have dr : (r : ℤ) ∣ X := by
    apply cr'.dvd_of_dvd_mul_left
    refine ⟨e0 * p * q + p + q + v3 * p * q - ℓ * b1 * q - ℓ * b2 * p, ?_⟩
    rw [hX]
    linear_combination (-1 : ℤ) * hN' + hNdef - (p : ℤ) * q * hv3
  have cpq_r : IsCoprime ((p : ℤ) * q) r :=
    IsCoprime.mul_left (hx_cop_int h.2.2.symm) (hx_cop_int h.2.1)
  have dpqr : (p : ℤ) * q * r ∣ X :=
    cpq_r.mul_dvd ((hx_cop_int h.1).mul_dvd dp dq) dr
  obtain ⟨e0', he0'⟩ := dpqr
  let M' : SeifertSpace := ⟨e0', p, q, r, b1, b2, b3, hp, hq, hr, hg1, hg2, hg3⟩
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hq0 : (q : ℚ) ≠ 0 := by positivity
  have hr0 : (r : ℚ) ≠ 0 := by positivity
  have hl0 : (ℓ : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  have hE : seifertEulerNumber M' =
      ((1 : ℕ) : ℚ) / (ℓ : ℚ) * seifertEulerNumber (standardSeifert e0 p q r hp hq hr) := by
    have h1 : ((N' - b1 * q * r - b2 * p * r - b3 * p * q : ℤ) : ℚ) =
        ((p * q * r * e0' : ℤ) : ℚ) := by rw [← hX, he0']
    have h2 : ((e0 * (p : ℤ) * q * r + (p : ℤ) * q + (q : ℤ) * r + (r : ℤ) * p : ℤ) : ℚ) =
        ((ℓ * N' : ℤ) : ℚ) := by rw [← hNdef, hN']
    push_cast at h1 h2
    have hstd := hx_euler_std e0 p q r hp hq hr
    have hpqr : (p : ℚ) * q * r ≠ 0 := by positivity
    have hM' : seifertEulerNumber M' * ((p : ℚ) * q * r) = -(N' : ℚ) := by
      have t1 : (b1 : ℚ) / p * ((p : ℚ) * q * r) = b1 * q * r := by field_simp
      have t2 : (b2 : ℚ) / q * ((p : ℚ) * q * r) = b2 * p * r := by field_simp
      have t3 : (b3 : ℚ) / r * ((p : ℚ) * q * r) = b3 * p * q := by field_simp
      simp only [seifertEulerNumber, M']
      linear_combination (-1 : ℚ) * t1 - t2 - t3 + h1
    apply mul_right_cancel₀ hpqr
    rw [hM', mul_assoc, hstd]
    have hNq : ((homologyOrder e0 p q r : ℤ) : ℚ) = (ℓ : ℚ) * N' := by
      rw [hN']; push_cast; ring
    rw [hNq]
    field_simp
    simp
  refine ⟨M', rfl, rfl, rfl, hb1, hb2, hb3, ⟨le_refl 1, hℓ, by show orbifoldEulerChar p q r = ((1 : ℕ) : ℚ) * orbifoldEulerChar p q r; simp, hE⟩, ?_⟩
  have hne : seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 :=
    ((hx_part1 p q r hp hq hr h).2.2 e0 hp hq hr).1
  rw [hE]
  push_cast
  field_simp

theorem hx_general (e0 : ℤ) (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r)
    (h : PairwiseCoprime p q r) (M' : SeifertSpace) (m ℓ : ℕ)
    (hc : IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' m ℓ) :
    (m : ℚ) = orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r ∧
    (ℓ : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) *
      (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
        seifertEulerNumber M') ∧
    ((m * ℓ : ℕ) : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) ^ 2 *
      (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
        seifertEulerNumber M') := by
  obtain ⟨hm, hℓ, hchi, he⟩ := hc
  have hchi0 : orbifoldEulerChar p q r ≠ 0 := hx_chi_ne p q r hp hq hr h
  have hne : seifertEulerNumber (standardSeifert e0 p q r hp hq hr) ≠ 0 :=
    ((hx_part1 p q r hp hq hr h).2.2 e0 hp hq hr).1
  have hchi' : orbifoldEulerChar (standardSeifert e0 p q r hp hq hr).p
      (standardSeifert e0 p q r hp hq hr).q (standardSeifert e0 p q r hp hq hr).r =
      orbifoldEulerChar p q r := rfl
  rw [hchi'] at hchi
  have hm0 : (m : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ m := by exact_mod_cast hm
    linarith
  have hl0 : (ℓ : ℚ) ≠ 0 := by
    have : (1 : ℚ) ≤ ℓ := by exact_mod_cast hℓ
    linarith
  rw [hchi, he]
  refine ⟨?_, ?_, ?_⟩
  · field_simp
  · field_simp
  · push_cast
    field_simp

theorem hx_part3 : ∀ (p q r : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hr : 2 ≤ r), PairwiseCoprime p q r →
      ∀ (e0 : ℤ),
        (∀ (ℓ : ℕ), 1 ≤ ℓ →
          (Nonempty (PureFiberQuotient e0 p q r ℓ) ↔ (ℓ : ℤ) ∣ homologyOrder e0 p q r) ∧
          (∀ φ ψ : PureFiberQuotient e0 p q r ℓ, φ = ψ) ∧
          ((ℓ : ℤ) ∣ homologyOrder e0 p q r →
            ∃ M' : SeifertSpace,
              M'.p = p ∧ M'.q = q ∧ M'.r = r ∧
              ((ℓ : ℤ) * M'.b1 - 1) % (p : ℤ) = 0 ∧
              ((ℓ : ℤ) * M'.b2 - 1) % (q : ℤ) = 0 ∧
              ((ℓ : ℤ) * M'.b3 - 1) % (r : ℤ) = 0 ∧
              IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' 1 ℓ ∧
              (ℓ : ℚ) = seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
                seifertEulerNumber M')) ∧
        (∀ (M' : SeifertSpace) (m ℓ : ℕ),
          IsFiberCoverData (standardSeifert e0 p q r hp hq hr) M' m ℓ →
          (m : ℚ) = orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r ∧
          (ℓ : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) *
            (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
              seifertEulerNumber M') ∧
          ((m * ℓ : ℕ) : ℚ) = (orbifoldEulerChar M'.p M'.q M'.r / orbifoldEulerChar p q r) ^ 2 *
            (seifertEulerNumber (standardSeifert e0 p q r hp hq hr) /
              seifertEulerNumber M')) := by
  intro p q r hp hq hr h e0
  refine ⟨fun ℓ hℓ => ⟨⟨fun ⟨φ⟩ => hx_fwd e0 p q r ℓ φ, hx_bwd e0 p q r ℓ h⟩,
    hx_unique e0 p q r ℓ h, hx_exists e0 p q r hp hq hr h ℓ hℓ⟩,
    fun M' m ℓ hc => hx_general e0 p q r hp hq hr h M' m ℓ hc⟩

end OMA.S_mo_478065

theorem OMA.solution : type_of% @OMA.S_mo_478065.main :=
  ⟨OMA.S_mo_478065.hx_part1, OMA.S_mo_478065.hx_part2, OMA.S_mo_478065.hx_part3,
    OMA.S_mo_478065.hx_part4⟩
