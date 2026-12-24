import OMAReductions.R_oeis_a259899_R2

-- Proof of oeis-a259899.R2.H1 via Jacobi theta inversion and compactness on [1/2, 4].
-- Credit: @faddat

namespace OMA.P_oeis_a259899_R2_H1

open OMA.S_oeis_a259899 OMA.R_oeis_a259899_R2

private lemma summable_pow_exp_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ k * Real.exp (-c * ((j : ℝ) + 1) ^ 2) := by
  have hr : ‖Real.exp (-c)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]
    linarith
  have hsum : Summable fun n : ℕ => (n : ℝ) ^ k * (Real.exp (-c)) ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have hshift : Summable fun j : ℕ => ((j : ℝ) + 1) ^ k * (Real.exp (-c)) ^ (j + 1) := by
    simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum
  refine .of_nonneg_of_le (fun j => by positivity) (fun j => ?_) hshift
  have hsq : ((j : ℝ) + 1) ≤ ((j : ℝ) + 1) ^ 2 := by
    have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    nlinarith
  have hexp : Real.exp (-c * ((j : ℝ) + 1) ^ 2) ≤ (Real.exp (-c)) ^ (j + 1) := by
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    have hj : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    rw [hj]
    nlinarith
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma summable_hd_term {x : ℝ} (hx : 0 < x) :
    Summable fun j : ℕ =>
      ((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * x ^ 2 - 3) *
        Real.exp (-(((j : ℝ) + 1) ^ 2 * x ^ 2)) := by
  have hc : 0 < x ^ 2 := sq_pos_of_pos hx
  have h4 := (summable_pow_exp_sq 4 hc).mul_left (2 * x ^ 2)
  have h2 := (summable_pow_exp_sq 2 hc).mul_left (3 : ℝ)
  refine (h4.sub h2).congr fun j => ?_
  simp only [neg_mul]
  ring_nf

private noncomputable def thetaTail (u : ℝ) : ℝ :=
  2 * ∑' j : ℕ, Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * u)

private noncomputable def thetaS2 (u : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * u)

private noncomputable def thetaS4 (u : ℝ) : ℝ :=
  ∑' j : ℕ, ((j : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * u)

private lemma thetaS2_nonneg (u : ℝ) : 0 ≤ thetaS2 u :=
  tsum_nonneg fun _ => by positivity

private lemma thetaTail_eq_tsum_int {u : ℝ} (hu : 0 < u) :
    1 + thetaTail u = ∑' n : ℤ, Real.exp (-Real.pi * u * (n : ℝ) ^ 2) := by
  have hnat : Summable fun n : ℕ => Real.exp (-Real.pi * u * (n : ℝ) ^ 2) := by
    have h0 := summable_pow_exp_sq 0 (mul_pos Real.pi_pos hu)
    rw [← summable_nat_add_iff 1]
    refine h0.congr fun j => ?_
    simp only [pow_zero, one_mul, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hsum : Summable fun n : ℤ => Real.exp (-Real.pi * u * (n : ℝ) ^ 2) := by
    refine summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, ?_⟩
    simpa only [Int.cast_neg, neg_sq, Int.cast_natCast] using hnat
  have heven : Function.Even fun n : ℤ => Real.exp (-Real.pi * u * (n : ℝ) ^ 2) := by
    intro n
    simp only [Int.cast_neg, neg_sq]
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat heven hsum]
  simp only [Int.cast_zero, sq, mul_zero, Real.exp_zero]
  rw [nsmul_eq_mul]
  norm_num
  congr 1
  unfold thetaTail
  congr 1
  symm
  rw [← (Equiv.pnatEquivNat.symm.tsum_eq fun n : ℕ+ =>
    Real.exp (-(Real.pi * u * ((n : ℝ) * (n : ℝ)))))]
  refine tsum_congr fun j => ?_
  simp only [Equiv.pnatEquivNat_symm_apply, Nat.succPNat_coe]
  push_cast
  ring_nf

private lemma thetaTail_inversion {u : ℝ} (hu : 0 < u) :
    1 + thetaTail u = u ^ (-(1 / 2 : ℝ)) * (1 + thetaTail u⁻¹) := by
  rw [thetaTail_eq_tsum_int hu, thetaTail_eq_tsum_int (inv_pos.mpr hu)]
  have h := Real.tsum_exp_neg_mul_int_sq hu
  simp only [one_div, Real.rpow_neg hu.le] at h ⊢
  simpa [div_eq_mul_inv] using h

private lemma hasDerivAt_thetaTail {u : ℝ} (hu : 0 < u) :
    HasDerivAt thetaTail (-2 * Real.pi * thetaS2 u) u := by
  let δ : ℝ := u / 2
  have hδ : 0 < δ := half_pos hu
  let c : ℝ := Real.pi * δ
  have hc : 0 < c := mul_pos Real.pi_pos hδ
  let g : ℕ → ℝ → ℝ := fun j y => Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y)
  let g' : ℕ → ℝ → ℝ := fun j y =>
    (-Real.pi * ((j : ℝ) + 1) ^ 2) * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y)
  let bound : ℕ → ℝ := fun j => Real.pi * ((j : ℝ) + 1) ^ 2 * Real.exp (-c * ((j : ℝ) + 1) ^ 2)
  have hbound : Summable bound :=
    ((summable_pow_exp_sq 2 hc).mul_left Real.pi).congr fun j => by ring
  have hg : ∀ j y, y ∈ Set.Ioi δ → HasDerivAt (g j) (g' j y) y := by
    intro j y _
    have hlin : HasDerivAt (fun z => (-Real.pi * ((j : ℝ) + 1) ^ 2) * z)
        (-Real.pi * ((j : ℝ) + 1) ^ 2) y :=
      ((hasDerivAt_id y).const_mul (-Real.pi * ((j : ℝ) + 1) ^ 2)).congr_deriv (by ring)
    exact hlin.exp.congr_deriv (by dsimp [g']; ring)
  have hg' : ∀ j y, y ∈ Set.Ioi δ → ‖g' j y‖ ≤ bound j := by
    intro j y hy
    have hnn : 0 ≤ Real.pi * ((j : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y) := by
      positivity
    have hnorm : ‖g' j y‖ = Real.pi * ((j : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y) := by
      rw [Real.norm_eq_abs, ← abs_neg]
      dsimp [g']
      rw [show -(-Real.pi * ((j : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y)) =
        Real.pi * ((j : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y) by ring,
        abs_of_nonneg hnn]
    rw [hnorm]
    dsimp [bound]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg Real.pi_pos.le (sq_nonneg _))
    rw [Real.exp_le_exp]
    have hy' : δ < y := hy
    have hc_le : c ≤ Real.pi * y := by
      dsimp [c]
      nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg ((j : ℝ) + 1)]
  have hg0 : Summable fun j => g j u := by
    have h0 := summable_pow_exp_sq 0 (mul_pos Real.pi_pos hu)
    refine h0.congr fun j => ?_
    simp only [pow_zero, one_mul, g]
    ring_nf
  have hu_mem : u ∈ Set.Ioi δ := by
    change u / 2 < u
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hbound isOpen_Ioi isPreconnected_Ioi
    hg hg' hu_mem hg0 hu_mem
  have hsum_eq : (∑' j : ℕ, g' j u) = -Real.pi * thetaS2 u := by
    unfold thetaS2
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    simp only [g']
    ring
  have hd2 : HasDerivAt thetaTail (2 * (-Real.pi * thetaS2 u)) u := by
    have := hd.const_mul 2
    rw [hsum_eq] at this
    exact this
  convert hd2 using 1
  ring

private lemma hasDerivAt_thetaS2 {u : ℝ} (hu : 0 < u) :
    HasDerivAt thetaS2 (-Real.pi * thetaS4 u) u := by
  let δ : ℝ := u / 2
  have hδ : 0 < δ := half_pos hu
  let c : ℝ := Real.pi * δ
  have hc : 0 < c := mul_pos Real.pi_pos hδ
  let g : ℕ → ℝ → ℝ := fun j y => ((j : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y)
  let g' : ℕ → ℝ → ℝ := fun j y =>
    (-Real.pi * ((j : ℝ) + 1) ^ 4) * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y)
  let bound : ℕ → ℝ := fun j => Real.pi * ((j : ℝ) + 1) ^ 4 * Real.exp (-c * ((j : ℝ) + 1) ^ 2)
  have hbound : Summable bound :=
    ((summable_pow_exp_sq 4 hc).mul_left Real.pi).congr fun j => by ring
  have hg : ∀ j y, y ∈ Set.Ioi δ → HasDerivAt (g j) (g' j y) y := by
    intro j y _
    have hlin : HasDerivAt (fun z => (-Real.pi * ((j : ℝ) + 1) ^ 2) * z)
        (-Real.pi * ((j : ℝ) + 1) ^ 2) y :=
      ((hasDerivAt_id y).const_mul (-Real.pi * ((j : ℝ) + 1) ^ 2)).congr_deriv (by ring)
    exact (hlin.exp.const_mul (((j : ℝ) + 1) ^ 2)).congr_deriv (by dsimp [g']; ring)
  have hg' : ∀ j y, y ∈ Set.Ioi δ → ‖g' j y‖ ≤ bound j := by
    intro j y hy
    have hnn : 0 ≤ Real.pi * ((j : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y) := by
      positivity
    have hnorm : ‖g' j y‖ = Real.pi * ((j : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y) := by
      rw [Real.norm_eq_abs, ← abs_neg]
      dsimp [g']
      rw [show -(-Real.pi * ((j : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y)) =
        Real.pi * ((j : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * y) by ring,
        abs_of_nonneg hnn]
    rw [hnorm]
    dsimp [bound]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [Real.exp_le_exp]
    have hy' : δ < y := hy
    have hc_le : c ≤ Real.pi * y := by
      dsimp [c]
      nlinarith [Real.pi_pos]
    nlinarith [sq_nonneg ((j : ℝ) + 1)]
  have hg0 : Summable fun j => g j u := by
    have h2 := summable_pow_exp_sq 2 (mul_pos Real.pi_pos hu)
    refine h2.congr fun j => ?_
    simp only [g]
    ring_nf
  have hu_mem : u ∈ Set.Ioi δ := by
    change u / 2 < u
    linarith
  have hd := hasDerivAt_tsum_of_isPreconnected hbound isOpen_Ioi isPreconnected_Ioi
    hg hg' hu_mem hg0 hu_mem
  have hsum_eq : (∑' j : ℕ, g' j u) = -Real.pi * thetaS4 u := by
    unfold thetaS4
    rw [← tsum_mul_left]
    refine tsum_congr fun j => ?_
    simp only [g']
    ring
  rw [hsum_eq] at hd
  exact hd

private lemma heightDensity_eq_theta {x : ℝ} (hx : 0 < x) :
    heightDensity x =
      x * (2 * x ^ 2 * thetaS4 (x ^ 2 / Real.pi) - 3 * thetaS2 (x ^ 2 / Real.pi)) := by
  have hs4 : Summable fun j : ℕ =>
      2 * x ^ 2 * (((j : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * (x ^ 2 / Real.pi))) := by
    have h := (summable_pow_exp_sq 4 (sq_pos_of_pos hx)).mul_left (2 * x ^ 2)
    refine h.congr fun j => ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  have hs2 : Summable fun j : ℕ =>
      3 * (((j : ℝ) + 1) ^ 2 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * (x ^ 2 / Real.pi))) := by
    have h := (summable_pow_exp_sq 2 (sq_pos_of_pos hx)).mul_left (3 : ℝ)
    refine h.congr fun j => ?_
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hpi]
  unfold heightDensity thetaS4 thetaS2
  rw [← tsum_mul_left (a := 2 * x ^ 2), ← tsum_mul_left (a := 3), ← hs4.tsum_sub hs2]
  congr 1
  refine tsum_congr fun j => ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * (x ^ 2 / Real.pi)) =
      Real.exp (-(((j : ℝ) + 1) ^ 2 * x ^ 2)) := by
    congr 1
    field_simp [hpi]
  rw [hexp]
  ring

private lemma G_eq_G_rhs {u : ℝ} (hu : 0 < u) :
    u ^ (3 / 2 : ℝ) * (-2 * Real.pi * thetaS2 u) =
      (-1 / 2) * (1 + thetaTail u⁻¹) + 2 * Real.pi * u⁻¹ * thetaS2 u⁻¹ := by
  have h1 : HasDerivAt (fun v => 1 + thetaTail v) (-2 * Real.pi * thetaS2 u) u := by
    simpa using (hasDerivAt_thetaTail hu).const_add 1
  have hpow : HasDerivAt (fun v : ℝ => v ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hinv : HasDerivAt (fun v : ℝ => v⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu.ne'
  have hcomp : HasDerivAt (fun v => 1 + thetaTail v⁻¹)
      ((-2 * Real.pi * thetaS2 u⁻¹) * (-(u ^ 2)⁻¹)) u := by
    have h2 : HasDerivAt (fun v => 1 + thetaTail v) (-2 * Real.pi * thetaS2 u⁻¹) u⁻¹ := by
      simpa using (hasDerivAt_thetaTail (inv_pos.mpr hu)).const_add 1
    exact h2.comp u hinv
  have hprod : HasDerivAt (fun v => v ^ (-(1 / 2 : ℝ)) * (1 + thetaTail v⁻¹))
      (-(1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - 1) * (1 + thetaTail u⁻¹) +
        u ^ (-(1 / 2 : ℝ)) * ((-2 * Real.pi * thetaS2 u⁻¹) * (-(u ^ 2)⁻¹))) u :=
    hpow.mul hcomp
  have heq : Set.EqOn (fun v => 1 + thetaTail v)
      (fun v => v ^ (-(1 / 2 : ℝ)) * (1 + thetaTail v⁻¹)) (Set.Ioi 0) := by
    intro v hv
    exact thetaTail_inversion hv
  have hderiv_eq := heq.deriv isOpen_Ioi hu
  rw [h1.deriv, hprod.deriv] at hderiv_eq
  have hm := congrArg (fun z => u ^ (3 / 2 : ℝ) * z) hderiv_eq
  rw [hm]
  have h32_m12 : u ^ (3 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ)) = u := by
    rw [← Real.rpow_add hu]
    norm_num
  have h32_m32 : u ^ (3 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - 1) = 1 := by
    rw [← Real.rpow_add hu]
    norm_num
  calc
    u ^ (3 / 2 : ℝ) *
        (-(1 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - 1) * (1 + thetaTail u⁻¹) +
          u ^ (-(1 / 2 : ℝ)) * (-2 * Real.pi * thetaS2 u⁻¹ * -(u ^ 2)⁻¹))
      = -(1 / 2 : ℝ) * (u ^ (3 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ) - 1)) * (1 + thetaTail u⁻¹) +
          (u ^ (3 / 2 : ℝ) * u ^ (-(1 / 2 : ℝ))) *
            (-2 * Real.pi * thetaS2 u⁻¹ * -(u ^ 2)⁻¹) := by ring
    _ = -(1 / 2 : ℝ) * 1 * (1 + thetaTail u⁻¹) +
          u * (-2 * Real.pi * thetaS2 u⁻¹ * -(u ^ 2)⁻¹) := by rw [h32_m12, h32_m32]
    _ = (-1 / 2) * (1 + thetaTail u⁻¹) + 2 * Real.pi * u⁻¹ * thetaS2 u⁻¹ := by
          field_simp [hu.ne']

private lemma heightDensity_dual {x : ℝ} (hx : 0 < x) :
    Real.sqrt Real.pi * heightDensity x =
      2 * Real.pi ^ 2 * (Real.pi / x ^ 2) ^ 3 * thetaS4 (Real.pi / x ^ 2) -
        3 * Real.pi * (Real.pi / x ^ 2) ^ 2 * thetaS2 (Real.pi / x ^ 2) := by
  let u : ℝ := x ^ 2 / Real.pi
  have hu : 0 < u := div_pos (sq_pos_of_pos hx) Real.pi_pos
  have huinv : u⁻¹ = Real.pi / x ^ 2 := by simp [u]
  let G : ℝ → ℝ := fun v => v ^ (3 / 2 : ℝ) * (-2 * Real.pi * thetaS2 v)
  let G_rhs : ℝ → ℝ := fun v =>
    (-1 / 2) * (1 + thetaTail v⁻¹) + 2 * Real.pi * v⁻¹ * thetaS2 v⁻¹
  have heq : Set.EqOn G G_rhs (Set.Ioi 0) := fun v hv => G_eq_G_rhs hv
  have hderiv_eq := heq.deriv isOpen_Ioi hu
  have hG : HasDerivAt G
      ((3 / 2 : ℝ) * u ^ ((3 / 2 : ℝ) - 1) * (-2 * Real.pi * thetaS2 u) +
        u ^ (3 / 2 : ℝ) * (-2 * Real.pi * (-Real.pi * thetaS4 u))) u := by
    have hp : HasDerivAt (fun v : ℝ => v ^ (3 / 2 : ℝ))
        ((3 / 2 : ℝ) * u ^ ((3 / 2 : ℝ) - 1)) u :=
      Real.hasDerivAt_rpow_const (Or.inl hu.ne')
    have hs : HasDerivAt (fun v => -2 * Real.pi * thetaS2 v)
        (-2 * Real.pi * (-Real.pi * thetaS4 u)) u :=
      (hasDerivAt_thetaS2 hu).const_mul (-2 * Real.pi)
    exact hp.mul hs
  have hinv : HasDerivAt (fun v : ℝ => v⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu.ne'
  have h1 : HasDerivAt (fun v => (-1 / 2 : ℝ) * (1 + thetaTail v⁻¹))
      ((-1 / 2 : ℝ) * ((-2 * Real.pi * thetaS2 u⁻¹) * (-(u ^ 2)⁻¹))) u := by
    have ht : HasDerivAt (fun v => 1 + thetaTail v) (-2 * Real.pi * thetaS2 u⁻¹) u⁻¹ := by
      simpa using (hasDerivAt_thetaTail (inv_pos.mpr hu)).const_add 1
    exact (ht.comp u hinv).const_mul (-1 / 2)
  have h2 : HasDerivAt (fun v => 2 * Real.pi * v⁻¹ * thetaS2 v⁻¹)
      (2 * Real.pi * (-(u ^ 2)⁻¹) * thetaS2 u⁻¹ +
        2 * Real.pi * u⁻¹ * ((-Real.pi * thetaS4 u⁻¹) * (-(u ^ 2)⁻¹))) u := by
    have ha : HasDerivAt (fun v => 2 * Real.pi * v⁻¹) (2 * Real.pi * (-(u ^ 2)⁻¹)) u :=
      hinv.const_mul (2 * Real.pi)
    have hb : HasDerivAt (fun v => thetaS2 v⁻¹)
        ((-Real.pi * thetaS4 u⁻¹) * (-(u ^ 2)⁻¹)) u :=
      (hasDerivAt_thetaS2 (inv_pos.mpr hu)).comp u hinv
    exact ha.mul hb
  have hGrhs : HasDerivAt G_rhs
      ((-1 / 2) * ((-2 * Real.pi * thetaS2 u⁻¹) * (-(u ^ 2)⁻¹)) +
        (2 * Real.pi * (-(u ^ 2)⁻¹) * thetaS2 u⁻¹ +
          2 * Real.pi * u⁻¹ * ((-Real.pi * thetaS4 u⁻¹) * (-(u ^ 2)⁻¹)))) u := h1.add h2
  rw [hG.deriv, hGrhs.deriv] at hderiv_eq
  have hsqrt : u ^ ((3 / 2 : ℝ) - 1) = x / Real.sqrt Real.pi := by
    have hhalf : (3 / 2 : ℝ) - 1 = 1 / 2 := by norm_num
    rw [hhalf, ← Real.sqrt_eq_rpow]
    dsimp [u]
    rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx.le]
  have hu32 : u ^ (3 / 2 : ℝ) = u * (x / Real.sqrt Real.pi) := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hu, Real.rpow_one, ← Real.sqrt_eq_rpow]
    congr 1
    dsimp [u]
    rw [Real.sqrt_div (sq_nonneg x), Real.sqrt_sq hx.le]
  have hLHS : (3 / 2 : ℝ) * u ^ ((3 / 2 : ℝ) - 1) * (-2 * Real.pi * thetaS2 u) +
      u ^ (3 / 2 : ℝ) * (-2 * Real.pi * (-Real.pi * thetaS4 u)) =
      Real.sqrt Real.pi * heightDensity x := by
    rw [hsqrt, hu32, heightDensity_eq_theta hx]
    have hsqpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have hsne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hpne : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp [u]
    field_simp [hsne, hpne]
    rw [hsqpi]
    ring
  rw [hLHS] at hderiv_eq
  rw [hderiv_eq, huinv]
  dsimp [u]
  field_simp [Real.pi_ne_zero, hx.ne']
  ring

private lemma heightDensity_le_of_small {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    heightDensity x ≤ 1 / 12 := by
  set v : ℝ := Real.pi / x ^ 2
  have hv12 : 12 < v := by
    have hx2 : x ^ 2 ≤ 1 / 4 := by nlinarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hv_ge : 4 * Real.pi ≤ v := by
      dsimp [v]
      rw [le_div_iff₀ (sq_pos_of_pos hx0)]
      nlinarith
    linarith
  have hv_pos : 0 < v := by linarith
  have hdual := heightDensity_dual hx0
  have hS2 : 0 ≤ 3 * Real.pi * v ^ 2 * thetaS2 v := by
    exact mul_nonneg (by positivity) (thetaS2_nonneg v)
  have hupper : Real.sqrt Real.pi * heightDensity x ≤ 2 * Real.pi ^ 2 * v ^ 3 * thetaS4 v := by
    rw [hdual]
    change _ - 3 * Real.pi * v ^ 2 * thetaS2 v ≤ _
    linarith
  have hterm : ∀ j : ℕ,
      v ^ 3 * (((j : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * v)) ≤
        (48 / Real.pi ^ 3) * (Real.exp (-18 : ℝ)) ^ (j + 1) := by
    intro j
    set a : ℝ := (j : ℝ) + 1
    have ha1 : 1 ≤ a := by dsimp [a]; linarith
    have ha4_6 : a ^ 4 ≤ a ^ 6 := pow_le_pow_right₀ ha1 (by norm_num)
    set y : ℝ := Real.pi * a ^ 2 * v / 2
    have hy0 : 0 ≤ y := by positivity
    have hpow := Real.pow_div_factorial_le_exp y hy0 3
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac] at hpow
    have hy3 : v ^ 3 * a ^ 6 ≤ (48 / Real.pi ^ 3) * Real.exp y := by
      have h1 : y ^ 3 = (Real.pi ^ 3 / 8) * (v ^ 3 * a ^ 6) := by
        dsimp [y]; ring
      rw [h1] at hpow
      have hpi3 : 0 < Real.pi ^ 3 := pow_pos Real.pi_pos 3
      calc
        v ^ 3 * a ^ 6 = (48 / Real.pi ^ 3) * ((Real.pi ^ 3 / 8) * (v ^ 3 * a ^ 6) / 6) := by
          field_simp [hpi3.ne']
          ring
        _ ≤ (48 / Real.pi ^ 3) * Real.exp y :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
    have hexp_split : Real.exp (-Real.pi * a ^ 2 * v) =
        Real.exp (-y) * Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [y]; ring
    have hexp_tail : Real.exp (-y) ≤ (Real.exp (-18 : ℝ)) ^ (j + 1) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hj : ((j + 1 : ℕ) : ℝ) = a := by dsimp [a]; push_cast; ring
      rw [hj]
      have hpi3 : 3 < Real.pi := Real.pi_gt_three
      have ha2 : a ≤ a ^ 2 := by nlinarith
      have h36 : 36 ≤ Real.pi * v := by nlinarith
      have h18a : 18 * a ≤ Real.pi * a ^ 2 * v / 2 := by nlinarith
      dsimp [y]
      linarith
    calc
      v ^ 3 * (a ^ 4 * Real.exp (-Real.pi * a ^ 2 * v))
        ≤ v ^ 3 * a ^ 6 * (Real.exp (-y) * Real.exp (-y)) := by
          rw [← hexp_split, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ha4_6 (pow_nonneg hv_pos.le 3))
            (Real.exp_pos _).le
      _ = (v ^ 3 * a ^ 6 * Real.exp (-y)) * Real.exp (-y) := by ring
      _ ≤ (48 / Real.pi ^ 3) * (Real.exp (-18 : ℝ)) ^ (j + 1) := by
          have hcancel : v ^ 3 * a ^ 6 * Real.exp (-y) ≤ 48 / Real.pi ^ 3 := by
            rw [Real.exp_neg]
            calc
              v ^ 3 * a ^ 6 * (Real.exp y)⁻¹ ≤ ((48 / Real.pi ^ 3) * Real.exp y) * (Real.exp y)⁻¹ :=
                mul_le_mul_of_nonneg_right hy3 (inv_nonneg.mpr (Real.exp_pos y).le)
              _ = 48 / Real.pi ^ 3 := by
                field_simp [(Real.exp_pos y).ne']
          exact mul_le_mul hcancel hexp_tail (Real.exp_pos _).le (by positivity)
  set r : ℝ := Real.exp (-18 : ℝ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r ≤ 1 / 972 := by
    have h18 := Real.pow_div_factorial_le_exp (18 : ℝ) (by norm_num) 3
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac] at h18
    have h972 : (972 : ℝ) ≤ Real.exp 18 := by linarith
    dsimp [r]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 18) (by norm_num)]
    linarith
  have hr1 : r < 1 := by linarith
  have hgeo : HasSum (fun j : ℕ => r ^ (j + 1)) (r / (1 - r)) := by
    have h := (hasSum_geometric_of_lt_one hr_pos.le hr1).mul_left r
    simpa only [pow_succ', div_eq_mul_inv] using h
  have hs_v4 : Summable fun j : ℕ =>
      v ^ 3 * (((j : ℝ) + 1) ^ 4 * Real.exp (-Real.pi * ((j : ℝ) + 1) ^ 2 * v)) :=
    ((summable_pow_exp_sq 4 (mul_pos Real.pi_pos hv_pos)).mul_left (v ^ 3)).congr
      fun j => by ring_nf
  have hs_rhs : Summable fun j : ℕ => (48 / Real.pi ^ 3) * r ^ (j + 1) :=
    hgeo.summable.mul_left _
  have hsum_le : v ^ 3 * thetaS4 v ≤ (48 / Real.pi ^ 3) * (r / (1 - r)) := by
    unfold thetaS4
    rw [← tsum_mul_left]
    refine (hs_v4.tsum_le_tsum hterm hs_rhs).trans_eq ?_
    rw [tsum_mul_left, hgeo.tsum_eq]
  have hhd_le : Real.sqrt Real.pi * heightDensity x ≤
      (96 / Real.pi) * (r / (1 - r)) := by
    calc
      Real.sqrt Real.pi * heightDensity x ≤ 2 * Real.pi ^ 2 * (v ^ 3 * thetaS4 v) := by
        linarith
      _ ≤ 2 * Real.pi ^ 2 * ((48 / Real.pi ^ 3) * (r / (1 - r))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (96 / Real.pi) * (r / (1 - r)) := by
        field_simp [Real.pi_ne_zero]
        ring
  have hr_frac : r / (1 - r) ≤ 1 / 971 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hsqrt_pi : 1 < Real.sqrt Real.pi := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  have hnum : (96 / Real.pi) * (r / (1 - r)) ≤ 32 / 971 := by
    have h1 : 96 / Real.pi < 32 := by
      rw [div_lt_iff₀ Real.pi_pos]
      linarith
    exact (mul_le_mul h1.le hr_frac (div_nonneg hr_pos.le (by linarith)) (by norm_num)).trans
      (by norm_num)
  nlinarith [Real.sqrt_pos.mpr Real.pi_pos]

private lemma heightDensity_le_of_large {x : ℝ} (hx : 4 ≤ x) :
    heightDensity x ≤ 1 / 12 := by
  have hx0 : 0 < x := by linarith
  have hterm : ∀ j : ℕ,
      x * (((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * x ^ 2 - 3) *
        Real.exp (-(((j : ℝ) + 1) ^ 2 * x ^ 2))) ≤
        4 * (Real.exp (-8 : ℝ)) ^ (j + 1) := by
    intro j
    set a : ℝ := (j : ℝ) + 1
    have ha1 : 1 ≤ a := by dsimp [a]; linarith
    have ha2 : a ≤ a ^ 2 := by nlinarith
    have hpoly : 2 * a ^ 2 * x ^ 2 - 3 ≤ 2 * a ^ 2 * x ^ 2 := by linarith
    set y : ℝ := a ^ 2 * x ^ 2 / 2
    have hy0 : 0 ≤ y := by positivity
    have hpow := Real.pow_div_factorial_le_exp y hy0 2
    have hfac : ((Nat.factorial 2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hfac] at hpow
    have hy2 : a ^ 4 * x ^ 4 ≤ 8 * Real.exp y := by
      have h1 : y ^ 2 / 2 = a ^ 4 * x ^ 4 / 8 := by dsimp [y]; ring
      linarith
    have hx34 : 2 * x ^ 3 ≤ x ^ 4 / 2 := by
      have hx2 : 0 ≤ x ^ 3 := by positivity
      nlinarith
    have hexp_split : Real.exp (-(a ^ 2 * x ^ 2)) = Real.exp (-y) * Real.exp (-y) := by
      rw [← Real.exp_add]
      congr 1
      dsimp [y]; ring
    have hexp_tail : Real.exp (-y) ≤ (Real.exp (-8 : ℝ)) ^ (j + 1) := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hj : ((j + 1 : ℕ) : ℝ) = a := by dsimp [a]; push_cast; ring
      rw [hj]
      have hx16 : 16 ≤ x ^ 2 := by nlinarith
      have h8a : 8 * a ≤ a ^ 2 * x ^ 2 / 2 := by nlinarith
      dsimp [y]
      linarith
    calc
      x * (a ^ 2 * (2 * a ^ 2 * x ^ 2 - 3) * Real.exp (-(a ^ 2 * x ^ 2)))
        ≤ x * (a ^ 2 * (2 * a ^ 2 * x ^ 2) * Real.exp (-(a ^ 2 * x ^ 2))) := by
          gcongr
      _ = (2 * x ^ 3) * a ^ 4 * Real.exp (-(a ^ 2 * x ^ 2)) := by ring
      _ ≤ (x ^ 4 / 2) * a ^ 4 * (Real.exp (-y) * Real.exp (-y)) := by
          rw [← hexp_split]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx34 (by positivity))
            (by positivity)
      _ = ((1 / 2 : ℝ) * (a ^ 4 * x ^ 4 * Real.exp (-y))) * Real.exp (-y) := by ring
      _ ≤ 4 * (Real.exp (-8 : ℝ)) ^ (j + 1) := by
          have hcancel : (1 / 2 : ℝ) * (a ^ 4 * x ^ 4 * Real.exp (-y)) ≤ 4 := by
            rw [Real.exp_neg]
            calc
              (1 / 2 : ℝ) * (a ^ 4 * x ^ 4 * (Real.exp y)⁻¹)
                ≤ (1 / 2 : ℝ) * (8 * Real.exp y * (Real.exp y)⁻¹) := by
                  gcongr
              _ = 4 := by
                field_simp [(Real.exp_pos y).ne']
                ring
          exact mul_le_mul hcancel hexp_tail (Real.exp_pos _).le (by norm_num)
  set r : ℝ := Real.exp (-8 : ℝ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r ≤ 3 / 256 := by
    have h8 := Real.pow_div_factorial_le_exp (8 : ℝ) (by norm_num) 3
    have hfac : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac] at h8
    have h256 : (256 / 3 : ℝ) ≤ Real.exp 8 := by linarith
    dsimp [r]
    rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos 8) (by norm_num)]
    linarith
  have hr1 : r < 1 := by linarith
  have hgeo : HasSum (fun j : ℕ => r ^ (j + 1)) (r / (1 - r)) := by
    have h := (hasSum_geometric_of_lt_one hr_pos.le hr1).mul_left r
    simpa only [pow_succ', div_eq_mul_inv] using h
  have hs_lhs : Summable fun j : ℕ =>
      x * (((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * x ^ 2 - 3) *
        Real.exp (-(((j : ℝ) + 1) ^ 2 * x ^ 2))) :=
    (summable_hd_term hx0).mul_left x
  have hs_rhs : Summable fun j : ℕ => 4 * r ^ (j + 1) := hgeo.summable.mul_left 4
  unfold heightDensity
  rw [← tsum_mul_left]
  refine (hs_lhs.tsum_le_tsum hterm hs_rhs).trans ?_
  rw [tsum_mul_left, hgeo.tsum_eq]
  have hr_frac : r / (1 - r) ≤ 3 / 253 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma one_twelfth_lt_heightDensity_three_halves :
    (1 / 12 : ℝ) < heightDensity (3 / 2) := by
  have hnonneg : ∀ j : ℕ,
      0 ≤ ((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3) *
        Real.exp (-(((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2)) := by
    intro j
    have ha1 : (1 : ℝ) ≤ (j : ℝ) + 1 := by linarith
    have ha2 : 1 ≤ ((j : ℝ) + 1) ^ 2 := by nlinarith
    have hlin : 0 ≤ 2 * ((j : ℝ) + 1) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3 := by nlinarith
    positivity
  have hle := (summable_hd_term (by norm_num : (0 : ℝ) < 3 / 2)).le_tsum 0 (fun j _ => hnonneg j)
  have hhd : (9 / 4 : ℝ) * Real.exp (-(9 / 4 : ℝ)) ≤ heightDensity (3 / 2) := by
    unfold heightDensity
    calc
      (9 / 4 : ℝ) * Real.exp (-(9 / 4 : ℝ))
        = (3 / 2 : ℝ) * (((0 : ℕ) + 1 : ℝ) ^ 2 * (2 * ((0 : ℕ) + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2 - 3) *
            Real.exp (-(((0 : ℕ) + 1 : ℝ) ^ 2 * (3 / 2 : ℝ) ^ 2))) := by
              simp only [Nat.cast_zero, zero_add]
              ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by norm_num)
  have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hexp14 : Real.exp (1 / 4 : ℝ) < 2 := by
    have hpow4 : (Real.exp (1 / 4 : ℝ)) ^ 4 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]
      norm_num
    by_contra! h
    have h2 : (2 : ℝ) ^ 4 ≤ (Real.exp (1 / 4 : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) h 4
    linarith
  have hexp94 : Real.exp (9 / 4 : ℝ) < 18 := by
    have hsplit : Real.exp (9 / 4 : ℝ) = Real.exp 1 ^ 2 * Real.exp (1 / 4 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      norm_num
    rw [hsplit]
    have hsq : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hinv : (1 / 18 : ℝ) < Real.exp (-(9 / 4 : ℝ)) := by
    rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith
  linarith

private lemma continuousOn_heightDensity_Icc :
    ContinuousOn heightDensity (Set.Icc (1 / 2 : ℝ) 4) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let f : ℕ → Set.Icc (1 / 2 : ℝ) 4 → ℝ := fun j x =>
    (x : ℝ) * (((j : ℝ) + 1) ^ 2 * (2 * ((j : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2 - 3) *
      Real.exp (-(((j : ℝ) + 1) ^ 2 * (x : ℝ) ^ 2)))
  let u : ℕ → ℝ := fun j =>
    4 * (((j : ℝ) + 1) ^ 2 * (32 * ((j : ℝ) + 1) ^ 2 + 3)) *
      Real.exp (-(1 / 4 : ℝ) * ((j : ℝ) + 1) ^ 2)
  have hu : Summable u := by
    have h4 := (summable_pow_exp_sq 4 (by norm_num : (0 : ℝ) < 1 / 4)).mul_left (128 : ℝ)
    have h2 := (summable_pow_exp_sq 2 (by norm_num : (0 : ℝ) < 1 / 4)).mul_left (12 : ℝ)
    refine (h4.add h2).congr fun j => ?_
    simp only [u]
    ring
  have hf_cont : ∀ j, Continuous (f j) := by
    intro j
    dsimp [f]
    fun_prop
  have hf_le : ∀ j (x : Set.Icc (1 / 2 : ℝ) 4), ‖f j x‖ ≤ u j := by
    intro j x
    have hxlo : (1 / 2 : ℝ) ≤ x.1 := x.2.1
    have hxhi : x.1 ≤ 4 := x.2.2
    have hx0 : 0 ≤ x.1 := by linarith
    have hxsq_lo : 1 / 4 ≤ x.1 ^ 2 := by nlinarith
    have hxsq_hi : x.1 ^ 2 ≤ 16 := by nlinarith
    dsimp [f, u]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx0,
      abs_of_nonneg (sq_nonneg _), abs_of_pos (Real.exp_pos _)]
    have habs : |2 * ((j : ℝ) + 1) ^ 2 * x.1 ^ 2 - 3| ≤ 32 * ((j : ℝ) + 1) ^ 2 + 3 := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · nlinarith [sq_nonneg ((j : ℝ) + 1)]
      · nlinarith [sq_nonneg ((j : ℝ) + 1)]
    have hexp : Real.exp (-(((j : ℝ) + 1) ^ 2 * x.1 ^ 2)) ≤
        Real.exp (-(1 / 4 : ℝ) * ((j : ℝ) + 1) ^ 2) := by
      rw [Real.exp_le_exp]
      nlinarith [sq_nonneg ((j : ℝ) + 1)]
    have hinner : ((j : ℝ) + 1) ^ 2 * |2 * ((j : ℝ) + 1) ^ 2 * x.1 ^ 2 - 3| ≤
        ((j : ℝ) + 1) ^ 2 * (32 * ((j : ℝ) + 1) ^ 2 + 3) :=
      mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    calc
      x.1 * (((j : ℝ) + 1) ^ 2 * |2 * ((j : ℝ) + 1) ^ 2 * x.1 ^ 2 - 3| *
          Real.exp (-(((j : ℝ) + 1) ^ 2 * x.1 ^ 2)))
        ≤ 4 * (((j : ℝ) + 1) ^ 2 * (32 * ((j : ℝ) + 1) ^ 2 + 3) *
            Real.exp (-(1 / 4 : ℝ) * ((j : ℝ) + 1) ^ 2)) := by
          gcongr
      _ = 4 * (((j : ℝ) + 1) ^ 2 * (32 * ((j : ℝ) + 1) ^ 2 + 3)) *
            Real.exp (-(1 / 4 : ℝ) * ((j : ℝ) + 1) ^ 2) := by ring
  have hcont := continuous_tsum hf_cont hu hf_le
  refine hcont.congr fun x => ?_
  dsimp [f]
  unfold heightDensity
  rw [tsum_mul_left]

theorem solution_aux : OMA.R_oeis_a259899_R2.H1 := by
  have hne : (Set.Icc (1 / 2 : ℝ) 4).Nonempty := ⟨3 / 2, by norm_num⟩
  obtain ⟨K, hKIcc, hKmax⟩ := isCompact_Icc.exists_isMaxOn hne continuousOn_heightDensity_Icc
  have hKpos : K ∈ Set.Ioi (0 : ℝ) := by
    change 0 < K
    linarith [hKIcc.1]
  refine ⟨K, hKpos, ?_⟩
  intro x hx
  change 0 < x at hx
  have h32 : heightDensity (3 / 2) ≤ heightDensity K := hKmax (by norm_num : (3 / 2 : ℝ) ∈ Set.Icc (1 / 2) 4)
  have hKgt : (1 / 12 : ℝ) < heightDensity K := one_twelfth_lt_heightDensity_three_halves.trans_le h32
  rcases le_or_gt x (1 / 2) with hx1 | hx1
  · exact (heightDensity_le_of_small hx hx1).trans hKgt.le
  · rcases le_or_gt x 4 with hx2 | hx2
    · exact hKmax ⟨hx1.le, hx2⟩
    · exact (heightDensity_le_of_large hx2.le).trans hKgt.le

end OMA.P_oeis_a259899_R2_H1

theorem OMA.solution : OMA.R_oeis_a259899_R2.H1 :=
  OMA.P_oeis_a259899_R2_H1.solution_aux
