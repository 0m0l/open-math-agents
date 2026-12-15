import OMAStatements.S_mo_490751
import Mathlib

open Complex Filter Topology

namespace M490751

noncomputable def ac (c : ℂ) (n : ℕ) : ℂ := c ^ padicValNat 2 n

def gmap (p : ℕ × {m : ℕ // Odd m}) : ℕ := 2 ^ p.1 * p.2.1

theorem odd_ne_zero {m : ℕ} (hm : Odd m) : m ≠ 0 := by
  rintro rfl
  exact Nat.not_odd_zero hm

theorem v2_gmap (k m : ℕ) (hm : Odd m) : padicValNat 2 (2 ^ k * m) = k := by
  have hm0 : m ≠ 0 := odd_ne_zero hm
  have hnd : ¬ 2 ∣ m := by
    rw [← even_iff_two_dvd, Nat.not_even_iff_odd]; exact hm
  rw [padicValNat.mul (pow_ne_zero _ two_ne_zero) hm0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem gmap_inj : Function.Injective gmap := by
  rintro ⟨k, m, hm⟩ ⟨k', m', hm'⟩ h
  simp only [gmap] at h
  have hk : k = k' := by rw [← v2_gmap k m hm, h, v2_gmap k' m' hm']
  subst hk
  have : m = m' := Nat.eq_of_mul_eq_mul_left (by positivity) h
  subst this
  rfl

theorem gmap_ne_zero (p : ℕ × {m : ℕ // Odd m}) : gmap p ≠ 0 :=
  Nat.mul_ne_zero (pow_ne_zero _ two_ne_zero) (odd_ne_zero p.2.2)

theorem mem_range_gmap (n : ℕ) (hn : n ≠ 0) : n ∈ Set.range gmap := by
  obtain ⟨e, n', h2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn 2 (by norm_num)
  have hodd : Odd n' := by
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]; exact h2
  exact ⟨(e, ⟨n', hodd⟩), rfl⟩

theorem term_gmap (c s : ℂ) (p : ℕ × {m : ℕ // Odd m}) :
    LSeries.term (ac c) s (gmap p) = (c * (2 : ℂ) ^ (-s)) ^ p.1 * (1 / (p.2.1 : ℂ) ^ s) := by
  rw [LSeries.term_of_ne_zero (gmap_ne_zero p)]
  obtain ⟨k, m, hm⟩ := p
  simp only [ac, gmap, v2_gmap k m hm]
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow, Nat.cast_pow,
    ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, Nat.cast_ofNat, Complex.cpow_neg]
  ring

theorem norm_q_lt (c s : ℂ) (hc : ‖c‖ ≤ 2) (hs : 1 < s.re) : ‖c * (2 : ℂ) ^ (-s)‖ < 1 := by
  rw [norm_mul]
  have h2 : ‖(2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (-s.re) := by
    have := Complex.norm_natCast_cpow_of_pos (n := 2) (by norm_num) (-s)
    simpa using this
  rw [h2]
  have h3 : (2 : ℝ) ^ (-s.re) < 1 / 2 := by
    rw [Real.rpow_neg (by norm_num)]
    have : (2 : ℝ) < 2 ^ s.re := by
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
        _ < 2 ^ s.re := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hs
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) this
  have h4 : 0 ≤ (2 : ℝ) ^ (-s.re) := by positivity
  nlinarith [norm_nonneg c]

noncomputable def Osum (s : ℂ) : ℂ := ∑' m : {m : ℕ // Odd m}, 1 / (m.1 : ℂ) ^ s

theorem summ_odd (s : ℂ) (hs : 1 < s.re) :
    Summable (fun m : {m : ℕ // Odd m} => ‖1 / (m.1 : ℂ) ^ s‖) := by
  have h := summable_norm_iff.mpr (Complex.summable_one_div_nat_cpow.mpr hs)
  exact h.comp_injective Subtype.val_injective

theorem summ_geo (c s : ℂ) (hc : ‖c‖ ≤ 2) (hs : 1 < s.re) :
    Summable (fun k : ℕ => ‖(c * (2 : ℂ) ^ (-s)) ^ k‖) := by
  simp_rw [norm_pow]
  exact summable_geometric_of_lt_one (norm_nonneg _) (norm_q_lt c s hc hs)

theorem key (c s : ℂ) (hc : ‖c‖ ≤ 2) (hs : 1 < s.re) :
    LSeriesSummable (ac c) s ∧ LSeries (ac c) s = (1 - c * (2 : ℂ) ^ (-s))⁻¹ * Osum s := by
  have hzero : ∀ x ∉ Set.range gmap, LSeries.term (ac c) s x = 0 := by
    intro x hx
    by_cases h0 : x = 0
    · rw [h0, LSeries.term_zero]
    · exact absurd (mem_range_gmap x h0) hx
  have hprod := summable_mul_of_summable_norm (summ_geo c s hc hs) (summ_odd s hs)
  have hcomp : LSeries.term (ac c) s ∘ gmap =
      fun p : ℕ × {m : ℕ // Odd m} => (c * (2 : ℂ) ^ (-s)) ^ p.1 * (1 / (p.2.1 : ℂ) ^ s) := by
    funext p; exact term_gmap c s p
  constructor
  · unfold LSeriesSummable
    rw [← Function.Injective.summable_iff gmap_inj hzero, hcomp]
    exact hprod
  · unfold LSeries
    have hsupp : Function.support (LSeries.term (ac c) s) ⊆ Set.range gmap := by
      intro x hx
      by_contra hx'
      exact hx (hzero x hx')
    rw [← Function.Injective.tsum_eq gmap_inj hsupp]
    have : (fun p => LSeries.term (ac c) s (gmap p)) =
        fun p : ℕ × {m : ℕ // Odd m} => (c * (2 : ℂ) ^ (-s)) ^ p.1 * (1 / (p.2.1 : ℂ) ^ s) := hcomp
    rw [this, ← tsum_mul_tsum_of_summable_norm (summ_geo c s hc hs) (summ_odd s hs),
      tsum_geometric_of_norm_lt_one (norm_q_lt c s hc hs)]
    rfl

theorem ac_one : ac 1 = 1 := by
  funext n; simp [ac]

theorem Osum_eq (s : ℂ) (hs : 1 < s.re) : Osum s = (1 - (2 : ℂ) ^ (-s)) * riemannZeta s := by
  have h := (key 1 s (by simp) hs).2
  rw [ac_one, LSeries_one_eq_riemannZeta hs, one_mul] at h
  have hne : (1 - (2 : ℂ) ^ (-s)) ≠ 0 := by
    intro h0
    have := norm_q_lt 1 s (by simp) hs
    rw [one_mul] at this
    rw [sub_eq_zero] at h0
    rw [← h0, norm_one] at this
    exact lt_irrefl _ this
  rw [h, mul_inv_cancel_left₀ hne]

/-- 2^(-s) as an entire function -/
noncomputable def q (s : ℂ) : ℂ := (2 : ℂ) ^ (-s)

theorem q_diff : Differentiable ℂ q :=
  (differentiable_id.neg).const_cpow (Or.inl two_ne_zero)

theorem q_one : q 1 = 1 / 2 := by
  simp [q, Complex.cpow_neg_one]

noncomputable def phi : ℂ → ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1

theorem phi_an : AnalyticAt ℂ phi 1 := by
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
  · filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z ≠ 1 := hz
    have hd : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) z :=
      (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hz')
    apply hd.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hz'] with w hw
    simp [phi, Function.update_of_ne hw]
  · unfold phi
    rw [continuousAt_update_same]
    exact riemannZeta_residue_one

theorem phi_one : phi 1 = 1 := by simp [phi]

theorem phi_ne (s : ℂ) (hs : s ≠ 1) : phi s = (s - 1) * riemannZeta s := by
  simp [phi, Function.update_of_ne hs]

noncomputable def hden (s : ℂ) : ℂ := 1 - 2 * q s

theorem hden_diff : Differentiable ℂ hden :=
  (differentiable_const 1).sub ((differentiable_const 2).mul q_diff)

noncomputable def psi : ℂ → ℂ := dslope hden 1

theorem psi_an : AnalyticAt ℂ psi 1 := by
  have : DifferentiableOn ℂ psi Set.univ :=
    (Complex.differentiableOn_dslope Filter.univ_mem).mpr hden_diff.differentiableOn
  exact (differentiableOn_univ.mp this).analyticAt 1

theorem hden_one : hden 1 = 0 := by
  rw [hden, q_one]; norm_num

theorem hden_eq (s : ℂ) : hden s = (s - 1) * psi s := by
  have := sub_smul_dslope hden 1 s
  rw [hden_one, sub_zero, smul_eq_mul] at this
  rw [← this]; rfl

theorem log2_ne : Complex.log 2 ≠ 0 := by
  intro h0
  have := Complex.exp_log (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [h0, Complex.exp_zero] at this
  norm_num at this

theorem psi_one : psi 1 = Complex.log 2 := by
  rw [psi, dslope_same]
  have hq : HasDerivAt q ((2 : ℂ) ^ (-(1 : ℂ)) * Complex.log 2 * (-1)) 1 :=
    ((hasDerivAt_id (1 : ℂ)).neg).const_cpow (Or.inl two_ne_zero)
  have hh : HasDerivAt hden (0 - 2 * ((2 : ℂ) ^ (-(1 : ℂ)) * Complex.log 2 * (-1))) 1 :=
    (hasDerivAt_const (1 : ℂ) (1 : ℂ)).sub (hq.const_mul 2)
  rw [hh.deriv, Complex.cpow_neg_one]
  ring

theorem psi_one_ne : psi 1 ≠ 0 := by rw [psi_one]; exact log2_ne

noncomputable def Ff (s : ℂ) : ℂ := riemannZeta s * (1 - q s) / (1 + 2 * q s)
noncomputable def Gf (s : ℂ) : ℂ := riemannZeta s * (1 - q s) / hden s

noncomputable def gF (s : ℂ) : ℂ := phi s * (1 - q s) / (1 + 2 * q s)
noncomputable def gG (s : ℂ) : ℂ := phi s * (1 - q s) / psi s

theorem gF_an : AnalyticAt ℂ gF 1 := by
  have hq := q_diff.analyticAt 1
  show AnalyticAt ℂ (fun s => phi s * (1 - q s) / (1 + 2 * q s)) 1
  refine AnalyticAt.div (phi_an.mul (analyticAt_const.sub hq)) (analyticAt_const.add (analyticAt_const.mul hq)) ?_
  simp only [q_one]; norm_num

theorem gG_an : AnalyticAt ℂ gG 1 := by
  have hq := q_diff.analyticAt 1
  show AnalyticAt ℂ (fun s => phi s * (1 - q s) / psi s) 1
  exact AnalyticAt.div (phi_an.mul (analyticAt_const.sub hq)) psi_an psi_one_ne

theorem gF_ne : gF 1 ≠ 0 := by
  rw [gF, phi_one, q_one]; norm_num

theorem gG_ne : gG 1 ≠ 0 := by
  rw [gG, phi_one, q_one]
  exact div_ne_zero (by norm_num) psi_one_ne

theorem F_ev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), Ff z = (z - 1) ^ (-1 : ℤ) • gF z := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [Ff, gF, phi_ne z hz, smul_eq_mul, zpow_neg_one]
  field_simp

theorem G_ev : ∀ᶠ z in 𝓝[≠] (1 : ℂ), Gf z = (z - 1) ^ (-2 : ℤ) • gG z := by
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  rw [Gf, gG, phi_ne z hz, smul_eq_mul, hden_eq, zpow_neg, zpow_two]
  by_cases hp : psi z = 0
  · simp [hp]
  · field_simp

theorem mero_of (g : ℂ → ℂ) (hg : AnalyticAt ℂ g 1) (n : ℤ) (f : ℂ → ℂ)
    (hf : ∀ᶠ z in 𝓝[≠] (1 : ℂ), f z = (z - 1) ^ n • g z) : MeromorphicAt f 1 := by
  have h1 : MeromorphicAt (fun z : ℂ => (z - 1) ^ n • g z) 1 :=
    ((analyticAt_id.sub analyticAt_const).meromorphicAt.zpow n).smul hg.meromorphicAt
  exact h1.congr (Filter.EventuallyEq.symm hf)

end M490751

open M490751 in
theorem OMA.solution : type_of% @OMA.S_mo_490751.main := by
  refine ⟨ac (-2), ?_, ?_, ?_, ?_, ?_⟩
  · simp [ac]
  · intro m n hm hn
    simp only [ac]
    rw [padicValNat.mul hm hn, pow_add]
  · intro s hs
    exact (key (-2) s (by simp) hs).1
  · refine ⟨Ff, mero_of gF gF_an (-1) Ff F_ev, ?_, ?_⟩
    · rw [meromorphicOrderAt_eq_int_iff (mero_of gF gF_an (-1) Ff F_ev)]
      exact ⟨gF, gF_an, gF_ne, F_ev⟩
    · intro s hs
      rw [(key (-2) s (by simp) hs).2, Osum_eq s hs, Ff]
      simp only [q]
      rw [show (1 - (-2) * (2 : ℂ) ^ (-s)) = 1 + 2 * (2 : ℂ) ^ (-s) by ring, div_eq_mul_inv]
      ring
  · have hnorm : (fun n => ((‖ac (-2) n‖ : ℝ) : ℂ)) = ac 2 := by
      funext n
      simp [ac, norm_pow]
    rw [hnorm]
    refine ⟨Gf, mero_of gG gG_an (-2) Gf G_ev, ?_, ?_⟩
    · rw [meromorphicOrderAt_eq_int_iff (mero_of gG gG_an (-2) Gf G_ev)]
      exact ⟨gG, gG_an, gG_ne, G_ev⟩
    · intro s hs
      rw [(key 2 s (by simp) hs).2, Osum_eq s hs, Gf, hden]
      simp only [q]
      rw [div_eq_mul_inv]
      ring
