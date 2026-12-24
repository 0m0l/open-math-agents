import OMAStatements.S_mo_435648
import Mathlib

namespace OMA_H_S
open Real

lemma d1 (lam : ℝ) (h : lam ≠ 0) (w : ℝ) :
    HasDerivAt (fun w => lam * cosh (w / lam)) (sinh (w / lam)) w := by
  have := (((hasDerivAt_id w).div_const lam).cosh).const_mul lam
  refine this.congr_deriv ?_
  simp only [id]; field_simp

lemma dlam (z lam : ℝ) (h : lam ≠ 0) :
    HasDerivAt (fun l => l * cosh (z / l)) (cosh (z/lam) - z/lam * sinh (z/lam)) lam := by
  have h1 : HasDerivAt (fun l => z / l) (-z / lam^2) lam := by
    have := (hasDerivAt_const lam z).div (hasDerivAt_id lam) h
    refine this.congr_deriv ?_
    simp
  have := (hasDerivAt_id lam).mul h1.cosh
  refine this.congr_deriv ?_
  simp only [id]; field_simp; ring

lemma tmono : StrictMonoOn (fun u => u * sinh u - cosh u) (Set.Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0)
  · exact Continuous.continuousOn (by fun_prop)
  · intro x hx
    rw [interior_Ici] at hx
    have : HasDerivAt (fun u => u * sinh u - cosh u) (x * cosh x) x := by
      refine (((hasDerivAt_id x).mul (hasDerivAt_sinh x)).sub (hasDerivAt_cosh x)).congr_deriv ?_
      simp
    rw [this.deriv]
    exact mul_pos hx (cosh_pos x)

lemma teq (u : ℝ) : u * tanh u = 1 ↔ u * sinh u - cosh u = 0 := by
  have := (cosh_pos u).ne'
  rw [tanh_eq_sinh_div_cosh]
  field_simp
  constructor <;> intro h <;> linarith

lemma anti (u0 z : ℝ) (h0 : 0 < u0) (h : u0 * tanh u0 = 1) (hz : u0 ≤ z) :
    StrictAntiOn (fun lam : ℝ => lam * cosh (z / lam)) (Set.Ioc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
  · intro x hx
    exact (dlam z x hx.1.ne').continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(dlam z x hx.1.ne').deriv]
    have hzpos : 0 < z := lt_of_lt_of_le h0 hz
    have : u0 < z / x := by
      rw [lt_div_iff₀ hx.1]
      nlinarith [hx.2]
    have := tmono (Set.mem_Ici.2 h0.le) (Set.mem_Ici.2 (h0.le.trans this.le)) this
    have e := (teq u0).1 h
    simp only at this
    linarith

lemma lt1 (u0 z lam : ℝ) (h0 : 0 < u0) (h : u0 * tanh u0 = 1) (hz : u0 ≤ z)
    (l0 : 0 < lam) (l1 : lam < 1) : cosh z < lam * cosh (z / lam) := by
  have := anti u0 z h0 h hz ⟨l0, l1.le⟩ ⟨one_pos, le_rfl⟩ l1
  simpa using this

lemma fmono (lam : ℝ) (l : 0 < lam) :
    StrictMonoOn (fun z => (lam * cosh (z / lam))^2 + z^2) (Set.Ici 0) := by
  intro a ha b hb hab
  have ha' : (0:ℝ) ≤ a := ha
  have h1 : cosh (a/lam) ≤ cosh (b/lam) := by
    rw [cosh_le_cosh, abs_of_nonneg (div_nonneg ha' l.le), abs_of_nonneg (div_nonneg (ha'.trans hab.le) l.le)]
    exact div_le_div_of_nonneg_right hab.le l.le
  have h2 : (lam * cosh (a/lam))^2 ≤ (lam * cosh (b/lam))^2 :=
    pow_le_pow_left₀ (mul_nonneg l.le (cosh_pos _).le) (mul_le_mul_of_nonneg_left h1 l.le) 2
  have h3 : a^2 < b^2 := pow_lt_pow_left₀ hab ha' two_ne_zero
  simp only
  linarith

lemma small (R eps : ℝ) (he : 0 < eps) : ∃ delta : ℝ, 0 < delta ∧
    ∀ lam : ℝ, 0 < lam → lam < delta → R < lam * cosh (eps / lam) := by
  refine ⟨eps^2 / (2 * (|R|+1)), by positivity, fun lam l h => ?_⟩
  have h1 : 1 + (eps/lam)^2/2 ≤ cosh (eps/lam) := by
    have hx : 0 ≤ eps/lam := by positivity
    have a := self_le_sinh_iff.2 (show 0 ≤ eps/lam/2 by positivity)
    have b : cosh (eps/lam) = 1 + 2 * sinh (eps/lam/2)^2 := by
      have := cosh_two_mul (eps/lam/2)
      rw [show 2 * (eps/lam/2) = eps/lam by ring, cosh_sq] at this
      linarith
    nlinarith
  rw [lt_div_iff₀ (by positivity)] at h
  have h2 : R < eps^2/(2*lam) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [le_abs_self R]
  have h3 : lam * (1 + (eps/lam)^2/2) = lam + eps^2/(2*lam) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 l.le]

end OMA_H_S

open Real OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_435648.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro lam z l r
    have e1 : deriv r = fun w => sinh (w / lam) := funext fun w => (d1 lam l.ne' w).deriv
    have e2 : deriv (deriv r) z = cosh (z/lam) / lam := by
      rw [e1]
      have := ((hasDerivAt_id z).div_const lam).sinh
      rw [show (fun w => sinh (w / lam)) = fun w => sinh (id w / lam) from rfl, this.deriv]
      simp only [id]; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [e2, e1]
      simp only [r]
      rw [← cosh_sq_sub_sinh_sq (z/lam)] 
      field_simp
      ring
    · simp only [r]
      nlinarith [one_le_cosh (z/lam)]
    · simp only [r]
      constructor
      · intro h
        by_contra hz
        have := one_lt_cosh.2 (div_ne_zero hz l.ne')
        nlinarith
      · rintro rfl; simp
  · have h1 : (1:ℝ) * sinh 1 - cosh 1 < 0 := by
      rw [one_mul, sinh_sub_cosh]; have := exp_pos (-1:ℝ); linarith
    have h2 : (0:ℝ) < 3/2 * sinh (3/2) - cosh (3/2) := by
      rw [sinh_eq, cosh_eq]
      have a : (5/2:ℝ) ≤ exp (3/2) := by
        have := add_one_le_exp (3/2:ℝ); linarith
      have b : exp (-(3/2):ℝ) ≤ 2/5 := by
        rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
        linarith
      have q := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 3/2 by norm_num)
      norm_num at q
      linarith
    have hc : ContinuousOn (fun u => u * sinh u - cosh u) (Set.Icc 1 (3/2)) :=
      Continuous.continuousOn (by fun_prop)
    obtain ⟨u, hu, hu0⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 3/2) hc ⟨h1, h2⟩
    refine ⟨u, ⟨hu, (teq u).2 hu0⟩, fun v hv => ?_⟩
    exact tmono.injOn (Set.mem_Ici.2 (by linarith [hv.1.1])) (Set.mem_Ici.2 (by linarith [hu.1]))
      (((teq v).1 hv.2).trans hu0.symm)
  · intro u0 h0 h z hz
    exact ⟨anti u0 z h0 h hz, fun lam a b => lt1 u0 z lam h0 h hz a b⟩
  · intro u0 R hu h hR
    have u00 : 0 < u0 := by linarith [hu.1]
    have gm : StrictMonoOn (fun z => cosh z ^ 2 + z^2) (Set.Ici 0) := by
      simpa using fmono 1 one_pos
    have gc : Continuous (fun z => cosh z ^ 2 + z^2) := by fun_prop
    have gu : cosh u0 ^ 2 + u0^2 < R^2 := by
      have a : cosh u0 ≤ cosh (3/2) := by
        rw [cosh_le_cosh, abs_of_pos u00, abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
        exact hu.2.le
      have b : cosh (3/2) ≤ 3 := by
        rw [cosh_eq]
        have e2 : exp (3/2 : ℝ) ≤ 5 := by
          have s : exp (3/2:ℝ) ^ 2 = exp 1 ^ 3 := by
            rw [← exp_nat_mul, ← exp_nat_mul]; norm_num
          have := exp_one_lt_d9
          have p : exp 1 ^ 3 ≤ (2.72:ℝ)^3 :=
            pow_le_pow_left₀ (exp_pos _).le (by norm_num at this ⊢; linarith) 3
          nlinarith [exp_pos (3/2:ℝ)]
        have e3 : exp (-(3/2):ℝ) ≤ 1 := by
          rw [exp_le_one_iff]; norm_num
        linarith
      nlinarith [cosh_pos u0, hu.2]
    have gR : R^2 < cosh R ^ 2 + R^2 := by
      have := pow_pos (cosh_pos R) 2
      linarith
    have uR : u0 < R := by linarith [hu.2]
    obtain ⟨z1, hz1, e1⟩ := intermediate_value_Ioo uR.le gc.continuousOn ⟨gu, gR⟩
    simp only at e1
    have z10 : 0 < z1 := u00.trans hz1.1
    refine ⟨z1, ⟨hz1, e1, ?_, ?_⟩, fun y hy => ?_⟩
    · intro lam l0 l1
      have big : R^2 < (lam * cosh (z1/lam))^2 + z1^2 := by
        have := lt1 u0 z1 lam u00 h hz1.1.le l0 l1
        have := pow_lt_pow_left₀ this (cosh_pos _).le two_ne_zero
        linarith
      refine ⟨?_, ?_⟩
      · have lo : (lam * cosh (0/lam))^2 + 0^2 < R^2 := by
          simp; nlinarith
        have fc : Continuous (fun z => (lam * cosh (z / lam))^2 + z^2) := by fun_prop
        obtain ⟨w, hw, ew⟩ := intermediate_value_Ioo z10.le fc.continuousOn ⟨lo, big⟩
        simp only at ew
        refine ⟨w, ⟨⟨hw.1, hw.2.trans hz1.2⟩, ew, hw.2⟩, fun y hy => ?_⟩
        exact (fmono lam l0).injOn (Set.mem_Ici.2 hy.1.1.le) (Set.mem_Ici.2 hw.1.le)
          (hy.2.1.trans ew.symm)
      · intro r z r0 hrz hz
        have a := lt1 u0 |z| lam u00 h (hz1.1.le.trans hz) l0 l1
        have c : cosh (|z|/lam) = cosh (z/lam) := by
          rw [← cosh_abs (z/lam), abs_div, abs_of_pos l0]
        rw [c, cosh_abs] at a
        refine lt_of_le_of_lt ?_ a
        have m : cosh z1 ^ 2 + z1^2 ≤ cosh |z| ^ 2 + |z|^2 := by
          exact gm.monotoneOn (Set.mem_Ici.2 z10.le) (Set.mem_Ici.2 (abs_nonneg z)) hz
        rw [cosh_abs, sq_abs, e1] at m
        nlinarith [cosh_pos z]
    · intro eps he
      obtain ⟨d, d0, hd⟩ := small R eps he
      refine ⟨d, d0, fun lam l0 ld w w0 ew => ?_⟩
      by_contra hc
      push Not at hc
      have a := hd lam l0 ld
      have m := (fmono lam l0).monotoneOn (Set.mem_Ici.2 he.le) (Set.mem_Ici.2 w0) hc
      rw [ew] at m
      have := pow_lt_pow_left₀ a (by linarith : (0:ℝ) ≤ R) two_ne_zero
      nlinarith
    · exact gm.injOn (Set.mem_Ici.2 (by linarith [hy.1.1])) (Set.mem_Ici.2 z10.le)
        (hy.2.1.trans e1.symm)
  · intro u0 R z1 M hu h hR hz1 e1 hM hball hin hq
    have u00 : 0 < u0 := by linarith [hu.1]
    set ρ : (Fin 3 → ℝ) → ℝ := fun p => sqrt (p 0 ^ 2 + p 1 ^ 2) with hρ
    have ρc : Continuous ρ := by rw [hρ]; fun_prop
    set S : Set ℝ := {l | l ∈ Set.Ioc (0:ℝ) 1 ∧ ∀ p ∈ M, ρ p ≤ l * cosh (p 2 / l)} with hS
    have one : (1:ℝ) ∈ S := ⟨⟨one_pos, le_rfl⟩, fun p hp => by
      rw [one_mul, div_one]; exact (hin p hp).le⟩
    have bdd : BddBelow S := ⟨0, fun l hl => hl.1.1.le⟩
    obtain ⟨q, hqM, hq2, hqr⟩ := hq
    have lb : ∀ l ∈ S, ρ q ≤ l := fun l hl => by
      have := hl.2 q hqM
      rwa [hq2, zero_div, cosh_zero, mul_one] at this
    set m := sInf S with hm
    have m0 : 0 < m := lt_of_lt_of_le hqr (le_csInf ⟨1, one⟩ lb)
    have m1 : m ≤ 1 := csInf_le bdd one
    have mS : ∀ p ∈ M, ρ p ≤ m * cosh (p 2 / m) := by
      intro p hp
      have cl : m ∈ closure S := csInf_mem_closure ⟨1, one⟩ bdd
      have : Filter.NeBot (nhdsWithin m S) := mem_closure_iff_nhdsWithin_neBot.1 cl
      have t := ((dlam (p 2) m m0.ne').continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := S))
      exact ge_of_tendsto t (eventually_nhdsWithin_of_forall fun l hl => hl.2 p hp)
    -- strictness at parameter one
    have touch : ∃ p ∈ M, ρ p = m * cosh (p 2 / m) := by
      by_contra hc
      push Not at hc
      have st : ∀ p ∈ M, ρ p < m * cosh (p 2 / m) := fun p hp => lt_of_le_of_ne (mS p hp) (hc p hp)
      have key : ∀ᶠ l in nhds m, ∀ p ∈ M, ρ p < l * cosh (p 2 / l) := by
        apply hM.eventually_forall_of_forall_eventually
        intro p hp
        have c1 : ContinuousAt (fun z : ℝ × (Fin 3 → ℝ) => ρ z.2) (m, p) :=
          (ρc.comp continuous_snd).continuousAt
        have c2 : ContinuousAt (fun z : ℝ × (Fin 3 → ℝ) => z.1 * cosh (z.2 2 / z.1)) (m, p) := by
          apply ContinuousAt.mul continuousAt_fst
          apply continuous_cosh.continuousAt.comp
          exact ContinuousAt.div (by fun_prop) continuousAt_fst m0.ne'
        exact c1.eventually_lt c2 (st p hp)
      have : ∃ l, l < m ∧ 0 < l ∧ ∀ p ∈ M, ρ p < l * cosh (p 2 / l) := by
        have a : ∀ᶠ l in nhdsWithin m (Set.Iio m), l < m ∧ 0 < l ∧ ∀ p ∈ M, ρ p < l * cosh (p 2 / l) := by
          filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (lt_mem_nhds m0),
            nhdsWithin_le_nhds key] with l a b c
          exact ⟨a, b, c⟩
        exact a.exists
      obtain ⟨l, lm, l0, hl⟩ := this
      have : l ∈ S := ⟨⟨l0, lm.le.trans m1⟩, fun p hp => (hl p hp).le⟩
      exact absurd (csInf_le bdd this) (not_le.2 lm)
    obtain ⟨p0, p0M, hp0⟩ := touch
    have mlt : m < 1 := by
      refine lt_of_le_of_ne m1 fun e => ?_
      rw [e, one_mul, div_one] at hp0
      exact (hin p0 p0M).ne hp0
    refine ⟨m, p0, m0, mlt, p0M, mS, hp0, fun hs => ?_⟩
    by_contra hc
    push Not at hc
    have a := lt1 u0 |p0 2| m u00 h (hz1.1.le.trans hc) m0 mlt
    have c : cosh (|p0 2|/m) = cosh (p0 2/m) := by
      rw [← cosh_abs (p0 2/m), abs_div, abs_of_pos m0]
    rw [c, cosh_abs, ← hp0] at a
    have := hin p0 p0M
    exact absurd (this.trans a) (lt_irrefl _)
