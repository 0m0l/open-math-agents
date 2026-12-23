import OMAStatements.S_mo_425438

open OMA.S_mo_425438
open Set

namespace OMA.P_mo_425438

lemma irr : Irrational (Real.log 3 / Real.log 2) := by
  rintro ⟨q, hq⟩
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hqpos : 0 < q := by exact_mod_cast hq.symm ▸ div_pos h3 h2
  have hn := Rat.num_pos.mpr hqpos
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def] at hq
  have hh : (q.den : ℝ) * Real.log 3 = (q.num.natAbs : ℝ) * Real.log 2 := by
    have hn' : (q.num.natAbs : ℝ) = (q.num : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hn.le]
    rw [hn']
    field_simp at hq
    nlinarith
  have hp : (3 : ℕ)^q.den = 2^q.num.natAbs := by
    have he : (3 : ℝ)^q.den = 2^q.num.natAbs := by
      apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
      simpa only [Real.log_pow] using hh
    exact_mod_cast he
  have hdvd : 3 ∣ (2 : ℕ)^q.num.natAbs := hp ▸ dvd_pow_self 3 q.den_nz
  have := Nat.prime_three.dvd_of_dvd_pow hdvd
  norm_num at this

lemma phase_shift (k t p : ℝ) (n : ℕ) :
    phase k (t + n*p) = phase k t * phase k p ^ n := by
  unfold phase
  rw [show -(t + (n:ℝ)*p) * Real.log k =
    -t * Real.log k + (n:ℝ)*(-p * Real.log k) by ring]
  rw [Circle.exp_add, Circle.exp_natCast_mul]

lemma phase_four (t : ℝ) : phase 4 t = phase 2 t ^ 2 := by
  unfold phase
  rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [show -t * (Real.log 2 + Real.log 2) = -t*Real.log 2 + -t*Real.log 2 by ring]
  rw [Circle.exp_add, pow_two]

noncomputable def F (a c d : ℝ) (z : Circle × Circle) : ℂ :=
  1 - (a : ℂ) * (z.1 : ℂ) + (c : ℂ) * (z.2 : ℂ) - (d : ℂ) * (z.1 : ℂ)^2

lemma contF (a c d : ℝ) : Continuous (F a c d) := by
  unfold F
  fun_prop

set_option maxHeartbeats 2000000 in
lemma late_eq (s b : ℝ) :
    lateOrbit s b = range (F (b^s) (((3:ℝ)⁻¹)^s) (((4:ℝ)⁻¹)^s)) := by
  let a := b^s
  let c := ((3:ℝ)⁻¹)^s
  let d := ((4:ℝ)⁻¹)^s
  change lateOrbit s b = range (F a c d)
  have horb (t : ℝ) : orbit s b t = F a c d (phase 2 t, phase 3 t) := by
    unfold orbit F
    rw [phase_four, Circle.coe_pow]
  apply le_antisymm
  · intro w hw
    apply closure_minimal (s := orbit s b '' Ici 0) _ (isCompact_range (contF a c d)).isClosed
      (mem_iInter.mp hw 0)
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨_, (horb t).symm⟩
  · rintro _ ⟨⟨z,y⟩, rfl⟩
    apply mem_iInter.mpr
    intro T
    let p := 2 * Real.pi / Real.log 2
    have hp : 0 < p := div_pos (by positivity) (Real.log_pos (by norm_num))
    have h2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hp2 : phase 2 p = 1 := by
      unfold phase
      rw [show -p * Real.log 2 = -(2 * Real.pi) by dsimp [p]; field_simp]
      simp
    let v := -(Real.log 3 / Real.log 2)
    have hv : Irrational v := irr.neg
    have hdens : DenseRange (fun n : ℕ => phase 3 p ^ n) := by
      rw [← denseRange_zpow_iff_pow]
      have h := AddCircle.denseRange_zsmul_coe_iff (a := v) (p := 1)
      have hd : DenseRange (fun n : ℤ => n • (v : AddCircle (1:ℝ))) := h.mpr (by simpa using hv)
      have hs : Function.Surjective (@AddCircle.toCircle 1) := by
        intro w
        obtain ⟨x,hx⟩ := (AddCircle.homeomorphCircle (one_ne_zero : (1:ℝ) ≠ 0)).surjective w
        exact ⟨x, (AddCircle.homeomorphCircle_apply _ x).symm.trans hx⟩
      have he : AddCircle.toCircle (v : AddCircle (1:ℝ)) = phase 3 p := by
        rw [AddCircle.toCircle_apply_mk]
        unfold phase
        congr 1
        dsimp [p, v]
        field_simp
        <;> ring
      simpa only [Function.comp_def, AddCircle.toCircle_zsmul, he] using
        hs.denseRange.comp hd AddCircle.continuous_toCircle
    obtain ⟨angle, hangle⟩ := Circle.exp_surjective z
    let base := -angle / Real.log 2
    have hb : phase 2 base = z := by
      unfold phase
      rw [show -base * Real.log 2 = angle by dsimp [base]; field_simp]
      exact hangle
    obtain ⟨N, hN⟩ := exists_nat_ge ((T-base)/p)
    let t := base + N*p
    have ht : T ≤ t := by
      have := (div_le_iff₀ hp).mp hN
      dsimp [t]
      linarith
    have htz : phase 2 t = z := by simp [t, phase_shift, hp2, hb]
    let g : Circle → ℂ := fun u => F a c d (z, phase 3 t * u)
    have hg : Continuous g := (contF a c d).comp (by fun_prop)
    have hm := image_closure_subset_closure_image hg (s := range (fun n : ℕ => phase 3 p ^ n))
      (mem_image_of_mem g (hdens ( (phase 3 t)⁻¹ * y)))
    have heq : g ((phase 3 t)⁻¹ * y) = F a c d (z,y) := by simp [g]
    rw [heq] at hm
    apply closure_mono _ hm
    rintro _ ⟨u, ⟨n, rfl⟩, rfl⟩
    refine ⟨t+n*p, ?_, ?_⟩
    · exact le_trans ht (le_add_of_nonneg_right (by positivity))
    · rw [horb, phase_shift 2 t p n, phase_shift 3 t p n, hp2, one_pow, mul_one, htz]

lemma normalized (x : ℂ) (r : ℝ) (hr : 0 < r) (hx : ‖x‖ = r) :
    ∃ z : Circle, (r : ℂ) * (z : ℂ) = x := by
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  let z : Circle := ⟨x / (r : ℂ), by
    change x / (r : ℂ) ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm]
    rw [norm_div, hx, Complex.norm_of_nonneg hr.le, div_self hr.ne']⟩
  exact ⟨z, by change (r : ℂ) * (x / (r : ℂ)) = x; field_simp⟩

lemma hole (a c d : ℝ) (hc : 0 < c) (hd : 0 < d) (hcd : d < c)
    (ha : c+d < a) : HasHole (range (F a c d)) := by
  have ha0 : 0 < a := by linarith
  have hn (r : ℝ) (hr : 0 ≤ r) (z : Circle) : ‖(r : ℂ) * (z : ℂ)‖ = r := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr]
  have hnd (z : Circle) : ‖(d : ℂ) * (z : ℂ)^2‖ = d := by
    rw [norm_mul, norm_pow, Circle.norm_coe, one_pow, mul_one, Complex.norm_of_nonneg hd.le]
  have hout (w : ℂ) (hw : w ∈ range (F a c d)) : a-c-d ≤ ‖w-1‖ := by
    obtain ⟨⟨z,y⟩, rfl⟩ := hw
    have ht := norm_add_le ((F a c d (z,y))-1) (-(c:ℂ)*(y:ℂ)+(d:ℂ)*(z:ℂ)^2)
    have ht' := norm_add_le (-(c:ℂ)*(y:ℂ)) ((d:ℂ)*(z:ℂ)^2)
    rw [show F a c d (z,y)-1 + (-(c:ℂ)*(y:ℂ)+(d:ℂ)*(z:ℂ)^2) =
      -((a:ℂ)*(z:ℂ)) by unfold F; ring, norm_neg, hn a ha0.le z] at ht
    rw [neg_mul, norm_neg, hn c hc.le y, hnd z] at ht'
    rw [neg_mul] at ht
    linarith
  have hsphere : Metric.sphere (1:ℂ) a ⊆ range (F a c d) := by
    intro w hw
    have hw' : ‖1-w‖ = a := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.mem_sphere.mp hw
    obtain ⟨z,hz⟩ := normalized (1-w) a ha0 hw'
    let f : Circle → ℝ := fun u => ‖w-1+(a:ℂ)*(u:ℂ)+(d:ℂ)*(u:ℂ)^2‖
    have hlow : f z ≤ c := by
      dsimp [f]
      rw [hz, show w-1+(1-w) = 0 by ring, zero_add, hnd]
      exact hcd.le
    have hhigh : c ≤ f (-z) := by
      have hh := norm_sub_norm_le (w-1+(a:ℂ)*((-z : Circle):ℂ))
        (-((d:ℂ)*((-z : Circle):ℂ)^2))
      rw [norm_neg, hnd] at hh
      have he : w-1+(a:ℂ)*((-z : Circle):ℂ) = -(2:ℂ)*(1-w) := by
        rw [Circle.coe_neg, mul_neg, hz]; ring
      rw [he, norm_mul, norm_neg, Complex.norm_two, hw'] at hh
      rw [← he, sub_neg_eq_add] at hh
      have : 2*a-d ≤ f (-z) := hh
      linarith
    obtain ⟨u, hu⟩ := intermediate_value_univ z (-z) (f := f) (by unfold f; fun_prop) ⟨hlow,hhigh⟩
    obtain ⟨y,hy⟩ := normalized _ c hc hu
    refine ⟨(u,y), ?_⟩
    unfold F
    dsimp [f] at hu
    rw [hy]
    ring
  refine ⟨1, a-c-d, by linarith, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro w hw hk
    have h := hout w hk
    simp only [Complex.ofReal_one, Metric.mem_ball, dist_eq_norm] at hw
    linarith
  · have hm : (1:ℂ) ∈ (range (F a c d))ᶜ := by
      intro h
      have := hout 1 h
      simp at this
      linarith
    have hm' := mem_connectedComponentIn hm
    have hpre := isPreconnected_connectedComponentIn (F := (range (F a c d))ᶜ) (x := (1:ℂ))
    apply Metric.isBounded_ball (x := (1:ℂ)) (r := a) |>.subset
    intro w hw
    rw [Metric.mem_ball]
    by_contra! h
    have hi := hpre.intermediate_value hm' hw (f := fun u : ℂ => dist u 1)
      (by fun_prop) (show a ∈ Icc (dist (1:ℂ) 1) (dist w 1) from ⟨by simpa using ha0.le,h⟩)
    obtain ⟨v,hv,hva⟩ := hi
    exact (connectedComponentIn_subset _ _ hv) (hsphere (Metric.mem_sphere.mpr hva))

lemma boundPow (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^ (99:ℕ) < y^(100:ℕ)) : x^(99/100:ℝ) < y := by
  apply (Real.rpow_lt_rpow_iff (Real.rpow_nonneg hx _) hy (show (0:ℝ)<100 by norm_num)).mp
  rw [← Real.rpow_mul hx, show (99/100:ℝ)*100 = (99:ℕ) by norm_num,
    Real.rpow_natCast, show (100:ℝ) = (100:ℕ) by norm_num, Real.rpow_natCast]
  exact h

end OMA.P_mo_425438

open OMA.P_mo_425438

theorem OMA.solution : type_of% @OMA.S_mo_425438.main := by
  intro b hb
  rw [late_eq]
  apply hole
  · positivity
  · positivity
  · exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  · have h1 : ((3:ℝ)⁻¹)^(99/100:ℝ) < 34/100 := boundPow _ _ (by norm_num) (by norm_num) (by norm_num)
    have h2 : ((4:ℝ)⁻¹)^(99/100:ℝ) < 26/100 := boundPow _ _ (by norm_num) (by norm_num) (by norm_num)
    have hb' : (3/5:ℝ) ≤ b ∧ b < 1 := by
      rcases hb with rfl | hb
      · norm_num
      · have : b = 4/5 := by simpa using hb
        rw [this]
        norm_num
    have hb0 : 0 < b := by linarith [hb'.1]
    have h3 : b ≤ b^(99/100:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hb0 hb'.2.le
        (show (99/100:ℝ) ≤ 1 by norm_num)
    linarith [hb'.1]
