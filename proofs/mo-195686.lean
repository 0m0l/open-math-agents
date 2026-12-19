import OMAStatements.S_mo_195686

namespace OMA.P195686

open MeasureTheory Filter Topology OMA.S_mo_195686

private lemma circle_coe_enorm (z : Circle) : ‖(z : ℂ)‖ₑ = 1 := by
  rw [enorm_eq_nnnorm, ENNReal.coe_eq_one, ← NNReal.coe_inj, coe_nnnorm, NNReal.coe_one]
  exact Circle.norm_coe z
private lemma cocycle_zero_left {c : ℝ × ℝ → Circle}
    (hc : ∀ x y z : ℝ, c (x, y) * c (x + y, z) = c (x, y + z) * c (y, z)) (y : ℝ) :
    c (0, y) = c (0, 0) := by
  have h := hc 0 0 y; simp only [zero_add] at h; exact mul_right_cancel h.symm
private lemma skew_add_left {c : ℝ × ℝ → Circle}
    (hc : ∀ x y z : ℝ, c (x, y) * c (x + y, z) = c (x, y + z) * c (y, z)) (x₁ x₂ y : ℝ) :
    c (x₁ + x₂, y) * (c (y, x₁ + x₂))⁻¹ =
      (c (x₁, y) * (c (y, x₁))⁻¹) * (c (x₂, y) * (c (y, x₂))⁻¹) := by
  have h1 := hc x₁ x₂ y; rw [add_comm x₂ y] at h1
  have h2 := hc x₁ y x₂
  have h3 := hc y x₁ x₂; rw [add_comm y x₁] at h3
  have ha : c (x₁, x₂) * (c (x₁ + x₂, y) * c (y, x₁) * c (x₁ + y, x₂) * c (y, x₂)) =
      c (x₁, x₂) * (c (y, x₁ + x₂) * c (x₁, y) * c (x₁ + y, x₂) * c (x₂, y)) := by
    calc _ = (c (x₁, x₂) * c (x₁ + x₂, y)) * (c (y, x₁) * c (x₁ + y, x₂)) * c (y, x₂) := by ac_rfl
      _ = (c (x₁, y + x₂) * c (y, x₂)) * c (x₁, x₂) * c (y, x₁ + x₂) * c (x₂, y) := by rw [h1, h3]; ac_rfl
      _ = _ := by rw [← h2]; ac_rfl
  have hd : c (x₁ + x₂, y) * c (y, x₁) * c (y, x₂) = c (y, x₁ + x₂) * c (x₁, y) * c (x₂, y) :=
    mul_left_cancel (a := c (x₁ + y, x₂)) (by
      calc _ = c (x₁ + x₂, y) * c (y, x₁) * c (x₁ + y, x₂) * c (y, x₂) := by ac_rfl
        _ = c (y, x₁ + x₂) * c (x₁, y) * c (x₁ + y, x₂) * c (x₂, y) := mul_left_cancel ha
        _ = _ := by ac_rfl)
  have h' : (c (y, x₁) * (c (y, x₁))⁻¹) * (c (y, x₂) * (c (y, x₂))⁻¹) = 1 := by simp
  calc c (x₁ + x₂, y) * (c (y, x₁ + x₂))⁻¹
      = c (x₁ + x₂, y) * (c (y, x₁ + x₂))⁻¹ * ((c (y, x₁) * (c (y, x₁))⁻¹) * (c (y, x₂) * (c (y, x₂))⁻¹)) := by rw [h', mul_one]
    _ = (c (x₁ + x₂, y) * c (y, x₁) * c (y, x₂)) * (c (y, x₁ + x₂))⁻¹ * (c (y, x₁))⁻¹ * (c (y, x₂))⁻¹ := by ac_rfl
    _ = (c (y, x₁ + x₂) * (c (y, x₁ + x₂))⁻¹) * ((c (x₁, y) * (c (y, x₁))⁻¹) * (c (x₂, y) * (c (y, x₂))⁻¹)) := by rw [hd]; ac_rfl
    _ = (c (x₁, y) * (c (y, x₁))⁻¹) * (c (x₂, y) * (c (y, x₂))⁻¹) := by simp
private lemma measurable_char_exp {χ : ℝ → ℂ} (hm : Measurable χ)
    (hnorm : ∀ x, ‖χ x‖ = 1) (hmul : ∀ x y, χ (x + y) = χ x * χ y) :
    ∃ α : ℝ, ∀ x : ℝ, χ x = Complex.exp (Complex.I * (α : ℂ) * (x : ℂ)) := by
  have hχ0 : χ 0 = 1 := by
    have h0 := hmul 0 0; rw [add_zero] at h0
    have hne : χ 0 ≠ 0 := fun h => by have := hnorm 0; rw [h, norm_zero] at this; norm_num at this
    exact mul_left_cancel₀ hne (by simpa using h0.symm)
  have hloc : LocallyIntegrable χ volume := locallyIntegrable_iff.mpr fun K hK =>
    Integrable.mono' (integrableOn_const (hs := hK.measure_lt_top.ne) (C := (1 : ℝ)))
      hm.aestronglyMeasurable (ae_of_all _ fun x => (hnorm x).le)
  have hint : ∀ a b : ℝ, IntervalIntegrable χ volume a b := fun a b =>
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set Set.uIoc_subset_uIcc)
  have hex_a : ∃ a : ℝ, ∫ t in (0 : ℝ)..a, χ t ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero_ae : ∀ᵐ x : ℝ ∂volume, χ x = 0 := by
      filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with x hx
      have h1 := hx 0
      rw [show (fun u : ℝ => ∫ t in (0 : ℝ)..u, χ t) = fun _ => (0 : ℂ) from funext hall] at h1
      exact h1.unique (hasDerivAt_const x (0 : ℂ))
    have hfalse : ∀ᵐ _x : ℝ ∂volume, False := by
      filter_upwards [hzero_ae] with x hx
      have := hnorm x; rw [hx, norm_zero] at this; norm_num at this
    rw [ae_iff] at hfalse; simp at hfalse
  obtain ⟨a, ha⟩ := hex_a
  set I0 : ℂ := ∫ t in (0 : ℝ)..a, χ t
  have hshift : ∀ x : ℝ, χ x * I0 = ∫ u in x..(x + a), χ u := fun x => by
    calc χ x * I0 = ∫ t in (0 : ℝ)..a, χ x * χ t := (intervalIntegral.integral_const_mul _ _).symm
      _ = ∫ t in (0 : ℝ)..a, χ (t + x) := by congr 1; funext t; rw [add_comm, hmul]
      _ = ∫ u in (0 + x)..(a + x), χ u := intervalIntegral.integral_comp_add_right χ x
      _ = ∫ u in x..(x + a), χ u := by rw [zero_add, add_comm]
  have hprim_cont : Continuous (fun x : ℝ => ∫ u in (0 : ℝ)..x, χ u) :=
    intervalIntegral.continuous_primitive hint 0
  have hχ_eq : ∀ x : ℝ, χ x = ((∫ u in (0 : ℝ)..(x + a), χ u) - (∫ u in (0 : ℝ)..x, χ u)) / I0 := fun x => by
    have heq := eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (hint 0 x) (hint x (x + a)))
    rw [← heq, ← hshift x, mul_div_cancel_right₀ _ ha]
  have hχ_cont : Continuous χ := by
    rw [show χ = fun x => ((∫ u in (0 : ℝ)..(x + a), χ u) - (∫ u in (0 : ℝ)..x, χ u)) / I0 from funext hχ_eq]
    exact ((hprim_cont.comp (continuous_id.add continuous_const)).sub hprim_cont).div_const I0
  let k : ℂ := (χ a - 1) / I0
  have hderiv : ∀ x : ℝ, HasDerivAt χ (k * χ x) x := fun x => by
    have hd1 : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, χ t) (χ (x + a)) (x + a) :=
      intervalIntegral.integral_hasDerivAt_right (hint 0 (x + a))
        hχ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hχ_cont.continuousAt
    have hd1' : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..(u + a), χ t) (χ (x + a)) x := by
      simpa [Function.comp_def] using hd1.scomp x ((hasDerivAt_id x).add_const a)
    have hd2 : HasDerivAt (fun u : ℝ => ∫ t in (0 : ℝ)..u, χ t) (χ x) x :=
      intervalIntegral.integral_hasDerivAt_right (hint 0 x)
        hχ_cont.stronglyMeasurable.stronglyMeasurableAtFilter hχ_cont.continuousAt
    have hd3 : HasDerivAt (fun u : ℝ => ((∫ t in (0 : ℝ)..(u + a), χ t) - ∫ t in (0 : ℝ)..u, χ t) / I0)
        ((χ (x + a) - χ x) / I0) x := (hd1'.sub hd2).div_const I0
    rw [show (fun u : ℝ => ((∫ t in (0 : ℝ)..(u + a), χ t) - ∫ t in (0 : ℝ)..u, χ t) / I0) = χ from
      (funext hχ_eq).symm] at hd3
    convert hd3 using 1; rw [hmul x a]; dsimp [k]; ring
  have hexp_eq : ∀ x : ℝ, χ x = Complex.exp (k * (x : ℂ)) := by
    let g : ℝ → ℂ := fun x => Complex.exp (-k * (x : ℂ)) * χ x
    have hg_deriv : ∀ x : ℝ, HasDerivAt g 0 x := fun x => by
      have hlin : HasDerivAt (fun u : ℝ => -k * (u : ℂ)) (-k) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-k)
      exact (hlin.cexp.mul (hderiv x)).congr_deriv (by ring)
    have hg_const : ∀ x : ℝ, g x = g 0 := fun x =>
      is_const_of_deriv_eq_zero (fun y => (hg_deriv y).differentiableAt)
        (fun y => (hg_deriv y).deriv) x 0
    intro x; have hgx := hg_const x
    simp only [g, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hχ0, mul_one] at hgx
    calc χ x = Complex.exp (k * (x : ℂ)) * (Complex.exp (-k * (x : ℂ)) * χ x) := by
          rw [← mul_assoc, ← Complex.exp_add, show k * (x : ℂ) + -k * (x : ℂ) = 0 by ring,
            Complex.exp_zero, one_mul]
      _ = Complex.exp (k * (x : ℂ)) := by rw [hgx, mul_one]
  have hkre : k.re = 0 := by
    have h1 := hnorm 1; rw [hexp_eq 1, Complex.ofReal_one, mul_one, Complex.norm_exp] at h1
    exact Real.exp_injective (by simpa using h1)
  have hk : k = Complex.I * (k.im : ℂ) := Complex.ext (by simp [hkre]) (by simp)
  exact ⟨k.im, fun x => by rw [hexp_eq x]; exact congrArg (fun z => Complex.exp (z * (x : ℂ))) hk⟩
private lemma cocycle_symm {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) :
    ∀ x y : ℝ, c (x, y) = c (y, x) := by
  let d : ℝ → ℝ → Circle := fun x y => c (x, y) * (c (y, x))⁻¹
  have hd_left : ∀ x₁ x₂ y, d (x₁ + x₂) y = d x₁ y * d x₂ y := skew_add_left hc.2
  have hd_skew : ∀ x y, d y x = (d x y)⁻¹ := fun x y => by simp [d, mul_comm]
  have hd_right : ∀ x y₁ y₂, d x (y₁ + y₂) = d x y₁ * d x y₂ := fun x y₁ y₂ => by
    calc d x (y₁ + y₂) = (d (y₁ + y₂) x)⁻¹ := by rw [hd_skew x (y₁ + y₂), inv_inv]
      _ = (d y₁ x)⁻¹ * (d y₂ x)⁻¹ := by rw [hd_left, mul_inv]
      _ = d x y₁ * d x y₂ := by rw [hd_skew x y₁, hd_skew x y₂, inv_inv, inv_inv]
  have hd_diag : ∀ x, d x x = 1 := fun x => by simp [d]
  have hex_α : ∀ y : ℝ, ∃ α : ℝ, ∀ x : ℝ, (d x y : ℂ) = Complex.exp (Complex.I * α * x) := fun y => by
    apply measurable_char_exp
    · have h1 : Measurable (fun x : ℝ => (c (x, y) : ℂ)) := hc.1.comp (measurable_id.prodMk measurable_const)
      have h2 : Measurable (fun x : ℝ => (c (y, x) : ℂ)) := hc.1.comp (measurable_const.prodMk measurable_id)
      exact h1.mul h2.inv
    · exact fun x => Circle.norm_coe (d x y)
    · exact fun x₁ x₂ => congrArg Subtype.val (hd_left x₁ x₂ y)
  choose α hα using hex_α
  have hα_add : ∀ y₁ y₂ : ℝ, α (y₁ + y₂) = α y₁ + α y₂ := fun y₁ y₂ => by
    set r := α (y₁ + y₂) - α y₁ - α y₂; by_contra hne
    have hr : r ≠ 0 := sub_ne_zero.mpr (by intro h; apply hne; linarith)
    have hexp1 : ∀ x : ℝ, Complex.exp (Complex.I * (r : ℂ) * (x : ℂ)) = 1 := fun x => by
      have hmul : (d x (y₁ + y₂) : ℂ) = (d x y₁ : ℂ) * (d x y₂ : ℂ) := congrArg Subtype.val (hd_right x y₁ y₂)
      rw [hα, hα, hα, ← Complex.exp_add] at hmul
      have hsub : Complex.I * (r : ℂ) * (x : ℂ) = Complex.I * (α (y₁ + y₂) : ℂ) * (x : ℂ) -
          (Complex.I * (α y₁ : ℂ) * (x : ℂ) + Complex.I * (α y₂ : ℂ) * (x : ℂ)) := by dsimp [r]; push_cast; ring
      rw [hsub, Complex.exp_sub, hmul, div_self (Complex.exp_ne_zero _)]
    have hpi := hexp1 (Real.pi / r)
    have harg : Complex.I * (r : ℂ) * ((Real.pi / r : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr]
    rw [harg, Complex.exp_pi_mul_I] at hpi; norm_num at hpi
  have hα_nsmul : ∀ (n : ℕ) (y : ℝ), α (n * y) = n * α y := fun n y => by
    induction n with
    | zero => have h0 := hα_add 0 0; rw [add_zero] at h0; simp; linarith
    | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, hα_add, ih]; ring
  have hα_zero : ∀ y : ℝ, α y = 0 := fun y => by
    by_cases hy : y = 0
    · subst hy; have h0 := hα_add 0 0; rw [add_zero] at h0; linarith
    · by_contra hαne
      have hne0 : |α y * y| > 0 := abs_pos.mpr (mul_ne_zero hαne hy)
      have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      obtain ⟨n, hn⟩ := exists_nat_gt (|α y * y| / (2 * Real.pi))
      have hn_pos : 0 < n := by
        by_contra h0; have hn0 : n = 0 := by omega
        rw [hn0, Nat.cast_zero] at hn; have := div_pos hne0 hpi_pos; linarith
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
      have hdiv : α (y / n) = α y / n := by
        have h := hα_nsmul n (y / n); rw [mul_div_cancel₀ _ hn_ne] at h; exact eq_div_of_mul_eq hn_ne (by linarith)
      have h1 : Complex.exp (Complex.I * (α (y / n) : ℂ) * ((y / n : ℝ) : ℂ)) = 1 := by rw [← hα (y / n) (y / n), hd_diag]; rfl
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
      have hre : α y * y / (n : ℝ) ^ 2 = (m : ℝ) * (2 * Real.pi) := by
        have him := congrArg Complex.im hm
        simp only [hdiv, Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
        have : (α y / (n : ℝ)) * (y / (n : ℝ)) = α y * y / (n : ℝ) ^ 2 := by ring
        linarith
      have hm_ne : m ≠ 0 := fun hm0 => by
        rw [hm0, Int.cast_zero, zero_mul] at hre
        exact mul_ne_zero hαne hy ((div_eq_zero_iff.mp hre).resolve_right (pow_ne_zero 2 hn_ne))
      have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
      have hnpos2 : (0 : ℝ) < (n : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hn_pos) 2
      have habs : |α y * y| / (n : ℝ) ^ 2 = |(m : ℝ)| * (2 * Real.pi) := by
        rw [← abs_of_pos hnpos2, ← abs_div, hre, abs_mul, abs_of_pos hpi_pos]
      have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      have hlt : |α y * y| / (n : ℝ) ^ 2 < 2 * Real.pi := by
        rw [div_lt_iff₀ hnpos2]; have : |α y * y| < (n : ℝ) * (2 * Real.pi) := (div_lt_iff₀ hpi_pos).mp hn; nlinarith
      nlinarith
  exact fun x y => eq_of_mul_inv_eq_one (Subtype.ext (by rw [hα y x, hα_zero y]; simp))
private lemma measurable_of_dist {α β : Type*} [MeasurableSpace α] [PseudoMetricSpace β]
    [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] {F : α → β}
    (hF : ∀ y : β, Measurable (fun x => dist (F x) y)) : Measurable F := by
  rw [BorelSpace.measurable_eq (α := β)]; apply measurable_generateFrom; intro s hs
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense β
  have : Countable D := hD_count.to_subtype
  let I : Set (D × ℕ) := {p | Metric.ball p.1.1 (1 / ((p.2 : ℝ) + 1)) ⊆ s}
  have hs_eq : s = ⋃ p ∈ I, Metric.ball p.1.1 (1 / ((p.2 : ℝ) + 1)) := by
    refine Set.Subset.antisymm (fun y hy => ?_) (Set.iUnion₂_subset fun _ hp => hp)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hs y hy
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
    have hn1 : 1 / ((n : ℝ) + 1) < r / 2 := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1) (by norm_num : (0 : ℝ) < 2)]
      have : 2 < (n : ℝ) * r := (div_lt_iff₀ hr).mp hn; linarith
    obtain ⟨d, hdB, hdD⟩ := Metric.dense_iff.mp hD_dense y (1 / ((n : ℝ) + 1)) (by positivity)
    refine Set.mem_biUnion (x := (⟨d, hdD⟩, n)) (fun z hz => hball ?_)
      (by rw [Metric.mem_ball, dist_comm]; exact Metric.mem_ball.mp hdB)
    rw [Metric.mem_ball] at hz hdB ⊢
    calc dist z y ≤ dist z d + dist d y := dist_triangle _ _ _
      _ < 1 / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add hz hdB
      _ < r := by linarith
  rw [hs_eq, Set.preimage_iUnion₂]
  exact MeasurableSet.biUnion (Set.to_countable I) fun p _ => measurableSet_lt (hF p.1.1) measurable_const
private lemma exists_char_ne_zero {B : Type*} [CStarAlgebra B] (S : Set B)
    (hcomm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x) (hstar : ∀ x ∈ S, star x ∈ S)
    {a₀ : B} (ha₀S : a₀ ∈ S) (ha₀ : a₀ ≠ 0) :
    let A := (StarAlgebra.adjoin ℂ S).topologicalClosure
    ∃ (χ : A →⋆ₐ[ℂ] ℂ), Continuous χ ∧ χ ⟨a₀, (StarAlgebra.adjoin ℂ S).le_topologicalClosure
      (StarAlgebra.subset_adjoin ℂ S ha₀S)⟩ ≠ 0 := by
  intro A; let A0 := StarAlgebra.adjoin ℂ S
  have hA0_S : ∀ x ∈ A0, ∀ y ∈ S, x * y = y * x := fun x hx =>
    StarAlgebra.adjoin_induction (fun s hs y hy => hcomm s hs y hy) (fun r y _ => Algebra.commutes r y)
      (fun _ _ _ _ ha hb y hy => by rw [add_mul, mul_add, ha y hy, hb y hy])
      (fun _ _ _ _ ha hb y hy => by rw [mul_assoc, hb y hy, ← mul_assoc, ha y hy, mul_assoc])
      (fun _ _ ha y hy => by simpa [star_mul, star_star] using (congrArg star (ha (star y) (hstar y hy))).symm) hx
  have hA0_comm : ∀ x ∈ A0, ∀ y ∈ A0, x * y = y * x := fun x hx y hy =>
    StarAlgebra.adjoin_induction (p := fun y _ => ∀ x ∈ A0, x * y = y * x)
      (fun s hs x hx => hA0_S x hx s hs) (fun r x _ => (Algebra.commutes r x).symm)
      (fun _ _ _ _ ha hb x hx => by rw [mul_add, add_mul, ha x hx, hb x hx])
      (fun _ _ _ _ ha hb x hx => by rw [← mul_assoc, ha x hx, mul_assoc, hb x hx, ← mul_assoc])
      (fun _ _ ha x hx => by simpa [star_mul, star_star] using (congrArg star (ha (star x) (star_mem hx))).symm) hy x hx
  have hA_comm : ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
    have h1 : ∀ x ∈ A0, ∀ y ∈ A, x * y = y * x := fun x hx y hy =>
      (isClosed_eq (continuous_const.mul continuous_id)
        (continuous_id.mul continuous_const)).closure_subset_iff.mpr (fun z hz => hA0_comm x hx z hz) hy
    exact fun x hx y hy =>
      (isClosed_eq (continuous_id.mul continuous_const)
        (continuous_const.mul continuous_id)).closure_subset_iff.mpr (fun z hz => h1 z hz y hy) hx
  have : IsClosed (A : Set B) := isClosed_closure
  let _ : CommCStarAlgebra A :=
    { (inferInstance : CStarAlgebra A) with mul_comm := fun a b => Subtype.ext (hA_comm a.1 a.2 b.1 b.2) }
  let x₀ : A := ⟨a₀, A0.le_topologicalClosure (StarAlgebra.subset_adjoin ℂ S ha₀S)⟩
  have hx₀ : x₀ ≠ 0 := fun h => ha₀ (congrArg Subtype.val h)
  have hex : ∃ χ : WeakDual.characterSpace ℂ A, χ x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have hzero : WeakDual.gelfandTransform ℂ A x₀ = 0 := by ext χ; exact hall χ
    have hiso := (gelfandTransform_isometry A).dist_eq x₀ 0
    rw [hzero, map_zero, dist_self, dist_zero_right] at hiso
    exact hx₀ (norm_eq_zero.mp hiso.symm)
  obtain ⟨χ, hχ⟩ := hex
  exact ⟨{ toAlgHom := WeakDual.CharacterSpace.equivAlgHom χ, map_star' := fun a => map_star χ a },
    map_continuous χ, hχ⟩
private noncomputable abbrev H2 : Type := Lp ℂ 2 (volume : Measure ℝ)
private noncomputable abbrev H1 : Type := Lp ℂ 1 (volume : Measure ℝ)
private instance : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
private instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
private instance : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
private instance : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
private lemma eLpNorm_circle_mul_shift {c : ℝ × ℝ → Circle} (x : ℝ) {p : ENNReal}
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume) :
    eLpNorm (fun t => (c (x, t) : ℂ) * f (t + x)) p volume = eLpNorm f p volume := by
  calc _ = eLpNorm (fun t => f (t + x)) p volume :=
        eLpNorm_congr_enorm_ae (ae_of_all _ fun t => by rw [enorm_mul, circle_coe_enorm, one_mul])
    _ = eLpNorm f p volume := eLpNorm_comp_measurePreserving hf (measurePreserving_add_right volume x)
private lemma memLp_circle_mul_shift {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (x : ℝ) {p : ENNReal} {f : ℝ → ℂ} (hf : MemLp f p volume) :
    MemLp (fun t => (c (x, t) : ℂ) * f (t + x)) p volume := by
  refine ⟨((hcm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable).mul
    (hf.aestronglyMeasurable.comp_measurePreserving (measurePreserving_add_right volume x)), ?_⟩
  rw [eLpNorm_circle_mul_shift x f hf.aestronglyMeasurable]; exact hf.eLpNorm_lt_top
private noncomputable def Uli {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (x : ℝ) : H2 →ₗᵢ[ℂ] H2 where
  toFun ψ := (memLp_circle_mul_shift hcm x (Lp.memLp ψ)).toLp _
  map_add' ψ₁ ψ₂ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_circle_mul_shift hcm x (Lp.memLp (ψ₁ + ψ₂))),
      MemLp.coeFn_toLp (memLp_circle_mul_shift hcm x (Lp.memLp ψ₁)),
      MemLp.coeFn_toLp (memLp_circle_mul_shift hcm x (Lp.memLp ψ₂)),
      (measurePreserving_add_right volume x).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_add ψ₁ ψ₂),
      Lp.coeFn_add ((memLp_circle_mul_shift hcm x (Lp.memLp ψ₁)).toLp _)
        ((memLp_circle_mul_shift hcm x (Lp.memLp ψ₂)).toLp _)] with t ht1 ht2 ht3 ht4 ht5
    simp only [Function.comp_apply, Pi.add_apply] at ht4 ht5; rw [ht1, ht5, ht2, ht3, ht4, mul_add]
  map_smul' a ψ := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (memLp_circle_mul_shift hcm x (Lp.memLp (a • ψ))),
      MemLp.coeFn_toLp (memLp_circle_mul_shift hcm x (Lp.memLp ψ)),
      (measurePreserving_add_right volume x).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul a ψ),
      Lp.coeFn_smul a ((memLp_circle_mul_shift hcm x (Lp.memLp ψ)).toLp _)] with t ht1 ht2 ht3 ht4
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at ht3 ht4 ⊢
    rw [ht1, ht4, ht2, ht3]; ring
  norm_map' ψ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    change eLpNorm ((memLp_circle_mul_shift hcm x (Lp.memLp ψ)).toLp _) 2 volume = _
    rw [eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_circle_mul_shift hcm x (Lp.memLp ψ)))]
    exact eLpNorm_circle_mul_shift x ψ (Lp.aestronglyMeasurable ψ)
private noncomputable def Uop {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ))) (x : ℝ) : H2 →L[ℂ] H2 :=
  (Uli hcm x).toContinuousLinearMap
private lemma Uop_coeFn {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ))) (x : ℝ) (ψ : H2) :
    (Uop hcm x ψ : ℝ → ℂ) =ᵐ[volume] fun t => (c (x, t) : ℂ) * ψ (t + x) := MemLp.coeFn_toLp (memLp_circle_mul_shift hcm x (Lp.memLp ψ))
private lemma Uop_norm {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ))) (x : ℝ) (ψ : H2) :
    ‖Uop hcm x ψ‖ = ‖ψ‖ := (Uli hcm x).norm_map ψ
private lemma Uop_mul {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) (x y : ℝ) :
    Uop hc.1 x * Uop hc.1 y = (c (x, y) : ℂ) • Uop hc.1 (x + y) := by
  ext1 ψ; apply Lp.ext; change (Uop hc.1 x (Uop hc.1 y ψ) : ℝ → ℂ) =ᵐ[volume] ((c (x, y) : ℂ) • Uop hc.1 (x + y) ψ : H2)
  filter_upwards [Uop_coeFn hc.1 x (Uop hc.1 y ψ),
    (measurePreserving_add_right volume x).quasiMeasurePreserving.ae_eq_comp (Uop_coeFn hc.1 y ψ),
    Uop_coeFn hc.1 (x + y) ψ, Lp.coeFn_smul (c (x, y) : ℂ) (Uop hc.1 (x + y) ψ)] with t ht1 ht2 ht3 ht4
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at ht2 ht4
  rw [ht1, ht2, ht4, ht3]
  have hcoc := hc.2 y x t; rw [cocycle_symm hc y x, add_comm y x, add_comm x t] at hcoc
  have hcocC : (c (x, y) : ℂ) * (c (x + y, t) : ℂ) = (c (y, t + x) : ℂ) * (c (x, t) : ℂ) :=
    congrArg Subtype.val hcoc
  rw [add_assoc]; linear_combination -(ψ (t + (x + y))) * hcocC
private lemma Uop_comm {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) (x y : ℝ) :
    Uop hc.1 x * Uop hc.1 y = Uop hc.1 y * Uop hc.1 x := by
  rw [Uop_mul hc x y, Uop_mul hc y x, cocycle_symm hc x y, add_comm]
private lemma Uop_zero {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) :
    Uop hc.1 0 = (c (0, 0) : ℂ) • (1 : H2 →L[ℂ] H2) := by
  ext1 ψ; apply Lp.ext; change (Uop hc.1 0 ψ : ℝ → ℂ) =ᵐ[volume] ((c (0, 0) : ℂ) • ψ : H2)
  filter_upwards [Uop_coeFn hc.1 0 ψ, Lp.coeFn_smul (c (0, 0) : ℂ) ψ] with t ht1 ht2
  rw [ht1, ht2, Pi.smul_apply, smul_eq_mul, add_zero, cocycle_zero_left hc.2 t]
private lemma Uop_adjoint {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) (x : ℝ) :
    star (Uop hc.1 x) = (star ((c (x, -x) * c (0, 0) : Circle) : ℂ)) • Uop hc.1 (-x) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ψ φ
  set lam : ℂ := ((c (x, -x) * c (0, 0) : Circle) : ℂ)
  have hlam : lam * star lam = 1 := by rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; norm_num
  have hcomp : Uop hc.1 x (Uop hc.1 (-x) ψ) = lam • ψ := by
    have hm := DFunLike.congr_fun (Uop_mul hc x (-x)) ψ
    change Uop hc.1 x (Uop hc.1 (-x) ψ) = (c (x, -x) : ℂ) • Uop hc.1 (x + -x) ψ at hm
    rw [add_neg_cancel, Uop_zero hc] at hm
    change Uop hc.1 x (Uop hc.1 (-x) ψ) = (c (x, -x) : ℂ) • ((c (0, 0) : ℂ) • ψ) at hm
    rw [smul_smul] at hm; exact hm
  have hmap : inner ℂ (Uop hc.1 (-x) ψ) φ = inner ℂ (Uop hc.1 x (Uop hc.1 (-x) ψ)) (Uop hc.1 x φ) :=
    ((Uli hc.1 x).inner_map_map (Uop hc.1 (-x) ψ) φ).symm
  calc inner ℂ ((star lam • Uop hc.1 (-x)) ψ) φ
      = lam * inner ℂ (Uop hc.1 (-x) ψ) φ := by
        simp only [smul_apply, inner_smul_left, ← RCLike.star_def, star_star]
    _ = lam * inner ℂ (Uop hc.1 x (Uop hc.1 (-x) ψ)) (Uop hc.1 x φ) := by rw [hmap]
    _ = (lam * star lam) * inner ℂ ψ (Uop hc.1 x φ) := by
        rw [hcomp, inner_smul_left, ← RCLike.star_def, ← mul_assoc]
    _ = inner ℂ ψ (Uop hc.1 x φ) := by rw [hlam, one_mul]
private lemma Uop_stronglyMeasurable {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (ψ : H2) : StronglyMeasurable (fun x : ℝ => Uop hcm x ψ) := by
  let _ : MeasurableSpace H2 := borel H2
  have : BorelSpace H2 := ⟨rfl⟩
  refine (measurable_of_dist fun φ => ?_).stronglyMeasurable
  set ψm := (Lp.aestronglyMeasurable ψ).mk ψ
  set φm := (Lp.aestronglyMeasurable φ).mk φ
  have hdist_eq : (fun x : ℝ => dist (Uop hcm x ψ) φ) = fun x : ℝ =>
      ((∫⁻ t : ℝ, ‖(c (x, t) : ℂ) * ψm (t + x) - φm t‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ)).toReal := by
    funext x; rw [dist_eq_norm, Lp.norm_def]; congr 1
    have hae : ((Uop hcm x ψ - φ : H2) : ℝ → ℂ) =ᵐ[volume] fun t => (c (x, t) : ℂ) * ψm (t + x) - φm t := by
      filter_upwards [Lp.coeFn_sub (Uop hcm x ψ) φ, Uop_coeFn hcm x ψ,
        (measurePreserving_add_right volume x).quasiMeasurePreserving.ae_eq_comp
          (Lp.aestronglyMeasurable ψ).ae_eq_mk, (Lp.aestronglyMeasurable φ).ae_eq_mk] with t ht1 ht2 ht3 ht4
      simp only [Function.comp_apply, Pi.sub_apply] at ht1 ht3; rw [ht1, ht2, ht3, ht4]
    rw [eLpNorm_congr_ae hae, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]; simp
  rw [hdist_eq]
  exact (((((hcm.mul ((Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk.measurable.comp
    (measurable_snd.add measurable_fst))).sub
    ((Lp.aestronglyMeasurable φ).stronglyMeasurable_mk.measurable.comp measurable_snd)).enorm).pow_const
    (2 : ℝ)).lintegral_prod_right.pow_const (1 / 2 : ℝ)).ennreal_toReal
private lemma memLp_Lshift {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (y : ℝ) (g : H1) : MemLp (fun z => (c (y, z - y) : ℂ) * g (z - y)) 1 volume := by
  have hmp := measurePreserving_sub_right volume y
  refine ⟨((hcm.comp (measurable_const.prodMk (measurable_id.sub measurable_const))).aestronglyMeasurable).mul
    ((Lp.aestronglyMeasurable g).comp_measurePreserving hmp), ?_⟩
  calc eLpNorm (fun z => (c (y, z - y) : ℂ) * g (z - y)) 1 volume
      = eLpNorm (fun z => g (z - y)) 1 volume :=
        eLpNorm_congr_enorm_ae (ae_of_all _ fun z => by rw [enorm_mul, circle_coe_enorm, one_mul])
    _ = eLpNorm (g : ℝ → ℂ) 1 volume := eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) hmp
    _ < ⊤ := (Lp.memLp g).eLpNorm_lt_top
private noncomputable def Lshift {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (y : ℝ) (g : H1) : H1 := (memLp_Lshift hcm y g).toLp _
private lemma Lshift_coeFn {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (y : ℝ) (g : H1) : (Lshift hcm y g : ℝ → ℂ) =ᵐ[volume] fun z => (c (y, z - y) : ℂ) * g (z - y) :=
  MemLp.coeFn_toLp (memLp_Lshift hcm y g)
private lemma Lshift_comp_measurable {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (g : H1) {Φ : H1 → ℂ} (hΦ : Continuous Φ) : Measurable (fun y : ℝ => Φ (Lshift hcm y g)) := by
  let _ : MeasurableSpace H1 := borel H1
  have : BorelSpace H1 := ⟨rfl⟩
  refine hΦ.measurable.comp (measurable_of_dist fun h => ?_)
  set gm := (Lp.aestronglyMeasurable g).mk g; set hm := (Lp.aestronglyMeasurable h).mk h
  have hdist_eq : (fun y : ℝ => dist (Lshift hcm y g) h) = fun y : ℝ =>
      (∫⁻ z : ℝ, ‖(c (y, z - y) : ℂ) * gm (z - y) - hm z‖ₑ ∂volume).toReal := by
    funext y; rw [dist_eq_norm, Lp.norm_def]; congr 1
    have hae : ((Lshift hcm y g - h : H1) : ℝ → ℂ) =ᵐ[volume] fun z => (c (y, z - y) : ℂ) * gm (z - y) - hm z := by
      filter_upwards [Lp.coeFn_sub (Lshift hcm y g) h, Lshift_coeFn hcm y g,
        (measurePreserving_sub_right volume y).quasiMeasurePreserving.ae_eq_comp
          (Lp.aestronglyMeasurable g).ae_eq_mk, (Lp.aestronglyMeasurable h).ae_eq_mk] with z hz1 hz2 hz3 hz4
      simp only [Function.comp_apply, Pi.sub_apply] at hz1 hz3; rw [hz1, hz2, hz3, hz4]
    rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_enorm]
  rw [hdist_eq]
  exact (((((hcm.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))).mul
    ((Lp.aestronglyMeasurable g).stronglyMeasurable_mk.measurable.comp (measurable_snd.sub measurable_fst))).sub
    ((Lp.aestronglyMeasurable h).stronglyMeasurable_mk.measurable.comp measurable_snd)).enorm).lintegral_prod_right).ennreal_toReal
private lemma memLp_gstar {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (g : H1) : MemLp (fun x => star (g (-x)) * star ((c (x, -x) * c (0, 0) : Circle) : ℂ)) 1 volume := by
  have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
  refine ⟨(Complex.continuous_conj.comp_aestronglyMeasurable
    ((Lp.aestronglyMeasurable g).comp_measurePreserving hmp)).mul
    (Complex.continuous_conj.measurable.comp
      ((hcm.comp (measurable_id.prodMk measurable_neg)).mul measurable_const)).aestronglyMeasurable, ?_⟩
  calc _ = eLpNorm (fun x => g (-x)) 1 volume :=
        eLpNorm_congr_enorm_ae (ae_of_all _ fun x => by
          rw [enorm_mul, RCLike.star_def, RCLike.enorm_conj, RCLike.enorm_conj, circle_coe_enorm, mul_one])
    _ = eLpNorm (g : ℝ → ℂ) 1 volume := eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable g) hmp
    _ < ⊤ := (Lp.memLp g).eLpNorm_lt_top
private noncomputable def gstar {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (g : H1) : H1 := (memLp_gstar hcm g).toLp _
private lemma gstar_coeFn {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (g : H1) : (gstar hcm g : ℝ → ℂ) =ᵐ[volume]
      fun x => star (g (-x)) * star ((c (x, -x) * c (0, 0) : Circle) : ℂ) :=
  MemLp.coeFn_toLp (memLp_gstar hcm g)
private lemma integrable_U_smul {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (g : H1) (ψ : H2) : Integrable (fun x : ℝ => g x • Uop hcm x ψ) volume :=
  ((L1.integrable_coeFn g).norm.mul_const ‖ψ‖).mono'
    ((Lp.aestronglyMeasurable g).smul (Uop_stronglyMeasurable hcm ψ).aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_smul, Uop_norm])
private lemma TopFun_norm_le {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (g : H1) (ψ : H2) : ‖∫ x : ℝ, g x • Uop hcm x ψ‖ ≤ ‖g‖ * ‖ψ‖ := by
  calc _ ≤ ∫ x : ℝ, ‖g x • Uop hcm x ψ‖ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖g x‖ * ‖ψ‖ := by congr 1; funext x; rw [norm_smul, Uop_norm]
    _ = ‖g‖ * ‖ψ‖ := by rw [integral_mul_const, L1.norm_eq_integral_norm]
private noncomputable def Top {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ)))
    (g : H1) : H2 →L[ℂ] H2 :=
  LinearMap.mkContinuous
    { toFun := fun ψ => ∫ x : ℝ, g x • Uop hcm x ψ
      map_add' := fun ψ₁ ψ₂ => by
        simp only [map_add, smul_add]; exact integral_add (integrable_U_smul hcm g ψ₁) (integrable_U_smul hcm g ψ₂)
      map_smul' := fun a ψ => by
        simp only [RingHom.id_apply, map_smul, smul_comm (g _) a]; exact integral_smul a _ }
    ‖g‖ (TopFun_norm_le hcm g)
private lemma Top_continuous {c : ℝ × ℝ → Circle} (hcm : Measurable (fun p => (c p : ℂ))) :
    Continuous (Top hcm) := by
  have hlin : ∀ g₁ g₂ : H1, Top hcm (g₁ - g₂) = Top hcm g₁ - Top hcm g₂ := fun g₁ g₂ => by
    ext1 ψ; change ∫ x, (g₁ - g₂ : H1) x • Uop hcm x ψ = (∫ x, g₁ x • Uop hcm x ψ) - ∫ x, g₂ x • Uop hcm x ψ
    rw [← integral_sub (integrable_U_smul hcm g₁ ψ) (integrable_U_smul hcm g₂ ψ)]
    exact integral_congr_ae (by filter_upwards [Lp.coeFn_sub g₁ g₂] with x hx; rw [hx, Pi.sub_apply, sub_smul])
  refine Metric.continuous_iff.mpr fun g ε hε => ⟨ε, hε, fun g' hg' => ?_⟩
  rw [dist_eq_norm, ← hlin]
  exact lt_of_le_of_lt (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) (TopFun_norm_le hcm _)) (by rwa [dist_eq_norm] at hg')
private lemma Uop_mul_Top {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) (y : ℝ) (g : H1) :
    Uop hc.1 y * Top hc.1 g = Top hc.1 (Lshift hc.1 y g) := by
  ext1 ψ; change Uop hc.1 y (∫ x : ℝ, g x • Uop hc.1 x ψ) = ∫ z : ℝ, (Lshift hc.1 y g) z • Uop hc.1 z ψ
  rw [← (Uop hc.1 y).integral_comp_comm (integrable_U_smul hc.1 g ψ)]
  have h1 : (fun x : ℝ => Uop hc.1 y (g x • Uop hc.1 x ψ)) =
      fun x : ℝ => (g x * (c (y, x) : ℂ)) • Uop hc.1 (x + y) ψ := by
    funext x; rw [map_smul]; have hm := DFunLike.congr_fun (Uop_mul hc y x) ψ
    change Uop hc.1 y (Uop hc.1 x ψ) = (c (y, x) : ℂ) • Uop hc.1 (y + x) ψ at hm
    rw [hm, smul_smul, add_comm]
  rw [h1]
  have hsub : ∫ x : ℝ, (g x * (c (y, x) : ℂ)) • Uop hc.1 (x + y) ψ =
      ∫ z : ℝ, (g (z - y) * (c (y, z - y) : ℂ)) • Uop hc.1 z ψ := by
    simpa [sub_neg_eq_add, add_sub_cancel_right] using
      integral_sub_right_eq_self (μ := volume) (fun z : ℝ => (g (z - y) * (c (y, z - y) : ℂ)) • Uop hc.1 z ψ) (-y)
  rw [hsub]
  exact integral_congr_ae (by filter_upwards [Lshift_coeFn hc.1 y g] with z hz; rw [hz, mul_comm])
private lemma Top_comm_Uop {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) (g : H1) (y : ℝ) :
    Top hc.1 g * Uop hc.1 y = Uop hc.1 y * Top hc.1 g := by
  ext1 ψ; change (∫ x : ℝ, g x • Uop hc.1 x (Uop hc.1 y ψ)) = Uop hc.1 y (∫ x : ℝ, g x • Uop hc.1 x ψ)
  rw [← (Uop hc.1 y).integral_comp_comm (integrable_U_smul hc.1 g ψ)]
  congr 1; funext x; rw [map_smul]; congr 1; exact DFunLike.congr_fun (Uop_comm hc x y) ψ
private lemma Top_comm {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) (g₁ g₂ : H1) :
    Top hc.1 g₁ * Top hc.1 g₂ = Top hc.1 g₂ * Top hc.1 g₁ := by
  ext1 ψ; change Top hc.1 g₁ (∫ y : ℝ, g₂ y • Uop hc.1 y ψ) = ∫ y : ℝ, g₂ y • Uop hc.1 y (Top hc.1 g₁ ψ)
  rw [← (Top hc.1 g₁).integral_comp_comm (integrable_U_smul hc.1 g₂ ψ)]
  congr 1; funext y; rw [map_smul]; congr 1; exact DFunLike.congr_fun (Top_comm_Uop hc g₁ y) ψ
private lemma Top_adjoint {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) (g : H1) :
    star (Top hc.1 g) = Top hc.1 (gstar hc.1 g) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro ψ φ
  have hR : inner ℂ ψ (Top hc.1 g φ) = ∫ x : ℝ, g x * inner ℂ ψ (Uop hc.1 x φ) := by
    change (innerSL ℂ ψ) (∫ x : ℝ, g x • Uop hc.1 x φ) = _
    rw [← (innerSL ℂ ψ).integral_comp_comm (integrable_U_smul hc.1 g φ)]; congr 1; funext x; simp
  have hL : inner ℂ (Top hc.1 (gstar hc.1 g) ψ) φ =
      ∫ x : ℝ, star ((gstar hc.1 g) x) * inner ℂ (Uop hc.1 x ψ) φ := by
    have h1 : inner ℂ φ (Top hc.1 (gstar hc.1 g) ψ) = ∫ x : ℝ, (gstar hc.1 g) x * inner ℂ φ (Uop hc.1 x ψ) := by
      change (innerSL ℂ φ) (∫ x : ℝ, (gstar hc.1 g) x • Uop hc.1 x ψ) = _
      rw [← (innerSL ℂ φ).integral_comp_comm (integrable_U_smul hc.1 (gstar hc.1 g) ψ)]; congr 1; funext x; simp
    rw [← inner_conj_symm, h1, ← integral_conj]; congr 1; funext x; simp [inner_conj_symm]
  rw [hL, hR]
  have h1 : ∫ x : ℝ, g x * inner ℂ ψ (Uop hc.1 x φ) =
      ∫ x : ℝ, g x * ((c (x, -x) * c (0, 0) : Circle) : ℂ) * inner ℂ (Uop hc.1 (-x) ψ) φ := by
    congr 1; funext x
    have hadj : inner ℂ ψ (Uop hc.1 x φ) = inner ℂ ((Uop hc.1 x).adjoint ψ) φ :=
      (ContinuousLinearMap.adjoint_inner_left (Uop hc.1 x) φ ψ).symm
    rw [← ContinuousLinearMap.star_eq_adjoint, Uop_adjoint hc x] at hadj
    simp only [smul_apply, inner_smul_left, ← RCLike.star_def, star_star] at hadj; rw [hadj, mul_assoc]
  rw [h1, ← integral_neg_eq_self (fun x : ℝ =>
    g x * ((c (x, -x) * c (0, 0) : Circle) : ℂ) * inner ℂ (Uop hc.1 (-x) ψ) φ) volume]
  apply integral_congr_ae
  filter_upwards [gstar_coeFn hc.1 g] with x hx
  rw [hx, neg_neg, star_mul, star_star, star_star, mul_comm (g (-x)), cocycle_symm hc (-x) x]
private lemma exists_Top_ne_zero {c : ℝ × ℝ → Circle} (hc : IsBorel2Cocycle c) : ∃ g : H1, Top hc.1 g ≠ 0 := by
  by_contra hall; push Not at hall
  let ψ0 : H2 := indicatorConstLp 2 (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc (by simp) (1 : ℂ)
  have hψ0_ne : ψ0 ≠ 0 := fun h0 => by
    have hnorm : ‖ψ0‖ = 1 := by rw [norm_indicatorConstLp (by norm_num) (by norm_num)]; simp
    rw [h0, norm_zero] at hnorm; norm_num at hnorm
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense H2
  have hae_each : ∀ φ : H2, ∀ᵐ x : ℝ ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → inner ℂ φ (Uop hc.1 x ψ0) = 0 := fun φ => by
    have hmeas_in : Measurable (fun t : ℝ => inner ℂ φ (Uop hc.1 t ψ0)) :=
      ((innerSL ℂ φ).continuous.comp_stronglyMeasurable (Uop_stronglyMeasurable hc.1 ψ0)).measurable
    have hbd : ∀ t, ‖inner ℂ φ (Uop hc.1 t ψ0)‖ ≤ ‖φ‖ * ‖ψ0‖ := fun t => by
      calc _ ≤ ‖φ‖ * ‖Uop hc.1 t ψ0‖ := norm_inner_le_norm _ _
        _ = ‖φ‖ * ‖ψ0‖ := by rw [Uop_norm]
    let h : ℝ → ℂ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun t => star (inner ℂ φ (Uop hc.1 t ψ0)))
    have hdom1 : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => ‖φ‖ * ‖ψ0‖)) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hdom2 : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ : ℝ => (‖φ‖ * ‖ψ0‖) ^ 2)) volume :=
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hmem : MemLp h 1 volume := (memLp_one_iff_integrable).mpr <| Integrable.mono' hdom1
      ((Complex.continuous_conj.measurable.comp hmeas_in).indicator measurableSet_Icc).aestronglyMeasurable
      (ae_of_all _ fun t => by
        by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
        · simp only [h, Set.indicator_of_mem ht]; rw [norm_star]; exact hbd t
        · simp [h, ht])
    let g : H1 := hmem.toLp h
    have hzero : inner ℂ φ (Top hc.1 g ψ0) = 0 := by rw [hall g]; simp
    have hint_real : Integrable (Set.indicator (Set.Icc (0 : ℝ) 1) (fun t => ‖inner ℂ φ (Uop hc.1 t ψ0)‖ ^ 2)) volume :=
      Integrable.mono' hdom2 ((hmeas_in.norm.pow_const 2).indicator measurableSet_Icc).aestronglyMeasurable
        (ae_of_all _ fun t => by
          by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
          · simp only [Set.indicator_of_mem ht, Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd t) 2
          · simp [ht])
    have hint_eq : inner ℂ φ (Top hc.1 g ψ0) =
        Complex.ofRealCLM (∫ x : ℝ, Set.indicator (Set.Icc (0 : ℝ) 1) (fun t => ‖inner ℂ φ (Uop hc.1 t ψ0)‖ ^ 2) x) := by
      rw [← Complex.ofRealCLM.integral_comp_comm hint_real]
      change (innerSL ℂ φ) (∫ x : ℝ, g x • Uop hc.1 x ψ0) = _
      rw [← (innerSL ℂ φ).integral_comp_comm (integrable_U_smul hc.1 g ψ0)]
      apply integral_congr_ae; filter_upwards [MemLp.coeFn_toLp hmem] with t ht
      dsimp only [g]; simp only [innerSL_apply_apply, inner_smul_right, Complex.ofRealCLM_apply]; rw [ht]
      by_cases htI : t ∈ Set.Icc (0 : ℝ) 1
      · simp only [h, Set.indicator_of_mem htI, RCLike.star_def, Complex.conj_mul']; push_cast; rfl
      · simp [h, htI]
    rw [hint_eq] at hzero
    have hreal_zero : ∫ x : ℝ, Set.indicator (Set.Icc (0 : ℝ) 1) (fun t => ‖inner ℂ φ (Uop hc.1 t ψ0)‖ ^ 2) x = 0 := by
      simpa [Complex.ofRealCLM_apply] using hzero
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun t => Set.indicator_nonneg (fun _ _ => sq_nonneg _) t) hint_real).mp hreal_zero
    filter_upwards [hae0] with t ht htI; simpa [htI] using ht
  have hae_all : ∀ᵐ x : ℝ ∂volume, ∀ φ ∈ D, x ∈ Set.Icc (0 : ℝ) 1 → inner ℂ φ (Uop hc.1 x ψ0) = 0 :=
    (ae_ball_iff hD_count).mpr fun φ _ => hae_each φ
  have hex_x : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∀ φ ∈ D, inner ℂ φ (Uop hc.1 x ψ0) = 0 := by
    by_contra hno; push Not at hno
    have hsub : Set.Icc (0 : ℝ) 1 ⊆ {x | ¬ ∀ φ ∈ D, x ∈ Set.Icc (0 : ℝ) 1 → inner ℂ φ (Uop hc.1 x ψ0) = 0} :=
      fun x hx hall' => let ⟨φ, hφD, hne⟩ := hno x hx; hne (hall' φ hφD hx)
    have hvol0 : volume (Set.Icc (0 : ℝ) 1) = 0 := measure_mono_null hsub (ae_iff.mp hae_all)
    simp at hvol0
  obtain ⟨x, _, hx⟩ := hex_x
  have hzero_all : ∀ φ : H2, inner ℂ φ (Uop hc.1 x ψ0) = 0 := fun φ =>
    (isClosed_eq ((innerSL ℂ).flip (Uop hc.1 x ψ0)).continuous continuous_const).closure_subset_iff.mpr
      (fun u hu => hx u hu) (by rw [hD_dense.closure_eq]; trivial)
  exact hψ0_ne (norm_eq_zero.mp (by rw [← Uop_norm hc.1 x ψ0, inner_self_eq_zero.mp (hzero_all _), norm_zero]))

end OMA.P195686

open OMA.P195686 OMA.S_mo_195686 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_195686.main := by
  intro c hc
  obtain ⟨g₀, hg₀⟩ := exists_Top_ne_zero hc
  let S : Set (H2 →L[ℂ] H2) := Set.range (Top hc.1)
  have hS_comm : ∀ x ∈ S, ∀ y ∈ S, x * y = y * x := by rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩; exact Top_comm hc g₁ g₂
  have hS_star : ∀ x ∈ S, star x ∈ S := by rintro _ ⟨g, rfl⟩; exact ⟨gstar hc.1 g, (Top_adjoint hc g).symm⟩
  obtain ⟨χ, hχ_cont, hχ0⟩ := exists_char_ne_zero S hS_comm hS_star ⟨g₀, rfl⟩ hg₀
  let A := (StarAlgebra.adjoin ℂ S).topologicalClosure
  have hmemA : ∀ g : H1, Top hc.1 g ∈ A := fun g =>
    (StarAlgebra.adjoin ℂ S).le_topologicalClosure (StarAlgebra.subset_adjoin ℂ S ⟨g, rfl⟩)
  let a₀ : A := ⟨Top hc.1 g₀, hmemA g₀⟩; let ax : ℝ → A := fun x => ⟨Top hc.1 (Lshift hc.1 x g₀), hmemA _⟩
  let fC : ℝ → ℂ := fun x => χ (ax x) / χ a₀
  have hax_norm : ∀ x : ℝ, ‖fC x‖ = 1 := fun x => by
    have hstar_mul : star (ax x) * ax x = star a₀ * a₀ := by
      apply Subtype.ext
      change star (Top hc.1 (Lshift hc.1 x g₀)) * Top hc.1 (Lshift hc.1 x g₀) =
        star (Top hc.1 g₀) * Top hc.1 g₀
      rw [← Uop_mul_Top hc x g₀, star_mul, mul_assoc, ← mul_assoc (star (Uop hc.1 x))]
      have hunit : star (Uop hc.1 x) * Uop hc.1 x = 1 := by
        rw [Uop_adjoint hc x, smul_mul_assoc, Uop_mul hc (-x) x, neg_add_cancel, Uop_zero hc,
          smul_smul, smul_smul, cocycle_symm hc (-x) x]
        have h1 : star ((c (x, -x) * c (0, 0) : Circle) : ℂ) * ((c (x, -x) : ℂ) * (c (0, 0) : ℂ)) = 1 := by
          have : (c (x, -x) : ℂ) * (c (0, 0) : ℂ) = ((c (x, -x) * c (0, 0) : Circle) : ℂ) := rfl
          rw [this, RCLike.star_def, Complex.conj_mul', Circle.norm_coe]; norm_num
        rw [mul_assoc, h1, one_smul]
      rw [hunit, one_mul]
    have hχ_mul : star (χ (ax x)) * χ (ax x) = star (χ a₀) * χ a₀ := by
      simpa only [map_mul, map_star] using congrArg χ hstar_mul
    have hsq : ‖χ (ax x)‖ ^ 2 = ‖χ a₀‖ ^ 2 := by
      exact_mod_cast (by simpa [RCLike.star_def, Complex.conj_mul'] using hχ_mul :
        ((‖χ (ax x)‖ ^ 2 : ℝ) : ℂ) = ((‖χ a₀‖ ^ 2 : ℝ) : ℂ))
    have hneq : ‖χ (ax x)‖ = ‖χ a₀‖ := by nlinarith [norm_nonneg (χ (ax x)), norm_nonneg (χ a₀)]
    dsimp [fC]; rw [norm_div, hneq, div_self (norm_ne_zero_iff.mpr hχ0)]
  have hfC_meas : Measurable fC :=
    (Lshift_comp_measurable hc.1 g₀ (hχ_cont.comp ((Top_continuous hc.1).subtype_mk _))).div_const (χ a₀)
  have hfC_coc : ∀ x y : ℝ, fC x * fC y = (c (x, y) : ℂ) * fC (x + y) := fun x y => by
    have hprod : ax x * ax y = (c (x, y) : ℂ) • (ax (x + y) * a₀) := by
      apply Subtype.ext
      change Top hc.1 (Lshift hc.1 x g₀) * Top hc.1 (Lshift hc.1 y g₀) =
        (c (x, y) : ℂ) • (Top hc.1 (Lshift hc.1 (x + y) g₀) * Top hc.1 g₀)
      rw [← Uop_mul_Top hc x g₀, ← Uop_mul_Top hc y g₀, ← Uop_mul_Top hc (x + y) g₀]
      calc (Uop hc.1 x * Top hc.1 g₀) * (Uop hc.1 y * Top hc.1 g₀)
          = Uop hc.1 x * (Top hc.1 g₀ * Uop hc.1 y) * Top hc.1 g₀ := by simp only [mul_assoc]
        _ = (Uop hc.1 x * Uop hc.1 y) * Top hc.1 g₀ * Top hc.1 g₀ := by rw [Top_comm_Uop hc g₀ y]; simp only [mul_assoc]
        _ = (c (x, y) : ℂ) • (Uop hc.1 (x + y) * Top hc.1 g₀ * Top hc.1 g₀) := by rw [Uop_mul hc x y]; simp only [smul_mul_assoc]
    have hχ_eq := congrArg χ hprod; simp only [map_mul, map_smul, smul_eq_mul] at hχ_eq
    dsimp [fC]; rw [div_mul_div_comm, hχ_eq]; field_simp [hχ0]
  let f : ℝ → Circle := fun x => ⟨fC x, mem_sphere_zero_iff_norm.mpr (hax_norm x)⟩
  refine ⟨f, hfC_meas, fun x y => Subtype.ext ?_⟩
  have hf_ne : fC (x + y) ≠ 0 := fun h => by have := hax_norm (x + y); rw [h, norm_zero] at this; norm_num at this
  change (c (x, y) : ℂ) = fC x * fC y * (fC (x + y))⁻¹
  rw [hfC_coc x y, mul_assoc, mul_inv_cancel₀ hf_ne, mul_one]
