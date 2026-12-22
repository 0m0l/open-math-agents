import OMAStatements.S_mo_413331

open scoped ComplexOrder

namespace OMA.P_mo_413331

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

lemma one_nonneg' : (0 : A) ≤ 1 := by
  have h := star_mul_self_nonneg (1 : A)
  rwa [star_one, mul_one] at h

lemma algebraMap_nonneg' {δ : ℝ} (hδ : 0 ≤ δ) : (0 : A) ≤ algebraMap ℝ A δ := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact smul_nonneg hδ one_nonneg'

/-- A positive functional takes real values on self-adjoint elements. -/
lemma im_eq_zero_of_pos (φ : A →ₚ[ℂ] ℂ) {a : A} (ha : IsSelfAdjoint a) : (φ a).im = 0 := by
  have h1 : φ (star a) = star (φ a) := map_star φ a
  rw [ha.star_eq] at h1
  have h2 := congrArg Complex.im h1
  rw [Complex.star_def, Complex.conj_im] at h2
  linarith

omit [StarOrderedRing A] in
lemma pos_apply_algebraMap (φ : A →ₚ[ℂ] ℂ) (h1 : φ 1 = 1) (r : ℝ) :
    φ (algebraMap ℝ A r) = (r : ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, PositiveLinearMap.map_smul_of_tower, h1]
  simp

omit [PartialOrder A] [StarOrderedRing A] in
/-- A unital contractive functional takes real values on self-adjoint elements. -/
lemma im_eq_zero_of_contractive [Nontrivial A] (f : A →ₗ[ℂ] ℂ) (h1 : f 1 = 1)
    (hb : ∀ a, ‖f a‖ ≤ ‖a‖) {h : A} (hh : IsSelfAdjoint h) : (f h).im = 0 := by
  by_contra hy
  set y := (f h).im with hy_def
  set x := (f h).re with hx_def
  have hy' : y ≠ 0 := hy
  set t : ℝ := (‖h‖ ^ 2 + 1) / (2 * y) with ht
  have h2yt : 2 * y * t = ‖h‖ ^ 2 + 1 := by
    rw [ht]
    field_simp
  set c : ℂ := (t : ℂ) * Complex.I with hc
  set u : A := h + c • (1 : A) with hu
  have hsc : star c = -c := by
    rw [hc, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hcc : -c * c = ((t ^ 2 : ℝ) : ℂ) := by
    rw [hc]
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hstar : star u * u = h * h + ((t ^ 2 : ℝ) : ℂ) • (1 : A) := by
    rw [hu, star_add, hh.star_eq, star_smul, star_one, hsc, ← hcc]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have hnu : ‖u‖ ^ 2 ≤ ‖h‖ ^ 2 + t ^ 2 := by
    have e1 : ‖u‖ ^ 2 = ‖star u * u‖ := by rw [CStarRing.norm_star_mul_self, sq]
    rw [e1, hstar]
    calc ‖h * h + ((t ^ 2 : ℝ) : ℂ) • (1 : A)‖
        ≤ ‖h * h‖ + ‖((t ^ 2 : ℝ) : ℂ) • (1 : A)‖ := norm_add_le _ _
      _ ≤ ‖h‖ * ‖h‖ + t ^ 2 := by
          gcongr
          · exact norm_mul_le _ _
          · rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (sq_nonneg t)]
      _ = ‖h‖ ^ 2 + t ^ 2 := by ring
  have hfu : f u = f h + c := by
    rw [hu, map_add, map_smul, h1, smul_eq_mul, mul_one]
  have hfu2 : ‖f u‖ ^ 2 = x ^ 2 + (y + t) ^ 2 := by
    rw [hfu, Complex.sq_norm, Complex.normSq_apply]
    simp [hc, hx_def, hy_def]
    ring
  have h3 : ‖f u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    have := hb u
    gcongr
  nlinarith [sq_nonneg x, sq_nonneg y]

/-- A unital contractive functional on a unital C*-algebra is positive. -/
lemma nonneg_of_contractive [Nontrivial A] (f : A →ₗ[ℂ] ℂ) (h1 : f 1 = 1)
    (hb : ∀ a, ‖f a‖ ≤ ‖a‖) (a : A) (ha : 0 ≤ a) : 0 ≤ f a := by
  have hsa : IsSelfAdjoint a := IsSelfAdjoint.of_nonneg ha
  have him := im_eq_zero_of_contractive f h1 hb hsa
  set r := ‖a‖ with hr
  have hb0 : 0 ≤ algebraMap ℝ A r - a :=
    sub_nonneg.mpr (IsSelfAdjoint.le_algebraMap_norm_self hsa)
  have hb1 : algebraMap ℝ A r - a ≤ algebraMap ℝ A r := sub_le_self _ ha
  have hnb : ‖algebraMap ℝ A r - a‖ ≤ r := by
    have := CStarAlgebra.norm_le_norm_of_nonneg_of_le hb0 hb1
    rwa [norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (norm_nonneg a)] at this
  have hfa : f (algebraMap ℝ A r - a) = (r : ℂ) - f a := by
    rw [map_sub, Algebra.algebraMap_eq_smul_one, LinearMap.map_smul_of_tower, h1]
    simp
  have h2 : ‖(r : ℂ) - f a‖ ≤ r := by
    have := hb (algebraMap ℝ A r - a)
    rw [hfa] at this
    exact this.trans hnb
  have h3 : |r - (f a).re| ≤ r := by
    have := Complex.abs_re_le_norm ((r : ℂ) - f a)
    rw [Complex.sub_re, Complex.ofReal_re] at this
    exact this.trans h2
  rw [Complex.nonneg_iff]
  refine ⟨?_, him.symm⟩
  have := (abs_le.mp h3).2
  linarith

omit [PartialOrder A] [StarOrderedRing A] in
/-- Hahn-Banach: if `1` has distance at least `1` from `W`, there is a unital contractive
functional vanishing on `W`. -/
lemma exists_contractive [Nontrivial A] (W : Submodule ℂ A)
    (hW : ∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖) :
    ∃ f : A →ₗ[ℂ] ℂ, f 1 = 1 ∧ (∀ a, ‖f a‖ ≤ ‖a‖) ∧ ∀ w ∈ W, f w = 0 := by
  set x : A ⧸ W := Submodule.Quotient.mk 1 with hx
  have hx1 : 1 ≤ ‖x‖ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨m, hm, hm'⟩ := Submodule.Quotient.norm_mk_lt x hε
    have hmem : (1 : A) - m ∈ W := by
      rw [← Submodule.Quotient.eq]
      exact hm.symm
    have := hW _ hmem
    rw [sub_sub_cancel] at this
    linarith
  have hx2 : ‖x‖ ≤ 1 := by
    have := Submodule.Quotient.norm_mk_le W (1 : A)
    rwa [norm_one] at this
  have hxn : ‖x‖ = 1 := le_antisymm hx2 hx1
  obtain ⟨g, hg1, hgx⟩ := exists_dual_vector ℂ x (by rw [hxn]; exact one_ne_zero)
  refine ⟨g.toLinearMap ∘ₗ W.mkQ, ?_, ?_, ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      ContinuousLinearMap.coe_coe]
    rw [← hx, hgx, hxn]
    simp
  · intro a
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      ContinuousLinearMap.coe_coe]
    calc ‖g (Submodule.Quotient.mk a)‖ ≤ ‖g‖ * ‖(Submodule.Quotient.mk a : A ⧸ W)‖ :=
          g.le_opNorm _
      _ ≤ 1 * ‖a‖ := by
          rw [hg1]
          gcongr
          exact Submodule.Quotient.norm_mk_le W a
      _ = ‖a‖ := one_mul _
  · intro w hw
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply,
      ContinuousLinearMap.coe_coe]
    rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, map_zero]

/-- (ii) implies (i). -/
lemma state_of_dist (W : Submodule ℂ A) (hW : ∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖) :
    ∃ φ : A →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ w ∈ W, φ w = 0 := by
  have hnt : Nontrivial A := by
    have h0 := hW 0 W.zero_mem
    rw [sub_zero] at h0
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    rw [h, norm_zero] at h0
    linarith
  obtain ⟨f, hf1, hfb, hfW⟩ := exists_contractive W hW
  exact ⟨PositiveLinearMap.mk₀ f (nonneg_of_contractive f hf1 hfb), hf1, hfW⟩

/-- (i) implies (iii). -/
lemma no_dominating_of_state (W : Submodule ℂ A) (φ : A →ₚ[ℂ] ℂ) (h1 : φ 1 = 1)
    (hW : ∀ w ∈ W, φ w = 0) :
    ¬ ∃ w ∈ W, ∃ δ : ℝ, 0 < δ ∧ algebraMap ℝ A δ ≤ w + star w := by
  rintro ⟨w, hw, δ, hδ, hle⟩
  have h2 := OrderHomClass.mono φ hle
  rw [pos_apply_algebraMap φ h1, map_add, map_star, hW w hw, star_zero, add_zero] at h2
  have h3 := (Complex.le_def.mp h2).1
  rw [Complex.ofReal_re, Complex.zero_re] at h3
  linarith

/-- (iii) implies (ii). -/
lemma dist_of_no_dominating (W : Submodule ℂ A)
    (h : ¬ ∃ w ∈ W, ∃ δ : ℝ, 0 < δ ∧ algebraMap ℝ A δ ≤ w + star w) :
    ∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖ := by
  intro w hw
  by_contra hlt
  push Not at hlt
  apply h
  set v := (1 : A) - w with hv
  set s := v + star v with hs_def
  have hs : IsSelfAdjoint s := by
    rw [hs_def, IsSelfAdjoint, star_add, star_star, add_comm]
  have hns : ‖s‖ < 2 := by
    calc ‖s‖ ≤ ‖v‖ + ‖star v‖ := norm_add_le _ _
      _ = 2 * ‖v‖ := by rw [norm_star]; ring
      _ < 2 := by linarith
  refine ⟨w, hw, 2 - ‖s‖, by linarith, ?_⟩
  have hle := IsSelfAdjoint.le_algebraMap_norm_self hs
  have heq : w + star w = 2 - s := by
    rw [hs_def, hv, star_sub, star_one, ← one_add_one_eq_two]
    abel
  rw [heq, map_sub, map_ofNat]
  exact sub_le_sub_left hle _

/-- If no element of `W` dominates a positive multiple of `1` after symmetrisation, then
there is a state vanishing on `W`. -/
lemma state_of_no_dominating (W : Submodule ℂ A)
    (h : ¬ ∃ w ∈ W, ∃ δ : ℝ, 0 < δ ∧ algebraMap ℝ A δ ≤ w + star w) :
    ∃ φ : A →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ w ∈ W, φ w = 0 :=
  state_of_dist W (dist_of_no_dominating W h)

/-- Upper squeeze or a second state. -/
lemma upper_or_state (W : Submodule ℂ A) (φ0 : A →ₚ[ℂ] ℂ) (h01 : φ0 1 = 1)
    (h0W : ∀ w ∈ W, φ0 w = 0) (a : A) (ha : IsSelfAdjoint a) (c : ℝ) (hc : (φ0 a).re < c) :
    (∃ ψ : A →ₚ[ℂ] ℂ, ψ 1 = 1 ∧ (∀ w ∈ W, ψ w = 0) ∧ ψ a = c) ∨
    ∃ w ∈ W, a ≤ algebraMap ℝ A c + (w + star w) := by
  set b : A := a - algebraMap ℝ A c with hb_def
  have hb : IsSelfAdjoint b := ha.sub (IsSelfAdjoint.algebraMap A (IsSelfAdjoint.all c))
  by_cases hex : ∃ w' ∈ W ⊔ Submodule.span ℂ {b}, ∃ δ : ℝ, 0 < δ ∧
      algebraMap ℝ A δ ≤ w' + star w'
  · right
    obtain ⟨w', hw', δ, hδ, hle⟩ := hex
    obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hw'
    obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.mp hz
    set μ : ℝ := 2 * l.re with hμ
    have hsum : w + l • b + star (w + l • b) = (w + star w) + μ • b := by
      rw [star_add, star_smul, hb.star_eq]
      have hl : l • b + star l • b = μ • b := by
        rw [← add_smul, Complex.star_def, Complex.add_conj, Complex.coe_smul]
      rw [← hl]
      abel
    rw [hsum] at hle
    rcases le_or_gt 0 μ with hμ0 | hμ0
    · exfalso
      have h2 := OrderHomClass.mono φ0 hle
      rw [pos_apply_algebraMap φ0 h01, map_add, map_add, map_star, h0W w hw, star_zero,
        add_zero, zero_add, PositiveLinearMap.map_smul_of_tower, hb_def, map_sub,
        pos_apply_algebraMap φ0 h01] at h2
      have h3 := (Complex.le_def.mp h2).1
      rw [Complex.ofReal_re, Complex.real_smul, Complex.re_ofReal_mul, Complex.sub_re,
        Complex.ofReal_re] at h3
      nlinarith
    · set r : ℝ := (-μ)⁻¹ with hr
      have hrpos : 0 < r := inv_pos.mpr (by linarith)
      have hrμ : r * μ = -1 := by
        rw [hr, inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt hμ0)]
      refine ⟨(r : ℂ) • w, W.smul_mem _ hw, ?_⟩
      have hw2 : (r : ℂ) • w + star ((r : ℂ) • w) = r • (w + star w) := by
        rw [star_smul, Complex.star_def, Complex.conj_ofReal, ← smul_add, Complex.coe_smul]
      rw [hw2]
      have e1 : r • ((w + star w) + μ • b - algebraMap ℝ A δ) =
          r • (w + star w) - b - r • algebraMap ℝ A δ := by
        rw [smul_sub, smul_add, smul_smul, hrμ, neg_one_smul]
        abel
      have hX : 0 ≤ r • (w + star w) - b - r • algebraMap ℝ A δ := by
        rw [← e1]
        exact smul_nonneg hrpos.le (sub_nonneg.mpr hle)
      have hD : 0 ≤ r • algebraMap ℝ A δ := smul_nonneg hrpos.le (algebraMap_nonneg' hδ.le)
      have e2 : algebraMap ℝ A c + r • (w + star w) - a =
          (r • (w + star w) - b - r • algebraMap ℝ A δ) + r • algebraMap ℝ A δ := by
        rw [hb_def]
        abel
      have := add_nonneg hX hD
      rw [← e2] at this
      exact sub_nonneg.mp this
  · left
    obtain ⟨ψ, hψ1, hψW⟩ := state_of_no_dominating _ hex
    refine ⟨ψ, hψ1, fun w hw => hψW w (Submodule.mem_sup_left hw), ?_⟩
    have := hψW b (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
    rw [hb_def, map_sub, pos_apply_algebraMap ψ hψ1, sub_eq_zero] at this
    exact this

/-- Lower squeeze or a second state. -/
lemma lower_or_state (W : Submodule ℂ A) (φ0 : A →ₚ[ℂ] ℂ) (h01 : φ0 1 = 1)
    (h0W : ∀ w ∈ W, φ0 w = 0) (a : A) (ha : IsSelfAdjoint a) (c : ℝ) (hc : c < (φ0 a).re) :
    (∃ ψ : A →ₚ[ℂ] ℂ, ψ 1 = 1 ∧ (∀ w ∈ W, ψ w = 0) ∧ ψ a = c) ∨
    ∃ w ∈ W, algebraMap ℝ A c + (w + star w) ≤ a := by
  have hc' : (φ0 (-a)).re < -c := by
    rw [map_neg, Complex.neg_re]
    linarith
  rcases upper_or_state W φ0 h01 h0W (-a) ha.neg (-c) hc' with ⟨ψ, hψ1, hψW, hψa⟩ | ⟨w, hw, hle⟩
  · left
    refine ⟨ψ, hψ1, hψW, ?_⟩
    rw [map_neg, Complex.ofReal_neg] at hψa
    exact neg_inj.mp hψa
  · right
    refine ⟨-w, W.neg_mem hw, ?_⟩
    have := neg_le_neg hle
    rw [neg_neg] at this
    convert this using 1
    rw [map_neg, star_neg]
    abel

lemma re_bounds (W : Submodule ℂ A) (χ : A →ₚ[ℂ] ℂ) (h1 : χ 1 = 1) (hW : ∀ w ∈ W, χ w = 0)
    {a : A} {t ε : ℝ} {w₁ w₂ : A} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W)
    (hlo : algebraMap ℝ A t + (w₁ + star w₁) ≤ a)
    (hhi : a ≤ algebraMap ℝ A (t + ε) + (w₂ + star w₂)) :
    t ≤ (χ a).re ∧ (χ a).re ≤ t + ε := by
  have e : ∀ s : ℝ, ∀ w ∈ W, χ (algebraMap ℝ A s + (w + star w)) = s := by
    intro s w hw
    rw [map_add, map_add, map_star, hW w hw, star_zero, add_zero, add_zero,
      pos_apply_algebraMap χ h1]
  have l := OrderHomClass.mono χ hlo
  have u := OrderHomClass.mono χ hhi
  rw [e t w₁ hw₁] at l
  rw [e (t + ε) w₂ hw₂] at u
  have l' := (Complex.le_def.mp l).1
  have u' := (Complex.le_def.mp u).1
  rw [Complex.ofReal_re] at l' u'
  exact ⟨l', u'⟩

end OMA.P_mo_413331

open OMA.P_mo_413331 in
theorem OMA.solution : type_of% @OMA.S_mo_413331.main := by
  intro A _ _ _ W
  have i_ii : (∃ φ : A →ₚ[ℂ] ℂ, φ 1 = 1 ∧ ∀ w ∈ W, φ w = 0) → ∀ w ∈ W, 1 ≤ ‖(1 : A) - w‖ :=
    fun ⟨φ, h1, hW⟩ => dist_of_no_dominating W (no_dominating_of_state W φ h1 hW)
  refine ⟨⟨i_ii, state_of_dist W⟩,
    ⟨fun ⟨φ, h1, hW⟩ => no_dominating_of_state W φ h1 hW, state_of_no_dominating W⟩, ?_⟩
  constructor
  · rintro ⟨φ0, ⟨h01, h0W⟩, huniq⟩
    refine ⟨i_ii ⟨φ0, h01, h0W⟩, fun a ha ε hε => ?_⟩
    by_contra hne
    set c0 := (φ0 a).re with hc0
    have hφ0a : φ0 a = (c0 : ℂ) := by
      apply Complex.ext
      · simp [hc0]
      · simp [im_eq_zero_of_pos φ0 ha]
    have key : ∀ c : ℝ, c ≠ c0 →
        ¬ ∃ ψ : A →ₚ[ℂ] ℂ, ψ 1 = 1 ∧ (∀ w ∈ W, ψ w = 0) ∧ ψ a = c := by
      rintro c hc ⟨ψ, hψ1, hψW, hψa⟩
      have hψ := huniq ψ ⟨hψ1, hψW⟩
      rw [hψ, hφ0a] at hψa
      exact hc (Complex.ofReal_injective hψa).symm
    rcases upper_or_state W φ0 h01 h0W a ha (c0 + ε / 2) (by linarith) with hs | ⟨w₂, hw₂, hup⟩
    · exact key _ (by linarith) hs
    rcases lower_or_state W φ0 h01 h0W a ha (c0 - ε / 2) (by linarith) with hs | ⟨w₁, hw₁, hlow⟩
    · exact key _ (by linarith) hs
    apply hne
    refine ⟨c0 - ε / 2, w₁, hw₁, w₂, hw₂, hlow, ?_⟩
    have e : c0 - ε / 2 + ε = c0 + ε / 2 := by ring
    rw [e]
    exact hup
  · rintro ⟨hdist, hsand⟩
    obtain ⟨φ, hφ1, hφW⟩ := state_of_dist W hdist
    refine ⟨φ, ⟨hφ1, hφW⟩, fun ψ hψ => ?_⟩
    obtain ⟨hψ1, hψW⟩ := hψ
    have hre : ∀ h : A, IsSelfAdjoint h → ∀ χ₁ χ₂ : A →ₚ[ℂ] ℂ, χ₁ 1 = 1 → (∀ w ∈ W, χ₁ w = 0) →
        χ₂ 1 = 1 → (∀ w ∈ W, χ₂ w = 0) → (χ₁ h).re ≤ (χ₂ h).re := by
      intro h hh χ₁ χ₂ h11 h1W h21 h2W
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨t, w₁, hw₁, w₂, hw₂, hlo, hhi⟩ := hsand h hh ε hε
      have b1 := re_bounds W χ₁ h11 h1W hw₁ hw₂ hlo hhi
      have b2 := re_bounds W χ₂ h21 h2W hw₁ hw₂ hlo hhi
      linarith [b1.2, b2.1]
    have hsa : ∀ h : A, IsSelfAdjoint h → ψ h = φ h := by
      intro h hh
      apply Complex.ext
      · exact le_antisymm (hre h hh ψ φ hψ1 hψW hφ1 hφW) (hre h hh φ ψ hφ1 hφW hψ1 hψW)
      · rw [im_eq_zero_of_pos ψ hh, im_eq_zero_of_pos φ hh]
    ext x
    rw [← realPart_add_I_smul_imaginaryPart x, map_add, map_add, map_smul, map_smul,
      hsa _ (realPart x).2, hsa _ (imaginaryPart x).2]
