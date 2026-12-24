import OMAStatements.S_mo_417762

open OMA.S_mo_417762
open scoped Manifold ContDiff
open Set Function

namespace OMA.P_mo_417762

variable (f : ℝ →ₗ[ℚ] ℚ)

lemma period (hf : f Real.pi = 1) (m : ℤ) : f ((m : ℝ) * (2 * Real.pi)) = 2 * (m : ℚ) := by
  have h : (m : ℝ) * (2 * Real.pi) = m • ((2 : ℤ) • Real.pi) := by
    simp [zsmul_eq_mul]
  rw [h, map_zsmul, map_zsmul, hf]
  simp [zsmul_eq_mul, mul_comm]

lemma exp_inj_ker (hf : f Real.pi = 1) : Injective (fun a : f.ker => Circle.exp a.val) := by
  intro a b h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h
  have hh := congrArg f hm
  rw [map_add, period f hf, LinearMap.mem_ker.mp a.property,
    LinearMap.mem_ker.mp b.property] at hh
  have hm0 : m = 0 := by exact_mod_cast (show (m : ℚ) = 0 by linarith)
  apply Subtype.ext
  simpa [hm0] using hm

lemma uncountable_ker (hf : f Real.pi = 1) : Uncountable f.ker := by
  let g : ℝ → ℚ × f.ker := fun x =>
    (f x, ⟨x - f x • Real.pi, by simp [LinearMap.mem_ker, hf]⟩)
  have hg : Injective g := by
    intro x y h
    have h1 : f x = f y := congrArg Prod.fst h
    have h2 : x - f x • Real.pi = y - f y • Real.pi :=
      congrArg (fun a : ℚ × f.ker => a.2.val) h
    rw [h1] at h2
    exact sub_left_injective h2
  by_contra hn
  letI : Countable f.ker := not_uncountable_iff.mp hn
  exact not_uncountable (α := ℚ × f.ker) hg.uncountable

noncomputable def rot : Multiplicative f.ker →* Equiv.Perm Circle where
  toFun a := Equiv.mulLeft (Circle.exp a.toAdd.val)
  map_one' := by ext z; simp
  map_mul' a b := by
    apply Equiv.ext
    intro z
    change Circle.exp (a.toAdd.val + b.toAdd.val) * z =
      Circle.exp a.toAdd.val * (Circle.exp b.toAdd.val * z)
    rw [Circle.exp_add, mul_assoc]

lemma rot_inj (hf : f Real.pi = 1) : Injective (rot f) := by
  intro a b h
  have he := congrArg (fun p : Equiv.Perm Circle => p 1) h
  change a.toAdd = b.toAdd
  exact exp_inj_ker f hf (by simpa [rot] using he)

lemma phase_period (hf : f Real.pi = 1) {z : Circle} (hz : ∃ a : f.ker, Circle.exp a.val = z) :
    ∃ m : ℤ, f (Complex.arg z) = 2 * (m : ℚ) := by
  obtain ⟨a, ha⟩ := hz
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp ((Circle.exp_arg z).trans ha.symm)
  refine ⟨m, ?_⟩
  rw [hm, map_add, LinearMap.mem_ker.mp a.property, zero_add, period f hf]

lemma two_int_not_one (m : ℤ) : (2 : ℚ) * (m : ℚ) ≠ 1 := by
  intro h
  have hh : 2 * m = (1 : ℤ) := by exact_mod_cast h
  omega

lemma curve_const (hf : f Real.pi = 1) (γ : ℝ → Circle) (hc : Continuous γ) (h0 : γ 0 = 1)
    (hγ : ∀ t, ∃ a : f.ker, Circle.exp a.val = γ t) (t : ℝ) : γ t = 1 := by
  let p : ℝ → ℝ := fun s => Complex.arg (γ s) / Real.pi
  have harg : ∀ s, Complex.arg (γ s) ≠ Real.pi := by
    intro s hs
    obtain ⟨m, hm⟩ := phase_period f hf (hγ s)
    rw [hs, hf] at hm
    exact two_int_not_one m hm.symm
  have hp : Continuous p := by
    apply Continuous.div_const
    apply continuous_iff_continuousAt.mpr
    intro s
    have hcoe : ContinuousAt (fun u : ℝ => (γ u : ℂ)) s :=
      (continuous_subtype_val.comp hc).continuousAt
    have hcomp : ContinuousAt (Complex.arg ∘ (fun u : ℝ => (γ u : ℂ))) s :=
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff_arg.mpr
        ⟨harg s, (γ s).coe_ne_zero⟩)).comp (f := fun u : ℝ => (γ u : ℂ)) hcoe
    exact hcomp
  have hp0 : p 0 = 0 := by simp [p, h0]
  have hbound (s : ℝ) : -1 < p s ∧ p s ≤ 1 := by
    constructor
    · apply (lt_div_iff₀ Real.pi_pos).mpr
      simpa using Complex.neg_pi_lt_arg (γ s : ℂ)
    · apply (div_le_iff₀ Real.pi_pos).mpr
      simpa using Complex.arg_le_pi (γ s : ℂ)
  have hrat (q : ℚ) (hq1 : -1 < q) (hq2 : q < 1) (hq0 : q ≠ 0) :
      (q : ℝ) ∉ range p := by
    rintro ⟨s, hs⟩
    have he : Complex.arg (γ s) = q • Real.pi := by
      rw [Rat.smul_def]
      exact (div_eq_iff Real.pi_ne_zero).mp hs
    obtain ⟨m, hm⟩ := phase_period f hf (hγ s)
    rw [he, map_smul, hf, smul_eq_mul, mul_one] at hm
    have h1 : (-1 : ℚ) < (m : ℚ) := by linarith
    have h2 : (m : ℚ) < 1 := by linarith
    have h3 : (-1 : ℤ) < m := by exact_mod_cast h1
    have h4 : m < 1 := by exact_mod_cast h2
    have h5 : m = 0 := by omega
    exact hq0 (by simpa [h5] using hm)
  have hz : p t = 0 := by
    by_contra hn
    have ho := (isPreconnected_range hp).ordConnected
    have hzero : (0 : ℝ) ∈ range p := ⟨0, hp0⟩
    have ht : p t ∈ range p := ⟨t, rfl⟩
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · obtain ⟨q, hqt, hqz⟩ := exists_rat_btwn hlt
      have h1 : (-1 : ℚ) < q := by exact_mod_cast (hbound t).1.trans hqt
      have h2 : q < (1 : ℚ) := by exact_mod_cast hqz.trans zero_lt_one
      have h3 : q ≠ 0 := by exact ne_of_lt (by exact_mod_cast hqz)
      exact hrat q h1 h2 h3 (ho.out ht hzero ⟨hqt.le, hqz.le⟩)
    · obtain ⟨q, hqz, hqt⟩ := exists_rat_btwn hgt
      have h1 : (-1 : ℚ) < q := by exact_mod_cast (by linarith : (-1 : ℝ) < q)
      have h2 : q < (1 : ℚ) := by exact_mod_cast hqt.trans_le (hbound t).2
      have h3 : q ≠ 0 := by exact ne_of_gt (by exact_mod_cast hqz)
      exact hrat q h1 h2 h3 (ho.out hzero ht ⟨hqz.le, hqt.le⟩)
  exact Circle.arg_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right Real.pi_ne_zero)

lemma flow_trivial (hf : f Real.pi = 1) {X : Field 1 Circle} (φ : FlowIn (rot f).range X) (t : ℝ) :
    φ.timeMap t = 1 := by
  let γ : ℝ → Circle := fun s => (φ.timeMap s).val 1
  have hγ (s : ℝ) : ∃ a : f.ker, Circle.exp a.val = γ s := by
    obtain ⟨a, ha⟩ := (φ.timeMap s).property
    exact ⟨a.toAdd, by simpa [rot, γ] using congrArg (fun p : Equiv.Perm Circle => p 1) ha⟩
  have ht := curve_const f hf γ (φ.integral_curve 1).continuous
    (by simp [γ, φ.time_zero]) hγ t
  obtain ⟨a, ha⟩ := (φ.timeMap t).property
  have he : Circle.exp a.toAdd.val = 1 := by
    rw [← ht]
    simpa [rot, γ] using congrArg (fun p : Equiv.Perm Circle => p 1) ha
  apply Subtype.ext
  rw [← ha]
  ext z
  simp [rot, he]

lemma flow_zero (hf : f Real.pi = 1) {X : Field 1 Circle} (φ : FlowIn (rot f).range X) : X = 0 := by
  funext x
  have hc : (fun t : ℝ => (φ.timeMap t).val x) = fun _ => x := by
    funext t
    simp [flow_trivial f hf φ t]
  have hd := φ.integral_curve x
  rw [hc] at hd
  have h := hasMFDerivAt_unique (hd 0) (hasMFDerivAt_const x (0 : ℝ))
  have he := congrArg (fun a : ℝ →L[ℝ] TangentSpace (𝓡 1) x => a 1) h
  change (1 : ℝ) • X x = 0 at he
  simpa using he

end OMA.P_mo_417762

open OMA.P_mo_417762

theorem OMA.solution : type_of% @OMA.S_mo_417762.main := by
  classical
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ Real.pi_ne_zero
  refine ⟨1, Circle, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, (rot f).range, ?_, ?_, ?_⟩
  · intro g
    obtain ⟨a, ha⟩ := g.property
    rw [← ha]
    exact contMDiff_mul_left
  · have h : generatedLieAlgebra (n := 1) (rot f).range = ⊥ := by
      apply le_antisymm _ bot_le
      apply sInf_le
      constructor
      · rintro X ⟨φ⟩
        simpa using flow_zero f hf φ
      · intro X hX Y hY
        simp only [Submodule.mem_bot] at hX hY ⊢
        simp [hX, hY]
    rw [h]
    infer_instance
  · have h : flowSubgroup (n := 1) (rot f).range = ⊥ := by
      apply le_antisymm _ bot_le
      apply (Subgroup.closure_le _).mpr
      rintro g ⟨X, φ, t, rfl⟩
      exact Subgroup.mem_bot.mpr (flow_trivial f hf φ t)
    rw [h]
    haveI : Uncountable (Multiplicative f.ker) := uncountable_ker f hf
    haveI : Uncountable (rot f).range :=
      (MonoidHom.rangeRestrict_injective_iff.mpr (rot_inj f hf)).uncountable
    exact (QuotientGroup.quotientEquivSelf _).symm.injective.uncountable
