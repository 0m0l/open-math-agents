import OMAStatements.S_mo_225259

open Filter Asymptotics Set
open scoped Topology

namespace OMA.FractionalContact

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem absRpowLittleO {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    (fun t : ℝ => |t| ^ b) =o[𝓝 0] fun t => |t| ^ a := by
  have hd : 0 < b - a := sub_pos.mpr hab
  have hlim : Tendsto (fun t : ℝ => |t| ^ (b - a)) (𝓝 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => |t| ^ (b - a)) 0 :=
      (Real.continuousAt_rpow_const |(0 : ℝ)| (b - a) (Or.inr hd.le)).comp
        continuous_abs.continuousAt
    simpa only [ContinuousAt, abs_zero, Real.zero_rpow hd.ne'] using hc
  have hsmall := (isLittleO_one_iff ℝ).2 hlim
  have hmul := hsmall.mul_isBigO (isBigO_refl (fun t : ℝ => |t| ^ a) (𝓝 0))
  refine hmul.congr (fun t => ?_) (fun t => one_mul _)
  rw [← Real.rpow_add_of_nonneg (abs_nonneg t) hd.le ha]
  congr 1
  ring

private theorem taylorZero {f : ℝ → E} {m : ℕ}
    (h : ∀ j ≤ m, iteratedDeriv j f 0 = 0) (t : ℝ) :
    taylorWithinEval f m univ 0 t = 0 := by
  induction m with
  | zero => simpa using h 0 (le_refl 0)
  | succ m ih =>
      rw [taylorWithinEval_succ, ih (fun j hj => h j (Nat.le_succ_of_le hj)),
        iteratedDerivWithin_univ, h (m + 1) (le_refl _), smul_zero, add_zero]

private theorem taylorLeading {f : ℝ → E} {m : ℕ}
    (h : ∀ j ≤ m, iteratedDeriv j f 0 = 0) (t : ℝ) :
    taylorWithinEval f (m + 1) univ 0 t =
      t ^ (m + 1) • (((Nat.factorial (m + 1) : ℝ)⁻¹) • iteratedDeriv (m + 1) f 0) := by
  rw [taylorWithinEval_succ, taylorZero h, zero_add, sub_zero,
    iteratedDerivWithin_univ, smul_smul, Nat.factorial_succ, Nat.cast_mul]
  congr 1
  push_cast
  ring

private theorem vanishOfNatLittleO (f : ℝ → E) (hf : ContDiff ℝ ⊤ f) (m : ℕ)
    (h : f =o[𝓝 0] fun t : ℝ => t ^ m) : ∀ j ≤ m, iteratedDeriv j f 0 = 0 := by
  induction m with
  | zero =>
      have hz : Tendsto f (𝓝 0) (𝓝 0) := (isLittleO_one_iff ℝ).1 (by simpa using h)
      have hz' : f 0 = 0 := tendsto_nhds_unique hf.continuous.continuousAt hz
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      simpa [hj0] using hz'
  | succ m ih =>
      have hlower := ih (h.trans (isLittleO_pow_pow m.lt_succ_self))
      intro j hj
      by_cases hj' : j ≤ m
      · exact hlower j hj'
      · have hjeq : j = m + 1 := by omega
        subst j
        have ht := taylor_isLittleO_univ (x₀ := 0) (n := m + 1) (hf.of_le le_top)
        have htp : (fun t => taylorWithinEval f (m + 1) univ 0 t) =o[𝓝 0] fun t : ℝ => t ^ (m + 1) :=
          (h.sub (by simpa only [sub_zero] using ht)).congr_left fun t => by abel
        let c : E := ((Nat.factorial (m + 1) : ℝ)⁻¹) • iteratedDeriv (m + 1) f 0
        have hc : (fun t : ℝ => t ^ (m + 1) • c) =o[𝓝 0] fun t : ℝ => t ^ (m + 1) :=
          htp.congr_left (taylorLeading hlower)
        have hcz : c = 0 := by
          have htend := hc.tendsto_inv_smul_nhds_zero.mono_left
            (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
          have hEq : (fun t : ℝ => (t ^ (m + 1))⁻¹ • (t ^ (m + 1) • c)) =ᶠ[𝓝[≠] (0 : ℝ)]
              fun _ => c := by
            filter_upwards [self_mem_nhdsWithin] with t ht
            have ht' : t ≠ 0 := ht
            rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ ht'), one_smul]
          exact tendsto_nhds_unique tendsto_const_nhds (htend.congr' hEq)
        exact (smul_eq_zero.mp hcz).resolve_left (inv_ne_zero (by positivity))

theorem result : type_of% @OMA.S_mo_225259.main := by
  intro E _ _ f g m r hf hg hmr hr
  let u := f - g
  have hu : ContDiff ℝ ⊤ u := hf.sub hg
  have hderiv (j : ℕ) : iteratedDeriv j u 0 = iteratedDeriv j f 0 - iteratedDeriv j g 0 :=
    iteratedDeriv_sub (hf.of_le le_top).contDiffAt (hg.of_le le_top).contDiffAt
  have hr0 : 0 ≤ r := (Nat.cast_nonneg m).trans hmr
  have hmn : (fun t : ℝ => |t| ^ r) =O[𝓝 0] fun t : ℝ => t ^ m := by
    have hbig : (fun t : ℝ => |t| ^ r) =O[𝓝 0] fun t : ℝ => |t| ^ (m : ℝ) := by
      rcases hmr.eq_or_lt with he | hlt
      · rw [he]
      · exact (absRpowLittleO (Nat.cast_nonneg m) hlt).isBigO
    simpa only [Real.rpow_natCast, ← Real.norm_eq_abs, ← norm_pow, isBigO_norm_right] using hbig
  constructor
  · intro h j hj
    exact sub_eq_zero.mp ((hderiv j).symm.trans (vanishOfNatLittleO u hu m (h.trans_isBigO hmn) j hj))
  · intro h
    have hlow (j : ℕ) (hj : j ≤ m) : iteratedDeriv j u 0 = 0 :=
      (hderiv j).trans (sub_eq_zero.mpr (h j hj))
    have ht := taylor_isLittleO_univ (x₀ := 0) (n := m + 1) (hu.of_le le_top)
    have hlead : (fun t => taylorWithinEval u (m + 1) univ 0 t) =O[𝓝 0]
        fun t : ℝ => t ^ (m + 1) := by
      apply (isBigO_refl (fun t : ℝ => t ^ (m + 1)) (𝓝 0)).smul (isBigO_const_one ℝ
        (((Nat.factorial (m + 1) : ℝ)⁻¹) • iteratedDeriv (m + 1) u 0) (𝓝 0))
        |>.congr
      · intro t
        exact (taylorLeading hlow t).symm
      · simp
    have huBig : u =O[𝓝 0] fun t : ℝ => t ^ (m + 1) :=
      ((by simpa only [sub_zero] using ht : (fun t => u t - taylorWithinEval u (m + 1) univ 0 t)
        =o[𝓝 0] fun t : ℝ => t ^ (m + 1)).isBigO.add hlead).congr_left fun t => sub_add_cancel _ _
    have hp : (fun t : ℝ => |t| ^ ((m + 1 : ℕ) : ℝ)) =o[𝓝 0] fun t => |t| ^ r :=
      absRpowLittleO hr0 (by exact_mod_cast hr)
    exact huBig.trans_isLittleO (by
      simpa only [Real.rpow_natCast, ← Real.norm_eq_abs, ← norm_pow, isLittleO_norm_left]
        using hp)

end OMA.FractionalContact

theorem OMA.solution : type_of% @OMA.S_mo_225259.main :=
  OMA.FractionalContact.result
