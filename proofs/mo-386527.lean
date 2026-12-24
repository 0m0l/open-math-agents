import OMAStatements.S_mo_386527

open OMA.S_mo_386527
open IntervalHeat MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace OMA.P_mo_386527

variable {a b α t β s : ℝ}

theorem op_inj (T : Heat a b α t) : Function.Injective T.op := by
  intro u v huv
  apply T.basis.repr.injective
  ext n
  simp only [T.basis.repr_apply_apply]
  have h := congrArg (fun w => ⟪T.basis n, w⟫_ℂ) huv
  simp only [T.diagonal] at h
  exact mul_left_cancel₀ (by exact_mod_cast (Real.exp_pos (t * T.ev n)).ne') h

theorem op_symm (T : Heat a b α t) (u v : H a b) :
    ⟪u, T.op v⟫_ℂ = ⟪T.op u, v⟫_ℂ := by
  rw [← T.basis.tsum_inner_mul_inner u (T.op v),
    ← T.basis.tsum_inner_mul_inner (T.op u) v]
  congr 1
  funext n
  rw [T.diagonal, ← inner_conj_symm (T.op u) (T.basis n), T.diagonal,
    map_mul, Complex.conj_ofReal, inner_conj_symm]
  ring

theorem op_nonneg (T : Heat a b α t) (u : H a b) : 0 ≤ (⟪u, T.op u⟫_ℂ).re := by
  have hs := Complex.reCLM.hasSum (T.basis.hasSum_inner_mul_inner u (T.op u))
  change 0 ≤ Complex.reCLM _
  rw [← hs.tsum_eq]
  apply tsum_nonneg
  intro n
  simp only [Function.comp_apply, Complex.reCLM_apply, T.diagonal]
  rw [← inner_conj_symm u (T.basis n), mul_left_comm,
    ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)

theorem jet_congr (hab : a < b) (T : Heat a b α t) (B : Heat a b β s)
    {u v : H a b} (h : T.op u = B.op v) (k : ℕ) :
    EqOn (fun x => T.J k x u) (fun x => B.J k x v) (Icc a b) := by
  induction k with
  | zero =>
    refine Measure.eqOn_Icc_of_ae_eq volume hab.ne ((T.repr u).trans ?_)
      (fun x hx => (T.diff 0 u x hx).continuousWithinAt)
      (fun x hx => (B.diff 0 v x hx).continuousWithinAt)
    rw [h]
    exact (B.repr v).symm
  | succ k ih =>
    intro x hx
    change T.J (k + 1) x u = B.J (k + 1) x v
    have hd := uniqueDiffOn_Icc hab x hx
    rw [← ((T.diff k u x hx).congr_of_mem (fun y hy => (ih hy).symm) hx).derivWithin hd,
      (B.diff k v x hx).derivWithin hd]

theorem fourth (hab : a < b) (T : Heat a b α t) (u : H a b) :
    T.J 4 a u = ((2 * α * Real.sin a : ℝ) : ℂ) * T.J 1 a u := by
  let L := T.J 4 a - ((2 * α * Real.sin a : ℝ) : ℂ) • T.J 1 a
  suffices h : L u = 0 by
    exact sub_eq_zero.mp h
  have hz (n : ℕ) : L (T.basis n) = 0 := by
    let w := T.basis n
    let p := fun x : ℝ => ((T.ev n - α * Real.cos x : ℝ) : ℂ)
    let q := fun x : ℝ => ((α * Real.sin x : ℝ) : ℂ)
    have dp (x : ℝ) : HasDerivAt p (q x) x := by
      convert ((hasDerivAt_const x (T.ev n)).sub ((Real.hasDerivAt_cos x).const_mul α)).ofReal_comp using 1 <;>
        simp [p, q]
    have dq (x : ℝ) : HasDerivAt q ((α * Real.cos x : ℝ) : ℂ) x :=
      ((Real.hasDerivAt_sin x).const_mul α).ofReal_comp
    have h3 (x : ℝ) (hx : x ∈ Icc a b) :
        T.J 3 x w = q x * T.J 0 x w + p x * T.J 1 x w := by
      have hd := (dp x).hasDerivWithinAt.mul (T.diff 0 w x hx)
      rw [← (T.diff 2 w x hx).derivWithin (uniqueDiffOn_Icc hab x hx),
        ← (hd.congr_of_mem (fun y hy => T.ode n y hy) hx).derivWithin (uniqueDiffOn_Icc hab x hx)]
    have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hd := ((dq a).hasDerivWithinAt.mul (T.diff 0 w a ha)).add
      ((dp a).hasDerivWithinAt.mul (T.diff 1 w a ha))
    have h4 := (hd.congr_of_mem h3 ha).derivWithin (uniqueDiffOn_Icc hab a ha)
    rw [(T.diff 3 w a ha).derivWithin (uniqueDiffOn_Icc hab a ha)] at h4
    have h0 : T.J 0 a w = 0 := T.left n
    have h2 : T.J 2 a w = 0 := by rw [T.ode n a ha, T.left, mul_zero]
    change T.J 4 a w - _ * T.J 1 a w = 0
    rw [h4, h0, h2]
    push_cast
    simp [q]
    ring
  have hu := L.hasSum (T.basis.hasSum_repr u)
  simpa [hz] using hu.tsum_eq.symm

theorem first_ne_zero (hab : a < b) (T : Heat a b α t) :
    T.J 1 a (T.basis 0) ≠ 0 := by
  intro h
  let w := T.basis 0
  let f := fun x => (T.J 0 x w, T.J 1 x w)
  have hd (x : ℝ) (hx : x ∈ Icc a b) :=
    (T.diff 0 w x hx).prodMk (T.diff 1 w x hx)
  have hz : ∀ x ∈ Icc a b, f x = 0 := by
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := fun x => (T.J 1 x w, T.J 2 x w)) (K := 1 + |T.ev 0| + |α|)
      (fun x hx => (hd x hx).continuousWithinAt)
      (fun x hx => (hd x ⟨hx.1, hx.2.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx))
      (by simp [f, w, T.left, h]) ?_
    intro x hx
    have hK : 1 ≤ 1 + |T.ev 0| + |α| := by linarith [abs_nonneg (T.ev 0), abs_nonneg α]
    rcases norm_prod_le_iff.mp (le_refl ‖f x‖) with ⟨h₀, h₁⟩
    apply norm_prod_le_iff.mpr
    refine ⟨h₁.trans (le_mul_of_one_le_left (norm_nonneg _) hK), ?_⟩
    have hp : |T.ev 0 - α * Real.cos x| ≤ 1 + |T.ev 0| + |α| := by
      have hm : |α| * |Real.cos x| ≤ |α| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
      have hh := abs_sub_le (T.ev 0) 0 (α * Real.cos x)
      rw [sub_zero, zero_sub, abs_neg, abs_mul] at hh
      linarith
    rw [show T.J 2 x w = _ from T.ode 0 x ⟨hx.1, hx.2.le⟩,
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hp h₀ (norm_nonneg _) (zero_le_one.trans hK)
  have he : T.op w = 0 := Lp.eq_zero_iff_ae_eq_zero.mpr <|
    (T.repr w).symm.trans (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      exact congrArg Prod.fst (hz x hx))
  have hw := op_inj T (he.trans (map_zero T.op).symm)
  exact (T.basis.orthonormal.ne_zero 0) hw

theorem no_cayley (hab : a < b) (hc : α * Real.sin a ≠ 0)
    (Q : H a b →L[ℂ] H a b) : ¬ IsCayley a b α Q := by
  rintro ⟨T, B, hsolve⟩
  let L := T.J 1 a
  obtain ⟨u, v, huv, he, _⟩ := hsolve (L.adjoint 1)
  have h4 := jet_congr hab T B huv 4 (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  change T.J 4 a u = B.J 4 a v at h4
  rw [fourth hab T, fourth hab B] at h4
  have hm : ((2 * α * Real.sin a : ℝ) : ℂ) * L u = 0 := by
    simpa only [mul_zero, zero_mul, Complex.ofReal_zero, L] using h4
  have hn : ((2 * α * Real.sin a : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show 2 * α * Real.sin a ≠ 0 by
      rw [mul_assoc]
      exact mul_ne_zero (by norm_num) hc)
  have hL : L u = 0 := (mul_eq_zero.mp hm).resolve_left hn
  have hi : ⟪L.adjoint 1, u⟫_ℂ = 0 := by rw [ContinuousLinearMap.adjoint_inner_left, hL, inner_zero_right]
  rw [he, inner_add_left, ← op_symm, huv] at hi
  have hu : u = 0 := by
    apply (re_inner_self_nonpos (𝕜 := ℂ)).mp
    change (⟪u, u⟫_ℂ).re ≤ 0
    have hh := congrArg Complex.re hi
    simp only [Complex.add_re, Complex.zero_re] at hh
    linarith [op_nonneg B v]
  have hv : v = 0 := op_inj B (by simpa [hu] using huv.symm)
  have hh : L.adjoint 1 = 0 := by simpa [hu, hv] using he
  have hw := L.adjoint_inner_left (T.basis 0) 1
  rw [hh, inner_zero_left, RCLike.inner_apply] at hw
  exact first_ne_zero hab T (by simpa [L] using hw.symm)

end OMA.P_mo_386527

theorem OMA.solution : type_of% @OMA.S_mo_386527.main := by
  have no (Q : ℝ → H (Real.pi / 2) (Real.pi / 2 + 1) →L[ℂ] H (Real.pi / 2) (Real.pi / 2 + 1))
      (h : ∀ᶠ α in 𝓝[>] (0 : ℝ), IsCayley _ _ α (Q α)) : False := by
    have hp : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
    obtain ⟨α, hα, hQ⟩ := (hp.and h).exists
    exact OMA.P_mo_386527.no_cayley (by linarith) (by simpa using (ne_of_gt hα)) _ hQ
  exact ⟨fun h => let ⟨Q, hQ, _⟩ := h _ _ (by linarith); no Q hQ,
    fun h => let ⟨Q, hQ, _⟩ := h _ _ (by linarith); no Q hQ⟩
