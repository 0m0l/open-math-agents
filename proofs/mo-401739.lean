import OMAStatements.S_mo_401739
import Mathlib
-- ID: mo-401739
-- UTC: 2026-12-23T22:27:34Z
-- SHA: 73d6da3da0f0ac6834f10eca0e69652d44dbb207
-- Model: GPT-6
open MeasureTheory Filter Set Topology OMA.S_mo_401739 OMA.S_mo_401739.Gas
open scoped ContDiff
set_option maxHeartbeats 5000000 in
theorem OMA.solution : type_of% @OMA.S_mo_401739.main := by
  intro n c a hc ha ρ v hr hv _ hg
  have hu (i : Fin (n+1)) : ContDiff ℝ 1 (U v i) := by
    cases i using Fin.cases with
    | zero => simpa [U] using (contDiff_const (c := (1:ℝ)) : ContDiff ℝ 1 (fun _ : Space n => (1:ℝ)))
    | succ i => simpa [U] using hv i
  have hgap : ContDiff ℝ 1 (gap c v) := by
    unfold gap
    fun_prop
  have hm (j : Fin (n+1)) : metric c j ≠ 0 := by
    unfold metric
    split <;> simp [hc.ne']
  have hf (j i : Fin (n+1)) : ContDiff ℝ 1 (flux c a ρ v j i) := by
    unfold flux
    split <;> fun_prop (disch := first | exact fun x => (hg x).ne' | exact hm j | positivity)
  let L := fun j (x : Space n) => ∑ i, D i (flux c a ρ v j i) x
  have hd (j i) : Continuous (D i (flux c a ρ v j i)) :=
    ((hf j i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hl (j) : Continuous (L j) := continuous_finsetSum _ fun i _ => hd j i
  have variation (j : Fin (n+1)) (φ : Space n → ℝ) (hp : ContDiff ℝ ∞ φ)
      (hs : HasCompactSupport φ) :
      HasDerivAt (action c a ρ v j φ) (metric c j * (-(∫ x, L j x * φ x))) 0 := by
    have dp (i) : Continuous (D i φ) :=
      (hp.continuous_fderiv (by simp)).clm_apply continuous_const
    have dz (i) (x) (hx : x ∉ tsupport φ) : D i φ x = 0 := by
      simp [D, fderiv_of_notMem_tsupport ℝ hx]
    have ds (i) : HasCompactSupport (D i φ) := by
      apply HasCompactSupport.of_support_subset_isCompact (show IsCompact (tsupport φ) from hs)
      exact fun x hx => by by_contra h; exact hx (dz i x h)
    have h1 (i) : Integrable (fun x => D i (flux c a ρ v j i) x * φ x) :=
      ((hd j i).mul hp.continuous).integrable_of_hasCompactSupport hs.mul_left
    have h2 (i) : Integrable (fun x => flux c a ρ v j i x * D i φ x) :=
      ((hf j i).continuous.mul (dp i)).integrable_of_hasCompactSupport (ds i).mul_left
    have ibp (i) : (∫ x, flux c a ρ v j i x * D i φ x) =
        -(∫ x, D i (flux c a ρ v j i) x * φ x) :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (h1 i) (h2 i)
        (((hf j i).continuous.mul hp.continuous).integrable_of_hasCompactSupport hs.mul_left)
        (fun x _ => (hf j i).differentiable one_ne_zero x)
        (fun x _ => hp.differentiable (by simp) x)
    have hi : (∫ x, ∑ i, flux c a ρ v j i x * D i φ x) = -(∫ x, L j x * φ x) := by
      simp only [L, Finset.sum_mul]
      rw [integral_finsetSum _ (fun i _ => h2 i), integral_finsetSum _ (fun i _ => h1 i)]
      simp_rw [ibp, Finset.sum_neg_distrib]
    rw [← hi, ← integral_const_mul]
    let w := fun x => ∑ i, U v i x * D i φ x
    have cw : Continuous w := continuous_finsetSum _ fun i _ => (hu i).continuous.mul (dp i)
    let m := metric c j
    let p := -(a^2/c^2)
    let q := (1 + a^2/c^2)/2
    let A := fun (t : ℝ) x => 1 + t * D j φ x
    let B := fun (t : ℝ) x => 1 + m * (2 * U v j x * (t*w x) + (t*w x)^2) / gap c v x
    let b := fun (t : ℝ) x => m * (2 * U v j x * w x + 2 * (t*w x) * w x) / gap c v x
    have cu := (hu j).continuous
    have cg := hgap.continuous
    have ca : Continuous (fun z : ℝ × Space n => A z.1 z.2) := by unfold A; fun_prop
    have cb : Continuous (fun z : ℝ × Space n => B z.1 z.2) := by
      unfold B
      fun_prop (disch := exact fun z => (hg _).ne')
    let S := {z : ℝ × Space n | 0 < A z.1 z.2} ∩ {z | 0 < B z.1 z.2}
    have so : IsOpen S := (isOpen_lt continuous_const ca).inter (isOpen_lt continuous_const cb)
    have ks : IsCompact (tsupport φ) := hs
    obtain ⟨u,v',ou,_,zu,kv,sub⟩ := generalized_tube_lemma
      (isCompact_singleton (x := (0:ℝ))) ks so (by
        rintro ⟨t,x⟩ ⟨ht,_⟩
        change t = 0 at ht
        simp [S,A,B,ht])
    obtain ⟨r,hr',hrsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
      (ou.mem_nhds (zu (mem_singleton (0:ℝ))))
    let I := Metric.closedBall (0:ℝ) r
    have pos (t) (ht : t ∈ I) (x) : 0 < A t x ∧ 0 < B t x := by
      by_cases hx : x ∈ tsupport φ
      · exact sub (show (t,x) ∈ u ×ˢ v' from ⟨hrsub ht,kv hx⟩)
      · simp [A,B,w,fun i => dz i x hx]
    let F := fun t x => ρ x * c^2 * (A t x ^ p * B t x ^ q - 1)
    let G := fun t x => ρ x * c^2 * ((D j φ x * p * A t x ^ (p-1)) * B t x ^ q +
      A t x ^ p * (b t x * q * B t x ^ (q-1)))
    have deriv (t) (ht : t ∈ I) (x) : HasDerivAt (fun s => F s x) (G t x) t := by
      have da : HasDerivAt (fun s => A s x) (D j φ x) t := by
        simpa [A] using (((hasDerivAt_id' t).mul_const (D j φ x)).const_add 1)
      have dw : HasDerivAt (fun s => s*w x) (w x) t := by
        simpa using (hasDerivAt_id' t).mul_const (w x)
      have db : HasDerivAt (fun s => B s x) (b t x) t := by
        simpa [B,b] using ((((dw.const_mul (2 * U v j x)).add (dw.pow 2)).const_mul m).div_const
          (gap c v x) |>.const_add 1)
      exact (((da.rpow_const (p := p) (.inl (pos t ht x).1.ne')).mul
        (db.rpow_const (p := q) (.inl (pos t ht x).2.ne'))).sub_const 1).const_mul _
    let K := I ×ˢ tsupport φ
    have ck : IsCompact K := (isCompact_closedBall _ _).prod ks
    have ac (e : ℝ) : ContinuousOn (fun z : ℝ × Space n => A z.1 z.2 ^ e) K :=
      ca.continuousOn.rpow_const fun z hz => .inl (pos _ hz.1 _).1.ne'
    have bc (e : ℝ) : ContinuousOn (fun z : ℝ × Space n => B z.1 z.2 ^ e) K :=
      cb.continuousOn.rpow_const fun z hz => .inl (pos _ hz.1 _).2.ne'
    have cr := hr.continuous
    have gc : ContinuousOn (fun z : ℝ × Space n => G z.1 z.2) K := by
      have cb' : Continuous (fun z : ℝ × Space n => b z.1 z.2) := by
        unfold b
        fun_prop (disch := exact fun z => (hg _).ne')
      exact ((cr.comp continuous_snd).continuousOn.mul continuousOn_const).mul
        ((((((dp j).comp continuous_snd).continuousOn.mul continuousOn_const).mul
          (ac (p-1))).mul (bc q)).add ((ac p).mul
            ((cb'.continuousOn.mul continuousOn_const).mul (bc (q-1)))))
    obtain ⟨C,hC⟩ := ck.exists_bound_of_continuousOn gc
    have gzero (x) : G 0 x = m * ∑ i, flux c a ρ v j i x * D i φ x := by
      have hh := (hg x).ne'
      have hn : m ≠ 0 := hm j
      simp only [G,A,B,b,zero_mul,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
        div_eq_mul_inv,Real.one_rpow]
      simp only [flux,sub_mul,Finset.sum_sub_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
        Finset.mem_univ,ite_true]
      have hsum : (∑ i, (ρ x * c^2 + a^2 * ρ x) / gap c v x * U v i x * U v j x * D i φ x) =
          (ρ x * c^2 + a^2 * ρ x) / gap c v x * U v j x * w x := by
        unfold w
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hsum]
      change _ = m * (_ - a^2 * ρ x / m * D j φ x)
      unfold p q
      field_simp
      <;> ring
    have cg0 : Continuous (G 0) := by
      simp_rw [show G 0 = _ from funext gzero]
      exact continuous_const.mul (continuous_finsetSum _ fun i _ =>
        (hf j i).continuous.mul (dp i))
    have fc (t) (ht : t ∈ I) : Continuous (F t) := by
      have at' : Continuous (A t) := ca.comp (continuous_const.prodMk continuous_id)
      have bt' : Continuous (B t) := cb.comp (continuous_const.prodMk continuous_id)
      exact (cr.mul continuous_const).mul (((at'.rpow_const (p := p)
        (fun x => .inl (pos t ht x).1.ne')).mul (bt'.rpow_const (p := q)
        (fun x => .inl (pos t ht x).2.ne'))).sub continuous_const)
    have nh : I ∈ 𝓝 (0:ℝ) := Metric.closedBall_mem_nhds _ hr'
    have iz : Integrable (F 0) := by
      simp [F,A,B]
    have bound : Integrable ((tsupport φ).indicator (fun _ => C)) (volume : Measure (Space n)) :=
      (integrable_indicator_iff ks.measurableSet).mpr (integrableOn_const ks.measure_lt_top.ne)
    have result := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := G) nh
      (by filter_upwards [nh] with t ht using (fc t ht).aestronglyMeasurable)
      iz cg0.aestronglyMeasurable (by
        refine ae_of_all _ fun x t ht => ?_
        by_cases hx : x ∈ tsupport φ
        · rw [indicator_of_mem hx]
          exact hC (t,x) ⟨ht,hx⟩
        · rw [indicator_of_notMem hx]
          simp [G,b,w,fun i => dz i x hx]) bound
      (ae_of_all _ fun x t ht => deriv t ht x)).2
    rw [funext gzero] at result
    exact result
  constructor
  · intro h j x
    have he : L j = fun _ => 0 := by
      apply ((hl j).ae_eq_iff_eq volume continuous_const).mp
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hl j).locallyIntegrable
      intro φ hp hs
      have e := (variation j φ hp hs).unique (h j φ hp hs)
      simpa only [smul_eq_mul, mul_comm, neg_eq_zero] using (mul_eq_zero.mp e).resolve_left (hm j)
    exact congrFun he x
  · intro h j φ hp hs
    have e : ∀ x, L j x = 0 := h j
    simpa [e] using variation j φ hp hs

