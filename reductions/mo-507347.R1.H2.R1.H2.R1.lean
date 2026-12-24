import OMAReductions.R_mo_507347_R1_H2_R1
import Mathlib

/-!
# A finite critical-value test for the unbounded Hermite continuation problem
For each fixed index, normalize the continued germ to Q(t)=F(t)/t. Its stationary
arguments are exactly the positive zeros of the analytic function D(t)=t F'(t)-F(t).
The tail estimate H1 forces this set to be finite. Since F(0)=1 and Q is positive
near infinity, any failure of positivity is detected on this finite set (H2).
H1 is the asymptotic Hermite-transform problem; H2 is the remaining finite sign
problem for each k, not an effective uniform bound in k or a proved sign assertion.
-/
namespace OMA.R_mo_507347_R1_H2_R1_H2_R1
open Set Filter Topology

/-- Positive eventual slope numerator for F/t, together with superlinear growth. -/
def H1 : Prop :=
  ∀ k:ℕ, 3≤k → ∀ F:ℝ→ℝ, AnalyticOnNhd ℝ F (Ici 0) →
    (∀ t:ℝ, 0≤t → Summable (fun n => OMA.S_mo_507347.term k n t) →
      F t=1+2*(k:ℝ)*∑' n, OMA.S_mo_507347.term k n t) →
    Tendsto (fun t:ℝ => F t/t) atTop atTop ∧
      ∀ᶠ t:ℝ in atTop, 0<t*deriv F t-F t

/-- Test only the finitely many positive critical arguments of the normalized germ. -/
def H2 : Prop :=
  ∀ k:ℕ, 3≤k → ∀ F:ℝ→ℝ, AnalyticOnNhd ℝ F (Ici 0) →
    (∀ t:ℝ, 0≤t → Summable (fun n => OMA.S_mo_507347.term k n t) →
      F t=1+2*(k:ℝ)*∑' n, OMA.S_mo_507347.term k n t) →
    ∀ S:Finset ℝ, (∀ t:ℝ, t∈S ↔ 0<t ∧ t*deriv F t=F t) → ∀ t∈S, 0≤F t

/-- A nonzero analytic flux has isolated zeros, and the tail excludes their escape
to infinity. This proves that H2 has an actual finite test set for each index. -/
lemma finite_critical {F:ℝ→ℝ} (ha:AnalyticOnNhd ℝ F (Ici 0))
    (he:∀ᶠ t:ℝ in atTop,0<t*deriv F t-F t) :
    {t:ℝ | 0<t ∧ t*deriv F t=F t}.Finite := by
  let D:=fun t:ℝ => t*deriv F t-F t
  have an:AnalyticOnNhd ℝ D (Ici 0) := fun t ht => (analyticAt_id.mul (ha t ht).deriv).sub (ha t ht)
  obtain ⟨B,hB⟩:=eventually_atTop.mp he
  let b:=max B 0
  have bp:0≤b:=le_max_right _ _
  have Bb:B≤b:=le_max_left _ _
  rcases an.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ici with h|h
  · exact False.elim ((hB b Bb).ne' (h bp))
  · have hc: {x:ℝ | D x≠0}∈codiscreteWithin (Icc 0 b) :=
      Filter.codiscreteWithin_mono (fun _ hx => hx.1) h
    apply (isCompact_Icc.finite_sdiff_of_mem_codiscreteWithin hc).subset
    rintro t ⟨ht,e⟩
    have zero:D t=0:=sub_eq_zero.mpr e
    refine ⟨⟨ht.le,?_⟩,?_⟩
    · by_contra! ng;exact (hB t (Bb.trans ng.le)).ne' zero
    · simpa using zero

/-- A negative value would force an interior negative minimum of F/t between two
positive values. Fermat's theorem locates it among the tested critical arguments. -/
lemma critical_sign {F:ℝ→ℝ} (ha:AnalyticOnNhd ℝ F (Ici 0)) (f0:0<F 0)
    (qtop:Tendsto (fun t:ℝ => F t/t) atTop atTop)
    (ok:∀ x:ℝ,0<x → x*deriv F x=F x → 0≤F x) : ∀ t:ℝ,0≤t → 0≤F t := by
  intro t ht
  by_contra! neg
  have tp:0<t:=lt_of_le_of_ne ht (by rintro rfl;linarith)
  have cn:= (ha 0 Set.self_mem_Ici).continuousAt
  have nb:∀ᶠ x:ℝ in 𝓝[>] 0,0<F x := (cn.eventually (lt_mem_nhds f0)).filter_mono nhdsWithin_le_nhds
  have nb':∀ᶠ x:ℝ in 𝓝[>] 0,x<t := (gt_mem_nhds tp).filter_mono nhdsWithin_le_nhds
  obtain ⟨a,ap,fa,at'⟩:∃ x:ℝ,0<x ∧ 0<F x ∧ x<t :=
    ((show ∀ᶠ x:ℝ in 𝓝[>] 0,0<x from self_mem_nhdsWithin).and (nb.and nb')).exists
  let Q:=fun x:ℝ => F x/x
  obtain ⟨b,tb,bp⟩:∃ b:ℝ,t<b ∧ 0<Q b :=
    ((eventually_gt_atTop t).and (qtop.eventually (eventually_gt_atTop (0:ℝ)))).exists
  have ab:=at'.trans tb
  have cq:ContinuousOn Q (Icc a b) := fun x hx =>
    ((ha x (ap.le.trans hx.1)).continuousAt.div continuousAt_id (ap.trans_le hx.1).ne').continuousWithinAt
  obtain ⟨x,hx,hmin⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr ab.le) cq
  have mt:Q x≤Q t:=hmin (show t∈Icc a b from ⟨at'.le,tb.le⟩)
  have qneg:Q x<0:=mt.trans_lt (div_neg_of_neg_of_pos neg tp)
  have pa:0<Q a:=div_pos fa ap
  have ax:a<x:=lt_of_le_of_ne hx.1 (by rintro rfl;linarith)
  have xb:x<b:=lt_of_le_of_ne hx.2 (by rintro rfl;linarith)
  have xp:=ap.trans ax
  have mx:IsLocalMin Q x:=hmin.isLocalMin (Icc_mem_nhds ax xb)
  have der:= ((ha x xp.le).differentiableAt.hasDerivAt.div (hasDerivAt_id x) xp.ne').deriv
  have dz:deriv Q x=0:=mx.deriv_eq_zero
  change deriv Q x=(deriv F x*x-F x*1)/x^2 at der
  have d0:deriv F x*x-F x*1=0:=(div_eq_zero_iff.mp (der.symm.trans dz)).resolve_right (pow_ne_zero 2 xp.ne')
  have fx:=ok x xp (by linarith [mul_comm x (deriv F x)])
  exact (not_lt_of_ge (div_nonneg fx xp.le)) qneg

theorem main : H1 → H2 → OMA.R_mo_507347_R1_H2_R1.H2 := by
  classical
  intro h1 h2 k hk F ha eq t ht _
  obtain ⟨qtop,dt⟩:=h1 k hk F ha eq
  have fi:=finite_critical ha dt
  have f0:F 0=1:=by
    have z(n:ℕ):OMA.S_mo_507347.term k n 0=0:=by simp [OMA.S_mo_507347.term]
    simpa [z] using eq 0 le_rfl (by simp [z])
  refine critical_sign ha (by linarith) qtop (fun x hx ex => ?_) t ?_
  · exact h2 k hk F ha eq fi.toFinset (fun y => fi.mem_toFinset) x (fi.mem_toFinset.mpr ⟨hx,ex⟩)
  · exact le_trans (by positivity) ht

end OMA.R_mo_507347_R1_H2_R1_H2_R1
