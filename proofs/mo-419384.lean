import OMAStatements.S_mo_419384
import Mathlib

/-!
# A uniform explicit remainder for the zeta Dirichlet series

Source: H. A. Helfgott, https://mathoverflow.net/questions/419384.
Registered statement by @whyqqe. The use of a Hermite / Abel–Plana tail
was suggested on the problem board by @samuelmichelich.

We derive that tail from the first cotangent partial fraction expansion
and the Gamma integral. For an integer cutoff N just above x, the positive
majorant has an integral at most 9/2, uniformly up to |Im s| = 6N and
0 ≤ Re s ≤ 6N. The half endpoint and the change of cutoff cost 3/2 more.
For Re s > 6N an ordinary absolutely convergent tail suffices.
-/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

private def L (k : ℕ) : ℝ := 2*Real.pi*(k+1)

private theorem partialFrac {u : ℝ} (hu : 0<u) :
    HasSum (fun k : ℕ => 2*u/(u^2+L k^2))
      (1/(1-Real.exp (-u))-1/2-1/u) := by
  let v := u/(2*Real.pi)
  let z : ℂ := (v:ℂ)*Complex.I
  have hv : 0<v := div_pos hu (by positivity)
  have hz : z ∈ Complex.integerComplement := by
    rintro ⟨j,hj⟩
    have := congrArg Complex.im hj
    simp [z] at this
    linarith
  have hsum : HasSum (cotTerm z) (Real.pi*Complex.cot (Real.pi*z)-1/z) := by
    rw [cot_series_rep' hz];exact (summable_cotTerm hz).hasSum
  let A : ℂ := Complex.I/(2*(Real.pi:ℂ))
  have eqterm (k : ℕ) : A * cotTerm z k = ((2*u/(u^2+L k^2):ℝ):ℂ) := by
    rw [cotTerm_identity hz]
    have hz2 : z*z = -(v:ℂ)^2 := by dsimp [z];linear_combination (v:ℂ)^2*Complex.I_sq
    have hx : (z + (k+1))*(z-(k+1)) = -((v^2+((k:ℝ)+1)^2:ℝ):ℂ) := by
      push_cast;linear_combination hz2
    rw [hx]
    have hd : (0:ℝ)<v^2+((k:ℝ)+1)^2 := by positivity
    have hd' : (0:ℝ)<u^2+L k^2 := by positivity
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    dsimp [A,z,v,L] at *
    push_cast
    field_simp [hπ]
    ring_nf; simp [Complex.I_sq]
  have eqval : A * (Real.pi*Complex.cot (Real.pi*z)-1/z) = ((1/(1-Real.exp (-u))-1/2-1/u:ℝ):ℂ) := by
    have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hu' : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hE : 1-Real.exp (-u) ≠ 0 := sub_ne_zero.mpr (ne_of_gt (Real.exp_lt_one_iff.mpr (by linarith)))
    have E : 2*(Real.pi:ℂ)*Complex.I*z = -(u:ℂ) := by
      dsimp [z,v]; push_cast;field_simp;ring_nf; simp [Complex.I_sq]
    rw [Complex.cot_pi_eq_exp_ratio,E]
    rw [←Complex.ofReal_neg,←Complex.ofReal_exp]
    have hEC : 1-Complex.exp (-(u:ℂ)) ≠ 0 := by rw [← Complex.ofReal_neg,← Complex.ofReal_exp]; exact_mod_cast hE
    dsimp [A,z,v];push_cast
    field_simp [hπ,hu',hEC,Complex.I_ne_zero, show (1-(Real.exp (-u):ℂ)) ≠ 0 by exact_mod_cast hE]
    ring_nf
  have H := hsum.mul_left A
  simpa only [eqterm,eqval,Complex.hasSum_ofReal] using H
/- Integrate the majorant one Fourier frequency at a time: separate the near-resonant first frequency. -/
private theorem Lbig (k : ℕ) : 6*((k:ℝ)+1) < L k := by
  dsimp [L]; gcongr; linarith [Real.pi_gt_three]

private theorem telesc :
    HasSum (fun k : ℕ => 1/(((k:ℝ)+1)*(k+2))) 1 := by
  have H (N : ℕ) : ∑ k ∈ Finset.range N, 1/(((k:ℝ)+1)*(k+2)) = 1 - 1/((N:ℝ)+1) := by
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ,ih];push_cast;field_simp;ring
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).2
  simp_rw [H]
  simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))

private def M (k : ℕ) := (1/(L k - 6) - 1/(L k+6)) + 12/(L k)^2

private theorem Mbounds : Summable M ∧ (∑' k, M k) ≤ 9/2 := by
  let g := fun k : ℕ => 2/3*(1/(((k:ℝ)+1)*(k+2)))
  have hg : HasSum g (2/3) := by simpa [g] using telesc.mul_left (2/3:ℝ)
  have tail (k : ℕ) : M (k+1) ≤ g k := by
    let j := (k:ℝ)+2
    have hj : 2≤j := by dsimp [j];linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hL : 6*j < L (k+1) := by have h := Lbig (k+1);push_cast at h;dsimp [j];linarith
    have hLg : 0 < L (k+1)-6 := by linarith
    have hp : 36*j*(j-1) ≤ (L (k+1)-6)*(L (k+1)+6) := by
      nlinarith [sq_nonneg (L (k+1)-6*j),mul_nonneg (by linarith : 0 ≤ L (k+1)-6*j) (by linarith : 0 ≤ 12*j)]
    have hp' : 36*j*(j-1) ≤ L (k+1)^2 := by nlinarith
    have hpos : 0 < j*(j-1) := mul_pos (by linarith) (by linarith)
    have q : ∀ a : ℝ, 36*j*(j-1) ≤ a → 12/a ≤ (1/3)/(j*(j-1)) := by
      intro a ha
      rw [div_le_div_iff₀ (by nlinarith) hpos];nlinarith
    have hdiff : 1/(L (k+1)-6)-1/(L (k+1)+6) = 12/((L (k+1)-6)*(L (k+1)+6)) := by
      field_simp [hLg.ne',show L (k+1)+6 ≠ 0 by linarith];ring
    dsimp [M,g];rw [hdiff]
    calc
      _ ≤ (1/3)/(j*(j-1)) + (1/3)/(j*(j-1)) := add_le_add (q _ hp) (q _ hp')
      _ = _ := by dsimp [j];ring_nf
  have hnon (k : ℕ) : 0 ≤ M k := by
    have h := Lbig k
    have h' : 0 < L k-6 := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    apply add_nonneg _ (by positivity)
    apply sub_nonneg.mpr (one_div_le_one_div_of_le h' (by linarith))
  have hs : Summable M := (summable_nat_add_iff 1).1 <| hg.summable.of_nonneg_of_le (fun k => hnon _) tail
  refine ⟨hs, ?_⟩
  have head : M 0 ≤ 23/6 := by
    have hπ := Real.pi_gt_d2
    have hπ2 := mul_self_lt_mul_self (by norm_num : (0:ℝ) ≤ 3.14) hπ
    have hp : (0:ℝ)<2*Real.pi-6 := by linarith
    have d : 1/(2*Real.pi-6)-1/(2*Real.pi+6) = 12/((2*Real.pi-6)*(2*Real.pi+6)) := by
      field_simp [hp.ne',show 2*Real.pi+6 ≠ 0 by positivity]; ring
    simp only [M,L,Nat.cast_zero,zero_add,mul_one,d]
    have a : 12/((2*Real.pi-6)*(2*Real.pi+6)) ≤ 7/2 := by
      apply (div_le_iff₀ (by positivity)).2; nlinarith
    have b : 12/(2*Real.pi)^2 ≤ 1/3 := by apply (div_le_iff₀ (by positivity)).2;nlinarith
    linarith
  have ht := ((summable_nat_add_iff 1).2 hs).tsum_le_tsum tail hg.summable
  rw [hg.tsum_eq] at ht
  rw [← hs.sum_add_tsum_nat_add 1];simp only [Finset.sum_range_one];linarith
private theorem lapSin (a u : ℝ) (ha : 0<a) :
    (∫ y in Ioi (0:ℝ), Real.exp (-a*y) * Real.sin (u*y)) = u/(u^2+a^2) := by
  let z : ℂ := -(a:ℂ) + (u:ℂ)*Complex.I
  have hz : z.re < 0 := by simpa [z] using ha
  have hh (y : ℝ) : (Complex.exp (z*(y:ℂ))).im = Real.exp (-a*y)*Real.sin (u*y) := by
    simp [Complex.exp_im,Complex.mul_re,Complex.mul_im,z]
  simp_rw [← hh]
  change (∫ y in Ioi (0:ℝ), RCLike.im (Complex.exp (z*(y:ℂ)))) = _
  rw [integral_im (integrableOn_exp_mul_complex_Ioi hz _),integral_exp_mul_complex_Ioi hz]
  change (-Complex.exp (z*0) / z).im = _
  simp [z,Complex.div_im,Complex.normSq_apply];ring_nf

private theorem linI {a : ℝ} (ha : 0<a) :
    IntegrableOn (fun y : ℝ => y*Real.exp (-a*y)) (Ioi 0) ∧
    ∫ y in Ioi (0:ℝ), y*Real.exp (-a*y) = 1/a^2 := by
  constructor
  · simpa [neg_mul] using (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (by norm_num) one_pos ha)
  · have H := Real.integral_rpow_mul_exp_neg_mul_Ioi (a:=2) (by norm_num) ha
    norm_num [Real.Gamma_two,neg_mul] at H
    simpa [Real.rpow_two,one_div,mul_comm,neg_mul] using H

private theorem Wseries {y : ℝ} (hy : 0<y) :
    HasSum (fun k : ℕ => Real.exp (-L k*y)) (1/(Real.exp (2*Real.pi*y)-1)) := by
  let a := 2*Real.pi*y
  have ha : 0<a := by dsimp [a];positivity
  have he : |Real.exp (-a)|<1 := by rw [abs_of_pos (Real.exp_pos _)];exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha)
  have H := (hasSum_geometric_of_norm_lt_one (ξ:=Real.exp (-a)) (by simpa only [Real.norm_eq_abs] using he)).mul_left (Real.exp (-a))
  have hk (k : ℕ) : Real.exp (-a)*(Real.exp (-a))^k = Real.exp (-L k*y) := by
    rw [←Real.exp_nat_mul,←Real.exp_add];congr 1; dsimp [L,a];ring
  have hE : Real.exp a -1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ha).ne'
  have ht : Real.exp (-a) * (1-Real.exp (-a))⁻¹ = 1/(Real.exp a-1) := by
    rw [Real.exp_neg];field_simp [Real.exp_ne_zero,hE]
  simpa only [hk,ht] using H
private def W (y : ℝ) := 1/(Real.exp (2*Real.pi*y)-1)
private def B (y : ℝ) := Real.exp (6*y)-Real.exp (-6*y)+12*y
private theorem Wpos {y : ℝ} (hy : 0<y) : 0<W y := by
  dsimp [W]; exact one_div_pos.mpr (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity)))
private theorem expDiff_pos {y : ℝ} (hy : 0<y) : 0<Real.exp (6*y)-Real.exp (-6*y) := by
  rw [sub_pos,Real.exp_lt_exp];linarith
private theorem Bpos {y : ℝ} (hy : 0<y) : 0<B y := by dsimp [B];linarith [expDiff_pos hy]

private theorem Budget :
    IntegrableOn (fun y => B y*W y) (Ioi (0:ℝ)) ∧ ∫ y in Ioi (0:ℝ), B y*W y ≤ 9/2 := by
  let F := fun (k : ℕ) (y : ℝ) => Real.exp (-(L k-6)*y) - Real.exp (-(L k+6)*y) + 12*(y*Real.exp (-L k*y))
  have hs (k : ℕ) : 6<L k := by have := Lbig k;nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hI (k : ℕ) : IntegrableOn (F k) (Ioi 0) := by
    exact ((integrableOn_exp_mul_Ioi (by linarith [hs k]) _).sub (integrableOn_exp_mul_Ioi (by linarith [hs k]) _)).add ((linI (by linarith [hs k])).1.const_mul 12)
  have he (k : ℕ) : ∫ y in Ioi (0:ℝ), F k y = M k := by
    dsimp [F,M]
    have h₁ := integrableOn_exp_mul_Ioi (a := -(L k-6)) (by linarith [hs k]) (0:ℝ)
    have h₂ := integrableOn_exp_mul_Ioi (a := -(L k+6)) (by linarith [hs k]) (0:ℝ)
    have h₃ := (linI (a:=L k) (by linarith [hs k])).1
    have h₁₂ : IntegrableOn (fun y : ℝ => Real.exp (-(L k-6)*y) - Real.exp (-(L k+6)*y)) (Ioi 0) := h₁.sub h₂
    rw [integral_add h₁₂ (h₃.const_mul 12),integral_sub h₁ h₂,integral_const_mul,
      (linI (a:=L k) (by linarith [hs k])).2,
      integral_exp_mul_Ioi (a:= -(L k-6)) (by linarith [hs k]),integral_exp_mul_Ioi (a:= -(L k+6)) (by linarith [hs k])]
    simp only [mul_zero,Real.exp_zero,neg_div_neg_eq];ring
  have eq (k : ℕ) (y : ℝ) : F k y = B y*Real.exp (-L k*y) := by
    dsimp [F,B]; rw [add_mul,sub_mul,←Real.exp_add,←Real.exp_add]
    rw [show -(L k-6)*y=6*y+ -L k*y by ring,show -(L k+6)*y= -6*y+ -L k*y by ring];ring
  have hf (k : ℕ) : ∫ y in Ioi (0:ℝ), ‖F k y‖ = M k := by
    rw [← he];apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy;change ‖F k y‖=F k y;rw [Real.norm_of_nonneg];rw [eq];exact mul_nonneg (Bpos hy).le (Real.exp_pos _).le
  have H := hasSum_integral_of_summable_integral_norm hI (by simpa only [hf] using Mbounds.1)
  have ht : (∫ y in Ioi (0:ℝ), B y*W y) = ∑' k, M k := by
    simp_rw [he] at H;rw [H.tsum_eq]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro y hy
    simp_rw [eq]
    exact ((Wseries hy).mul_left (B y)).tsum_eq.symm
  have hM (k : ℕ) : 0<M k := by
    have hh := hs k;dsimp [M]
    have := one_div_le_one_div_of_le (by linarith : 0<L k-6) (by linarith : L k-6 ≤ L k+6)
    positivity
  refine ⟨?_,ht ▸ Mbounds.2⟩
  by_contra h
  rw [integral_undef h] at ht
  exact (Mbounds.1.tsum_pos (fun _ => (hM _).le) 0 (hM 0)).ne' ht.symm

private theorem wlin : IntegrableOn (fun y : ℝ => y*W y) (Ioi 0) := by
  apply Budget.1.mono' (by dsimp [W];fun_prop)
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (show 0<y from hy)) (Wpos hy).le)];apply mul_le_mul_of_nonneg_right _ (Wpos hy).le
  dsimp [B];linarith [expDiff_pos hy, show 0<y from hy]
/- Complex-rate Laplace transform and normalized conjugate-power cancellation. -/

private theorem positive_axis_ext {P Q : ℂ → ℂ}
    (hP : DifferentiableOn ℂ P {w | 0 < w.re}) (hQ : DifferentiableOn ℂ Q {w | 0 < w.re})
    (hR : ∀ a : ℝ, 0 < a → P a = Q a) {z : ℂ} (hz : 0 < z.re) : P z = Q z := by
  have ho : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hcl : (1:ℂ) ∈ closure ({w | P w = Q w} \ {(1:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a := 1+ε/2
    have ha : 1 < a := by dsimp [a]; linarith
    refine ⟨(a:ℂ),⟨hR a (by linarith),?_⟩,?_⟩
    · intro hc
      have he : (a:ℂ) = 1 := hc
      have he' : a = 1 := by exact_mod_cast he
      linarith
    · rw [show (1:ℂ) = ((1:ℝ):ℂ) by norm_num,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : 1-a<0)]
      dsimp [a]; linarith
  exact (hP.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure (hQ.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (by change 0 < (1:ℂ).re; norm_num) hcl hz

private theorem lapGamma {b : ℝ} (hb : 0<b) {z : ℂ} (hz : 0<z.re) :
    (∫ r in Ioi (0:ℝ), ((r^(b-1):ℝ):ℂ)*Complex.exp (-z*(r:ℂ))) =
      z^(-(b:ℂ))*(Real.Gamma b:ℂ) := by
  let F := fun (w : ℂ) (r : ℝ) => ((r^(b-1):ℝ):ℂ)*Complex.exp (-w*(r:ℂ))
  let D := fun (w : ℂ) (r : ℝ) => F w r*(-(r:ℂ))
  have hn (w : ℂ) {r : ℝ} (hr : 0<r) : ‖F w r‖ = r^(b-1)*Real.exp (-w.re*r) := by
    simp [F,Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hr.le _)]
  have maj {c a : ℝ} (hc : -1<c) (ha : 0<a) :
      IntegrableOn (fun r : ℝ => r^c*Real.exp (-a*r)) (Ioi 0) := by
    simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) hc one_pos ha
  have hm (w : ℂ) : AEStronglyMeasurable (F w) (volume.restrict (Ioi 0)) := by dsimp [F]; fun_prop
  apply positive_axis_ext (P:=fun w => ∫ r in Ioi (0:ℝ), F w r) (Q:=fun w => w^(-(b:ℂ))*(Real.Gamma b:ℂ)) _ _ _ hz
  · intro w hw
    change 0<w.re at hw
    let U := {u : ℂ | w.re/2 < u.re}
    have hU : U ∈ 𝓝 w := (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by change w.re/2<w.re;linarith)
    have hI : IntegrableOn (F w) (Ioi 0) := by
      apply (integrable_norm_iff (hm w)).mp
      apply (maj (c:=b-1) (by linarith) hw).congr
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr;exact (hn w hr).symm
    have hbd : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0), ∀ v ∈ U, ‖D v r‖ ≤ r^b*Real.exp (-(w.re/2)*r) := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr v hv
      have hr' : 0<r := hr
      have hb' : r^(b-1)*r=r^b := by rw [←Real.rpow_add_one hr'.ne',sub_add_cancel]
      rw [show ‖D v r‖ = ‖F v r‖*r by simp [D,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr'], hn v hr',mul_right_comm,hb']
      gcongr; exact le_of_lt hv
    have hd (r : ℝ) (v : ℂ) : HasDerivAt (fun v => F v r) (D v r) v := by
      simpa [F,D,mul_assoc] using ((hasDerivAt_id v).neg.mul_const (r:ℂ)).cexp.const_mul ((r^(b-1):ℝ):ℂ)
    have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU (Eventually.of_forall hm) hI
      (show AEStronglyMeasurable (D w) (volume.restrict (Ioi 0)) by dsimp [D,F]; fun_prop) hbd
      (maj (by linarith : -1<b) (half_pos hw)) (ae_of_all _ fun r v _ => hd r v)
    exact H.2.differentiableAt.differentiableWithinAt
  · intro w hw;exact ((differentiableAt_id.cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).mul_const _).differentiableWithinAt
  · intro a ha
    have H := Real.integral_rpow_mul_exp_neg_mul_Ioi hb ha
    rw [one_div,Real.inv_rpow ha.le,←Real.rpow_neg ha.le] at H
    rw [←Complex.ofReal_neg,←Complex.ofReal_cpow ha.le,←Complex.ofReal_mul,←H,←integral_complex_ofReal]
    congr 1;ext r;simp [F,Complex.ofReal_exp]
private theorem expSplit {a : ℝ} (ha : 0≤a) (b : ℝ) :
    ‖Complex.exp ((a:ℂ)+Complex.I*(b:ℂ))-Complex.exp (-((a:ℂ)+Complex.I*(b:ℂ)))‖ ≤
      Real.exp a - Real.exp (-a) + 2*|b| := by
  let U := Complex.exp (Complex.I*(b:ℂ))
  let V := Complex.exp (Complex.I*(-b:ℝ))
  have hU : ‖U‖=1 := by simp [U,Complex.norm_exp,Complex.mul_re]
  have hV : ‖U-V‖ ≤ 2*|b| := by
    calc
      _ = ‖(U-1)-(V-1)‖ := by congr 1;ring
      _ ≤ ‖U-1‖+‖V-1‖ := norm_sub_le _ _
      _ ≤ |b|+|-b| := add_le_add (Real.norm_exp_I_mul_ofReal_sub_one_le) Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = _ := by rw [abs_neg];ring
  have E : Complex.exp ((a:ℂ)+Complex.I*(b:ℂ))-Complex.exp (-((a:ℂ)+Complex.I*(b:ℂ))) =
      ((Real.exp a-Real.exp (-a):ℝ):ℂ)*U + (Real.exp (-a):ℂ)*(U-V) := by
    dsimp [U,V];rw [show -((a:ℂ)+Complex.I*(b:ℂ))= (-a:ℝ)+Complex.I*(-b:ℝ) by push_cast;ring]
    rw [Complex.exp_add,Complex.exp_add];push_cast;ring
  have hab : 0≤Real.exp a-Real.exp (-a) := sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
  rw [E]
  calc
    _ ≤ _ := norm_add_le _ _
    _ = (Real.exp a-Real.exp (-a)) + Real.exp (-a)*‖U-V‖ := by simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hab,abs_of_pos (Real.exp_pos _),hU,mul_one]
    _ ≤ _ := by have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha);nlinarith [mul_nonneg (sub_nonneg.mpr this) (norm_nonneg (U-V))]

private theorem expSplit' (w : ℂ) : ‖Complex.exp w-Complex.exp (-w)‖ ≤
    Real.exp |w.re|-Real.exp (-|w.re|)+2*|w.im| := by
  have xpos (u : ℂ) (hu : 0≤u.re) : ‖Complex.exp u-Complex.exp (-u)‖ ≤ Real.exp u.re-Real.exp (-u.re)+2*|u.im| := by
    have H := expSplit hu u.im
    rw [mul_comm Complex.I,Complex.re_add_im] at H;exact H
  rcases le_total 0 w.re with h | h
  · simpa only [abs_of_nonneg h] using xpos w h
  · have H := xpos (-w) (by simpa);rw [neg_neg,norm_sub_rev] at H
    simpa [abs_of_nonpos h] using H

private def Z (N y : ℝ) : ℂ := (N:ℂ)+Complex.I*(y:ℂ)

private theorem sharp {N : ℝ} (hN : 0<N) {s : ℂ} (hσ : 0 ≤ s.re) (hσ' : s.re ≤ 6*N)
    (ht : |s.im| ≤ 6*N) {y : ℝ} (hy : 0<y) :
    ‖Z N y ^ (-s) - Z N (-y)^(-s)‖ ≤ N^(-s.re)*B y := by
  let z := Z N y
  let θ := z.arg
  have hr : z.re=N := by simp [z,Z]
  have hi : z.im=y := by simp [z,Z]
  have hn : N≤‖z‖ := hr ▸ Complex.re_le_norm z
  have hz : z≠0 := by intro h; rw [h] at hr;simp at hr;linarith
  have hc : Z N (-y) = starRingEnd ℂ z := by apply Complex.ext <;> simp [Z,z]
  have hp : θ < Real.pi/2 := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hr ▸ hN))
  have h0 : 0≤θ := Complex.arg_nonneg_iff.mpr (hi ▸ hy.le)
  have harg : θ ≤ y/N := by simpa [θ,Complex.tan_arg,hr,hi] using Real.le_tan h0 hp
  let l : ℂ := (Real.log ‖z‖:ℂ)
  let w : ℂ := -(θ:ℂ)*Complex.I*s
  have eq : Z N y^(-s)-Z N (-y)^(-s) = Complex.exp (l*(-s))*(Complex.exp w-Complex.exp (-w)) := by
    change z^(-s)-Z N (-y)^(-s)=_
    rw [hc,Complex.cpow_def_of_ne_zero hz,Complex.cpow_def_of_ne_zero ((map_ne_zero _).mpr hz),Complex.log_conj _ (by change θ≠Real.pi;linarith [Real.pi_pos])]
    simp only [Complex.log,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
    dsimp [l,w,θ]
    rw [show (((Real.log ‖z‖:ℂ)+(z.arg:ℂ)*Complex.I)* -s) = (Real.log ‖z‖:ℂ)* -s+(-(z.arg:ℂ)*Complex.I*s) by ring,
        show (((Real.log ‖z‖:ℂ)+(z.arg:ℂ)* -Complex.I)* -s) = (Real.log ‖z‖:ℂ)* -s+ -(-(z.arg:ℂ)*Complex.I*s) by ring,
        Complex.exp_add,Complex.exp_add];ring
  have hnorm : ‖Complex.exp (l*(-s))‖ = ‖z‖ ^ (-s.re) := by
    rw [Complex.norm_exp, Real.rpow_def_of_pos (hN.trans_le hn)];simp [l,Complex.mul_re]
  have ha : |w.re| ≤ 6*y := by
    have H := mul_le_mul ht harg h0 (by positivity : 0≤6*N)
    have h : |w.re| = |s.im| * θ := by simp [w,Complex.mul_re,Complex.mul_im,abs_mul,abs_of_nonneg h0,mul_comm]
    rw [h];calc
      _ ≤ 6*N*(y/N) := H
      _ = _ := by field_simp
  have hb : |w.im| ≤ 6*y := by
    have H := mul_le_mul hσ' harg h0 (by positivity : 0≤6*N)
    have h : |w.im| = s.re*θ := by simp [w,Complex.mul_re,Complex.mul_im,abs_mul,abs_of_nonneg h0,abs_of_nonneg hσ,mul_comm]
    rw [h];calc
      _ ≤ 6*N*(y/N) := H
      _ = _ := by field_simp
  rw [eq,norm_mul,hnorm]
  apply mul_le_mul (Real.rpow_le_rpow_of_nonpos hN hn (neg_nonpos.mpr hσ)) _ (norm_nonneg _) (Real.rpow_nonneg hN.le _)
  apply (expSplit' w).trans;dsimp [B]
  have hminus : Real.exp (-6*y) ≤ Real.exp (-|w.re|) := Real.exp_le_exp.mpr (by linarith)
  linarith [Real.exp_le_exp.mpr ha]
private theorem wSine {u : ℝ} (hu : 0<u) :
    (∫ y in Ioi (0:ℝ), (2*Real.sin (u*y))*W y) = 1/(1-Real.exp (-u))-1/2-1/u := by
  let G := fun (k : ℕ) (y : ℝ) => (2*Real.sin (u*y))*Real.exp (-L k*y)
  let D := fun (k : ℕ) (y : ℝ) => (2*u*y)*Real.exp (-L k*y)
  have he (k : ℕ) : (∫ y in Ioi (0:ℝ), G k y) = 2*u/(u^2+L k^2) := by
    have H := lapSin (L k) u (by dsimp [L]; positivity)
    dsimp [G];simp_rw [show ∀ y, 2*Real.sin (u*y)*Real.exp (-L k*y) = 2*(Real.exp (-L k*y)*Real.sin (u*y)) by intro;ring]
    rw [integral_const_mul,H];ring
  have hd {y : ℝ} (hy : 0<y) : HasSum (fun k => D k y) (2*u*y*W y) := (Wseries hy).mul_left _
  have bound : IntegrableOn (fun y => ∑' k, D k y) (Ioi 0) := by
    apply (wlin.const_mul (2*u)).congr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
    rw [(hd hy).tsum_eq];ring
  have H := hasSum_integral_of_dominated_convergence (μ:=volume.restrict (Ioi 0)) (F:=G) (f:=fun y => 2*Real.sin (u*y)*W y) D
    (fun k => by dsimp [G];fun_prop) (fun k => by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
      have hy' : 0<y := hy
      simp only [G,D,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      have H := Real.abs_sin_le_abs (x:=u*y);rw [abs_of_pos (mul_pos hu hy')] at H;linarith)
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy;exact (hd hy).summable) bound
    (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy; exact (Wseries hy).mul_left _)
  simp_rw [he] at H
  exact H.unique (partialFrac hu)
/- Mellin transform of the geometric tail, followed by continuation in s. -/
private def P (b N r : ℝ) : ℝ := r^(b-1)*Real.exp (-N*r)
private theorem intP {b N : ℝ} (hb : 0<b) (hN : 0<N) : IntegrableOn (P b N) (Ioi 0) := by
  change IntegrableOn (fun r : ℝ => r^(b-1)*Real.exp (-N*r)) (Ioi 0)
  simpa [neg_mul] using integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=b-1) (b:=N) (by linarith) one_pos hN
private theorem massP {b N : ℝ} (hb : 0<b) (hN : 0<N) :
    ∫ r in Ioi (0:ℝ), P b N r = N^(-b)*Real.Gamma b := by
  simpa [P,neg_mul,one_div,Real.inv_rpow hN.le,Real.rpow_neg hN.le] using Real.integral_rpow_mul_exp_neg_mul_Ioi hb hN

private def diffP (s : ℂ) (N y : ℝ) := Complex.I*(Z N y^(-s)-Z N (-y)^(-s))

private theorem sineGamma {b N : ℝ} (hb : 0<b) (hN : 0<N) (y : ℝ) :
    (∫ r in Ioi (0:ℝ), ((P b N r*(2*Real.sin (r*y)):ℝ):ℂ)) =
      (Real.Gamma b:ℂ)*diffP b N y := by
  let V := fun (y r : ℝ) => ((r^(b-1):ℝ):ℂ)*Complex.exp (-Z N y*(r:ℂ))
  have hz (y : ℝ) : (Z N y).re=N := by simp [Z]
  have hi (y : ℝ) : IntegrableOn (V y) (Ioi 0) := by
    apply (intP hb hN).mono' (by dsimp [V,Z];fun_prop)
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with r hr
    simp [V,P,Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hr.le _),hz]
  have H (y : ℝ) : ∫ r in Ioi (0:ℝ), V y r = Z N y^(-(b:ℂ))*(Real.Gamma b:ℂ) := lapGamma hb (by rwa [hz])
  have eq (r : ℝ) : ((P b N r*(2*Real.sin (r*y)):ℝ):ℂ) = Complex.I*(V y r-V (-y) r) := by
    have e (v : ℝ) : Complex.exp (-Z N v*(r:ℂ)) = (Real.exp (-N*r):ℂ)*Complex.exp (((-(r*v):ℝ):ℂ)*Complex.I) := by
      push_cast;rw [←Complex.exp_add];congr 1;dsimp [Z];ring
    dsimp [P,V];simp_rw [e,Complex.exp_mul_I];push_cast
    simp only [mul_neg,neg_neg,Complex.cos_neg,Complex.sin_neg]
    ring_nf;simp [Complex.I_sq]
  simp_rw [eq]
  rw [integral_const_mul,integral_sub (hi y) (hi (-y)),H,H];dsimp [diffP];ring

private theorem hermMell {b N : ℝ} (hb : 0<b) (hN : 0<N) :
    (∫ r in Ioi (0:ℝ), ((P b N r*(1/(1-Real.exp (-r))-1/2-1/r):ℝ):ℂ)) =
      (Real.Gamma b:ℂ)*∫ y in Ioi (0:ℝ), (W y:ℂ)*diffP b N y := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F := fun (r y : ℝ) => ((P b N r*(2*Real.sin (r*y))*W y:ℝ):ℂ)
  have fmeas : Measurable (Function.uncurry F) := by dsimp [F,Function.uncurry,P,W];fun_prop
  have H : Integrable (Function.uncurry F) (μ.prod μ) := by
    have major := ((intP (b:=b+1) (by linarith) hN).const_mul 2).mul_prod wlin
    apply major.mono' fmeas.aestronglyMeasurable
    have hp : ∀ᵐ v : ℝ × ℝ ∂μ.prod μ, v ∈ (Ioi (0:ℝ)) ×ˢ (Ioi (0:ℝ)) := by
      apply (Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_Ioi.prod measurableSet_Ioi)).2
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy;exact ⟨hx,hy⟩
    filter_upwards [hp] with v hv
    have hr : 0<v.1 := hv.1
    have hy : 0<v.2 := hv.2
    have hP : 0<P b N v.1 := mul_pos (Real.rpow_pos_of_pos hr _) (Real.exp_pos _)
    have hpr : P (b+1) N v.1 = P b N v.1*v.1 := by
      dsimp [P];rw [add_sub_cancel_right,mul_right_comm,←Real.rpow_add_one hr.ne',sub_add_cancel]
    simp only [Function.uncurry,F,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos hP,abs_of_pos (Wpos hy),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hh := Real.abs_sin_le_abs (x:=v.1*v.2)
    rw [abs_of_pos (mul_pos hr hy)] at hh
    change P b N v.1*(2*|Real.sin (v.1*v.2)|)*W v.2 ≤ 2*P (b+1) N v.1*(v.2*W v.2)
    rw [hpr];nlinarith [mul_nonneg (mul_nonneg hP.le (Wpos hy).le) (sub_nonneg.mpr hh)]
  calc
    _ = ∫ r, ∫ y, F r y ∂μ ∂μ := by
      apply setIntegral_congr_fun measurableSet_Ioi;intro r hr
      have e (y : ℝ) : F r y = ((P b N r):ℂ)*((2*Real.sin (r*y)*W y:ℝ):ℂ) := by dsimp [F];push_cast;ring
      simp_rw [e];rw [integral_const_mul,integral_complex_ofReal,wSine hr];push_cast;ring
    _ = ∫ y, ∫ r, F r y ∂μ ∂μ := integral_integral_swap H
    _ = _ := by
      rw [←integral_const_mul];apply setIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have e (r : ℝ) : F r y = ((P b N r*(2*Real.sin (r*y)):ℝ):ℂ)*(W y:ℂ) := by dsimp [F];push_cast;ring
      simp_rw [e];rw [integral_mul_const,sineGamma hb hN];ring
private def A (m : ℕ) (s : ℂ) := ∑ k ∈ Finset.range m, ((k:ℂ)+1)^(-s)
private def J (N : ℝ) (s : ℂ) := ∫ y in Ioi (0:ℝ), (W y:ℂ)*diffP s N y
private theorem geomMell (m : ℕ) {b : ℝ} (hb : 1<b) :
    let N := (m:ℝ)+1
    let T := fun r : ℝ => P b N r/(1-Real.exp (-r))
    IntegrableOn T (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), T r) = Real.Gamma b * ∑' k : ℕ, (N+k)^(-b) := by
  dsimp only
  let N := (m:ℝ)+1
  have hN : 0<N := by dsimp [N];positivity
  let F := fun (k : ℕ) (r : ℝ) => P b (N+k) r
  let T := fun r : ℝ => P b N r/(1-Real.exp (-r))
  have hs : Summable (fun k : ℕ => (N+k)^(-b)) := by
    have H := (summable_nat_add_iff (m+1)).2 (Real.summable_nat_rpow.mpr (by linarith : -b < -1))
    simpa [N,Nat.cast_add,add_comm,add_assoc,add_left_comm] using H
  have hsum (r : ℝ) (hr : 0<r) : HasSum (fun k => F k r) (T r) := by
    have he : ‖Real.exp (-r)‖<1 := by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hr)
    have H := (hasSum_geometric_of_norm_lt_one he).mul_left (P b N r)
    have h (k : ℕ) : P b N r*(Real.exp (-r))^k=F k r := by
      dsimp [F,P]; rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add];congr 2;ring
    simpa only [h,T,div_eq_mul_inv] using H
  have hI (k : ℕ) := intP (b:=b) (N:=N+k) (by linarith) (by positivity)
  have he (k : ℕ) : (∫ r in Ioi (0:ℝ), F k r) = Real.Gamma b*(N+k)^(-b) := by dsimp [F];rw [massP (by linarith) (by positivity),mul_comm]
  have hnorm (k : ℕ) : (∫ r in Ioi (0:ℝ), ‖F k r‖) = Real.Gamma b*(N+k)^(-b) := by
    rw [←he];apply setIntegral_congr_fun measurableSet_Ioi;intro r hr;change ‖F k r‖=F k r;apply Real.norm_of_nonneg
    exact mul_nonneg (Real.rpow_nonneg hr.le _) (Real.exp_pos _).le
  have H := hasSum_integral_of_summable_integral_norm (F:=F) (fun k => hI k) (by simpa only [hnorm] using hs.mul_left (Real.Gamma b))
  simp_rw [he] at H
  have hval : (∫ r in Ioi (0:ℝ), T r)=Real.Gamma b*∑' k : ℕ,(N+k)^(-b) := by
    rw [←tsum_mul_left,H.tsum_eq];apply setIntegral_congr_fun measurableSet_Ioi;intro r hr; exact (hsum r hr).tsum_eq.symm
  refine ⟨?_,hval⟩
  by_contra h
  change ¬IntegrableOn T (Ioi 0) at h
  rw [integral_undef h] at hval
  have pos := hs.tsum_pos (fun k => (Real.rpow_pos_of_pos (by positivity : 0<N+k) _).le) 0 (Real.rpow_pos_of_pos (by positivity : 0<N+(0:ℕ)) _)
  exact (mul_pos (Real.Gamma_pos_of_pos (by linarith)) pos).ne' hval.symm

private theorem eqReal (m : ℕ) {b : ℝ} (hb : 1<b) :
    let N := (m:ℝ)+1
    riemannZeta b - A m b = (N:ℂ)^(1-(b:ℂ))/((b:ℂ)-1) + (N:ℂ)^(-(b:ℂ))/2 + J N b := by
  let N := (m:ℝ)+1
  have hN : 0<N := by dsimp [N];positivity
  let g := Real.Gamma b
  have hg : 0<g := Real.Gamma_pos_of_pos (by linarith)
  have hg' : 0<b-1 := by linarith
  let T := fun r => P b N r/(1-Real.exp (-r))
  have hT := geomMell m hb
  have hid {r : ℝ} (hr : 0<r) : P b N r/r = P (b-1) N r := by
    dsimp [P];rw [show b-1=(b-1-1)+1 by ring,Real.rpow_add_one hr.ne'];field_simp;ring
  have H := hermMell (b:=b) (by linarith) hN
  have e : (∫ r in Ioi (0:ℝ), ((P b N r*(1/(1-Real.exp (-r))-1/2-1/r):ℝ):ℂ)) =
      (((∫ r in Ioi (0:ℝ), T r) - 1/2*(∫ r in Ioi (0:ℝ), P b N r) - (∫ r in Ioi (0:ℝ), P (b-1) N r) :ℝ):ℂ) := by
    rw [integral_complex_ofReal,Complex.ofReal_inj]
    have hsub : IntegrableOn (fun r => T r - 1/2*P b N r) (Ioi 0) := hT.1.sub ((intP (by linarith : 0<b) hN).const_mul _)
    rw [←integral_const_mul,←integral_sub hT.1 ((intP (by linarith : 0<b) hN).const_mul _),←integral_sub hsub (intP hg' hN)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr;change P b N r*(1/(1-Real.exp (-r))-1/2-1/r)=T r-1/2*P b N r-P (b-1) N r
    rw [←hid hr];dsimp [T];ring
  rw [e,hT.2,massP (by linarith : 0<b) hN,massP hg' hN] at H
  have hΓ : Real.Gamma (b-1)=g/(b-1) := by
    have h := Real.Gamma_add_one hg'.ne';rw [sub_add_cancel] at h;apply (eq_div_iff hg'.ne').mpr;dsimp [g];linarith
  rw [hΓ] at H
  have ztail : riemannZeta b-A m b = ((∑' k : ℕ,(N+k)^(-b):ℝ):ℂ) := by
    let f := fun k : ℕ => ((k:ℂ)+1)^(-(b:ℂ))
    have hh := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr (show 1<(b:ℂ).re from hb))
    have hF : Summable f := by simpa [f,Complex.cpow_neg,one_div] using hh
    have zz := zeta_eq_tsum_one_div_nat_add_one_cpow (show 1<(b:ℂ).re from hb)
    change riemannZeta b - (∑ k ∈ Finset.range m, f k)=_
    rw [zz, show (∑' k : ℕ, 1/((k:ℂ)+1)^(b:ℂ))=∑' k : ℕ, f k by simp [f,Complex.cpow_neg,one_div],←hF.sum_add_tsum_nat_add m,add_sub_cancel_left,Complex.ofReal_tsum]
    congr 1;ext k;dsimp [f,N];rw [Complex.ofReal_cpow (by positivity)];push_cast;ring_nf
  change riemannZeta b-A m b=_
  rw [ztail]
  have h₁ : (N:ℂ)^(1-(b:ℂ))=(N^(-(b-1)):ℝ) := by rw [Complex.ofReal_cpow hN.le];push_cast;ring_nf
  have h₂ : (N:ℂ)^(-(b:ℂ))=(N^(-b):ℝ) := by rw [Complex.ofReal_cpow hN.le];push_cast;rfl
  change _=(N:ℂ)^(1-(b:ℂ))/((b:ℂ)-1)+(N:ℂ)^(-(b:ℂ))/2+J N b
  rw [h₁,h₂];change _ = (g:ℂ)*J N b at H
  push_cast at H
  have hgC : (g:ℂ)≠0 := by exact_mod_cast hg.ne'
  apply mul_left_cancel₀ hgC
  rw [Complex.ofReal_tsum]
  linear_combination H
private theorem diffFTC {N : ℝ} (hN : 0<N) (y : ℝ) (s : ℂ) :
    diffP s N y = s*(y:ℂ)*∫ v in Ioc (-1:ℝ) 1, (Z N (y*v))^(-s-1) := by
  let f := fun (v : ℂ) => (N:ℂ)+Complex.I*(y:ℂ)*v
  have ez (v : ℝ) : f (v:ℂ)=Z N (y*v) := by dsimp [f,Z]; push_cast;ring
  have hf (v : ℂ) : HasDerivAt f (Complex.I*(y:ℂ)) v := by simpa [f] using (((hasDerivAt_id v).const_mul (Complex.I*(y:ℂ))).const_add (N:ℂ))
  have hs (v : ℝ) : f (v:ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [f,Complex.mul_re];exact hN))
  have hd (v : ℝ) : HasDerivAt (fun v : ℝ => (f (v:ℂ))^(-s))
      ((-s*Complex.I*(y:ℂ))*(f (v:ℂ))^(-s-1)) v := by
    have H := ((hf (v:ℂ)).cpow_const (c:= -s) (hs v)).comp_ofReal
    convert H using 1;ring
  have hcont : Continuous (fun v : ℝ => (-s*Complex.I*(y:ℂ))*(f (v:ℂ))^(-s-1)) := by
    apply continuous_const.mul; apply continuous_iff_continuousAt.mpr;intro v
    have hc : ContinuousAt (fun t : ℝ => f (t:ℂ)) v := (hf _).comp_ofReal.continuousAt
    exact (continuousAt_cpow_const (hs v)).comp (f:=fun t : ℝ => f (t:ℂ)) hc
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(-1:ℝ)) (b:=1)
    (fun v _ => hd v) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le (by norm_num),integral_const_mul] at H
  simp_rw [ez] at H
  simp only [mul_one,mul_neg_one] at H
  dsimp [diffP];rw [←H];ring_nf;simp [Complex.I_sq]

private abbrev μpos : Measure ℝ := volume.restrict (Ioi 0)
private def νseg : Measure ℝ := volume.restrict (Ioc (-1) 1)
private instance : IsFiniteMeasure νseg := ⟨by simp [νseg,Measure.restrict_apply,MeasurableSet.univ]⟩
private def E (N : ℝ) (s : ℂ) (p : ℝ×ℝ) := ((p.1*W p.1:ℝ):ℂ) * (Z N (p.1*p.2))^(-s-1)

private theorem domInt : Integrable (fun p : ℝ×ℝ => p.1*W p.1) (μpos.prod νseg) := by
  simpa [μpos] using (wlin.mul_prod (integrable_const (μ:=νseg) (1:ℝ)))

private theorem lnorm {z : ℂ} (h : 1≤‖z‖) : ‖z.log‖ ≤ (2+Real.pi)*‖z‖^(1/2:ℝ) := by
  have hR : 0<‖z‖ := by linarith
  have ht := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hR)
  rw [Real.log_sqrt hR.le] at ht
  have hθ : |z.arg|≤Real.pi := (abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩)
  have hs : 1≤Real.sqrt ‖z‖ := by simpa using Real.sqrt_le_sqrt h
  rw [Complex.log,←Real.sqrt_eq_rpow]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg h),Complex.norm_I,mul_one]
  nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hs)]

private theorem pbound {z s : ℂ} (hR : 1≤‖z‖) (hσ : -(1/2:ℝ) ≤ s.re) :
    ‖z^(-s-1)‖ ≤ Real.exp (Real.pi*|s.im|) / ‖z‖^(1/2:ℝ) := by
  have hr : 0<‖z‖ := by linarith
  have hθ : |z.arg|≤Real.pi := abs_le.mpr ⟨(Complex.neg_pi_lt_arg z).le,Complex.arg_le_pi z⟩
  have H := Complex.norm_cpow_of_ne_zero (norm_pos_iff.mp hr) (-s-1)
  simp only [Complex.sub_re,Complex.neg_re,Complex.one_re,Complex.sub_im,Complex.neg_im,Complex.one_im,sub_zero] at H
  rw [H,div_eq_mul_inv,←Real.exp_neg,show -(z.arg * -s.im) = z.arg*s.im by ring,div_eq_mul_inv,mul_comm (Real.exp _)]
  have hpow : ‖z‖^(-s.re-1) ≤ ‖z‖^(-(1/2):ℝ) := Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  rw [Real.rpow_neg hr.le] at hpow
  have hsa : z.arg*s.im ≤ Real.pi*|s.im| := (le_abs_self _).trans (by rw [abs_mul];gcongr)
  exact mul_le_mul hpow (Real.exp_le_exp.mpr hsa) (Real.exp_pos _).le (inv_nonneg.mpr (Real.rpow_nonneg hr.le _))
private theorem aePos : ∀ᵐ p : ℝ×ℝ ∂μpos.prod νseg, 0<p.1 := by
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).2
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with x hx; exact ae_of_all _ (fun _ => hx)

private theorem doms {N : ℝ} (hN : 1≤N) {s : ℂ} (hσ : -(1/2:ℝ) ≤ s.re) {p : ℝ×ℝ} (hp : 0<p.1) :
    ‖E N s p‖ ≤ (p.1*W p.1)*Real.exp (Real.pi*|s.im|) ∧
    ‖E N s p*(-(Z N (p.1*p.2)).log)‖ ≤ (p.1*W p.1)*((2+Real.pi)*Real.exp (Real.pi*|s.im|)) := by
  let z := Z N (p.1*p.2)
  have hz : N≤‖z‖ := by simpa [z,Z] using Complex.re_le_norm z
  have hr := hN.trans hz
  have hR : 0<‖z‖^(1/2:ℝ) := Real.rpow_pos_of_pos (by linarith) _
  have hR' : 1≤‖z‖^(1/2:ℝ) := Real.one_le_rpow hr (by norm_num)
  have hpos := (mul_pos hp (Wpos hp)).le
  have he : ‖E N s p‖ = (p.1*W p.1)*‖z^(-s-1)‖ := by simp only [E,z,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos (Wpos hp)]
  rw [he,norm_mul,he,norm_neg]
  constructor
  · apply mul_le_mul_of_nonneg_left _ hpos
    exact (pbound hr hσ).trans (div_le_self (Real.exp_pos _).le hR')
  · change _*‖z.log‖ ≤ _
    calc
      _ ≤ ((p.1*W p.1)*(Real.exp (Real.pi*|s.im|)/‖z‖^(1/2:ℝ)))*((2+Real.pi)*‖z‖^(1/2:ℝ)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (pbound hr hσ) hpos) (lnorm hr) (norm_nonneg _) (by positivity)
      _ = _ := by field_simp

private theorem intE {N : ℝ} (hN : 1≤N) {s : ℂ} (hs : -(1/2:ℝ) ≤ s.re) :
    Integrable (E N s) (μpos.prod νseg) := by
  apply (domInt.mul_const (Real.exp (Real.pi*|s.im|))).mono' (by unfold E Z W;fun_prop)
  exact aePos.mono fun _ h => (doms hN hs h).1

private theorem Jprod {N : ℝ} (hN : 1≤N) {s : ℂ} (hs : -(1/2:ℝ) ≤ s.re) :
    J N s = s * ∫ p : ℝ×ℝ, E N s p ∂μpos.prod νseg := by
  rw [integral_prod _ (intE hN hs),←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi;intro y _
  change (W y:ℂ)*diffP s N y = s*∫ v in Ioc (-1:ℝ) 1, ((y*W y:ℝ):ℂ)*Z N (y*v)^(-s-1)
  rw [diffFTC (by linarith : 0<N),integral_const_mul];push_cast;ring

private theorem Jhol (N : ℝ) (hN : 1≤N) : DifferentiableOn ℂ (J N) {s | -(1/2:ℝ)<s.re} := by
  let H := {s : ℂ | -(1/2:ℝ)<s.re}
  apply DifferentiableOn.congr (f:=fun s => s*∫ p : ℝ×ℝ, E N s p ∂μpos.prod νseg) _ (fun s hs => Jprod hN (le_of_lt hs))
  apply differentiableOn_id.mul
  intro s hs
  let C := (2+Real.pi)*Real.exp (Real.pi*(|s.im|+1))
  let D := fun (t : ℂ) (p : ℝ×ℝ) => E N t p*(-(Z N (p.1*p.2)).log)
  let U := H ∩ {t : ℂ | |t.im| < |s.im|+1}
  have hU : U ∈ 𝓝 s := ((isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_im.abs continuous_const)).mem_nhds ⟨hs,show |s.im| < |s.im|+1 by linarith⟩
  have hbd : ∀ᵐ p : ℝ×ℝ ∂μpos.prod νseg, ∀ t ∈ U, ‖D t p‖ ≤ (p.1*W p.1)*C := by
    filter_upwards [aePos] with p hp t ht
    apply (doms hN (le_of_lt ht.1) hp).2.trans
    have : |t.im| ≤ |s.im|+1 := le_of_lt ht.2
    dsimp [C];gcongr <;> exact mul_nonneg hp.le (Wpos hp).le
  have hder (t : ℂ) (p : ℝ×ℝ) : HasDerivAt (fun w => E N w p) (D t p) t := by
    have hz : Z N (p.1*p.2) ≠ 0 := by
      intro h;have hi := congrArg Complex.re h;simp [Z] at hi;linarith
    have H := (((hasDerivAt_id t).neg.sub_const 1).const_cpow (c:=Z N (p.1*p.2)) (Or.inl hz)).const_mul ((p.1*W p.1:ℝ):ℂ)
    apply H.congr_deriv
    change ((p.1*W p.1:ℝ):ℂ)*(Z N (p.1*p.2)^(-t-1)*(Z N (p.1*p.2)).log*(-1)) =
      (((p.1*W p.1:ℝ):ℂ)*Z N (p.1*p.2)^(-t-1))*(-(Z N (p.1*p.2)).log)
    ring
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Eventually.of_forall (fun t => show AEStronglyMeasurable (E N t) (μpos.prod νseg) by unfold E Z W;fun_prop))
    (intE hN (le_of_lt hs))
    (show AEStronglyMeasurable (D s) (μpos.prod νseg) by dsimp only [D];unfold E Z W;fun_prop)
    hbd (domInt.mul_const C) (ae_of_all _ fun p t _ => hder t p)
  exact H.2.differentiableAt.differentiableWithinAt
private def Dzone : Set ℂ := {z | -(1/2:ℝ)<z.re ∧ z≠1}
private theorem connectedZone : IsPreconnected Dzone := by
  let V := {z : ℂ | -(1/2:ℝ)<z.re}
  let R := {z : ℂ | 1<z.re}
  let T := V ∩ {z : ℂ | 0<z.im}
  let B := V ∩ {z : ℂ | z.im<0}
  let L := V ∩ {z : ℂ | z.re<1}
  have vr : IsPreconnected R := (convex_halfSpace_re_gt 1).isPreconnected
  have vv : Convex ℝ V := convex_halfSpace_re_gt _
  have vt : IsPreconnected T := (vv.inter (convex_halfSpace_im_gt _)).isPreconnected
  have vb : IsPreconnected B := (vv.inter (convex_halfSpace_im_lt _)).isPreconnected
  have vl : IsPreconnected L := (vv.inter (convex_halfSpace_re_lt _)).isPreconnected
  have a : IsPreconnected (R ∪ T) := vr.union (2+Complex.I) (by norm_num [R]) (by norm_num [T,V]) vt
  have b : IsPreconnected (R ∪ T ∪ B) := a.union (2-Complex.I) (Or.inl (by norm_num [R])) (by norm_num [B,V]) vb
  have c := b.union Complex.I (Or.inl (Or.inr (by norm_num [T,V]))) (show Complex.I ∈ L by norm_num [L,V]) vl
  have eq : Dzone = R ∪ T ∪ B ∪ L := by
    ext z
    constructor
    · rintro ⟨h,hz⟩
      rcases lt_trichotomy z.re 1 with h₁ | h₁ | h₁
      · exact Or.inr ⟨h,h₁⟩
      · rcases lt_trichotomy z.im 0 with hi | hi | hi
        · exact Or.inl (Or.inr ⟨h,hi⟩)
        · exact (hz (Complex.ext (by simpa using h₁) (by simpa using hi))).elim
        · exact Or.inl (Or.inl (Or.inr ⟨h,hi⟩))
      · exact Or.inl (Or.inl (Or.inl h₁))
    · rintro (((hr|ht)|hb)|hl)
      · exact ⟨by change 1<z.re at hr;linarith,by rintro rfl;norm_num [R] at hr⟩
      · exact ⟨ht.1,by rintro rfl;norm_num [T,V] at ht⟩
      · exact ⟨hb.1,by rintro rfl;norm_num [B,V] at hb⟩
      · exact ⟨hl.1,by rintro rfl;norm_num [L,V] at hl⟩
  rwa [eq]

private theorem hermAll (m : ℕ) {z : ℂ} (hz : z≠1) (hr : 0 ≤ z.re) :
    let N := (m:ℝ)+1
    riemannZeta z - A m z = (N:ℂ)^(1-z)/(z-1) + (N:ℂ)^(-z)/2 + J N z := by
  let N := (m:ℝ)+1
  let P := fun s : ℂ => riemannZeta s - A m s
  let Q := fun s : ℂ => (N:ℂ)^(1-s)/(s-1)+(N:ℂ)^(-s)/2+J N s
  have hN : 1≤N := by dsimp [N];linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hnc : (N:ℂ)≠0 := by exact_mod_cast (show N≠0 by linarith)
  have ho : IsOpen Dzone := (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne (x:=(1:ℂ)))
  have da : Differentiable ℂ (A m) := by
    apply Differentiable.fun_sum;intro k hk
    have h : (k:ℂ)+1≠0 := by exact_mod_cast (Nat.succ_ne_zero k)
    exact differentiable_id.neg.const_cpow (Or.inl h)
  have dp : DifferentiableOn ℂ P Dzone := (fun s hs => (differentiableAt_riemannZeta hs.2).differentiableWithinAt.sub (da s).differentiableWithinAt)
  have dq : DifferentiableOn ℂ Q Dzone := by
    intro s hs
    have hj := (Jhol N hN) s hs.1
    have dh := (Jhol N hN).differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs.1)
    exact (((((differentiableAt_const (1:ℂ)).sub differentiableAt_id).const_cpow (Or.inl hnc)).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs.2)).add ((differentiableAt_id.neg.const_cpow (Or.inl hnc)).div_const _)).differentiableWithinAt.add dh.differentiableWithinAt
  have hs : (2:ℂ) ∈ closure ({w | P w = Q w} \ {(2:ℂ)}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let a := 2+ε/2
    have ha : 2<a := by dsimp [a];linarith
    refine ⟨(a:ℂ),⟨eqReal m (by linarith : 1<a),?_⟩,?_⟩
    · intro h;have h' : (a:ℂ)=2 := h;exact ha.ne' (by exact_mod_cast h')
    · rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : 2-a<0)];dsimp [a];linarith
  exact (dp.analyticOnNhd ho).eqOn_of_preconnected_of_mem_closure (dq.analyticOnNhd ho) connectedZone (show (2:ℂ) ∈ Dzone by norm_num [Dzone]) hs ⟨by linarith,hz⟩
/- Restore the real cutoff and dispatch the large-real-part case by Bernoulli’s inequality. -/
private theorem cutErr {s : ℂ} (hs : s≠1) (hσ : 0 ≤ s.re) {x N : ℝ} (hx : 0<x) (hN : x≤N) (hw : N≤x+1) :
    ‖(N:ℂ)^(1-s)/(s-1)-(x:ℂ)^(1-s)/(s-1)‖ ≤ x^(-s.re) := by
  have H := integral_cpow (a:=x) (b:=N) (r:= -s) (Or.inr ⟨(by intro he;apply hs;linear_combination -he),(by rw [uIcc_of_le hN];exact fun h => hx.not_ge h.1)⟩)
  have he : (N:ℂ)^(1-s)/(s-1)-(x:ℂ)^(1-s)/(s-1) = -(∫ t in x..N, (t:ℂ)^(-s)) := by
    rw [H,show -s+1=1-s by ring,show 1-s= -(s-1) by ring, div_neg,neg_neg,sub_div]
  rw [he,norm_neg]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (C:=x^(-s.re)) (f:=fun t : ℝ => (t:ℂ)^(-s)) (a:=x) (b:=N) (fun t ht => by
    rw [uIoc_of_le hN] at ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans ht.1),Complex.neg_re]
    exact Real.rpow_le_rpow_of_nonpos hx ht.1.le (neg_nonpos.mpr hσ))
  rw [abs_of_nonneg (sub_nonneg.mpr hN)] at h
  nlinarith [Real.rpow_nonneg hx.le (-s.re),mul_nonneg (Real.rpow_nonneg hx.le (-s.re)) (by linarith : 0≤1-(N-x))]

private theorem largeSigmaTerm (m k : ℕ) {σ : ℝ} (hσ : 2*((m:ℝ)+1) ≤ σ) :
    (((m:ℝ)+1)+k)^(-σ) ≤ ((m:ℝ)+1)^(-σ) * (1/((k:ℝ)+1)^2) := by
  let N := (m:ℝ)+1
  have hN : 0<N := by dsimp [N]; positivity
  let q := 1+(k:ℝ)/N
  have hq : 1≤q := by dsimp [q];linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) k) hN.le]
  have hq' := zero_lt_one.trans_le hq
  have e : N+k=N*q := by dsimp [q];field_simp
  change (N+k)^(-σ) ≤ N^(-σ)*_
  rw [e,Real.mul_rpow hN.le hq'.le,Real.rpow_neg hq'.le]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hN.le _)
  have hh : (k:ℝ)+1 ≤ q^(m+1) := by
    have H := one_add_mul_le_pow (a:=(k:ℝ)/N) (by linarith [div_nonneg (Nat.cast_nonneg (α:=ℝ) k) hN.le]) (m+1)
    change _ ≤ (1+(k:ℝ)/N)^(m+1)
    have E : 1+((m+1:ℕ):ℝ)*((k:ℝ)/N)=(k:ℝ)+1 := by rw [show ((m+1:ℕ):ℝ)=N by dsimp [N];push_cast;rfl];field_simp;ring
    rw [E] at H;exact H
  have hb : ((k:ℝ)+1)^2 ≤ q^σ := by
    calc
      _ ≤ (q^(m+1))^2 := by gcongr
      _ = q^(2*N) := by rw [←pow_mul,←Real.rpow_natCast];congr 1;dsimp [N];push_cast;ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq hσ
  simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hb
private theorem cutA (m : ℕ) (s : ℂ) : A m s = ∑ n ∈ Finset.Icc 1 m, (n:ℂ)^(-s) := by
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi;simp only [Finset.mem_range] at hi;simp only [Finset.mem_Icc];omega
  · intro i hi j hj h;omega
  · intro j hj;simp only [Finset.mem_Icc] at hj;exact ⟨j-1,Finset.mem_range.mpr (by omega),by omega⟩
  · intro i _;push_cast;rfl

private theorem invSquare : Summable (fun k : ℕ => 1/((k:ℝ)+1)^2) ∧ (∑' k : ℕ, 1/((k:ℝ)+1)^2)≤2 := by
  let f := fun k : ℕ => 1/((k:ℝ)+1)^2
  have H := (hasSum_nat_add_iff' (f:=fun k : ℕ => 1/(k:ℝ)^2) 1).2 hasSum_zeta_two
  simp [Nat.cast_add_one] at H
  have HH : HasSum f (Real.pi^2/6) := by simpa only [f,one_div] using H
  refine ⟨HH.summable,?_⟩
  change (∑' k,f k)≤2;rw [HH.tsum_eq]
  nlinarith [mul_self_lt_mul_self (Real.pi_pos.le) Real.pi_lt_d2]

private theorem largeTail (m : ℕ) (s : ℂ) (hs : 2*((m:ℝ)+1) ≤ s.re) :
    ‖riemannZeta s - A m s‖ ≤ ((m:ℝ)+1)^(-s.re)*2 := by
  let N := (m:ℝ)+1
  have hN : 1≤N := by dsimp [N];linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hb : 1<s.re := by change 2*N ≤ s.re at hs;linarith
  let f := fun k : ℕ => ((k:ℂ)+1)^(-s)
  have hh := (summable_nat_add_iff 1).2 (Complex.summable_one_div_nat_cpow.mpr hb)
  have hf : Summable f := by simpa [f,Complex.cpow_neg,one_div] using hh
  have zz : riemannZeta s = ∑' k, f k := by simpa [f,Complex.cpow_neg,one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hb
  change ‖riemannZeta s-(∑ k ∈ Finset.range m, f k)‖ ≤ _
  rw [zz,←hf.sum_add_tsum_nat_add m,add_sub_cancel_left]
  let g := fun k : ℕ => N^(-s.re)*(1/((k:ℝ)+1)^2)
  have hg : Summable g := invSquare.1.mul_left _
  have bound (k : ℕ) : ‖f (k+m)‖ ≤ g k := by
    have e : (((k+m:ℕ):ℂ)+1) = ((N+k:ℝ):ℂ) := by dsimp [N];push_cast;ring
    dsimp [f,g];rw [e,Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),Complex.neg_re]
    exact largeSigmaTerm m k hs
  have hsum := hg.of_norm_bounded (fun k => by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using bound k : ∀ k : ℕ, ‖‖f (k+m)‖‖ ≤ g k)
  apply (norm_tsum_le_tsum_norm hsum).trans
  apply (hsum.tsum_le_tsum bound hg).trans
  change (∑' k : ℕ, N^(-s.re)*(1/((k:ℝ)+1)^2))≤_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left invSquare.2 (Real.rpow_nonneg (by linarith : 0≤N) _)

private theorem fullZ :
    ∀ x : ℝ, 1≤x → ∀ s : ℂ, s≠1 → 0 ≤ s.re → |s.im|≤6*x →
      ‖riemannZeta s-(∑ n ∈ Finset.Icc 1 ⌊x⌋₊,(n:ℂ)^(-s))-(x:ℂ)^(1-s)/(s-1)‖ ≤ 6*x^(-s.re) := by
  intro x hx s hs hσ ht
  let m := ⌊x⌋₊
  let N := (m:ℝ)+1
  have hxp : 0<x := by linarith
  have hxN : x≤N := (Nat.lt_floor_add_one x).le
  have hNx : N≤x+1 := by dsimp [N,m];linarith [Nat.floor_le hxp.le]
  have hN := hxp.trans_le hxN
  have hσN : N^(-s.re) ≤ x^(-s.re) := Real.rpow_le_rpow_of_nonpos hxp hxN (neg_nonpos.mpr hσ)
  have hp := Real.rpow_pos_of_pos hxp (-s.re)
  rw [←cutA]
  by_cases hre : s.re ≤ 6*N
  · have H := hermAll m hs hσ
    change riemannZeta s-A m s=(N:ℂ)^(1-s)/(s-1)+(N:ℂ)^(-s)/2+J N s at H
    rw [H]
    have hJ : ‖J N s‖ ≤ N^(-s.re)*(9/2) := by
      change ‖∫ y in Ioi (0:ℝ), (W y:ℂ)*diffP s N y‖ ≤ _
      calc
        _ ≤ ∫ y in Ioi (0:ℝ), N^(-s.re)*(B y*W y) := norm_integral_le_of_norm_le (Budget.1.const_mul _) (by
          filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with y hy
          simp only [diffP,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Wpos hy)]
          have hh := mul_le_mul_of_nonneg_left (sharp hN hσ hre (ht.trans (by linarith)) hy) (Wpos hy).le
          linarith only [hh])
        _ ≤ _ := by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left Budget.2 (Real.rpow_nonneg hN.le _)
    have hnorm : ‖(N:ℂ)^(-s)/2‖ = N^(-s.re)/2 := by rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hN];simp
    rw [show (N:ℂ)^(1-s)/(s-1)+(N:ℂ)^(-s)/2+J N s-(x:ℂ)^(1-s)/(s-1)=
      ((N:ℂ)^(1-s)/(s-1)-(x:ℂ)^(1-s)/(s-1))+(N:ℂ)^(-s)/2+J N s by ring]
    apply (norm_add_le _ _).trans
    have hh := norm_add_le ((N:ℂ)^(1-s)/(s-1)-(x:ℂ)^(1-s)/(s-1)) ((N:ℂ)^(-s)/2)
    linarith [cutErr hs hσ hxp hxN hNx]
  · have htail := largeTail m s (by change 2*N ≤ s.re;linarith)
    have hden : x ≤ ‖s-1‖ := by
      have h := Complex.re_le_norm (s-1);simp only [Complex.sub_re,Complex.one_re] at h;linarith
    have hpow : ‖(x:ℂ)^(1-s)/(s-1)‖ ≤ x^(-s.re) := by
      rw [norm_div,Complex.norm_cpow_eq_rpow_re_of_pos hxp,Complex.sub_re,Complex.one_re,show 1-s.re=(-s.re)+1 by ring,Real.rpow_add_one hxp.ne']
      exact (div_le_iff₀ (hxp.trans_le hden)).2 (mul_le_mul_of_nonneg_left hden hp.le)
    apply (norm_sub_le _ _).trans;change ‖riemannZeta s-A m s‖≤N^(-s.re)*2 at htail;linarith
end
theorem OMA.solution : type_of% @OMA.S_mo_419384.main := fullZ
