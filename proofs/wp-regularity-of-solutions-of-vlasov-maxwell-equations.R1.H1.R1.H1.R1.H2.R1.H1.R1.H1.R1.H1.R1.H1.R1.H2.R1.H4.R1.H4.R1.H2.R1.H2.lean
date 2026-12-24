import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
/- Physical finite-prefix adaptation of OpenAI, openai/math@3344da59991ed94f9ba711217b29c1d760badfa6. Modified for SI units and finitely many species.
Credit: @my-other-github-account
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      'License' shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      'Licensor' shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      'Legal Entity' shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      'control' means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      'You' (or 'Your') shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      'Source' form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      'Object' form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      'Work' shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      'Derivative Works' shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      'Contribution' shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, 'submitted'
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as 'Not a Contribution.'

      'Contributor' shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a 'NOTICE' text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an 'AS IS' BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets '[]'
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same 'printed page' as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the 'License');
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an 'AS IS' BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
lemma ite_eq_left {α:Sort*} {P:Prop} [Decidable P] (h:P) {a b:α}:(if P then a else b)=a:=if_pos h
lemma ite_eq_right {α:Sort*} {P:Prop} [Decidable P] (h:¬P) {a b:α}:(if P then a else b)=b:=if_neg h
lemma dite_eq_left {α:Sort*} {P:Prop} [Decidable P] (h:P) {a:P → α} {b:¬P → α}:(if hp:P then a hp else b hp)=a h:=dif_pos h
lemma dite_eq_right {α:Sort*} {P:Prop} [Decidable P] (h:¬P) {a:P → α} {b:¬P → α}:(if hp:P then a hp else b hp)=b h:=dif_neg h
abbrev Vec:=EuclideanSpace ℝ (Fin 3)
abbrev Phase:=Vec × Vec
abbrev Particle:=ℝ × Phase → ℝ
abbrev Field:=ℝ × Vec → Vec
def q (v:Vec):ℝ:=Real.sqrt (1+‖v‖ ^ 2)
def velocity (v:Vec):Vec:=(q v)⁻¹ • v
def basis (i:Fin 3):Vec:=WithLp.toLp 2 (Pi.single i (1:ℝ))
def dot (a b:Vec):ℝ:=∑ i:Fin 3,a i*b i
def cross (a b:Vec):Vec:=WithLp.toLp 2
 ![a 1*b 2 - a 2*b 1,a 2*b 0 - a 0*b 2,
  a 0*b 1 - a 1*b 0]
def spatialPartial (g:Vec → ℝ) (x:Vec) (i:Fin 3):ℝ :=
 fderiv ℝ g x (basis i)
def divergence (F:Vec → Vec) (x:Vec):ℝ :=
 ∑ i:Fin 3,spatialPartial (fun y=>F y i) x i
structure Datum where
 f₀:Phase → ℝ
 E_cap:ℝ
def Admissible (d:Datum):Prop :=
 ContDiff ℝ ∞ d.f₀ ∧ HasCompactSupport d.f₀ ∧ (∀ z,0 ≤ d.f₀ z) ∧ 0 ≤ d.E_cap
def datumEnergyNumber (d:Datum):ℝ:=d.E_cap
lemma Admissible.datumEnergyNumber_nonneg {d:Datum} (hd:Admissible d):0 ≤ datumEnergyNumber d:=hd.2.2.2
structure Solution where
 f:Particle
 E:Field
 B:Field
 E_cap:ℝ
lemma density_second_moment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {N : α → ℝ≥0∞} {D M V : ℝ≥0∞}
    (hN : AEMeasurable N μ) (hD : ∀ᵐ z ∂μ, N z≤D) (hM : (∫⁻ z, N z ∂μ)≤M) (hV : μ univ≤V) :
    (∫⁻ z, (N z)^2 ∂μ)≤ min (D^2*V) (D*M) := by
  apply le_min
  · calc
      _ ≤ ∫⁻ _z, D^2 ∂μ := lintegral_mono_ae (hD.mono (fun z hz => pow_le_pow_left₀ (zero_le : (0:ℝ≥0∞)≤N z) hz 2))
      _ = D^2*μ univ := lintegral_const _
      _ ≤ _ := mul_le_mul' le_rfl hV
  · calc
      _ ≤ ∫⁻ z, D*N z ∂μ := lintegral_mono_ae (hD.mono (fun z hz => by
        rw [pow_two]; exact mul_le_mul' hz le_rfl))
      _ = D * ∫⁻ z, N z ∂μ := lintegral_const_mul'' _ hN
      _ ≤ _ := mul_le_mul' le_rfl hM
lemma lintegral_product_bound_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F N : α → ℝ≥0∞} (hF : AEMeasurable F μ) (hN : AEMeasurable N μ)
    {G D M V : ℝ≥0∞} (hG : (∫⁻ z, F z^2 ∂μ)≤G)
    (hD : ∀ᵐ z ∂μ, N z≤D) (hM : (∫⁻ z, N z ∂μ)≤M) (hV : μ univ≤V) :
    (∫⁻ z, F z*N z ∂μ) ≤ G^(1/2:ℝ)*(min (D^2*V) (D*M))^(1/2:ℝ) := by
  have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two) hF hN
  norm_num only [Pi.mul_apply,ENNReal.rpow_two] at hh
  exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hG (by norm_num))
    (ENNReal.rpow_le_rpow (density_second_moment μ hN hD hM hV) (by norm_num)))
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma taylor_bound_lipschitz_derivative {f:E → E} {s:Set E} {L:ℝ≥0} (hs:Convex ℝ s) (hf:∀ x ∈ s,DifferentiableAt ℝ f x) (hL:LipschitzOnWith L (fderiv ℝ f) s) {x y:E} (hx:x ∈ s) (hy:y ∈ s):‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ L*‖y-x‖^2:=by
 have hsub:segment ℝ x y ⊆ s:=hs.segment_subset hx hy
 have hseg (z:E) (hz:z ∈ segment ℝ x y):‖z-x‖ ≤ ‖y-x‖:=by
  simpa only [Metric.mem_closedBall,dist_eq_norm] using ((convex_closedBall x ‖y-x‖).segment_subset (by simp:x ∈ Metric.closedBall x ‖y-x‖)
   (by simp [dist_eq_norm]:y ∈ Metric.closedBall x ‖y-x‖)) hz
 have h:=(convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
  (fun z hz=>hf z (hsub hz))
  (fun z hz=>(hL.norm_sub_le (hsub hz) hx).trans
   (mul_le_mul_of_nonneg_left (hseg z hz) L.2))
  (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
 simpa [pow_two,mul_assoc] using h
lemma variational_remainder_bound {f:ℝ → E → E} {x y:ℝ → E} {A D:ℝ → E →L[ℝ] E} {a b K ε:ℝ} {v:E} (hx:ContinuousOn x (Icc a b)) (hy:ContinuousOn y (Icc a b)) (hA:ContinuousOn A (Icc a b)) (hxd:∀ t ∈ Ico a b,HasDerivWithinAt x (f t (x t)) (Ici t) t) (hyd:∀ t ∈ Ico a b,HasDerivWithinAt y (f t (y t)) (Ici t) t) (hAd:∀ t ∈ Ico a b,HasDerivWithinAt A ((D t).comp (A t)) (Ici t) t) (hinit:y a-x a=A a v) (hK:∀ t ∈ Ico a b,‖D t‖ ≤ K) (hε:∀ t ∈ Ico a b,‖f t (y t)-f t (x t)-D t (y t-x t)‖ ≤ ε):∀ t ∈ Icc a b,‖y t-x t-A t v‖ ≤ gronwallBound 0 K ε (t-a):=by
  have hd:∀ t ∈ Ico a b,HasDerivWithinAt
      (fun s=>y s-x s-A s v)
      (f t (y t)-f t (x t)-D t (A t v)) (Ici t) t:=by
    intro t ht
    convert! ((hyd t ht).sub (hxd t ht)).sub ((hAd t ht).clm_apply (hasDerivWithinAt_const t (Ici t) v)) using 1; simp
  apply norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0)
    ((hy.sub hx).sub (hA.clm_apply continuousOn_const)) hd
  · change ‖y a-x a-A a v‖ ≤ 0
    rw [hinit,sub_self,norm_zero]
  · intro t ht
    have heq:f t (y t)-f t (x t)-D t (A t v) =
        D t (y t-x t-A t v)+(f t (y t)-f t (x t)-D t (y t-x t)):=by
      simp only [map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖D t (y t-x t-A t v)‖+‖f t (y t)-f t (x t)-D t (y t-x t)‖:=norm_add_le _ _
      _ ≤ K*‖y t-x t-A t v‖+ε:=add_le_add
        (((D t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)))
        (hε t ht)
lemma hasFDerivAt_of_quadratic_bound {g:E → E} {x:E} {A:E →L[ℝ] E} {C:ℝ} (_hC:0 ≤ C) (h:∀ᶠ y in 𝓝 x,‖g y-g x-A (y-x)‖ ≤ C*‖y-x‖^2):HasFDerivAt g A x:=by
  rw [hasFDerivAt_iff_tendsto]
  apply squeeze_zero' (g:=fun y=>C*‖y-x‖) (Eventually.of_forall (fun y=>mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))) ?_ ?_
  · filter_upwards [h] with y hy
    calc
      ‖y-x‖⁻¹*‖g y-g x-A (y-x)‖ ≤ ‖y-x‖⁻¹*(C*‖y-x‖^2) :=
        mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ C*‖y-x‖:=by
        by_cases heq:y=x
        · simp [heq]
        · have hh:‖y-x‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
          exact le_of_eq (by field_simp)
  · have ht:Tendsto (fun y:E=>C*‖y-x‖) (𝓝 x) (𝓝 (C*‖x-x‖)):=by
      exact (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x
    simpa using ht
end
lemma picard_flow_with_range {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f:ℝ → E → E} {tmin tmax:ℝ} {t₀:Icc tmin tmax} {x₀:E} {a r L K:ℝ≥0} (hf:IsPicardLindelof f t₀ x₀ a r L K):∃ α:E → ℝ → E,(∀ x ∈ closedBall x₀ r,α x t₀=x ∧ (∀ t ∈ Icc tmin tmax,HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t) ∧ ∀ t,α x t ∈ closedBall x₀ a) ∧ ∃ L':ℝ≥0,∀ t ∈ Icc tmin tmax,LipschitzOnWith L' (α · t) (closedBall x₀ r):=by
  classical
  have (x) (hx:x ∈ closedBall x₀ r):=FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α':=fun (x:E) ↦ if hx:x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  refine ⟨α',fun x hx ↦ ⟨?_,fun t ht ↦ ?_,fun t=>?_⟩,?_⟩
  · rw [hα']
    beta_reduce
    rw [dite_eq_left hx,FunSpace.compProj_val,← hα,FunSpace.next_apply₀]
  · rw [hα']
    beta_reduce
    rw [dite_eq_left hx,FunSpace.compProj_apply]
    apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      (α x hx |>.continuous_compProj.continuousOn)
      (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht',FunSpace.next_apply]
  · simp only [hα',dite_eq_left hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  · obtain ⟨L',h⟩:=FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
    refine ⟨L',fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp_rw [hα']
    rw [dite_eq_left hx,dite_eq_left hy,FunSpace.compProj_apply,FunSpace.compProj_apply,
      ← FunSpace.toContinuousMap_apply_eq_apply,← FunSpace.toContinuousMap_apply_eq_apply]
    have:Nonempty (Icc tmin tmax):=⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)
def dyadicBox (ι : Type*) [Fintype ι] (N:ℕ):Finset (ι → ℕ) :=
  by classical exact Fintype.piFinset (fun _ : ι=>Finset.range N)
section
universe u v
variable {α : Type v} {E : Type u} [TopologicalSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W : Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
def SmoothCompactFamily (F : α → E → W):Prop :=
  (∀ a,ContDiff ℝ ∞ (F a)) ∧ ∀ n:ℕ,
    Continuous (fun p:E × α=>iteratedFDeriv ℝ n (F p.2) p.1)
lemma SmoothCompactFamily.continuous {F : α → E → W} (hF:SmoothCompactFamily F):Continuous (fun p:E × α=>F p.2 p.1):=by
  have h:=(continuousMultilinearCurryFin0 ℝ E W).continuous.comp (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using h
end
lemma q_pos (v:Vec):0 < q v:=by
 exact Real.sqrt_pos.2 (by positivity)
lemma q_sq (v:Vec):q v ^ 2=1+‖v‖ ^ 2:=by
 exact Real.sq_sqrt (by positivity)
lemma norm_lt_q (v:Vec):‖v‖ < q v:=by
 have hp:=q_pos v
 have hs:=q_sq v
 nlinarith [sq_nonneg ‖v‖,norm_nonneg v]
lemma norm_velocity_lt_one (v:Vec):‖velocity v‖ < 1:=by
 rw [velocity,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (q_pos v))]
 rw [← div_eq_inv_mul]
 exact (div_lt_one (q_pos v)).2 (norm_lt_q v)
lemma dot_comm (a b:Vec):dot a b=dot b a:=by
 simp only [dot,mul_comm]
lemma dot_sub_left (a b c:Vec):dot (a - b) c=dot a c - dot b c:=by
 simp [dot,sub_mul,Finset.sum_sub_distrib]
lemma dot_smul_left (r:ℝ) (a b:Vec):dot (r • a) b=r*dot a b:=by
 simp [dot,mul_assoc,Finset.mul_sum]
lemma dot_sub_right (a b c:Vec):dot a (b - c)=dot a b - dot a c:=by
 rw [dot_comm,dot_sub_left,dot_comm b a,dot_comm c a]
lemma dot_smul_right (r:ℝ) (a b:Vec):dot a (r • b)=r*dot a b:=by
 rw [dot_comm,dot_smul_left,dot_comm b a]
lemma dot_eq_inner (a b:Vec):dot a b=inner ℝ a b:=by
 simp [dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
lemma dot_self (a:Vec):dot a a=‖a‖ ^ 2:=by
 rw [dot_eq_inner,real_inner_self_eq_norm_sq]
lemma dot_le_norm (a b:Vec):dot a b ≤ ‖a‖*‖b‖:=by
 rw [dot_eq_inner]
 exact real_inner_le_norm a b
lemma cone_denom_pos (v n:Vec) (hn:‖n‖=1):0 < 1 - dot n (velocity v):=by
 have h:=dot_le_norm n (velocity v)
 rw [hn,one_mul] at h
 linarith [norm_velocity_lt_one v]
lemma velocity_self (v:Vec):dot (velocity v) (velocity v)=1 - (q v)⁻¹ ^ 2:=by
 rw [velocity,dot_smul_left,dot_smul_right,dot_self]
 have hq:=q_sq v
 have hn:=ne_of_gt (q_pos v)
 field_simp
 nlinarith
lemma cone_angle_identity (v n:Vec) (hn:‖n‖=1):2*(1 - dot n (velocity v))=‖n - velocity v‖ ^ 2+(q v)⁻¹ ^ 2:=by
 rw [norm_sub_sq_real,← dot_eq_inner,hn,← dot_self (velocity v),velocity_self]
 ring
lemma hasDerivAt_dot {f g:ℝ → Vec} {f' g':Vec} {s:ℝ} (hf:HasDerivAt f f' s) (hg:HasDerivAt g g' s):HasDerivAt (fun t=>dot (f t) (g t)) (dot (f s) g'+dot f' (g s)) s:=by
 simpa only [dot_eq_inner] using hf.inner ℝ hg
lemma hit_duration_bound {F:Set ℝ} {g:ℝ → ℝ} {c R:ℝ} (hc:0 < c) (hgrowth:∀ x ∈ F,∀ y ∈ F,x ≤ y → c*(y-x) ≤ g y-g x) (hrange:∀ x ∈ F,|g x| ≤ R):volume F ≤ ENNReal.ofReal (2*R/c):=by
  apply (Real.volume_le_diam F).trans
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  have hxg:=abs_le.mp (hrange x hx)
  have hyg:=abs_le.mp (hrange y hy)
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hxy)]
    have h:=hgrowth x hx y hy hxy
    apply (le_div_iff₀ hc).2
    nlinarith
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hyx)]
    have h:=hgrowth y hy x hx hyx
    apply (le_div_iff₀ hc).2
    nlinarith
lemma projected_hit_duration {X Y:ℝ → Vec} {a u:ℝ → Vec} {D F:Set ℝ} {e:Vec} {c R:ℝ} (hD:Convex ℝ D) (hFD:F ⊆ D) (hc:0 < c) (hXc:ContinuousOn X D) (hYc:ContinuousOn Y D) (hX:∀ s ∈ interior D,HasDerivAt X (a s) s) (hY:∀ s ∈ interior D,HasDerivAt Y (u s) s) (hvel:∀ s ∈ interior D,c ≤ dot e (u s-a s)) (hsep:∀ s ∈ F,|dot e (Y s-X s)| ≤ R):volume F ≤ ENNReal.ofReal (2*R/c):=by
 apply hit_duration_bound hc _ hsep
 have hd:∀ s ∈ interior D,HasDerivAt (fun t=>dot e (Y t-X t))
   (dot e (u s-a s)) s:=by
  intro s hs
  simpa [dot] using hasDerivAt_dot (hasDerivAt_const s e) ((hY s hs).sub (hX s hs))
 have hcont:ContinuousOn (fun t=>dot e (Y t-X t)) D:=by
  simp only [dot_eq_inner]
  exact continuousOn_const.inner (hYc.sub hXc)
 intro x hx y hy hxy
 apply hD.mul_sub_le_image_sub_of_le_deriv hcont
  (fun s hs=>(hd s hs).differentiableAt.differentiableWithinAt)
  (fun s hs=>by rw [(hd s hs).deriv]; exact hvel s hs) x (hFD hx) y (hFD hy) hxy
def determinantMultilinear (ι:Type*) [Fintype ι] [DecidableEq ι] :
  ContinuousMultilinearMap ℝ (fun _:ι=>ι → ℝ) ℝ where
 toMultilinearMap:=Matrix.detRowAlternating.toMultilinearMap
 cont:=continuous_id.matrix_det
lemma determinant_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] {A:ℝ → Matrix ι ι ℝ} {A':Matrix ι ι ℝ} {t:ℝ} (hA:HasDerivAt A A' t):HasDerivAt (fun s=>(A s).det) (∑ i,((A t).updateRow i (A' i)).det) t:=by
 have h:=((determinantMultilinear ι).hasFDerivAt (A t)).comp_hasDerivAt t hA
 have hd:((determinantMultilinear ι).linearDeriv (A t)) A' =
   ∑ i,((A t).updateRow i (A' i)).det:=by
  erw [ContinuousMultilinearMap.linearDeriv_apply]
  rfl
 rw [hd] at h
 exact h
lemma determinant_row_mul_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] (A C:Matrix ι ι ℝ):(∑ i,(A.updateRow i ((C*A) i)).det)=C.trace*A.det:=by
 have hrow (i:ι):(C*A) i=∑ j,C i j • A j:=by
  ext k
  simp [Matrix.mul_apply,Finset.sum_apply]
 simp_rw [hrow,Matrix.det_updateRow_sum,smul_eq_mul]
 rw [← Finset.sum_mul]
 rfl
lemma determinant_variational_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] {A:ℝ → Matrix ι ι ℝ} {C:Matrix ι ι ℝ} {t:ℝ} (hA:HasDerivAt A (C*A t) t):HasDerivAt (fun s=>(A s).det) (C.trace*(A t).det) t:=by
 simpa only [determinant_row_mul_derivative] using determinant_derivative hA
lemma determinant_eq_one_of_trace_zero {ι:Type*} [Fintype ι] [DecidableEq ι] {A C:ℝ → Matrix ι ι ℝ} {a b:ℝ} (hab:a ≤ b) (hA:ContinuousOn A (Icc a b)) (hinit:A a=1) (hder:∀ t ∈ Ioo a b,HasDerivAt A (C t*A t) t) (htrace:∀ t ∈ Ioo a b,(C t).trace=0):∀ t ∈ Icc a b,(A t).det=1:=by
  have hcont:ContinuousOn (fun t=>(A t).det) (Icc a b) :=
    continuous_id.matrix_det.comp_continuousOn hA
  have hz:∀ t ∈ Ioo a b,HasDerivAt (fun s=>(A s).det) 0 t:=by
    intro t ht
    simpa [htrace t ht] using determinant_variational_derivative (hder t ht)
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    intro t ht
    have:t=a:=le_antisymm ht.2 ht.1
    simp [this,hinit]
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected
    (fun x hx=>(hz x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>(hz x hx).deriv)
  have heq:EqOn (fun t=>(A t).det) (fun _=>c) (Icc a b):=by
    rw [← closure_Ioo hlt.ne] at hcont ⊢
    exact Set.EqOn.of_subset_closure hc hcont continuousOn_const subset_closure Subset.rfl
  have ha:=heq (left_mem_Icc.mpr hab)
  have hc1:c=1:=by simpa [hinit] using ha.symm
  intro t ht
  exact (heq ht).trans hc1
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def endomorphismMatrix {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E):(E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ :=
 ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
lemma endomorphismMatrix_apply {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) (A:E →L[ℝ] E):endomorphismMatrix b A=LinearMap.toMatrix b b A.toLinearMap:=rfl
lemma endomorphismMatrix_comp {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) (A C:E →L[ℝ] E):endomorphismMatrix b (C.comp A)=endomorphismMatrix b C*endomorphismMatrix b A:=by
 exact LinearMap.toMatrix_comp b b b _ _
lemma hasDerivAt_endomorphismMatrix {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) {A:ℝ → E →L[ℝ] E} {D:E →L[ℝ] E} {t:ℝ} (hA:HasDerivAt A D t):HasDerivAt (fun s=>endomorphismMatrix b (A s)) (endomorphismMatrix b D) t:=by
 apply hasDerivAt_pi.mpr
 intro i
 apply hasDerivAt_pi.mpr
 intro j
 have hd:HasDerivAt (fun s=>A s (b j)) (D (b j)) t:=by
  simpa using hA.clm_apply (hasDerivAt_const t (b j))
 have hh:=(b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
 simpa only [Function.comp_def,endomorphismMatrix_apply,LinearMap.toMatrix_apply,
  LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply,ContinuousLinearMap.coe_coe] using hh
lemma determinant_clm_eq_one_of_trace_zero {A C:ℝ → E →L[ℝ] E} {a b:ℝ} (hab:a ≤ b) (hA:ContinuousOn A (Icc a b)) (hinit:A a=ContinuousLinearMap.id ℝ E) (hder:∀ t ∈ Ioo a b,HasDerivAt A ((C t).comp (A t)) t) (htrace:∀ t ∈ Ioo a b,LinearMap.trace ℝ E (C t).toLinearMap=0):∀ t ∈ Icc a b,(A t).det=1:=by
 let e:=Module.finBasis ℝ E
 have h:=determinant_eq_one_of_trace_zero hab
  ((endomorphismMatrix e).continuous.comp_continuousOn hA)
  (show endomorphismMatrix e (A a)=1 by
   rw [hinit,endomorphismMatrix_apply]
   exact LinearMap.toMatrix_id _)
  (A:=fun t=>endomorphismMatrix e (A t))
  (C:=fun t=>endomorphismMatrix e (C t))
  (fun t ht=>by
   have hh:=hasDerivAt_endomorphismMatrix e (hder t ht)
   simpa only [endomorphismMatrix_comp] using hh)
  (fun t ht=>by
   rw [endomorphismMatrix_apply,← LinearMap.trace_eq_matrix_trace ℝ e]
   exact htrace t ht)
 simpa only [endomorphismMatrix_apply,LinearMap.det_toMatrix] using h
end
lemma hasDerivAt_particle_energy {V:ℝ → Vec} {K:Vec} {s:ℝ} (hV:HasDerivAt V K s):HasDerivAt (fun t=>q (V t)) (dot (velocity (V s)) K) s:=by
 have hp:1+‖V s‖^2 ≠ 0:=ne_of_gt (by positivity)
 have h:=((hV.norm_sq).const_add 1).sqrt hp
 convert h using 1 <;> try rfl
 rw [velocity,dot_smul_left,dot_eq_inner]
 dsimp [q]
 have hq:Real.sqrt (1+‖V s‖^2) ≠ 0:=ne_of_gt (q_pos (V s))
 field_simp
lemma hasDerivAt_particle_velocity {V:ℝ → Vec} {K:Vec} {s:ℝ} (hV:HasDerivAt V K s):HasDerivAt (fun t=>velocity (V t)) ((q (V s))⁻¹ • (K-dot (velocity (V s)) K • velocity (V s))) s:=by
 have hq:=hasDerivAt_particle_energy hV
 have h:=(hq.inv (ne_of_gt (q_pos (V s)))).smul hV
 convert h using 1 <;> try rfl
 ext i
 simp only [Pi.inv_apply,velocity,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
 ring
lemma contDiff_q {k:ℕ∞ω}:ContDiff ℝ k q:=by
 exact ((contDiff_const:ContDiff ℝ k (fun _:Vec=>(1:ℝ))).add
  (contDiff_id.norm_sq ℝ)).sqrt (fun v=>by positivity)
lemma contDiff_velocity {k:ℕ∞ω}:ContDiff ℝ k velocity:=by
 exact (contDiff_q.inv (fun v=>ne_of_gt (q_pos v))).smul contDiff_id
lemma contDiff_cross {k:ℕ∞ω}:ContDiff ℝ k (fun z:Vec × Vec=>cross z.1 z.2):=by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ k (fun z:Vec × Vec=>z.1 1*z.2 2 - z.1 2*z.2 1)
    fun_prop
  · change ContDiff ℝ k (fun z:Vec × Vec=>z.1 2*z.2 0 - z.1 0*z.2 2)
    fun_prop
  · change ContDiff ℝ k (fun z:Vec × Vec=>z.1 0*z.2 1 - z.1 1*z.2 0)
    fun_prop
lemma sum_basis (v:Vec):∑ i:Fin 3,v i • basis i=v:=by
 ext j
 simp [basis,Pi.single_apply]
lemma clm_sum_basis (L:Vec →L[ℝ] ℝ) (v:Vec):L v=∑ i:Fin 3,v i*L (basis i):=by
 conv_lhs=>rw [← sum_basis v]
 simp only [map_sum,map_smul,smul_eq_mul]
lemma full_directional_derivative {f:Particle} {t:ℝ} {x v u K:Vec} (hf:DifferentiableAt ℝ f (t,x,v)):fderiv ℝ f (t,x,v) (1,u,K)=deriv (fun t'=>f (t',x,v)) t+(∑ i:Fin 3,u i*spatialPartial (fun y=>f (t,y,v)) x i)+(∑ i:Fin 3,K i*spatialPartial (fun v'=>f (t,x,v')) v i):=by
 let L:=fderiv ℝ f (t,x,v)
 have hT:=hf.hasFDerivAt.comp_hasDerivAt t
  ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x,v)))
 have hιX:HasFDerivAt (fun y:Vec=>(t,y,v))
   ((0:Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x:=by
  exact (hasFDerivAt_const t x).prodMk
   ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
 have hιV:HasFDerivAt (fun y:Vec=>(t,x,y))
   ((0:Vec →L[ℝ] ℝ).prod ((0:Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) v:=by
  exact (hasFDerivAt_const t v).prodMk
   ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
 have hX:=hf.hasFDerivAt.comp x hιX
 have hV:=hf.hasFDerivAt.comp v hιV
 have ht:deriv (fun t'=>f (t',x,v)) t=L (1,0,0):=hT.deriv
 have hx:fderiv ℝ (fun y=>f (t,y,v)) x u=L (0,u,0):=by
  have h:=congrArg (fun F:Vec →L[ℝ] ℝ=>F u) hX.fderiv
  convert h using 1 <;> rfl
 have hv:fderiv ℝ (fun v'=>f (t,x,v')) v K=L (0,0,K):=by
  have h:=congrArg (fun F:Vec →L[ℝ] ℝ=>F K) hV.fderiv
  convert h using 1 <;> rfl
 change L (1,u,K)=deriv (fun t'=>f (t',x,v)) t +
  (∑ i:Fin 3,u i*fderiv ℝ (fun y=>f (t,y,v)) x (basis i)) +
  (∑ i:Fin 3,K i*fderiv ℝ (fun v'=>f (t,x,v')) v (basis i))
 rw [← clm_sum_basis,← clm_sum_basis,ht,hx,hv]
 rw [← map_add,← map_add]
 congr 1
 ext <;> simp
lemma hasDerivAt_particle_along_curve {f:Particle} {X V:ℝ → Vec} {t:ℝ} {u K:Vec} (hf:DifferentiableAt ℝ f (t,X t,V t)) (hX:HasDerivAt X u t) (hV:HasDerivAt V K t):HasDerivAt (fun s=>f (s,X s,V s)) (deriv (fun s=>f (s,X t,V t)) t+(∑ i:Fin 3,u i*spatialPartial (fun y=>f (t,y,V t)) (X t) i)+(∑ i:Fin 3,K i*spatialPartial (fun v'=>f (t,X t,v')) (V t) i)) t:=by
 have h:=hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hX.prodMk hV))
 rw [full_directional_derivative hf] at h
 exact h
lemma cross_dot_square (a b:Vec):dot (cross a b) (cross a b)=dot a a*dot b b - (dot a b)^2:=by
 simp [dot,cross,Fin.sum_univ_succ]
 ring
lemma norm_cross_le (a b:Vec):‖cross a b‖ ≤ ‖a‖*‖b‖:=by
 have h:=cross_dot_square a b
 simp only [dot_self] at h
 nlinarith [norm_nonneg (cross a b),norm_nonneg a,norm_nonneg b,
  mul_nonneg (norm_nonneg a) (norm_nonneg b),sq_nonneg (dot a b)]
lemma fderiv_velocity_apply (v h:Vec):fderiv ℝ velocity v h=(q v)⁻¹ • (h-dot (velocity v) h • velocity v):=by
 have hc:HasDerivAt (fun r:ℝ=>v+r • h) h 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) v).add
   ((hasDerivAt_id (0:ℝ)).smul_const h)
  change HasDerivAt (fun r:ℝ=>v+r • h) (0+(1:ℝ) • h) 0 at hh
  simpa only [zero_add,one_smul] using hh
 have hv:HasFDerivAt velocity (fderiv ℝ velocity v) (v+(0:ℝ) • h):=by
  simpa only [zero_smul,add_zero] using
   (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v).hasFDerivAt
 have h₁:=hv.comp_hasDerivAt 0 hc
 have h₂:=hasDerivAt_particle_velocity hc
 have he:=h₁.unique h₂
 simpa using he
lemma spatialPartial_velocity (v:Vec) (i j:Fin 3):spatialPartial (fun w=>velocity w j) v i=(q v)⁻¹*((if i=j then 1 else 0)-velocity v i*velocity v j):=by
 classical
 have hv:DifferentiableAt ℝ velocity v:=contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v
 have hj:=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
 have hp:=congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i)) hj.fderiv
 have h:spatialPartial (fun w=>velocity w j) v i =
   (fderiv ℝ velocity v (basis i)) j:=by
  convert hp using 1 <;> rfl
 rw [h,fderiv_velocity_apply]
 simp [basis,dot,eq_comm]
lemma spatialPartial_mul {f g:Vec → ℝ} {x:Vec} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 3):spatialPartial (fun y=>f y*g y) x i=f x*spatialPartial g x i+g x*spatialPartial f x i:=by
 change fderiv ℝ (f*g) x (basis i)=_
 rw [fderiv_mul hf hg]
 rfl
lemma spatialPartial_sub {f g:Vec → ℝ} {x:Vec} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 3):spatialPartial (fun y=>f y-g y) x i=spatialPartial f x i-spatialPartial g x i:=by
 change fderiv ℝ (f-g) x (basis i)=_
 rw [fderiv_sub hf hg]
 rfl
lemma divergence_magnetic_force (v B:Vec):divergence (fun w=>cross (velocity w) B) v=0:=by
 have hd (j:Fin 3):DifferentiableAt ℝ (fun w:Vec=>velocity w j) v :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).differentiableAt.comp v
   (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v)
 simp only [divergence,Fin.sum_univ_succ]
 change spatialPartial (fun w=>velocity w 1*B 2 - velocity w 2*B 1) v 0 +
  (spatialPartial (fun w=>velocity w 2*B 0 - velocity w 0*B 2) v 1 +
  (spatialPartial (fun w=>velocity w 0*B 1 - velocity w 1*B 0) v 2+0))=0
 simp only [spatialPartial_sub ((hd _).mul_const _) ((hd _).mul_const _),
  spatialPartial_mul (hd _) (differentiableAt_const _),spatialPartial_velocity]
 simp [spatialPartial]
 ring
def selectionWeight (P θ φ h:ℝ):ℝ :=
  (P*θ)^(-1/100000:ℝ)*φ^(1/100000:ℝ)*h^(1/100000:ℝ)
def stabilityRate (P C₁ M A p w φ:ℝ):ℝ :=
 C₁*(P/min p w)*(M/φ+Real.sqrt (A*Real.log (2+P)/φ))
def stabilityLength (P C₁ M A p w φ:ℝ):ℝ :=
 (stabilityRate P C₁ M A p w φ)⁻¹ ^ 2
lemma div_stabilityLength (P C₁ M A p w φ t:ℝ):t/stabilityLength P C₁ M A p w φ=t*(stabilityRate P C₁ M A p w φ)^2:=by
 simp [stabilityLength,div_eq_mul_inv,inv_pow]
def ImprovedWindow (P p w φ : ℝ):Prop :=
  P^(7/10:ℝ) ≤ p ∧ P^(7/10:ℝ) ≤ w ∧
  p^(-49/100:ℝ) ≤ φ ∧ φ ≤ p^(-16/100:ℝ) ∧
  w^(-49/100:ℝ) ≤ φ ∧ φ ≤ w^(-16/100:ℝ)
def pureOccupationEnvelope (P C₀ C₁ M A p w φ h I:ℝ):ℝ:=by
  classical
  exact let e:=max I h/p
  let a:=(h/p)*max 1
    (max (I/stabilityLength P C₁ M A p w φ) (h/stabilityLength P C₁ M A p w φ))
  let b:=(h/p)*φ^(-29/25:ℝ)*
    max 1 (max (I/(min p w/P)^2) (h/(min p w/P)^2))
  min (if C₀/min p w < φ then min e a else e)
    (if ImprovedWindow P p w φ then min e b else e)
lemma pureOccupationEnvelope_nonneg
    {P C₀ C₁ M A p w φ h I:ℝ} (hp:0 ≤ p) (hφ : 0 ≤ φ)
    (hh:0 ≤ h) (hI:0 ≤ I):0 ≤ pureOccupationEnvelope P C₀ C₁ M A p w φ h I:=by
  classical
  unfold pureOccupationEnvelope
  dsimp only
  split_ifs <;> positivity
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma exists_bounded_picard_flow {f:ℝ × E → E} {T L:ℝ} (hT:0 ≤ T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ z,‖f (t,z)‖ ≤ L) (x₀:E):∃ α:E → ℝ → E,∃ K:ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ ∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith K (α · t) (closedBall x₀ (1/2:ℝ)):=by
  let R:ℝ≥0:=⟨L*T+1/2,by positivity⟩
  have hsub:Icc 0 T ×ˢ closedBall x₀ (R:ℝ) ⊆ Icc 0 T ×ˢ (univ:Set E) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩:=(hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall x₀ (R:ℝ)))
  have hpic:IsPicardLindelof (fun t z=>f (t,z)) ⟨0,⟨le_rfl,hT⟩⟩
      x₀ R (1/2) ⟨L,hL⟩ K:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z) ∈ Icc 0 T ×ˢ closedBall x₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w) ∈ Icc 0 T ×ˢ closedBall x₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht=>⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L*max (T-0) (0-0) ≤ (R:ℝ)-(1/2:ℝ≥0)
      simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,sub_zero,max_eq_left hT]
      change L*T ≤ L*T+1/2-1/2
      linarith
  obtain ⟨α,hα,K',hK'⟩:=picard_flow_with_range hpic
  refine ⟨α,K',?_,?_⟩
  · intro x hx
    exact ⟨(hα x (by simpa using hx)).1,(hα x (by simpa using hx)).2.1⟩
  · simpa using hK'
end
lemma fderiv_q_apply (v h:Vec):fderiv ℝ q v h=dot (velocity v) h:=by
 have hc:HasDerivAt (fun r:ℝ=>v+r • h) h 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) v).add
   ((hasDerivAt_id (0:ℝ)).smul_const h)
  change HasDerivAt (fun r:ℝ=>v+r • h) (0+(1:ℝ) • h) 0 at hh
  simpa only [zero_add,one_smul] using hh
 have hv:HasFDerivAt q (fderiv ℝ q v) (v+(0:ℝ) • h):=by
  simpa only [zero_smul,add_zero] using
   (contDiff_q.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v).hasFDerivAt
 have h₁:=hv.comp_hasDerivAt 0 hc
 have h₂:=hasDerivAt_particle_energy hc
 have he:=h₁.unique h₂
 simpa using he
lemma contDiff_lorentz (E B:Vec) {k:ℕ∞ω}:ContDiff ℝ k (fun v=>E+cross (velocity v) B):=by
 exact contDiff_const.add (contDiff_cross.comp (contDiff_velocity.prodMk contDiff_const))
lemma divergence_lorentz (v E B:Vec):divergence (fun w=>E+cross (velocity w) B) v=0:=by
 have hh (i:Fin 3):spatialPartial (fun w=>(E+cross (velocity w) B) i) v i =
   spatialPartial (fun w=>cross (velocity w) B i) v i:=by
  simp only [PiLp.add_apply,spatialPartial]
  rw [fderiv_const_add]
 simpa only [divergence,hh] using divergence_magnetic_force v B
lemma norm_fderiv_q_le (v:Vec):‖fderiv ℝ q v‖ ≤ 1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro h
  rw [fderiv_q_apply,Real.norm_eq_abs,one_mul]
  calc
    _ ≤ ‖velocity v‖*‖h‖:=by simpa only [dot_eq_inner] using abs_real_inner_le_norm (velocity v) h
    _ ≤ ‖h‖:=mul_le_of_le_one_left (norm_nonneg h) (norm_velocity_lt_one v).le
lemma q_lipschitz (v w:Vec):|q w-q v| ≤ ‖w-v‖:=by
 have h:=(convex_univ:Convex ℝ (univ:Set Vec)).norm_image_sub_le_of_norm_fderiv_le
  (fun x _=>contDiff_q.differentiable (by simp:(1:ℕ∞ω) ≠ 0) x)
  (fun x _=>norm_fderiv_q_le x) (mem_univ v) (mem_univ w)
 simpa only [Real.norm_eq_abs,one_mul] using h
lemma norm_relativistic_projection_le (u h:Vec) (hu:‖u‖ ≤ 1):‖h-dot u h • u‖ ≤ ‖h‖:=by
 have hsq:‖h-dot u h • u‖^2=‖h‖^2-2*(dot u h)^2+(dot u h)^2*‖u‖^2:=by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← dot_eq_inner,
   dot_smul_right,dot_comm h u]
  ring
 have hu2:‖u‖^2 ≤ 1:=by nlinarith [norm_nonneg u]
 have hh:=mul_le_mul_of_nonneg_left hu2 (sq_nonneg (dot u h))
 nlinarith [norm_nonneg (h-dot u h • u),norm_nonneg h,sq_nonneg (dot u h)]
lemma norm_fderiv_velocity_le (v:Vec):‖fderiv ℝ velocity v‖ ≤ (q v)⁻¹:=by
 apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (q_pos v).le)
 intro h
 rw [fderiv_velocity_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q_pos v))]
 exact mul_le_mul_of_nonneg_left
  (norm_relativistic_projection_le _ _ (norm_velocity_lt_one v).le)
  (inv_nonneg.mpr (q_pos v).le)
lemma velocity_local_lipschitz (v w:Vec) (hvw:‖w-v‖ ≤ q v/2):‖velocity w-velocity v‖ ≤ (2/q v)*‖w-v‖:=by
  apply (convex_closedBall v (q v/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) x)
    (fun x hx=>?_) (mem_closedBall_self (div_nonneg (q_pos v).le (by norm_num)))
    (by simpa only [mem_closedBall,dist_eq_norm] using hvw)
  have hb:q v/2 ≤ q x:=by
    have h:=q_lipschitz x v
    rw [norm_sub_rev] at h
    have hx':‖x-v‖ ≤ q v/2:=hx
    have hh:=(le_abs_self (q v-q x)).trans h
    linarith
  calc
    _ ≤ (q x)⁻¹:=norm_fderiv_velocity_le x
    _ ≤ (q v/2)⁻¹:=inv_anti₀ (half_pos (q_pos v)) hb
    _ = 2/q v:=by field_simp
lemma continuous_barrier {f:ℝ → ℝ} {a b R C:ℝ} (_hab:a ≤ b) (hf:ContinuousOn f (Icc a b)) (ha:f a < R) (hCR:C < R) (hstop:∀ t ∈ Icc a b,(∀ u ∈ Icc a t,f u ≤ R) → f t ≤ C):∀ t ∈ Icc a b,f t ≤ C:=by
 have hlt:∀ t ∈ Icc a b,f t < R:=by
  intro t ht
  by_contra ht'
  have hRt:R ≤ f t:=le_of_not_gt ht'
  obtain ⟨x,hx,hfx⟩:=intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc_right ht.2)) ⟨ha.le,hRt⟩
  let S:Set ℝ:=Icc a b ∩ f ⁻¹' {R}
  have hS:IsCompact S:=isCompact_Icc.of_isClosed_subset
   (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m,hm,hmin⟩:=hS.exists_isMinOn ⟨x,⟨⟨hx.1,hx.2.trans ht.2⟩,hfx⟩⟩ continuousOn_id
  have hall:∀ u ∈ Icc a m,f u ≤ R:=by
   intro u hu
   by_contra hu'
   have hRu:R < f u:=lt_of_not_ge hu'
   obtain ⟨y,hy,hey⟩:=intermediate_value_Icc hu.1
    (hf.mono (Icc_subset_Icc_right (hu.2.trans hm.1.2))) ⟨ha.le,hRu.le⟩
   have hyS:y ∈ S:=⟨⟨hy.1,hy.2.trans (hu.2.trans hm.1.2)⟩,hey⟩
   have hmu:m ≤ u:=(hmin hyS).trans hy.2
   have he:u=m:=le_antisymm hu.2 hmu
   have hfm:f m=R:=hm.2
   rw [he,hfm] at hRu
   exact (lt_irrefl _ hRu)
  have hb:=hstop m hm.1 hall
  have hfm:f m=R:=hm.2
  rw [hfm] at hb
  exact (not_le_of_gt hCR) hb
 intro t ht
 exact hstop t ht (fun u hu=>(hlt u ⟨hu.1,hu.2.trans ht.2⟩).le)
lemma momentum_stopping {V:ℝ → Vec} {a b ε:ℝ} (hab:a ≤ b) (hV:ContinuousOn V (Icc a b)) (hε:ε < q (V a)/2) (hb:∀ t ∈ Icc a b,(∀ u ∈ Icc a t,q (V a)/2 ≤ q (V u) ∧ q (V u) ≤ 2*q (V a)) → ‖V t-V a‖ ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
 have hband (u:ℝ) (hu:‖V u-V a‖ ≤ q (V a)/2) :
   q (V a)/2 ≤ q (V u) ∧ q (V u) ≤ 2*q (V a):=by
  have h:=(q_lipschitz (V a) (V u)).trans hu
  rw [abs_le] at h
  constructor <;> linarith [q_pos (V a)]
 have hbound:=continuous_barrier hab ((hV.sub continuousOn_const).norm)
  (by simpa only [Pi.sub_apply,sub_self,norm_zero] using (half_pos (q_pos (V a)))) hε
  (fun t ht hu=>hb t ht (fun u hu'=>hband u (hu u hu')))
 intro t ht
 exact ⟨hbound t ht,hband t ((hbound t ht).trans hε.le)⟩
lemma one_le_q (v:Vec):1 ≤ q v:=by
 have:=q_sq v
 have:=q_pos v
 nlinarith [sq_nonneg ‖v‖]
def IncBoot (V:ℝ → Vec) (T M A P L:ℝ):Prop :=
 ∀ (n:ℕ) (a b:ℝ),0 ≤ a → a ≤ b → b ≤ T →
  (∀ t ∈ Icc a b,(2:ℝ)^n/8 ≤ q (V t) ∧ q (V t) ≤ 8*(2:ℝ)^n) →
  ‖V b-V a‖ ≤ M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/(2:ℝ)^n)
lemma IncBoot.stopped_forward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncBoot V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V a)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V a) ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
  obtain ⟨n,hnlo,hnhi⟩:=exists_nat_pow_near (one_le_q (V a)) (by norm_num:(1:ℝ)<2)
  have hn:0 < (2:ℝ)^n:=by positivity
  have hq:q (V a) ≤ 2*(2:ℝ)^n:=by
    rw [pow_succ] at hnhi
    nlinarith
  apply momentum_stopping hab hV hε
  intro t ht htband
  have hta:=ht.1
  have htb:=ht.2
  have hqa:=q_pos (V a)
  have hband:∀ u ∈ Icc a t,(2:ℝ)^n/8 ≤ q (V u) ∧ q (V u) ≤ 8*(2:ℝ)^n:=by
    intro u hu
    have hu':=htband u hu
    constructor <;> nlinarith
  have Ht:=H n a t ha ht.1 (ht.2.trans hb) hband
  have hrat:1/(2:ℝ)^n ≤ 2/q (V a):=by
    apply (div_le_div_iff₀ hn (q_pos (V a))).mpr
    nlinarith
  have hfirst:M*P*Real.sqrt (t-a) ≤ M*P*Real.sqrt (b-a) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (mul_nonneg hM hP)
  have hsecond:A*(t-a)*(P^2*L/(2:ℝ)^n) ≤ 2*A*(b-a)*P^2*L/q (V a):=by
    calc
      _ = (A*(t-a)*P^2*L)*(1/(2:ℝ)^n):=by ring
      _ ≤ (A*(t-a)*P^2*L)*(2/q (V a)) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
      _ ≤ (A*(b-a)*P^2*L)*(2/q (V a)):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) (sq_nonneg P)) hL
      _ = _:=by ring
  exact (Ht.trans (add_le_add hfirst hsecond)).trans hstep
lemma IncBoot.velocity_stopped_forward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncBoot V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V a)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V a) ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ ‖velocity (V t)-velocity (V a)‖ ≤ 2*ε/q (V a) ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
  intro t ht
  have hqa:=q_pos (V a)
  have hs:=H.stopped_forward ha hab hb hV hM hA hP hL hε hstep t ht
  refine ⟨hs.1,?_,hs.2⟩
  calc
    _ ≤ (2/q (V a))*‖V t-V a‖:=velocity_local_lipschitz _ _ (hs.1.trans hε.le)
    _ ≤ (2/q (V a))*ε:=mul_le_mul_of_nonneg_left hs.1 (by positivity)
    _ = _:=by ring
lemma trace_prod_diagonal {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (L:(E × F) →ₗ[ℝ] E × F):LinearMap.trace ℝ (E × F) L=LinearMap.trace ℝ E ((LinearMap.fst ℝ E F).comp (L.comp (LinearMap.inl ℝ E F)))+LinearMap.trace ℝ F ((LinearMap.snd ℝ E F).comp (L.comp (LinearMap.inr ℝ E F))):=by
  have heq:L=(LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L) +
      (LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L):=by
    ext z <;> simp
  calc
    _ = LinearMap.trace ℝ (E × F) ((LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L)) +
        LinearMap.trace ℝ (E × F) ((LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L)):=by
      conv_lhs=>rw [heq,map_add]
    _ = _:=congrArg₂ (·+·)
      (LinearMap.trace_comp_comm' (LinearMap.inl ℝ E F) ((LinearMap.fst ℝ E F).comp L)).symm
      (LinearMap.trace_comp_comm' (LinearMap.inr ℝ E F) ((LinearMap.snd ℝ E F).comp L)).symm
lemma trace_fderiv_eq_divergence {F:Vec → Vec} {x:Vec} (hF:DifferentiableAt ℝ F x):LinearMap.trace ℝ Vec (fderiv ℝ F x).toLinearMap=divergence F x:=by
 rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
 unfold Matrix.trace divergence spatialPartial
 apply Finset.sum_congr rfl
 intro i _
 have hd:=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
 have hd':fderiv ℝ (fun y=>F y i) x=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).comp (fderiv ℝ F x):=hd.fderiv
 rw [hd']
 simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,
  OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
  EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
  ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_coe,PiLp.proj_apply]
 rfl
def lorentzPhase (E B:Vec → Vec) (z:Phase):Phase :=
 (velocity z.2,E z.1+cross (velocity z.2) (B z.1))
lemma trace_lorentzPhase {E B:Vec → Vec} (hE:Differentiable ℝ E) (hB:Differentiable ℝ B) (z:Phase):LinearMap.trace ℝ Phase (fderiv ℝ (lorentzPhase E B) z).toLinearMap=0:=by
 have hF:DifferentiableAt ℝ (lorentzPhase E B) z:=by
  exact (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
   (((hE z.1).comp z differentiableAt_fst).add
    ((contDiff_cross.differentiable (by simp:(1:ℕ∞ω) ≠ 0) _).comp z
     ((contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
      ((hB z.1).comp z differentiableAt_fst))))
 let D:=fderiv ℝ (lorentzPhase E B) z
 have hleft:(LinearMap.fst ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inl ℝ Vec Vec))=0:=by
  have hd:=hF.hasFDerivAt.fst.comp (f:=fun x:Vec=>(x,z.2)) z.1
   ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hc:HasFDerivAt (fun _:Vec=>velocity z.2) (0:Vec →L[ℝ] Vec) z.1:=hasFDerivAt_const _ _
  have hh:=hd.unique hc
  exact congrArg ContinuousLinearMap.toLinearMap hh
 have hright:(LinearMap.snd ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inr ℝ Vec Vec)) =
   (fderiv ℝ (fun v=>E z.1+cross (velocity v) (B z.1)) z.2).toLinearMap:=by
  have hd:=hF.hasFDerivAt.snd.comp (f:=fun v:Vec=>(z.1,v)) z.2
   ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  exact congrArg ContinuousLinearMap.toLinearMap hd.fderiv.symm
 rw [trace_prod_diagonal,hleft,hright,map_zero,zero_add,
  trace_fderiv_eq_divergence ((contDiff_lorentz (E z.1) (B z.1)).differentiable
   (by simp:(1:ℕ∞ω) ≠ 0) z.2)]
 exact divergence_lorentz z.2 (E z.1) (B z.1)
lemma exists_bounded_ode_on_Icc {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] {f:ℝ × H → H} {a b t₀ L:ℝ} (hab:a ≤ b) (ht₀:t₀ ∈ Icc a b) (hL:0 ≤ L) (hf:ContDiffOn ℝ 1 f (Icc a b ×ˢ (univ:Set H))) (hb:∀ t ∈ Icc a b,∀ z,‖f (t,z)‖ ≤ L) (z₀:H):∃ α:ℝ → H,α t₀=z₀ ∧ ∀ t ∈ Icc a b,HasDerivWithinAt α (f (t,α t)) (Icc a b) t:=by
  let R:ℝ≥0:=⟨L*(b-a),mul_nonneg hL (sub_nonneg.mpr hab)⟩
  have hsub:Icc a b ×ˢ closedBall z₀ (R:ℝ) ⊆ Icc a b ×ˢ (univ:Set H) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩:=(hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_closedBall z₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall z₀ (R:ℝ)))
  have hpic:IsPicardLindelof (fun t z=>f (t,z)) ⟨t₀,ht₀⟩ z₀ R 0 ⟨L,hL⟩ K:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z) ∈ Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w) ∈ Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht=>⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L*max (b-t₀) (t₀-a) ≤ (R:ℝ)-0
      simp only [sub_zero]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])) hL
  exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
def cutLorentz (E B:Field) (χ:Vec → ℝ) (p:ℝ × Phase):Phase :=
 (velocity p.2.2,χ p.2.1 • (E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))))
lemma IncBoot.reflect {V:ℝ → Vec} {T M A P L:ℝ} (H:IncBoot V T M A P L):IncBoot (fun t=>V (T-t)) T M A P L:=by
 intro n a b ha hab hb hband
 have h:=H n (T-b) (T-a) (by linarith) (by linarith) (by linarith)
  (by
   intro t ht
   have hh:=hband (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
   simpa only [sub_sub_cancel] using hh)
 have he:T-(T-a)=a:=by ring
 have he':T-(T-b)=b:=by ring
 have hd:(T-a)-(T-b)=b-a:=by ring
 simpa only [he,he',hd,norm_sub_rev] using h
lemma IncBoot.velocity_stopped_backward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncBoot V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V b)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V b) ≤ ε):∀ t ∈ Icc a b,‖V t-V b‖ ≤ ε ∧ ‖velocity (V t)-velocity (V b)‖ ≤ 2*ε/q (V b) ∧ q (V b)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V b):=by
 have he:T-(T-b)=b:=by ring
 have hd:(T-a)-(T-b)=b-a:=by ring
 have hcont:ContinuousOn (fun t=>V (T-t)) (Icc (T-b) (T-a)) :=
  hV.comp (continuous_const.sub continuous_id).continuousOn
   (fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩)
 have hh:=H.reflect.velocity_stopped_forward (a:=T-b) (b:=T-a)
  (by linarith) (by linarith) (by linarith) hcont hM hA hP hL
  (by simpa only [he] using hε) (by simpa only [he,hd] using hstep)
 intro t ht
 have hht:=hh (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have het:T-(T-t)=t:=by ring
 simpa only [he,het] using hht
lemma stopping_modulus_mono {M A P L q l l':ℝ} (hM:0≤M) (hA:0≤A) (hP:0≤P) (hL:0≤L) (hq:0≤q) (hll:l≤l'):M*P*Real.sqrt l+2*A*l*P^2*L/q ≤ M*P*Real.sqrt l'+2*A*l'*P^2*L/q:=by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hll) (mul_nonneg hM hP)
  · apply div_le_div_of_nonneg_right _ hq
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hll (by positivity))
        (sq_nonneg P)) hL
lemma IncBoot.velocity_stopped_about {V:ℝ → Vec} {T M A P L a b r ε:ℝ} (H:IncBoot V T M A P L) (ha:0 ≤ a) (hb:b ≤ T) (hr:r ∈ Icc a b) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V r)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V r) ≤ ε):∀ t ∈ Icc a b,‖V t-V r‖ ≤ ε ∧ ‖velocity (V t)-velocity (V r)‖ ≤ 2*ε/q (V r) ∧ q (V r)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V r):=by
  intro t ht
  by_cases htr:r≤t
  · apply H.velocity_stopped_forward (ha.trans hr.1) hr.2 hb
      (hV.mono (Icc_subset_Icc hr.1 le_rfl)) hM hA hP hL hε
      ((stopping_modulus_mono hM hA hP hL (q_pos (V r)).le (by linarith [hr.1])).trans hstep)
      t ⟨htr,ht.2⟩
  · apply H.velocity_stopped_backward ha hr.1 (hr.2.trans hb)
      (hV.mono (Icc_subset_Icc le_rfl hr.2)) hM hA hP hL hε
      ((stopping_modulus_mono hM hA hP hL (q_pos (V r)).le (by linarith [hr.2])).trans hstep)
      t ⟨ht.1,le_of_not_ge htr⟩
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma det_time_triangular (L:(ℝ × E) →ₗ[ℝ] (ℝ × E)) (hL:(LinearMap.fst ℝ ℝ E).comp L=LinearMap.fst ℝ ℝ E):L.det=((LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))).det:=by
  classical
  let b:=Module.Basis.singleton Unit ℝ
  let c:=Module.finBasis ℝ E
  let C:=(LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inl ℝ ℝ E))
  let D:=(LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))
  have hf (z:ℝ × E):(L z).1=z.1:=LinearMap.congr_fun hL z
  have hm:LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b c C) (LinearMap.toMatrix c c D):=by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix,b,hf]
    · simp [LinearMap.toMatrix,b,hf]
    · simp [LinearMap.toMatrix,C]
    · simp [LinearMap.toMatrix,D]
  rw [← LinearMap.det_toMatrix (b.prod c),hm,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one,one_mul,LinearMap.det_toMatrix]
end
def lFld (E B:Field) (z:ℝ × Phase):Phase :=
 lorentzPhase (fun x=>E (z.1,x)) (fun x=>B (z.1,x)) z.2
abbrev Sphere:=sphere (0:Vec) 1
abbrev sphM:Measure Sphere:=(volume:Measure Vec).toSphere
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def spaceDerivative (f:ℝ × E → E) (z:ℝ × E):E →L[ℝ] E :=
 fderiv ℝ (fun x=>f (z.1,x)) z.2
lemma hasFDerivAt_time_slice {f:ℝ × E → E} {T:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) {t:ℝ} (ht:t ∈ Icc 0 T) (x:E):HasFDerivAt (fun y=>f (t,y)) ((fderivWithin ℝ f (Icc 0 T ×ˢ (univ:Set E)) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x:=by
 have hh:=(hf.differentiableOn (by norm_num) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
 exact hh.comp_hasFDerivAt x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  (Filter.Eventually.of_forall (fun _=>⟨ht,mem_univ _⟩))
lemma contDiffOn_spaceDerivative {f:ℝ × E → E} {T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))):ContDiffOn ℝ 1 (spaceDerivative f) (Icc 0 T ×ˢ (univ:Set E)):=by
 have hu:UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ:Set E)) :=
  (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
 have hh:=(hf.fderivWithin hu (m:=1) (by norm_num)).clm_comp
  (contDiffOn_const (c:=ContinuousLinearMap.inr ℝ ℝ E))
 apply hh.congr
 intro z hz
 exact (hasFDerivAt_time_slice (hf.of_le (by norm_num)) hz.1 z.2).fderiv
def wVF (f:ℝ × E → E) (χ:(E →L[ℝ] E) → ℝ) (z:ℝ × (E × (E →L[ℝ] E))):E × (E →L[ℝ] E) :=
 (f (z.1,z.2.1),χ z.2.2 • (spaceDerivative f (z.1,z.2.1)).comp z.2.2)
lemma contDiffOn_withinVariationalField {f:ℝ × E → E} {χ:(E →L[ℝ] E) → ℝ} {T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hχ:ContDiff ℝ 1 χ):ContDiffOn ℝ 1 (wVF f χ) (Icc 0 T ×ˢ (univ:Set (E × (E →L[ℝ] E)))):=by
 have hp:ContDiff ℝ 1 (fun z:ℝ × (E × (E →L[ℝ] E))=>(z.1,z.2.1)) :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun z:ℝ × (E × (E →L[ℝ] E))=>(z.1,z.2.1))
   (Icc 0 T ×ˢ (univ:Set (E × (E →L[ℝ] E)))) (Icc 0 T ×ˢ (univ:Set E)) :=
  fun _ h=>⟨h.1,mem_univ _⟩
 exact ((hf.of_le (by norm_num)).comp hp.contDiffOn hm).prodMk
  (((hχ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).smul
   (((contDiffOn_spaceDerivative hT hf).comp hp.contDiffOn hm).clm_comp
    (contDiff_snd.comp contDiff_snd).contDiffOn))
omit [NormedSpace ℝ E] in
lemma continuousOn_time_label_of_lipschitz {F:Type*} [PseudoMetricSpace F] {α:E → ℝ → F} {J:Set ℝ} {S:Set E} {L:ℝ≥0} (hc:∀ x ∈ S,ContinuousOn (α x) J) (hl:∀ t ∈ J,LipschitzOnWith L (α · t) S):ContinuousOn (fun z:ℝ × E=>α z.2 z.1) (J ×ˢ S):=by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,htime⟩:=Metric.continuousWithinAt_iff.mp (hc z.2 hz.2 z.1 hz.1) (ε/2) (by positivity)
  refine ⟨min δ (ε/(2*((L:ℝ)+1))),lt_min hδ (by positivity),?_⟩
  intro y hy hdist
  have hd₁:dist y.1 z.1 < δ :=
    (le_max_left _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_left _ _))
  have hd₂:dist y.2 z.2 < ε/(2*((L:ℝ)+1)) :=
    (le_max_right _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_right _ _))
  have hx:(L:ℝ)*dist y.2 z.2 < ε/2:=by
    have hh:=(lt_div_iff₀ (show 0 < 2*((L:ℝ)+1) by positivity)).mp hd₂
    nlinarith [dist_nonneg (x:=y.2) (y:=z.2)]
  exact (dist_triangle _ (α z.2 y.1) _).trans_lt
    (add_lt_add_of_le_of_lt ((hl y.1 hy.1).dist_le_mul y.2 hy.2 z.2 hz.2)
      (htime hy.1 hd₁) |>.trans_le (by linarith))
lemma hasStrictFDerivAt_time_flow {f:ℝ × E → E} {α:E → ℝ → E} {A:E → ℝ → (E →L[ℝ] E)} {T r:ℝ} {x₀ x:E} {t:ℝ} (hf:ContinuousOn f (Icc 0 T ×ˢ (univ:Set E))) (hαc:ContinuousOn (fun z:ℝ × E=>α z.2 z.1) (Icc 0 T ×ˢ ball x₀ r)) (hAc:ContinuousOn (fun z:ℝ × E=>A z.2 z.1) (Icc 0 T ×ˢ ball x₀ r)) (hαd:∀ y ∈ ball x₀ r,∀ s ∈ Icc 0 T,HasDerivWithinAt (α y) (f (s,α y s)) (Icc 0 T) s) (hAd:∀ s ∈ Icc 0 T,∀ y ∈ ball x₀ r,HasFDerivAt (α · s) (A y s) y) (ht:t ∈ Ioo 0 T) (hx:x ∈ ball x₀ r):HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x):=by
  have hn:Icc 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (isOpen_ball.mem_nhds hx)
  have hni:Ioo 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hx⟩
  have hfc:ContinuousAt (fun z:ℝ × E=>f (z.1,α z.2 z.1)) (t,x):=by
    apply (hf.comp (continuousOn_fst.prodMk hαc) (fun z hz=>⟨hz.1,mem_univ _⟩)).continuousAt hn
  apply hasStrictFDerivAt_uncurry_coprod (f:=fun s y=>α y s) (u:=(t,x))
    (f₁:=fun s y=>ContinuousLinearMap.toSpanSingleton ℝ (f (s,α y s)))
    (f₂:=fun s y=>A y s)
  · filter_upwards [hni] with z hz
    exact ((hαd z.2 hz.2 z.1 (Ioo_subset_Icc_self hz.1)).hasDerivAt
      (Icc_mem_nhds hz.1.1 hz.1.2)).hasFDerivAt
  · filter_upwards [hn] with z hz
    exact hAd z.1 hz.1 z.2 hz.2
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜:=ℝ) (E:=E)).continuous.continuousAt.comp hfc
  · exact hAc.continuousAt hn
end
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
lemma withinVariationalField_bounded {f:ℝ × E → E} {T L K:ℝ} (hL:0 ≤ L) (hK:0 ≤ K) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hd:∀ t ∈ Icc 0 T,∀ x,‖spaceDerivative f (t,x)‖ ≤ K) (χ:ContDiffBump (0:E →L[ℝ] E)) {t:ℝ} (ht:t ∈ Icc 0 T) (z:E × (E →L[ℝ] E)):‖wVF f χ (t,z)‖ ≤ max L (K*χ.rOut):=by
  change max ‖f (t,z.1)‖ ‖χ z.2 • (spaceDerivative f (t,z.1)).comp z.2‖ ≤ _
  refine max_le ((hb t ht _).trans (le_max_left _ _)) ?_
  by_cases hz:χ z.2=0
  · simp only [hz,zero_smul,norm_zero]
    exact hL.trans (le_max_left _ _)
  have hnorm:‖z.2‖ ≤ χ.rOut:=by
    have hh:z.2 ∈ Metric.ball 0 χ.rOut:=by rwa [← χ.support_eq]
    exact (show ‖z.2‖ < χ.rOut by simpa only [Metric.mem_ball,dist_zero_right] using hh).le
  calc
    _ = χ z.2*‖(spaceDerivative f (t,z.1)).comp z.2‖:=by rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖(spaceDerivative f (t,z.1)).comp z.2‖:=mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖spaceDerivative f (t,z.1)‖*‖z.2‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K*χ.rOut:=mul_le_mul (hd t ht _) hnorm (norm_nonneg _) hK
    _ ≤ _:=le_max_right _ _
lemma exists_within_variational_flow {f:ℝ × E → E} {T L K:ℝ} (hT:0 < T) (hL:0 ≤ L) (hK:0 ≤ K) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hd:∀ t ∈ Icc 0 T,∀ x,‖spaceDerivative f (t,x)‖ ≤ K) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),∃ L':ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ (L*T+1/2)) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith L' (α · t) (closedBall x₀ (1/2:ℝ)) ∧ LipschitzOnWith L' (A · t) (closedBall x₀ (1/2:ℝ)):=by
  let χ:ContDiffBump (0:E →L[ℝ] E) :=
    ⟨Real.exp (K*T)+1,Real.exp (K*T)+2,by positivity,by linarith⟩
  let M:=max L (K*χ.rOut)
  let z₀:E × (E →L[ℝ] E):=(x₀,ContinuousLinearMap.id ℝ E)
  obtain ⟨β,L',hβ,hLip⟩:=exists_bounded_picard_flow hT.le
    (hL.trans (le_max_left L (K*χ.rOut)))
    (contDiffOn_withinVariationalField hT hf χ.contDiff)
    (fun _ ht z=>withinVariationalField_bounded hL hK hb hd χ ht z) z₀
  let α:E → ℝ → E:=fun x t=>(β (x,ContinuousLinearMap.id ℝ E) t).1
  let A:E → ℝ → (E →L[ℝ] E):=fun x t=>(β (x,ContinuousLinearMap.id ℝ E) t).2
  have hmem {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) :
      (x,ContinuousLinearMap.id ℝ E) ∈ closedBall z₀ (1/2:ℝ):=by
    simpa only [z₀,Metric.mem_closedBall,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg:0 ≤ dist x x₀)] using hx
  have hα₀ {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)):α x 0=x :=
    congrArg Prod.fst (hβ _ (hmem hx)).1
  have hA₀ {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)):A x 0=ContinuousLinearMap.id ℝ E :=
    congrArg Prod.snd (hβ _ (hmem hx)).1
  have hαd {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).fst
  have hAd {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      HasDerivWithinAt (A x) (χ (A x t) • (spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).snd
  have hAbound {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      ‖A x t‖ ≤ Real.exp (K*T):=by
    have hh:=norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivWithinAt.continuousOn (fun t ht=>hAd hx ht))
      (fun t ht=>(hAd hx (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (δ:=1) (K:=K) (ε:=0)
      (by rw [hA₀ hx]; exact ContinuousLinearMap.norm_id_le)
      (fun t ht=>by
        rw [norm_smul,Real.norm_of_nonneg χ.nonneg,add_zero]
        calc
          _ ≤ ‖(spaceDerivative f (t,α x t)).comp (A x t)‖:=mul_le_of_le_one_left (norm_nonneg _) χ.le_one
          _ ≤ ‖spaceDerivative f (t,α x t)‖*‖A x t‖:=ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K*‖A x t‖:=mul_le_mul_of_nonneg_right (hd t (Ico_subset_Icc_self ht) _) (norm_nonneg _)) t ht
    rw [gronwallBound_ε0,one_mul,sub_zero] at hh
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
  have hone {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      χ (A x t)=1:=by
    apply χ.one_of_mem_closedBall
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact (hAbound hx ht).trans (by dsimp [χ]; linarith)
  refine ⟨α,A,L',?_,?_⟩
  · intro x hx
    refine ⟨hα₀ hx,hA₀ hx,(fun _ ht=>hαd hx ht),?_,?_⟩
    · intro t ht
      simpa only [hone hx ht,one_smul] using hAd hx ht
    · intro t ht
      have hl:LipschitzOnWith ⟨L,hL⟩ (α x) (Icc 0 T) :=
        (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
          (fun s hs=>hαd hx hs) (fun s _=>by exact_mod_cast hb s (by assumption) (α x s))
      have hh:=hl.dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      rw [hα₀ hx,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
      change dist (α x t) x₀ ≤ L*T+1/2
      exact (dist_triangle _ x _).trans (add_le_add
        (hh.trans (mul_le_mul_of_nonneg_left ht.2 hL)) hx)
  · intro t ht
    constructor
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_left _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_right _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
lemma hasFDerivAt_within_variational_flow {f:ℝ × E → E} {x₀:E} {r R T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) {α:E → ℝ → E} {A:E → ℝ → (E →L[ℝ] E)} {L:ℝ≥0} (hsol:∀ x ∈ closedBall x₀ r,α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ R) (hLip:∀ t ∈ Icc 0 T,LipschitzOnWith L (α · t) (closedBall x₀ r)) {x:E} (hx:x ∈ ball x₀ r) {t:ℝ} (ht:t ∈ Icc 0 T):HasFDerivAt (fun y=>α y t) (A x t) x:=by
  have hx':=ball_subset_closedBall hx
  have hdf:=contDiffOn_spaceDerivative hT hf
  have hsub:Icc 0 T ×ˢ closedBall x₀ R ⊆ Icc 0 T ×ˢ (univ:Set E) :=
    prod_mono Subset.rfl (subset_univ _)
  obtain ⟨LD,hLD⟩:=(hdf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ R)) (isCompact_Icc.prod (isCompact_closedBall x₀ R))
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ R)).bddAbove_image
    (hdf.continuousOn.mono hsub).norm
  have hLDslice (s:ℝ) (hs:s ∈ Icc 0 T) :
      LipschitzOnWith LD (spaceDerivative f ∘ (fun x=>(s,x))) (closedBall x₀ R):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Function.comp_apply,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)]
      using hLD.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
  let K:=max 1 M
  have hK:0 < K:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C:ℝ:=((LD:ℝ)*(L:ℝ)^2)/K*(Real.exp (K*t)-1)
  have hC:0 ≤ C:=by
    dsimp [C]
    exact mul_nonneg (div_nonneg (mul_nonneg LD.2 (sq_nonneg _)) hK.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hK.le ht.1)))
  apply hasFDerivAt_of_quadratic_bound hC
  filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
  have hxs:=hsol x hx'
  have hys:=hsol y hy
  have hdα (z:E) (hz:z ∈ closedBall x₀ r) (s:ℝ) (hs:s ∈ Ico 0 T) :
      HasDerivWithinAt (α z) (f (s,α z s)) (Ici s) s :=
    ((hsol z hz).2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hdA (s:ℝ) (hs:s ∈ Ico 0 T) :
      HasDerivWithinAt (A x) ((spaceDerivative f (s,α x s)).comp (A x s)) (Ici s) s :=
    (hxs.2.2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hb:=variational_remainder_bound (f:=fun t x=>f (t,x))
    (D:=fun s=>spaceDerivative f (s,α x s))
    (HasDerivWithinAt.continuousOn hxs.2.2.1)
    (HasDerivWithinAt.continuousOn hys.2.2.1)
    (HasDerivWithinAt.continuousOn hxs.2.2.2.1)
    (hdα x hx') (hdα y hy) hdA
    (v:=y-x) (K:=K) (ε:=(LD:ℝ)*(L:ℝ)^2*‖y-x‖^2)
    (by simp [hxs.1,hys.1,hxs.2.1])
    (fun s hs=>(hM ⟨(s,α x s),⟨Ico_subset_Icc_self hs,hxs.2.2.2.2 s (Ico_subset_Icc_self hs)⟩,rfl⟩).trans (le_max_right _ _))
    (fun s hs=>?_)
  · have hb':=hb t ht
    apply hb'.trans_eq
    rw [gronwallBound_of_K_ne_0 hK.ne']
    dsimp [C]
    ring_nf
  · have hTaylor:=taylor_bound_lipschitz_derivative
      (convex_closedBall x₀ R)
      (fun z _=>(hasFDerivAt_time_slice (hf.of_le (by norm_num)) (Ico_subset_Icc_self hs) z).differentiableAt)
      (hLDslice s (Ico_subset_Icc_self hs)) (hxs.2.2.2.2 s (Ico_subset_Icc_self hs)) (hys.2.2.2.2 s (Ico_subset_Icc_self hs))
    apply hTaylor.trans
    have hn:=(hLip s (Ico_subset_Icc_self hs)).norm_sub_le hy hx'
    have hsq:‖α y s-α x s‖^2 ≤ ((L:ℝ)*‖y-x‖)^2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _)) |>.mpr hn
    calc
      _ ≤ (LD:ℝ)*((L:ℝ)*‖y-x‖)^2:=mul_le_mul_of_nonneg_left hsq LD.2
      _ = _:=by ring
lemma flow_injOn_of_within_ode {f:ℝ × E → E} {x₀:E} {r R T:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) {α:E → ℝ → E} (hinit:∀ x ∈ closedBall x₀ r,α x 0=x) (hder:∀ x ∈ closedBall x₀ r,∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) (hrange:∀ x ∈ closedBall x₀ r,∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ R) {t:ℝ} (ht:t ∈ Icc 0 T):Set.InjOn (fun x=>α x t) (closedBall x₀ r):=by
 obtain ⟨K,hK⟩:=(hf.mono (prod_mono Subset.rfl (subset_univ (closedBall x₀ R)))).exists_lipschitzOnWith
  (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall x₀ R))
  (isCompact_Icc.prod (isCompact_closedBall x₀ R))
 have hKslice (s:ℝ) (hs:s ∈ Icc 0 T) :
   LipschitzOnWith K (fun x=>f (s,x)) (closedBall x₀ R):=by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)]
   using hK.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
 have hsub:Icc 0 t ⊆ Icc 0 T:=Icc_subset_Icc le_rfl ht.2
 have hd (x:E) (hx:x ∈ closedBall x₀ r) (s:ℝ) (hs:s ∈ Ioc 0 t) :
   HasDerivWithinAt (α x) (f (s,α x s)) (Iic s) s :=
  ((hder x hx s (hsub (Ioc_subset_Icc_self hs))).mono hsub).mono_of_mem_nhdsWithin
   (Icc_mem_nhdsLE_of_mem hs)
 intro x hx y hy heq
 have hu:=ODE_solution_unique_of_mem_Icc_left
  (v:=fun s x=>f (s,x)) (s:=fun _=>closedBall x₀ R)
  (fun s hs=>hKslice s (hsub (Ioc_subset_Icc_self hs)))
  ((HasDerivWithinAt.continuousOn (hder x hx)).mono hsub) (hd x hx)
  (fun s hs=>hrange x hx s (hsub (Ioc_subset_Icc_self hs)))
  ((HasDerivWithinAt.continuousOn (hder y hy)).mono hsub) (hd y hy)
  (fun s hs=>hrange y hy s (hsub (Ioc_subset_Icc_self hs))) heq (show 0 ∈ Icc 0 t from ⟨le_rfl,ht.1⟩)
 simpa [hinit x hx,hinit y hy] using hu
lemma exists_bounded_within_variational_flow {f:ℝ × E → E} {T L:ℝ} (hT:0 < T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),∃ L':ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ (L*T+1/2)) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith L' (α · t) (closedBall x₀ (1/2:ℝ)) ∧ LipschitzOnWith L' (A · t) (closedBall x₀ (1/2:ℝ)):=by
  let χ:ContDiffBump x₀:=⟨L*T+1,L*T+2,by positivity,by linarith⟩
  let g:ℝ × E → E:=fun z=>χ z.2 • f z
  have hg:ContDiffOn ℝ 2 g (Icc 0 T ×ˢ (univ:Set E)) :=
    (χ.contDiff.comp contDiff_snd).contDiffOn.smul hf
  have hgb (t:ℝ) (ht:t ∈ Icc 0 T) (x:E):‖g (t,x)‖ ≤ L:=by
    change ‖χ x • f (t,x)‖ ≤ L
    rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hb t ht x)
  obtain ⟨K,hK⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((contDiffOn_spaceDerivative hT hg).continuousOn.mono
      (prod_mono Subset.rfl (subset_univ _))).norm
  have hd (t:ℝ) (ht:t ∈ Icc 0 T) (x:E):‖spaceDerivative g (t,x)‖ ≤ max 0 K:=by
    by_cases hx:x ∈ closedBall x₀ χ.rOut
    · exact (hK ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right _ _)
    have he:(fun y=>g (t,y)) =ᶠ[𝓝 x] 0:=by
      have hn:x ∉ tsupport (χ:E → ℝ):=by rwa [χ.tsupport_eq]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      change χ y • f (t,y)=0
      simp only [hy,Pi.zero_apply,zero_smul]
    have hzero:spaceDerivative g (t,x)=0:=by
      change fderiv ℝ (fun y=>g (t,y)) x=0
      rw [he.fderiv_eq]
      simp
    rw [hzero,norm_zero]
    exact le_max_left _ _
  obtain ⟨α,A,L',hsol,hLip⟩:=exists_within_variational_flow hT hL
    (le_max_left 0 K) hg hgb hd x₀
  have hlocal {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      (fun y=>g (t,y)) =ᶠ[𝓝 (α x t)] (fun y=>f (t,y)):=by
    have hm:α x t ∈ ball x₀ χ.rIn:=by
      have hh:=(hsol x hx).2.2.2.2 t ht
      change dist (α x t) x₀ < L*T+1
      change dist (α x t) x₀ ≤ L*T+1/2 at hh
      linarith
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hm] with y hy
    change χ y • f (t,y)=f (t,y)
    rw [hy]
    exact one_smul ℝ (f (t,y))
  refine ⟨α,A,L',?_,hLip⟩
  intro x hx
  have hh:=hsol x hx
  refine ⟨hh.1,hh.2.1,?_,?_,hh.2.2.2.2⟩
  · intro t ht
    simpa only [(hlocal hx ht).eq_of_nhds] using hh.2.2.1 t ht
  · intro t ht
    have he:spaceDerivative g (t,α x t)=spaceDerivative f (t,α x t) :=
      (hlocal hx ht).fderiv_eq
    simpa only [he] using hh.2.2.2.1 t ht
lemma exists_bounded_within_volume_flow_joint {f:ℝ × E → E} {T L:ℝ} (hT:0 < T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hdiv:∀ t ∈ Icc 0 T,∀ x,LinearMap.trace ℝ E (spaceDerivative f (t,x)).toLinearMap=0) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),(∀ x ∈ ball x₀ (1/2:ℝ),α x 0=x ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (fun y=>α y t) (A x t) x) ∧ (∀ t ∈ Icc 0 T,(A x t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x)) ∧ ∀ t ∈ Icc 0 T,Set.InjOn (fun x=>α x t) (ball x₀ (1/2:ℝ)):=by
  obtain ⟨α,A,L',hsol,hLip⟩:=exists_bounded_within_variational_flow hT hL hf hb x₀
  have hαc:=continuousOn_time_label_of_lipschitz (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.1) (fun t ht=>(hLip t ht).1)
  have hAc:=continuousOn_time_label_of_lipschitz (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.2.1) (fun t ht=>(hLip t ht).2)
  have hAd:∀ t ∈ Icc 0 T,∀ x ∈ ball x₀ (1/2:ℝ),HasFDerivAt (α · t) (A x t) x :=
    fun _ ht _ hx=>hasFDerivAt_within_variational_flow hT hf hsol (fun t ht=>(hLip t ht).1) hx ht
  refine ⟨α,A,?_,?_⟩
  · intro x hx
    have hh:=hsol x (ball_subset_closedBall hx)
    refine ⟨hh.1,hh.2.2.1,(fun t ht=>hAd t ht x hx),?_,?_⟩
    · exact determinant_clm_eq_one_of_trace_zero hT.le
        (HasDerivWithinAt.continuousOn hh.2.2.2.1) hh.2.1
        (fun t ht=>(hh.2.2.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (fun t ht=>hdiv t (Ioo_subset_Icc_self ht) _)
    · intro t ht
      exact hasStrictFDerivAt_time_flow hf.continuousOn
        (hαc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (hAc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (fun y hy=>(hsol y (ball_subset_closedBall hy)).2.2.1) hAd ht hx
  · intro t ht
    exact (flow_injOn_of_within_ode (hf.of_le (by norm_num))
      (fun x hx=>(hsol x hx).1) (fun x hx=>(hsol x hx).2.2.1)
      (fun x hx=>(hsol x hx).2.2.2.2) ht).mono ball_subset_closedBall
end
lemma cutLorentz_regular_slab {E B:Field} {χ:Vec → ℝ} {T:ℝ} (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (hχ:ContDiff ℝ 2 χ):ContDiffOn ℝ 2 (cutLorentz E B χ) (Icc 0 T ×ˢ (univ:Set Phase)):=by
 have hx:ContDiff ℝ 2 (fun p:ℝ × Phase=>(p.1,p.2.1)) :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun p:ℝ × Phase=>(p.1,p.2.1))
   (Icc 0 T ×ˢ (univ:Set Phase)) (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ hp=>⟨hp.1,mem_univ _⟩
 have hu:ContDiff ℝ 2 (fun p:ℝ × Phase=>velocity p.2.2) :=
  contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
 exact hu.contDiffOn.prodMk
  ((hχ.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.smul
   ((hE.comp hx.contDiffOn hm).add
    (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm))
     (mapsTo_univ _ _))))
lemma cutLorentz_bounded_slab {E B:Field} {T:ℝ} (_hT:0 ≤ T) {x₀:Vec} (hE:ContinuousOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContinuousOn B (Icc 0 T ×ˢ (univ:Set Vec))) (χ:ContDiffBump x₀):∃ L:ℝ,0 ≤ L ∧ ∀ t ∈ Icc 0 T,∀ z,‖cutLorentz E B χ (t,z)‖ ≤ L:=by
  have hsub:Icc 0 T ×ˢ closedBall x₀ χ.rOut ⊆ (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ hp=>⟨hp.1,mem_univ _⟩
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((hE.norm.add hB.norm).mono hsub)
  refine ⟨max 1 M,(zero_le_one.trans (le_max_left _ _)),?_⟩
  intro t ht z
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_velocity_lt_one z.2).le.trans (le_max_left _ _)
  change ‖χ z.1 • (E (t,z.1)+cross (velocity z.2) (B (t,z.1)))‖ ≤ max 1 M
  by_cases hχ:χ z.1=0
  · simp only [hχ,zero_smul,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  have hz:z.1 ∈ closedBall x₀ χ.rOut:=ball_subset_closedBall (by
    rw [← χ.support_eq]
    exact hχ)
  calc
    _ = χ z.1*‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖:=by
      rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖ :=
      mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖E (t,z.1)‖+‖B (t,z.1)‖:=by
      have hc:‖cross (velocity z.2) (B (t,z.1))‖ ≤ ‖B (t,z.1)‖ :=
        (norm_cross_le (velocity z.2) (B (t,z.1))).trans
          (mul_le_of_le_one_left (norm_nonneg (B (t,z.1))) (norm_velocity_lt_one z.2).le)
      exact (norm_add_le (E (t,z.1)) (cross (velocity z.2) (B (t,z.1)))).trans
        (add_le_add le_rfl hc)
    _ ≤ M:=hM ⟨(t,z.1),⟨ht,hz⟩,rfl⟩
    _ ≤ _:=le_max_right _ _
lemma cross_smul_right (a b:Vec) (c:ℝ):cross a (c • b)=c • cross a b:=by
 ext i
 fin_cases i <;> simp [cross] <;> ring_nf
lemma cutLorentz_eq_lorentzPhase (E B:Field) (χ:Vec → ℝ) (t:ℝ):(fun z=>cutLorentz E B χ (t,z))=lorentzPhase (fun x=>χ x • E (t,x)) (fun x=>χ x • B (t,x)):=by
 ext z:1
 simp only [cutLorentz,lorentzPhase,cross_smul_right,smul_add]
lemma trace_cutLorentz_slab {E B:Field} {χ:Vec → ℝ} {T:ℝ} (hE:ContDiffOn ℝ 1 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 1 B (Icc 0 T ×ˢ (univ:Set Vec))) (hχ:ContDiff ℝ 1 χ) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):LinearMap.trace ℝ Phase (spaceDerivative (cutLorentz E B χ) (t,z)).toLinearMap=0:=by
 rw [spaceDerivative,cutLorentz_eq_lorentzPhase]
 exact trace_lorentzPhase
  ((hχ.differentiable (by norm_num)).smul (fun x=>(hasFDerivAt_time_slice hE ht x).differentiableAt))
  ((hχ.differentiable (by norm_num)).smul (fun x=>(hasFDerivAt_time_slice hB ht x).differentiableAt)) z
lemma exists_finite_lorentz_within_volume_flow {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase):∃ α:Phase → ℝ → Phase,∃ A:Phase → ℝ → (Phase →L[ℝ] Phase),(∀ z ∈ ball z₀ (1/2:ℝ),α z 0=z ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α z) (lFld E B (t,α z t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (fun y=>α y t) (A z t) z) ∧ (∀ t ∈ Icc 0 T,(A z t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (lFld E B (t,α z t))).coprod (A z t)) (t,z)) ∧ ∀ t ∈ Icc 0 T,Set.InjOn (fun z=>α z t) (ball z₀ (1/2:ℝ)):=by
  let χ:ContDiffBump z₀.1:=⟨T+1,T+2,by linarith,by linarith⟩
  obtain ⟨L,hL,hbound⟩:=cutLorentz_bounded_slab hT.le hE.continuousOn hB.continuousOn χ
  obtain ⟨α,A,hsol,hinj⟩:=exists_bounded_within_volume_flow_joint hT hL
    (cutLorentz_regular_slab hE hB χ.contDiff) hbound
    (fun _ ht z=>trace_cutLorentz_slab (hE.of_le (by norm_num)) (hB.of_le (by norm_num)) χ.contDiff ht z) z₀
  have hX {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)) :
      LipschitzOnWith 1 (fun t=>(α z t).1) (Icc 0 T):=by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht=>((hsol z hz).2.1 t ht).fst)
    intro t _
    exact_mod_cast (norm_velocity_lt_one (α z t).2).le
  have hone {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      χ (α z t).1=1:=by
    apply χ.one_of_mem_closedBall
    have hh:=(hX hz).dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    simp only [(hsol z hz).1,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
    have hz':dist z.1 z₀.1 < (1/2:ℝ):=(le_max_left _ _).trans_lt hz
    change dist (α z t).1 z₀.1 ≤ T+1
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have heq {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      cutLorentz E B χ (t,α z t)=lFld E B (t,α z t):=by
    simp only [cutLorentz,lFld,lorentzPhase,hone hz ht,one_smul]
  refine ⟨α,A,?_,hinj⟩
  intro z hz
  refine ⟨(hsol z hz).1,?_,(hsol z hz).2.2.1,(hsol z hz).2.2.2.1,?_⟩
  · intro t ht
    simpa only [heq hz ht] using (hsol z hz).2.1 t ht
  · intro t ht
    simpa only [heq hz (Ioo_subset_Icc_self ht)] using (hsol z hz).2.2.2.2 t ht
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma eqOn_of_within_ode {f:ℝ × E → E} {α β:ℝ → E} {T t₀:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) (hα:∀ t ∈ Icc 0 T,HasDerivWithinAt α (f (t,α t)) (Icc 0 T) t) (hβ:∀ t ∈ Icc 0 T,HasDerivWithinAt β (f (t,β t)) (Icc 0 T) t) (ht₀:t₀ ∈ Icc 0 T) (hinit:α t₀=β t₀):EqOn α β (Icc 0 T):=by
  have hαc:=HasDerivWithinAt.continuousOn hα
  have hβc:=HasDerivWithinAt.continuousOn hβ
  obtain ⟨R,hR⟩:=isCompact_Icc.bddAbove_image (hαc.norm.add hβc.norm)
  have hαR (t:ℝ) (ht:t ∈ Icc 0 T):α t ∈ closedBall (0:E) R:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_right (norm_nonneg (β t))).trans (hR ⟨t,ht,rfl⟩)
  have hβR (t:ℝ) (ht:t ∈ Icc 0 T):β t ∈ closedBall (0:E) R:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_left (norm_nonneg (α t))).trans (hR ⟨t,ht,rfl⟩)
  obtain ⟨K,hK⟩:=(hf.mono (prod_mono Subset.rfl (subset_univ (closedBall (0:E) R)))).exists_lipschitzOnWith
    (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall (0:E) R))
    (isCompact_Icc.prod (isCompact_closedBall (0:E) R))
  have hKslice (t:ℝ) (ht:t ∈ Icc 0 T) :
      LipschitzOnWith K (fun x=>f (t,x)) (closedBall (0:E) R):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)]
      using hK.dist_le_mul (t,x) ⟨ht,hx⟩ (t,y) ⟨ht,hy⟩
  have hl:Icc 0 t₀ ⊆ Icc 0 T:=Icc_subset_Icc le_rfl ht₀.2
  have hr:Icc t₀ T ⊆ Icc 0 T:=Icc_subset_Icc ht₀.1 le_rfl
  have hleft:EqOn α β (Icc 0 t₀) :=
    ODE_solution_unique_of_mem_Icc_left (v:=fun t x=>f (t,x)) (s:=fun _=>closedBall (0:E) R)
      (fun t ht=>hKslice t (hl (Ioc_subset_Icc_self ht))) (hαc.mono hl)
      (fun t ht=>((hα t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht=>hαR t (hl (Ioc_subset_Icc_self ht))) (hβc.mono hl)
      (fun t ht=>((hβ t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht=>hβR t (hl (Ioc_subset_Icc_self ht))) hinit
  have hright:EqOn α β (Icc t₀ T) :=
    ODE_solution_unique_of_mem_Icc_right (v:=fun t x=>f (t,x)) (s:=fun _=>closedBall (0:E) R)
      (fun t ht=>hKslice t (hr (Ico_subset_Icc_self ht))) (hαc.mono hr)
      (fun t ht=>((hα t (hr (Ico_subset_Icc_self ht))).mono hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht=>hαR t (hr (Ico_subset_Icc_self ht))) (hβc.mono hr)
      (fun t ht=>((hβ t (hr (Ico_subset_Icc_self ht))).mono hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht=>hβR t (hr (Ico_subset_Icc_self ht))) hinit
  intro t ht
  rcases le_total t t₀ with h | h
  · exact hleft ⟨ht.1,h⟩
  · exact hright ⟨h,ht.2⟩
end
lemma contDiffOn_lorentzField_slab {E B:Field} {T:ℝ} {k:ℕ∞ω} (hE:ContDiffOn ℝ k E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ k B (Icc 0 T ×ˢ (univ:Set Vec))):ContDiffOn ℝ k (lFld E B) (Icc 0 T ×ˢ (univ:Set Phase)):=by
 have hx:ContDiff ℝ k (fun z:ℝ × Phase=>(z.1,z.2.1)) :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun z:ℝ × Phase=>(z.1,z.2.1))
   (Icc 0 T ×ˢ (univ:Set Phase)) (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ h=>⟨h.1,mem_univ _⟩
 have hu:ContDiff ℝ k (fun z:ℝ × Phase=>velocity z.2.2) :=
  contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
 exact hu.contDiffOn.prodMk ((hE.comp hx.contDiffOn hm).add
  (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm)) (mapsTo_univ _ _)))
lemma exists_lorentz_ode_on_slab {E B:Field} {T t₀:ℝ} (hT:0 ≤ T) (ht₀:t₀ ∈ Icc 0 T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase):∃ α:ℝ → Phase,α t₀=z₀ ∧ ∀ t ∈ Icc 0 T,HasDerivWithinAt α (lFld E B (t,α t)) (Icc 0 T) t:=by
 let χ:ContDiffBump z₀.1:=⟨T+1,T+2,by linarith,by linarith⟩
 obtain ⟨L,hL,hbound⟩:=cutLorentz_bounded_slab hT hE.continuousOn hB.continuousOn χ
 obtain ⟨α,hα₀,hα⟩:=exists_bounded_ode_on_Icc hT ht₀ hL
  ((cutLorentz_regular_slab hE hB χ.contDiff).of_le (by norm_num)) hbound z₀
 have hX:∀ t ∈ Icc 0 T,HasDerivWithinAt (fun r=>(α r).1)
   (velocity (α t).2) (Icc 0 T) t:=fun t ht=>(hα t ht).fst
 have hLip:LipschitzOnWith 1 (fun r=>(α r).1) (Icc 0 T) :=
  (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hX
   (fun t _=>by exact_mod_cast (norm_velocity_lt_one (α t).2).le)
 have hone:∀ t ∈ Icc 0 T,χ (α t).1=1:=by
  intro t ht
  apply χ.one_of_mem_closedBall
  have hdist:=hLip.dist_le_mul t ht t₀ ht₀
  simp only [hα₀,NNReal.coe_one,one_mul] at hdist
  change dist (α t).1 z₀.1 ≤ T+1
  have hd:dist t t₀ ≤ T:=by
   rw [Real.dist_eq,abs_le]
   constructor <;> linarith [ht.1,ht.2,ht₀.1,ht₀.2]
  linarith
 refine ⟨α,hα₀,?_⟩
 intro t ht
 simpa only [cutLorentz,lFld,lorentzPhase,hone t ht,one_smul] using hα t ht
lemma exists_global_lorentz_flow_on_slab {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))):∃ α:Phase → ℝ → Phase,∃ A:Phase → ℝ → (Phase →L[ℝ] Phase),(∀ z,α z 0=z ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α z) (lFld E B (t,α z t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (α · t) (A z t) z) ∧ (∀ t ∈ Icc 0 T,(A z t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (lFld E B (t,α z t))).coprod (A z t)) (t,z)) ∧ ∀ t ∈ Icc 0 T,Function.Bijective (α · t):=by
  choose β D hβ _ using fun z₀=>exists_finite_lorentz_within_volume_flow hT hE hB z₀
  let α:Phase → ℝ → Phase:=fun z=>β z z
  let A:Phase → ℝ → (Phase →L[ℝ] Phase):=fun z=>D z z
  have hmem (z:Phase):z ∈ ball z (1/2:ℝ):=mem_ball_self (by norm_num)
  have hinit (z:Phase):α z 0=z:=(hβ z z (hmem z)).1
  have hder (z:Phase):∀ t ∈ Icc 0 T,
      HasDerivWithinAt (α z) (lFld E B (t,α z t)) (Icc 0 T) t:=(hβ z z (hmem z)).2.1
  have hf:ContDiffOn ℝ 1 (lFld E B) (Icc 0 T ×ˢ (univ:Set Phase)) :=
    contDiffOn_lorentzField_slab (hE.of_le (by norm_num)) (hB.of_le (by norm_num))
  have heq (x y:Phase) (hy:y ∈ ball x (1/2:ℝ)):EqOn (α y) (β x y) (Icc 0 T) :=
    eqOn_of_within_ode hf (hder y) (hβ x y hy).2.1 ⟨le_rfl,hT.le⟩
      ((hinit y).trans (hβ x y hy).1.symm)
  refine ⟨α,A,?_,?_⟩
  · intro z
    refine ⟨hinit z,hder z,?_,(hβ z z (hmem z)).2.2.2.1,?_⟩
    · intro t ht
      apply ((hβ z z (hmem z)).2.2.1 t ht).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds (hmem z)] with y hy
      exact heq z y hy ht
    · intro t ht
      have hh:=(hβ z z (hmem z)).2.2.2.2 t ht
      change HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) _ (t,z)
      apply hh.congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hmem z⟩] with p hp
      exact (heq z p.2 hp.2 (Ioo_subset_Icc_self hp.1)).symm
  · intro t ht
    constructor
    · intro x y he
      have hh:=eqOn_of_within_ode hf (hder x) (hder y) ht he ⟨le_rfl,hT.le⟩
      simpa only [hinit] using hh
    · intro y
      obtain ⟨γ,hγ₀,hγ⟩:=exists_lorentz_ode_on_slab hT.le ht hE hB y
      refine ⟨γ 0,?_⟩
      exact (eqOn_of_within_ode hf (hder (γ 0)) hγ ⟨le_rfl,hT.le⟩ (hinit (γ 0)) ht).trans hγ₀
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def tFD (v:E) (A:E →L[ℝ] E):(ℝ × E) →L[ℝ] (ℝ × E) :=
 (ContinuousLinearMap.fst ℝ ℝ E).prod
  ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A)
lemma timeFlowDerivative_det (v:E) (A:E →L[ℝ] E):(tFD v A).det=A.det:=by
 have hh:=det_time_triangular (tFD v A).toLinearMap (by apply LinearMap.ext; intro p; rfl)
 have he:(LinearMap.snd ℝ ℝ E).comp ((tFD v A).toLinearMap.comp (LinearMap.inr ℝ ℝ E))=A.toLinearMap:=by
  ext x
  simp [tFD]
 rwa [he] at hh
lemma inverse_timeFlowDerivative {v:E} {A:E →L[ℝ] E} (hA:A.det=1):∃ e:(ℝ × E) ≃L[ℝ] (ℝ × E),∃ D:E →L[ℝ] E,(e:(ℝ × E) →L[ℝ] (ℝ × E))=tFD v A ∧ D.det=1 ∧ (ContinuousLinearMap.snd ℝ ℝ E).comp (e.symm:(ℝ × E) →L[ℝ] (ℝ × E))=(ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D:=by
  have hdet:(tFD v A).toLinearMap.det=1:=(timeFlowDerivative_det v A).trans hA
  have hunit:IsUnit (tFD v A).toLinearMap.det:=hdet.symm ▸ isUnit_one
  let e:(ℝ × E) ≃L[ℝ] (ℝ × E):=(LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv
  have he:(e:(ℝ × E) →L[ℝ] (ℝ × E))=tFD v A:=by
    apply ContinuousLinearMap.ext
    intro z
    exact LinearMap.congr_fun (LinearMap.coe_equivOfIsUnitDet hunit) z
  have happ (z:ℝ × E):e z=(z.1,z.1 • v+A z.2):=by
    rw [← ContinuousLinearEquiv.coe_coe,he]
    rfl
  have hfst (z:ℝ × E):(e.symm z).1=z.1:=by
    have hh:=congrArg Prod.fst (e.apply_symm_apply z)
    simpa only [happ] using hh
  let D:E →L[ℝ] E:=(ContinuousLinearMap.snd ℝ ℝ E).comp
    ((e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hD:D.det=1:=by
    have hh:=det_time_triangular (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).toLinearMap (by apply LinearMap.ext; intro z; exact hfst z)
    change (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).det=D.det at hh
    rw [ContinuousLinearEquiv.det_coe_symm,he,timeFlowDerivative_det,hA,inv_one] at hh
    exact hh.symm
  have hi:e.symm (1,v)=(1,0):=by
    apply e.injective
    simp only [e.apply_symm_apply,happ,one_smul,map_zero,add_zero]
  refine ⟨e,D,he,hD,?_⟩
  apply ContinuousLinearMap.ext
  intro p
  change (e.symm p).2=p.1 • (-D v)+D p.2
  have hp:p=p.1 • (1,v)+(0,p.2-p.1 • v):=by
    ext <;> simp
  calc
    (e.symm p).2=(e.symm (p.1 • (1,v)+(0,p.2-p.1 • v))).2:=congrArg (fun z=>(e.symm z).2) hp
    _ = D (p.2-p.1 • v):=by
      rw [map_add,map_smul,hi]
      change p.1 • (0:E)+(e.symm (0,p.2-p.1 • v)).2=D (p.2-p.1 • v)
      rw [smul_zero,zero_add]
      rfl
    _ = p.1 • (-D v)+D p.2:=by simp only [map_sub,map_smul,smul_neg]; abel
omit [FiniteDimensional ℝ E] in
def inversePhase (α:E → ℝ → E) (z:ℝ × E):E:=Function.invFun (α · z.1) z.2
lemma hasStrictFDerivAt_inversePhase {α:E → ℝ → E} {v x:E} {A:E →L[ℝ] E} {T t:ℝ} (hbij:∀ s ∈ Ioo 0 T,Function.Bijective (α · s)) (ht:t ∈ Ioo 0 T) (hA:A.det=1) (hα:HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A) (t,x)):∃ D:E →L[ℝ] E,D.det=1 ∧ HasStrictFDerivAt (inversePhase α) ((ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D) (t,α x t):=by
  obtain ⟨e,D,he,hD,hder⟩:=inverse_timeFlowDerivative hA
  let Φ:ℝ × E → ℝ × E:=fun z=>(z.1,α z.2 z.1)
  have hΦ:HasStrictFDerivAt Φ (e:(ℝ × E) →L[ℝ] (ℝ × E)) (t,x):=by
    rw [he]
    exact hasStrictFDerivAt_fst.prodMk hα
  let Z:=hΦ.localInverse Φ e (t,x)
  have hZ:HasStrictFDerivAt Z (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)) (t,α x t):=hΦ.to_localInverse
  have hEq:(fun z=>(Z z).2) =ᶠ[𝓝 (t,α x t)] inversePhase α:=by
    have htime:∀ᶠ z:ℝ × E in 𝓝 (t,α x t),z.1 ∈ Ioo 0 T :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hΦ.eventually_right_inverse,htime] with z hz hzt
    have hf:(Z z).1=z.1:=by
      have hh:=congrArg Prod.fst hz
      exact hh
    have hy:α (Z z).2 z.1=z.2:=by
      have hh:=congrArg Prod.snd hz
      change α (Z z).2 (Z z).1=z.2 at hh
      rwa [hf] at hh
    apply (hbij z.1 hzt).1
    exact hy.trans (Function.invFun_eq ((hbij z.1 hzt).2 z.2)).symm
  refine ⟨D,hD,?_⟩
  rw [← hder]
  exact hZ.snd.congr_of_eventuallyEq hEq
lemma determinant_retarded_graph {D:E →L[ℝ] E} (hD:D.det=1) (v:E) (ℓ:E →L[ℝ] ℝ):(D.comp ((ContinuousLinearMap.id ℝ E) - (ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ)).det=1 - ℓ v:=by
 have he:(((ContinuousLinearMap.id ℝ E) - (ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ):E →L[ℝ] E).toLinearMap =
   LinearMap.transvection ℓ.toLinearMap (-v):=by
  ext x
  simp [LinearMap.transvection,sub_eq_add_neg]
 change LinearMap.det (D.toLinearMap.comp _)=_
 rw [LinearMap.det_comp,he]
 change D.det*_ = _
 rw [hD,one_mul,LinearMap.transvection.det,map_neg]
 rfl
end
lemma hasStrictFDerivAt_norm_nonzero {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x:F} (hx:x ≠ 0):HasStrictFDerivAt (fun y:F=>‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x:=by
 have hn:‖x‖ ≠ 0:=norm_ne_zero_iff.mpr hx
 have hh:=(Real.hasStrictDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasStrictFDerivAt x
  (hasStrictFDerivAt_norm_sq x)
 have hf:(Real.sqrt ∘ fun y:F=>‖y‖^2)=fun y:F=>‖y‖:=by
  funext y
  exact Real.sqrt_sq (norm_nonneg y)
 rw [hf,Real.sqrt_sq (norm_nonneg x)] at hh
 convert! hh using 1
 apply ContinuousLinearMap.ext
 intro y
 simp only [smul_apply,innerSL_apply_apply,inner_smul_left,
  starRingEnd_apply,star_trivial,smul_eq_mul,two_smul,add_apply]
 ring
lemma norm_coneDirection {x y:Vec} (hxy:x ≠ y):‖‖x-y‖⁻¹ • (x-y)‖=1:=by
 rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀]
 exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
lemma cone_deficit_positive {x y:Vec} (hxy:x ≠ y) (v:Vec):0 < 1 - dot (‖x-y‖⁻¹ • (x-y)) (velocity v):=by
 have hh:=real_inner_le_norm (‖x-y‖⁻¹ • (x-y)) (velocity v)
 rw [norm_coneDirection hxy,one_mul,← dot_eq_inner] at hh
 linarith [norm_velocity_lt_one v]
structure PhaseFlowOn (E B:Field) (T:ℝ) where
  flow:Phase → ℝ → Phase
  differential:Phase → ℝ → (Phase →L[ℝ] Phase)
  initial:∀ z,flow z 0=z
  ode:∀ z t,t ∈ Icc 0 T →
    HasDerivWithinAt (flow z) (lFld E B (t,flow z t)) (Icc 0 T) t
  label:∀ z t,t ∈ Icc 0 T → HasFDerivAt (flow · t) (differential z t) z
  det_one:∀ z t,t ∈ Icc 0 T → (differential z t).det=1
  joint:∀ z t,t ∈ Ioo 0 T → HasStrictFDerivAt (fun p:ℝ × Phase=>flow p.2 p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (lFld E B (t,flow z t))).coprod
        (differential z t)) (t,z)
  bijective:∀ t,t ∈ Icc 0 T → Function.Bijective (flow · t)
lemma exists_phaseFlowOn {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))):Nonempty (PhaseFlowOn E B T):=by
 obtain ⟨α,A,hα,hbij⟩:=exists_global_lorentz_flow_on_slab hT hE hB
 exact ⟨⟨α,A,fun z=>(hα z).1,fun z=>(hα z).2.1,fun z=>(hα z).2.2.1,
  fun z=>(hα z).2.2.2.1,fun z=>(hα z).2.2.2.2,hbij⟩⟩
instance phaseVolume_isAddHaarMeasure:(volume:Measure Phase).IsAddHaarMeasure:=by
 change (volume.prod volume:Measure Phase).IsAddHaarMeasure
 infer_instance
lemma PhaseFlowOn.continuousOn_time {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:Phase):ContinuousOn (F.flow z) (Icc 0 T) :=
 fun t ht=>(F.ode z t ht).continuousWithinAt
structure ReceiverCurve (T:ℝ) where
 atTime:ℝ → Phase
 ode:∀ t ∈ Icc 0 T,HasDerivWithinAt (fun r=>(atTime r).1) (velocity (atTime t).2) (Icc 0 T) t
 cont:ContinuousOn atTime (Icc 0 T)
 force:ℝ → Vec
 ode_snd:∀ t ∈ Icc 0 T,HasDerivWithinAt (fun r=>(atTime r).2) (force t) (Icc 0 T) t
 force_cont:ContinuousOn force (Icc 0 T)
instance {T:ℝ}:CoeFun (ReceiverCurve T) (fun _=>ℝ → Phase):=⟨ReceiverCurve.atTime⟩
def receiverAcceleration {T:ℝ} (z:ReceiverCurve T) (t:ℝ):Vec :=
 fderiv ℝ velocity (z t).2 (z.force t)
lemma ReceiverCurve.velocity_hasDerivAt {T t:ℝ} (z:ReceiverCurve T) (ht:t ∈ Ioo 0 T):
 HasDerivAt (fun r=>velocity (z r).2) (receiverAcceleration z t) t:=by
 have hd:=(z.ode_snd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
 exact ((contDiff_velocity (k:=1)).differentiable one_ne_zero (z t).2).hasFDerivAt.comp_hasDerivAt t hd
lemma ReceiverCurve.timelike {T:ℝ} (z:ReceiverCurve T) (hT:0 ≤ T):∃ c:ℝ≥0,(c:ℝ) < 1 ∧ LipschitzOnWith c (fun t=>(z t).1) (Icc 0 T):=by
 have hc:ContinuousOn (fun t=>‖velocity (z t).2‖) (Icc 0 T) :=
  ((contDiff_velocity (k:=1)).continuous.comp_continuousOn z.cont.snd).norm
 obtain ⟨t₀,ht₀,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
 refine ⟨⟨‖velocity (z t₀).2‖,norm_nonneg _⟩,norm_velocity_lt_one _,?_⟩
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun t ht=>z.ode t ht)
 intro t ht
 exact_mod_cast hmax ht
lemma PhaseFlowOn.timelike {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) (z:Phase):∃ c:ℝ≥0,(c:ℝ) < 1 ∧ LipschitzOnWith c (fun t=>(F.flow z t).1) (Icc 0 T):=by
 have hc:ContinuousOn (fun t=>‖velocity (F.flow z t).2‖) (Icc 0 T) :=
  ((contDiff_velocity (k:=1)).continuous.comp_continuousOn (F.continuousOn_time z).snd).norm
 obtain ⟨t₀,ht₀,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
 refine ⟨⟨‖velocity (F.flow z t₀).2‖,norm_nonneg _⟩,norm_velocity_lt_one _,?_⟩
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
  (fun t ht=>(F.ode z t ht).fst)
 intro t ht
 exact_mod_cast hmax ht
lemma ReceiverCurve.position_contDiffOn {T:ℝ} (z:ReceiverCurve T):ContDiffOn ℝ 1 (fun t=>(z t).1) (Ioo 0 T):=by
 have hd (t:ℝ) (ht:t ∈ Ioo 0 T) :
   HasDerivWithinAt (fun t=>(z t).1) (velocity (z t).2) (Ioo 0 T) t :=
  (z.ode t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
 apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
 refine ⟨fun t ht=>(hd t ht).differentiableWithinAt,?_⟩
 have hc:ContinuousOn (fun t=>velocity (z t).2) (Ioo 0 T) :=
  (contDiff_velocity (k:=1)).continuous.comp_continuousOn (z.cont.snd.mono Ioo_subset_Icc_self)
 exact hc.congr (fun t ht=>(hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
lemma ReceiverCurve.position_hasStrictDerivAt {T t:ℝ} (z:ReceiverCurve T) (ht:t ∈ Ioo 0 T):HasStrictDerivAt (fun r=>(z r).1) (velocity (z t).2) t:=by
 have hc:=(z.position_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)).hasStrictDerivAt (by simp)
 have hd:=((z.ode t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
 rwa [hd] at hc
lemma PhaseFlowOn.position_contDiffOn {E B : Field} {T : ℝ} (F : PhaseFlowOn E B T)
    (z : Phase) : ContDiffOn ℝ 1 (fun t => (F.flow z t).1) (Ioo 0 T) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivWithinAt (fun t => (F.flow z t).1) (velocity (F.flow z t).2) (Ioo 0 T) t :=
    by
      have hx : HasDerivWithinAt (fun t => (F.flow z t).1)
          (velocity (F.flow z t).2) (Icc 0 T) t := (F.ode z t (Ioo_subset_Icc_self ht)).fst
      exact hx.mono Ioo_subset_Icc_self
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
  constructor
  · exact fun t ht => (hd t ht).differentiableWithinAt
  · have hc : ContinuousOn (fun t => velocity (F.flow z t).2) (Ioo 0 T) :=
      ((contDiff_velocity (k := 1)).continuous).comp_continuousOn
        ((F.continuousOn_time z).snd.mono Ioo_subset_Icc_self)
    apply hc.congr
    intro t ht
    exact ((hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
lemma ReceiverCurve.momentum_contDiffOn {T:ℝ} (z:ReceiverCurve T):ContDiffOn ℝ 1 (fun t=>(z t).2) (Ioo 0 T):=by
 have hd (t:ℝ) (ht:t ∈ Ioo 0 T):HasDerivWithinAt (fun t=>(z t).2) (z.force t) (Ioo 0 T) t :=
  (z.ode_snd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
 apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
 refine ⟨fun t ht=>(hd t ht).differentiableWithinAt,?_⟩
 exact (z.force_cont.mono Ioo_subset_Icc_self).congr (fun t ht=>(hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
lemma ReceiverCurve.curve_contDiffOn {T:ℝ} (z:ReceiverCurve T):ContDiffOn ℝ 1 z (Ioo 0 T) :=
 z.position_contDiffOn.prodMk z.momentum_contDiffOn
lemma ReceiverCurve.acceleration_continuousOn_closed {T:ℝ} (z:ReceiverCurve T):ContinuousOn (receiverAcceleration z) (Icc 0 T) :=
 (((contDiff_velocity (k:=1)).continuous_fderiv one_ne_zero).comp_continuousOn z.cont.snd).clm_apply z.force_cont
lemma PhaseFlowOn.flow_inversePhase {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (hs:s ∈ Icc 0 T) (z:Phase):F.flow (inversePhase F.flow (s,z)) s=z :=
 Function.invFun_eq ((F.bijective s hs).2 z)
lemma PhaseFlowOn.inverse_differential {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (hs:s ∈ Ioo 0 T) (z:Phase):∃ D:Phase →L[ℝ] Phase,D.det=1 ∧ HasStrictFDerivAt (inversePhase F.flow) ((ContinuousLinearMap.toSpanSingleton ℝ (-D (lFld E B (s,z)))).coprod D) (s,z):=by
  let y:=Function.invFun (F.flow · s) z
  have hy:F.flow y s=z:=Function.invFun_eq ((F.bijective s (Ioo_subset_Icc_self hs)).2 z)
  have hh:=hasStrictFDerivAt_inversePhase
    (fun r hr=>F.bijective r (Ioo_subset_Icc_self hr)) hs
    (F.det_one y s (Ioo_subset_Icc_self hs)) (F.joint y s hs)
  simpa only [hy] using hh
lemma sphere_norm (n:Sphere):‖n.1‖=1:=by
 simpa only [mem_sphere,dist_zero_right] using n.2
lemma ReceiverCurve.arrival_strictMono {T:ℝ} (z:ReceiverCurve T) (hT:0 ≤ T) (y:Vec):StrictMonoOn (fun t=>t-‖(z t).1-y‖) (Icc 0 T):=by
  obtain ⟨c,hc,hLip⟩:=z.timelike hT
  intro a ha b hb hab
  have hbound:=hLip.dist_le_mul a ha b hb
  rw [dist_eq_norm,Real.dist_eq,abs_of_neg (sub_neg.mpr hab)] at hbound
  have hn:‖(z b).1-y‖ ≤ ‖(z a).1-(z b).1‖+‖(z a).1-y‖:=by
    calc
      _ = ‖((z b).1-(z a).1)+((z a).1-y)‖:=by congr 1; abel
      _ ≤ ‖(z b).1-(z a).1‖+‖(z a).1-y‖:=norm_add_le _ _
      _ = _:=by rw [norm_sub_rev]
  have hp:=mul_pos (sub_pos.mpr hc) (sub_pos.mpr hab)
  nlinarith
def receiverRadialDomain (s T:ℝ):Set Vec:={w | 0 < ‖w‖ ∧ s+‖w‖ < T}
def receiverRadial (z:ℝ → Phase) (s:ℝ) (w:Vec):Vec:=(z (s+‖w‖)).1-w
lemma isOpen_receiverRadialDomain (s T:ℝ):IsOpen (receiverRadialDomain s T) :=
 (isOpen_lt continuous_const continuous_norm).inter
  (isOpen_lt (continuous_const.add continuous_norm) continuous_const)
lemma receiver_time_mem {s T:ℝ} (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):s+‖w‖ ∈ Ioo 0 T:=by
 constructor <;> linarith [hw.1,hw.2]
lemma ReceiverCurve.receiver_injective {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T):InjOn (receiverRadial z s) (receiverRadialDomain s T):=by
 intro a ha b hb hab
 have hta:=Ioo_subset_Icc_self (receiver_time_mem hs.1 ha)
 have htb:=Ioo_subset_Icc_self (receiver_time_mem hs.1 hb)
 let y:=receiverRadial z s a
 have hya:(z (s+‖a‖)).1-y=a:=by dsimp [y,receiverRadial]; abel
 have hyb:(z (s+‖b‖)).1-y=b:=by
  change (z (s+‖b‖)).1-receiverRadial z s a=b
  rw [hab]; unfold receiverRadial; abel
 have he:s+‖a‖=s+‖b‖:=by
  apply (z.arrival_strictMono (hs.1.trans hs.2) y).injOn hta htb
  dsimp only; rw [hya,hyb]; ring
 rw [← hya,← hyb,he]
lemma ReceiverCurve.exists_arrival {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) {y:Vec} (hy:‖(z T).1-y‖ < T-s):∃! t:ℝ,t ∈ Icc s T ∧ t-‖(z t).1-y‖=s:=by
 have hsub:Icc s T ⊆ Icc 0 T:=fun _ ht=>⟨hs.1.trans ht.1,ht.2⟩
 have hc:ContinuousOn (fun t=>t-‖(z t).1-y‖) (Icc s T) :=
  continuousOn_id.sub (((z.cont.mono hsub).fst.sub continuousOn_const).norm)
 have hstart:s-‖(z s).1-y‖ ≤ s:=sub_le_self _ (norm_nonneg _)
 have hend:s ≤ T-‖(z T).1-y‖:=by linarith
 obtain ⟨t,ht,he⟩:=intermediate_value_Icc hs.2 hc ⟨hstart,hend⟩
 refine ⟨t,⟨ht,he⟩,?_⟩
 intro r hr
 apply (z.arrival_strictMono (hs.1.trans hs.2) y).injOn (hsub hr.1) (hsub ht)
 exact hr.2.trans he.symm
lemma ReceiverCurve.receiver_image {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T):receiverRadial z s '' receiverRadialDomain s T=ball (z T).1 (T-s) \ {(z s).1}:=by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    let t:=s+‖w‖
    let y:=receiverRadial z s w
    have ht:t ∈ Ioo 0 T:=receiver_time_mem hs.1 hw
    have hst:s < t:=by dsimp [t]; linarith [hw.1]
    have he:t-‖(z t).1-y‖=s:=by
      have hh:(z t).1-y=w:=by dsimp [y,receiverRadial,t]; abel
      rw [hh]; dsimp [t]; ring
    have hm:=z.arrival_strictMono (hs.1.trans hs.2) y
    constructor
    · have hh:=hm (Ioo_subset_Icc_self ht) ⟨hs.1.trans hs.2,le_rfl⟩ ht.2
      dsimp only at hh; rw [he] at hh; rw [mem_ball,dist_eq_norm,norm_sub_rev]; linarith
    · intro hh
      change y=(z s).1 at hh
      have hh':=hm hs (Ioo_subset_Icc_self ht) hst
      dsimp only at hh'; rw [he,hh,sub_self,norm_zero,sub_zero] at hh'
      exact (lt_irrefl s) hh'
  · rintro ⟨hy,hn⟩
    have hy':‖(z T).1-y‖ < T-s:=by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
    obtain ⟨t,⟨ht,he⟩,_⟩:=z.exists_arrival hs hy'
    have hst:s < t:=by
      by_contra h
      have ht':t=s:=le_antisymm (le_of_not_gt h) ht.1
      rw [ht'] at he
      have hh:‖(z s).1-y‖=0:=by linarith
      exact hn (sub_eq_zero.mp (norm_eq_zero.mp hh)).symm
    have htT:t < T:=by
      by_contra h
      have ht':t=T:=le_antisymm ht.2 (le_of_not_gt h)
      rw [ht'] at he; linarith
    let w:=(z t).1-y
    have hw:s+‖w‖=t:=by dsimp [w]; linarith
    refine ⟨w,⟨by dsimp [w]; linarith,by rw [hw]; exact htT⟩,?_⟩
    unfold receiverRadial; rw [hw]; dsimp [w]; abel
lemma ReceiverCurve.receiver_differential {T s:ℝ} (z:ReceiverCurve T) (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):HasFDerivAt (receiverRadial z s) ((ContinuousLinearMap.toSpanSingleton ℝ (velocity (z (s+‖w‖)).2)).comp (innerSL ℝ (‖w‖⁻¹ • w)) - ContinuousLinearMap.id ℝ Vec) w:=by
 have ht:=receiver_time_mem hs hw
 have hX:HasDerivAt (fun t=>(z t).1) (velocity (z (s+‖w‖)).2) (s+‖w‖) :=
  (z.ode _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
 have hn:=(hasStrictFDerivAt_norm_nonzero (norm_ne_zero_iff.mp (ne_of_gt hw.1))).hasFDerivAt
 convert! (hX.hasFDerivAt.comp w (hn.const_add s)).sub (hasFDerivAt_id w) using 1
lemma ReceiverCurve.receiver_jacobian {T s:ℝ} (z:ReceiverCurve T) (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):|(fderiv ℝ (receiverRadial z s) w).det|=1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2):=by
 rw [(z.receiver_differential hs hw).fderiv]
 let v:=velocity (z (s+‖w‖)).2
 let ℓ:=innerSL ℝ (‖w‖⁻¹ • w)
 have hd:=determinant_retarded_graph (D:=ContinuousLinearMap.id ℝ Vec) (by exact LinearMap.det_id) v ℓ
 simp only [ContinuousLinearMap.id_comp] at hd
 have he:(ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ - ContinuousLinearMap.id ℝ Vec =
   -((ContinuousLinearMap.id ℝ Vec) - (ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ):=by abel
 have hneg (A:Vec →L[ℝ] Vec):|(-A).det|=|A.det|:=by
  change |LinearMap.det (-A.toLinearMap)|=|LinearMap.det A.toLinearMap|
  rw [← neg_one_smul ℝ A.toLinearMap,LinearMap.det_smul,abs_mul,abs_pow]; norm_num
 change |((ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ - ContinuousLinearMap.id ℝ Vec).det|=_
 rw [he,hneg,hd]
 change |1 - inner ℝ (‖w‖⁻¹ • w) v|=_
 rw [← dot_eq_inner,abs_of_pos]
 apply cone_denom_pos
 simpa only [sub_zero] using norm_coneDirection (x:=w) (y:=0) (norm_ne_zero_iff.mp (ne_of_gt hw.1))
def VlasovOn (f:Particle) (E B:Field) (T:ℝ):Prop :=
 ∀ t ∈ Ioo 0 T,∀ x v,
  deriv (fun r=>f (r,x,v)) t +
   (∑ i:Fin 3,velocity v i*spatialPartial (fun y=>f (t,y,v)) x i) +
   (∑ i:Fin 3,(E (t,x)+cross (velocity v) (B (t,x))) i *
    spatialPartial (fun w=>f (t,x,w)) v i)=0
structure TransportPrefix (s:Solution) (T:ℝ):Prop where
 f_smooth:ContDiffOn ℝ 1 s.f (Icc 0 T ×ˢ (univ:Set Phase))
 E_smooth:ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ:Set Vec))
 B_smooth:ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ:Set Vec))
 nonnegative:∀ t ∈ Icc 0 T,∀ z,0 ≤ s.f (t,z)
 compact:∃ K:Set Phase,IsCompact K ∧ ∀ t ∈ Icc 0 T,tsupport (fun z=>s.f (t,z)) ⊆ K
 vlasov:VlasovOn s.f s.E s.B T
def goodField (E B:Vec) (n:Vec):ℝ:=‖E+cross n B‖+|dot n B|
def gFCM (s:Solution) (t:ℝ) (x:Vec):ENNReal :=
 ∫⁻ r in Icc 0 t,∫⁻ n:Sphere,ENNReal.ofReal ((t-r)^2*goodField (s.E (r,x-(t-r) • n.1)) (s.B (r,x-(t-r) • n.1)) n.1^2) ∂sphM
structure EnergyPrefix (s:Solution) (T:ℝ):Prop extends TransportPrefix s T where
 energy_nonneg:0 ≤ s.E_cap
 phase_energy_bound:∀ {t:ℝ},t ∈ Icc 0 T → (∫⁻ z:Phase,ENNReal.ofReal (q z.2*s.f (t,z))) ≤ ENNReal.ofReal s.E_cap
 goodFieldConeMass_bound:∀ {t:ℝ},t ∈ Icc 0 T → ∀ x:Vec,gFCM s t x ≤ ENNReal.ofReal (4*s.E_cap)
structure SmoothClassicalPrefix (d:Datum) (s:Solution) (H:ℝ):Prop where
 energyPrefix:EnergyPrefix s H
 initial_f:∀ z,s.f (0,z)=d.f₀ z
 initial_energy_eq:s.E_cap=datumEnergyNumber d
lemma PhaseFlowOn.transport {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):f (t,F.flow z t)=f (0,z):=by
  rcases ht.1.eq_or_lt with h | h
  · simp only [← h,F.initial]
  have hsub:Icc 0 t ⊆ Icc 0 T:=fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hc:ContinuousOn (fun s=>f (s,F.flow z s)) (Icc 0 t) :=
    hf.continuousOn.comp (continuousOn_id.prodMk ((F.continuousOn_time z).mono hsub))
      (fun _ hs=>⟨hsub hs,mem_univ _⟩)
  have hd:∀ s ∈ Ioo 0 t,HasDerivAt (fun r=>f (r,F.flow z r)) (0:ℝ) s:=by
    intro s hs
    have hsT:s ∈ Ioo 0 T:=⟨hs.1,hs.2.trans_le ht.2⟩
    have hdiff:DifferentiableAt ℝ f (s,F.flow z s) :=
      ((hf (s,F.flow z s) ⟨Ioo_subset_Icc_self hsT,mem_univ _⟩).contDiffAt
        (prod_mem_nhds (Icc_mem_nhds hsT.1 hsT.2) univ_mem)).differentiableAt (by simp)
    have hode:=(F.ode z s (Ioo_subset_Icc_self hsT)).hasDerivAt (Icc_mem_nhds hsT.1 hsT.2)
    have hh:=hasDerivAt_particle_along_curve (X:=fun r=>(F.flow z r).1)
      (V:=fun r=>(F.flow z r).2) hdiff hode.fst hode.snd
    simpa only [lFld,lorentzPhase,heq s hsT] using hh
  obtain ⟨r,_,he⟩:=exists_hasDerivAt_eq_slope (fun s=>f (s,F.flow z s)) (fun _=>0) h hc hd
  have hnum:f (t,F.flow z t)-f (0,F.flow z 0)=0 :=
    (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt h))
  simpa only [F.initial] using sub_eq_zero.mp hnum
lemma PhaseFlowOn.transport_inverse {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):f (t,z)=f (0,inversePhase F.flow (t,z)):=by
 have hh:=F.transport hf heq ht (inversePhase F.flow (t,z))
 simpa only [F.flow_inversePhase ht] using hh
lemma continuous_dot:Continuous (fun p:Vec × Vec=>dot p.1 p.2):=by
 simp only [dot_eq_inner]
 exact continuous_fst.inner continuous_snd
def branchDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (zY:Phase) (T:ℝ):Set ℝ :=
 {s | s ∈ Ioo 0 T ∧ s+‖(zX T).1-(α zY s).1‖ < T}
def branchTime (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (zY:Phase) (T s:ℝ):ℝ :=
 by
  classical
  exact if h:∃ t,t ∈ Icc s T ∧ t-s=‖(zX t).1-(α zY s).1‖ then h.choose else 0
lemma PhaseFlowOn.branch_spec {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T):branchTime F.flow zX zY T s ∈ Icc s T ∧ branchTime F.flow zX zY T s-s=‖(zX (branchTime F.flow zX zY T s)).1-(F.flow zY s).1‖:=by
 classical
 have hy:‖(zX T).1-(F.flow zY s).1‖ < T-s:=by linarith [hs.2]
 obtain ⟨t,⟨ht,he⟩,_⟩:=zX.exists_arrival (Ioo_subset_Icc_self hs.1) hy
 have hex:∃ t,t ∈ Icc s T ∧ t-s=‖(zX t).1-(F.flow zY s).1‖ :=
  ⟨t,ht,by linarith⟩
 simpa only [branchTime,dite_eq_left hex] using hex.choose_spec
lemma PhaseFlowOn.branch_unique {E B:Field} {T s t:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (ht:t ∈ Icc s T) (he:t-s=‖(zX t).1-(F.flow zY s).1‖):t=branchTime F.flow zX zY T s:=by
 obtain ⟨hσ,hcone⟩:=F.branch_spec zX zY hs
 apply (zX.arrival_strictMono (hs.1.1.le.trans hs.1.2.le) (F.flow zY s).1).injOn
  ⟨hs.1.1.le.trans ht.1,ht.2⟩ ⟨hs.1.1.le.trans hσ.1,hσ.2⟩
 dsimp only
 linarith
lemma PhaseFlowOn.branch_time_mem {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (hne:(zX s).1 ≠ (F.flow zY s).1):s < branchTime F.flow zX zY T s ∧ branchTime F.flow zX zY T s < T:=by
  obtain ⟨ht,he⟩:=F.branch_spec zX zY hs
  constructor
  · by_contra h
    have hts:=le_antisymm (le_of_not_gt h) ht.1
    rw [hts,sub_self] at he
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp he.symm))
  · by_contra h
    have htT:=le_antisymm ht.2 (le_of_not_gt h)
    rw [htT] at he
    linarith [hs.2]
lemma exists_continuous_scalar_root {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {H:ℝ × W → ℝ} {L:(ℝ × W) →L[ℝ] ℝ} {t:ℝ} {p:W} (hH:HasStrictFDerivAt H L (t,p)) (hzero:H (t,p)=0) (hk:L (1,0) ≠ 0):∃ τ:W → ℝ,τ p=t ∧ ContinuousAt τ p ∧ ∀ᶠ q in 𝓝 p,H (τ q,q)=0:=by
  have hL (x:ℝ × W):L x=x.1*L (1,0)+L (0,x.2):=by
    have he:x=x.1 • (1,(0:W))+(0,x.2):=by ext <;> simp
    conv_lhs=>rw [he]
    rw [map_add,map_smul,smul_eq_mul]
  let A:(ℝ × W) →L[ℝ] (ℝ × W):=L.prod (ContinuousLinearMap.snd ℝ ℝ W)
  have hi:Function.Injective A:=by
    intro x y h
    have hh:L x=L y:=congrArg Prod.fst h
    have he:x.2=y.2:=by
      have he:=congrArg Prod.snd h
      exact he
    rw [hL x,hL y,he] at hh
    have hf:x.1=y.1:=(mul_right_cancel₀ hk) (add_right_cancel hh)
    exact Prod.ext hf he
  have hs:Function.Surjective A:=by
    intro y
    refine ⟨((y.1-L (0,y.2))/L (1,0),y.2),?_⟩
    apply Prod.ext
    · change L ((y.1-L (0,y.2))/L (1,0),y.2)=y.1
      rw [hL]
      dsimp only
      field_simp
      ring
    · rfl
  let e:(ℝ × W) ≃L[ℝ] (ℝ × W):=ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  let Φ:ℝ × W → ℝ × W:=fun z=>(H z,z.2)
  have hΦ:HasStrictFDerivAt Φ (e:(ℝ × W) →L[ℝ] (ℝ × W)) (t,p) :=
    hH.prodMk hasStrictFDerivAt_snd
  let Z:=hΦ.localInverse Φ e (t,p)
  have hZ:HasStrictFDerivAt Z (e.symm:(ℝ × W) →L[ℝ] (ℝ × W)) (0,p):=by
    simpa only [Φ,hzero] using hΦ.to_localInverse
  have hZ₀:Z (0,p)=(t,p):=by
    simpa only [Φ,hzero] using hΦ.localInverse_apply_image
  let τ:W → ℝ:=fun q=>(Z (0,q)).1
  have hc:ContinuousAt (fun q:W=>((0:ℝ),q)) p:=continuousAt_const.prodMk continuousAt_id
  refine ⟨τ,congrArg Prod.fst hZ₀,hZ.continuousAt.fst.comp hc,?_⟩
  have hev:∀ᶠ z in 𝓝 (0,p),Φ (Z z)=z:=by
    simpa only [Φ,hzero] using hΦ.eventually_right_inverse
  filter_upwards [hc.eventually hev] with q hq
  have he:(Z (0,q)).2=q:=congrArg Prod.snd hq
  have hh:H (Z (0,q))=0:=congrArg Prod.fst hq
  have hz:Z (0,q)=(τ q,q):=Prod.ext rfl he
  rwa [hz] at hh
def jointBranchDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Phase) :=
 {p | p.1 ∈ branchDomain α zX p.2 T ∧ (zX p.1).1 ≠ (α p.2 p.1).1}
lemma PhaseFlowOn.joint_position_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {p:ℝ × Phase} (hp:p.1 ∈ Ioo 0 T):ContinuousAt (fun q:ℝ × Phase=>(F.flow q.2 q.1).1) p :=
 (F.joint p.2 p.1 hp).continuousAt.fst
lemma PhaseFlowOn.isOpen_jointBranchDomain {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):IsOpen (jointBranchDomain F.flow zX T):=by
 apply isOpen_iff_mem_nhds.mpr
 intro p hp
 have hY:=F.joint_position_continuousAt hp.1.1
 have hX:ContinuousAt (fun q:ℝ × Phase=>(zX q.1).1) p :=
  ((zX.cont.fst.continuousAt (Icc_mem_nhds hp.1.1.1 hp.1.1.2)).comp
   continuousAt_fst)
 have hd:ContinuousAt (fun q:ℝ × Phase=>q.1+‖(zX T).1-(F.flow q.2 q.1).1‖) p :=
  continuousAt_fst.add ((continuousAt_const.sub hY).norm)
 have ht:∀ᶠ q:ℝ × Phase in 𝓝 p,q.1 ∈ Ioo 0 T :=
  continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp.1.1)
 have hb:=hd.eventually (isOpen_Iio.mem_nhds hp.1.2)
 have hn:=(hX.sub hY).eventually (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hp.2))
 filter_upwards [ht,hb,hn] with q hq hqt hqn
 exact ⟨⟨hq,hqt⟩,sub_ne_zero.mp hqn⟩
lemma PhaseFlowOn.joint_branch_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Phase} (hp:p ∈ jointBranchDomain F.flow zX T):ContinuousAt (fun q:ℝ × Phase=>branchTime F.flow zX q.2 T q.1) p:=by
 let t:=branchTime F.flow zX p.2 T p.1
 have ht:=F.branch_time_mem zX p.2 hp.1 hp.2
 have hti:t ∈ Ioo 0 T:=⟨hp.1.1.1.trans ht.1,ht.2⟩
 have hspec:=(F.branch_spec zX p.2 hp.1).2
 have hxy:(zX t).1 ≠ (F.flow p.2 p.1).1:=by
  intro he; rw [he,sub_self,norm_zero] at hspec; linarith [ht.1]
 let H:ℝ × (ℝ × Phase) → ℝ:=fun q=>q.1-q.2.1-‖(zX q.1).1-(F.flow q.2.2 q.2.1).1‖
 have hparam:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.2)
   (ContinuousLinearMap.snd ℝ ℝ (ℝ × Phase)) (t,p):=hasStrictFDerivAt_snd
 have htproj:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.1)
   (ContinuousLinearMap.fst ℝ ℝ (ℝ × Phase)) (t,p):=hasStrictFDerivAt_fst
 have hX:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>(zX q.1).1)
   ((ContinuousLinearMap.toSpanSingleton ℝ (velocity (zX t).2)).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × Phase))) (t,p) :=
  (zX.position_hasStrictDerivAt hti).hasStrictFDerivAt.comp (t,p) htproj
 have hY:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>(F.flow q.2.2 q.2.1).1)
   _ (t,p):=((F.joint p.2 p.1 hp.1.1).comp (t,p) hparam).fst
 have hN:=(hasStrictFDerivAt_norm_nonzero (sub_ne_zero.mpr hxy)).comp (t,p) (hX.sub hY)
 have hsproj:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.2.1)
   ((ContinuousLinearMap.fst ℝ ℝ Phase).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Phase))) (t,p) :=
  hasStrictFDerivAt_fst.comp (t,p) hparam
 have hH:=(htproj.sub hsproj).sub hN
 have hroot:∃ L:(ℝ × (ℝ × Phase)) →L[ℝ] ℝ,
   HasStrictFDerivAt H L (t,p) ∧ L (1,0) =
    1-dot (‖(zX t).1-(F.flow p.2 p.1).1‖⁻¹ • ((zX t).1-(F.flow p.2 p.1).1)) (velocity (zX t).2):=by
  refine ⟨_,hH,?_⟩
  change 1 - (0:ℝ) - inner ℝ (‖(zX t).1-(F.flow p.2 p.1).1‖⁻¹ • ((zX t).1-(F.flow p.2 p.1).1))
   ((1:ℝ) • velocity (zX t).2 - (((0:ℝ) • lFld E B (p.1,F.flow p.2 p.1)+F.differential p.2 p.1 0).1))=_
  simp only [map_zero,one_smul,zero_smul,add_zero,Prod.fst_zero,sub_zero,← dot_eq_inner]
 obtain ⟨L,hL,hk⟩:=hroot
 have hkne:L (1,0) ≠ 0:=by rw [hk]; exact ne_of_gt (cone_deficit_positive hxy (zX t).2)
 obtain ⟨τ,hτ,hτc,hev⟩:=exists_continuous_scalar_root hL (by dsimp [H]; linarith) hkne
 have hle:∀ᶠ q in 𝓝 p,q.1 < τ q ∧ τ q < T:=by
  have hpos:0 < τ p-p.1:=by rw [hτ]; exact sub_pos.mpr ht.1
  have h1:∀ᶠ q in 𝓝 p,0 < τ q-q.1:=(hτc.sub continuousAt_fst).eventually (isOpen_Ioi.mem_nhds hpos)
  have hend:τ p < T:=by rw [hτ]; exact ht.2
  have h2:=hτc.eventually (isOpen_Iio.mem_nhds hend)
  filter_upwards [h1,h2] with q hq hqT
  exact ⟨sub_pos.mp hq,hqT⟩
 apply hτc.congr_of_eventuallyEq
 filter_upwards [hev,hle,(F.isOpen_jointBranchDomain zX).mem_nhds hp] with q hq hqt hqd
 exact (F.branch_unique zX q.2 hqd.1 ⟨hqt.1.le,hqt.2.le⟩ (by change H (τ q,q)=0 at hq; dsimp [H] at hq; linarith)).symm
lemma PhaseFlowOn.measurable_joint_flow_zero {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T):Measurable ((Ioo 0 T ×ˢ (univ:Set Phase)).indicator (fun p:ℝ × Phase=>F.flow p.2 p.1)):=by
 classical
 have hc:ContinuousOn (fun p:ℝ × Phase=>F.flow p.2 p.1)
   (Ioo 0 T ×ˢ (univ:Set Phase)) :=
  fun p hp=>(F.joint p.2 p.1 hp.1).continuousAt.continuousWithinAt
 have hh:=hc.measurable_piecewise
  (continuousOn_const (c:=(0:Phase))) (measurableSet_Ioo.prod MeasurableSet.univ)
 convert hh using 1
 funext p
 by_cases hp:p ∈ Ioo 0 T ×ˢ (univ:Set Phase) <;>
  simp [Set.indicator,Set.piecewise,hp]
def labelOccupation (f₀:Phase → ℝ) (H:Phase → Set ℝ):ENNReal :=
 ∫⁻ z,ENNReal.ofReal (f₀ z)*volume (H z)
lemma lintegral_radial_measure {f:ℝ → ENNReal} (hf:Measurable f):(∫⁻ r:Ioi (0:ℝ),f r ∂Measure.volumeIoiPow 2)=∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f r:=by
  have hpow:Measurable (fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ r:Ioi (0:ℝ),ENNReal.ofReal (r.1^2)*f r.1 ∂volume.comap Subtype.val :=
      lintegral_withDensity_eq_lintegral_mul _ hpow (hf.comp measurable_subtype_coe)
    _ = _:=lintegral_subtype_comap (μ:=volume) measurableSet_Ioi
      (fun r:ℝ=>ENNReal.ofReal (r^2)*f r)
lemma lintegral_polar {f:Vec → ENNReal} (hf:Measurable f):(∫⁻ y:Vec,f y)=∫⁻ n:Sphere,∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f (r • n.1) ∂volume ∂sphM:=by
  calc
    _ = ∫⁻ z:({0}ᶜ:Set Vec),f z.1 ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫⁻ p:Sphere × Ioi (0:ℝ),f (p.2.1 • p.1.1)
        ∂sphM.prod (Measure.volumeIoiPow 2):=by
      have h:=(volume:Measure Vec).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _)
        (fun p=>f (((homeomorphUnitSphereProd Vec).symm p).1))
      simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
        finrank_euclideanSpace_fin,Nat.reduceSub] using h
    _ = ∫⁻ n:Sphere,∫⁻ r:Ioi (0:ℝ),f (r.1 • n.1) ∂Measure.volumeIoiPow 2
        ∂sphM:=by
      apply lintegral_prod
      exact (hf.comp ((measurable_subtype_coe.comp measurable_snd).smul
        (measurable_subtype_coe.comp measurable_fst))).aemeasurable
    _ = _:=by
      apply lintegral_congr
      intro n
      exact lintegral_radial_measure (hf.comp (measurable_id.smul_const _))
lemma ReceiverCurve.receiver_lintegral {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) (g:Vec → ENNReal):∫⁻ y in ball (z T).1 (T-s),g y=∫⁻ w in receiverRadialDomain s T,ENNReal.ofReal (1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2))*g (receiverRadial z s w):=by
  have hd:∀ w ∈ receiverRadialDomain s T,
      HasFDerivWithinAt (receiverRadial z s)
        (fderiv ℝ (receiverRadial z s) w) (receiverRadialDomain s T) w :=
    fun w hw=>(z.receiver_differential hs.1 hw).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  calc
    _ = ∫⁻ y in receiverRadial z s '' receiverRadialDomain s T,g y:=by
      apply setLIntegral_congr
      rw [z.receiver_image hs]
      exact (sdiff_null_ae_eq_self (measure_singleton (z s).1)).symm
    _ = ∫⁻ w in receiverRadialDomain s T,
        ENNReal.ofReal |(fderiv ℝ (receiverRadial z s) w).det| * g (receiverRadial z s w) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (isOpen_receiverRadialDomain s T).measurableSet
        hd (z.receiver_injective hs) g
    _ = _:=by
      apply setLIntegral_congr_fun (isOpen_receiverRadialDomain s T).measurableSet
      intro w hw; dsimp only; rw [z.receiver_jacobian hs.1 hw]
lemma PhaseFlowOn.lintegral_comp {E B:Field} {T t:ℝ} (F:PhaseFlowOn E B T) (ht:t ∈ Icc 0 T) (g:Phase → ENNReal):∫⁻ z,g (F.flow z t)=∫⁻ z,g z:=by
 have hh:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
  (s:=univ) MeasurableSet.univ
  (fun z _=>(F.label z t ht).hasFDerivWithinAt) (F.bijective t ht).1.injOn g
 simpa only [Set.image_univ,(F.bijective t ht).2.range_eq,setLIntegral_univ,
  F.det_one _ _ ht,abs_one,ENNReal.ofReal_one,one_mul] using hh.symm
lemma label_hit_tonelli {f₀:Phase → ℝ} (hf₀:Measurable f₀) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):(∫⁻ s:ℝ,∫⁻ z:Phase,H.indicator (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2)) (s,z))=∫⁻ z:Phase,ENNReal.ofReal (f₀ z)*volume {s:ℝ | (s,z) ∈ H}:=by
  have hm:Measurable (H.indicator (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2))) :=
    ((hf₀.comp measurable_snd).ennreal_ofReal).indicator hH
  rw [lintegral_lintegral_swap (f:=fun s z=>H.indicator
    (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2)) (s,z)) hm.aemeasurable]
  apply lintegral_congr
  intro z
  have hs:MeasurableSet {s:ℝ | (s,z) ∈ H} :=
    hH.preimage (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ s:ℝ,ENNReal.ofReal (f₀ z)*{s:ℝ | (s,z) ∈ H}.indicator 1 s:=by
      apply lintegral_congr
      intro s
      by_cases h:(s,z) ∈ H <;> simp [Set.indicator,h]
    _ = _:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator_one hs]
lemma PhaseFlowOn.transport_weight_lintegral {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (g:Phase → ENNReal):(∫⁻ z,ENNReal.ofReal (f (t,z))*g z)=∫⁻ z,ENNReal.ofReal (f (0,z))*g (F.flow z t):=by
 rw [← F.lintegral_comp ht (fun z=>ENNReal.ofReal (f (t,z))*g z)]
 apply lintegral_congr
 intro z
 rw [F.transport hf heq ht]
def phaseHits (α:Phase → ℝ → Phase) (T:ℝ) (H:Set (ℝ × Phase)):Set (ℝ × Phase) :=
 {p | p.1 ∈ Ioo 0 T ∧ (p.1,α p.2 p.1) ∈ H}
lemma PhaseFlowOn.measurable_phaseHits {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):MeasurableSet (phaseHits F.flow T H):=by
  let α₀:=(Ioo 0 T ×ˢ (univ:Set Phase)).indicator (fun p:ℝ × Phase=>F.flow p.2 p.1)
  have hm:Measurable (fun p:ℝ × Phase=>(p.1,α₀ p)) :=
    measurable_fst.prodMk F.measurable_joint_flow_zero
  have he:phaseHits F.flow T H=(Ioo 0 T ×ˢ (univ:Set Phase)) ∩
      (fun p:ℝ × Phase=>(p.1,α₀ p)) ⁻¹' H:=by
    ext p
    by_cases hp:p.1 ∈ Ioo 0 T
    · simp only [phaseHits,mem_ofPred_eq,hp,true_and,mem_inter_iff,mem_prod,
        mem_univ,and_true,mem_preimage,α₀,Set.indicator_of_mem (show p ∈ Ioo 0 T ×ˢ (univ:Set Phase) from ⟨hp,mem_univ _⟩)]
    · simp only [phaseHits,mem_ofPred_eq,hp,false_and,mem_inter_iff,mem_prod,
        mem_univ,and_true]
  rw [he]
  exact (measurableSet_Ioo.prod MeasurableSet.univ).inter (hH.preimage hm)
lemma PhaseFlowOn.phase_occupation_identity {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):(∫⁻ t in Ioo 0 T,∫⁻ z:Phase,H.indicator (fun p=>ENNReal.ofReal (f p)) (t,z))=labelOccupation (fun z=>f (0,z)) (fun z=>{t | (t,z) ∈ phaseHits F.flow T H}):=by
  have hf₀:Measurable (fun z:Phase=>f (0,z)) :=
    (hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨⟨le_rfl,hT⟩,mem_univ _⟩)).measurable
  have hfixed (t:ℝ) (ht:t ∈ Ioo 0 T) :
      (∫⁻ z:Phase,H.indicator (fun p=>ENNReal.ofReal (f p)) (t,z)) =
        ∫⁻ z:Phase,(phaseHits F.flow T H).indicator
          (fun p:ℝ × Phase=>ENNReal.ofReal (f (0,p.2))) (t,z):=by
    calc
      _ = ∫⁻ z:Phase,ENNReal.ofReal (f (t,z))*H.indicator 1 (t,z):=by
        apply lintegral_congr
        intro z
        by_cases h:(t,z) ∈ H <;> simp [Set.indicator,h]
      _ = ∫⁻ z:Phase,ENNReal.ofReal (f (0,z))*H.indicator 1 (t,F.flow z t) :=
        F.transport_weight_lintegral hf heq (Ioo_subset_Icc_self ht) _
      _ = _:=by
        apply lintegral_congr
        intro z
        by_cases h:(t,F.flow z t) ∈ H
        · rw [Set.indicator_of_mem h,Set.indicator_of_mem
              (show (t,z) ∈ phaseHits F.flow T H from ⟨ht,h⟩)]
          simp
        · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem
              (show (t,z) ∉ phaseHits F.flow T H from fun hh=>h hh.2)]
          simp
  calc
    _ = ∫⁻ t:ℝ,∫⁻ z:Phase,(phaseHits F.flow T H).indicator
        (fun p:ℝ × Phase=>ENNReal.ofReal (f (0,p.2))) (t,z):=by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      by_cases ht:t ∈ Ioo 0 T
      · rw [Set.indicator_of_mem ht]
        exact hfixed t ht
      · rw [Set.indicator_of_notMem ht]
        symm
        calc
          _ = ∫⁻ _z:Phase,(0:ENNReal):=by
            apply lintegral_congr
            intro z
            exact Set.indicator_of_notMem (fun h=>ht h.1) _
          _ = _:=lintegral_zero
    _ = _:=label_hit_tonelli hf₀ (F.measurable_phaseHits hH)
lemma labelOccupation_le_duration_mass {f₀:Phase → ℝ} {H:Phase → Set ℝ} {Z:Set Phase} (hZ:MeasurableSet Z) {D:ℝ} (hD:∀ z,volume (H z)≤ENNReal.ofReal D) (hz:∀ z,(H z).Nonempty → z∈Z):labelOccupation f₀ H ≤ ENNReal.ofReal D*∫⁻ z in Z,ENNReal.ofReal (f₀ z):=by
  rw [← lintegral_indicator hZ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases he:(H z).Nonempty
  · rw [indicator_of_mem (hz z he)]
    calc
      _ ≤ ENNReal.ofReal (f₀ z)*ENNReal.ofReal D:=by gcongr; exact hD z
      _ = _:=mul_comm _ _
  · simp only [not_nonempty_iff_eq_empty.mp he,measure_empty,mul_zero,zero_le]
lemma PhaseFlowOn.restricted_label_mass_bound {s:Solution} {T t p:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (ht:t∈Icc 0 T) {Z:Set Phase} (hZ:MeasurableSet Z) {G:Set (ℝ × Phase)} (hmom:∀ z∈Z,p≤q (F.flow z t).2) (hG:∀ z∈Z,(t,F.flow z t)∈G):ENNReal.ofReal p*(∫⁻ z in Z,ENNReal.ofReal (s.f (0,z))) ≤ ∫⁻ z:Phase,G.indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p)) (t,z):=by
  rw [← lintegral_indicator hZ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← F.lintegral_comp ht (fun z=>G.indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p)) (t,z))]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz:z∈Z
  · rw [indicator_of_mem hz,indicator_of_mem (hG z hz),F.transport hs.f_smooth hs.vlasov ht,
      ENNReal.ofReal_mul (q_pos _).le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hmom z hz)) le_rfl
  · rw [indicator_of_notMem hz,mul_zero]
    exact zero_le
lemma PhaseFlowOn.position_lipschitz {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:Phase):LipschitzOnWith 1 (fun t=>(F.flow z t).1) (Icc 0 T):=by
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
  (fun t ht=>(F.ode z t ht).fst)
 intro t _
 exact_mod_cast (norm_velocity_lt_one (F.flow z t).2).le
lemma PhaseFlowOn.continuousOn_joint {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0≤T) (hE:ContinuousOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContinuousOn B (Icc 0 T ×ˢ (univ:Set Vec))):ContinuousOn (fun p:ℝ × Phase=>F.flow p.2 p.1) (Icc 0 T ×ˢ (univ:Set Phase)):=by
  intro p hp
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall p.2.1 (T+1))).bddAbove_image
    ((hE.norm.add hB.norm).mono (prod_mono Subset.rfl (subset_univ _)))
  let L:ℝ≥0:=⟨max 1 M,zero_le_one.trans (le_max_left _ _)⟩
  have hpos (z:Phase) (hz:z ∈ ball p.2 (1/2:ℝ)) (t:ℝ) (ht:t ∈ Icc 0 T) :
      (F.flow z t).1 ∈ closedBall p.2.1 (T+1):=by
    have hh:=(F.position_lipschitz z).dist_le_mul t ht 0 ⟨le_rfl,hT⟩
    simp only [F.initial,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
    have hz':dist z.1 p.2.1 < (1/2:ℝ):=(le_max_left _ _).trans_lt hz
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have hLip (z:Phase) (hz:z ∈ ball p.2 (1/2:ℝ)) :
      LipschitzOnWith L (F.flow z) (Icc 0 T):=by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (F.ode z)
    intro t ht
    apply NNReal.coe_le_coe.mp
    change ‖lFld E B (t,F.flow z t)‖ ≤ max 1 M
    rw [lFld,lorentzPhase,Prod.norm_def]
    apply max_le
    · exact (norm_velocity_lt_one _).le.trans (le_max_left _ _)
    · calc
        _ ≤ ‖E (t,(F.flow z t).1)‖+‖B (t,(F.flow z t).1)‖:=by
          exact (norm_add_le _ _).trans (add_le_add le_rfl
            ((norm_cross_le _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one _).le)))
        _ ≤ M:=hM ⟨(t,(F.flow z t).1),⟨ht,hpos z hz t ht⟩,rfl⟩
        _ ≤ _:=le_max_right _ _
  have hc:ContinuousAt (fun z=>F.flow z p.1) p.2:=(F.label p.2 p.1 hp.1).continuousAt
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hlabel⟩:=Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨min (1/2:ℝ) (min δ (ε/(2*((L:ℝ)+1)))),by positivity,?_⟩
  intro q hq hdist
  have hd₁:dist q.1 p.1 < ε/(2*((L:ℝ)+1)) :=
    (le_max_left _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hd₂:dist q.2 p.2 < δ :=
    (le_max_right _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hqball:q.2 ∈ ball p.2 (1/2:ℝ) :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hh:(L:ℝ)*dist q.1 p.1 < ε/2:=by
    have hh:=(lt_div_iff₀ (show 0<2*((L:ℝ)+1) by positivity)).mp hd₁
    nlinarith [dist_nonneg (x:=q.1) (y:=p.1)]
  exact (dist_triangle _ (F.flow q.2 p.1) _).trans_lt
    (add_lt_add_of_le_of_lt ((hLip q.2 hqball).dist_le_mul q.1 hq.1 p.1 hp.1)
      (hlabel hd₂) |>.trans_le (by linarith))
lemma compact_hit_labels {A:Type*} [TopologicalSpace A] [T2Space A] {S:Set A} {T:ℝ} (hS:IsCompact S) {H:Set (ℝ × ℝ × A)} (hH:IsClosed H):IsCompact {a | a ∈ S ∧ ∃ t ∈ Icc 0 T,∃ s ∈ Icc 0 T,(t,s,a) ∈ H}:=by
  have hc:IsCompact ((Icc 0 T ×ˢ (Icc 0 T ×ˢ S)) ∩ H) :=
    (isCompact_Icc.prod (isCompact_Icc.prod hS)).inter_right hH
  have heq:(fun p:ℝ × ℝ × A=>p.2.2) '' ((Icc 0 T ×ˢ (Icc 0 T ×ˢ S)) ∩ H) =
      {a | a ∈ S ∧ ∃ t ∈ Icc 0 T,∃ s ∈ Icc 0 T,(t,s,a) ∈ H}:=by
    ext a
    constructor
    · rintro ⟨⟨t,s,b⟩,⟨⟨ht,hs,hb⟩,hh⟩,rfl⟩
      exact ⟨hb,t,ht,s,hs,hh⟩
    · rintro ⟨ha,t,ht,s,hs,hh⟩
      exact ⟨(t,s,a),⟨⟨ht,hs,ha⟩,hh⟩,rfl⟩
  rw [← heq]
  exact hc.image (continuous_snd.comp continuous_snd)
lemma ReceiverCurve.receiver_polar_lintegral {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) {g:Vec → ENNReal} (hg:Measurable g):(∫⁻ y in ball (z T).1 (T-s),g y)=∫⁻ n:Sphere,∫⁻ r in Ioo (0:ℝ) (T-s),ENNReal.ofReal (r^2*(1-dot n.1 (velocity (z (s+r)).2)))*g ((z (s+r)).1-r • n.1) ∂volume ∂sphM:=by
  classical
  let S:=receiverRadialDomain s T
  have hS:MeasurableSet S:=(isOpen_receiverRadialDomain s T).measurableSet
  let Ψ:Vec → Phase:=S.indicator (fun w=>z (s+‖w‖))
  have hcΨ:ContinuousOn (fun w:Vec=>z (s+‖w‖)) S :=
    z.cont.comp (continuousOn_const.add continuousOn_id.norm) (fun w hw=>⟨by linarith [hw.1,hs.1],hw.2.le⟩)
  have hmΨ:Measurable Ψ:=by
    have h:=hcΨ.measurable_piecewise (continuousOn_const (c:=(0:Phase))) hS
    convert h using 1; funext w; by_cases hw:w ∈ S <;> simp [Ψ,Set.piecewise,hw]
  let R:Vec → Vec:=S.indicator (receiverRadial z s)
  have hcR:ContinuousOn (receiverRadial z s) S :=
    fun w hw=>(z.receiver_differential hs.1 hw).continuousAt.continuousWithinAt
  have hmR:Measurable R:=by
    have h:=hcR.measurable_piecewise (continuousOn_const (c:=(0:Vec))) hS
    convert h using 1; funext w; by_cases hw:w ∈ S <;> simp [R,Set.piecewise,hw]
  have hmK:Measurable (fun w:Vec=>ENNReal.ofReal
      (1-dot (‖w‖⁻¹ • w) (velocity (Ψ w).2))*g (R w)):=by
    simp only [dot_eq_inner]
    exact ((measurable_const.sub
      ((measurable_id.norm.inv.smul measurable_id).inner
        ((contDiff_velocity (k:=1)).continuous.measurable.comp hmΨ.snd))).ennreal_ofReal).mul (hg.comp hmR)
  let H:Vec → ENNReal:=S.indicator
    (fun w=>ENNReal.ofReal (1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2))*g (receiverRadial z s w))
  have hH:Measurable H:=by
    convert hmK.indicator hS using 1; funext w; by_cases hw:w ∈ S <;> simp [H,Ψ,R,Set.indicator,hw]
  rw [z.receiver_lintegral hs g,← lintegral_indicator hS]
  change (∫⁻ w,H w)=_
  rw [lintegral_polar hH]
  apply lintegral_congr
  intro n
  let k:ℝ → ENNReal:=fun r=>ENNReal.ofReal
    (r^2*(1-dot n.1 (velocity (z (s+r)).2)))*g ((z (s+r)).1-r • n.1)
  have hn:‖n.1‖=1:=mem_sphere_zero_iff_norm.mp n.2
  have he:∀ r ∈ Ioi (0:ℝ),ENNReal.ofReal (r^2)*H (r • n.1)=(Iio (T-s)).indicator k r:=by
    intro r hr
    have hnorm:‖r • n.1‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn,mul_one]
    have hd:r • n.1 ∈ S ↔ r < T-s:=by
      change 0 < ‖r • n.1‖ ∧ s+‖r • n.1‖ < T ↔ _
      rw [hnorm]; exact ⟨fun h=>by linarith [h.2],fun h=>⟨hr,by linarith⟩⟩
    by_cases h:r < T-s
    · rw [show H (r • n.1)=_ from Set.indicator_of_mem (hd.mpr h) _,
        Set.indicator_of_mem (show r ∈ Iio (T-s) from h)]
      dsimp only [k,receiverRadial]
      have hnsmul:r⁻¹ • (r • n.1)=n.1:=by rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul]
      rw [hnorm,hnsmul,ENNReal.ofReal_mul (sq_nonneg r),mul_assoc]
    · rw [show H (r • n.1)=0 from Set.indicator_of_notMem (fun hh=>h (hd.mp hh)) _,mul_zero,
        Set.indicator_of_notMem (show r ∉ Iio (T-s) from h)]
  calc
    _ = ∫⁻ r in Ioi (0:ℝ),(Iio (T-s)).indicator k r:=setLIntegral_congr_fun measurableSet_Ioi he
    _ = ∫⁻ r in Ioi (0:ℝ) ∩ Iio (T-s),k r:=by
      simpa only [inter_comm] using (setLIntegral_indicator (μ:=(volume:Measure ℝ)) (t:=Ioi (0:ℝ)) measurableSet_Iio k)
    _ = _:=rfl
def spaceConeDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Phase) :=
 {p | p.1 ∈ Ioo 0 T ∧ p.2.1 ∈ ball (zX T).1 (T-p.1)}
def coneOccupation (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (f:Particle) (H:Set (ℝ × Phase)):ENNReal :=
 ∫⁻ s in Ioo (0:ℝ) T,∫⁻ n:Sphere,∫⁻ r in Ioo (0:ℝ) (T-s),
  ENNReal.ofReal (r^2*(1-dot n.1 (velocity (zX (s+r)).2))) *
   ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (f p))
    (s,((zX (s+r)).1-r • n.1,v)) ∂volume ∂volume ∂sphM
lemma PhaseFlowOn.cone_occupation_identity {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) (zX:ReceiverCurve T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H) (hsub:H ⊆ spaceConeDomain F.flow zX T):coneOccupation F.flow zX T f H=labelOccupation (fun z=>f (0,z)) (fun z=>{t | (t,z) ∈ phaseHits F.flow T H}):=by
  rw [← F.phase_occupation_identity hT hf heq hH]
  unfold coneOccupation
  symm
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hfs:Continuous (fun z:Phase=>f (s,z)) :=
    hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨Ioo_subset_Icc_self hs,mem_univ _⟩)
  have hm:Measurable (fun z:Phase=>H.indicator (fun p=>ENNReal.ofReal (f p)) (s,z)):=by
    exact hfs.measurable.ennreal_ofReal.indicator
      (hH.preimage (measurable_const.prodMk measurable_id))
  let g:Vec → ENNReal:=fun y=>∫⁻ v:Vec,
    H.indicator (fun p=>ENNReal.ofReal (f p)) (s,(y,v))
  have hgm:Measurable g:=hm.lintegral_prod_right'
  calc
    _ = ∫⁻ y:Vec,g y:=lintegral_prod _ hm.aemeasurable
    _ = ∫⁻ y in ball (zX T).1 (T-s),g y:=by
      rw [← lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y ∈ ball (zX T).1 (T-s)
      · exact (Set.indicator_of_mem hy g).symm
      · rw [Set.indicator_of_notMem hy]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro v
        have hp:(s,(y,v)) ∉ H:=fun hp=>hy (hsub hp).2
        exact Set.indicator_of_notMem hp (fun p=>ENNReal.ofReal (f p))
    _ = _:=zX.receiver_polar_lintegral (Ioo_subset_Icc_self hs) hgm
lemma PhaseFlowOn.cone_occupation_energy_bound {s:Solution} {T p a b:ℝ} (F:PhaseFlowOn s.E s.B T) (hT:0 ≤ T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H) (hsub:H ⊆ spaceConeDomain F.flow zX T) (hp:0 ≤ p) (htime:∀ t z,(t,z) ∈ H → t ∈ Icc a b) (hmom:∀ t z,(t,z) ∈ H → p ≤ q z.2):ENNReal.ofReal p*coneOccupation F.flow zX T s.f H ≤ ENNReal.ofReal (b-a)*ENNReal.ofReal (s.E_cap):=by
  rw [F.cone_occupation_identity hT zX hs.f_smooth hs.vlasov hH hsub,
    ← F.phase_occupation_identity hT hs.f_smooth hs.vlasov hH,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let C:=ENNReal.ofReal (s.E_cap)
  have hpoint (t:ℝ) (ht:t ∈ Ioo 0 T) :
      ENNReal.ofReal p*(∫⁻ z:Phase,H.indicator (fun x=>ENNReal.ofReal (s.f x)) (t,z)) ≤
        (Icc a b).indicator (fun _=>C) t:=by
    by_cases hti:t ∈ Icc a b
    · rw [Set.indicator_of_mem hti,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply le_trans (lintegral_mono (fun z=>?_)) (hs.phase_energy_bound (Ioo_subset_Icc_self ht))
      by_cases hz:(t,z) ∈ H
      · rw [Set.indicator_of_mem hz,← ENNReal.ofReal_mul hp]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hmom t z hz) (hs.nonnegative t (Ioo_subset_Icc_self ht) z))
      · rw [Set.indicator_of_notMem hz,mul_zero]
        exact bot_le
    · rw [Set.indicator_of_notMem hti]
      have hz:(∫⁻ z:Phase,H.indicator (fun x=>ENNReal.ofReal (s.f x)) (t,z))=0:=by
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro z
        exact Set.indicator_of_notMem (fun he=>hti (htime t z he)) _
      rw [hz,mul_zero]
  calc
    _ ≤ ∫⁻ t in Ioo (0:ℝ) T,(Icc a b).indicator (fun _=>C) t :=
      lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hpoint)
    _ ≤ ∫⁻ t:ℝ,(Icc a b).indicator (fun _=>C) t:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
    _ = _:=by rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]; exact mul_comm _ _
def arrivalDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Vec) :=
 {p | p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-p.2‖<T ∧ (zX p.1).1≠p.2}
def arrivalLabel (α:Phase → ℝ → Phase) (p:ℝ × Vec):ℝ × Phase :=
 (p.1,inversePhase α (p.1,(p.2,0)))
def arrivalTime (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):ℝ :=
 branchTime α zX (arrivalLabel α p).2 T p.1
def arrivalRadius (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):ℝ :=
 arrivalTime α zX T p-p.1
def arrivalDirection (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):Vec :=
 (arrivalRadius α zX T p)⁻¹ • ((zX (arrivalTime α zX T p)).1-p.2)
def arrivalVelocity (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):Vec :=
 velocity (zX (arrivalTime α zX T p)).2
lemma PhaseFlowOn.arrivalLabel_mem {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):arrivalLabel F.flow p ∈ jointBranchDomain F.flow zX T:=by
 have h:=F.flow_inversePhase (Ioo_subset_Icc_self hp.1) (p.2,0)
 change (p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-(F.flow _ p.1).1‖<T) ∧
  (zX p.1).1 ≠ (F.flow _ p.1).1
 change (p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-(F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1‖<T) ∧
  (zX p.1).1 ≠ (F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1
 rw [h]
 exact ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
lemma PhaseFlowOn.arrivalLabel_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {p:ℝ × Vec} (hp:p.1 ∈ Ioo 0 T):ContinuousAt (arrivalLabel F.flow) p:=by
 obtain ⟨D,_,hD⟩:=F.inverse_differential hp (p.2,0)
 exact continuousAt_fst.prodMk (hD.continuousAt.comp
  (f:=fun q:ℝ × Vec=>(q.1,(q.2,0)))
  (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)))
lemma PhaseFlowOn.isOpen_arrivalDomain {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):IsOpen (arrivalDomain F.flow zX T):=by
 apply isOpen_iff_mem_nhds.mpr
 intro p hp
 have hX:ContinuousAt (fun q:ℝ × Vec=>(zX q.1).1) p :=
  ((zX.cont.fst.continuousAt (Icc_mem_nhds hp.1.1 hp.1.2)).comp
   continuousAt_fst)
 have ht:∀ᶠ q:ℝ × Vec in 𝓝 p,q.1 ∈ Ioo 0 T :=
  continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp.1)
 have hd:ContinuousAt (fun q:ℝ × Vec=>q.1+‖(zX T).1-q.2‖) p :=
  continuousAt_fst.add (continuousAt_const.sub continuousAt_snd).norm
 have hb:=hd.eventually (isOpen_Iio.mem_nhds hp.2.1)
 have hn:=(hX.sub continuousAt_snd).eventually
  (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hp.2.2))
 filter_upwards [ht,hb,hn] with q hq hqt hqn
 exact ⟨hq,hqt,sub_ne_zero.mp hqn⟩
lemma PhaseFlowOn.arrival_time_spec {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):arrivalTime F.flow zX T p ∈ Ioo p.1 T ∧ arrivalTime F.flow zX T p-p.1=‖(zX (arrivalTime F.flow zX T p)).1-p.2‖:=by
 have h:=F.arrivalLabel_mem zX hp
 have ht:=F.branch_time_mem zX (arrivalLabel F.flow p).2 h.1 h.2
 have he:=(F.branch_spec zX (arrivalLabel F.flow p).2 h.1).2
 have hh:=F.flow_inversePhase (Ioo_subset_Icc_self hp.1) (p.2,0)
 change _-p.1=‖_- (F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1‖ at he
 rw [hh] at he
 exact ⟨ht,he⟩
lemma PhaseFlowOn.arrivalTime_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalTime F.flow zX T) p :=
 (F.joint_branch_continuousAt zX (F.arrivalLabel_mem zX hp)).comp
  (f:=arrivalLabel F.flow) (F.arrivalLabel_continuousAt hp.1)
lemma PhaseFlowOn.arrivalRadius_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalRadius F.flow zX T) p :=
 (F.arrivalTime_continuousAt zX hp).sub continuousAt_fst
lemma PhaseFlowOn.arrivalFlow_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (fun q=>zX (arrivalTime F.flow zX T q)) p:=by
 have ht:=(F.arrival_time_spec zX hp).1
 have hti:arrivalTime F.flow zX T p ∈ Ioo 0 T:=⟨hp.1.1.trans ht.1,ht.2⟩
 exact (zX.cont.continuousAt (Icc_mem_nhds hti.1 hti.2)).comp (F.arrivalTime_continuousAt zX hp)
lemma PhaseFlowOn.arrivalDirection_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalDirection F.flow zX T) p:=by
 have hn:arrivalRadius F.flow zX T p ≠ 0:=ne_of_gt (sub_pos.mpr (F.arrival_time_spec zX hp).1.1)
 exact ((F.arrivalRadius_continuousAt zX hp).inv₀ hn).smul
  ((F.arrivalFlow_continuousAt zX hp).fst.sub continuousAt_snd)
lemma PhaseFlowOn.arrivalVelocity_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalVelocity F.flow zX T) p :=
 (contDiff_velocity (k:=1)).continuous.continuousAt.comp
  (f:=fun q=>(zX (arrivalTime F.flow zX T q)).2)
  (F.arrivalFlow_continuousAt zX hp).snd
def DyadicWindow (k n:ℕ) (x:ℝ):Prop :=
 1/(2:ℝ)^k ≤ (2:ℝ)^n*x ∧ (2:ℝ)^n*x ≤ (2:ℝ)^k
lemma dyadicWindow_index_le {k n m:ℕ} {x:ℝ} (hn:DyadicWindow k n x) (hm:DyadicWindow k m x):m≤n+2*k:=by
  have hpk:0<(2:ℝ)^k:=by positivity
  have hx:0≤x:=by
    by_contra hh
    have he:=mul_neg_of_pos_of_neg (by positivity:0<(2:ℝ)^n) (lt_of_not_ge hh)
    have hp:0<1/(2:ℝ)^k:=by positivity
    linarith [hn.1]
  by_contra hnm
  have hi:n+(2*k+1) ≤ m:=by omega
  have he:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hi) hx
  have hlo:2*(2:ℝ)^k ≤ (2:ℝ)^(n+(2*k+1))*x:=by
    calc
      _ = (1/(2:ℝ)^k)*(2:ℝ)^(2*k+1):=by
        rw [pow_add,show 2*k=k*2 from Nat.mul_comm _ _,pow_mul]; norm_num; field_simp
      _ ≤ ((2:ℝ)^n*x)*(2:ℝ)^(2*k+1) :=
        mul_le_mul_of_nonneg_right hn.1 (by positivity)
      _ = _:=by rw [pow_add]; ring
  have hh:=hlo.trans (he.trans hm.2)
  linarith
lemma dyadicWindow_card_le (k:ℕ) (S:Finset ℕ) {x:ℝ} (hS:∀ n∈S,DyadicWindow k n x):S.card≤4*k+1:=by
  classical
  by_cases hs:S.Nonempty
  · obtain ⟨n,hn⟩:=hs
    have hsub:S⊆Finset.Icc (n-2*k) (n+2*k):=by
      intro m hm
      have hlo:=dyadicWindow_index_le (hS m hm) (hS n hn)
      have hhi:=dyadicWindow_index_le (hS n hn) (hS m hm)
      exact Finset.mem_Icc.mpr ⟨by omega,hhi⟩
    have hh:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hh
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
lemma dyadicWindow_pair_card_le (k:ℕ) (S:Finset (ℕ × ℕ)) {x y:ℝ} (hS:∀ n∈S,DyadicWindow k n.1 x ∧ DyadicWindow k n.2 y):S.card≤(4*k+1)^2:=by
  classical
  let A:=S.image Prod.fst
  let B:=S.image Prod.snd
  have hA:A.card≤4*k+1:=by
    apply dyadicWindow_card_le
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact (hS m hm).1
  have hB:B.card≤4*k+1:=by
    apply dyadicWindow_card_le
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact (hS m hm).2
  have hsub:S⊆A×ˢ B:=by
    intro n hn
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨n,hn,rfl⟩,
      Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩
  calc
    _ ≤ (A×ˢ B).card:=Finset.card_le_card hsub
    _ = A.card*B.card:=Finset.card_product _ _
    _ ≤ (4*k+1)*(4*k+1):=Nat.mul_le_mul hA hB
    _ = _:=(pow_two _).symm
lemma measurableSet_dyadicWindow (k n:ℕ):MeasurableSet {x:ℝ | DyadicWindow k n x} :=
 ((isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
  (isClosed_le (continuous_const.mul continuous_id) continuous_const)).measurableSet
def sameTimeBudgetSet (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (n:ℕ × ℕ):Set (ℝ × Phase) :=
 {p | p.1∈Ioo 0 T ∧ DyadicWindow k n.1 (q p.2.2)⁻¹ ∧
  DyadicWindow k n.2 ‖velocity p.2.2-velocity (zX p.1).2‖}
def arrivalFinalDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Vec) :=
 {p | p.1∈Ioo 0 T ∧ p.1+‖(zX T).1-p.2‖=T}
def arrivalBudgetSet (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (n:ℕ × ℕ):Set (ℝ × Phase) :=
 {p | DyadicWindow k n.1 (q p.2.2)⁻¹ ∧
  (( (p.1,p.2.1)∈arrivalDomain α zX T ∧
   DyadicWindow k n.2 (Real.sqrt ((1-dot (arrivalDirection α zX T (p.1,p.2.1))
    (arrivalVelocity α zX T (p.1,p.2.1)))/2))) ∨
  ((p.1,p.2.1)∈arrivalFinalDomain α zX T ∧
   DyadicWindow k n.2 (Real.sqrt ((1-dot ((T-p.1)⁻¹ • ((zX T).1-p.2.1))
    (velocity (zX T).2))/2))))}
lemma PhaseFlowOn.measurable_sameTimeBudgetSet {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (k:ℕ) (n:ℕ × ℕ):MeasurableSet (sameTimeBudgetSet F.flow zX T k n):=by
  classical
  let U:Set (ℝ × Phase):={p | p.1∈Ioo 0 T}
  have hU:IsOpen U:=isOpen_Ioo.preimage continuous_fst
  have hc:ContinuousOn (fun p:ℝ × Phase=>‖velocity p.2.2-velocity (zX p.1).2‖) U:=by
    intro p hp
    have hX:=(zX.cont.snd.continuousAt (Icc_mem_nhds hp.1 hp.2)).comp continuousAt_fst
    exact (((contDiff_velocity (k:=1)).continuous.continuousAt.comp (continuousAt_snd.snd)).sub
      ((contDiff_velocity (k:=1)).continuous.continuousAt.comp hX)).norm.continuousWithinAt
  have hm:Measurable (U.piecewise
      (fun p:ℝ × Phase=>‖velocity p.2.2-velocity (zX p.1).2‖) (fun _=>0)) :=
    hc.measurable_piecewise continuousOn_const hU.measurableSet
  have hq:Measurable (fun p:ℝ × Phase=>(q p.2.2)⁻¹) :=
    ((contDiff_q (k:=1)).continuous.measurable.comp (measurable_snd.snd)).inv
  have hh:=hU.measurableSet.inter ((measurableSet_dyadicWindow k n.1).preimage hq |>.inter
    ((measurableSet_dyadicWindow k n.2).preimage hm))
  convert hh using 1
  ext p
  constructor
  · rintro ⟨hp,hq,hb⟩
    refine ⟨hp,hq,?_⟩
    change DyadicWindow k n.2 (U.piecewise
      (fun p:ℝ × Phase=>‖velocity p.2.2-velocity (zX p.1).2‖) (fun _=>(0:ℝ)) p)
    rw [piecewise_eq_of_mem U _ _ (show p∈U from hp)]
    exact hb
  · rintro ⟨hp,hq,hb⟩
    change DyadicWindow k n.2 (U.piecewise
      (fun p:ℝ × Phase=>‖velocity p.2.2-velocity (zX p.1).2‖) (fun _=>(0:ℝ)) p) at hb
    rw [piecewise_eq_of_mem U _ _ hp] at hb
    exact ⟨hp,hq,hb⟩
lemma PhaseFlowOn.measurable_arrivalBudgetSet {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (k:ℕ) (n:ℕ × ℕ):MeasurableSet (arrivalBudgetSet F.flow zX T k n):=by
 classical
 let U:=arrivalDomain F.flow zX T
 let b:ℝ × Vec → ℝ:=fun p=>Real.sqrt ((1-dot
  (arrivalDirection F.flow zX T p) (arrivalVelocity F.flow zX T p))/2)
 have hb:ContinuousOn b U:=by
  intro p hp
  exact (((continuousAt_const.sub (continuous_dot.continuousAt.comp ((F.arrivalDirection_continuousAt zX hp).prodMk
   (F.arrivalVelocity_continuousAt zX hp)))).div_const 2).sqrt).continuousWithinAt
 have hm:Measurable (U.indicator b):=hb.measurable_piecewise continuousOn_const
  (F.isOpen_arrivalDomain zX).measurableSet
 have hopen:MeasurableSet {p | p∈U ∧ DyadicWindow k n.2 (b p)}:=by
  convert (F.isOpen_arrivalDomain zX).measurableSet.inter
   ((measurableSet_dyadicWindow k n.2).preimage hm) using 1
  ext p
  change (p∈U ∧ DyadicWindow k n.2 (b p)) ↔
   (p∈U ∧ DyadicWindow k n.2 (U.indicator b p))
  by_cases hp:p∈U <;> simp [hp]
 have hfinal:MeasurableSet (arrivalFinalDomain F.flow zX T) :=
  (measurable_fst (measurableSet_Ioo)).inter
   (measurableSet_eq_fun (measurable_fst.add (measurable_const.sub measurable_snd).norm) measurable_const)
 have hbfinal:Measurable (fun p:ℝ × Vec=>Real.sqrt ((1-dot
   ((T-p.1)⁻¹ • ((zX T).1-p.2)) (velocity (zX T).2))/2)):=by
  unfold dot
  fun_prop
 have hq:Measurable (fun p:ℝ × Phase=>(q p.2.2)⁻¹) :=
  ((contDiff_q (k:=1)).continuous.measurable.comp (measurable_snd.snd)).inv
 exact (measurableSet_dyadicWindow k n.1).preimage hq |>.inter
  ((hopen.union (hfinal.inter ((measurableSet_dyadicWindow k n.2).preimage hbfinal))).preimage
   (measurable_fst.prodMk measurable_snd.fst))
lemma dyadicWindow_sum_indicator {α:Type*} (k:ℕ) (S:Finset (ℕ × ℕ)) (G:ℕ × ℕ → Set α) (p:α) (e:ℝ≥0∞) {x y:ℝ} (hG:∀ n∈S,p∈G n → DyadicWindow k n.1 x ∧ DyadicWindow k n.2 y):(∑ n∈S,(G n).indicator (fun _=>e) p) ≤ ((4*k+1)^2:ℕ)*e:=by
 classical
 have hc:(S.filter (fun n=>p∈G n)).card≤(4*k+1)^2:=by
  apply dyadicWindow_pair_card_le
  intro n hn
  exact hG n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
 have heq:(∑ n∈S,(G n).indicator (fun _=>e) p)=
   (S.filter (fun n=>p∈G n)).card*e:=by
  simp only [Set.indicator]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
 rw [heq]
 exact mul_le_mul' (by exact_mod_cast hc) le_rfl
lemma jointBudget_pointwise (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (S:Finset (ℕ × ℕ)) (p:ℝ × Phase) (e:ℝ≥0∞):(∑ n∈S,((sameTimeBudgetSet α zX T k n).indicator (fun _=>e) p+ (arrivalBudgetSet α zX T k n).indicator (fun _=>e) p)) ≤ (3*(4*k+1)^2:ℕ)*e:=by
  classical
  let G₁:=sameTimeBudgetSet α zX T k
  let G₂:ℕ × ℕ → Set (ℝ × Phase):=fun n =>
    {r | DyadicWindow k n.1 (q r.2.2)⁻¹ ∧
      (r.1,r.2.1)∈arrivalDomain α zX T ∧
      DyadicWindow k n.2 (Real.sqrt ((1-dot (arrivalDirection α zX T (r.1,r.2.1))
        (arrivalVelocity α zX T (r.1,r.2.1)))/2))}
  let G₃:ℕ × ℕ → Set (ℝ × Phase):=fun n =>
    {r | DyadicWindow k n.1 (q r.2.2)⁻¹ ∧
      (r.1,r.2.1)∈arrivalFinalDomain α zX T ∧
      DyadicWindow k n.2 (Real.sqrt ((1-dot ((T-r.1)⁻¹ • ((zX T).1-r.2.1))
        (velocity (zX T).2))/2))}
  have h₁:=dyadicWindow_sum_indicator k S G₁ p e
    (fun n _ hn=>hn.2)
  have h₂:=dyadicWindow_sum_indicator k S G₂ p e
    (fun n _ hn=>⟨hn.1,hn.2.2⟩)
  have h₃:=dyadicWindow_sum_indicator k S G₃ p e
    (fun n _ hn=>⟨hn.1,hn.2.2⟩)
  have hpart (n:ℕ × ℕ):(arrivalBudgetSet α zX T k n).indicator (fun _=>e) p ≤
      (G₂ n).indicator (fun _=>e) p+(G₃ n).indicator (fun _=>e) p:=by
    by_cases hp:p∈arrivalBudgetSet α zX T k n
    · rw [indicator_of_mem hp]
      rcases hp.2 with h|h
      · have hh:p∈G₂ n:=⟨hp.1,h⟩
        rw [indicator_of_mem hh]
        exact le_add_right le_rfl
      · have hh:p∈G₃ n:=⟨hp.1,h⟩
        rw [indicator_of_mem hh]
        exact le_add_left le_rfl
    · rw [indicator_of_notMem hp]; exact zero_le
  calc
    _ ≤ ∑ n∈S,((G₁ n).indicator (fun _=>e) p+
        ((G₂ n).indicator (fun _=>e) p+(G₃ n).indicator (fun _=>e) p)) :=
      Finset.sum_le_sum (fun n _=>add_le_add le_rfl (hpart n))
    _ = (∑ n∈S,(G₁ n).indicator (fun _=>e) p)+
        ((∑ n∈S,(G₂ n).indicator (fun _=>e) p)+(∑ n∈S,(G₃ n).indicator (fun _=>e) p)):=by
      simp only [Finset.sum_add_distrib]
    _ ≤ ((4*k+1)^2:ℕ)*e+(((4*k+1)^2:ℕ)*e+((4*k+1)^2:ℕ)*e):=add_le_add h₁ (add_le_add h₂ h₃)
    _ = _:=by push_cast; ring
def prefixPhaseEnergy (s:Solution) (T:ℝ):ℝ × Phase → ℝ≥0∞ :=
 (Icc 0 T ×ˢ (univ:Set Phase)).indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p))
lemma EnergyPrefix.measurable_prefixPhaseEnergy {s:Solution} {T:ℝ} (hs:EnergyPrefix s T):Measurable (prefixPhaseEnergy s T):=by
  classical
  have hc:ContinuousOn (fun p:ℝ × Phase=>ENNReal.ofReal (q p.2.2*s.f p))
      (Icc 0 T ×ˢ (univ:Set Phase)) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((contDiff_q (k:=1)).continuous.comp (continuous_snd.snd)).continuousOn).mul hs.f_smooth.continuousOn)
  unfold prefixPhaseEnergy
  convert hc.measurable_piecewise (continuousOn_const (c:=(0:ℝ≥0∞)))
    (measurableSet_Icc.prod MeasurableSet.univ) using 1
  ext p
  by_cases hp:p∈Icc 0 T ×ˢ (univ:Set Phase)
  · rw [indicator_of_mem hp,piecewise_eq_of_mem _ _ _ hp]
  · rw [indicator_of_notMem hp,piecewise_eq_of_notMem _ _ _ hp]
def jointEnergyBudget (s:Solution) (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (a b I:ℝ) (n:ℕ × ℕ):ℝ≥0∞ :=
 (ENNReal.ofReal I)⁻¹*∫⁻ t in Icc a b,∫⁻ z:Phase,
  (sameTimeBudgetSet α zX T k n).indicator (prefixPhaseEnergy s T) (t,z)+
  (arrivalBudgetSet α zX T k n).indicator (prefixPhaseEnergy s T) (t,z)
lemma jointEnergyBudget_eq {s:Solution} {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {T:ℝ} (k:ℕ) {a b I:ℝ} (hJ:Icc a b⊆Icc (0:ℝ) T) (n:ℕ × ℕ):jointEnergyBudget s α zX T k a b I n=(ENNReal.ofReal I)⁻¹*∫⁻ t in Icc a b,∫⁻ z:Phase,(sameTimeBudgetSet α zX T k n).indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p)) (t,z)+ (arrivalBudgetSet α zX T k n).indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p)) (t,z):=by
 unfold jointEnergyBudget
 congr 1
 apply setLIntegral_congr_fun measurableSet_Icc
 intro t ht
 apply lintegral_congr
 intro z
 have he:prefixPhaseEnergy s T (t,z)=ENNReal.ofReal (q z.2*s.f (t,z)) :=
  by simp only [prefixPhaseEnergy,indicator_of_mem (show (t,z)∈Icc 0 T ×ˢ (univ:Set Phase) from ⟨hJ ht,mem_univ _⟩)]
 by_cases h₁:(t,z)∈sameTimeBudgetSet α zX T k n <;>
  by_cases h₂:(t,z)∈arrivalBudgetSet α zX T k n <;> simp [h₁,h₂,he]
lemma PhaseFlowOn.jointEnergyBudget_sum_bound {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (k:ℕ) {a b I:ℝ} (hJ:Icc a b⊆Icc (0:ℝ) T) (S:Finset (ℕ × ℕ)):∑ n∈S,jointEnergyBudget s F.flow zX T k a b I n ≤ (ENNReal.ofReal I)⁻¹*(3*(4*k+1)^2:ℕ)*ENNReal.ofReal (b-a)*ENNReal.ofReal (s.E_cap):=by
  classical
  let g:ℕ × ℕ → ℝ × Phase → ℝ≥0∞:=fun n p =>
    (sameTimeBudgetSet F.flow zX T k n).indicator (prefixPhaseEnergy s T) p+
    (arrivalBudgetSet F.flow zX T k n).indicator (prefixPhaseEnergy s T) p
  have hg (n:ℕ × ℕ):Measurable (g n) :=
    ((hs.measurable_prefixPhaseEnergy).indicator (F.measurable_sameTimeBudgetSet zX k n)).add
      ((hs.measurable_prefixPhaseEnergy).indicator (F.measurable_arrivalBudgetSet zX k n))
  have hint (t:ℝ) (ht:t∈Icc a b) :
      (∫⁻ z:Phase,∑ n∈S,g n (t,z)) ≤ (3*(4*k+1)^2:ℕ)*
        ENNReal.ofReal (s.E_cap):=by
    calc
      _ ≤ ∫⁻ z:Phase,(3*(4*k+1)^2:ℕ)*prefixPhaseEnergy s T (t,z) :=
        lintegral_mono (fun z=>jointBudget_pointwise F.flow zX T k S (t,z) (prefixPhaseEnergy s T (t,z)))
      _ = (3*(4*k+1)^2:ℕ)*(∫⁻ z:Phase,ENNReal.ofReal (q z.2*s.f (t,z))):=by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        congr 1
        apply lintegral_congr
        intro z
        simp only [prefixPhaseEnergy,indicator_of_mem
          (show (t,z)∈Icc 0 T ×ˢ (univ:Set Phase) from ⟨hJ ht,mem_univ _⟩)]
      _ ≤ _:=mul_le_mul' le_rfl (hs.phase_energy_bound (hJ ht))
  have heq:(∑ n∈S,jointEnergyBudget s F.flow zX T k a b I n)=
      (ENNReal.ofReal I)⁻¹*(∫⁻ t in Icc a b,∫⁻ z:Phase,∑ n∈S,g n (t,z)):=by
    change (∑ n∈S,(ENNReal.ofReal I)⁻¹*(∫⁻ t in Icc a b,∫⁻ z:Phase,g n (t,z)))=_
    rw [← Finset.mul_sum]
    congr 1
    rw [← lintegral_finsetSum S (fun n _=>(hg n).lintegral_prod_right')]
    apply lintegral_congr
    intro t
    exact (lintegral_finsetSum S (fun n _=>(hg n).comp (measurable_const.prodMk measurable_id))).symm
  rw [heq]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹*(∫⁻ t in Icc a b,
        (3*(4*k+1)^2:ℕ)*ENNReal.ofReal (s.E_cap)) :=
      mul_le_mul' le_rfl (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hint))
    _ = _:=by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      ac_rfl
lemma PhaseFlowOn.jointEnergyBudget_tsum_bound {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (k:ℕ) {a b I:ℝ} (hJ:Icc a b⊆Icc (0:ℝ) T):∑' n:ℕ × ℕ,jointEnergyBudget s F.flow zX T k a b I n ≤ (ENNReal.ofReal I)⁻¹*(3*(4*k+1)^2:ℕ)*ENNReal.ofReal (b-a)*ENNReal.ofReal (s.E_cap):=by
 rw [ENNReal.tsum_eq_iSup_sum]
 exact iSup_le (F.jointEnergyBudget_sum_bound hs zX k hJ)
lemma PhaseFlowOn.jointEnergyBudget_uniform {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (k:ℕ) {a b I C:ℝ} (hJ:Icc a b⊆Icc (0:ℝ) T) (hI:0<I) (hC:0≤C) (hlen:b-a≤C*I):∑' n:ℕ × ℕ,jointEnergyBudget s F.flow zX T k a b I n ≤ (3*(4*k+1)^2:ℕ)*ENNReal.ofReal C*ENNReal.ofReal (s.E_cap):=by
  have hnorm:(ENNReal.ofReal I)⁻¹*ENNReal.ofReal (b-a)≤ENNReal.ofReal C:=by
    calc
      _ ≤ (ENNReal.ofReal I)⁻¹*ENNReal.ofReal (C*I) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlen)
      _ = ENNReal.ofReal C:=by
        rw [ENNReal.ofReal_mul hC,mul_left_comm,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top,mul_one]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹*(3*(4*k+1)^2:ℕ)*ENNReal.ofReal (b-a) *
        ENNReal.ofReal (s.E_cap) :=
      F.jointEnergyBudget_tsum_bound hs zX k hJ
    _ = (3*(4*k+1)^2:ℕ)*((ENNReal.ofReal I)⁻¹*ENNReal.ofReal (b-a)) *
        ENNReal.ofReal (s.E_cap):=by ac_rfl
    _ ≤ _:=mul_le_mul' (mul_le_mul' le_rfl hnorm) le_rfl
lemma stable_positive_projection {v w:Vec} {c:ℝ} (hc:0<c) (hv:c≤‖v‖) (hw:‖w-v‖≤c/2):c/2 ≤ dot (‖v‖⁻¹ • v) w:=by
 have hv0:0<‖v‖:=hc.trans_le hv
 have he:‖‖v‖⁻¹ • v‖=1:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv0),inv_mul_cancel₀ hv0.ne']
 have hdot:dot (‖v‖⁻¹ • v) v=‖v‖:=by
  rw [dot_smul_left,dot_self]
  field_simp
 have hh:=dot_le_norm (‖v‖⁻¹ • v) (v-w)
 rw [he,one_mul,norm_sub_rev,dot_sub_right,hdot] at hh
 linarith
lemma PhaseFlowOn.label_energy_bound {s:Solution} {T t:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (ht:t ∈ Icc 0 T):(∫⁻ z:Phase,ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z))) ≤ ENNReal.ofReal (s.E_cap):=by
  calc
    _ = ∫⁻ z:Phase,ENNReal.ofReal (q (F.flow z t).2*s.f (t,F.flow z t)):=by
      apply lintegral_congr
      intro z
      rw [F.transport hs.f_smooth hs.vlasov ht,ENNReal.ofReal_mul (q_pos _).le]
    _ = ∫⁻ z:Phase,ENNReal.ofReal (q z.2*s.f (t,z)):=by
      exact F.lintegral_comp ht (fun z=>ENNReal.ofReal (q z.2*s.f (t,z)))
    _ ≤ _:=hs.phase_energy_bound ht
lemma PhaseFlowOn.label_occupation_cell_bound {s:Solution} {T t p D:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (ht:t ∈ Icc 0 T) {H:Phase → Set ℝ} (hduration:∀ z,volume (H z) ≤ ENNReal.ofReal D) (hmom:∀ z,(H z).Nonempty → p≤q (F.flow z t).2):ENNReal.ofReal p*labelOccupation (fun z=>s.f (0,z)) H ≤ ENNReal.ofReal D*ENNReal.ofReal (s.E_cap):=by
  unfold labelOccupation
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ z:Phase,ENNReal.ofReal D *
        (ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z))):=by
      apply lintegral_mono
      intro z
      by_cases hh:(H z).Nonempty
      · have hd:=mul_le_mul' (ENNReal.ofReal_le_ofReal (hmom z hh)) (hduration z)
        have hh:=mul_le_mul_right hd (ENNReal.ofReal (s.f (0,z)))
        simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
      · have hz:H z=∅:=not_nonempty_iff_eq_empty.mp hh
        simp only [hz,measure_empty,mul_zero,zero_le]
    _ = ENNReal.ofReal D*∫⁻ z:Phase,
        ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _:=mul_le_mul_right (F.label_energy_bound hs ht) _
lemma stable_cell_duration {X Y a u:ℝ → Vec} {C H:Set ℝ} {v:Vec} {c R:ℝ} (hC:Convex ℝ C) (hHC:H ⊆ C) (hc:0<c) (hv:c≤‖v‖) (hXc:ContinuousOn X C) (hYc:ContinuousOn Y C) (hX:∀ r ∈ interior C,HasDerivAt X (a r) r) (hY:∀ r ∈ interior C,HasDerivAt Y (u r) r) (hvel:∀ r ∈ interior C,‖u r-a r-v‖≤c/2) (hsep:∀ r ∈ H,‖Y r-X r‖≤R):volume H ≤ ENNReal.ofReal (4*R/c):=by
 have he:‖‖v‖⁻¹ • v‖=1:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hc.trans_le hv)),
   inv_mul_cancel₀ (hc.trans_le hv).ne']
 have hh:=projected_hit_duration (e:=‖v‖⁻¹ • v) hC hHC (half_pos hc)
  hXc hYc hX hY (fun r hr=>stable_positive_projection hc hv (hvel r hr))
  (fun r hr=>by
   rw [dot_eq_inner]
   exact (abs_real_inner_le_norm (‖v‖⁻¹ • v) (Y r-X r)).trans (by
    simpa only [he,one_mul] using hsep r hr))
 have hid:2*R/(c/2)=4*R/c:=by ring
 simpa only [hid] using hh
def pCl (T t:ℝ):ℝ:=max 0 (min T t)
lemma prefixClamp_mem {T:ℝ} (hT:0≤T) (t:ℝ):pCl T t∈Icc 0 T :=
 ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
lemma prefixClamp_eq {T t:ℝ} (ht:t∈Icc 0 T):pCl T t=t:=by
 simp [pCl,min_eq_right ht.2,max_eq_right ht.1]
def prefixFlow (α:Phase → ℝ → Phase) (T:ℝ) (z:Phase) (t:ℝ):Phase :=
 α z (pCl T t)
def pCrv (T:ℝ) (zX:ℝ → Phase) (t:ℝ):Phase :=
 zX (pCl T t)
lemma ReceiverCurve.continuous_prefixCurve {T:ℝ} (zX:ReceiverCurve T) (hT:0 ≤ T):Continuous (pCrv T zX) :=
 zX.cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (prefixClamp_mem hT)
lemma PhaseFlowOn.continuous_prefixFlow {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T):Continuous (fun p:ℝ × Phase=>prefixFlow F.flow T p.2 p.1):=by
 apply (F.continuousOn_joint hT hs.E_smooth.continuousOn hs.B_smooth.continuousOn).comp_continuous
  ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
 intro p
 exact ⟨prefixClamp_mem hT p.1,mem_univ _⟩
structure ClosedConeBin where
 (rmin rmax qmin qmax wmin wmax dmin dmax Dmin Dmax emin emax:ℝ)
def InClosedConeBin (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (t r:ℝ) (z:Phase):Prop :=
 let R:=t-r
 let Δ:=(zX t).1-(α z r).1
 let u:=velocity (α z r).2
 let a:=velocity (zX t).2
 R=‖Δ‖ ∧ R∈Icc B.rmin B.rmax ∧ q (α z r).2∈Icc B.qmin B.qmax ∧
  q (zX t).2∈Icc B.wmin B.wmax ∧
  R-dot Δ u∈Icc (R*B.dmin) (R*B.dmax) ∧
  R-dot Δ a∈Icc (R*B.Dmin) (R*B.Dmax) ∧
  1-dot a u∈Icc B.emin B.emax
lemma inClosedConeBin_iff {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {z:Phase} {B:ClosedConeBin} {t r:ℝ} (hR:0<t-r):InClosedConeBin α zX B t r z ↔ t-r=‖(zX t).1-(α z r).1‖ ∧ t-r∈Icc B.rmin B.rmax ∧ q (α z r).2∈Icc B.qmin B.qmax ∧ q (zX t).2∈Icc B.wmin B.wmax ∧ 1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) (velocity (α z r).2)∈Icc B.dmin B.dmax ∧ 1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) (velocity (zX t).2)∈Icc B.Dmin B.Dmax ∧ 1-dot (velocity (zX t).2) (velocity (α z r).2)∈Icc B.emin B.emax:=by
 have he (v:Vec) :
   1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) v=
    ((t-r)-dot ((zX t).1-(α z r).1) v)/(t-r):=by
  rw [dot_smul_left]
  field_simp
 simp only [InClosedConeBin,he,mem_Icc]
 rw [le_div_iff₀ hR,div_le_iff₀ hR,le_div_iff₀ hR,div_le_iff₀ hR]
 simp only [mul_comm]
lemma isClosed_inClosedConeBin {α:Phase → ℝ → Phase} (hα:Continuous (fun p:ℝ × Phase=>α p.2 p.1)) {zX:ℝ → Phase} (hzX:Continuous zX) (B:ClosedConeBin):IsClosed {p:ℝ × ℝ × Phase | InClosedConeBin α zX B p.1 p.2.1 p.2.2}:=by
 have hX:Continuous (fun p:ℝ × ℝ × Phase=>zX p.1):=hzX.comp continuous_fst
 have hY:=hα.comp (continuous_snd.fst.prodMk continuous_snd.snd :
  Continuous (fun p:ℝ × ℝ × Phase=>(p.2.1,p.2.2)))
 have hR:Continuous (fun p:ℝ × ℝ × Phase=>p.1-p.2.1):=continuous_fst.sub continuous_snd.fst
 have hΔ:=hX.fst.sub hY.fst
 have hu:=(contDiff_velocity (k:=1)).continuous.comp hY.snd
 have ha:=(contDiff_velocity (k:=1)).continuous.comp hX.snd
 have hd:=hR.sub (continuous_dot.comp (hΔ.prodMk hu))
 have hD:=hR.sub (continuous_dot.comp (hΔ.prodMk ha))
 have he:=continuous_const.sub (continuous_dot.comp (ha.prodMk hu)) (f:=fun _=>(1:ℝ))
 have hq:=(contDiff_q (k:=1)).continuous.comp hY.snd
 have hw:=(contDiff_q (k:=1)).continuous.comp hX.snd
 exact (isClosed_eq hR hΔ.norm).inter
  ((isClosed_Icc.preimage hR).inter ((isClosed_Icc.preimage hq).inter
   ((isClosed_Icc.preimage hw).inter
    (((isClosed_le (hR.mul continuous_const) hd).inter (isClosed_le hd (hR.mul continuous_const))).inter
     (((isClosed_le (hR.mul continuous_const) hD).inter (isClosed_le hD (hR.mul continuous_const))).inter
      (isClosed_Icc.preimage he))))))
lemma PhaseFlowOn.compact_closed_bin_hit_labels {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S):IsCompact {z | z∈S ∧ ∃ t∈Icc 0 T,∃ r∈Icc 0 T,t∈Icc a b ∧ r∈Icc c d ∧ InClosedConeBin F.flow zX B t r z}:=by
  let H:Set (ℝ × ℝ × Phase):={p | p.1∈Icc a b ∧ p.2.1∈Icc c d ∧
    InClosedConeBin (prefixFlow F.flow T) (pCrv T zX) B p.1 p.2.1 p.2.2}
  have hH:IsClosed H:=(isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd.fst).inter
      (isClosed_inClosedConeBin (F.continuous_prefixFlow hs hT) (zX.continuous_prefixCurve hT) B))
  convert compact_hit_labels hS hH using 1
  ext z
  constructor
  · rintro ⟨hz,t,ht,r,hr,htJ,hrC,hbin⟩
    refine ⟨hz,t,ht,r,hr,htJ,hrC,?_⟩
    simpa only [InClosedConeBin,prefixFlow,pCrv,prefixClamp_eq ht,prefixClamp_eq hr] using hbin
  · rintro ⟨hz,t,ht,r,hr,htJ,hrC,hbin⟩
    refine ⟨hz,t,ht,r,hr,htJ,hrC,?_⟩
    simpa only [InClosedConeBin,prefixFlow,pCrv,prefixClamp_eq ht,prefixClamp_eq hr] using hbin
lemma sum_cell_lintegral_le {ι:Type*} (S:Finset ι) (a b:ι → ℝ) (g:ℝ → ℝ≥0∞) {J:Set ℝ} (hdisj:Set.PairwiseDisjoint (↑S) (fun i=>Ioc (a i) (b i))) (hsub:∀ i∈S,Ioc (a i) (b i)⊆J):(∑ i∈S,∫⁻ t in Icc (a i) (b i),g t)≤∫⁻ t in J,g t:=by
 have he (i:ι):(∫⁻ t in Icc (a i) (b i),g t)=(∫⁻ t in Ioc (a i) (b i),g t):=by
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=a i) (b:=b i))]
 simp_rw [he]
 rw [← lintegral_biUnion_finset hdisj (fun _ _=>measurableSet_Ioc)]
 exact lintegral_mono_set (iUnion₂_subset fun i hi=>hsub i hi)
lemma actual_small_sector_velocity {v w n:Vec} {φ:ℝ} (hn:‖n‖=1) (hφ:0 ≤ φ) (hw:(q w)⁻¹ ≤ φ/4) (hsource:‖n-velocity v‖ ≤ φ/4) (hlo:φ^2/2 ≤ 1-dot n (velocity w)) (hhi:1-dot n (velocity w) ≤ 8*φ^2):φ/2 ≤ ‖velocity v-velocity w‖ ∧ ‖velocity v-velocity w‖ ≤ 5*φ:=by
  have hid:=cone_angle_identity w n hn
  have hi0:0 ≤ (q w)⁻¹:=inv_nonneg.mpr (q_pos w).le
  have hi2:=mul_self_le_mul_self hi0 hw
  have hna0:=norm_nonneg (n-velocity w)
  have hnalow:3*φ/4 ≤ ‖n-velocity w‖:=by nlinarith
  have hnahi:‖n-velocity w‖ ≤ 4*φ:=by nlinarith [sq_nonneg ((q w)⁻¹)]
  have hlo':‖n-velocity w‖ ≤ ‖n-velocity v‖+‖velocity v-velocity w‖:=by
    calc
      _ = ‖(n-velocity v)+(velocity v-velocity w)‖:=by congr 1; abel
      _ ≤ _:=norm_add_le _ _
  have hhi':‖velocity v-velocity w‖ ≤ ‖n-velocity v‖+‖n-velocity w‖:=by
    calc
      _ = ‖(velocity v-n)+(n-velocity w)‖:=by congr 1; abel
      _ ≤ ‖velocity v-n‖+‖n-velocity w‖:=norm_add_le _ _
      _ = _:=by rw [norm_sub_rev (velocity v) n]
  exact ⟨by linarith,by linarith⟩
lemma stopping_modulus_on_stability_scale {M A P L massScale ang C ℓ Q:ℝ} (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hom:0 < ang) (hC:0 < C) (hℓ:0 ≤ ℓ) (hQ:0 < Q) (hlen:ℓ ≤ (C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang)))⁻¹^2):M*P*Real.sqrt ℓ+2*A*ℓ*P^2*L/Q ≤ massScale*ang/C+2*massScale^2*ang/(C^2*Q):=by
  let R:=C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang))
  have hR:0 < R:=mul_pos (mul_pos hC (div_pos hP hm))
    (add_pos_of_pos_of_nonneg (div_pos hM hom) (Real.sqrt_nonneg _))
  have hsqrt:Real.sqrt ℓ ≤ R⁻¹:=by
    calc
      _ ≤ Real.sqrt (R⁻¹^2):=Real.sqrt_le_sqrt hlen
      _ = _:=Real.sqrt_sq (inv_nonneg.mpr hR.le)
  have hfirst:M*P*R⁻¹ ≤ massScale*ang/C:=by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hR hC]
    have he:massScale*ang*R=M*P*C+massScale*ang*(C*(P/massScale))*Real.sqrt (A*L/ang):=by
      dsimp [R]
      field_simp
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hs0:0 ≤ A*L/ang:=by positivity
  have hs:C*(P/massScale)*Real.sqrt (A*L/ang) ≤ R:=by
    dsimp [R]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (div_nonneg hM.le hom.le)) (by positivity)
  have hs2:=(sq_le_sq₀ (by positivity:0 ≤ C*(P/massScale)*Real.sqrt (A*L/ang)) hR.le).mpr hs
  rw [mul_pow,Real.sq_sqrt hs0] at hs2
  have hlen':ℓ*R^2 ≤ 1:=by
    change ℓ ≤ R⁻¹^2 at hlen
    have hh:=mul_le_mul_of_nonneg_right hlen (sq_nonneg R)
    simpa only [← mul_pow,inv_mul_cancel₀ hR.ne',one_pow] using hh
  have hproduct:ℓ*(C*(P/massScale))^2*(A*L/ang) ≤ 1:=by
    calc
      _ = ℓ*((C*(P/massScale))^2*(A*L/ang)):=by ring
      _ ≤ ℓ*R^2:=mul_le_mul_of_nonneg_left hs2 hℓ
      _ ≤ 1:=hlen'
  have hbase:A*ℓ*P^2*L ≤ massScale^2*ang/C^2:=by
    rw [le_div_iff₀ (sq_pos_of_pos hC)]
    have hh:=mul_le_mul_of_nonneg_right hproduct (by positivity:0 ≤ massScale^2*ang)
    have he:(ℓ*(C*(P/massScale))^2*(A*L/ang))*(massScale^2*ang)=(A*ℓ*P^2*L)*C^2:=by
      field_simp
    simpa only [he,one_mul] using hh
  apply add_le_add ((mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hM.le hP.le)).trans hfirst)
  have hh:=mul_le_mul_of_nonneg_left hbase (show 0 ≤ 2/Q by positivity)
  convert hh using 1 <;> ring
lemma IncBoot.velocity_stability_scale {V:ℝ → Vec} {T M A P L a b r massScale ang C:ℝ} (H:IncBoot V T M A P L) (ha:0 ≤ a) (hb:b ≤ T) (hr:r∈Icc a b) (hV:ContinuousOn V (Icc a b)) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hom:0 < ang) (hom1:ang ≤ 1) (hC:128 ≤ C) (hmq:massScale ≤ q (V r)) (hlen:b-a ≤ (C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang)))⁻¹^2):∀ t∈Icc a b,‖V t-V r‖ ≤ massScale*ang/64 ∧ ‖velocity (V t)-velocity (V r)‖ ≤ ang/32 ∧ q (V r)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V r):=by
 have hC0:0 < C:=by linarith
 have hε:massScale*ang/64 < q (V r)/2:=by
  have hh:=mul_le_mul_of_nonneg_left hom1 hm.le
  nlinarith [q_pos (V r)]
 have hst:=stopping_modulus_on_stability_scale hM hA hP hL hm hom hC0
  (sub_nonneg.mpr (hr.1.trans hr.2)) (q_pos (V r)) hlen
 have he₁:massScale*ang/C ≤ massScale*ang/128:=div_le_div_of_nonneg_left (by positivity) (by norm_num) hC
 have he₂:2*massScale^2*ang/(C^2*q (V r)) ≤ massScale*ang/128:=by
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hC0) (q_pos _)) (by norm_num:(0:ℝ) < 128)]
  have hC2:(256:ℝ) ≤ C^2:=by nlinarith
  have hh:=mul_le_mul_of_nonneg_left hmq (sq_nonneg C)
  have hh':256*massScale ≤ C^2*q (V r) :=
   (mul_le_mul_of_nonneg_right hC2 hm.le).trans hh
  have hfinal:=mul_le_mul_of_nonneg_left hh' (by positivity:0 ≤ massScale*ang)
  nlinarith
 have hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V r) ≤ massScale*ang/64:=by
  linarith
 intro t ht
 obtain ⟨hg,hu,hq⟩:=H.velocity_stopped_about ha hb hr hV hM.le hA hP.le hL hε hstep t ht
 refine ⟨hg,hu.trans ?_,hq⟩
 rw [div_le_iff₀ (q_pos _)]
 have hh:=mul_le_mul_of_nonneg_right hmq (show 0 ≤ ang/32 by positivity)
 nlinarith
def sourceCellLast (T len:ℝ):ℕ:=⌊T/len⌋₊
def sourceCellLo (len:ℝ) (i:ℕ):ℝ:=i*len
def sourceCellHi (T len:ℝ) (i:ℕ):ℝ:=min T ((i+1:ℕ)*len)
def sSC (T len a b r:ℝ):Finset ℕ:=by
 classical
 exact (Finset.range (sourceCellLast T len+1)).filter fun i =>
  sourceCellLo len i ≤ b ∧ a-r ≤ sourceCellHi T len i
lemma sourceCellLast_le {T len:ℝ} (hT:0 ≤ T) (hlen:0 < len):(sourceCellLast T len:ℝ)*len ≤ T:=by
 exact (le_div_iff₀ hlen).mp (Nat.floor_le (div_nonneg hT hlen.le))
lemma sourceCell_mem_prefix {T len:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i ≤ sourceCellLast T len):0 ≤ sourceCellLo len i ∧ sourceCellLo len i ≤ sourceCellHi T len i ∧ sourceCellHi T len i ≤ T ∧ sourceCellHi T len i-sourceCellLo len i ≤ len:=by
 have hil:(i:ℝ)*len ≤ T:=(mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hlen.le).trans
  (sourceCellLast_le hT hlen)
 have his:(i:ℝ) ≤ (i+1:ℕ):=by exact_mod_cast Nat.le_succ i
 have hull:(i:ℝ)*len ≤ (i+1:ℕ)*len:=mul_le_mul_of_nonneg_right his hlen.le
 refine ⟨by dsimp [sourceCellLo]; positivity,le_min hil hull,min_le_left _ _,?_⟩
 have hh:sourceCellHi T len i ≤ (i:ℝ)*len+len:=by
  unfold sourceCellHi
  simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using (min_le_right T ((i+1:ℕ)*len))
 dsimp [sourceCellLo]
 linarith
lemma sourceCell_full {T len:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i < sourceCellLast T len):sourceCellHi T len i-sourceCellLo len i=len:=by
 have hh:((i+1:ℕ):ℝ)*len ≤ T :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) hlen.le).trans
   (sourceCellLast_le hT hlen)
 unfold sourceCellHi sourceCellLo
 rw [min_eq_right hh]
 push_cast
 ring
lemma sourceCell_cover {T len t:ℝ} (hlen:0 < len) (ht:t ∈ Icc 0 T):∃ i ≤ sourceCellLast T len,t ∈ Icc (sourceCellLo len i) (sourceCellHi T len i):=by
  let i:=⌊t/len⌋₊
  have hi:i ≤ sourceCellLast T len:=Nat.floor_mono ((div_le_div_iff_of_pos_right hlen).mpr ht.2)
  refine ⟨i,hi,?_,le_min ht.2 ?_⟩
  · exact (le_div_iff₀ hlen).mp (Nat.floor_le (div_nonneg ht.1 hlen.le))
  · have hh:=Nat.lt_floor_add_one (t/len)
    apply le_of_lt
    have hf:=(div_lt_iff₀ hlen).mp hh
    simpa only [Nat.cast_add,Nat.cast_one] using hf
lemma selectedSourceCells_cover {T len a b r:ℝ} (hlen:0 < len):Icc (max 0 (a-r)) (min T b) ⊆ ⋃ i ∈ sSC T len a b r,Icc (sourceCellLo len i) (sourceCellHi T len i):=by
 intro t ht
 obtain ⟨i,hi,htC⟩:=sourceCell_cover hlen ⟨(le_max_left _ _).trans ht.1,ht.2.trans (min_le_left _ _)⟩
 refine mem_iUnion₂.mpr ⟨i,?_,htC⟩
 classical
 exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
  htC.1.trans (ht.2.trans (min_le_right _ _)),
  (le_max_right _ _).trans (ht.1.trans htC.2)⟩
lemma selectedSourceCells_subset_prefix {T len a b r:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i ∈ sSC T len a b r):0 ≤ sourceCellLo len i ∧ sourceCellLo len i ≤ sourceCellHi T len i ∧ sourceCellHi T len i ≤ T ∧ sourceCellHi T len i-sourceCellLo len i ≤ len:=by
 classical
 exact sourceCell_mem_prefix hT hlen (by
  have hh:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  omega)
lemma selectedSourceCells_enlargement {T len a b r:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i ∈ sSC T len a b r):Icc (sourceCellLo len i) (sourceCellHi T len i) ⊆ Icc (max 0 (a-r-len)) (min T (b+len)):=by
 have hc:=selectedSourceCells_subset_prefix hT hlen hi
 have hh:=(Finset.mem_filter.mp hi).2
 intro t ht
 refine ⟨max_le (hc.1.trans ht.1) ?_,le_min (ht.2.trans hc.2.2.1) ?_⟩ <;> linarith [hc.2.2.2,hh.1,hh.2,ht.1,ht.2]
lemma sourceCells_pairwise_disjoint {T len:ℝ} (hlen:0 < len):Pairwise fun i j:ℕ=>Disjoint (Ioc (sourceCellLo len i) (sourceCellHi T len i)) (Ioc (sourceCellLo len j) (sourceCellHi T len j)):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  have hd (k:ℕ):sourceCellHi T len k ≤ ((k+1:ℕ):ℝ)*len:=min_le_right _ _
  rcases lt_or_gt_of_ne hij with hh | hh
  · have hle:((i+1:ℕ):ℝ)*len ≤ (j:ℝ)*len :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hh) hlen.le
    exact (not_lt_of_ge ((hi.2.trans (hd i)).trans hle)) hj.1
  · have hle:((j+1:ℕ):ℝ)*len ≤ (i:ℝ)*len :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hh) hlen.le
    exact (not_lt_of_ge ((hj.2.trans (hd j)).trans hle)) hi.1
lemma dyadicWindow_single_sum_indicator {α : Type*} (k : ℕ) (S : Finset ℕ)
    (G : ℕ → Set α) (p : α) (e : ℝ≥0∞) {x : ℝ}
    (hG : ∀ n∈S, p∈G n → DyadicWindow k n x) :
    (∑ n∈S, (G n).indicator (fun _ => e) p) ≤ (4*k+1 : ℕ)*e := by
  classical
  have hc : (S.filter (fun n => p∈G n)).card≤4*k+1 := by
    apply dyadicWindow_card_le
    intro n hn
    exact hG n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  have heq : (∑ n∈S, (G n).indicator (fun _ => e) p)=
      (S.filter (fun n => p∈G n)).card*e := by
    simp only [Set.indicator]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
  rw [heq]
  exact mul_le_mul' (by exact_mod_cast hc) le_rfl
lemma finset_sum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (S : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ i∈S, ∫⁻ x, f i x ∂μ) ≤ ∫⁻ x, ∑ i∈S, f i x ∂μ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
def rAS (a : ℝ → Vec) (k j : ℕ) (t : ℝ) : Set Sphere :=
  {n | DyadicWindow k j (Real.sqrt ((1-dot n.1 (a t))/2))}
def gFBCM (s : Solution) (X a : ℝ → Vec) (k j : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Icc 0 t, ∫⁻ n : Sphere,
    (rAS a k j t).indicator (fun n =>
      ENNReal.ofReal ((t-r)^2 * goodField (s.E (r,X t-(t-r) • n.1))
        (s.B (r,X t-(t-r) • n.1)) n.1^2)) n ∂sphM
def gFB (s : Solution) (X a : ℝ → Vec) (k : ℕ) (lo hi I : ℝ) (j : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi, gFBCM s X a k j t
lemma goodFieldBinConeMass_sum_le (s : Solution) (X a : ℝ → Vec)
    (k : ℕ) (S : Finset ℕ) (t : ℝ) :
    (∑ j∈S, gFBCM s X a k j t) ≤
      (4*k+1:ℕ)*gFCM s t (X t) := by
  classical
  unfold gFBCM
  calc
    _ ≤ ∫⁻ r in Icc 0 t, ∑ j∈S, ∫⁻ n : Sphere,
        (rAS a k j t).indicator (fun n =>
          ENNReal.ofReal ((t-r)^2 * goodField (s.E (r,X t-(t-r) • n.1))
            (s.B (r,X t-(t-r) • n.1)) n.1^2)) n ∂sphM :=
      finset_sum_lintegral_le _ _ _
    _ ≤ ∫⁻ r in Icc 0 t, ∫⁻ n : Sphere,
        (4*k+1:ℕ)*ENNReal.ofReal ((t-r)^2 * goodField (s.E (r,X t-(t-r) • n.1))
          (s.B (r,X t-(t-r) • n.1)) n.1^2) ∂sphM := by
      apply lintegral_mono
      intro r
      refine (finset_sum_lintegral_le _ _ _).trans (lintegral_mono (fun n => ?_))
      exact dyadicWindow_single_sum_indicator k S (rAS a k · t) n _
        (fun j _ hj => hj)
    _ = _ := by
      simp only [gFCM,lintegral_const_mul' _ _ (by finiteness : ((4*k+1:ℕ):ℝ≥0∞)≠⊤)]
lemma EnergyPrefix.goodFieldBudget_sum_bound {s : Solution} {T lo hi I : ℝ}
    (hs : EnergyPrefix s T) (X a : ℝ → Vec) (k : ℕ)
    (hJ : Icc lo hi⊆Icc (0:ℝ) T) (S : Finset ℕ) :
    (∑ j∈S, gFB s X a k lo hi I j) ≤
      (ENNReal.ofReal I)⁻¹ * (4*k+1:ℕ) * ENNReal.ofReal (hi-lo) *
        ENNReal.ofReal (4*s.E_cap) := by
  unfold gFB
  rw [← Finset.mul_sum]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi,
        (4*k+1:ℕ)*ENNReal.ofReal (4*s.E_cap) := by
      apply mul_le_mul' le_rfl
      refine (finset_sum_lintegral_le _ _ _).trans ?_
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact (goodFieldBinConeMass_sum_le s X a k S t).trans
        (mul_le_mul' le_rfl (hs.goodFieldConeMass_bound (hJ ht) (X t)))
    _ = _ := by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      ac_rfl
lemma EnergyPrefix.goodFieldBudget_tsum_bound {s : Solution} {T lo hi I : ℝ}
    (hs : EnergyPrefix s T) (X a : ℝ → Vec) (k : ℕ)
    (hJ : Icc lo hi⊆Icc (0:ℝ) T) :
    (∑' j : ℕ, gFB s X a k lo hi I j) ≤
      (ENNReal.ofReal I)⁻¹ * (4*k+1:ℕ) * ENNReal.ofReal (hi-lo) *
        ENNReal.ofReal (4*s.E_cap) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le (hs.goodFieldBudget_sum_bound X a k hJ)
lemma EnergyPrefix.goodFieldBudget_uniform {s : Solution} {T lo hi I : ℝ}
    (hs : EnergyPrefix s T) (X a : ℝ → Vec) (k : ℕ)
    (hJ : Icc lo hi⊆Icc (0:ℝ) T) (hI : 0<I) (hlen : hi-lo≤I) :
    (∑' j : ℕ, gFB s X a k lo hi I j) ≤
      (4*k+1:ℕ)*ENNReal.ofReal (4*s.E_cap) := by
  have hnorm : (ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo)≤1 := by
    calc
      _ ≤ (ENNReal.ofReal I)⁻¹*ENNReal.ofReal I :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlen)
      _ = 1 := ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹ * (4*k+1:ℕ) * ENNReal.ofReal (hi-lo) *
        ENNReal.ofReal (4*s.E_cap) :=
      hs.goodFieldBudget_tsum_bound X a k hJ
    _ = (4*k+1:ℕ)*((ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo))*
        ENNReal.ofReal (4*s.E_cap) := by ac_rfl
    _ ≤ _ := by
      simpa only [mul_one] using mul_le_mul' (mul_le_mul' le_rfl hnorm)
        (le_refl (ENNReal.ofReal (4*s.E_cap)))
lemma retarded_same_time_separation {X a:ℝ → Vec} {s t C:ℝ} {y n:Vec} (hst:s≤t) (hX:∀ r ∈ Icc s t,HasDerivWithinAt X (a r) (Icc s t) r) (hvel:∀ r ∈ Icc s t,‖a r-n‖≤C) (hgeom:X t-y=(t-s) • n):‖y-X s‖≤C*(t-s):=by
 have hd (r:ℝ) (hr:r ∈ Icc s t) :
   HasDerivWithinAt (fun r=>X r-r • n) (a r-n) (Icc s t) r:=by
  have hn:HasDerivWithinAt (fun r:ℝ=>r • n) n (Icc s t) r:=by
   convert ((hasDerivAt_id r).smul_const n).hasDerivWithinAt using 1 <;> try rfl
   exact (one_smul ℝ n).symm
  exact (hX r hr).sub hn
 have hh:=(convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
  hd hvel (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
 have hid:X t-t • n-(X s-s • n)=y-X s:=by
  have he:X t=y+(t-s) • n:=by rw [← hgeom]; abel
  rw [he,sub_smul]
  module
 simpa only [hid,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using hh
lemma velocity_ref_triangle {v a A n:Vec} {η φ:ℝ} (hv:‖v-A‖≤η) (ha:‖a-A‖≤η) (han:‖a-n‖≤φ):‖v-n‖≤φ+2*η:=by
 have he:v-n=(v-A)-(a-A)+(a-n):=by abel
 rw [he]
 have hh:=(norm_add_le ((v-A)-(a-A)) (a-n)).trans
  (add_le_add ((norm_sub_le _ _).trans (add_le_add hv ha)) han)
 linarith
lemma relative_ref_triangle {u a U A:Vec} {η:ℝ} (hu:‖u-U‖≤η) (ha:‖a-A‖≤η):‖u-a-(U-A)‖≤2*η:=by
 have he:u-a-(U-A)=(u-U)-(a-A):=by abel
 rw [he]
 exact (norm_sub_le _ _).trans (by linarith)
lemma exists_axis_basis (a:Vec):∃ b:OrthonormalBasis (Fin 3) ℝ Vec,∀ i,i≠0 → dot (b i) a=0:=by
  classical
  by_cases ha:a=0
  · exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ,fun i _=>by simp [ha,dot]⟩
  have hpos:0<‖a‖:=norm_pos_iff.mpr ha
  let n:Vec:=‖a‖⁻¹ • a
  have hn:‖n‖=1:=by simp [n,norm_smul,hpos.ne']
  have horth:Orthonormal ℝ (({0}:Set (Fin 3)).domRestrict (fun _=>n)):=by
    rw [orthonormal_subsingleton_iff]
    exact fun _=>hn
  obtain ⟨b,hb⟩:=horth.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Vec=Fintype.card (Fin 3) by simp)
  refine ⟨b,fun i hi=>?_⟩
  have hzero:=b.orthonormal.inner_eq_zero hi
  rw [hb 0 (mem_singleton _)] at hzero
  have he:a=‖a‖ • n:=by simp [n,smul_smul,hpos.ne']
  rw [dot_eq_inner,he,inner_smul_right,hzero,mul_zero]
lemma volume_axis_box (b:OrthonormalBasis (Fin 3) ℝ Vec) {R S:ℝ} (hR:0≤R) (hS:0≤S):volume {v:Vec | |dot (b 0) v|≤R ∧ |dot (b 1) v|≤S ∧ |dot (b 2) v|≤S}=ENNReal.ofReal (8*R*S^2):=by
 let F:Vec → Fin 3 → ℝ:=fun v=>WithLp.ofLp (b.repr v)
 have hp:MeasurePreserving F volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp b.measurePreserving_repr
 let A:Set (Fin 3 → ℝ):=Icc ![-R,-S,-S] ![R,S,S]
 have he:{v:Vec | |dot (b 0) v|≤R ∧ |dot (b 1) v|≤S ∧ |dot (b 2) v|≤S}=F ⁻¹' A:=by
  ext v
  simp only [mem_ofPred_eq,mem_preimage,A,mem_Icc,Pi.le_def,F,OrthonormalBasis.repr_apply_apply,
   ← dot_eq_inner,Fin.forall_fin_succ,Matrix.cons_val_zero,
   Matrix.cons_val_succ,Fin.forall_fin_zero,and_true]
  simp only [abs_le]
  tauto
 rw [he,hp.measure_preimage measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi]
 simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_succ,Fin.prod_univ_zero,
  mul_one,sub_neg_eq_add]
 rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
 congr 1
 ring
lemma volume_velocity_cap {P δ:ℝ} (hP:0≤P) (hδ:0≤δ) (a:Vec):volume {v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ} ≤ ENNReal.ofReal (8*P^3*δ^2):=by
 obtain ⟨b,hb⟩:=exists_axis_basis a
 have hsub:{v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ} ⊆
   {v:Vec | |dot (b 0) v|≤P ∧ |dot (b 1) v|≤P*δ ∧ |dot (b 2) v|≤P*δ}:=by
  intro v hv
  have hn:‖v‖≤P:=(norm_lt_q v).le.trans hv.1
  have hall (i:Fin 3):|dot (b i) v|≤P:=by
   rw [dot_eq_inner]
   exact (abs_real_inner_le_norm _ _).trans (by simpa only [b.orthonormal.norm_eq_one,one_mul] using hn)
  have hsmall (i:Fin 3) (hi:i≠0):|dot (b i) v|≤P*δ:=by
   have hd:|dot (b i) (velocity v-a)|≤δ:=by
    rw [dot_eq_inner]
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [b.orthonormal.norm_eq_one,one_mul] using hv.2)
   rw [dot_sub_right,hb i hi,sub_zero,velocity,dot_smul_right,abs_mul,
    abs_of_pos (inv_pos.mpr (q_pos v))] at hd
   have hh:=(mul_le_mul_of_nonneg_left hd (q_pos v).le)
   rw [← mul_assoc,mul_inv_cancel₀ (q_pos v).ne',one_mul] at hh
   exact hh.trans (mul_le_mul_of_nonneg_right hv.1 hδ)
  exact ⟨hall 0,hsmall 1 (by decide),hsmall 2 (by decide)⟩
 have hh:=(measure_mono hsub).trans_eq (volume_axis_box b hP (mul_nonneg hP hδ))
 convert hh using 1
 congr 1
 ring
lemma lintegral_velocity_cap_density {P δ C:ℝ} (hP:0≤P) (hδ:0≤δ) (hC:0≤C) (a:Vec) {g:Vec → ℝ} (hg:∀ v,g v≤C) {H:Set Vec} (hH:H⊆{v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ}):(∫⁻ v in H,ENNReal.ofReal (g v))≤ENNReal.ofReal (8*C*P^3*δ^2):=by
  calc
    _ ≤ ∫⁻ _v in H,ENNReal.ofReal C:=lintegral_mono (fun v=>ENNReal.ofReal_le_ofReal (hg v))
    _ = ENNReal.ofReal C*volume H:=by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal C*ENNReal.ofReal (8*P^3*δ^2):=by
      gcongr
      exact (measure_mono hH).trans (volume_velocity_cap hP hδ a)
    _ = _:=by rw [← ENNReal.ofReal_mul hC]; congr 1; ring
lemma sphere_cap_area {δ:ℝ} (hδ:0≤δ) (a:Vec):sphM {n:Sphere | ‖n.1-a‖≤δ}≤ENNReal.ofReal (24*δ^2):=by
  classical
  let A:Set Sphere:={n | ‖n.1-a‖≤δ}
  have hA:MeasurableSet A:=isClosed_le
    ((continuous_subtype_val.sub continuous_const).norm) continuous_const |>.measurableSet
  obtain ⟨b,hb⟩:=exists_axis_basis a
  let B:Set Vec:={v | |dot (b 0) v|≤1 ∧ |dot (b 1) v|≤δ ∧ |dot (b 2) v|≤δ}
  have hsub:Set.image2 (fun (r:ℝ) (n:Vec)=>r • n) (Ioo 0 1) (Subtype.val '' A)⊆B:=by
    rintro v ⟨r,hr,n,⟨N,hN,rfl⟩,rfl⟩
    have hh (i:Fin 3):|dot (b i) N.1|≤1:=by
      rw [dot_eq_inner]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.norm_eq_one,sphere_norm,one_mul])
    have ht (i:Fin 3) (hi:i≠0):|dot (b i) N.1|≤δ:=by
      have hd:=abs_real_inner_le_norm (b i) (N.1-a)
      rw [← dot_eq_inner,dot_sub_right,hb i hi,sub_zero,b.orthonormal.norm_eq_one,one_mul] at hd
      exact hd.trans hN
    have hm (i:Fin 3) (D:ℝ) (hD:0≤D) (hi:|dot (b i) N.1|≤D) :
        |dot (b i) (r • N.1)|≤D:=by
      rw [dot_smul_right,abs_mul,abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left hi hr.1.le).trans (by nlinarith [hr.2])
    exact ⟨hm 0 1 zero_le_one (hh 0),hm 1 δ hδ (ht 1 (by decide)),hm 2 δ hδ (ht 2 (by decide))⟩
  rw [show {n:Sphere | ‖n.1-a‖≤δ}=A from rfl,(volume:Measure Vec).toSphere_apply' hA]
  have hdim:Module.finrank ℝ Vec=3:=by simp
  rw [hdim]
  change (3:ENNReal)*volume (Set.image2 (fun (r:ℝ) (n:Vec)=>r • n) (Ioo 0 1) (Subtype.val '' A))≤_
  calc
    _ ≤ 3*volume B:=by gcongr
    _ = 3*ENNReal.ofReal (8*1*δ^2):=by rw [volume_axis_box b zero_le_one hδ]
    _ = _:=by rw [show (3:ENNReal)=ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
lemma norm_sub_le_of_deficit {u a:Vec} {δ:ℝ} (hu:‖u‖≤1) (ha:‖a‖≤1) (hδ:0≤δ) (hd:1-dot u a≤δ^2/2):‖u-a‖≤δ:=by
 have he:‖u-a‖^2=‖u‖^2+‖a‖^2-2*dot u a:=by rw [norm_sub_sq_real,dot_eq_inner]; ring
 have hu2:‖u‖^2≤1:=by nlinarith [norm_nonneg u]
 have ha2:‖a‖^2≤1:=by nlinarith [norm_nonneg a]
 nlinarith [norm_nonneg (u-a)]
def cBMS (B:ClosedConeBin) (n a:Vec):Set Vec :=
 {v | q v ∈ Icc B.qmin B.qmax ∧ 1-dot n (velocity v) ∈ Icc B.dmin B.dmax ∧
  1-dot a (velocity v) ∈ Icc B.emin B.emax}
lemma measurableSet_coneBinMomentumSet (B:ClosedConeBin) (n a:Vec):MeasurableSet (cBMS B n a):=by
 exact ((measurableSet_Icc.preimage (contDiff_q (k:=0)).continuous.measurable).inter
  ((measurableSet_Icc.preimage (continuous_const.sub (continuous_dot.comp
   (continuous_const.prodMk (contDiff_velocity (k:=0)).continuous))).measurable).inter
   (measurableSet_Icc.preimage (continuous_const.sub (continuous_dot.comp
   (continuous_const.prodMk (contDiff_velocity (k:=0)).continuous))).measurable)))
lemma coneBinMomentumSet_subset_cap {B:ClosedConeBin} {n a:Vec} {P θ σ:ℝ} (hn:‖n‖ ≤ 1) (ha:‖a‖ ≤ 1) (hθ:0 ≤ θ) (hσ:0 ≤ σ) (hq:B.qmax ≤ P) (hd:B.dmax ≤ 8*θ^2) (he:B.emax ≤ 8*σ^2):(cBMS B n a⊆{v | q v ≤ P ∧ ‖velocity v-n‖ ≤ 4*θ}) ∧ (cBMS B n a⊆{v | q v ≤ P ∧ ‖velocity v-a‖ ≤ 4*σ}):=by
  have hcap (v b:Vec) (hb:‖b‖ ≤ 1) (δ:ℝ) (hδ:0 ≤ δ)
      (hv:1-dot b (velocity v) ≤ 8*δ^2):‖velocity v-b‖ ≤ 4*δ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one v).le hb (by positivity)
    rw [dot_comm]
    nlinarith
  constructor
  · intro v hv
    exact ⟨hv.1.2.trans hq,hcap v n hn θ hθ (hv.2.1.2.trans hd)⟩
  · intro v hv
    exact ⟨hv.1.2.trans hq,hcap v a ha σ hσ (hv.2.2.2.trans he)⟩
lemma coneBin_density_bound {B:ClosedConeBin} {n a:Vec} {P θ σ C:ℝ} (hn:‖n‖ ≤ 1) (ha:‖a‖ ≤ 1) (hP:0 ≤ P) (hθ:0 ≤ θ) (hσ:0 ≤ σ) (hC:0 ≤ C) (hq:B.qmax ≤ P) (hd:B.dmax ≤ 8*θ^2) (he:B.emax ≤ 8*σ^2) {g:Vec → ℝ} (hg:∀ v,g v ≤ C):(∫⁻ v in cBMS B n a,ENNReal.ofReal (g v)) ≤ ENNReal.ofReal (128*C*P^3*(min θ σ)^2):=by
  have hh:=coneBinMomentumSet_subset_cap hn ha hθ hσ hq hd he
  rcases le_total θ σ with h|h
  · rw [min_eq_left h]
    convert lintegral_velocity_cap_density hP (by positivity:0 ≤ 4*θ) hC n hg hh.1 using 1
    congr 1
    ring
  · rw [min_eq_right h]
    convert lintegral_velocity_cap_density hP (by positivity:0 ≤ 4*σ) hC a hg hh.2 using 1
    congr 1
    ring
def pBD (s:Solution) (X V:ℝ → Vec) (B:ClosedConeBin) (t r:ℝ) (n:Sphere):ℝ≥0∞ :=
 ∫⁻ v in cBMS B n.1 (velocity (V t)),
  ENNReal.ofReal (s.f (r,(X t-(t-r) • n.1,v)))
abbrev ConeCoordinate:=ℝ × ℝ × Sphere
def pBB (V:ℝ → Vec) (B:ClosedConeBin) (J:Set ℝ):Set ConeCoordinate :=
 {z | z.1 ∈ J ∧ z.2.1 ∈ Icc 0 z.1 ∧ z.1-z.2.1 ∈ Icc B.rmin B.rmax ∧
  q (V z.1) ∈ Icc B.wmin B.wmax ∧
  1-dot z.2.2.1 (velocity (V z.1)) ∈ Icc B.Dmin B.Dmax}
def pBM (V:ℝ → Vec) (B:ClosedConeBin) (J:Set ℝ):Measure ConeCoordinate :=
 (volume.prod (volume.prod sphM)).restrict (pBB V B J)
lemma measurableSet_physicalBinBase {V:ℝ → Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J):MeasurableSet (pBB V B J):=by
 have htime:MeasurableSet {z:ConeCoordinate | z.2.1 ∈ Icc 0 z.1} :=
  (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
   (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)
 exact (hJ.preimage measurable_fst).inter (htime.inter
  ((measurableSet_Icc.preimage (measurable_fst.sub (measurable_fst.comp measurable_snd))).inter
   ((measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp
    (hV.comp measurable_fst))).inter
   (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp
    ((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).prodMk
     ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst)))))))))
lemma physicalBinMeasure_volume {V:ℝ → Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {φ:ℝ} (hφ:0 ≤ φ) (hD:B.Dmax ≤ 8*φ^2):pBM V B J univ ≤ volume J*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2):=by
  let A:Set ConeCoordinate:={z | z.1 ∈ J ∧
    z.2.1 ∈ Icc (z.1-B.rmax) (z.1-B.rmin) ∧
    ‖z.2.2.1-velocity (V z.1)‖ ≤ 4*φ}
  have hA:MeasurableSet A:=by
    exact (hJ.preimage measurable_fst).inter
      (((measurableSet_le (measurable_fst.sub_const _) (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.sub_const _))).inter
      (measurableSet_le (((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).sub
        ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst))).norm) measurable_const))
  have hsub:pBB V B J ⊆ A:=by
    intro z hz
    refine ⟨hz.1,⟨by linarith [hz.2.2.1.2],by linarith [hz.2.2.1.1]⟩,?_⟩
    apply norm_sub_le_of_deficit (sphere_norm z.2.2).le (norm_velocity_lt_one _).le (by positivity)
    nlinarith [hz.2.2.2.2.2]
  have hmass:(volume.prod (volume.prod sphM)) A=∫⁻ t in J,
      ENNReal.ofReal (B.rmax-B.rmin)*sphM {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}:=by
    rw [← lintegral_indicator_one hA,lintegral_prod _ (measurable_one.indicator hA).aemeasurable]
    rw [← lintegral_indicator hJ]
    apply lintegral_congr
    intro t
    by_cases ht:t ∈ J
    · rw [indicator_of_mem ht]
      have he:(fun p:ℝ × Sphere=>A.indicator (fun _=>(1:ℝ≥0∞)) (t,p)) =
          ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}).indicator (fun _=>1):=by
        funext p
        simp [A,ht,indicator]
      change (∫⁻ p:ℝ × Sphere,A.indicator (fun _=>(1:ℝ≥0∞)) (t,p) ∂(volume.prod sphM))=_
      rw [he]
      have hS:MeasurableSet ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ
          {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}) :=
        measurableSet_Icc.prod (measurableSet_le
          ((continuous_subtype_val.sub continuous_const).norm.measurable) measurable_const)
      have hsi:=lintegral_indicator_one (μ:=volume.prod sphM) hS
      calc
        _ = (volume.prod sphM) ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ
            {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}):=hsi
        _ = _:=by
          rw [Measure.prod_prod,Real.volume_Icc]
          congr 2
          ring
    · rw [indicator_of_notMem ht]
      have he:(fun p:ℝ × Sphere=>A.indicator (fun _=>(1:ℝ≥0∞)) (t,p))=0:=by
        funext p
        simp [A,ht,indicator]
      change (∫⁻ p:ℝ × Sphere,A.indicator (fun _=>(1:ℝ≥0∞)) (t,p) ∂(volume.prod sphM))=_
      rw [he]
      change (∫⁻ _:ℝ × Sphere,(0:ℝ≥0∞) ∂(volume.prod sphM))=0
      exact lintegral_zero
  unfold pBM
  rw [Measure.restrict_apply_univ]
  calc
    _ ≤ (volume.prod (volume.prod sphM)) A:=measure_mono hsub
    _ = _:=hmass
    _ ≤ ∫⁻ _t in J,ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2):=by
      apply lintegral_mono
      intro t
      apply mul_le_mul' le_rfl
      convert sphere_cap_area (by positivity:0 ≤ 4*φ) (velocity (V t)) using 1
      congr 1
      ring
    _ = _:=by rw [lintegral_const,Measure.restrict_apply_univ]; ac_rfl
lemma PhaseFlowOn.physical_hit_arrival {E B:Field} {T r t:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (y:Vec) (hr:r∈Ioo 0 T) (ht:t∈Icc 0 T) (hrt:r<t) (he:t-r=‖(zX t).1-y‖) (htT:t<T):(r,y)∈arrivalDomain F.flow zX T ∧ arrivalTime F.flow zX T (r,y)=t:=by
 have hT:0≤T:=hr.1.le.trans hr.2.le
 have hmono:=zX.arrival_strictMono hT y
 have htip:(zX r).1≠y:=by
  intro h
  have hm:=hmono (Ioo_subset_Icc_self hr) ht hrt
  dsimp only at hm
  rw [h,sub_self,norm_zero] at hm
  linarith
 have hlast:r+‖(zX T).1-y‖<T:=by
  have hm:=hmono ht ⟨hT,le_rfl⟩ htT
  dsimp only at hm
  linarith
 have hp:(r,y)∈arrivalDomain F.flow zX T:=⟨hr,hlast,htip⟩
 refine ⟨hp,?_⟩
 obtain ⟨hτ,hτe⟩:=F.arrival_time_spec zX hp
 apply hmono.injOn ⟨hr.1.le.trans hτ.1.le,hτ.2.le⟩ ht
 dsimp only
 linarith
lemma dyadicWindow_one_sqrt {D:ℝ} (j:ℕ) (hlo:((2:ℝ)^j)⁻¹^2/2≤D) (hhi:D≤8*((2:ℝ)^j)⁻¹^2):DyadicWindow 1 j (Real.sqrt (D/2)):=by
  have hp:0<(2:ℝ)^j:=by positivity
  have hi:0<((2:ℝ)^j)⁻¹:=inv_pos.mpr hp
  have hD0:0≤D:=(by positivity:0≤((2:ℝ)^j)⁻¹^2/2).trans hlo
  have hD:0≤D/2:=by positivity
  have hsq:=Real.sq_sqrt hD
  have hlo':((2:ℝ)^j)⁻¹/2≤Real.sqrt (D/2):=by
    nlinarith [Real.sqrt_nonneg (D/2)]
  have hhi':Real.sqrt (D/2)≤2*((2:ℝ)^j)⁻¹:=by
    nlinarith [Real.sqrt_nonneg (D/2)]
  constructor
  · have hh:=mul_le_mul_of_nonneg_left hlo' hp.le
    simpa only [pow_one,← mul_div_assoc,mul_inv_cancel₀ hp.ne'] using hh
  · have hh:=mul_le_mul_of_nonneg_left hhi' hp.le
    simpa only [pow_one,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one] using hh
def pPrt (s:Solution) (T:ℝ) (p:ℝ × Phase):ℝ :=
 s.f (pCl T p.1,p.2)
def pFld (E : Field) (T : ℝ) (p : ℝ × Vec) : Vec :=
  E (pCl T p.1,p.2)
lemma EnergyPrefix.continuous_prefixParticle {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0 ≤ T):Continuous (pPrt s T) :=
 hs.f_smooth.continuousOn.comp_continuous
  ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
  (fun p=>⟨prefixClamp_mem hT p.1,mem_univ _⟩)
lemma continuous_prefixField {E : Field} {T : ℝ}
    (hE : ContinuousOn E (Icc 0 T ×ˢ (univ : Set Vec))) (hT : 0 ≤ T) :
    Continuous (pFld E T) :=
  hE.comp_continuous
    ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
    (fun p => ⟨prefixClamp_mem hT p.1,mem_univ _⟩)
lemma measurable_coneBinDensity {g:Particle} (hg:Measurable g) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin):Measurable (fun z:ConeCoordinate=>∫⁻ v in cBMS B z.2.2.1 (velocity (V z.1)),ENNReal.ofReal (g (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v)))):=by
 let H:Set (ConeCoordinate × Vec) :=
  {p | p.2∈cBMS B p.1.2.2.1 (velocity (V p.1.1))}
 have hn:Measurable (fun p:ConeCoordinate × Vec=>p.1.2.2.1) :=
  measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
 have hv:Measurable (fun p:ConeCoordinate × Vec=>velocity p.2) :=
  (contDiff_velocity (k:=0)).continuous.measurable.comp measurable_snd
 have ha:Measurable (fun p:ConeCoordinate × Vec=>velocity (V p.1.1)) :=
  (contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp (measurable_fst.comp measurable_fst))
 have hH:MeasurableSet H:=by
  exact (measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp measurable_snd)).inter
   ((measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hv)))).inter
    (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (ha.prodMk hv)))))
 have hf:Measurable (fun p:ConeCoordinate × Vec =>
   ENNReal.ofReal (g (p.1.2.1,(X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))):=by
  exact (hg.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
   (((hX.comp (measurable_fst.comp measurable_fst)).sub
    (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp (measurable_snd.comp measurable_fst))).smul hn)).prodMk
    measurable_snd))).ennreal_ofReal
 have hm:Measurable (fun z:ConeCoordinate =>
   ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (g (p.1.2.1,
    (X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))) (z,v)) :=
  (hf.indicator hH).lintegral_prod_right'
 convert hm using 1
 ext z
 rw [← lintegral_indicator (measurableSet_coneBinMomentumSet B _ _)]
 apply lintegral_congr
 intro v
 rfl
lemma physicalBinDensity_aemeasurable {s : Solution} {T : ℝ} (hs : EnergyPrefix s T)
    (hT : 0 ≤ T) {X V : ℝ → Vec} (hX : Measurable X) (hV : Measurable V)
    (B : ClosedConeBin) {J : Set ℝ} (hJ : MeasurableSet J) (hJT : J⊆Icc 0 T) :
    AEMeasurable (fun z : ConeCoordinate => pBD s X V B z.1 z.2.1 z.2.2)
      (pBM V B J) := by
  have hm := (measurable_coneBinDensity (hs.continuous_prefixParticle hT).measurable hX hV B).aemeasurable
    (μ := pBM V B J)
  apply hm.congr
  apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV B hJ)
  intro z hz
  unfold pBD
  apply lintegral_congr
  intro v
  rw [pPrt,prefixClamp_eq (show z.2.1∈Icc 0 T from ⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩)]
lemma physicalBin_integral_le_budget {V : ℝ → Vec} (hV : Measurable V)
    (B : ClosedConeBin) {J : Set ℝ} (hJ : MeasurableSet J) (k j : ℕ)
    (hangle : ∀ D∈Icc B.Dmin B.Dmax, DyadicWindow k j (Real.sqrt (D/2)))
    {g : ConeCoordinate → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ z, g z ∂pBM V B J) ≤
      ∫⁻ t in J, ∫⁻ r in Icc 0 t, ∫⁻ n : Sphere,
        (rAS (fun t => velocity (V t)) k j t).indicator
          (fun n => g (t,r,n)) n ∂sphM := by
  classical
  have hbase := measurableSet_physicalBinBase hV B hJ
  unfold pBM
  rw [← lintegral_indicator hbase,lintegral_prod _ (hg.indicator hbase).aemeasurable]
  rw [← lintegral_indicator hJ]
  apply lintegral_mono
  intro t
  by_cases ht : t∈J
  · rw [indicator_of_mem ht]
    have hm : Measurable (fun p : ℝ × Sphere => (pBB V B J).indicator g (t,p)) :=
      (hg.indicator hbase).comp (measurable_const.prodMk measurable_id)
    dsimp only
    rw [lintegral_prod _ hm.aemeasurable,← lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro r
    by_cases hr : r∈Icc 0 t
    · rw [indicator_of_mem hr]
      apply lintegral_mono
      intro n
      dsimp only
      by_cases hz : (t,r,n)∈pBB V B J
      · rw [indicator_of_mem hz,indicator_of_mem (show n∈rAS
          (fun t => velocity (V t)) k j t from hangle _ hz.2.2.2.2)]
      · rw [indicator_of_notMem hz]
        exact bot_le
    · rw [indicator_of_notMem hr]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      apply ae_of_all
      intro n
      exact indicator_of_notMem (fun hz => hr hz.2.1) _
  · rw [indicator_of_notMem ht]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro p
    exact indicator_of_notMem (fun hz => ht hz.1) _
def pCG (s : Solution) (T : ℝ) (X : ℝ → Vec) (z : ConeCoordinate) : ℝ :=
  goodField (pFld s.E T (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
    (pFld s.B T (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1
lemma EnergyPrefix.measurable_prefixConeGood {s : Solution} {T : ℝ}
    (hs : EnergyPrefix s T) (hT : 0 ≤ T) {X : ℝ → Vec} (hX : Measurable X) :
    Measurable (pCG s T X) := by
  have hn : Measurable (fun z : ConeCoordinate => z.2.2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  have hy : Measurable (fun z : ConeCoordinate =>
      (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((hX.comp measurable_fst).sub ((measurable_fst.sub (measurable_fst.comp measurable_snd)).smul hn))
  have hE := (continuous_prefixField hs.E_smooth.continuousOn hT).measurable.comp hy
  have hB := (continuous_prefixField hs.B_smooth.continuousOn hT).measurable.comp hy
  exact (hE.add ((contDiff_cross (k:=0)).continuous.measurable.comp (hn.prodMk hB))).norm.add
    (continuous_dot.measurable.comp (hn.prodMk hB)).abs
lemma EnergyPrefix.physicalBin_goodField {s : Solution} {T lo hi I : ℝ}
    (hs : EnergyPrefix s T) (hT : 0 ≤ T) {X V : ℝ → Vec}
    (hX : Measurable X) (hV : Measurable V) (B : ClosedConeBin) (k j : ℕ)
    (hJ : Icc lo hi⊆Icc 0 T) (hI : 0<I)
    (hangle : ∀ D∈Icc B.Dmin B.Dmax, DyadicWindow k j (Real.sqrt (D/2))) :
    (∫⁻ z : ConeCoordinate, ENNReal.ofReal ((z.1-z.2.1)^2 * pCG s T X z^2)
      ∂pBM V B (Icc lo hi)) ≤
      ENNReal.ofReal I * gFB s X (fun t => velocity (V t)) k lo hi I j := by
  classical
  have hg : Measurable (fun z : ConeCoordinate =>
      ENNReal.ofReal ((z.1-z.2.1)^2 * pCG s T X z^2)) :=
    ((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2 |>.mul
      ((hs.measurable_prefixConeGood hT hX).pow_const 2)).ennreal_ofReal
  have hbound := physicalBin_integral_le_budget hV B (J:=Icc lo hi) measurableSet_Icc k j hangle hg
  have heq : (∫⁻ t in Icc lo hi, ∫⁻ r in Icc 0 t, ∫⁻ n : Sphere,
      (rAS (fun t => velocity (V t)) k j t).indicator
        (fun n => ENNReal.ofReal ((t-r)^2 * pCG s T X (t,r,n)^2)) n ∂sphM) =
      ∫⁻ t in Icc lo hi, gFBCM s X (fun t => velocity (V t)) k j t := by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply setLIntegral_congr_fun measurableSet_Icc
    intro r hr
    apply lintegral_congr
    intro n
    have hrT : r∈Icc 0 T := ⟨hr.1,hr.2.trans (hJ ht).2⟩
    simp only [pCG,pFld,prefixClamp_eq hrT]
  rw [heq] at hbound
  unfold gFB
  rw [← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top,one_mul]
  exact hbound
def closedBinHits (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ) (z:Phase):Set ℝ :=
 {r | z∈S ∧ r∈Icc c d ∧ ∃ t∈Icc a b,InClosedConeBin α zX B t r z}
lemma PhaseFlowOn.compact_closedBinHits_labels {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b ⊆ Icc 0 T) (hC:Icc c d ⊆ Icc 0 T):IsCompact {z | (closedBinHits F.flow zX B S a b c d z).Nonempty}:=by
  convert F.compact_closed_bin_hit_labels (a:=a) (b:=b) (c:=c) (d:=d) hs hT zX B hS using 1
  ext z
  constructor
  · rintro ⟨r,hz,hr,t,ht,hbin⟩
    exact ⟨hz,t,hJ ht,r,hC hr,ht,hr,hbin⟩
  · rintro ⟨hz,t,_,r,_,ht,hr,hbin⟩
    exact ⟨r,hz,hr,t,ht,hbin⟩
lemma PhaseFlowOn.averaged_cell_occupation_interior {s:Solution} {T a b p D:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hCT:Icc a b ⊆ Icc (0:ℝ) T) {H:Phase → Set ℝ} {Z:Set Phase} (hZ:MeasurableSet Z) {G:Set (ℝ × Phase)} (hD:∀ z,volume (H z) ≤ ENNReal.ofReal D) (hz:∀ z,(H z).Nonempty → z∈Z) (hmom:∀ t∈Ioo a b,∀ z∈Z,p ≤ q (F.flow z t).2) (hG:∀ t∈Ioo a b,∀ z∈Z,(t,F.flow z t)∈G):ENNReal.ofReal (b-a)*ENNReal.ofReal p*labelOccupation (fun z=>s.f (0,z)) H ≤ ENNReal.ofReal D*∫⁻ t in Icc a b,∫⁻ z:Phase,G.indicator (fun q=>ENNReal.ofReal (RVM.q q.2.2*s.f q)) (t,z):=by
  have hbnd:=lintegral_mono_ae (μ:=volume.restrict (Ioo a b))
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht =>
      F.restricted_label_mass_bound hs (hCT (Ioo_subset_Icc_self ht)) hZ (hmom t ht) (hG t ht)))
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo] at hbnd
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=volume) (a:=a) (b:=b))] at hbnd
  have hocc:=labelOccupation_le_duration_mass hZ hD hz (f₀:=fun z=>s.f (0,z))
  calc
    _ ≤ ENNReal.ofReal (b-a)*ENNReal.ofReal p*(ENNReal.ofReal D*
        ∫⁻ z in Z,ENNReal.ofReal (s.f (0,z))):=mul_le_mul' le_rfl hocc
    _ = ENNReal.ofReal D*((ENNReal.ofReal p*∫⁻ z in Z,ENNReal.ofReal (s.f (0,z))) *
        ENNReal.ofReal (b-a)):=by ac_rfl
    _ ≤ _:=by gcongr
lemma dyadicWindow_momentum_enlarged {Q:ℝ} {n:ℕ} (hQ:0 < Q) (hlo:(2:ℝ)^n/4 ≤ Q) (hhi:Q ≤ 4*(2:ℝ)^n):DyadicWindow 4 n Q⁻¹:=by
 norm_num [DyadicWindow]
 rw [← div_eq_mul_inv,le_div_iff₀ hQ,div_le_iff₀ hQ]
 constructor <;> nlinarith [pow_pos (show (0:ℝ)<2 by norm_num) n]
lemma dyadicWindow_angle_enlarged {r:ℝ} {n:ℕ} (hlo:(2:ℝ)⁻¹^n/4 ≤ r) (hhi:r ≤ 6*(2:ℝ)⁻¹^n):DyadicWindow 4 n r:=by
 have he:(2:ℝ)^n*(2:ℝ)⁻¹^n=1:=by
  rw [← mul_pow]; norm_num
 have hl:=mul_le_mul_of_nonneg_left hlo (show 0 ≤ (2:ℝ)^n by positivity)
 have hh:=mul_le_mul_of_nonneg_left hhi (show 0 ≤ (2:ℝ)^n by positivity)
 norm_num [DyadicWindow]
 constructor <;> nlinarith
lemma small_closed_bin_hit_geometry {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {z:Phase} {B:ClosedConeBin} {t r φ:ℝ} (hbin:InClosedConeBin α zX B t r z) (hr:0 < B.rmin) (hφ:0 < φ) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin):∃ n:Vec,‖n‖=1 ∧ (zX t).1-(α z r).1=(t-r) • n ∧ ‖velocity (zX t).2-n‖ ≤ 4*φ ∧ φ/2 ≤ ‖velocity (α z r).2-velocity (zX t).2‖ ∧ ‖velocity (α z r).2-velocity (zX t).2‖ ≤ 5*φ:=by
 have hR:0 < t-r:=hr.trans_le hbin.2.1.1
 have hb:=(inClosedConeBin_iff hR).mp hbin
 let n:Vec:=(t-r)⁻¹ • ((zX t).1-(α z r).1)
 have hn:‖n‖=1:=by
  dsimp only [n]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),← hb.1,
   inv_mul_cancel₀ hR.ne']
 have hgeom:(zX t).1-(α z r).1=(t-r) • n:=by
  dsimp only [n]
  rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
 have hsrc:‖n-velocity (α z r).2‖ ≤ φ/4:=by
  have hid:=cone_angle_identity (α z r).2 n hn
  have hbound:=hb.2.2.2.2.1.2.trans hd
  nlinarith [sq_nonneg ((q (α z r).2)⁻¹),norm_nonneg (n-velocity (α z r).2)]
 have hlo:φ^2/2 ≤ 1-dot n (velocity (zX t).2) :=
  hDlo.trans hb.2.2.2.2.2.1.1
 have hhi:1-dot n (velocity (zX t).2) ≤ 8*φ^2 :=
  hb.2.2.2.2.2.1.2.trans hDhi
 have hinv:(q (zX t).2)⁻¹ ≤ φ/4:=by
  rw [inv_le_iff_one_le_mul₀ (q_pos _)]
  have hh:=mul_le_mul_of_nonneg_left hb.2.2.2.1.1 hφ.le
  nlinarith
 have hrec:‖velocity (zX t).2-n‖ ≤ 4*φ:=by
  rw [norm_sub_rev]
  have hid:=cone_angle_identity (zX t).2 n hn
  nlinarith [sq_nonneg ((q (zX t).2)⁻¹),norm_nonneg (n-velocity (zX t).2)]
 exact ⟨n,hn,hgeom,hrec,actual_small_sector_velocity hn hφ.le hinv hsrc hlo hhi⟩
lemma PhaseFlowOn.small_closed_bin_cell_data {s:Solution} {T M A P L lo hi a b c d massScale φ C p:ℝ} (F:PhaseFlowOn s.E s.B T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hlo0:0 ≤ lo) (hhiT:hi ≤ T) (hJ:Icc a b ⊆ Icc lo hi) (hC:Icc c d ⊆ Icc lo hi) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hlen:hi-lo ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncBoot (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncBoot (fun t=>(F.flow z t).2) T M A P L):∀ z,(closedBinHits F.flow zX B S a b c d z).Nonempty → volume (closedBinHits F.flow zX B S a b c d z) ≤ ENNReal.ofReal (40*B.rmax) ∧ ∀ t∈Icc c d,p/256 ≤ q (F.flow z t).2 ∧ q (F.flow z t).2 ≤ p/16 ∧ φ/4 ≤ ‖velocity (F.flow z t).2-velocity (zX t).2‖ ∧ ‖velocity (F.flow z t).2-velocity (zX t).2‖ ≤ 6*φ:=by
  let U:=Icc lo hi
  have hUT:U ⊆ Icc 0 T:=Icc_subset_Icc hlo0 hhiT
  have hCT:Icc c d ⊆ Icc 0 T:=hC.trans hUT
  have hstable (z:Phase) (H:IncBoot (fun t=>(F.flow z t).2) T M A P L)
      (r:ℝ) (hr:r∈U) (hqm:massScale ≤ q (F.flow z r).2) :=
    H.velocity_stability_scale hlo0 hhiT hr ((F.continuousOn_time z).snd.mono hUT)
      hM hA hP hL hm hφ hφ1 hconst hqm hlen
  intro z hz
  obtain ⟨r₀,hzS,hr₀,t₀,ht₀,hbin₀⟩:=hz
  have hsource:=hstable z (HZ z hzS) r₀ (hC hr₀) (hmq.trans hbin₀.2.2.1.1)
  have hreceiver:=HX.velocity_stability_scale hlo0 hhiT (hJ ht₀) (zX.cont.snd.mono hUT) hM hA hP hL hm hφ hφ1 hconst (hmw.trans hbin₀.2.2.2.1.1) hlen
  obtain ⟨n₀,_,_,_,hsep₀,hupper₀⟩:=small_closed_bin_hit_geometry hbin₀ hr hφ hd hDlo hDhi hw
  have href (t:ℝ) (ht:t∈U) :
      ‖velocity (F.flow z t).2-velocity (zX t).2-
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)‖ ≤ φ/16:=by
    have hh:=relative_ref_triangle (hsource t ht).2.1 (hreceiver t ht).2.1
    linarith
  constructor
  · have hsep (r:ℝ) (hrH:r∈closedBinHits F.flow zX B S a b c d z) :
        ‖(F.flow z r).1-(zX r).1‖ ≤ 5*B.rmax*φ:=by
      obtain ⟨_,hrC,t,htJ,hbin⟩:=hrH
      obtain ⟨n,_,hgeom,hangle,_,_⟩:=small_closed_bin_hit_geometry hbin hr hφ hd hDlo hDhi hw
      have hrt:r ≤ t:=by linarith [hbin.2.1.1]
      have hsub:Icc r t ⊆ U:=Icc_subset_Icc (hC hrC).1 (hJ htJ).2
      have hh:=retarded_same_time_separation hrt
        (fun u hu=>((zX.ode u (hUT (hsub hu))).mono (hsub.trans hUT)))
        (fun u hu=>velocity_ref_triangle (hreceiver u (hsub hu)).2.1
          (hreceiver t (hJ htJ)).2.1 hangle) hgeom
      have hrad:0 ≤ B.rmax:=(sub_nonneg.mpr hrt).trans hbin.2.1.2
      calc
        _ ≤ (4*φ+2*(φ/32))*(t-r):=hh
        _ ≤ (5*φ)*B.rmax:=mul_le_mul (by linarith) hbin.2.1.2
          (sub_nonneg.mpr hrt) (by positivity)
        _ = _:=by ring
    have hh:=stable_cell_duration (convex_Icc c d)
      (show closedBinHits F.flow zX B S a b c d z ⊆ Icc c d from fun _ h=>h.2.1)
      (half_pos hφ) hsep₀ (zX.cont.fst.mono hCT)
      ((F.continuousOn_time z).fst.mono hCT)
      (fun r hr=>((zX.ode r (hCT (interior_subset hr))).mono hCT).hasDerivAt (mem_interior_iff_mem_nhds.mp hr))
      (fun r hr=>((F.ode z r (hCT (interior_subset hr))).mono hCT).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hr) |>.fst)
      (fun r hr=>(href r (hC (interior_subset hr))).trans (by linarith)) hsep
    convert hh using 1
    congr 1
    field_simp; ring
  · intro t ht
    have hq:=(hsource t (hC ht)).2.2
    have hqlo:=hqmin.trans hbin₀.2.2.1.1
    have hqhi:=hbin₀.2.2.1.2.trans hqmax
    refine ⟨by linarith,by linarith,?_,?_⟩
    · have hn:=norm_sub_norm_le
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)
        (velocity (F.flow z t).2-velocity (zX t).2)
      have hh:‖(velocity (F.flow z r₀).2-velocity (zX t₀).2)-
          (velocity (F.flow z t).2-velocity (zX t).2)‖ ≤ φ/16:=by
        rw [norm_sub_rev]
        exact href t (hC ht)
      linarith
    · have hn:=norm_sub_norm_le
        (velocity (F.flow z t).2-velocity (zX t).2)
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)
      linarith [href t (hC ht)]
lemma PhaseFlowOn.small_closed_bin_cell_payment {s:Solution} {T M A P L lo hi a b c d massScale φ C p:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq:φ=(2:ℝ)⁻¹^nf) (hlo0:0 ≤ lo) (hhiT:hi ≤ T) (hJ:Icc a b ⊆ Icc lo hi) (hC:Icc c d ⊆ Icc lo hi) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hlen:hi-lo ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncBoot (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncBoot (fun t=>(F.flow z t).2) T M A P L):ENNReal.ofReal (d-c)*ENNReal.ofReal (p/256)*labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d) ≤ ENNReal.ofReal (40*B.rmax)*∫⁻ t in Icc c d,∫⁻ z:Phase,(sameTimeBudgetSet F.flow zX T 4 (np,nf)).indicator (fun q=>ENNReal.ofReal (RVM.q q.2.2*s.f q)) (t,z):=by
  have hUT:Icc lo hi ⊆ Icc 0 T:=Icc_subset_Icc hlo0 hhiT
  have hCT:=hC.trans hUT
  have hdata:=F.small_closed_bin_cell_data zX B hlo0 hhiT hJ hC hM hA hP hL
    hm hφ hφ1 hconst hlen hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
  have hlabels:=F.compact_closedBinHits_labels hs hT zX B hS (hJ.trans hUT) hCT
  apply F.averaged_cell_occupation_interior hs hCT hlabels.measurableSet
  · intro z
    by_cases hz:(closedBinHits F.flow zX B S a b c d z).Nonempty
    · exact (hdata z hz).1
    · simp only [not_nonempty_iff_eq_empty.mp hz,measure_empty,zero_le]
  · exact fun _ hz=>hz
  · exact fun t ht z hz=>((hdata z hz).2 t (Ioo_subset_Icc_self ht)).1
  · intro t ht z hz
    obtain ⟨hqlo,hqhi,hvlo,hvhi⟩:=(hdata z hz).2 t (Ioo_subset_Icc_self ht)
    refine ⟨⟨?_,?_⟩,dyadicWindow_momentum_enlarged (q_pos _) ?_ ?_,
      dyadicWindow_angle_enlarged ?_ ?_⟩
    · have hct:0 ≤ c:=(hCT (left_mem_Icc.mpr (le_of_lt (ht.1.trans ht.2)))).1
      exact hct.trans_lt ht.1
    · have hdt:d ≤ T:=(hCT (right_mem_Icc.mpr (le_of_lt (ht.1.trans ht.2)))).2
      exact ht.2.trans_le hdt
    · rw [hp] at hqlo
      linarith
    · rw [hp] at hqhi
      linarith
    · simpa only [← hφeq] using hvlo
    · simpa only [← hφeq] using hvhi
lemma sameTimeBudget_energy_le_joint {s:Solution} {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {T a b I:ℝ} {k:ℕ} {n:ℕ × ℕ} (hJ:Icc a b ⊆ Icc (0:ℝ) T) (hI:0 < I):(∫⁻ t in Icc a b,∫⁻ z:Phase,(sameTimeBudgetSet α zX T k n).indicator (fun q=>ENNReal.ofReal (RVM.q q.2.2*s.f q)) (t,z)) ≤ ENNReal.ofReal I*jointEnergyBudget s α zX T k a b I n:=by
 rw [jointEnergyBudget_eq k hJ n,← mul_assoc,
  ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hI) ENNReal.ofReal_ne_top,one_mul]
 exact lintegral_mono fun t=>lintegral_mono fun z=>le_add_right le_rfl
lemma closedBinHits_clip_receiver (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ):closedBinHits α zX B S a b c d=closedBinHits α zX B S (max a c) (min b (d+B.rmax)) c d:=by
  funext z
  ext r
  constructor
  · rintro ⟨hz,hr,t,ht,hbin⟩
    have hrt:r ≤ t:=by
      have hh:=hbin.1
      linarith [norm_nonneg ((zX t).1-(α z r).1)]
    exact ⟨hz,hr,t,⟨max_le ht.1 (hr.1.trans hrt),le_min ht.2 (by
      have hh:=hbin.2.1.2
      linarith [hr.2])⟩,hbin⟩
  · rintro ⟨hz,hr,t,ht,hbin⟩
    exact ⟨hz,hr,t,⟨(le_max_left a c).trans ht.1,ht.2.trans (min_le_left _ _)⟩,hbin⟩
lemma PhaseFlowOn.compact_closedBinHits_joint {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b ⊆ Icc 0 T) (hC:Icc c d ⊆ Icc 0 T):IsCompact {p:ℝ × Phase | p.1∈closedBinHits F.flow zX B S a b c d p.2}:=by
  let K:Set (ℝ × ℝ × Phase):=(Icc a b ×ˢ (Icc c d ×ˢ S)) ∩
    {p | InClosedConeBin (prefixFlow F.flow T) (pCrv T zX) B p.1 p.2.1 p.2.2}
  have hK:IsCompact K:=(isCompact_Icc.prod (isCompact_Icc.prod hS)).inter_right
    (isClosed_inClosedConeBin (F.continuous_prefixFlow hs hT) (zX.continuous_prefixCurve hT) B)
  convert hK.image continuous_snd using 1
  ext p
  constructor
  · rintro ⟨hz,hr,t,ht,hbin⟩
    refine ⟨(t,p),⟨⟨ht,hr,hz⟩,?_⟩,rfl⟩
    change InClosedConeBin (prefixFlow F.flow T) (pCrv T zX) B t p.1 p.2
    simpa only [InClosedConeBin,prefixFlow,pCrv,prefixClamp_eq (hJ ht),
      prefixClamp_eq (hC hr)] using hbin
  · rintro ⟨⟨t,r,z⟩,⟨⟨ht,hr,hz⟩,hbin⟩,rfl⟩
    refine ⟨hz,hr,t,ht,?_⟩
    change InClosedConeBin (prefixFlow F.flow T) (pCrv T zX) B t r z at hbin
    simpa only [InClosedConeBin,prefixFlow,pCrv,prefixClamp_eq (hJ ht),
      prefixClamp_eq (hC hr)] using hbin
lemma PhaseFlowOn.measurable_closedBinHits_duration {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b ⊆ Icc 0 T) (hC:Icc c d ⊆ Icc 0 T):Measurable fun z=>volume (closedBinHits F.flow zX B S a b c d z) :=
 measurable_measure_prodMk_right (F.compact_closedBinHits_joint hs hT zX B hS hJ hC).measurableSet
lemma PhaseFlowOn.closedBinHits_occupation_le_sum {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) {ι:Type*} (N:Finset ι) (l u:ι → ℝ) (hJ:Icc a b ⊆ Icc 0 T) (hC:∀ i∈N,Icc (l i) (u i) ⊆ Icc 0 T) (hcover:Icc c d ⊆ ⋃ i∈N,Icc (l i) (u i)):labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d) ≤ ∑ i∈N,labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b (l i) (u i)):=by
  have hfm:Measurable (fun z:Phase=>ENNReal.ofReal (s.f (0,z))) :=
    (hs.f_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨⟨le_rfl,hT⟩,mem_univ _⟩)).measurable.ennreal_ofReal
  have hsub (z:Phase):closedBinHits F.flow zX B S a b c d z ⊆
      ⋃ i∈N,closedBinHits F.flow zX B S a b (l i) (u i) z:=by
    rintro r ⟨hz,hr,t,ht,hbin⟩
    obtain ⟨i,hi,hrC⟩:=mem_iUnion₂.mp (hcover hr)
    exact mem_iUnion₂.mpr ⟨i,hi,hz,hrC,t,ht,hbin⟩
  unfold labelOccupation
  rw [← lintegral_finsetSum (f:=fun i z=>ENNReal.ofReal (s.f (0,z)) *
    volume (closedBinHits F.flow zX B S a b (l i) (u i) z)) N (fun i hi=>hfm.mul
    (F.measurable_closedBinHits_duration hs hT zX B hS hJ (hC i hi)))]
  apply lintegral_mono
  intro z
  calc
    _ ≤ ENNReal.ofReal (s.f (0,z))*∑ i∈N,
        volume (closedBinHits F.flow zX B S a b (l i) (u i) z) :=
      mul_le_mul' le_rfl ((measure_mono (hsub z)).trans (measure_biUnion_finset_le _ _))
    _ = _:=Finset.mul_sum _ _ _
lemma PhaseFlowOn.small_closed_bin_cells_payment {s:Solution} {T M A P L a b massScale φ C p len aStar bStar I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) {ι:Type*} (N:Finset ι) (l u lo hi:ι → ℝ) (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq:φ=(2:ℝ)⁻¹^nf) (hlo0:∀ i∈N,0 ≤ lo i) (hhiT:∀ i∈N,hi i ≤ T) (hJ:∀ i∈N,Icc (max a (l i)) (min b (u i+B.rmax)) ⊆ Icc (lo i) (hi i)) (hC:∀ i∈N,Icc (l i) (u i) ⊆ Icc (lo i) (hi i)) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hstable:∀ i∈N,hi i-lo i ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncBoot (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncBoot (fun t=>(F.flow z t).2) T M A P L) (hlen:∀ i∈N,u i-l i=len) (hdisj:Set.PairwiseDisjoint (↑N) (fun i=>Ioc (l i) (u i))) (hsub:∀ i∈N,Ioc (l i) (u i)⊆Icc aStar bStar) (hStar:Icc aStar bStar ⊆ Icc 0 T) (hI:0 < I):ENNReal.ofReal len*ENNReal.ofReal (p/256)*(∑ i∈N,labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b (l i) (u i))) ≤ ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal I*jointEnergyBudget s F.flow zX T 4 aStar bStar I (np,nf):=by
  let g:ℝ → ℝ≥0∞:=fun t=>∫⁻ z:Phase,
    (sameTimeBudgetSet F.flow zX T 4 (np,nf)).indicator
      (fun q=>ENNReal.ofReal (RVM.q q.2.2*s.f q)) (t,z)
  calc
    _ = ∑ i∈N,ENNReal.ofReal len*ENNReal.ofReal (p/256) *
        labelOccupation (fun z=>s.f (0,z))
          (closedBinHits F.flow zX B S a b (l i) (u i)):=Finset.mul_sum _ _ _
    _ ≤ ∑ i∈N,ENNReal.ofReal (40*B.rmax)*∫⁻ t in Icc (l i) (u i),g t:=by
      apply Finset.sum_le_sum
      intro i hiN
      rw [closedBinHits_clip_receiver]
      exact hlen i hiN ▸ F.small_closed_bin_cell_payment hs hT zX B hS np nf hp hφeq
        (hlo0 i hiN) (hhiT i hiN) (hJ i hiN) (hC i hiN) hM hA hP hL hm hφ hφ1
        hconst (hstable i hiN) hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
    _ = ENNReal.ofReal (40*B.rmax)*(∑ i∈N,∫⁻ t in Icc (l i) (u i),g t) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (40*B.rmax)*∫⁻ t in Icc aStar bStar,g t :=
      mul_le_mul' le_rfl (sum_cell_lintegral_le N l u g hdisj hsub)
    _ ≤ _:=by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (sameTimeBudget_energy_le_joint hStar hI)
lemma PhaseFlowOn.small_closed_bin_cell_crude {s:Solution} {T M A P L lo hi a b c d massScale φ C p:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (t₀:ℝ) (ht₀:t₀∈Icc c d) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hlo0:0 ≤ lo) (hhiT:hi ≤ T) (hJ:Icc a b ⊆ Icc lo hi) (hC:Icc c d ⊆ Icc lo hi) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hlen:hi-lo ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncBoot (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncBoot (fun t=>(F.flow z t).2) T M A P L):ENNReal.ofReal (p/256)*labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d) ≤ ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal (s.E_cap):=by
  have hdata:=F.small_closed_bin_cell_data zX B hlo0 hhiT hJ hC hM hA hP hL
    hm hφ hφ1 hconst hlen hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
  apply F.label_occupation_cell_bound hs ((hC.trans (Icc_subset_Icc hlo0 hhiT)) ht₀)
  · intro z
    by_cases hz:(closedBinHits F.flow zX B S a b c d z).Nonempty
    · exact (hdata z hz).1
    · simp only [not_nonempty_iff_eq_empty.mp hz,measure_empty,zero_le]
  · exact fun z hz=>((hdata z hz).2 t₀ ht₀).1
lemma closedBinHits_clip_source (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b T:ℝ):closedBinHits α zX B S a b 0 T=closedBinHits α zX B S a b (max 0 (a-B.rmax)) (min T b):=by
  funext z
  ext r
  constructor
  · rintro ⟨hz,hr,t,ht,hbin⟩
    have hrt:r ≤ t:=by
      have hh:=hbin.1
      linarith [norm_nonneg ((zX t).1-(α z r).1)]
    refine ⟨hz,⟨max_le hr.1 ?_,le_min hr.2 (hrt.trans ht.2)⟩,t,ht,hbin⟩
    linarith [hbin.2.1.2,ht.1]
  · rintro ⟨hz,hr,t,ht,hbin⟩
    exact ⟨hz,⟨(le_max_left _ _).trans hr.1,hr.2.trans (min_le_left _ _)⟩,t,ht,hbin⟩
lemma ennreal_sum_le_erase_add {ι:Type*} [DecidableEq ι] (S:Finset ι) (i:ι) (f:ι → ℝ≥0∞):∑ j∈S,f j ≤ (∑ j∈S.erase i,f j)+f i:=by
  classical
  by_cases hi:i∈S
  · exact le_of_eq (Finset.sum_erase_add _ _ hi).symm
  · rw [Finset.erase_eq_self.mpr hi]
    exact le_add_right le_rfl
lemma PhaseFlowOn.small_closed_bin_refined_stable {s:Solution} {T M A P L a b massScale φ C p len I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq:φ=(2:ℝ)⁻¹^nf) (ha:0 ≤ a) (hb:b ≤ T) (hlen:0 < len) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hstable:2*len ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hrmax:0 ≤ B.rmax) (hrad:B.rmax ≤ len) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncBoot (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncBoot (fun t=>(F.flow z t).2) T M A P L) (hI:0 < I):ENNReal.ofReal len*ENNReal.ofReal (p/256)*labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T) ≤ ENNReal.ofReal (40*B.rmax)*(ENNReal.ofReal len*ENNReal.ofReal (s.E_cap)+ENNReal.ofReal I*jointEnergyBudget s F.flow zX T 4 (max 0 (a-B.rmax-len)) (min T (b+len)) I (np,nf)):=by
  classical
  let l:=sourceCellLo len
  let u:=sourceCellHi T len
  let w:=fun i=>min T (u i+B.rmax)
  let N:=sSC T len a b B.rmax
  let last:=sourceCellLast T len
  let full:=N.erase last
  let O:ℕ → ℝ≥0∞:=fun i=>labelOccupation (fun z=>s.f (0,z))
    (closedBinHits F.flow zX B S a b (l i) (u i))
  have hgrid (i:ℕ) (hi:i ≤ last) :
      0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ T ∧ u i-l i ≤ len :=
    sourceCell_mem_prefix hT hlen hi
  have hN (i:ℕ) (hi:i∈N):i ≤ last:=by
    have hh:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have hfullN (i:ℕ) (hi:i∈full):i∈N:=Finset.mem_of_mem_erase hi
  have hJC (i:ℕ):Icc (max a (l i)) (min b (u i+B.rmax)) ⊆ Icc (l i) (w i):=by
    intro t ht
    exact ⟨(le_max_right _ _).trans ht.1,
      le_min ((ht.2.trans (min_le_left _ _)).trans hb) (ht.2.trans (min_le_right _ _))⟩
  have hCC (i:ℕ) (hi:i ≤ last):Icc (l i) (u i) ⊆ Icc (l i) (w i):=by
    intro t ht
    exact ⟨ht.1,le_min (ht.2.trans (hgrid i hi).2.2.1) (by linarith [ht.2])⟩
  have hST (i:ℕ) (hi:i ≤ last) :
      w i-l i ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2:=by
    have hg:=(hgrid i hi).2.2.2
    have hw:w i ≤ u i+B.rmax:=min_le_right _ _
    linarith
  have hsum:labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T) ≤
      (∑ i∈full,O i)+O last:=by
    refine le_trans ?_ (ennreal_sum_le_erase_add N last O)
    rw [closedBinHits_clip_source]
    apply F.closedBinHits_occupation_le_sum hs hT zX B hS N l u (Icc_subset_Icc ha hb)
    · intro i hi
      exact Icc_subset_Icc (hgrid i (hN i hi)).1 (hgrid i (hN i hi)).2.2.1
    · exact selectedSourceCells_cover hlen
  have hpay:ENNReal.ofReal len*ENNReal.ofReal (p/256)*(∑ i∈full,O i) ≤
      ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal I*jointEnergyBudget s F.flow zX T 4
        (max 0 (a-B.rmax-len)) (min T (b+len)) I (np,nf):=by
    apply F.small_closed_bin_cells_payment hs hT zX B hS full l u l w np nf hp hφeq
      (fun i hi=>(hgrid i (hN i (hfullN i hi))).1) (fun _ _=>min_le_left _ _)
      (fun i _=>hJC i) (fun i hi=>hCC i (hN i (hfullN i hi)))
      hM hA hP hL hm hφ hφ1 hconst (fun i hi=>hST i (hN i (hfullN i hi)))
      hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
    · intro i hi
      apply sourceCell_full hT hlen
      have hn:=hN i (hfullN i hi)
      have hne:=(Finset.mem_erase.mp hi).1
      omega
    · exact fun i _ j _ hij=>sourceCells_pairwise_disjoint hlen hij
    · intro i hi
      exact Ioc_subset_Icc_self.trans (selectedSourceCells_enlargement hT hlen (hfullN i hi))
    · exact Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    · exact hI
  have hclip:ENNReal.ofReal (p/256)*O last ≤
      ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal (s.E_cap):=by
    dsimp only [O]
    rw [closedBinHits_clip_receiver]
    exact F.small_closed_bin_cell_crude hs (l last) (left_mem_Icc.mpr (hgrid last le_rfl).2.1)
      zX B (hgrid last le_rfl).1 (min_le_left _ _) (hJC last) (hCC last le_rfl)
      hM hA hP hL hm hφ hφ1 hconst (hST last le_rfl)
      hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
  calc
    _ ≤ ENNReal.ofReal len*ENNReal.ofReal (p/256)*((∑ i∈full,O i)+O last) :=
      mul_le_mul' le_rfl hsum
    _ = ENNReal.ofReal len*ENNReal.ofReal (p/256)*(∑ i∈full,O i)+
        ENNReal.ofReal len*(ENNReal.ofReal (p/256)*O last):=by ring
    _ ≤ ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal I*jointEnergyBudget s F.flow zX T 4
        (max 0 (a-B.rmax-len)) (min T (b+len)) I (np,nf) +
        ENNReal.ofReal len*(ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal (s.E_cap)) :=
      add_le_add hpay (mul_le_mul' le_rfl hclip)
    _ = _:=by ring
lemma jointEnergyBudget_mono_interval (s:Solution) (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) {a b c d I:ℝ} (n:ℕ × ℕ) (hsub:Icc a b ⊆ Icc c d):jointEnergyBudget s α zX T k a b I n ≤ jointEnergyBudget s α zX T k c d I n:=by
 unfold jointEnergyBudget
 exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
lemma stable_source_enlargement {a b T r len I:ℝ} (hr:r ≤ len) (hlen:len ≤ I):Icc (max 0 (a-r-len)) (min T (b+len)) ⊆ Icc (max 0 (a-2*I)) (min T (b+I)):=by
  apply Icc_subset_Icc
  · apply max_le_max le_rfl
    linarith
  · exact min_le_min le_rfl (by linarith)
lemma stable_source_enlargement_length {a b T I:ℝ} (hab:b-a ≤ I):min T (b+I)-max 0 (a-2*I) ≤ 4*I:=by
 linarith [min_le_right T (b+I),le_max_right 0 (a-2*I)]
lemma PhaseFlowOn.stable_small_jointBudget_uniform {s:Solution} {T a b I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (hI:0 < I) (hab:b-a ≤ I):(∑' n:ℕ × ℕ,jointEnergyBudget s F.flow zX T 4 (max 0 (a-2*I)) (min T (b+I)) I n) ≤ (3*(4*4+1)^2:ℕ)*ENNReal.ofReal 4*ENNReal.ofReal (s.E_cap):=by
 exact F.jointEnergyBudget_uniform hs zX 4
  (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)) hI (by norm_num)
  (stable_source_enlargement_length hab)
lemma occupation_divide_cell {p len r I O E B:ℝ≥0∞} (hp:p ≠ 0) (hpfin:p ≠ ⊤) (hl:len ≠ 0) (hlfin:len ≠ ⊤) (h:len*p*O ≤ r*(len*E+I*B)):O ≤ r/p*(E+I/len*B):=by
  have hh:=mul_le_mul' (le_refl ((len*p)⁻¹)) h
  have hprod:len*p ≠ 0:=mul_ne_zero hl hp
  have hprodfin:len*p ≠ ⊤:=ENNReal.mul_ne_top hlfin hpfin
  rw [← mul_assoc,ENNReal.inv_mul_cancel hprod hprodfin,one_mul] at hh
  calc
    O ≤ (len*p)⁻¹*(r*(len*E+I*B)):=hh
    _ = r/p*(E+I/len*B):=by
      rw [ENNReal.mul_inv (Or.inl hl) (Or.inl hlfin),mul_add,div_eq_mul_inv,div_eq_mul_inv,mul_add]
      have he:len⁻¹*(p⁻¹*(r*(len*E)))=r*p⁻¹*E:=by
        calc
          _ = r*p⁻¹*(len⁻¹*len)*E:=by ac_rfl
          _ = _:=by rw [ENNReal.inv_mul_cancel hl hlfin,mul_one]
      rw [mul_assoc _ _ (r*(len*E)),he]
      ring
def cBE (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ):Set (ℝ × Phase) :=
 (fun p:ℝ × Phase=>(p.1,prefixFlow α T p.2 p.1)) ''
  {p:ℝ × Phase | p.1∈closedBinHits α zX B S a b c d p.2}
   ∩ spaceConeDomain α zX T
lemma measurableSet_spaceConeDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):MeasurableSet (spaceConeDomain α zX T):=by
 exact (measurable_fst measurableSet_Ioo).inter
  (measurableSet_lt (measurable_snd.fst.sub measurable_const).norm
   (measurable_const.sub measurable_fst))
lemma PhaseFlowOn.measurable_closedBinEulerian {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T):MeasurableSet (cBE F.flow zX T B S a b c d) :=
 ((F.compact_closedBinHits_joint hs hT zX B hS hJ hC).image
  (continuous_fst.prodMk (F.continuous_prefixFlow hs hT))).measurableSet.inter
   (measurableSet_spaceConeDomain _ _ _)
lemma PhaseFlowOn.mem_closedBinEulerian_iff {E B:Field} {T a b c d r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (z:Phase) (C:ClosedConeBin) (S:Set Phase) (hC:Icc c d⊆Icc 0 T):(r,F.flow z r)∈cBE F.flow zX T C S a b c d ↔ r∈closedBinHits F.flow zX C S a b c d z ∧ (r,F.flow z r)∈spaceConeDomain F.flow zX T:=by
  constructor
  · rintro ⟨⟨⟨r',z'⟩,hh,he⟩,hd⟩
    have hr:r'=r:=congrArg Prod.fst he
    subst r'
    have heq:F.flow z' r=F.flow z r:=by
      have h:=congrArg Prod.snd he
      simpa only [prefixFlow,prefixClamp_eq (hC hh.2.1)] using h
    have hz:z'=z:=(F.bijective r (hC hh.2.1)).1 heq
    subst z'
    exact ⟨hh,hd⟩
  · rintro ⟨hh,hd⟩
    refine ⟨⟨(r,z),hh,?_⟩,hd⟩
    simp only [prefixFlow,prefixClamp_eq (hC hh.2.1)]
lemma PhaseFlowOn.closedBinEulerian_occupation_le {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T):coneOccupation F.flow zX T s.f (cBE F.flow zX T B S a b c d) ≤ labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d):=by
 rw [F.cone_occupation_identity hT zX hs.f_smooth hs.vlasov
  (F.measurable_closedBinEulerian hs hT zX B hS hJ hC) inter_subset_right]
 unfold labelOccupation
 apply lintegral_mono
 intro z
 apply mul_le_mul' le_rfl
 apply measure_mono
 intro r hr
 exact ((F.mem_closedBinEulerian_iff zX z B S hC).mp hr.2).1
lemma PhaseFlowOn.closedBinEulerian_properties {E B:Field} {T a b c d:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase) (hC:Icc c d ⊆ Icc 0 T):∀ p ∈ cBE F.flow zX T C S a b c d,p.1 ∈ Icc c d ∧ C.qmin ≤ q p.2.2 ∧ ∃ z,p.2=F.flow z p.1 ∧ ∃ t∈Icc a b,InClosedConeBin F.flow zX C t p.1 z:=by
 rintro p ⟨⟨⟨r,z⟩,⟨_,hr,t,ht,hbin⟩,he⟩,_⟩
 dsimp only at he
 have heq:(r,F.flow z r)=p:=by
  simpa only [prefixFlow,prefixClamp_eq (hC hr)] using he
 clear he
 subst p
 exact ⟨hr,hbin.2.2.1.1,z,rfl,t,ht,hbin⟩
lemma lintegral_add_left_Ioo (s T:ℝ) (f:ℝ → ℝ≥0∞):(∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r))=∫⁻ t in Ioo s T,f t:=by
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
  calc
    _ = ∫⁻ r:ℝ,(Ioo s T).indicator f (s+r):=by
      apply lintegral_congr
      intro r
      have he:r∈Ioo 0 (T-s) ↔ s+r∈Ioo s T:=by
        simp only [mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      by_cases hr:r∈Ioo 0 (T-s)
      · rw [indicator_of_mem hr,indicator_of_mem (he.mp hr)]
      · rw [indicator_of_notMem hr,indicator_of_notMem (mt he.mpr hr)]
    _ = _:=lintegral_add_left_eq_self _ _
lemma lintegral_retarded_triangle (T:ℝ) {f:ℝ × ℝ → ℝ≥0∞} (hf:Measurable f):(∫⁻ s in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r,s))=∫⁻ t in Ioo (0:ℝ) T,∫⁻ s in Ioo (0:ℝ) t,f (t,s):=by
  let H:Set (ℝ × ℝ):={p | 0<p.1 ∧ p.1<p.2 ∧ p.2<T}
  let g:ℝ × ℝ → ℝ≥0∞:=H.indicator (fun p=>f (p.2,p.1))
  have hH:MeasurableSet H :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hg:Measurable g:=(hf.comp (measurable_snd.prodMk measurable_fst)).indicator hH
  calc
    _ = ∫⁻ s:ℝ,∫⁻ t:ℝ,g (s,t):=by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro s
      by_cases hs:s∈Ioo 0 T
      · rw [indicator_of_mem hs,lintegral_add_left_Ioo s T (fun t=>f (t,s)),← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro t
        have he:(s,t)∈H ↔ t∈Ioo s T:=by simp only [H,mem_ofPred_eq,mem_Ioo,hs.1,true_and]
        by_cases ht:t∈Ioo s T
        · simp only [g,indicator_of_mem ht,indicator_of_mem (he.mpr ht)]
        · simp only [g,indicator_of_notMem ht,indicator_of_notMem (mt he.mp ht)]
      · rw [indicator_of_notMem hs]
        symm
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro t
        exact indicator_of_notMem (fun hh=>hs ⟨hh.1,hh.2.1.trans hh.2.2⟩) _
    _ = ∫⁻ t:ℝ,∫⁻ s:ℝ,g (s,t):=lintegral_lintegral_swap hg.aemeasurable
    _ = _:=by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      by_cases ht:t∈Ioo 0 T
      · rw [indicator_of_mem ht,← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro s
        have he:(s,t)∈H ↔ s∈Ioo 0 t:=by simp only [H,mem_ofPred_eq,mem_Ioo,ht.2,and_true]
        by_cases hs:s∈Ioo 0 t
        · simp only [g,indicator_of_mem hs,indicator_of_mem (he.mpr hs)]
        · simp only [g,indicator_of_notMem hs,indicator_of_notMem (mt he.mp hs)]
      · rw [indicator_of_notMem ht]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro s
        exact indicator_of_notMem (fun hh=>ht ⟨hh.1.trans hh.2.1,hh.2.2⟩) _
lemma lintegral_retarded_triangle_parameter {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ] (T:ℝ) {f:ℝ × ℝ × Ω → ℝ≥0∞} (hf:Measurable f):(∫⁻ s in Ioo (0:ℝ) T,∫⁻ n:Ω,∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r,s,n) ∂volume ∂μ)=∫⁻ t in Ioo (0:ℝ) T,∫⁻ s in Ioo (0:ℝ) t,∫⁻ n:Ω,f (t,s,n) ∂μ:=by
  have hm:Measurable (fun p:(ℝ × ℝ) × Ω=>f (p.1.1,p.1.2,p.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  calc
    _ = ∫⁻ s in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) (T-s),∫⁻ n:Ω,f (s+r,s,n) ∂μ:=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s _
      have hg:Measurable (fun p:Ω × ℝ=>f (s+p.2,s,p.1)) :=
        hf.comp ((measurable_const.add measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst))
      exact lintegral_lintegral_swap hg.aemeasurable
    _ = _:=lintegral_retarded_triangle T hm.lintegral_prod_right'
lemma physicalBin_integral_eq_triangle {V:ℝ → Vec} (hV:Measurable V) (C:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {T:ℝ} (hJT:J⊆Icc 0 T) {g:ConeCoordinate → ℝ≥0∞} (hg:Measurable g):(∫⁻ z,g z ∂pBM V C J)=∫⁻ t in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) t,∫⁻ n:Sphere,(pBB V C J).indicator g (t,r,n) ∂sphM:=by
  have hbase:=measurableSet_physicalBinBase hV C hJ
  unfold pBM
  rw [← lintegral_indicator hbase,lintegral_prod _ (hg.indicator hbase).aemeasurable]
  simp_rw [restrict_Ioo_eq_restrict_Icc]
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  have hm:Measurable (fun p:ℝ × Sphere=>(pBB V C J).indicator g (t,p)) :=
    (hg.indicator hbase).comp (measurable_const.prodMk measurable_id)
  by_cases ht:t∈Icc 0 T
  · rw [indicator_of_mem ht,lintegral_prod _ hm.aemeasurable,← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro r
    by_cases hr:r∈Icc 0 t
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr]
      apply lintegral_eq_zero_of_ae_eq_zero
      apply ae_of_all
      intro n
      exact indicator_of_notMem (fun hz=>hr hz.2.1) _
  · rw [indicator_of_notMem ht]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro p
    exact indicator_of_notMem (fun hz=>ht (hJT hz.1)) _
def coneEulerianIntegrand (s:Solution) (T:ℝ) (X V:ℝ → Vec) (H:Set (ℝ × Phase)) (z:ConeCoordinate):ℝ≥0∞ :=
 ENNReal.ofReal ((z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1)))) *
  ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (pPrt s T p))
   (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))
lemma measurable_coneEulerianIntegrand {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0≤T) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):Measurable (coneEulerianIntegrand s T X V H):=by
 have hn:Measurable (fun z:ConeCoordinate=>z.2.2.1) :=
  measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
 have hW:Measurable (fun z:ConeCoordinate =>
   ENNReal.ofReal ((z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1))))) :=
  (((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2).mul
   (measurable_const.sub (continuous_dot.measurable.comp
    (hn.prodMk ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst)))))).ennreal_ofReal
 have hk:Measurable (fun p:ConeCoordinate × Vec =>
   H.indicator (fun p=>ENNReal.ofReal (pPrt s T p))
    (p.1.2.1,(X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2))):=by
  apply ((hs.continuous_prefixParticle hT).measurable.ennreal_ofReal.indicator hH).comp
  exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
   (((hX.comp (measurable_fst.comp measurable_fst)).sub
    (((measurable_fst.comp measurable_fst).sub
     (measurable_fst.comp (measurable_snd.comp measurable_fst))).smul (hn.comp measurable_fst))).prodMk measurable_snd)
 exact hW.mul hk.lintegral_prod_right'
lemma PhaseFlowOn.cone_occupation_eq_receiver_coordinates {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):coneOccupation F.flow zX T s.f H=∫⁻ t in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) t,∫⁻ n:Sphere,coneEulerianIntegrand s T (fun t=>(pCrv T zX t).1) (fun t=>(pCrv T zX t).2) H (t,r,n) ∂sphM:=by
  have hα:Continuous (fun t=>pCrv T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hg:=measurable_coneEulerianIntegrand hs hT hα.fst.measurable hα.snd.measurable hH
  rw [← lintegral_retarded_triangle_parameter sphM T hg]
  unfold coneOccupation
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  apply lintegral_congr
  intro n
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro R hR
  have ht:r+R∈Icc 0 T:=⟨by linarith [hr.1,hR.1],by linarith [hR.2]⟩
  simp only [coneEulerianIntegrand,pCrv,prefixClamp_eq ht,add_sub_cancel_left]
  congr 1
  apply lintegral_congr
  intro v
  by_cases hp:(r,((zX (r+R)).1-R • n.1,v))∈H
  · rw [indicator_of_mem hp,indicator_of_mem hp,pPrt,prefixClamp_eq (Ioo_subset_Icc_self hr)]
  · rw [indicator_of_notMem hp,indicator_of_notMem hp]
lemma PhaseFlowOn.physical_bin_point_mem {E B:Field} {T a b c d t r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase) (n:Sphere) (v:Vec) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T) (hr:r∈Ioo 0 T) (hrC:r∈Icc c d) (hrt:r<t) (htT:t<T) (hb:(t,r,n)∈pBB (fun t=>(zX t).2) C (Icc a b)) (hv:v∈cBMS C n.1 (velocity (zX t).2)) (hz:inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v))∈S):(r,((zX t).1-(t-r) • n.1,v))∈cBE F.flow zX T C S a b c d:=by
 let z:=inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v))
 have hflow:F.flow z r=((zX t).1-(t-r) • n.1,v) :=
  F.flow_inversePhase (Ioo_subset_Icc_self hr) _
 have hR:0<t-r:=sub_pos.mpr hrt
 have hΔ:(zX t).1-(F.flow z r).1=(t-r) • n.1:=by
  rw [hflow]
  dsimp only
  abel
 have hnorm:t-r=‖(zX t).1-(F.flow z r).1‖:=by
  rw [hΔ,norm_smul,Real.norm_eq_abs,abs_of_pos hR,sphere_norm,mul_one]
 have hn:(t-r)⁻¹ • ((zX t).1-(F.flow z r).1)=n.1:=by
  rw [hΔ,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
 have hbin:InClosedConeBin F.flow zX C t r z:=by
  apply (inClosedConeBin_iff hR).mpr
  rw [hn,hflow]
  refine ⟨?_,hb.2.2.1,hv.1,hb.2.2.2.1,hv.2.1,hb.2.2.2.2,hv.2.2⟩
  simpa only [hflow] using hnorm
 have hh:r∈closedBinHits F.flow zX C S a b c d z:=⟨hz,hrC,t,hb.1,hbin⟩
 have ha:=F.physical_hit_arrival zX ((F.flow z r).1) hr (hJ hb.1) hrt hnorm htT
 have hd:(r,F.flow z r)∈spaceConeDomain F.flow zX T:=by
  refine ⟨hr,?_⟩
  rw [mem_ball,dist_eq_norm']
  linarith [ha.1.2.1]
 have he:=(F.mem_closedBinEulerian_iff zX z C S hC).mpr ⟨hh,hd⟩
 simpa only [hflow] using he
lemma PhaseFlowOn.physicalBinDensity_le_Eulerian {s:Solution} {T a b c d t r:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (C:ClosedConeBin) {S:Set Phase} (hS:tsupport (fun z=>s.f (0,z))⊆S) (n:Sphere) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T) (hr:r∈Ioo 0 T) (hrC:r∈Icc c d) (hrt:r<t) (htT:t<T) (hb:(t,r,n)∈pBB (fun t=>(zX t).2) C (Icc a b)):pBD s (fun t=>(zX t).1) (fun t=>(zX t).2) C t r n ≤ ∫⁻ v:Vec,(cBE F.flow zX T C S a b c d).indicator (fun p=>ENNReal.ofReal (s.f p)) (r,((zX t).1-(t-r) • n.1,v)):=by
  unfold pBD
  rw [← lintegral_indicator (measurableSet_coneBinMomentumSet C _ _)]
  apply lintegral_mono
  intro v
  dsimp only
  by_cases hv:v∈cBMS C n.1 (velocity (zX t).2)
  · rw [indicator_of_mem hv]
    by_cases hf:s.f (r,((zX t).1-(t-r) • n.1,v))=0
    · rw [hf,ENNReal.ofReal_zero]
      exact bot_le
    · have hf0:s.f (0,inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v)))≠0:=by
        rwa [← F.transport_inverse hs.f_smooth hs.vlasov (Ioo_subset_Icc_self hr)]
      have hz:=hS (subset_tsupport _ hf0)
      rw [indicator_of_mem (F.physical_bin_point_mem zX C S n v hJ hC hr hrC hrt htT hb hv hz)]
  · rw [indicator_of_notMem hv]
    exact bot_le
def momentumDirection (v:Vec):Vec:=‖v‖⁻¹ • v
lemma momentumDirection_norm {v:Vec} (hv:v ≠ 0) : ‖momentumDirection v‖=1:=by
  simp [momentumDirection,norm_smul,norm_ne_zero_iff.mpr hv]
def sRep (n:ℕ):ℝ:=64*(2:ℝ)^n
def cRep (n:ℕ):ℝ:=(2:ℝ)⁻¹^n
lemma physicalBinBase_prefix {T:ℝ} (zX:ℝ → Phase) (C:ClosedConeBin) {J:Set ℝ} (hJ:J⊆Icc 0 T):pBB (fun t=>(pCrv T zX t).2) C J=pBB (fun t=>(zX t).2) C J:=by
  ext z
  by_cases hz:z.1∈J
  · simp only [pBB,mem_ofPred_eq,pCrv,prefixClamp_eq (hJ hz)]
  · simp only [pBB,mem_ofPred_eq,hz,false_and]
lemma PhaseFlowOn.physicalBin_weighted_occupation {s:Solution} {T a b:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (C:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hS0:tsupport (fun z=>s.f (0,z))⊆S) (hJ:Icc a b⊆Icc 0 T) (hR:0≤C.rmin) (hD:0≤C.Dmin):ENNReal.ofReal (C.rmin^2*C.Dmin)*(∫⁻ z:ConeCoordinate,pBD s (fun t=>(zX t).1) (fun t=>(zX t).2) C z.1 z.2.1 z.2.2 ∂pBM (fun t=>(zX t).2) C (Icc a b)) ≤ coneOccupation F.flow zX T s.f (cBE F.flow zX T C S a b (max 0 (a-C.rmax)) (min T (b-C.rmin))):=by
  let c:=max 0 (a-C.rmax)
  let d:=min T (b-C.rmin)
  let H:=cBE F.flow zX T C S a b c d
  let X:ℝ → Vec:=fun t=>(pCrv T zX t).1
  let V:ℝ → Vec:=fun t=>(pCrv T zX t).2
  let g:ConeCoordinate → ℝ≥0∞:=fun z =>
    pBD {s with f:=pPrt s T} X V C z.1 z.2.1 z.2.2
  have hC:Icc c d⊆Icc 0 T:=fun _ hr =>
    ⟨(le_max_left _ _).trans hr.1,hr.2.trans (min_le_left _ _)⟩
  have hH:MeasurableSet H:=F.measurable_closedBinEulerian hs hT zX C hS hJ hC
  have hα:Continuous (fun t=>pCrv T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hX:Measurable X:=hα.fst.measurable
  have hV:Measurable V:=hα.snd.measurable
  have hg:Measurable g:=measurable_coneBinDensity
    (hs.continuous_prefixParticle hT).measurable hX hV C
  have hμ:pBM (fun t=>(zX t).2) C (Icc a b) =
      pBM V C (Icc a b):=by
    unfold pBM V
    rw [physicalBinBase_prefix zX C hJ]
  have hgactual (t r:ℝ) (n:Sphere) (ht:t∈Icc 0 T) (hr:r∈Icc 0 T) :
      g (t,r,n)=pBD s (fun t=>(zX t).1)
        (fun t=>(zX t).2) C t r n:=by
    simp only [g,pBD,X,V,pCrv,prefixClamp_eq ht,
      pPrt,prefixClamp_eq hr]
  rw [hμ]
  have he:(∫⁻ z:ConeCoordinate,pBD s (fun t=>(zX t).1)
        (fun t=>(zX t).2) C z.1 z.2.1 z.2.2 ∂pBM V C (Icc a b)) =
      ∫⁻ z,g z ∂pBM V C (Icc a b):=by
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    exact (hgactual z.1 z.2.1 z.2.2 (hJ hz.1)
      ⟨hz.2.1.1,hz.2.1.2.trans (hJ hz.1).2⟩).symm
  rw [he,physicalBin_integral_eq_triangle hV C measurableSet_Icc hJ hg,
    F.cone_occupation_eq_receiver_coordinates hs hT zX hH]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro t ht
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro r hr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro n
  dsimp only
  have ht':=Ioo_subset_Icc_self ht
  have hr':r∈Ioo 0 T:=⟨hr.1,hr.2.trans ht.2⟩
  by_cases hz:(t,r,n)∈pBB V C (Icc a b)
  · rw [indicator_of_mem hz,hgactual t r n ht' (Ioo_subset_Icc_self hr')]
    have hz':(t,r,n)∈pBB (fun t=>(zX t).2) C (Icc a b):=by
      rwa [show V=(fun t=>(pCrv T zX t).2) from rfl,
        physicalBinBase_prefix zX C hJ] at hz
    have hrC:r∈Icc c d:=by
      constructor
      · exact max_le hr.1.le (by linarith [hz'.1.1,hz'.2.2.1.2])
      · exact le_min hr'.2.le (by linarith [hz'.1.2,hz'.2.2.1.1])
    have hden:=F.physicalBinDensity_le_Eulerian hs zX C hS0 n hJ hC hr' hrC hr.2 ht.2 hz'
    have hw:C.rmin^2*C.Dmin ≤ (t-r)^2*(1-dot n.1 (velocity (zX t).2)):=by
      exact mul_le_mul (sq_le_sq₀ hR (sub_pos.mpr hr.2).le |>.mpr hz'.2.2.1.1)
        hz'.2.2.2.2.1 hD (sq_nonneg _)
    change _ ≤ coneEulerianIntegrand s T X V H (t,r,n)
    have hprefix:coneEulerianIntegrand s T X V H (t,r,n) =
        ENNReal.ofReal ((t-r)^2*(1-dot n.1 (velocity (zX t).2))) *
          ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (s.f p))
            (r,((zX t).1-(t-r) • n.1,v)):=by
      simp only [coneEulerianIntegrand,X,V,pCrv,prefixClamp_eq ht']
      congr 1
      apply lintegral_congr
      intro v
      by_cases hp:(r,((zX t).1-(t-r) • n.1,v))∈H
      · simp only [indicator_of_mem hp,pPrt,prefixClamp_eq (Ioo_subset_Icc_self hr')]
      · simp only [indicator_of_notMem hp]
    rw [hprefix]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hw) hden
  · rw [indicator_of_notMem hz,mul_zero]
    exact bot_le
lemma Admissible.uniform_particle_density_constant {d:Datum} (hd:Admissible d):∃ C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (t:ℝ),t ∈ Icc 0 T → ∀ (z:Phase),0 ≤ s.f (t,z) ∧ s.f (t,z) ≤ C:=by
 obtain ⟨C,hC⟩:=hd.1.continuous.bounded_above_of_compact_support hd.2.1
 refine ⟨max 0 C,le_max_left _ _,?_⟩
 intro s T F hs h0 t ht z
 refine ⟨hs.nonnegative t ht z,?_⟩
 rw [F.transport_inverse hs.f_smooth hs.vlasov ht,h0]
 exact (le_abs_self _).trans ((hC _).trans (le_max_right _ _))
lemma Admissible.uniform_physicalBinDensity_constant {d:Datum} (hd:Admissible d):∃ C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (X V:ℝ→Vec) (B:ClosedConeBin) (t r:ℝ) (n:Sphere) (P θ σ:ℝ),r∈Icc 0 T → 0≤P → 0≤θ → 0≤σ → B.qmax≤P → B.dmax≤8*θ^2 → B.emax≤8*σ^2 → pBD s X V B t r n≤ENNReal.ofReal (128*C*P^3*(min θ σ)^2):=by
 obtain ⟨C,hC,hb⟩:=Admissible.uniform_particle_density_constant hd
 refine ⟨C,hC,?_⟩
 intro s T F hs h0 X V B t r n P θ σ hr hP hθ hσ hq hd he
 exact coneBin_density_bound (sphere_norm n).le (norm_velocity_lt_one _).le hP hθ hσ hC
  hq hd he (fun v=>(hb s T F hs h0 r hr _).2)
lemma Admissible.uniform_actual_bin_Cauchy {d : Datum} (hd₀ : Admissible d) :
    ∃ C₀ : ℝ, 0≤C₀ ∧ ∀ (s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX : ReceiverCurve T) (C : ClosedConeBin) (S : Set Phase)
      (a b I P θ φ σ : ℝ) (k j : ℕ), IsCompact S →
      tsupport (fun z => s.f (0,z))⊆S → Icc a b⊆Icc 0 T →
      0<I → 0<P → 0≤θ → 0≤φ → 0≤σ → 0<C.rmin → 0<C.Dmin →
      C.qmax≤P → C.dmax≤8*θ^2 → C.Dmax≤8*φ^2 → C.emax≤8*σ^2 →
      (∀ D∈Icc C.Dmin C.Dmax, DyadicWindow k j (Real.sqrt (D/2))) →
      let X : ℝ → Vec := fun t => (pCrv T zX t).1
      let V : ℝ → Vec := fun t => (pCrv T zX t).2
      let N : ConeCoordinate → ℝ≥0∞ := fun z => pBD s X V C z.1 z.2.1 z.2.2
      let D := ENNReal.ofReal (128*C₀*P^3*(min θ σ)^2)
      let M := coneOccupation F.flow zX T s.f
        (cBE F.flow zX T C S a b (max 0 (a-C.rmax)) (min T (b-C.rmin))) /
          ENNReal.ofReal (C.rmin^2*C.Dmin)
      (∫⁻ z : ConeCoordinate, ENNReal.ofReal (z.1-z.2.1) *
        ENNReal.ofReal (pCG s T X z) * N z ∂pBM V C (Icc a b)) ≤
      (ENNReal.ofReal I * gFB s X (fun t => velocity (V t)) k a b I j)^(1/2:ℝ) *
        (min (D^2*(volume (Icc a b)*ENNReal.ofReal (C.rmax-C.rmin)*ENNReal.ofReal (384*φ^2)))
          (D*M))^(1/2:ℝ) := by
  obtain ⟨C₀,hC₀,hbound⟩ := hd₀.uniform_physicalBinDensity_constant
  refine ⟨C₀,hC₀,?_⟩
  intro s T F hs hT h0 zX C S a b I P θ φ σ k j hS hS0 hJ hI hP hθ hφ hσ hR hD hq hd hDmax he hangle
  dsimp only
  let X : ℝ → Vec := fun t => (pCrv T zX t).1
  let V : ℝ → Vec := fun t => (pCrv T zX t).2
  let N : ConeCoordinate → ℝ≥0∞ := fun z => pBD s X V C z.1 z.2.1 z.2.2
  let μ := pBM V C (Icc a b)
  have hα : Continuous (fun t => pCrv T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hX : Measurable X := hα.fst.measurable
  have hV : Measurable V := hα.snd.measurable
  have hN : AEMeasurable N μ :=
    physicalBinDensity_aemeasurable hs hT hX hV C measurableSet_Icc hJ
  have hG := hs.measurable_prefixConeGood hT hX
  have hW : AEMeasurable (fun z : ConeCoordinate => ENNReal.ofReal (z.1-z.2.1)*
      ENNReal.ofReal (pCG s T X z)) μ :=
    ((measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal.mul hG.ennreal_ofReal).aemeasurable
  apply lintegral_product_bound_two μ hW hN
  · have hfield := hs.physicalBin_goodField hT hX hV C k j hJ hI hangle
    apply le_trans _ hfield
    apply le_of_eq
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    have hr : 0≤z.1-z.2.1 := sub_nonneg.mpr hz.2.1.2
    have hg : 0≤pCG s T X z := add_nonneg (norm_nonneg _) (abs_nonneg _)
    dsimp only
    rw [mul_pow,← ENNReal.ofReal_pow hr,← ENNReal.ofReal_pow hg,← ENNReal.ofReal_mul (sq_nonneg _)]
  · apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    exact hbound s T F hs h0 X V C z.1 z.2.1 z.2.2 P θ σ
      ⟨hz.2.1.1,hz.2.1.2.trans (hJ hz.1).2⟩ hP.le hθ hσ hq hd he
  · have hmass := F.physicalBin_weighted_occupation hs hT zX C hS hS0 hJ hR.le hD.le
    have hμ : pBM (fun t => (zX t).2) C (Icc a b) = μ := by
      unfold μ pBM V
      rw [physicalBinBase_prefix zX C hJ]
    rw [hμ] at hmass
    have hne : ENNReal.ofReal (C.rmin^2*C.Dmin)≠0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    apply (ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    convert hmass using 1
    congr 1
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    simp only [N,X,V,pBD,pCrv,prefixClamp_eq (hJ hz.1)]
  · exact physicalBinMeasure_volume hV C measurableSet_Icc hφ hDmax
lemma norm_momentum_of_high_band {v:Vec} {w:ℝ} (hw:16≤ w) (hq:w/8≤ q v):w/16≤‖v‖:=by
  have hqn:=q_pos v
  have hn:=norm_nonneg v
  have hqs:=q_sq v
  nlinarith [sq_nonneg (q v-w/8),sq_nonneg (‖v‖-w/16)]
def DirectionOverlap {ι κ : Type*} (l r : ι → ℝ) (l' r' : κ → ℝ) :=
  {ij : ι × κ // max (l ij.1) (l' ij.2) < min (r ij.1) (r' ij.2)}
noncomputable instance {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l r : ι → ℝ) (l' r' : κ → ℝ):Fintype (DirectionOverlap l r l' r'):=by
  unfold DirectionOverlap
  exact Fintype.ofFinite _
lemma directionOverlap_card_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l r : ι → ℝ) (l' r' : κ → ℝ)
    (hleft:∀ i j,i ≠ j → Disjoint (Ico (l i) (r i)) (Ico (l j) (r j)))
    (hright:∀ i j,i ≠ j → Disjoint (Ico (l' i) (r' i)) (Ico (l' j) (r' j))):Fintype.card (DirectionOverlap l r l' r') ≤ Fintype.card ι + Fintype.card κ:=by
  classical
  let charge:DirectionOverlap l r l' r' → ι ⊕ κ:=fun z =>
    if l z.1.1 ≤ l' z.1.2 then Sum.inr z.1.2 else Sum.inl z.1.1
  have hc:Function.Injective charge:=by
    intro a b hab
    have ha:=a.2
    have hb:=b.2
    dsimp [charge] at hab
    split_ifs at hab with h₁ h₂ h₂
    · have hj:a.1.2 = b.1.2:=Sum.inr.inj hab
      have hi:a.1.1 = b.1.1:=by
        by_contra hn
        have hd:=Set.disjoint_left.mp (hleft _ _ hn)
        apply hd (a:=l' a.1.2)
        · exact ⟨h₁,(le_max_right _ _).trans_lt (lt_of_lt_of_le ha (min_le_left _ _))⟩
        · rw [hj]
          exact ⟨h₂,(le_max_right _ _).trans_lt (lt_of_lt_of_le hb (min_le_left _ _))⟩
      exact Subtype.ext (Prod.ext hi hj)
    · have hi:a.1.1 = b.1.1:=Sum.inl.inj hab
      have hj:a.1.2 = b.1.2:=by
        by_contra hn
        have hd:=Set.disjoint_left.mp (hright _ _ hn)
        apply hd (a:=l a.1.1)
        · exact ⟨(lt_of_not_ge h₁).le,
            (le_max_left _ _).trans_lt (lt_of_lt_of_le ha (min_le_right _ _))⟩
        · rw [hi]
          exact ⟨(lt_of_not_ge h₂).le,
            (le_max_left _ _).trans_lt (lt_of_lt_of_le hb (min_le_right _ _))⟩
      exact Subtype.ext (Prod.ext hi hj)
  simpa only [Fintype.card_sum] using Fintype.card_le_of_injective charge hc
lemma retarded_boundary_hit_duration {H:Set ℝ} (arrival:ℝ → ℝ)
    (B:Finset ℝ) {L:ℝ}
    (hdelay:∀ s ∈ H,arrival s - s ≤ L):volume {s ∈ H | ∃ b ∈ B,s ≤ b ∧ b ≤ arrival s} ≤
      (B.card:ℝ≥0∞) * ENNReal.ofReal L:=by
  classical
  have hcov:{s ∈ H | ∃ b ∈ B,s ≤ b ∧ b ≤ arrival s} ⊆
      ⋃ b ∈ B,Icc (b-L) b:=by
    intro s hs
    obtain ⟨b,hb,hsb,hba⟩:=hs.2
    exact mem_iUnion.mpr ⟨b,mem_iUnion.mpr ⟨hb,by
      have:=hdelay s hs.1
      constructor <;> linarith⟩⟩
  calc
    _ ≤ volume (⋃ b ∈ B,Icc (b-L) b):=measure_mono hcov
    _ ≤ ∑ b ∈ B,volume (Icc (b-L) b):=measure_biUnion_finset_le B _
    _ = (B.card:ℝ≥0∞) * ENNReal.ofReal L:=by
      simp only [Real.volume_Icc,sub_sub_cancel]
      simp
lemma velocity_direction_deficit {v:Vec} (hv:v ≠ 0) :
    ‖velocity v - momentumDirection v‖ ≤ (q v)⁻¹^2:=by
  have hn:0 < ‖v‖:=norm_pos_iff.mpr hv
  have hq:=q_pos v
  have hnq:=norm_lt_q v
  have hsq:=q_sq v
  have he:velocity v = (‖v‖ / q v) • momentumDirection v:=by
    rw [velocity,momentumDirection,smul_smul]
    congr 1
    field_simp
  rw [he]
  conv_lhs=>arg 1; rhs; rw [← one_smul ℝ (momentumDirection v)]
  rw [← sub_smul,norm_smul,
    momentumDirection_norm hv,mul_one,Real.norm_eq_abs,abs_of_nonpos]
  · have hr:0 < q v * (q v + ‖v‖):=mul_pos hq (by positivity)
    have hid:1 - ‖v‖/q v = (q v * (q v + ‖v‖))⁻¹:=by
      field_simp
      nlinarith
    rw [neg_sub,hid]
    rw [inv_pow]
    exact (inv_le_inv₀ hr (sq_pos_of_pos hq)).mpr (by nlinarith)
  · exact sub_nonpos.mpr ((div_le_one hq).mpr hnq.le)
lemma velocity_change_of_direction {v w:Vec} {δ ε : ℝ}
    (hv:v ≠ 0) (hw:w ≠ 0)
    (hdir : ‖momentumDirection v - momentumDirection w‖ ≤ δ)
    (hvq:(q v)⁻¹^2 ≤ ε) (hwq:(q w)⁻¹^2 ≤ ε) :
    ‖velocity v - velocity w‖ ≤ δ + 2*ε:=by
  calc
    _ = ‖(velocity v-momentumDirection v) +
      (momentumDirection v-momentumDirection w) + (momentumDirection w-velocity w)‖:=by
        congr 1; abel
    _ ≤ ‖velocity v-momentumDirection v‖ + ‖momentumDirection v-momentumDirection w‖ +
      ‖momentumDirection w-velocity w‖:=(norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε + δ + ε:=by
      gcongr
      · exact (velocity_direction_deficit hv).trans hvq
      · rw [norm_sub_rev]; exact (velocity_direction_deficit hw).trans hwq
    _ = _:=by ring
lemma refined_direction_hit_duration_of_hits {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l r : ι → ℝ) (l' r' : κ → ℝ)
    (hleft:∀ i j,i ≠ j → Disjoint (Ico (l i) (r i)) (Ico (l j) (r j)))
    (hright:∀ i j,i ≠ j → Disjoint (Ico (l' i) (r' i)) (Ico (l' j) (r' j)))
    {X Y a u:ℝ → Vec} {D H:Set ℝ} {c R:ℝ}
    (hc:0 < c)
    (hD:∀ i,Ico (l i) (r i) ⊆ D)
    (hcover:∀ t ∈ H,(∃ i,t ∈ Ico (l i) (r i)) ∧
      (∃ j,t ∈ Ico (l' j) (r' j)))
    (hXc:ContinuousOn X D) (hYc:ContinuousOn Y D)
    (hX:∀ t ∈ interior D,HasDerivAt X (a t) t)
    (hY:∀ t ∈ interior D,HasDerivAt Y (u t) t)
    (hstable:∀ z:DirectionOverlap l r l' r',
      (H ∩ Ico (max (l z.1.1) (l' z.1.2)) (min (r z.1.1) (r' z.1.2))).Nonempty →
      ∃ v:Vec,c ≤ ‖v‖ ∧ ∀ t ∈ Ioo (max (l z.1.1) (l' z.1.2))
        (min (r z.1.1) (r' z.1.2)),‖u t-a t-v‖ ≤ c/2)
    (hsep:∀ t ∈ H,‖Y t - X t‖ ≤ R):volume H ≤ (Fintype.card ι + Fintype.card κ : ℝ≥0∞) * ENNReal.ofReal (4*R/c):=by
  classical
  let C:DirectionOverlap l r l' r' → Set ℝ :=
    fun z=>Ico (max (l z.1.1) (l' z.1.2)) (min (r z.1.1) (r' z.1.2))
  have hcov:H ⊆ ⋃ z,H ∩ C z:=by
    intro t ht
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩:=hcover t ht
    have he:max (l i) (l' j) ≤ t:=max_le hi.1 hj.1
    have hf:t < min (r i) (r' j):=lt_min hi.2 hj.2
    exact mem_iUnion.mpr ⟨⟨(i,j),he.trans_lt hf⟩,ht,he,hf⟩
  have hCD (z:DirectionOverlap l r l' r'):C z ⊆ D:=fun _ ht =>
    hD z.1.1 ⟨(le_max_left _ _).trans ht.1,ht.2.trans_le (min_le_left _ _)⟩
  have hcell (z:DirectionOverlap l r l' r'):volume (H ∩ C z) ≤ ENNReal.ofReal (4*R/c):=by
    by_cases hh:(H ∩ C z).Nonempty
    · obtain ⟨v,hv,hvel⟩:=hstable z hh
      apply stable_cell_duration (convex_Ico _ _) inter_subset_right hc hv
        (hXc.mono (hCD z)) (hYc.mono (hCD z))
      · intro t ht
        exact hX t (interior_mono (hCD z) ht)
      · intro t ht
        exact hY t (interior_mono (hCD z) ht)
      · intro t ht
        apply hvel t
        simpa only [C,interior_Ico] using ht
      · intro t ht
        exact hsep t ht.1
    · rw [not_nonempty_iff_eq_empty.mp hh,measure_empty]
      exact bot_le
  calc
    volume H ≤ volume (⋃ z,H ∩ C z):=measure_mono hcov
    _ ≤ ∑ z,volume (H ∩ C z):=measure_iUnion_fintype_le volume _
    _ ≤ ∑ _z:DirectionOverlap l r l' r',ENNReal.ofReal (4*R/c) :=
      Finset.sum_le_sum (fun z _=>hcell z)
    _ = (Fintype.card (DirectionOverlap l r l' r'):ℝ≥0∞) * ENNReal.ofReal (4*R/c):=by simp
    _ ≤ _:=by
      gcongr
      exact_mod_cast directionOverlap_card_le l r l' r' hleft hright
lemma relative_velocity_direction_cell {V W:ℝ → Vec} {t s₀ t₀ : ℝ} {c δ ε : ℝ}
    (hVt:V t ≠ 0) (hVs:V s₀ ≠ 0) (hWt:W t ≠ 0) (hWs:W s₀ ≠ 0)
    (hWt₀ : W t₀ ≠ 0)
    (hVdir : ‖momentumDirection (V t)-momentumDirection (V s₀)‖ ≤ δ)
    (hWdir : ‖momentumDirection (W t)-momentumDirection (W s₀)‖ ≤ δ)
    (hWcross : ‖momentumDirection (W s₀)-momentumDirection (W t₀)‖ ≤ δ)
    (hVqt:(q (V t))⁻¹^2 ≤ ε) (hVqs:(q (V s₀))⁻¹^2 ≤ ε)
    (hWqt:(q (W t))⁻¹^2 ≤ ε) (hWqs:(q (W s₀))⁻¹^2 ≤ ε)
    (hWqt₀ : (q (W t₀))⁻¹^2 ≤ ε)
    (hhit:2*c ≤ ‖velocity (V s₀)-velocity (W t₀)‖)
    (hsmall : δ+2*ε ≤ c/4):c ≤ ‖velocity (V s₀)-velocity (W s₀)‖ ∧
      ‖velocity (V t)-velocity (W t)-(velocity (V s₀)-velocity (W s₀))‖ ≤ c/2:=by
  have hcross:=velocity_change_of_direction hWs hWt₀ hWcross hWqs hWqt₀
  constructor
  · have hn:=norm_sub_le (velocity (V s₀)-velocity (W s₀))
      (velocity (W t₀)-velocity (W s₀))
    have he:velocity (V s₀)-velocity (W s₀)-(velocity (W t₀)-velocity (W s₀)) =
        velocity (V s₀)-velocity (W t₀):=by abel
    rw [he,norm_sub_rev (velocity (W t₀))] at hn
    have hnn:=norm_nonneg (velocity (W s₀)-velocity (W t₀))
    linarith
  · have hvs:=velocity_change_of_direction hVt hVs hVdir hVqt hVqs
    have hws:=velocity_change_of_direction hWt hWs hWdir hWqt hWqs
    have he:velocity (V t)-velocity (W t)-(velocity (V s₀)-velocity (W s₀)) =
      (velocity (V t)-velocity (V s₀))-(velocity (W t)-velocity (W s₀)):=by abel
    rw [he]
    exact (norm_sub_le _ _).trans (by linarith)
lemma direction_good_hit_separation {X:ℝ → Vec} {Y n:Vec} {V:ℝ → Vec}
    {s t δ ε b:ℝ} (hst:s ≤ t)
    (hX:∀ r ∈ Icc s t,HasDerivWithinAt X (velocity (V r)) (Icc s t) r)
    (hnz:∀ r ∈ Icc s t,V r ≠ 0)
    (hq:∀ r ∈ Icc s t,(q (V r))⁻¹^2 ≤ ε)
    (hdir:∀ r ∈ Icc s t,‖momentumDirection (V r)-momentumDirection (V t)‖ ≤ δ)
    (hcone:X t-Y=(t-s) • n) (hbin : ‖velocity (V t)-n‖ ≤ b) :
    ‖Y-X s‖ ≤ (δ+2*ε+b)*(t-s):=by
  have ht:t ∈ Icc s t:=right_mem_Icc.mpr hst
  have hd (r:ℝ) (hr:r ∈ Icc s t):HasDerivWithinAt (fun v=>X v-v • n) (velocity (V r)-n) (Icc s t) r:=by
    have hh:=(hX r hr).sub ((hasDerivWithinAt_id r _).smul_const n)
    change HasDerivWithinAt (fun v=>X v-v • n) (velocity (V r)-1 • n) (Icc s t) r at hh
    simpa only [one_smul] using hh
  have hb (r:ℝ) (hr:r ∈ Icc s t) : ‖velocity (V r)-n‖ ≤ δ+2*ε+b:=by
    have hc:=velocity_change_of_direction (hnz r hr) (hnz t ht) (hdir r hr) (hq r hr) (hq t ht)
    calc
      _ = ‖(velocity (V r)-velocity (V t))+(velocity (V t)-n)‖:=by congr 1; abel
      _ ≤ _:=(norm_add_le _ _).trans (add_le_add hc hbin)
  have hh:=(convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.mpr hst) ht
  have he:X t-t • n-(X s-s • n)=Y-X s:=by
    calc
      _ = (X t-Y-(t-s) • n)+(Y-X s):=by rw [sub_smul]; abel
      _ = _:=by rw [hcone,sub_self,zero_add]
  rw [he,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] at hh
  exact hh
lemma PhaseFlowOn.direction_closed_bin_hit_separation {s:Solution} {T φ δ ε t τ l r:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (zY : Phase) (B:ClosedConeBin)
    (hcellT:Ico l r ⊆ Icc 0 T) (ht:t ∈ Ico l r) (hτ : τ ∈ Ico l r)
    (hnz:∀ u ∈ Ico l r,(zX u).2 ≠ 0)
    (hq:∀ u ∈ Ico l r,(q (zX u).2)⁻¹^2 ≤ ε)
    (hdir:∀ a ∈ Ico l r,∀ b ∈ Ico l r,
      ‖momentumDirection (zX a).2-momentumDirection (zX b).2‖ ≤ δ)
    (hbin:InClosedConeBin F.flow zX B τ t zY)
    (hr:0 < B.rmin) (hφ : 0 < φ)
    (hd:B.dmax ≤ φ^2/32) (hDlo : φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2)
    (hw:4 ≤ φ*B.wmin) (hsmall : δ+2*ε ≤ φ/16) :
    ‖(F.flow zY t).1-(zX t).1‖ ≤ 5*B.rmax*φ:=by
  obtain ⟨n,_,hcone,hbound,_,_⟩:=small_closed_bin_hit_geometry hbin hr hφ hd hDlo hDhi hw
  have hdelay:=hbin.2.1
  have hta:t ≤ τ:=by linarith [hdelay.1]
  have hinside:Icc t τ ⊆ Ico l r:=fun u hu=>⟨ht.1.trans hu.1,hu.2.trans_lt hτ.2⟩
  have hST:=hinside.trans hcellT
  have hder (u:ℝ) (hu:u ∈ Icc t τ):HasDerivWithinAt
      (fun v=>(zX v).1) (velocity (zX u).2) (Icc t τ) u:=by
    have hh:HasDerivWithinAt (fun v=>(zX v).1)
        (velocity (zX u).2) (Icc 0 T) u:=(zX.ode u (hST hu))
    exact hh.mono hST
  have hh:=direction_good_hit_separation hta hder
    (fun u hu=>hnz u (hinside hu)) (fun u hu=>hq u (hinside hu))
    (fun u hu=>hdir u (hinside hu) τ hτ) hcone hbound
  calc
    _ ≤ (δ+2*ε+4*φ)*(τ-t):=hh
    _ ≤ (5*φ)*(τ-t):=mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr hta)
    _ ≤ (5*φ)*B.rmax:=mul_le_mul_of_nonneg_left hdelay.2 (by positivity)
    _ = _:=by ring
lemma PhaseFlowOn.direction_good_hit_duration {s:Solution} {T φ δ ε : ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (zY : Phase) (B:ClosedConeBin)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l r : ι → ℝ) (l' r' : κ → ℝ)
    (hleft:∀ i j,i ≠ j → Disjoint (Ico (l i) (r i)) (Ico (l j) (r j)))
    (hright:∀ i j,i ≠ j → Disjoint (Ico (l' i) (r' i)) (Ico (l' j) (r' j)))
    (hsrcT:∀ i,Ico (l i) (r i) ⊆ Icc 0 T)
    (hrecT:∀ j,Ico (l' j) (r' j) ⊆ Icc 0 T)
    (hsrcnz:∀ i t,t ∈ Ico (l i) (r i) → (F.flow zY t).2 ≠ 0)
    (hrecnz:∀ j t,t ∈ Ico (l' j) (r' j) → (zX t).2 ≠ 0)
    (hsrcq:∀ i t,t ∈ Ico (l i) (r i) → (q (F.flow zY t).2)⁻¹^2 ≤ ε)
    (hrecq:∀ j t,t ∈ Ico (l' j) (r' j) → (q (zX t).2)⁻¹^2 ≤ ε)
    (hsrcdir:∀ i,∀ a ∈ Ico (l i) (r i),∀ b ∈ Ico (l i) (r i),
      ‖momentumDirection (F.flow zY a).2-momentumDirection (F.flow zY b).2‖ ≤ δ)
    (hrecdir:∀ j,∀ a ∈ Ico (l' j) (r' j),∀ b ∈ Ico (l' j) (r' j),
      ‖momentumDirection (zX a).2-momentumDirection (zX b).2‖ ≤ δ)
    {H:Set ℝ} (arrival:ℝ → ℝ)
    (hcover:∀ t ∈ H,∃ i,t ∈ Ico (l i) (r i))
    (hgood:∀ t ∈ H,∃ j,t ∈ Ico (l' j) (r' j) ∧ arrival t ∈ Ico (l' j) (r' j))
    (hbin:∀ t ∈ H,InClosedConeBin F.flow zX B (arrival t) t zY)
    (hr:0 < B.rmin) (hφ : 0 < φ)
    (hd:B.dmax ≤ φ^2/32) (hDlo : φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2)
    (hw:4 ≤ φ*B.wmin) (hsmall : δ+2*ε ≤ φ/16):volume H ≤ (Fintype.card ι + Fintype.card κ : ℝ≥0∞) * ENNReal.ofReal (80*B.rmax):=by
  have hcov:∀ t ∈ H,(∃ i,t ∈ Ico (l i) (r i)) ∧
      (∃ j,t ∈ Ico (l' j) (r' j)):=by
    intro t ht
    obtain ⟨j,hj,_⟩:=hgood t ht
    exact ⟨hcover t ht,j,hj⟩
  have hsep (t:ℝ) (ht:t ∈ H) : ‖(F.flow zY t).1-(zX t).1‖ ≤ 5*B.rmax*φ:=by
    obtain ⟨j,hj,hja⟩:=hgood t ht
    exact F.direction_closed_bin_hit_separation zX zY B (hrecT j) hj hja
      (hrecnz j) (hrecq j) (hrecdir j) (hbin t ht) hr hφ hd hDlo hDhi hw hsmall
  have hstab (z:DirectionOverlap l r l' r')
      (hh:(H ∩ Ico (max (l z.1.1) (l' z.1.2)) (min (r z.1.1) (r' z.1.2))).Nonempty):∃ v:Vec,φ/4 ≤ ‖v‖ ∧ ∀ t ∈ Ioo (max (l z.1.1) (l' z.1.2))
        (min (r z.1.1) (r' z.1.2)),
        ‖velocity (F.flow zY t).2-velocity (zX t).2-v‖ ≤ (φ/4)/2:=by
    obtain ⟨u,hu,huc⟩:=hh
    have hui:u ∈ Ico (l z.1.1) (r z.1.1) :=
      ⟨(le_max_left _ _).trans huc.1,huc.2.trans_le (min_le_left _ _)⟩
    have huj:u ∈ Ico (l' z.1.2) (r' z.1.2) :=
      ⟨(le_max_right _ _).trans huc.1,huc.2.trans_le (min_le_right _ _)⟩
    obtain ⟨j,hj,hja⟩:=hgood u hu
    have hjz:j=z.1.2:=by
      by_contra hne
      exact Set.disjoint_left.mp (hright j z.1.2 hne) hj huj
    subst j
    obtain ⟨_,_,_,_,hlo,_⟩:=small_closed_bin_hit_geometry (hbin u hu) hr hφ hd hDlo hDhi hw
    have hsmall' : δ+2*ε ≤ (φ/4)/4:=by linarith
    have hh (t:ℝ) (hti:t ∈ Ico (l z.1.1) (r z.1.1))
        (htj:t ∈ Ico (l' z.1.2) (r' z.1.2)) :=
      relative_velocity_direction_cell (V:=fun t=>(F.flow zY t).2)
        (W:=fun t=>(zX t).2) (t:=t) (s₀:=u) (t₀:=arrival u)
        (c:=φ/4) (δ:=δ) (ε:=ε)
        (hsrcnz _ t hti) (hsrcnz _ u hui) (hrecnz _ t htj) (hrecnz _ u huj) (hrecnz _ _ hja)
        (hsrcdir _ t hti u hui) (hrecdir _ t htj u huj) (hrecdir _ u huj _ hja)
        (hsrcq _ t hti) (hsrcq _ u hui) (hrecq _ t htj) (hrecq _ u huj) (hrecq _ _ hja)
        (show 2*(φ/4) ≤ ‖velocity (F.flow zY u).2-velocity (zX (arrival u)).2‖ by linarith)
        hsmall'
    refine ⟨velocity (F.flow zY u).2-velocity (zX u).2,(hh u hui huj).1,?_⟩
    intro t ht
    exact (hh t ⟨(le_max_left _ _).trans ht.1.le,ht.2.trans_le (min_le_left _ _)⟩
      ⟨(le_max_right _ _).trans ht.1.le,ht.2.trans_le (min_le_right _ _)⟩).2
  have hbound:=refined_direction_hit_duration_of_hits l r l' r' hleft hright
    (X:=fun t=>(zX t).1) (Y:=fun t=>(F.flow zY t).1)
    (a:=fun t=>velocity (zX t).2) (u:=fun t=>velocity (F.flow zY t).2)
    (D:=Icc 0 T) (H:=H) (R:=5*B.rmax*φ)
    (by positivity:0 < φ/4) hsrcT hcov
    ((zX.cont).fst) ((F.continuousOn_time zY).fst)
    (fun t ht=>((zX.ode t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)))
    (fun t ht=>((F.ode zY t (interior_subset ht)).hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).fst)
    hstab hsep
  have he:4*(5*B.rmax*φ)/(φ/4)=80*B.rmax:=by field_simp [hφ.ne']; ring
  simpa only [he] using hbound
lemma receiver_cells_good_or_bad {κ : Type*} [Fintype κ]
    (l r : κ→ℝ) {s t:ℝ} (hst:s≤ t) (hc:∃j,s∈Ico (l j) (r j)):(∃j,s∈Ico (l j) (r j) ∧ t∈Ico (l j) (r j)) ∨
      ∃b∈Finset.univ.image r,s≤ b ∧ b≤ t:=by
  classical
  obtain ⟨j,hj⟩:=hc
  by_cases ht:t<r j
  · exact Or.inl ⟨j,hj,⟨hj.1.trans hst,ht⟩⟩
  · exact Or.inr ⟨r j,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,hj.2.le,le_of_not_gt ht⟩
lemma PhaseFlowOn.direction_total_hit_duration {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (zY : Phase) (B:ClosedConeBin)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (l r : ι→ℝ) (l' r' : κ→ℝ)
    (hleft:∀i j,i≠j→Disjoint (Ico (l i) (r i)) (Ico (l j) (r j)))
    (hright:∀i j,i≠j→Disjoint (Ico (l' i) (r' i)) (Ico (l' j) (r' j)))
    {δ ε φ : ℝ}
    (hsrcT:∀i,Ico (l i) (r i)⊆Icc 0 T)
    (hrecT:∀j,Ico (l' j) (r' j)⊆Icc 0 T)
    (hsrcnz:∀i t,t∈Ico (l i) (r i)→(F.flow zY t).2≠0)
    (hrecnz:∀j t,t∈Ico (l' j) (r' j)→(zX t).2≠0)
    (hsrcq:∀i t,t∈Ico (l i) (r i)→(q (F.flow zY t).2)⁻¹^2≤ε)
    (hrecq:∀j t,t∈Ico (l' j) (r' j)→(q (zX t).2)⁻¹^2≤ε)
    (hsrcdir:∀i,∀a∈Ico (l i) (r i),∀b∈Ico (l i) (r i),
      ‖momentumDirection (F.flow zY a).2-momentumDirection (F.flow zY b).2‖≤δ)
    (hrecdir:∀j,∀a∈Ico (l' j) (r' j),∀b∈Ico (l' j) (r' j),
      ‖momentumDirection (zX a).2-momentumDirection (zX b).2‖≤δ)
    {H:Set ℝ} (arrival:ℝ→ℝ)
    (hsrc:∀t∈H,∃i,t∈Ico (l i) (r i))
    (hrec:∀t∈H,∃j,t∈Ico (l' j) (r' j))
    (hbin:∀t∈H,InClosedConeBin F.flow zX B (arrival t) t zY)
    (hr:0<B.rmin) (hrmax:0≤ B.rmax) (hφ : 0<φ)
    (hd:B.dmax≤φ^2/32) (hDlo : φ^2/2≤ B.Dmin) (hDhi:B.Dmax≤8*φ^2)
    (hw:4≤φ*B.wmin) (hsmall : δ+2*ε≤φ/16):volume H≤(Fintype.card ι+Fintype.card κ : ℝ≥0∞)*ENNReal.ofReal (81*B.rmax):=by
  classical
  let ends:=Finset.univ.image r'
  let Bad:={t∈H | ∃b∈ends,t≤ b ∧ b≤ arrival t}
  let Good:=H\Bad
  have hgood:∀t∈Good,∃j,t∈Ico (l' j) (r' j) ∧ arrival t∈Ico (l' j) (r' j):=by
    intro t ht
    have hh:=(hbin t ht.1).2.1.1
    rcases receiver_cells_good_or_bad l' r' (s:=t) (t:=arrival t)
      (by linarith) (hrec t ht.1) with hg|hb
    · exact hg
    · exact False.elim (ht.2 ⟨ht.1,hb⟩)
  have hg:=F.direction_good_hit_duration zX zY B l r l' r' hleft hright
    hsrcT hrecT hsrcnz hrecnz hsrcq hrecq hsrcdir hrecdir arrival
    (fun t ht=>hsrc t ht.1) hgood (fun t ht=>hbin t ht.1)
    hr hφ hd hDlo hDhi hw hsmall
  have hb:volume Bad≤(Fintype.card κ : ℝ≥0∞)*ENNReal.ofReal B.rmax:=by
    have he:ends.card≤ Fintype.card κ:=(Finset.card_image_le).trans (by simp)
    have h:=retarded_boundary_hit_duration (H:=H) arrival ends
      (fun t ht=>(hbin t ht).2.1.2)
    apply h.trans
    gcongr
  have hc:H⊆Good∪Bad:=by
    intro t ht
    by_cases htb:t∈Bad
    · exact Or.inr htb
    · exact Or.inl ⟨ht,htb⟩
  calc
    volume H≤ volume Good+volume Bad:=(measure_mono hc).trans (measure_union_le _ _)
    _ ≤ (Fintype.card ι+Fintype.card κ : ℝ≥0∞)*ENNReal.ofReal (80*B.rmax)+
      (Fintype.card κ : ℝ≥0∞)*ENNReal.ofReal B.rmax:=add_le_add hg hb
    _ ≤ (Fintype.card ι+Fintype.card κ : ℝ≥0∞)*ENNReal.ofReal (80*B.rmax)+
      (Fintype.card ι+Fintype.card κ : ℝ≥0∞)*ENNReal.ofReal B.rmax:=by gcongr; exact le_add_left le_rfl
    _ = _:=by
      rw [←mul_add,←ENNReal.ofReal_add (by positivity) hrmax]
      congr 2
      ring
def CurvatureBound {U W:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f:U → W) (C:ℝ):Prop :=
  ∀ x h,‖f (x+h)+f (x-h)-(2:ℝ) • f x‖≤ C*‖h‖^2
lemma CurvatureBound.prodMk {U V W:Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f:U → V} {g:U → W} {H:ℝ}
    (hf:CurvatureBound f H) (hg:CurvatureBound g H):CurvatureBound (fun x=>(f x,g x)) H:=by
  intro x v
  exact max_le (hf x v) (hg x v)
lemma PhaseFlowOn.closedEulerian_stable_budget {s:Solution} {T M A P L a b massScale φ C p len I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq:φ=(2:ℝ)⁻¹^nf) (ha:0 ≤ a) (hb:b ≤ T) (hlen:0 < len) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hstable:2*len ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hrmax:0 ≤ B.rmax) (hrad:B.rmax ≤ len) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncBoot (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncBoot (fun t=>(F.flow z t).2) T M A P L) (hI:0 < I):coneOccupation F.flow zX T s.f (cBE F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤ ENNReal.ofReal (40*B.rmax)/ENNReal.ofReal (p/256)* (ENNReal.ofReal (s.E_cap)+ ENNReal.ofReal I/ENNReal.ofReal len*jointEnergyBudget s F.flow zX T 4 (max 0 (a-B.rmax-len)) (min T (b+len)) I (np,nf)):=by
 have hp0:0 < p:=by rw [hp]; positivity
 have ho:=F.small_closed_bin_refined_stable hs hT zX B hS np nf hp hφeq
  ha hb hlen hM hA hP hL hm hφ hφ1 hconst hstable hqmin hqmax hmq hmw
  hr hrmax hrad hd hDlo hDhi hw HX HZ hI
 have hbnd:=occupation_divide_cell
  (p:=ENNReal.ofReal (p/256)) (len:=ENNReal.ofReal len)
  (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  (ENNReal.ofReal_pos.mpr hlen).ne' ENNReal.ofReal_ne_top ho
 have he:=F.closedBinEulerian_occupation_le (c:=max 0 (a-B.rmax)) (d:=min T (b-B.rmin))
  hs hT zX B hS (Icc_subset_Icc ha hb)
  (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
 refine he.trans ((show labelOccupation (fun z=>s.f (0,z))
   (closedBinHits F.flow zX B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤
   labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T) from ?_).trans hbnd)
 unfold labelOccupation
 apply lintegral_mono
 intro z
 apply mul_le_mul' le_rfl
 apply measure_mono
 rintro u ⟨hz,hu,t,ht,hbin⟩
 exact ⟨hz,⟨(le_max_left _ _).trans hu.1,hu.2.trans (min_le_left _ _)⟩,t,ht,hbin⟩
def rCB (T w:ℝ) (k:Fin 4→ℕ):ClosedConeBin where
 rmin:=max 1 T*cRep (k 3)/2
 rmax:=2*max 1 T*cRep (k 3)
 qmin:=sRep (k 0)/128
 qmax:=sRep (k 0)/32
 wmin:=w/8
 wmax:=8*w
 dmin:=cRep (k 1)^2/2
 dmax:=8*cRep (k 1)^2
 Dmin:=cRep (k 2)^2/2
 Dmax:=8*cRep (k 2)^2
 emin:=0
 emax:=2
lemma representativeClosedBin_radius_pos (T w:ℝ) (k:Fin 4→ℕ):0<(rCB T w k).rmin:=by
 have h:0 < max (1:ℝ) T:=zero_lt_one.trans_le (le_max_left _ _)
 dsimp [rCB,cRep]
 positivity
lemma finset_subset_dyadicBox {ι : Type*} [Fintype ι] (S:Finset (ι→ℕ)):∃M:ℕ,S⊆dyadicBox ι M:=by
  classical
  obtain ⟨M,hM⟩:=(S.biUnion (fun k=>Finset.univ.image k)).exists_nat_subset_range
  refine ⟨M,?_⟩
  intro k hk
  simp only [dyadicBox,Fintype.mem_piFinset]
  intro i
  apply hM
  exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
lemma PhaseFlowOn.closedEulerian_crude_budget {s:Solution} {T a b I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hI:b-a≤I) (hr:0≤B.rmin) (hq:0<B.qmin):coneOccupation F.flow zX T s.f (cBE F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤ ENNReal.ofReal (I+B.rmax)/ENNReal.ofReal B.qmin* ENNReal.ofReal (s.E_cap):=by
 let c:=max 0 (a-B.rmax)
 let d:=min T (b-B.rmin)
 have hC:Icc c d⊆Icc 0 T:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
 have hb:=F.cone_occupation_energy_bound (p:=B.qmin) (a:=c) (b:=d) hT hs zX
  (F.measurable_closedBinEulerian hs hT zX B hS hJ hC) inter_subset_right hq.le
  (fun r z hz=>(F.closedBinEulerian_properties zX B S hC (r,z) hz).1)
  (fun r z hz=>(F.closedBinEulerian_properties zX B S hC (r,z) hz).2.1)
 have hw:d-c≤I+B.rmax:=by
  dsimp [c,d]
  linarith [min_le_right T (b-B.rmin),le_max_right 0 (a-B.rmax)]
 have hb':=hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hw) le_rfl)
 have hh:=mul_le_mul' (le_refl ((ENNReal.ofReal B.qmin)⁻¹)) hb'
 rw [←mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,one_mul] at hh
 exact hh.trans_eq (by rw [div_eq_mul_inv]; ac_rfl)
lemma PhaseFlowOn.stable_jointBudget_entry {s:Solution} {T a b I r len:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (hI:0<I) (hab:b-a≤ I) (hr:r≤ len) (hlen:len≤ I) (n:ℕ×ℕ):jointEnergyBudget s F.flow zX T 4 (max 0 (a-r-len)) (min T (b+len)) I n ≤
      ENNReal.ofReal (3468*s.E_cap):=by
  have hmono:=jointEnergyBudget_mono_interval (I:=I) s F.flow zX T 4 n
    (stable_source_enlargement (a:=a) (b:=b) (T:=T) hr hlen)
  refine hmono.trans ((ENNReal.le_tsum n).trans ?_)
  have hsum:=F.stable_small_jointBudget_uniform hs zX hI hab
  apply hsum.trans_eq
  rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤3468)]
  norm_num
lemma PhaseFlowOn.closedEulerian_baseline_budget {s:Solution}
    {T M A P L a b massScale φ C p len I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T)
    (zX : ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S)
    (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq : φ=(2:ℝ)⁻¹^nf)
    (ha:0 ≤ a) (hb:b ≤ T) (hlen:0 < len) (hlenI:len≤ I) (hab:b-a≤ I)
    (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L)
    (hm:0 < massScale) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hconst:128 ≤ C)
    (hstable:2*len ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2)
    (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32)
    (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin)
    (hr:0 < B.rmin) (hrmax:0 ≤ B.rmax)
    (hd:B.dmax ≤ φ^2/32)
    (hDlo : φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin)
    (HX:IncBoot (fun t=>(zX t).2) T M A P L)
    (HZ:∀ z∈S,IncBoot (fun t=>(F.flow z t).2) T M A P L):coneOccupation F.flow zX T s.f
      (cBE F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤
      ENNReal.ofReal (35512320*B.rmax/p*(1+I/len))*
        ENNReal.ofReal s.E_cap:=by
  have hp0:0<p:=by rw [hp]; positivity
  have hI:0<I:=hlen.trans_le hlenI
  have hq0:0<B.qmin:=(div_pos hp0 (by norm_num)).trans_le hqmin
  by_cases hrad:B.rmax≤ len
  · have ho:=F.closedEulerian_stable_budget hs hT zX B hS np nf hp hφeq
      ha hb hlen hM hA hP hL hm hφ hφ1 hconst hstable hqmin hqmax hmq hmw
      hr hrmax hrad hd hDlo hDhi hw HX HZ hI
    have he:=F.stable_jointBudget_entry hs zX hI hab hrad hlenI (np,nf)
    have hbound:=ho.trans (mul_le_mul' le_rfl (add_le_add le_rfl
      (mul_le_mul' le_rfl he)))
    have heq:ENNReal.ofReal (40*B.rmax)/ENNReal.ofReal (p/256)*
        (ENNReal.ofReal s.E_cap+
          ENNReal.ofReal I/ENNReal.ofReal len*ENNReal.ofReal (3468*s.E_cap))=
        ENNReal.ofReal ((40*B.rmax)/(p/256)*(1+(I/len)*3468))*
          ENNReal.ofReal s.E_cap:=by
      rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤3468)]
      rw [ENNReal.ofReal_mul (by positivity:0≤(40*B.rmax)/(p/256)),
        ENNReal.ofReal_div_of_pos (by positivity:0<p/256),
        ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by positivity:0≤ I/len),ENNReal.ofReal_div_of_pos hlen]
      ring
    rw [heq] at hbound
    apply hbound.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have he:(40*B.rmax)/(p/256)*(1+I/len*3468)=
        10240*B.rmax/p*(1+I/len*3468):=by ring
    rw [he]
    have hh:1+I/len*3468≤3468*(1+I/len):=by linarith
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  · have ho:=F.closedEulerian_crude_budget hs hT zX B hS (Icc_subset_Icc ha hb) hab hr.le hq0
    apply ho.trans
    apply mul_le_mul' _ le_rfl
    rw [←ENNReal.ofReal_div_of_pos hq0]
    apply ENNReal.ofReal_le_ofReal
    have hlenr:len≤ B.rmax:=(lt_of_not_ge hrad).le
    have hn:0≤ I+B.rmax:=by positivity
    calc
      (I+B.rmax)/B.qmin≤(I+B.rmax)/(p/128) :=
        div_le_div_of_nonneg_left hn (by positivity) hqmin
      _ ≤ (B.rmax*(1+I/len))/(p/128):=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hi:I≤ B.rmax*(I/len):=by
          have hh:=mul_le_mul_of_nonneg_right hlenr (div_nonneg hI.le hlen.le)
          have he:len*(I/len)=I:=by field_simp
          rwa [he] at hh
        nlinarith
      _ ≤ 35512320*B.rmax/p*(1+I/len):=by
        have he:(B.rmax*(1+I/len))/(p/128)=128*B.rmax/p*(1+I/len):=by ring
        rw [he]
        gcongr
        norm_num
lemma selectedSourceCells_card {T len a b r:ℝ} (hlen:0<len) (hab:a≤b) (hr:0≤r):((sSC T len a b r).card:ℝ)≤2+(b-a+r)/len:=by
  classical
  let N:=sSC T len a b r
  by_cases hN:N.Nonempty
  · let lo:=N.min' hN
    let hi:=N.max' hN
    have hlo:lo∈N:=Finset.min'_mem _ _;have hhi:hi∈N:=Finset.max'_mem _ _;have hlh:lo≤hi:=Finset.min'_le _ _ hhi
    have hsub:N⊆Finset.Icc lo hi:=by
      intro i hiN;exact Finset.mem_Icc.mpr ⟨Finset.min'_le _ _ hiN,Finset.le_max' _ _ hiN⟩
    have hc:N.card≤hi+1-lo:=by
      simpa only [Nat.card_Icc] using Finset.card_le_card hsub
    have hc':(N.card:ℝ)≤(hi:ℝ)+1-(lo:ℝ):=by
      have hh:(N.card:ℝ)≤((hi+1-lo:ℕ):ℝ):=Nat.cast_le.mpr hc
      simpa only [Nat.cast_sub (by omega:lo≤hi+1),Nat.cast_add,Nat.cast_one] using hh
    have hu:(hi:ℝ)*len≤b:=(Finset.mem_filter.mp hhi).2.1
    have hl:a-r≤((lo:ℝ)+1)*len:=by
      have hh:=(Finset.mem_filter.mp hlo).2.2
      exact hh.trans (by simpa only [sourceCellHi,Nat.cast_add,Nat.cast_one] using
        (min_le_right T (((lo+1:ℕ):ℝ)*len)))
    apply (mul_le_mul_iff_left₀ hlen).mp
    have he:(2+(b-a+r)/len)*len=2*len+(b-a+r):=by field_simp
    rw [he];nlinarith [mul_le_mul_of_nonneg_right hc' hlen.le]
  · have hz:N=∅:=Finset.not_nonempty_iff_eq_empty.mp hN
    change (N.card:ℝ)≤_;rw [hz,Finset.card_empty,Nat.cast_zero]
    have:0≤(b-a+r)/len:=div_nonneg (by linarith) hlen.le
    linarith
lemma stabilityLength_pos {P C M A p w φ:ℝ} (hP:0 < P) (hC:0 < C) (hM:0 < M) (hp:0 < p) (hw:0 < w) (hφ:0 < φ):0 < stabilityLength P C M A p w φ:=by
 unfold stabilityLength stabilityRate
 have hm:0 < min p w:=lt_min hp hw
 have hr:0 < M/φ+Real.sqrt (A*Real.log (2+P)/φ) :=
  add_pos_of_pos_of_nonneg (div_pos hM hφ) (Real.sqrt_nonneg _)
 positivity
lemma cappedRepresentative_pos (n:ℕ):0 < cRep n:=by
 dsimp [cRep]
 positivity
lemma cappedRepresentative_le_one (n:ℕ):cRep n ≤ 1:=by
 exact pow_le_one₀ (by norm_num) (by norm_num)
lemma ennreal_half_ofReal {x : ℝ} (hx : 0≤x) :
    (ENNReal.ofReal x)^(1/2:ℝ)=ENNReal.ofReal (Real.sqrt x) := by
  rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
lemma sqrt_near_product {a b I E r φ D : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hI : 0≤I) (hE : 0≤E) (hr : 0≤r) (hφ : 0≤φ) (hD : 0≤D) :
    Real.sqrt (a*E)*Real.sqrt (D^2*(b*I*r*φ^2))=
      D*φ*Real.sqrt (a*I)*Real.sqrt (b*E)*Real.sqrt r := by
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hD]
  calc
    _ = D*Real.sqrt ((a*E)*(b*I*r*φ^2)) := by
      rw [Real.sqrt_mul (mul_nonneg ha hE)]
      ring
    _ = D*Real.sqrt ((a*I)*(b*E)*r*φ^2) := by congr 2; ring
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0≤(a*I)*(b*E)*r),
        Real.sqrt_sq hφ,Real.sqrt_mul (by positivity : 0≤(a*I)*(b*E)),
        Real.sqrt_mul (mul_nonneg ha hI)]
      ring
structure WeightedDirectionPartition (V _K : ℝ → Vec) (a b _w δ : ℝ) where
  count : ℕ
  time : ℕ → ℝ
  initial : time 0 = a
  terminal : time count = b
  strict : StrictMonoOn time (Iic count)
  direction_control : ∀ m < count, ∀ t ∈ Icc (time m) (time (m + 1)),
    ‖momentumDirection (V t) - momentumDirection (V (time m))‖ ≤ δ
lemma WeightedDirectionPartition.cell_subset {V K : ℝ → Vec} {a b w δ : ℝ}
    (D : WeightedDirectionPartition V K a b w δ) {i : ℕ} (hi : i < D.count) :
    Icc (D.time i) (D.time (i + 1)) ⊆ Icc a b := by
  intro t ht
  refine ⟨?_, ?_⟩
  · rw [← D.initial]
    exact (D.strict.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.zero_le i)).trans ht.1
  · rw [← D.terminal]
    exact ht.2.trans (D.strict.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega))
lemma eventually_direction_absorption (C:ℝ):∀ᶠ P:ℝ in atTop,1≤ P ∧ 1≤ Real.log (2+P) ∧
      ∀ w δ : ℝ,P^(3/5:ℝ)≤ w → w^(-3/5:ℝ)≤δ →
        1≤ w ∧ 16≤ w ∧ P≤ w^2 ∧ Real.log (2+P)≤ Real.sqrt w ∧
          4*C*(Real.log (2+P))^2≤ w*δ:=by
  have ht (k:ℕ) (ε : ℝ) (hε : 0<ε) (D:ℝ):∀ᶠ P:ℝ in atTop,D*(Real.log (2+P))^k≤ P^ε:=by
    have ho:=(isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).const_mul_left (D*2^k)
    filter_upwards [ho.bound (by norm_num:(0:ℝ)<1),eventually_ge_atTop (2:ℝ)] with P hp hP
    have hp0:0<P:=by linarith
    have hlog:0≤ Real.log P:=Real.log_nonneg (by linarith)
    have hlog2nonneg:0≤ Real.log (2+P):=Real.log_nonneg (by linarith)
    have hlog2:Real.log (2+P)≤2*Real.log P:=by
      calc
        _≤ Real.log (P^2):=Real.log_le_log (by positivity) (by nlinarith)
        _=_:=by rw [Real.log_pow]; norm_num
    have hbo : |D*2^k| * (Real.log P)^k≤ P^ε:=by
      simpa only [Real.norm_eq_abs,Real.rpow_natCast,abs_mul,abs_of_nonneg (pow_nonneg hlog _),
        one_mul,abs_of_pos (Real.rpow_pos_of_pos hp0 _)] using hp
    calc
      D*(Real.log (2+P))^k≤|D| * (Real.log (2+P))^k:=mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _≤|D| * (2*Real.log P)^k:=by gcongr
      _=|D*2^k| * (Real.log P)^k:=by rw [mul_pow,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤2^k)]; ring
      _≤_:=hbo
  filter_upwards [ht 1 (3/10) (by norm_num) 1,ht 2 (6/25) (by norm_num) (4*C),
    (tendsto_rpow_atTop (by norm_num:(0:ℝ)<3/5)).eventually_ge_atTop 16,
    (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with P hroot hcharge h16 hL hP
  refine ⟨hP,hL,?_⟩
  intro w δ hw hδ
  have hp0:=zero_lt_one.trans_le hP
  have hw16:=h16.trans hw
  have hw1:1≤ w:=by linarith
  have hw0:=zero_lt_one.trans_le hw1
  have hsq:P≤ w^2:=by
    calc
      P = P^(1:ℝ):=(Real.rpow_one P).symm
      _≤ P^(6/5:ℝ):=Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _=(P^(3/5:ℝ))^2:=by rw [←Real.rpow_natCast,←Real.rpow_mul hp0.le]; norm_num
      _≤ w^2:=pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hw _
  have hs:Real.log (2+P)≤ Real.sqrt w:=by
    simp only [pow_one,one_mul] at hroot
    apply hroot.trans
    rw [Real.sqrt_eq_rpow]
    calc
      P^(3/10:ℝ) = (P^(3/5:ℝ))^(1/2:ℝ):=by rw [←Real.rpow_mul hp0.le]; norm_num
      _≤ w^(1/2:ℝ):=Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hw (by norm_num)
  refine ⟨hw1,hw16,hsq,hs,?_⟩
  calc
    4*C*(Real.log (2+P))^2≤ P^(6/25:ℝ):=hcharge
    _=(P^(3/5:ℝ))^(2/5:ℝ):=by rw [←Real.rpow_mul hp0.le]; norm_num
    _≤ w^(2/5:ℝ):=Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hw (by norm_num)
    _=w^(1+(-3/5:ℝ)):=by norm_num
    _=w*w^(-3/5:ℝ):=by rw [Real.rpow_add hw0,Real.rpow_one]
    _≤ w*δ:=mul_le_mul_of_nonneg_left hδ hw0.le
lemma pureOccupation_crude_scalar {I h H p:ℝ}
    (hI:0≤ I) (hh:0≤ h) (hH:1≤ H) (hp:0<p):(I+2*H*h)/(p/128)≤(1000000000*H^2)*(max I h/p):=by
  have hR:0≤ max I h:=hI.trans (le_max_left _ _)
  have hIH:I≤ H*max I h:=(le_max_left _ _).trans (le_mul_of_one_le_left hR hH)
  have hhH:H*h≤ H*max I h:=mul_le_mul le_rfl (le_max_right _ _) hh (by linarith)
  have hH2:H≤ H^2:=by nlinarith
  have hH0:0≤ H:=by linarith
  calc
    _=128*(I+2*H*h)/p:=by ring
    _≤384*H*max I h/p:=by
      apply div_le_div_of_nonneg_right _ hp.le
      nlinarith
    _≤(1000000000*H^2)*max I h/p:=by gcongr; nlinarith
    _=_:=by ring
lemma pureOccupation_clipped_ratio {I lam h:ℝ} (hI:0<I) (hlam:0<lam):1+I/min I (lam/2)≤4*max 1 (max (I/lam) (h/lam)):=by
  let R:=max 1 (max (I/lam) (h/lam))
  have hR:1≤ R:=le_max_left _ _
  have hIR:I/lam≤ R:=(le_max_left _ _).trans (le_max_right _ _)
  rcases le_total I (lam/2) with hc|hc
  · rw [min_eq_left hc,div_self hI.ne']; change _≤4*R; linarith
  · rw [min_eq_right hc]
    have he:I/(lam/2)=2*(I/lam):=by field_simp [hlam.ne']
    rw [he]; change _≤4*R; linarith
lemma pureOccupation_stable_scalar {I h H p lam:ℝ}
    (hI:0<I) (hh:0≤ h) (hH:1≤ H) (hp:0<p) (hlam:0<lam):35512320*(2*H*h)/p*(1+I/min I (lam/2))≤
      (1000000000*H^2)*((h/p)*max 1 (max (I/lam) (h/lam))):=by
  have hR:0≤ max 1 (max (I/lam) (h/lam)):=zero_le_one.trans (le_max_left _ _)
  have hH0:0≤ H:=by linarith
  calc
    _≤35512320*(2*H*h)/p*(4*max 1 (max (I/lam) (h/lam))) :=
      mul_le_mul_of_nonneg_left (pureOccupation_clipped_ratio hI hlam) (by positivity)
    _=(284098560*H)*((h/p)*max 1 (max (I/lam) (h/lam))):=by ring
    _≤_:=by apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
lemma pureOccupation_improved_scalar {I h H p I₀ φ : ℝ}
    (hh:0≤ h) (hH:1≤ H) (hp:0<p) (hI₀ : 0<I₀) (hφ : 0≤φ):2*(2*H*h)/(p/128)*φ^(-29/25:ℝ)*max 1 (max (I/I₀) ((2*H*h)/I₀))≤
      (1000000000*H^2)*((h/p)*φ^(-29/25:ℝ)*max 1 (max (I/I₀) (h/I₀))):=by
  let R:=max 1 (max (I/I₀) (h/I₀))
  have hR:1≤ R:=le_max_left _ _
  have hHH:1≤2*H:=by linarith
  have hH0:0≤ H:=by linarith
  have hR' : max 1 (max (I/I₀) ((2*H*h)/I₀))≤2*H*R:=by
    have hIR:I/I₀≤ R:=(le_max_left _ _).trans (le_max_right _ _)
    have hhR:h/I₀≤ R:=(le_max_right _ _).trans (le_max_right _ _)
    have hR0:R≤2*H*R:=le_mul_of_one_le_left (zero_le_one.trans hR) hHH
    refine max_le (hR.trans hR0) (max_le (hIR.trans hR0) ?_)
    apply (div_le_iff₀ hI₀).mpr
    have hh':=mul_le_mul_of_nonneg_left ((div_le_iff₀ hI₀).mp hhR)
      (by positivity:0≤2*H)
    simpa only [mul_assoc] using hh'
  calc
    _≤2*(2*H*h)/(p/128)*φ^(-29/25:ℝ)*(2*H*R) :=
      mul_le_mul_of_nonneg_left hR' (by positivity)
    _=(1024*H^2)*((h/p)*φ^(-29/25:ℝ)*R):=by ring
    _≤_:=by apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
lemma ImprovedWindow.min_mass {P p w φ : ℝ} (h:ImprovedWindow P p w φ):P^(7/10:ℝ)≤ min p w ∧ (min p w)^(-49/100:ℝ)≤φ ∧ φ≤(min p w)^(-4/25:ℝ):=by
  rcases le_total p w with hpw|hwp
  · rw [min_eq_left hpw]
    exact ⟨h.1,h.2.2.1,by convert h.2.2.2.1 using 1; norm_num⟩
  · rw [min_eq_right hwp]
    exact ⟨h.2.1,h.2.2.2.2.1,by convert h.2.2.2.2.2 using 1; norm_num⟩
lemma pureOccupation_of_three {P C₀ C₁ M A p w φ h I K:ℝ} {O E:ℝ≥0∞}
    (hK:0≤ K)
    (h₀ : O≤ ENNReal.ofReal (K*(max I h/p))*E)
    (h₁ : C₀/min p w<φ → O≤ ENNReal.ofReal (K*((h/p)*max 1
      (max (I/stabilityLength P C₁ M A p w φ) (h/stabilityLength P C₁ M A p w φ))))*E)
    (h₂ : ImprovedWindow P p w φ → O≤ ENNReal.ofReal (K*((h/p)*φ^(-29/25:ℝ)*
      max 1 (max (I/(min p w/P)^2) (h/(min p w/P)^2))))*E):O≤ ENNReal.ofReal (K*pureOccupationEnvelope P C₀ C₁ M A p w φ h I)*E:=by
  classical
  unfold pureOccupationEnvelope
  dsimp only
  split_ifs with ha hi hi <;>
    simp only [mul_min_of_nonneg _ _ hK,ENNReal.ofReal_min,min_mul]
  · exact le_min (le_min h₀ (h₁ ha)) (le_min h₀ (h₂ hi))
  · exact le_min (le_min h₀ (h₁ ha)) h₀
  · exact le_min h₀ (le_min h₀ (h₂ hi))
  · exact le_min h₀ h₀
section
variable {V K : ℝ→Vec} {a b w δ : ℝ}
namespace WeightedDirectionPartition
lemma halfopen_disjoint (D:WeightedDirectionPartition V K a b w δ)
    (i j:Fin D.count) (hne:i≠j):Disjoint (Ico (D.time i) (D.time (i+1))) (Ico (D.time j) (D.time (j+1))):=by
  apply Ico_disjoint_Ico.mpr
  have hn:(i:ℕ)≠j:=fun h=>hne (Fin.ext h)
  rcases lt_or_gt_of_ne hn with hij|hji
  · exact (min_le_left _ _).trans ((D.strict.monotoneOn (a:=(i:ℕ)+1) (b:=(j:ℕ)) (by simp only [mem_Iic]; omega)
      (by simp only [mem_Iic]; omega) (by omega)).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans ((D.strict.monotoneOn (a:=(j:ℕ)+1) (b:=(i:ℕ)) (by simp only [mem_Iic]; omega)
      (by simp only [mem_Iic]; omega) (by omega)).trans (le_max_left _ _))
lemma halfopen_cover (D:WeightedDirectionPartition V K a b w δ) {t:ℝ}
    (ht:t∈Ico a b):∃i:Fin D.count,t∈Ico (D.time i) (D.time (i+1)):=by
  have ht' : t∈Ico (D.time 0) (D.time D.count):=by rwa [D.initial,D.terminal]
  obtain ⟨i,hi,hit⟩:=mem_iUnion₂.mp (Ico_subset_biUnion_Ico D.count D.time ht')
  exact ⟨⟨i,Finset.mem_range.mp hi⟩,hit⟩
lemma cell_direction_oscillation (D:WeightedDirectionPartition V K a b w δ)
    (i:Fin D.count) {s t:ℝ}
    (hs:s∈Icc (D.time i) (D.time (i+1))) (ht:t∈Icc (D.time i) (D.time (i+1))) :
    ‖momentumDirection (V t)-momentumDirection (V s)‖≤2*δ:=by
  calc
    _≤‖momentumDirection (V t)-momentumDirection (V (D.time i))‖+
        ‖momentumDirection (V (D.time i))-momentumDirection (V s)‖:=norm_sub_le_norm_sub_add_norm_sub _ _ _
    _≤δ+δ:=add_le_add (D.direction_control i i.isLt t ht)
      (by rw [norm_sub_rev]; exact D.direction_control i i.isLt s hs)
    _=_:=by ring
end WeightedDirectionPartition
end
lemma PhaseFlowOn.momentum_le_on_initial_tsupport {d:Datum} {s:Solution} {T P:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:SmoothClassicalPrefix d s T) (hT:0≤ T)
    (hP:∀ z,s.f (0,z)≠0→∀r∈Icc 0 T,q (F.flow z r).2≤ P)
    {z:Phase} (hz:z∈tsupport d.f₀) {r:ℝ} (hr:r∈Icc 0 T):q (F.flow z r).2≤ P:=by
  have hc:Continuous (fun z=>q (prefixFlow F.flow T z r).2) :=
    (contDiff_q (k:=1)).continuous.comp
      (((F.continuous_prefixFlow hs.energyPrefix hT).comp (continuous_const.prodMk continuous_id)).snd)
  have hsub:Function.support d.f₀⊆{z | q (prefixFlow F.flow T z r).2≤ P}:=by
    intro z hz
    simpa only [mem_ofPred_eq,prefixFlow,prefixClamp_eq hr] using hP z (by simpa only [hs.initial_f,Function.mem_support] using hz) r hr
  have hh:=closure_minimal hsub (isClosed_le hc continuous_const) hz
  simpa only [mem_ofPred_eq,prefixFlow,prefixClamp_eq hr] using hh
lemma momentum_ne_zero_of_band {v:Vec} {w:ℝ} (hw:16≤ w) (hq:w/8≤ q v):v≠0:=by
  intro he
  have hh:=norm_momentum_of_high_band hw hq
  rw [he,norm_zero] at hh
  linarith
lemma inv_q_sq_le_of_lower {v:Vec} {m:ℝ} (hm:0 < m) (h:m ≤ q v):(q v)⁻¹ ^ 2 ≤ m⁻¹ ^ 2:=by
  gcongr
  exact inv_nonneg.mpr (q_pos v).le
lemma PhaseFlowOn.direction_partition_closed_duration {s:Solution} {T c d e w p δ ε φ : ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (zY : Phase) (B:ClosedConeBin)
    (DY:WeightedDirectionPartition (fun t=>(F.flow zY t).2)
      (fun t=>s.E (t,(F.flow zY t).1)+cross (velocity (F.flow zY t).2) (s.B (t,(F.flow zY t).1))) c d p δ)
    (DX:WeightedDirectionPartition (fun t=>(zX t).2)
      (fun t=>s.E (t,(zX t).1)+cross (velocity (zX t).2) (s.B (t,(zX t).1))) c e w δ)
    (hc:0≤ c) (hdT:d≤ T) (heT:e≤ T) (hde:d≤ e)
    (hsnz:∀t∈Icc c d,(F.flow zY t).2≠0)
    (hrnz:∀t∈Icc c e,(zX t).2≠0)
    (hsq:∀t∈Icc c d,(q (F.flow zY t).2)⁻¹^2≤ε)
    (hrq:∀t∈Icc c e,(q (zX t).2)⁻¹^2≤ε)
    {H:Set ℝ} (hH:H⊆Icc c d)
    (hbin:∀r∈H,∃t,InClosedConeBin F.flow zX B t r zY)
    (hr:0<B.rmin) (hrmax:0≤ B.rmax) (hφ : 0<φ)
    (hd:B.dmax≤φ^2/32) (hDlo : φ^2/2≤ B.Dmin) (hDhi:B.Dmax≤8*φ^2)
    (hw:4≤φ*B.wmin) (hsmall:2*δ+2*ε≤φ/16):volume H≤ ENNReal.ofReal (((DY.count:ℝ)+DX.count)*(81*B.rmax)):=by
  classical
  choose arrival harr using hbin
  let ar:ℝ→ℝ:=fun r=>if h:r∈H then arrival r h else 0
  have hsubY (i:Fin DY.count):Ico (DY.time i) (DY.time (i+1))⊆Icc c d :=
    Ico_subset_Icc_self.trans (DY.cell_subset i.isLt)
  have hsubX (i:Fin DX.count):Ico (DX.time i) (DX.time (i+1))⊆Icc c e :=
    Ico_subset_Icc_self.trans (DX.cell_subset i.isLt)
  have hb:=F.direction_total_hit_duration zX zY B
    (fun i:Fin DY.count=>DY.time i) (fun i=>DY.time (i+1))
    (fun i:Fin DX.count=>DX.time i) (fun i=>DX.time (i+1))
    DY.halfopen_disjoint DX.halfopen_disjoint
    (fun i=>(hsubY i).trans (Icc_subset_Icc hc hdT))
    (fun i=>(hsubX i).trans (Icc_subset_Icc hc heT))
    (fun i t ht=>hsnz t (hsubY i ht)) (fun i t ht=>hrnz t (hsubX i ht))
    (fun i t ht=>hsq t (hsubY i ht)) (fun i t ht=>hrq t (hsubX i ht))
    (fun i a ha b hb=>DY.cell_direction_oscillation i (Ico_subset_Icc_self hb) (Ico_subset_Icc_self ha))
    (fun i a ha b hb=>DX.cell_direction_oscillation i (Ico_subset_Icc_self hb) (Ico_subset_Icc_self ha))
    (H:=H\{d}) ar
    (fun r hr=>DY.halfopen_cover ⟨(hH hr.1).1,lt_of_le_of_ne (hH hr.1).2 (by simpa using hr.2)⟩)
    (fun r hr=>DX.halfopen_cover ⟨(hH hr.1).1,(lt_of_le_of_ne (hH hr.1).2 (by simpa using hr.2)).trans_le hde⟩)
    (fun r hr=>by simpa only [ar,dite_eq_left hr.1] using harr r hr.1)
    hr hrmax hφ hd hDlo hDhi hw hsmall
  rw [measure_sdiff_null (measure_singleton d)] at hb
  simpa only [Fintype.card_fin,ENNReal.ofReal_mul (by positivity:0≤(DY.count:ℝ)+DX.count),
    ENNReal.ofReal_add (by positivity:0≤(DY.count:ℝ)) (by positivity:0≤(DX.count:ℝ)),
    ENNReal.ofReal_natCast] using hb
structure OkBootstrap (V : ℝ → Vec) (T M A P L C₀ : ℝ) : Prop where
  toIB : IncBoot V T M A P L
  q_le : ∀ t ∈ Icc 0 T, q (V t) ≤ P
  part : ∀ (k : ℕ) (a b δ : ℝ), 0 ≤ a → a ≤ b → b ≤ T →
    (∀ t ∈ Icc a b, q (V t) ∈ Icc ((2 : ℝ) ^ k / 8) (8 * (2 : ℝ) ^ k)) →
    b - a ≤ ((2 : ℝ) ^ k / P) ^ 2 →
    P ^ (3 / 5 : ℝ) ≤ (2 : ℝ) ^ k → (2 : ℝ) ^ k ≤ P →
    ((2 : ℝ) ^ k) ^ (-3 / 5 : ℝ) ≤ δ → δ ≤ 1 →
    ∃ D : WeightedDirectionPartition V (fun _ => 0) a b ((2 : ℝ) ^ k) δ,
      (D.count : ℝ) ≤ C₀ * L ^ 6 / δ

lemma Admissible.exists_stable_direction_partition {d : Datum} (_hd : Admissible d)
    (_T₀ M A C₀ : ℝ) (hM : 0 < M) (hA : 0 < A) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
    ∀ (T : ℝ) (V K_f : ℝ → Vec),
      ContinuousOn V (Icc 0 T) →
      OkBootstrap V T M A P (Real.log (2 + P)) C₀ →
      ∀ (a b r m δ : ℝ),
        0 ≤ a → b ≤ T → r ∈ Icc a b → 0 < m → m ≤ q (V r) →
        b - a ≤ (128 * (P / m) * (M + Real.sqrt (A * Real.log (2 + P))))⁻¹ ^ 2 →
        b - a ≤ ((m / 2) / P) ^ 2 → P ^ (3 / 5 : ℝ) ≤ m / 2 → (m / 2) ^ (-3 / 5 : ℝ) ≤ δ → δ ≤ 1 →
        ∃ k : ℕ, ∃ D : WeightedDirectionPartition V K_f a b ((2 : ℝ) ^ k) δ,
          (D.count : ℝ) ≤ C * (Real.log (2 + P)) ^ 6 / δ ∧ 16 ≤ (2 : ℝ) ^ k ∧
          (∀ t ∈ Icc a b, m / 2 ≤ q (V t) ∧ V t ≠ 0) := by
  refine ⟨C₀, hC₀, ?_⟩
  filter_upwards [eventually_direction_absorption 0] with P hlarge
  intro T V K_f hVc hok a b r m δ ha hb hr hm hmq hlen hlen' hhigh hδ hδ1
  have hp : 0 < P := zero_lt_one.trans_le hlarge.1
  have hL : 0 ≤ Real.log (2 + P) := zero_le_one.trans hlarge.2.1
  have hJ : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
  have hstable := hok.toIB.velocity_stability_scale ha hb hr (hVc.mono hJ) hM hA.le hp hL hm
    (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num : (128 : ℝ) ≤ 128) hmq
    (by simpa only [div_one] using hlen)
  obtain ⟨k, hkq, hqk⟩ := exists_nat_pow_near (one_le_q (V r)) (by norm_num : (1 : ℝ) < 2)
  have href : q (V r) ≤ 2 * (2 : ℝ) ^ k := by rw [pow_succ] at hqk; nlinarith
  have hmk : m / 2 ≤ (2 : ℝ) ^ k := by linarith
  have hkP : (2 : ℝ) ^ k ≤ P := hkq.trans (hok.q_le r (hJ hr))
  have hkδ : ((2 : ℝ) ^ k) ^ (-3 / 5 : ℝ) ≤ δ :=
    (Real.rpow_le_rpow_of_nonpos (half_pos hm) hmk (by norm_num)).trans hδ
  have hband : ∀ t ∈ Icc a b, q (V t) ∈ Icc ((2 : ℝ) ^ k / 8) (8 * (2 : ℝ) ^ k) := by
    intro t ht
    have hh := (hstable t ht).2.2
    constructor <;> nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) k]
  have hm16 := (hlarge.2.2 ((2 : ℝ) ^ k) δ (hhigh.trans hmk) hkδ).2.1
  obtain ⟨D0, hD0⟩ := hok.part k a b δ ha (hr.1.trans hr.2) hb hband
    (hlen'.trans (by gcongr)) (hhigh.trans hmk) hkP hkδ hδ1
  refine ⟨k, ⟨D0.1, D0.2, D0.3, D0.4, D0.5, D0.6⟩, hD0, hm16, ?_⟩
  intro t ht
  exact ⟨by linarith [(hstable t ht).2.2.1], momentum_ne_zero_of_band hm16 (hband t ht).1⟩
lemma Admissible.direction_stable_closed_cell_bound {d₀ : Datum} (hd₀ : Admissible d₀)
    (T₀ M A C₀ : ℝ) (hM : 0 < M) (hA : 0 < A) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
    ∀ (s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      SmoothClassicalPrefix d₀ s T → 0 ≤ T → T ≤ T₀ →
    ∀ (zX : ReceiverCurve T) (B : ClosedConeBin) (a b c d e m δ φ : ℝ),
      OkBootstrap (fun t => (zX t).2) T M A P (Real.log (2 + P)) C₀ →
      0 ≤ c → c ≤ d → d ≤ e → e ≤ T → Icc a b ⊆ Icc c e →
      0 < m → m ≤ B.qmin → m ≤ B.wmin →
      e - c ≤ (128 * (P / m) * (M + Real.sqrt (A * Real.log (2 + P))))⁻¹ ^ 2 →
      e - c ≤ ((m / 2) / P) ^ 2 → P ^ (3 / 5 : ℝ) ≤ m / 2 → (m / 2) ^ (-3 / 5 : ℝ) ≤ δ → δ ≤ 1 →
      0 < B.rmin → 0 ≤ B.rmax → 0 < φ →
      B.dmax ≤ φ ^ 2 / 32 → φ ^ 2 / 2 ≤ B.Dmin → B.Dmax ≤ 8 * φ ^ 2 → 4 ≤ φ * B.wmin →
      2 * δ + 2 * ((m / 2)⁻¹) ^ 2 ≤ φ / 16 →
      (∀ z ∈ tsupport d₀.f₀, OkBootstrap (fun t => (F.flow z t).2) T M A P (Real.log (2 + P)) C₀) →
      ENNReal.ofReal (B.qmin / 2) * labelOccupation (fun z => s.f (0, z))
        (closedBinHits F.flow zX B (tsupport d₀.f₀) a b c d) ≤
      ENNReal.ofReal (C * B.rmax * (Real.log (2 + P)) ^ 6 / δ) * ENNReal.ofReal (datumEnergyNumber d₀) := by
  obtain ⟨C, hC, hpart⟩ := hd₀.exists_stable_direction_partition T₀ M A C₀ hM hA hC₀
  refine ⟨162 * C, by positivity, ?_⟩
  filter_upwards [hpart, eventually_direction_absorption 0] with P hpart hlarge
  intro s T F hs hT _hTT zX B a b c d e m δ φ hzX hc hcd hde he hJ hm hmq hmw hstable hlen hhigh hδ hδ1
    hr hrmax hφ hd hDlo hDhi hw hsmall HZ
  have hp : 0 < P := zero_lt_one.trans_le hlarge.1
  have hL : 0 ≤ Real.log (2 + P) := zero_le_one.trans hlarge.2.1
  have hCtime : Icc c d ⊆ Icc 0 T := Icc_subset_Icc hc (hde.trans he)
  have hdata : ∀ z, (closedBinHits F.flow zX B (tsupport d₀.f₀) a b c d z).Nonempty →
      volume (closedBinHits F.flow zX B (tsupport d₀.f₀) a b c d z) ≤
          ENNReal.ofReal (162 * C * B.rmax * (Real.log (2 + P)) ^ 6 / δ) ∧
        B.qmin / 2 ≤ q (F.flow z c).2 := by
    intro z hz
    obtain ⟨r, hzS, hrC, t, htJ, hbin⟩ := hz
    have hqm : m ≤ q (F.flow z r).2 := hmq.trans hbin.2.2.1.1
    have hwm : m ≤ q (zX t).2 := hmw.trans hbin.2.2.2.1.1
    obtain ⟨kY, DY, hDY, _hkY, hqY⟩ := hpart T (fun t => (F.flow z t).2)
      (fun t => s.E (t, (F.flow z t).1) + cross (velocity (F.flow z t).2) (s.B (t, (F.flow z t).1)))
      (F.continuousOn_time z).snd (HZ z hzS) c d r m δ hc (hde.trans he) hrC hm hqm
      ((by linarith : d - c ≤ e - c).trans hstable) ((by linarith : d - c ≤ e - c).trans hlen)
      hhigh hδ hδ1
    obtain ⟨kX, DX, hDX, _hkX, hqX⟩ := hpart T (fun t => (zX t).2)
      (fun t => s.E (t, (zX t).1) + cross (velocity (zX t).2) (s.B (t, (zX t).1)))
      zX.cont.snd hzX c e t m δ hc he (hJ htJ) hm hwm hstable hlen hhigh hδ hδ1
    constructor
    · have hbound := F.direction_partition_closed_duration zX z B DY DX hc (hde.trans he) he hde
        (fun r hr => (hqY r hr).2) (fun r hr => (hqX r hr).2)
        (fun r hr => inv_q_sq_le_of_lower (half_pos hm) (hqY r hr).1)
        (fun r hr => inv_q_sq_le_of_lower (half_pos hm) (hqX r hr).1)
        (H := closedBinHits F.flow zX B (tsupport d₀.f₀) a b c d z)
        (fun _ hh => hh.2.1) (fun r hh => by obtain ⟨_, _, t, _, ht⟩ := hh; exact ⟨t, ht⟩)
        hr hrmax hφ hd hDlo hDhi hw hsmall
      refine hbound.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ (C * (Real.log (2 + P)) ^ 6 / δ + C * (Real.log (2 + P)) ^ 6 / δ) * (81 * B.rmax) :=
          mul_le_mul_of_nonneg_right (add_le_add hDY hDX) (by positivity)
        _ = _ := by ring
    · have hh := (HZ z hzS).toIB.velocity_stability_scale hc (hde.trans he) hrC
        ((F.continuousOn_time z).snd.mono hCtime) hM hA.le hp hL hm
        (by norm_num : (0 : ℝ) < 1) le_rfl (by norm_num : (128 : ℝ) ≤ 128) hqm
        (by simpa only [div_one] using ((by linarith : d - c ≤ e - c).trans hstable)) c (left_mem_Icc.mpr hcd)
      linarith [hh.2.2.1, hbin.2.2.1.1]
  rw [← hs.initial_energy_eq]
  apply F.label_occupation_cell_bound hs.energyPrefix (hCtime (left_mem_Icc.mpr hcd))
  · intro z
    by_cases hz : (closedBinHits F.flow zX B (tsupport d₀.f₀) a b c d z).Nonempty
    · exact (hdata z hz).1
    · simp only [not_nonempty_iff_eq_empty.mp hz, measure_empty]
      exact bot_le
  · exact fun z hz => (hdata z hz).2
lemma Admissible.direction_closed_bin_grid {d₀ : Datum} (hd₀ : Admissible d₀)
    (T₀ M A C₀ : ℝ) (hM : 0 < M) (hA : 0 < A) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
    ∀ (s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      SmoothClassicalPrefix d₀ s T → 0 ≤ T → T ≤ T₀ →
    ∀ (zX : ReceiverCurve T) (B : ClosedConeBin) (a b m δ φ len : ℝ),
      OkBootstrap (fun t => (zX t).2) T M A P (Real.log (2 + P)) C₀ →
      0 ≤ a → b ≤ T → a ≤ b → 0 < len →
      0 < m → m ≤ B.qmin → m ≤ B.wmin →
      2 * len ≤ (128 * (P / m) * (M + Real.sqrt (A * Real.log (2 + P))))⁻¹ ^ 2 →
      2 * len ≤ ((m / 2) / P) ^ 2 → P ^ (3 / 5 : ℝ) ≤ m / 2 → (m / 2) ^ (-3 / 5 : ℝ) ≤ δ → δ ≤ 1 →
      0 < B.rmin → 0 ≤ B.rmax → B.rmax ≤ len → 0 < φ →
      B.dmax ≤ φ ^ 2 / 32 → φ ^ 2 / 2 ≤ B.Dmin → B.Dmax ≤ 8 * φ ^ 2 → 4 ≤ φ * B.wmin →
      2 * δ + 2 * ((m / 2)⁻¹) ^ 2 ≤ φ / 16 →
      (∀ z ∈ tsupport d₀.f₀, OkBootstrap (fun t => (F.flow z t).2) T M A P (Real.log (2 + P)) C₀) →
      ENNReal.ofReal (B.qmin / 2) * labelOccupation (fun z => s.f (0, z))
        (closedBinHits F.flow zX B (tsupport d₀.f₀) a b 0 T) ≤
      ENNReal.ofReal (C * B.rmax * (Real.log (2 + P)) ^ 6 / δ) *
        ENNReal.ofReal ((2 + (b - a + B.rmax) / len) * datumEnergyNumber d₀) := by
  obtain ⟨C, hC, hcell⟩ := hd₀.direction_stable_closed_cell_bound T₀ M A C₀ hM hA hC₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hcell] with P hcell
  intro s T F hs hT hTT zX B a b m δ φ len hzX ha hb hab hlen hm hmq hmw hstable hlen' hhigh hδ hδ1
    hr hrmax hrad hφ hd hDlo hDhi hw hsmall HZ
  classical
  let l := sourceCellLo len
  let u := sourceCellHi T len
  let e := fun i => min T (u i + B.rmax)
  let N := sSC T len a b B.rmax
  let D := C * B.rmax * (Real.log (2 + P)) ^ 6 / δ
  let O := fun i => labelOccupation (fun z => s.f (0, z))
    (closedBinHits F.flow zX B (tsupport d₀.f₀) a b (l i) (u i))
  have hgrid (i : ℕ) (hi : i ∈ N) :
      0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ T ∧ u i - l i ≤ len :=
    selectedSourceCells_subset_prefix hT hlen hi
  have hJC (i : ℕ) : Icc (max a (l i)) (min b (u i + B.rmax)) ⊆ Icc (l i) (e i) := by
    intro t ht
    exact ⟨(le_max_right _ _).trans ht.1,
      le_min ((ht.2.trans (min_le_left _ _)).trans hb) (ht.2.trans (min_le_right _ _))⟩
  have hue (i : ℕ) (hi : i ∈ N) : u i ≤ e i :=
    le_min (hgrid i hi).2.2.1 (by linarith)
  have hST (i : ℕ) (hi : i ∈ N) : e i - l i ≤ 2 * len := by
    have hg := (hgrid i hi).2.2.2
    have hw' : e i ≤ u i + B.rmax := min_le_right _ _
    linarith
  have hsum : labelOccupation (fun z => s.f (0, z))
      (closedBinHits F.flow zX B (tsupport d₀.f₀) a b 0 T) ≤ ∑ i ∈ N, O i := by
    rw [closedBinHits_clip_source]
    apply F.closedBinHits_occupation_le_sum hs.energyPrefix hT zX B hd₀.2.1 N l u (Icc_subset_Icc ha hb)
    · intro i hi
      exact Icc_subset_Icc (hgrid i hi).1 (hgrid i hi).2.2.1
    · exact selectedSourceCells_cover hlen
  have hpay (i : ℕ) (hi : i ∈ N) : ENNReal.ofReal (B.qmin / 2) * O i ≤
      ENNReal.ofReal D * ENNReal.ofReal (datumEnergyNumber d₀) := by
    dsimp only [O]
    rw [closedBinHits_clip_receiver]
    exact hcell s T F hs hT hTT zX B (max a (l i)) (min b (u i + B.rmax)) (l i) (u i) (e i)
      m δ φ hzX (hgrid i hi).1 (hgrid i hi).2.1 (hue i hi) (min_le_left _ _) (hJC i)
      hm hmq hmw ((hST i hi).trans hstable) ((hST i hi).trans hlen') hhigh hδ hδ1
      hr hrmax hφ hd hDlo hDhi hw hsmall HZ
  have hcount : (N.card : ℝ≥0∞) ≤ ENNReal.ofReal (2 + (b - a + B.rmax) / len) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (selectedSourceCells_card hlen hab hrmax)
  calc
    _ ≤ ENNReal.ofReal (B.qmin / 2) * (∑ i ∈ N, O i) := mul_le_mul' le_rfl hsum
    _ = ∑ i ∈ N, ENNReal.ofReal (B.qmin / 2) * O i := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ N, ENNReal.ofReal D * ENNReal.ofReal (datumEnergyNumber d₀) := Finset.sum_le_sum hpay
    _ = (N.card : ℝ≥0∞) * (ENNReal.ofReal D * ENNReal.ofReal (datumEnergyNumber d₀)) := by simp
    _ ≤ ENNReal.ofReal (2 + (b - a + B.rmax) / len) * (ENNReal.ofReal D * ENNReal.ofReal (datumEnergyNumber d₀)) :=
      mul_le_mul' hcount le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + (b - a + B.rmax) / len)]
      dsimp only [D]
      ac_rfl
lemma Admissible.direction_closedEulerian_grid {d₀ : Datum} (hd₀ : Admissible d₀)
    (T₀ M A C₀ : ℝ) (hM : 0 < M) (hA : 0 < A) (hC₀ : 0 < C₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
    ∀ (s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      SmoothClassicalPrefix d₀ s T → 0 ≤ T → T ≤ T₀ →
    ∀ (zX : ReceiverCurve T) (B : ClosedConeBin) (a b m δ φ len : ℝ),
      OkBootstrap (fun t => (zX t).2) T M A P (Real.log (2 + P)) C₀ →
      0 ≤ a → b ≤ T → a ≤ b → 0 < len →
      0 < m → m ≤ B.qmin → m ≤ B.wmin →
      2 * len ≤ (128 * (P / m) * (M + Real.sqrt (A * Real.log (2 + P))))⁻¹ ^ 2 →
      2 * len ≤ ((m / 2) / P) ^ 2 → P ^ (3 / 5 : ℝ) ≤ m / 2 → (m / 2) ^ (-3 / 5 : ℝ) ≤ δ → δ ≤ 1 →
      0 < B.rmin → 0 ≤ B.rmax → B.rmax ≤ len → 0 < φ →
      B.dmax ≤ φ ^ 2 / 32 → φ ^ 2 / 2 ≤ B.Dmin → B.Dmax ≤ 8 * φ ^ 2 → 4 ≤ φ * B.wmin →
      2 * δ + 2 * ((m / 2)⁻¹) ^ 2 ≤ φ / 16 →
      (∀ z ∈ tsupport d₀.f₀, OkBootstrap (fun t => (F.flow z t).2) T M A P (Real.log (2 + P)) C₀) →
      coneOccupation F.flow zX T s.f
        (cBE F.flow zX T B (tsupport d₀.f₀) a b (max 0 (a - B.rmax)) (min T (b - B.rmin))) ≤
      ENNReal.ofReal (2 * C * B.rmax / B.qmin * (Real.log (2 + P)) ^ 6 / δ * (2 + (b - a + B.rmax) / len)) *
        ENNReal.ofReal (datumEnergyNumber d₀) := by
  obtain ⟨C, hC, hgrid⟩ := hd₀.direction_closed_bin_grid T₀ M A C₀ hM hA hC₀
  refine ⟨C, hC, ?_⟩
  filter_upwards [hgrid] with P hgrid
  intro s T F hs hT hTT zX B a b m δ φ len hzX ha hb hab hlen hm hmq hmw hstable hlen' hhigh hδ hδ1
    hr hrmax hrad hφ hd hDlo hDhi hw hsmall HZ
  have hq0 : 0 < B.qmin := hm.trans_le hmq
  have hδ0 : 0 < δ := (Real.rpow_pos_of_pos (half_pos hm) (-3 / 5)).trans_le hδ
  have ho := hgrid s T F hs hT hTT zX B a b m δ φ len hzX ha hb hab hlen hm hmq hmw hstable hlen'
    hhigh hδ hδ1 hr hrmax hrad hφ hd hDlo hDhi hw hsmall HZ
  have hbnd := mul_le_mul' (le_refl ((ENNReal.ofReal (B.qmin / 2))⁻¹)) ho
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (half_pos hq0)).ne'
    ENNReal.ofReal_ne_top, one_mul] at hbnd
  have he := F.closedBinEulerian_occupation_le (c := max 0 (a - B.rmax)) (d := min T (b - B.rmin))
    hs.energyPrefix hT zX B hd₀.2.1 (Icc_subset_Icc ha hb)
    (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
  refine he.trans ((show labelOccupation (fun z => s.f (0, z))
      (closedBinHits F.flow zX B (tsupport d₀.f₀) a b (max 0 (a - B.rmax)) (min T (b - B.rmin))) ≤
      labelOccupation (fun z => s.f (0, z)) (closedBinHits F.flow zX B (tsupport d₀.f₀) a b 0 T) from ?_).trans ?_)
  · unfold labelOccupation
    apply lintegral_mono
    intro z
    apply mul_le_mul' le_rfl
    apply measure_mono
    rintro u ⟨hz, hu, t, ht, hbin⟩
    exact ⟨hz, ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩, t, ht, hbin⟩
  · apply hbnd.trans_eq
    rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + (b - a + B.rmax) / len)]
    rw [← ENNReal.ofReal_inv_of_pos (half_pos hq0)]
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
lemma eventually_log_power_le_positive_rpow (k:ℕ) (ε D:ℝ) (hε : 0<ε):∀ᶠ P:ℝ in atTop,D*(Real.log (2+P))^k≤ P^ε:=by
  have ho:=(isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).const_mul_left (D*2^k)
  filter_upwards [ho.bound (by norm_num:(0:ℝ)<1),eventually_ge_atTop (2:ℝ)] with P hp hP
  have hp0:0<P:=by linarith
  have hlog:0≤ Real.log P:=Real.log_nonneg (by linarith)
  have hlog2nonneg:0≤ Real.log (2+P):=Real.log_nonneg (by linarith)
  have hlog2:Real.log (2+P)≤2*Real.log P:=by
    calc
      _≤ Real.log (P^2):=Real.log_le_log (by positivity) (by nlinarith)
      _=_:=by rw [Real.log_pow]; norm_num
  have hbo : |D*2^k| * (Real.log P)^k≤ P^ε:=by
    simpa only [Real.norm_eq_abs,Real.rpow_natCast,abs_mul,abs_of_nonneg (pow_nonneg hlog _),
      one_mul,abs_of_pos (Real.rpow_pos_of_pos hp0 _)] using hp
  calc
    D*(Real.log (2+P))^k≤|D| *(Real.log (2+P))^k :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _≤|D| *(2*Real.log P)^k:=by
      have h:0≤ Real.log (2+P):=Real.log_nonneg (by linarith)
      gcongr
    _=|D*2^k| *(Real.log P)^k:=by
      rw [mul_pow,abs_mul,abs_of_nonneg (by positivity:(0:ℝ)≤2^k)]; ring
    _≤_:=hbo
lemma eventually_direction_window:∀ᶠ P:ℝ in atTop,1≤ P ∧ 1≤ Real.log (2+P) ∧
      ∀ m φ : ℝ,P^(7/10:ℝ)≤ m → m^(-49/100:ℝ)≤φ → φ≤ m^(-4/25:ℝ) →
        0 < m ∧ 0<φ ∧ φ≤1 ∧ P^(3/5:ℝ)≤(m/128)/2 ∧
        ((m/128)/2)^(-3/5:ℝ)≤φ/128 ∧
        512≤ m*φ ∧ 2*(φ/128)+2*(((m/128)/2)⁻¹)^2≤φ/16 ∧
        φ≤ P^(-14/125:ℝ):=by
  have hc:∀ᶠ P:ℝ in atTop,256≤ P^(1/10:ℝ) :=
    (tendsto_rpow_atTop (by norm_num:(0:ℝ)<1/10)).eventually_ge_atTop 256
  have hd:∀ᶠ P:ℝ in atTop,128*(256:ℝ)^(3/5:ℝ)≤ P^(77/1000:ℝ) :=
    (tendsto_rpow_atTop (by norm_num:(0:ℝ)<77/1000)).eventually_ge_atTop _
  have hg:∀ᶠ P:ℝ in atTop,512≤ P^(357/1000:ℝ) :=
    (tendsto_rpow_atTop (by norm_num:(0:ℝ)<357/1000)).eventually_ge_atTop _
  have he:∀ᶠ P:ℝ in atTop,4194304≤ P^(1057/1000:ℝ) :=
    (tendsto_rpow_atTop (by norm_num:(0:ℝ)<1057/1000)).eventually_ge_atTop _
  filter_upwards [hc,hd,hg,he,eventually_direction_absorption 0] with P hc hd hg he hlarge
  refine ⟨hlarge.1,hlarge.2.1,?_⟩
  intro m φ hPm hlo hhi
  have hP:=hlarge.1
  have hP0:0<P:=zero_lt_one.trans_le hP
  have hm1:1≤ m:=(Real.one_le_rpow hP (by norm_num:(0:ℝ)≤7/10)).trans hPm
  have hm:0 < m:=zero_lt_one.trans_le hm1
  have hφ : 0<φ:=(Real.rpow_pos_of_pos hm _).trans_le hlo
  have hφ1 : φ≤1:=hhi.trans (Real.rpow_le_one_of_one_le_of_nonpos hm1 (by norm_num))
  have hexp (α : ℝ) (hα : 0≤α):P^((7/10)*α)≤ m^α:=by
    rw [Real.rpow_mul hP0.le]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hP0.le _) hPm hα
  have hhigh:P^(3/5:ℝ)≤(m/128)/2:=by
    have hh:=mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hP0.le (3/5))
    rw [←Real.rpow_add hP0] at hh
    norm_num at hh
    linarith
  have hstep:((m/128)/2)^(-3/5:ℝ)≤φ/128:=by
    have hh:128*(256:ℝ)^(3/5:ℝ)≤ m^(11/100:ℝ) :=
      hd.trans (by have hh:=hexp (11/100) (by norm_num); norm_num at hh; exact hh)
    have hh':=mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hm.le (-3/5))
    rw [←Real.rpow_add hm] at hh'
    norm_num at hh'
    have heq:((m/128)/2)^(-3/5:ℝ)=m^(-3/5:ℝ)*(256:ℝ)^(3/5:ℝ):=by
      rw [show m/128/2=m/256 by ring,Real.div_rpow hm.le (by norm_num)]
      have hh:(256:ℝ)^(-3/5:ℝ)=((256:ℝ)^(3/5:ℝ))⁻¹:=by
        rw [show (-3/5:ℝ)=-(3/5) by ring,Real.rpow_neg (by norm_num:(0:ℝ)≤256)]
      rw [hh,div_inv_eq_mul]
    rw [heq]
    nlinarith
  have hgeom:512≤ m*φ:=by
    have hh:512≤ m^(51/100:ℝ):=hg.trans (by have hh:=hexp (51/100) (by norm_num); norm_num at hh; exact hh)
    have heq:m^(51/100:ℝ)=m*m^(-49/100:ℝ):=by
      calc
        _=m^((1:ℝ)+(-49/100)):=by norm_num
        _=m^(1:ℝ)*m^(-49/100:ℝ):=Real.rpow_add hm _ _
        _=_:=by rw [Real.rpow_one]
    rw [heq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hlo hm.le)
  have hdef:(((m/128)/2)⁻¹)^2≤φ/64:=by
    have hh:4194304≤ m^(151/100:ℝ):=he.trans (by have hh:=hexp (151/100) (by norm_num); norm_num at hh; exact hh)
    have hh':=mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hm.le (-2))
    rw [←Real.rpow_add hm] at hh'
    norm_num at hh'
    have heq:(((m/128)/2)⁻¹)^2=65536*(m^2)⁻¹:=by field_simp; ring
    rw [heq]
    linarith
  have hupper : φ≤ P^(-14/125:ℝ):=by
    apply hhi.trans
    calc
      m^(-4/25:ℝ)≤(P^(7/10:ℝ))^(-4/25:ℝ) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hP0 _) hPm (by norm_num)
      _=_:=by rw [←Real.rpow_mul hP0.le]; norm_num
  exact ⟨hm,hφ,hφ1,hhigh,hstep,hgeom,by linarith,hupper⟩
lemma eventually_direction_window_absorption (D:ℝ):∀ᶠ P:ℝ in atTop,∀ φ : ℝ,0<φ → φ≤ P^(-14/125:ℝ) →
      D*(Real.log (2+P))^7≤φ^(-4/25:ℝ):=by
  filter_upwards [eventually_log_power_le_positive_rpow 7 (56/3125) D (by norm_num),
    eventually_gt_atTop (0:ℝ)] with P hlog hP
  intro φ hφ hφP
  calc
    _≤ P^(56/3125:ℝ):=hlog
    _=(P^(-14/125:ℝ))^(-4/25:ℝ):=by rw [←Real.rpow_mul hP.le]; norm_num
    _≤φ^(-4/25:ℝ):=Real.rpow_le_rpow_of_nonpos hφ hφP (by norm_num)
def directionGridRate (M A L:ℝ):ℝ :=
  131072+536870912*(M+Real.sqrt (A*L))^2
def directionGridConstant (M A:ℝ):ℝ :=
  131072+1073741824*(M^2+A)
lemma directionGridRate_lower (M A L:ℝ):131072≤ directionGridRate M A L:=by
  unfold directionGridRate
  exact le_add_of_nonneg_right (by positivity)
lemma directionGridConstant_pos {M A:ℝ} (hA:0≤ A):0<directionGridConstant M A:=by
  unfold directionGridConstant
  positivity
lemma directionGridRate_log_bound {M A L:ℝ} (hA:0≤ A) (hL:1≤ L):directionGridRate M A L≤ directionGridConstant M A*L:=by
  have hAL:0≤ A*L:=mul_nonneg hA (zero_le_one.trans hL)
  have hs:=Real.sq_sqrt hAL
  have hc:=sq_nonneg (M-Real.sqrt (A*L))
  have hML:=mul_le_mul_of_nonneg_left hL (sq_nonneg M)
  unfold directionGridRate directionGridConstant
  nlinarith
lemma directionGridLength_scales {P M A L m:ℝ} (hP:0<P) (hM:0<M) (hm:0 < m):let len:=(m/P)^2/directionGridRate M A L
    0<len ∧
    2*len≤(128*(P/(m/128))*(M+Real.sqrt (A*L)))⁻¹^2 ∧
    2*len≤((m/128)/2/P)^2:=by
  dsimp only
  let Q:=directionGridRate M A L
  let S:=M+Real.sqrt (A*L)
  have hQlower:131072≤ Q:=directionGridRate_lower M A L
  have hQ:0<Q:=by linarith
  have hS:0<S:=add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)
  have hI:0<(m/P)^2:=sq_pos_of_pos (div_pos hm hP)
  have heq:(128*(P/(m/128))*(M+Real.sqrt (A*L)))⁻¹^2=
      (m/P)^2/(268435456*S^2):=by
    dsimp only [S]
    field_simp
    ring
  refine ⟨div_pos hI hQ,?_,?_⟩
  · rw [heq]
    change 2*((m/P)^2/Q)≤_
    rw [←mul_div_assoc]
    apply (div_le_div_iff₀ hQ (by positivity:0<268435456*S^2)).mpr
    have hh:2*(268435456*S^2)≤ Q:=by dsimp [Q,directionGridRate,S]; nlinarith
    nlinarith
  · change 2*((m/P)^2/Q)≤_
    have heq' : ((m/128)/2/P)^2=(m/P)^2/65536:=by ring
    rw [heq',←mul_div_assoc]
    apply (div_le_div_iff₀ hQ (by norm_num:(0:ℝ)<65536)).mpr
    nlinarith
lemma direction_grid_count_scalar {I r I₀ Q:ℝ} (hI₀ : 0<I₀) (hQ:1≤ Q):2+(I+r)/(I₀/Q)≤4*Q*max 1 (max (I/I₀) (r/I₀)):=by
  let R:=max 1 (max (I/I₀) (r/I₀))
  have hR:1≤ R:=le_max_left _ _
  have hIQ:I≤ I₀*R:=by
    have hh:I/I₀≤ R:=(le_max_left _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ hI₀).mp hh |>.trans_eq (mul_comm _ _)
  have hrQ:r≤ I₀*R:=by
    have hh:r/I₀≤ R:=(le_max_right _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ hI₀).mp hh |>.trans_eq (mul_comm _ _)
  have hQ0:0<Q:=zero_lt_one.trans_le hQ
  have hdiv:(I+r)/(I₀/Q)≤2*Q*R:=by
    apply (div_le_iff₀ (div_pos hI₀ hQ0)).mpr
    have he:2*Q*R*(I₀/Q)=2*I₀*R:=by field_simp
    rw [he]
    linarith
  have hQR:R≤ Q*R:=le_mul_of_one_le_left (zero_le_one.trans hR) hQ
  change _≤4*Q*R
  linarith
lemma direction_short_occupation_scalar {C Cq L Q I₀ I r q φ : ℝ}
    (hC:0≤ C) (_:0≤ Cq) (hL:1≤ L) (hQ:1≤ Q) (hQL:Q≤ Cq*L)
    (hI₀ : 0<I₀) (hr:0≤ r) (hq:0<q) (hφ : 0<φ)
    (habs:1024*C*Cq*L^7≤φ^(-4/25:ℝ)):2*C*r/q*L^6/(φ/128)*(2+(I+r)/(I₀/Q))≤
      r/q*φ^(-29/25:ℝ)*max 1 (max (I/I₀) (r/I₀)):=by
  let R:=max 1 (max (I/I₀) (r/I₀))
  have hR:0≤ R:=zero_le_one.trans (le_max_left _ _)
  have hL0:=zero_le_one.trans hL
  have hcount:=direction_grid_count_scalar (I:=I) (r:=r) hI₀ hQ
  have hpowers : φ^(-4/25:ℝ)/φ=φ^(-29/25:ℝ):=by
    calc
      _=φ^(-4/25:ℝ)/φ^(1:ℝ):=by rw [Real.rpow_one]
      _=φ^((-4/25)-1:ℝ):=(Real.rpow_sub hφ _ _).symm
      _=_:=by norm_num
  calc
    _≤2*C*r/q*L^6/(φ/128)*(4*Q*R):=mul_le_mul_of_nonneg_left hcount (by positivity)
    _≤2*C*r/q*L^6/(φ/128)*(4*(Cq*L)*R):=by gcongr
    _=(1024*C*Cq*L^7)*(r/q/φ*R):=by ring
    _≤φ^(-4/25:ℝ)*(r/q/φ*R):=mul_le_mul_of_nonneg_right habs (by positivity)
    _=r/q*(φ^(-4/25:ℝ)/φ)*R:=by ring
    _=_:=by rw [hpowers]
lemma direction_long_occupation_scalar {I₀ Q I r q φ : ℝ}
    (hI₀ : 0<I₀) (hQ:1≤ Q) (hr:I₀/Q≤ r) (hq:0<q)
    (habs:Q≤φ^(-29/25:ℝ)):(I+r)/q≤2*r/q*φ^(-29/25:ℝ)*max 1 (max (I/I₀) (r/I₀)):=by
  let R:=max 1 (max (I/I₀) (r/I₀))
  have hR:1≤ R:=le_max_left _ _
  have hQ0:=zero_lt_one.trans_le hQ
  have hr0:0<r:=(div_pos hI₀ hQ0).trans_le hr
  have hI₀r:I₀≤ r*Q:=(div_le_iff₀ hQ0).mp hr
  have hIR:I≤ I₀*R:=by
    have hh:I/I₀≤ R:=(le_max_left _ _).trans (le_max_right _ _)
    exact (div_le_iff₀ hI₀).mp hh |>.trans_eq (mul_comm _ _)
  have hIr:I≤ r*Q*R:=hIR.trans (mul_le_mul_of_nonneg_right hI₀r (zero_le_one.trans hR))
  have hrR:r≤ r*Q*R:=by
    exact (le_mul_of_one_le_right hr0.le hQ).trans (le_mul_of_one_le_right (by positivity) hR)
  calc
    (I+r)/q≤(2*r*Q*R)/q:=div_le_div_of_nonneg_right (by linarith) hq.le
    _≤(2*r*φ^(-29/25:ℝ)*R)/q:=by gcongr
    _=_:=by ring
lemma Admissible.direction_closedEulerian_improved {d₀ : Datum} (hd₀ : Admissible d₀)
    (T₀ M A C₀ : ℝ) (hM : 0 < M) (hA : 0 < A) (hC₀ : 0 < C₀) :
    ∀ᶠ P : ℝ in atTop,
    ∀ (s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      SmoothClassicalPrefix d₀ s T → 0 ≤ T → T ≤ T₀ →
    ∀ (zX : ReceiverCurve T) (B : ClosedConeBin) (a b m φ I : ℝ),
      OkBootstrap (fun t => (zX t).2) T M A P (Real.log (2 + P)) C₀ →
      0 ≤ a → b ≤ T → a ≤ b → b - a ≤ I →
      m / 128 ≤ B.qmin → m / 128 ≤ B.wmin →
      P ^ (7 / 10 : ℝ) ≤ m → m ^ (-49 / 100 : ℝ) ≤ φ → φ ≤ m ^ (-4 / 25 : ℝ) →
      0 < B.rmin → 0 ≤ B.rmax →
      B.dmax ≤ φ ^ 2 / 32 → φ ^ 2 / 2 ≤ B.Dmin → B.Dmax ≤ 8 * φ ^ 2 →
      (∀ z ∈ tsupport d₀.f₀, OkBootstrap (fun t => (F.flow z t).2) T M A P (Real.log (2 + P)) C₀) →
      coneOccupation F.flow zX T s.f
        (cBE F.flow zX T B (tsupport d₀.f₀) a b (max 0 (a - B.rmax)) (min T (b - B.rmin))) ≤
      ENNReal.ofReal (2 * B.rmax / B.qmin * φ ^ (-29 / 25 : ℝ) *
        max 1 (max (I / (m / P) ^ 2) (B.rmax / (m / P) ^ 2))) * ENNReal.ofReal (datumEnergyNumber d₀) := by
  obtain ⟨C, hC, hgrid⟩ := hd₀.direction_closedEulerian_grid T₀ M A C₀ hM hA hC₀
  let Cq := directionGridConstant M A
  have hCq : 0 < Cq := directionGridConstant_pos hA.le
  let D := Cq + 1024 * C * Cq
  filter_upwards [hgrid, eventually_direction_window, eventually_direction_window_absorption D]
    with P hgrid hwindow habs
  intro s T F hs hT hTT zX B a b m φ I hzX ha hb hab hJI hmq hmw hhigh hlo hhi hr hrmax hd hDlo hDhi HZ
  have hP : 0 < P := zero_lt_one.trans_le hwindow.1
  have hL := hwindow.2.1
  obtain ⟨hm, hφ, hφ1, hhigh', hstep, hgeom, hsmall, hφP⟩ := hwindow.2.2 m φ hhigh hlo hhi
  have hq : 0 < B.qmin := (by positivity : 0 < m / 128).trans_le hmq
  have hw : 4 ≤ φ * B.wmin := by
    have hh := mul_le_mul_of_nonneg_left hmw hφ.le
    nlinarith
  let L := Real.log (2 + P)
  let Q := directionGridRate M A L
  let I₀ := (m / P) ^ 2
  let len := I₀ / Q
  have hI₀ : 0 < I₀ := sq_pos_of_pos (div_pos hm hP)
  have hQlower : 131072 ≤ Q := directionGridRate_lower M A L
  have hQ : 1 ≤ Q := by linarith
  have hQL : Q ≤ Cq * L := directionGridRate_log_bound hA.le hL
  have hscales := directionGridLength_scales (A := A) (L := L) hP hM hm
  have hlen : 0 < len := hscales.1
  have h7 : L ≤ L ^ 7 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (show 1 ≤ 7 by norm_num))
  have hAbs : D * L ^ 7 ≤ φ ^ (-4 / 25 : ℝ) := habs φ hφ hφP
  have hAbsShort : 1024 * C * Cq * L ^ 7 ≤ φ ^ (-4 / 25 : ℝ) := by
    apply le_trans _ hAbs
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    dsimp [D]; linarith
  have hpowers : φ ^ (-4 / 25 : ℝ) / φ = φ ^ (-29 / 25 : ℝ) := by
    calc
      _ = φ ^ (-4 / 25 : ℝ) / φ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = φ ^ ((-4 / 25) - 1 : ℝ) := (Real.rpow_sub hφ _ _).symm
      _ = _ := by norm_num
  have hQabs : Q ≤ φ ^ (-29 / 25 : ℝ) := by
    calc
      Q ≤ Cq * L := hQL
      _ ≤ Cq * L ^ 7 := mul_le_mul_of_nonneg_left h7 hCq.le
      _ ≤ D * L ^ 7 := by apply mul_le_mul_of_nonneg_right _ (by positivity); dsimp [D]; nlinarith
      _ ≤ φ ^ (-4 / 25 : ℝ) := hAbs
      _ ≤ φ ^ (-4 / 25 : ℝ) / φ := by
        apply (le_div_iff₀ hφ).mpr
        exact mul_le_of_le_one_right (Real.rpow_nonneg hφ.le _) hφ1
      _ = _ := hpowers
  by_cases hrad : B.rmax ≤ len
  · have ho := hgrid s T F hs hT hTT zX B a b (m / 128) (φ / 128) φ len
      hzX ha hb hab hlen (by positivity) hmq hmw hscales.2.1 hscales.2.2 hhigh' hstep
      (by linarith) hr hrmax hrad hφ hd hDlo hDhi hw hsmall HZ
    have hscalar := direction_short_occupation_scalar hC.le hCq.le hL hQ hQL hI₀ hrmax hq hφ hAbsShort (I := I)
    apply ho.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ 2 * C * B.rmax / B.qmin * L ^ 6 / (φ / 128) * (2 + (I + B.rmax) / len) := by
        have hL0 : 0 ≤ L := zero_le_one.trans hL; gcongr
      _ ≤ B.rmax / B.qmin * φ ^ (-29 / 25 : ℝ) * max 1 (max (I / I₀) (B.rmax / I₀)) := hscalar
      _ ≤ _ := by
        have hn : 0 ≤ B.rmax / B.qmin * φ ^ (-29 / 25 : ℝ) * max 1 (max (I / I₀) (B.rmax / I₀)) := by positivity
        calc
          _ ≤ 2 * (B.rmax / B.qmin * φ ^ (-29 / 25 : ℝ) * max 1 (max (I / I₀) (B.rmax / I₀))) :=
            le_mul_of_one_le_left hn (by norm_num)
          _ = _ := by dsimp only [I₀]; ring
  · have ho := F.closedEulerian_crude_budget hs.energyPrefix hT zX B hd₀.2.1 (Icc_subset_Icc ha hb) hJI hr.le hq
    rw [hs.initial_energy_eq] at ho
    apply ho.trans
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_div_of_pos hq]
    exact ENNReal.ofReal_le_ofReal (direction_long_occupation_scalar hI₀ hQ (le_of_not_ge hrad) hq hQabs)
lemma Admissible.representative_pure_occupation {d₀ : Datum} (hd₀ : Admissible d₀)
    (T₀ M A C₀ : ℝ) (hM : 0 < M) (hA : 0 < A) (hC₀ : 0 < C₀) : ∀ᶠ P : ℝ in atTop,
    ∀ (s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      SmoothClassicalPrefix d₀ s T → 0 ≤ T → T ≤ T₀ →
    ∀ (zX : ReceiverCurve T) (k : Fin 4 → ℕ) (a b I w : ℝ),
      OkBootstrap (fun t => (zX t).2) T M A P (Real.log (2 + P)) C₀ →
      0 ≤ a → b ≤ T → a ≤ b → 0 < I → b - a ≤ I → 0 < w →
      cRep (k 1) ≤ cRep (k 2) / 16 →
      (∀ z ∈ tsupport d₀.f₀, OkBootstrap (fun t => (F.flow z t).2) T M A P (Real.log (2 + P)) C₀) →
      let B := rCB T w k
      coneOccupation F.flow zX T s.f
        (cBE F.flow zX T B (tsupport d₀.f₀) a b (max 0 (a - B.rmax)) (min T (b - B.rmin))) ≤
      ENNReal.ofReal ((1000000000 * (max 1 T₀) ^ 2) * pureOccupationEnvelope P 512 16384 M A
        (sRep (k 0)) w (cRep (k 2)) (cRep (k 3)) I) *
        ENNReal.ofReal (datumEnergyNumber d₀) := by
  filter_upwards [hd₀.direction_closedEulerian_improved T₀ M A C₀ hM hA hC₀, eventually_direction_window]
    with P himproved hwindow
  intro s T F hs hT hTT zX k a b I w hzX ha hb hab hI hJI hw hsmall HZ
  dsimp only
  let p := sRep (k 0)
  let φ := cRep (k 2)
  let h := cRep (k 3)
  let H := max 1 T
  let H₀ := max 1 T₀
  let B := rCB T w k
  let E := ENNReal.ofReal (datumEnergyNumber d₀)
  let O := coneOccupation F.flow zX T s.f
    (cBE F.flow zX T B (tsupport d₀.f₀) a b (max 0 (a - B.rmax)) (min T (b - B.rmin)))
  have hp : 0 < p := by dsimp [p, sRep]; positivity
  have hφ : 0 < φ := cappedRepresentative_pos _
  have hh : 0 < h := cappedRepresentative_pos _
  have hH : 1 ≤ H := le_max_left _ _
  have hHH : H ≤ H₀ := max_le_max le_rfl hTT
  have hP : 0 < P := zero_lt_one.trans_le hwindow.1
  have hL : 0 ≤ Real.log (2 + P) := zero_le_one.trans hwindow.2.1
  have hKH : 1000000000 * H ^ 2 ≤ 1000000000 * H₀ ^ 2 := by gcongr
  have hq : 0 < B.qmin := by change 0 < p / 128; positivity
  have hr : 0 < B.rmin := representativeClosedBin_radius_pos T w k
  have hrmax : 0 ≤ B.rmax := by change 0 ≤ 2 * H * h; positivity
  have hd : B.dmax ≤ φ ^ 2 / 32 := by
    have hθ := (cappedRepresentative_pos (k 1)).le
    have hh' := sq_le_sq₀ hθ (by positivity : 0 ≤ φ / 16) |>.mpr hsmall
    change 8 * (cRep (k 1)) ^ 2 ≤ φ ^ 2 / 32; nlinarith
  have hcrude : O ≤ ENNReal.ofReal ((1000000000 * H₀ ^ 2) * (max I h / p)) * E := by
    have ho := F.closedEulerian_crude_budget hs.energyPrefix hT zX B hd₀.2.1 (Icc_subset_Icc ha hb) hJI hr.le hq
    rw [hs.initial_energy_eq] at ho
    apply ho.trans; apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_div_of_pos hq]
    exact ENNReal.ofReal_le_ofReal ((pureOccupation_crude_scalar hI.le hh.le hH hp).trans
      (mul_le_mul_of_nonneg_right hKH (by positivity)))
  apply pureOccupation_of_three (by positivity : 0 ≤ 1000000000 * H₀ ^ 2) hcrude
  · intro hactual
    let m := min p w / 128
    let lam := stabilityLength P 16384 M A p w φ
    let len := min I (lam / 2)
    have hm : 0 < m := div_pos (lt_min hp hw) (by norm_num)
    have hlam : 0 < lam := stabilityLength_pos hP (by norm_num) hM hp hw hφ
    have hlen : 0 < len := lt_min hI (half_pos hlam)
    have hstable : 2 * len ≤ (128 * (P / m) * (M / φ + Real.sqrt (A * Real.log (2 + P) / φ)))⁻¹ ^ 2 := by
      have heq : (128 * (P / m) * (M / φ + Real.sqrt (A * Real.log (2 + P) / φ)))⁻¹ ^ 2 = lam := by
        dsimp [lam, stabilityLength, stabilityRate, m]; congr 2; ring
      rw [heq]; have hl : len ≤ lam / 2 := min_le_right _ _; linarith
    have hmw : m ≤ B.wmin := by change min p w / 128 ≤ w / 8; linarith [min_le_right p w]
    have hmq : m ≤ B.qmin := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hwφ : 4 ≤ φ * B.wmin := by
      have hmin : 0 < min p w := lt_min hp hw
      have he := (div_lt_iff₀ hmin).mp hactual
      have he' := mul_le_mul_of_nonneg_left (min_le_right p w) hφ.le
      change 4 ≤ φ * (w / 8); nlinarith
    have ho := F.closedEulerian_baseline_budget hs.energyPrefix hT zX B hd₀.2.1 (k 0) (k 2)
      (by rfl : p = 64 * (2 : ℝ) ^ (k 0)) (by rfl : φ = (2 : ℝ)⁻¹ ^ (k 2)) ha hb hlen (min_le_left _ _) hJI
      hM hA.le hP hL hm hφ (cappedRepresentative_le_one _) (by norm_num : (128 : ℝ) ≤ 128)
      hstable le_rfl le_rfl hmq hmw hr hrmax hd le_rfl le_rfl hwφ hzX.toIB (fun z hz => (HZ z hz).toIB)
    rw [hs.initial_energy_eq] at ho
    apply ho.trans; apply mul_le_mul' _ le_rfl; apply ENNReal.ofReal_le_ofReal
    exact (pureOccupation_stable_scalar hI hh.le hH hp hlam).trans
      (mul_le_mul_of_nonneg_right hKH (by positivity))
  · intro hwin
    obtain ⟨hhigh, hlo, hhi⟩ := hwin.min_mass
    have hmq : min p w / 128 ≤ B.qmin := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hmw : min p w / 128 ≤ B.wmin := by change min p w / 128 ≤ w / 8; linarith [min_le_right p w]
    have ho := himproved s T F hs hT hTT zX B a b (min p w) φ I hzX ha hb hab hJI hmq hmw
      hhigh hlo hhi hr hrmax hd le_rfl le_rfl HZ
    apply ho.trans; apply mul_le_mul' _ le_rfl; apply ENNReal.ofReal_le_ofReal
    have hI₀ : 0 < (min p w / P) ^ 2 := sq_pos_of_pos (div_pos (lt_min hp hw) hP)
    exact (pureOccupation_improved_scalar (I := I) hh.le hH hp hI₀ hφ.le).trans
      (mul_le_mul_of_nonneg_right hKH (by positivity))
def rGC {T : ℝ} (s : Solution) (_F : PhaseFlowOn s.E s.B T)
    (zX : ReceiverCurve T) (w : ℝ) (k : Fin 4→ℕ) (a b : ℝ) : ℝ≥0∞ :=
  let p := sRep (k 0)
  let θ := cRep (k 1)
  let φ := cRep (k 2)
  let X := fun t=>(pCrv T zX t).1
  let V := fun t=>(pCrv T zX t).2
  let B := rCB T w k
  ENNReal.ofReal (φ/(p*θ^2)) *
    (∫⁻z : ConeCoordinate, ENNReal.ofReal (z.1-z.2.1)*
      ENNReal.ofReal (pCG s T X z)*pBD s X V B z.1 z.2.1 z.2.2
        ∂pBM V B (Icc a b))
lemma Admissible.representative_good_Cauchy {d : Datum} (hd : Admissible d) :
    ∃ C : ℝ,0≤C ∧ ∀(s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      SmoothClassicalPrefix d s T → 0≤T → ∀(zX : ReceiverCurve T) (k : Fin 4→ℕ) (a b I w : ℝ),
      0≤a → b≤T → 0<I → b-a≤I →
      let p := sRep (k 0)
      let θ := cRep (k 1)
      let φ := cRep (k 2)
      let h := cRep (k 3)
      let H := max 1 T
      let B := rCB T w k
      let O := coneOccupation F.flow zX T s.f
        (cBE F.flow zX T B (tsupport d.f₀) a b
          (max 0 (a-B.rmax)) (min T (b-B.rmin)))
      let E := datumEnergyNumber d
      let D := ENNReal.ofReal (128*C*p^3*θ^2)
      rGC s F zX w k a b ≤
        ENNReal.ofReal (φ/(p*θ^2))*((ENNReal.ofReal (20*I*E))^(1/2:ℝ)*
          (min (D^2*ENNReal.ofReal (768*I*(H*h)*φ^2))
            (D*(O/ENNReal.ofReal ((H*h)^2*φ^2/8))))^(1/2:ℝ)) := by
  obtain ⟨C,hC,hbound⟩ := hd.uniform_actual_bin_Cauchy
  refine ⟨C,hC,?_⟩
  intro s T F hs hT zX k a b I w ha hb hI hab
  dsimp only
  let p := sRep (k 0)
  let θ := cRep (k 1)
  let φ := cRep (k 2)
  let r := max 1 T*cRep (k 3)
  let B := rCB T w k
  let X := fun t=>(pCrv T zX t).1
  let V := fun t=>(pCrv T zX t).2
  have hp : 0<p := by dsimp [p,sRep]; positivity
  have hθ : 0<θ := cappedRepresentative_pos _
  have hφ : 0<φ := cappedRepresentative_pos _
  have hr : 0<r := mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _)
  have hJ : Icc a b⊆Icc 0 T := Icc_subset_Icc ha hb
  have hBmax : B.rmax=2*r := by dsimp [B,rCB,r]; ring
  have hBmin : B.rmin=r/2 := rfl
  have hmeasure : volume (Icc a b)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2)≤
      ENNReal.ofReal (768*I*r*φ^2) := by
    calc
      _ ≤ ENNReal.ofReal I*ENNReal.ofReal (2*r)*ENNReal.ofReal (384*φ^2) := by
        apply mul_le_mul' (mul_le_mul' _ _) le_rfl
        · rw [Real.volume_Icc]
          exact ENNReal.ofReal_le_ofReal hab
        · apply ENNReal.ofReal_le_ofReal
          rw [hBmax,hBmin]
          linarith only [hr]
      _ = _ := by rw [←ENNReal.ofReal_mul hI.le,←ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hgood : ENNReal.ofReal I*gFB s X (fun t=>velocity (V t)) 1 a b I (k 2)≤
      ENNReal.ofReal (20*I*datumEnergyNumber d) := by
    have hh := (ENNReal.le_tsum (k 2)).trans
      (hs.energyPrefix.goodFieldBudget_uniform X (fun t=>velocity (V t)) 1 hJ hI hab)
    rw [hs.initial_energy_eq] at hh
    calc
      _ ≤ ENNReal.ofReal I*((4*1+1:ℕ)*ENNReal.ofReal (4*datumEnergyNumber d)) := mul_le_mul' le_rfl hh
      _ = _ := by
        norm_num only [Nat.reduceMul,Nat.reduceAdd,Nat.cast_ofNat]
        rw [←ENNReal.ofReal_ofNat (n:=5),←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤5),
          ←ENNReal.ofReal_mul hI.le]
        congr 1
        ring
  have hangle (D : ℝ) (hD : D∈Icc B.Dmin B.Dmax) : DyadicWindow 1 (k 2) (Real.sqrt (D/2)) :=
    dyadicWindow_one_sqrt (k 2)
      (by simpa only [B,rCB,cRep,inv_pow] using hD.1)
      (by simpa only [B,rCB,cRep,inv_pow] using hD.2)
  have hS0 : tsupport (fun z=>s.f (0,z))⊆tsupport d.f₀ := by
    have he : (fun z=>s.f (0,z))=d.f₀ := funext hs.initial_f
    rw [he]
  have hbnd := hbound s T F hs.energyPrefix hT hs.initial_f zX B (tsupport d.f₀)
    a b I p θ φ 1 1 (k 2) hd.2.1 hS0 hJ hI hp hθ.le hφ.le (by norm_num)
    (by change 0<r/2; positivity) (by change 0<φ^2/2; positivity)
    (by change p/32≤p; linarith) le_rfl le_rfl (by norm_num [B,rCB]) hangle
  dsimp only at hbnd
  have hθ1 : θ≤1 := cappedRepresentative_le_one (k 1)
  simp only [min_eq_left hθ1] at hbnd
  have hden : B.rmin^2*B.Dmin=r^2*φ^2/8 := by change (r/2)^2*(φ^2/2)=_; ring
  rw [hden] at hbnd
  unfold rGC
  dsimp only
  apply mul_le_mul' le_rfl
  apply hbnd.trans
  apply mul_le_mul' (ENNReal.rpow_le_rpow hgood (by norm_num))
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  exact min_le_min (mul_le_mul' le_rfl hmeasure) le_rfl
lemma direct_good_near_scalar {C I E H h φ p θ : ℝ}
    (hC : 0≤C) (hI : 0≤I) (hE : 0≤E) (hH : 0≤H) (hh : 0≤h) (hφ : 0≤φ)
    (hp : 0<p) (hθ : 0<θ) :
    (φ/(p*θ^2))*(Real.sqrt (20*I*E)*
      Real.sqrt ((128*C*p^3*θ^2)^2*(768*I*(H*h)*φ^2)))=
    (128*C*Real.sqrt 15360*Real.sqrt E*Real.sqrt H)*(I*Real.sqrt h*p^2*φ^2) := by
  rw [sqrt_near_product (by positivity : 0≤20*I) (by norm_num : (0:ℝ)≤768)
    hI hE (mul_nonneg hH hh) hφ (by positivity)]
  rw [show (20:ℝ)*I*I=20*(I:ℝ)^2 from by ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤20),Real.sqrt_sq hI,
    Real.sqrt_mul (by norm_num : (0:ℝ)≤768),Real.sqrt_mul hH]
  have he : Real.sqrt (20:ℝ)*Real.sqrt 768=Real.sqrt 15360 := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤20)]
    norm_num
  calc
    _ = (128*C*(Real.sqrt 20*Real.sqrt 768)*Real.sqrt E*Real.sqrt H)*(I*Real.sqrt h*p^2*φ^2) := by
      field_simp
    _ = _ := by rw [he]
lemma direct_good_far_sqrt {C K E p θ O H h φ : ℝ}
    (hC:0≤ C) (hK:0≤ K) (hE:0≤ E) (hp:0<p) (hθ : 0<θ)
    (hO:0≤ O) (hH:0<H) (hh:0<h) (hφ : 0<φ):Real.sqrt ((128*C*p^3*θ^2)*(K*O*E/((H*h)^2*φ^2/8)))=
      Real.sqrt (1024*C*K*E)*p*θ*Real.sqrt (p*O)/(H*h*φ):=by
  apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  simp only [div_pow,mul_pow,Real.sq_sqrt (by positivity:0≤1024*C*K*E),
    Real.sq_sqrt (mul_nonneg hp.le hO)]
  field_simp
  ring
lemma direct_good_far_scalar {C K E I p θ O H h φ : ℝ}
    (hC:0≤ C) (hK:0≤ K) (hE:0≤ E) (hI:0≤ I) (hp:0<p) (hθ : 0<θ)
    (hO:0≤ O) (hH:1≤ H) (hh:0<h) (hφ : 0<φ):(φ/(p*θ^2))*(Real.sqrt (20*I*E)*
      Real.sqrt ((128*C*p^3*θ^2)*(K*O*E/((H*h)^2*φ^2/8))))≤
      (Real.sqrt (20480*C*K)*E)*(Real.sqrt I*Real.sqrt (p*O)/(θ*h)):=by
  have hH0:0<H:=zero_lt_one.trans_le hH
  rw [direct_good_far_sqrt hC hK hE hp hθ hO hH0 hh hφ]
  have hsq:Real.sqrt (20*I*E)*Real.sqrt (1024*C*K*E)=
      Real.sqrt (20480*C*K)*E*Real.sqrt I:=by
    rw [←Real.sqrt_mul (by positivity:0≤20*I*E)]
    rw [show (20*I*E)*(1024*C*K*E)=((20480*C*K)*E^2)*I by ring,
      Real.sqrt_mul (by positivity:0≤(20480*C*K)*E^2),
      Real.sqrt_mul (by positivity:0≤20480*C*K),Real.sqrt_sq hE]
  calc
    _ = ((Real.sqrt (20*I*E)*Real.sqrt (1024*C*K*E))*Real.sqrt (p*O)/(θ*h))/H:=by
      field_simp
    _ = ((Real.sqrt (20480*C*K)*E)*(Real.sqrt I*Real.sqrt (p*O)/(θ*h)))/H:=by
      rw [hsq]
      ring
    _ ≤ _:=div_le_self (by positivity) hH
lemma direct_good_near_ennreal {C I E H h φ p θ : ℝ}
    (hC : 0≤C) (hI : 0≤I) (hE : 0≤E) (hH : 0≤H) (hh : 0≤h) (hφ : 0≤φ)
    (hp : 0<p) (hθ : 0<θ) :
    ENNReal.ofReal (φ/(p*θ^2))*((ENNReal.ofReal (20*I*E))^(1/2:ℝ)*
      ((ENNReal.ofReal (128*C*p^3*θ^2))^2*ENNReal.ofReal (768*I*(H*h)*φ^2))^(1/2:ℝ))=
    ENNReal.ofReal ((128*C*Real.sqrt 15360*Real.sqrt E*Real.sqrt H)*(I*Real.sqrt h*p^2*φ^2)) := by
  rw [←ENNReal.ofReal_pow (by positivity : 0≤128*C*p^3*θ^2),
    ←ENNReal.ofReal_mul (sq_nonneg _),ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_mul (by positivity),
    direct_good_near_scalar hC hI hE hH hh hφ hp hθ]
lemma direct_good_far_ennreal {C K E I p θ O H h φ : ℝ}
    (hC:0≤ C) (hK:0≤ K) (hE:0≤ E) (hI:0≤ I) (hp:0<p) (hθ : 0<θ)
    (hO:0≤ O) (hH:1≤ H) (hh:0<h) (hφ : 0<φ):ENNReal.ofReal (φ/(p*θ^2))*((ENNReal.ofReal (20*I*E))^(1/2:ℝ)*
      ((ENNReal.ofReal (128*C*p^3*θ^2))*(ENNReal.ofReal (K*O)*ENNReal.ofReal E/
        ENNReal.ofReal ((H*h)^2*φ^2/8)))^(1/2:ℝ))≤
    ENNReal.ofReal ((Real.sqrt (20480*C*K)*E)*(Real.sqrt I*Real.sqrt (p*O)/(θ*h))):=by
  have hH0:0<H:=zero_lt_one.trans_le hH
  rw [←ENNReal.ofReal_mul (by positivity:0≤ K*O),
    ←ENNReal.ofReal_div_of_pos (by positivity:0<(H*h)^2*φ^2/8),
    ←ENNReal.ofReal_mul (by positivity:0≤128*C*p^3*θ^2),
    ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (direct_good_far_scalar hC hK hE hI hp hθ hO hH hh hφ)
def selectionDecay:ℝ:=(2:ℝ)^(-1/100000:ℝ)
lemma selectionDecay_pos:0<selectionDecay:=Real.rpow_pos_of_pos (by norm_num) _
lemma selectionDecay_lt_one:selectionDecay<1:=by
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
lemma selectionDecay_pow (n:ℕ):selectionDecay^n=((2:ℝ)^n)^(-1/100000:ℝ):=by
  rw [selectionDecay,←Real.rpow_natCast_mul (by norm_num),←Real.rpow_mul_natCast (by norm_num)]
  congr 1
  ring
lemma cappedRepresentative_selection_pow (n:ℕ):(cRep n)^(1/100000:ℝ)=selectionDecay^n:=by
  rw [selectionDecay_pow]
  dsimp [cRep]
  rw [inv_pow,Real.inv_rpow (by positivity),←Real.rpow_neg (by positivity)]
  congr 1
  norm_num
lemma sourceRepresentative_two_pow (n:ℕ):sRep n=(2:ℝ)^(n+6):=by
 simp only [sRep,pow_add]
 ring
lemma selection_angle_index {np nt:ℕ} (h:1/sRep np≤cRep nt):nt≤np+6:=by
 rw [sourceRepresentative_two_pow] at h
 have he:(2:ℝ)^nt≤2^(np+6):=by
  have hp:0<(2:ℝ)^nt:=by positivity
  have hq:0<(2:ℝ)^(np+6):=by positivity
  dsimp [cRep] at h
  rw [inv_pow,one_div] at h
  exact (inv_le_inv₀ hq hp).mp h
 exact (pow_le_pow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp he
lemma selectionWeight_gap_bound {P:ℝ} {N:ℕ} {k:Fin 4→ℕ}
    (hP:sRep N≤ P) (h0:k 0≤ N) (h1:k 1≤ k 0+6):selectionWeight P (cRep (k 1)) (cRep (k 2))
      (cRep (k 3))≤
      selectionDecay^(N-k 0)*selectionDecay^(k 0+6-k 1)*selectionDecay^(k 2)*selectionDecay^(k 3):=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hN:=sourceRepresentative_two_pow N
  have hle:k 1≤ N+6:=by omega
  have hid:sRep N*cRep (k 1)=(2:ℝ)^(N+6-k 1):=by
    rw [hN]
    dsimp [cRep]
    rw [inv_pow,pow_sub₀ (2:ℝ) (by norm_num) hle]
  have hdec:(P*cRep (k 1))^(-1/100000:ℝ)≤ selectionDecay^(N+6-k 1):=by
    rw [selectionDecay_pow,←hid]
    exact Real.rpow_le_rpow_of_nonpos (by rw [hN]; positivity)
      (mul_le_mul_of_nonneg_right hP hθ.le) (by norm_num)
  have he:N+6-k 1=(N-k 0)+(k 0+6-k 1):=by omega
  unfold selectionWeight
  rw [cappedRepresentative_selection_pow,cappedRepresentative_selection_pow]
  rw [he,pow_add] at hdec
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdec
    (pow_nonneg selectionDecay_pos.le _)) (pow_nonneg selectionDecay_pos.le _)
lemma sum_selectionDecay (N:ℕ):∑n∈Finset.range N,selectionDecay^n≤(1-selectionDecay)⁻¹:=by
  have hr : |selectionDecay|<1:=by rw [abs_of_pos selectionDecay_pos]; exact selectionDecay_lt_one
  exact ((summable_geometric_of_abs_lt_one hr).sum_le_tsum (Finset.range N)
    (fun _ _=>pow_nonneg selectionDecay_pos.le _)).trans_eq (tsum_geometric_of_abs_lt_one hr)
lemma sum_selectionDecay_box (N:ℕ):∑k∈dyadicBox (Fin 4) N,∏i,selectionDecay^(k i)≤((1-selectionDecay)⁻¹)^4:=by
  classical
  have heq:(instDecidableEqFin 4:DecidableEq (Fin 4))=
      (fun a b=>Classical.propDecidable (a=b)):=Subsingleton.elim _ _
  have hh:=Finset.sum_prod_piFinset (Finset.range N) (fun (_i:Fin 4) (n:ℕ)=>selectionDecay^n)
  rw [heq] at hh
  have hsum:(∑k∈dyadicBox (Fin 4) N,∏i,selectionDecay^(k i))=
      (∑n∈Finset.range N,selectionDecay^n)^4:=by
    simpa [dyadicBox,Fin.prod_univ_four,pow_succ] using hh
  rw [hsum]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>pow_nonneg selectionDecay_pos.le _))
    (sum_selectionDecay N) 4
lemma sum_selectionDecay_finset (S:Finset (Fin 4→ℕ)):∑k∈S,∏i,selectionDecay^(k i)≤((1-selectionDecay)⁻¹)^4:=by
  obtain ⟨N,hN⟩:=finset_subset_dyadicBox S
  exact (Finset.sum_le_sum_of_subset_of_nonneg hN (fun _ _ _=>Finset.prod_nonneg (fun _ _=>pow_nonneg selectionDecay_pos.le _))).trans
    (sum_selectionDecay_box N)
lemma sum_selectionWeight (S:Finset (Fin 4→ℕ)) {P:ℝ}
    (hP:∀k∈S,sRep (k 0)≤ P)
    (hθ : ∀k∈S,1/sRep (k 0)≤ cRep (k 1)):∑k∈S,selectionWeight P (cRep (k 1)) (cRep (k 2))
      (cRep (k 3))≤((1-selectionDecay)⁻¹)^4:=by
  classical
  by_cases hS:S.Nonempty
  · let N:=S.sup (fun k=>k 0)
    have hN (k) (hk:k∈S):k 0≤ N:=Finset.le_sup (f:=fun k:Fin 4→ℕ=>k 0) hk
    have hNP:sRep N≤ P:=by
      obtain ⟨k,hk,he⟩:=Finset.exists_mem_eq_sup S hS (fun k=>k 0)
      change sRep (S.sup (fun k:Fin 4→ℕ=>k 0))≤ P
      rw [he]
      exact hP k hk
    let g:(Fin 4→ℕ)→(Fin 4→ℕ):=fun k=>![N-k 0,k 0+6-k 1,k 2,k 3]
    have hg:Set.InjOn g ↑S:=by
      intro k hk l hl hkl
      have hk1:=selection_angle_index (hθ k hk)
      have hl1:=selection_angle_index (hθ l hl)
      have h00:=congrFun hkl 0
      have h11:=congrFun hkl 1
      have h22:=congrFun hkl 2
      have h33:=congrFun hkl 3
      change N-k 0=N-l 0 at h00
      change k 0+6-k 1=l 0+6-l 1 at h11
      change k 2=l 2 at h22
      change k 3=l 3 at h33
      have hk0:=hN k hk
      have hl0:=hN l hl
      have h0e:k 0=l 0:=by omega
      have h1e:k 1=l 1:=by omega
      apply funext
      intro i
      fin_cases i
      · exact h0e
      · exact h1e
      · exact h22
      · exact h33
    calc
      _≤∑k∈S,∏i,selectionDecay^(g k i):=Finset.sum_le_sum (fun k hk=>by
        simpa [g,Fin.prod_univ_four] using selectionWeight_gap_bound hNP (hN k hk) (selection_angle_index (hθ k hk)))
      _=∑k∈S.image g,∏i,selectionDecay^(k i):=(Finset.sum_image (f:=fun k:Fin 4→ℕ=>∏i,selectionDecay^(k i)) (fun k hk l hl he=>hg hk hl he)).symm
      _≤_:=sum_selectionDecay_finset _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS,Finset.sum_empty]
    positivity
lemma Admissible.representative_good_envelope {d : Datum} (hd : Admissible d) (T₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M A C₀ : ℝ, 0 < M → 0 < A → 0 < C₀ → ∀ᶠ P : ℝ in atTop,
    ∀ (s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      SmoothClassicalPrefix d s T → 0 ≤ T → T ≤ T₀ →
    ∀ (zX : ReceiverCurve T) (k : Fin 4 → ℕ) (a b I w : ℝ),
      OkBootstrap (fun t => (zX t).2) T M A P (Real.log (2 + P)) C₀ →
      0 ≤ a → b ≤ T → a ≤ b → 0 < I → b - a ≤ I → 0 < w →
      cRep (k 1) ≤ cRep (k 2) / 16 →
      (∀ z ∈ tsupport d.f₀, OkBootstrap (fun t => (F.flow z t).2) T M A P (Real.log (2 + P)) C₀) →
      let p := sRep (k 0)
      let θ := cRep (k 1)
      let φ := cRep (k 2)
      let h := cRep (k 3)
      rGC s F zX w k a b ≤
        ENNReal.ofReal (C * min (I * Real.sqrt h * p ^ 2 * φ ^ 2)
          (Real.sqrt I * Real.sqrt (p * pureOccupationEnvelope P 512 16384 M A p w φ h I) / (θ * h))) := by
  obtain ⟨Cg, hCg, hcauchy⟩ := hd.representative_good_Cauchy
  let E := datumEnergyNumber d
  let H₀ := max 1 T₀
  let K := 1000000000 * H₀ ^ 2
  let Cn := 128 * Cg * Real.sqrt 15360 * Real.sqrt E * Real.sqrt H₀
  let Cf := Real.sqrt (20480 * Cg * K) * E
  let C := max Cn Cf
  have hE : 0 ≤ E := hd.datumEnergyNumber_nonneg
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hCn : 0 ≤ Cn := by dsimp [Cn]; positivity
  have hC : 0 ≤ C := hCn.trans (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro M A C₀ hM hA hC₀
  filter_upwards [hd.representative_pure_occupation T₀ M A C₀ hM hA hC₀] with P hoccup
  intro s T F hs hT hTT zX k a b I w hzX ha hb hab hI hJI hw hsmall HZ
  dsimp only
  let p := sRep (k 0)
  let θ := cRep (k 1)
  let φ := cRep (k 2)
  let h := cRep (k 3)
  let H := max 1 T
  let B := rCB T w k
  let O := coneOccupation F.flow zX T s.f
    (cBE F.flow zX T B (tsupport d.f₀) a b (max 0 (a - B.rmax)) (min T (b - B.rmin)))
  let U := pureOccupationEnvelope P 512 16384 M A p w φ h I
  let D := ENNReal.ofReal (128 * Cg * p ^ 3 * θ ^ 2)
  let N := I * Real.sqrt h * p ^ 2 * φ ^ 2
  let R := Real.sqrt I * Real.sqrt (p * U) / (θ * h)
  have hp : 0 < p := by dsimp [p, sRep]; positivity
  have hθ : 0 < θ := cappedRepresentative_pos _
  have hφ : 0 < φ := cappedRepresentative_pos _
  have hh : 0 < h := cappedRepresentative_pos _
  have hH : 1 ≤ H := le_max_left _ _
  have hH0 : 0 ≤ H := zero_le_one.trans hH
  have hHH : H ≤ H₀ := max_le_max le_rfl hTT
  have hU : 0 ≤ U := pureOccupationEnvelope_nonneg hp.le hφ.le hh.le hI.le
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hc := hcauchy s T F hs hT zX k a b I w ha hb hI hJI
  change rGC s F zX w k a b ≤
    ENNReal.ofReal (φ / (p * θ ^ 2)) * ((ENNReal.ofReal (20 * I * E)) ^ (1 / 2 : ℝ) *
      (min (D ^ 2 * ENNReal.ofReal (768 * I * (H * h) * φ ^ 2))
        (D * (O / ENNReal.ofReal ((H * h) ^ 2 * φ ^ 2 / 8)))) ^ (1 / 2 : ℝ)) at hc
  have ho : O ≤ ENNReal.ofReal (K * U) * ENNReal.ofReal E :=
    hoccup s T F hs hT hTT zX k a b I w hzX ha hb hab hI hJI hw hsmall HZ
  rw [mul_min_of_nonneg _ _ hC, ENNReal.ofReal_min]
  apply le_min
  · apply hc.trans
    calc
      _ ≤ ENNReal.ofReal (φ / (p * θ ^ 2)) * ((ENNReal.ofReal (20 * I * E)) ^ (1 / 2 : ℝ) *
          (D ^ 2 * ENNReal.ofReal (768 * I * (H * h) * φ ^ 2)) ^ (1 / 2 : ℝ)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (min_le_left _ _) (by norm_num)))
      _ = ENNReal.ofReal ((128 * Cg * Real.sqrt 15360 * Real.sqrt E * Real.sqrt H) * N) :=
        direct_good_near_ennreal hCg hI.le hE hH0 hh.le hφ.le hp hθ
      _ ≤ ENNReal.ofReal (C * N) := by
        apply ENNReal.ofReal_le_ofReal
        apply mul_le_mul_of_nonneg_right _ hN
        apply le_trans _ (le_max_left _ _)
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hHH) (by positivity)
  · apply hc.trans
    calc
      _ ≤ ENNReal.ofReal (φ / (p * θ ^ 2)) * ((ENNReal.ofReal (20 * I * E)) ^ (1 / 2 : ℝ) *
          (D * (ENNReal.ofReal (K * U) * ENNReal.ofReal E / ENNReal.ofReal ((H * h) ^ 2 * φ ^ 2 / 8))) ^ (1 / 2 : ℝ)) := by
        apply mul_le_mul' le_rfl
        apply mul_le_mul' le_rfl
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        exact (min_le_right _ _).trans (mul_le_mul' le_rfl (ENNReal.div_le_div_right ho _))
      _ ≤ ENNReal.ofReal (Cf * R) := direct_good_far_ennreal hCg hK hE hI.le hp hθ hU hH hh hφ
      _ ≤ ENNReal.ofReal (C * R) := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hR)
def representativeSelected (P M A w I:ℝ) (k:Fin 4→ℕ):Prop :=
  let p:=sRep (k 0)
  let θ:=cRep (k 1)
  let φ:=cRep (k 2)
  let h:=cRep (k 3)
  P*Real.sqrt I*selectionWeight P θ φ h <
    min (I*Real.sqrt h*p^2*φ^2)
      (Real.sqrt I*Real.sqrt (p*pureOccupationEnvelope P 512 16384 M A p w φ h I)/(θ*h))
def rSS (P:ℝ):Set (Fin 4→ℕ) :=
 {k | sRep (k 0)≤P ∧
  1/sRep (k 0)≤cRep (k 1) ∧
  cRep (k 1)≤cRep (k 2)/16}
lemma selectionWeight_nonneg {P θ φ h:ℝ} (hP:0≤ P) (hθ : 0≤θ) (hφ : 0≤φ) (hh:0≤ h):0 ≤ selectionWeight P θ φ h:=by unfold selectionWeight; positivity
lemma selection_weighted_tsum {P c:ℝ} (hP0:0≤ P) (hc:0≤ c)
    (Q:Set (Fin 4→ℕ)) (hP:∀k∈Q,sRep (k 0)≤ P)
    (hθ : ∀k∈Q,1/sRep (k 0)≤ cRep (k 1))
    (f:(Fin 4→ℕ)→ℝ≥0∞)
    (hf:∀k∈Q,f k≤ ENNReal.ofReal (c*selectionWeight P (cRep (k 1))
      (cRep (k 2)) (cRep (k 3)))):(∑'k,Q.indicator f k)≤ ENNReal.ofReal (c*((1-selectionDecay)⁻¹)^4):=by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let U:=S.filter (fun k=>k∈Q)
  have hU (k) (hk:k∈U):k∈Q:=(Finset.mem_filter.mp hk).2
  have hsum:(∑k∈S,Q.indicator f k)=∑k∈U,f k:=by simp [U,Finset.sum_filter,indicator_apply]
  rw [hsum]
  calc
    _ ≤ ∑k∈U,ENNReal.ofReal (c*selectionWeight P (cRep (k 1))
        (cRep (k 2)) (cRep (k 3))):=Finset.sum_le_sum (fun k hk=>hf k (hU k hk))
    _ = ENNReal.ofReal (c*(∑k∈U,selectionWeight P (cRep (k 1))
        (cRep (k 2)) (cRep (k 3)))):=by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun k _=>mul_nonneg hc
        (selectionWeight_nonneg hP0 (cappedRepresentative_pos _).le
          (cappedRepresentative_pos _).le (cappedRepresentative_pos _).le)),Finset.mul_sum]
    _ ≤ _:=ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (sum_selectionWeight U (fun k hk=>hP k (hU k hk)) (fun k hk=>hθ k (hU k hk))) hc)
lemma Admissible.unselected_good_uniform {d : Datum} (hd : Admissible d) (T₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M A C₀ : ℝ, 0 < M → 0 < A → 0 < C₀ → ∀ᶠ P : ℝ in atTop,
    ∀ (s : Solution) (T : ℝ) (F : PhaseFlowOn s.E s.B T),
      SmoothClassicalPrefix d s T → 0 ≤ T → T ≤ T₀ →
    ∀ (zX : ReceiverCurve T) (a b I w : ℝ),
      OkBootstrap (fun t => (zX t).2) T M A P (Real.log (2 + P)) C₀ →
      0 ≤ a → b ≤ T → a ≤ b → 0 < I → b - a ≤ I → 0 < w →
      (∀ z ∈ tsupport d.f₀, OkBootstrap (fun t => (F.flow z t).2) T M A P (Real.log (2 + P)) C₀) →
      let Q := {k | k ∈ rSS P ∧ ¬representativeSelected P M A w I k}
      (∑' k : Fin 4 → ℕ, Q.indicator (fun k => rGC s F zX w k a b) k) ≤
        ENNReal.ofReal (C * P * Real.sqrt I) := by
  obtain ⟨C, hC, hbound⟩ := hd.representative_good_envelope T₀
  refine ⟨C * ((1 - selectionDecay)⁻¹) ^ 4, by positivity, ?_⟩
  intro M A C₀ hM hA hC₀
  filter_upwards [hbound M A C₀ hM hA hC₀, eventually_ge_atTop (1 : ℝ)] with P hbnd hP
  intro s T F hs hT hTT zX a b I w hzX ha hb hab hI hJI hw HZ
  dsimp only
  let Q := {k | k ∈ rSS P ∧ ¬representativeSelected P M A w I k}
  have hh := selection_weighted_tsum (zero_le_one.trans hP) (by positivity : 0 ≤ C * P * Real.sqrt I)
    Q (fun _ hk => hk.1.1) (fun _ hk => hk.1.2.1)
    (fun k => rGC s F zX w k a b) (fun k hk => by
      have he := hbnd s T F hs hT hTT zX k a b I w hzX ha hb hab hI hJI hw hk.1.2.2 HZ
      have hnot := le_of_not_gt hk.2
      exact he.trans (ENNReal.ofReal_le_ofReal (by
        have hmul := mul_le_mul_of_nonneg_left hnot hC
        simpa only [mul_assoc] using hmul)))
  convert hh using 1
  congr 1; ring
def cIS (P:ℝ):Set (Fin 4→ℕ) :=
 {k | sRep (k 0)≤P ∧
  1/sRep (k 0)≤cRep (k 2) ∧
  cRep (k 1)≤cRep (k 2)/16}
lemma representativeSmallSector_subset_centralIndexSector (P:ℝ):rSS P⊆cIS P:=by
 intro k hk
 refine ⟨hk.1,hk.2.1.trans (hk.2.2.trans ?_),hk.2.2⟩
 have hφ:=(cappedRepresentative_pos (k 2)).le
 linarith
end
end OAI.RVM

namespace OMA.Leaf_H4_H2_R1_H2
noncomputable section
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology NNReal

@[simp] lemma rvm_cross_eq (a b : Vec) : OAI.RVM.cross a b = cross a b := rfl

lemma hP1_hL1_of_hP3 {P : ℝ} (hP3 : 3 ≤ P) : 1 ≤ P ∧ 1 ≤ Real.log (2 + P) := by
  refine ⟨by linarith, ?_⟩
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma hI1_of_hIP {I w P : ℝ} (hw1 : 1 ≤ w) (hwP : w ≤ P) (hIP : I ≤ (w / P) ^ 2) : I ≤ 1 := by
  have hP0 : 0 < P := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hdiv : w / P ≤ 1 := (div_le_one hP0).mpr hwP
  have hsq : (w / P) ^ 2 ≤ 1 := by nlinarith [div_nonneg hw0 hP0.le]
  exact hIP.trans hsq

lemma split_contDiff_fEB {f : Density} {E B : Field} {T : ℝ}
    (hfEB : ContDiffOn ℝ ∞ (fun (t, x, p) => (f (t, x, p), E (t, x), B (t, x))) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ E (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ B (Icc 0 T ×ˢ univ) := by
  have hemb : ContDiff ℝ ∞ (fun p : ℝ × Vec => (p.1, (p.2, (0 : Vec)))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hcomp := hfEB.comp (hemb.contDiffOn (s := Icc 0 T ×ˢ (univ : Set Vec))) (fun _ hp => ⟨hp.1, trivial⟩)
  exact ⟨contDiff_fst.comp_contDiffOn hfEB,
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hcomp,
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hcomp⟩

def mk_receiverCurve {T : ℝ} (Z : ℝ → Phase) (K : ℝ → Vec)
    (hK_c : ContinuousOn K (Icc 0 T))
    (hZ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (OAI.RVM.velocity (Z t).2, K t) (Icc 0 T) t) :
    OAI.RVM.ReceiverCurve T :=
  ⟨Z,
    fun t ht => (hZ_ode t ht).fst,
    fun t ht => (hZ_ode t ht).continuousWithinAt,
    K,
    fun t ht => (hZ_ode t ht).snd,
    hK_c⟩

lemma mk_flow_eqOn {E B : Field} {T : ℝ} (hT : 0 ≤ T)
    (hE2 : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ univ))
    (hB2 : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ univ))
    (F : OAI.RVM.PhaseFlowOn E B T) (G : Phase → ℝ → Phase)
    (hG0 : ∀ y, G y 0 = y)
    (hGode : ∀ y, ∀ t ∈ Icc 0 T, HasDerivWithinAt (G y)
      (OAI.RVM.velocity (G y t).2, E (t, (G y t).1) + cross (OAI.RVM.velocity (G y t).2) (B (t, (G y t).1)))
      (Icc 0 T) t) :
    ∀ y : Phase, EqOn (F.flow y) (G y) (Icc 0 T) := by
  intro y
  exact OAI.RVM.eqOn_of_within_ode
    (OAI.RVM.contDiffOn_lorentzField_slab (hE2.of_le (by decide)) (hB2.of_le (by decide)))
    (F.ode y) (hGode y) ⟨le_rfl, hT⟩ ((F.initial y).trans (hG0 y).symm)

lemma mk_transportPrefix {g : Phase → ℝ} (hg_cp : HasCompactSupport g) (hg_nn : 0 ≤ g)
    {f : Density} {E B : Field} {T V : ℝ} (hT : 0 ≤ T)
    (hf_sm : ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (hE_sm : ContDiffOn ℝ ∞ E (Icc 0 T ×ˢ univ))
    (hB_sm : ContDiffOn ℝ ∞ B (Icc 0 T ×ˢ univ))
    (F : OAI.RVM.PhaseFlowOn E B T) (G : Phase → ℝ → Phase)
    (hFG : ∀ y, EqOn (F.flow y) (G y) (Icc 0 T))
    (hGtr : ∀ y, ∀ t ∈ Icc 0 T, f (t, G y t) = g y)
    (hGode : ∀ y, ∀ t ∈ Icc 0 T, HasDerivWithinAt (G y)
      (OAI.RVM.velocity (G y t).2, E (t, (G y t).1) + cross (OAI.RVM.velocity (G y t).2) (B (t, (G y t).1)))
      (Icc 0 T) t)
    (hsur : ∀ t ∈ Icc 0 T, Surjective (G · t)) :
    OAI.RVM.TransportPrefix ⟨f, E, B, V⟩ T := by
  refine ⟨hf_sm.of_le (by simp), hE_sm.of_le (by simp), hB_sm.of_le (by simp), ?_, ?_, ?_⟩
  · intro t ht z
    obtain ⟨y, rfl⟩ := hsur t ht z
    change 0 ≤ f (t, G y t)
    rw [hGtr y t ht]
    exact hg_nn y
  · let K_cp : Set Phase := (fun q : ℝ × Phase => F.flow q.2 q.1) '' (Icc 0 T ×ˢ tsupport g)
    have hK_cp : IsCompact K_cp :=
      (isCompact_Icc.prod hg_cp).image_of_continuousOn
        ((F.continuousOn_joint hT hE_sm.continuousOn hB_sm.continuousOn).mono
          (prod_mono_right (subset_univ _)))
    refine ⟨K_cp, hK_cp, fun t ht => ?_⟩
    refine closure_minimal ?_ hK_cp.isClosed
    intro z hz
    rw [Function.mem_support] at hz
    obtain ⟨y, rfl⟩ := hsur t ht z
    have hy : y ∈ tsupport g := subset_tsupport _ (by
      rw [Function.mem_support, ← hGtr y t ht]; exact hz)
    refine ⟨(t, y), ⟨ht, hy⟩, ?_⟩
    exact hFG y ht
  · intro t ht x p
    have htJ : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    obtain ⟨y, hy⟩ := hsur t htJ (x, p)
    have hyx : (G y t).1 = x := congrArg Prod.fst hy
    have hyp : (G y t).2 = p := congrArg Prod.snd hy
    have hev : (fun r => f (r, (G y r).1, (G y r).2)) =ᶠ[𝓝 t] fun _ => g y := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      exact hGtr y r hr
    have hconst : HasDerivAt (fun r => f (r, (G y r).1, (G y r).2)) 0 t :=
      (hasDerivAt_const t (g y)).congr_of_eventuallyEq hev
    have hf_diff : DifferentiableAt ℝ f (t, (G y t).1, (G y t).2) := by
      have hmem : Icc 0 T ×ˢ (univ : Set Phase) ∈ 𝓝 (t, (G y t).1, (G y t).2) :=
        prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
      exact (hf_sm.contDiffAt hmem).differentiableAt (by simp)
    have hGd := (hGode y t htJ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hchain := OAI.RVM.hasDerivAt_particle_along_curve
      (X := fun r => (G y r).1) (V := fun r => (G y r).2) hf_diff hGd.fst hGd.snd
    have hu := hchain.unique hconst
    rw [hyx, hyp] at hu
    exact hu

lemma nat_le_add_six_iff (a b : ℕ) :
    b ≤ a + 6 ↔ 1 / OAI.RVM.sRep a ≤ OAI.RVM.cRep b := by
  dsimp only [OAI.RVM.sRep, OAI.RVM.cRep]
  have h1 : 1 / (64 * (2 : ℝ) ^ a) = (2⁻¹ : ℝ) ^ (a + 6) := by
    rw [one_div, mul_inv, pow_add, inv_pow]; norm_num; ring
  rw [h1]
  exact ⟨fun h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h,
    fun h => (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h⟩

lemma nat_add_four_le_iff (a b : ℕ) :
    b + 4 ≤ a ↔ OAI.RVM.cRep a ≤ OAI.RVM.cRep b / 16 := by
  dsimp only [OAI.RVM.cRep]
  have h1 : (2⁻¹ : ℝ) ^ b / 16 = (2⁻¹ : ℝ) ^ (b + 4) := by rw [pow_add]; ring
  rw [h1]
  exact ⟨fun h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h,
    fun h => (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h⟩

lemma nat_add_ten_le_iff (a b : ℕ) :
    b + 10 ≤ a ↔ OAI.RVM.cRep a ≤ OAI.RVM.cRep b / 1024 := by
  dsimp only [OAI.RVM.cRep]
  have h1 : (2⁻¹ : ℝ) ^ b / 1024 = (2⁻¹ : ℝ) ^ (b + 10) := by rw [pow_add]; ring
  rw [h1]
  exact ⟨fun h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h,
    fun h => (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h⟩

lemma nat_le_add_fourteen_iff (a b : ℕ) :
    a ≤ b + 14 ↔ OAI.RVM.cRep b / 16384 ≤ OAI.RVM.cRep a := by
  dsimp only [OAI.RVM.cRep]
  have h1 : (2⁻¹ : ℝ) ^ b / 16384 = (2⁻¹ : ℝ) ^ (b + 14) := by rw [pow_add]; ring
  rw [h1]
  exact ⟨fun h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h,
    fun h => (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h⟩

lemma rad_div_mem_iff {r R : ℝ} (hR : 0 < R) :
    r / R ∈ Icc (2⁻¹ : ℝ) 2 ↔ r ∈ Icc (R / 2) (2 * R) := by
  simp only [Set.mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR]
  constructor <;> (rintro ⟨h1, h2⟩; refine ⟨by linarith, by linarith⟩)

lemma qp_div_mem_iff (x : ℝ) (n : ℕ) :
    x / 2 ^ n ∈ Icc (2⁻¹ : ℝ) 2 ↔
      x ∈ Icc (OAI.RVM.sRep n / 128) (OAI.RVM.sRep n / 32) := by
  have hR : 0 < (2 : ℝ) ^ n := by positivity
  rw [rad_div_mem_iff hR]
  dsimp only [OAI.RVM.sRep]
  have h1 : 64 * (2 : ℝ) ^ n / 128 = (2 : ℝ) ^ n / 2 := by ring
  have h2 : 64 * (2 : ℝ) ^ n / 32 = 2 * (2 : ℝ) ^ n := by ring
  rw [h1, h2]

lemma one_sub_dot_vel_mem (w v : Vec) :
    1 - ⟪OAI.RVM.velocity w, OAI.RVM.velocity v⟫ ∈ Icc (0 : ℝ) 2 := by
  have h1 : |⟪OAI.RVM.velocity w, OAI.RVM.velocity v⟫| ≤ 1 := by
    calc |⟪OAI.RVM.velocity w, OAI.RVM.velocity v⟫|
      _ ≤ ‖OAI.RVM.velocity w‖ * ‖OAI.RVM.velocity v‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (OAI.RVM.norm_velocity_lt_one w).le
          (OAI.RVM.norm_velocity_lt_one v).le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  rw [abs_le] at h1
  exact ⟨by linarith, by linarith⟩

lemma repBin_momentumSet_eq (T w : ℝ) (k : Fin 4 → ℕ) (n a : Vec) :
    {p : Vec | OAI.RVM.q p / 2 ^ k 0 ∈ Icc (2⁻¹ : ℝ) 2 ∧
      1 - ⟪n, OAI.RVM.velocity p⟫ ∈ Icc (((2⁻¹ : ℝ) ^ k 1) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 1) ^ 2)} =
    OAI.RVM.cBMS (OAI.RVM.rCB T w k) n (OAI.RVM.velocity a) := by
  ext p
  simp only [Set.mem_setOf_eq, OAI.RVM.cBMS, OAI.RVM.rCB,
    OAI.RVM.cRep, OAI.RVM.dot_eq_inner, qp_div_mem_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, one_sub_dot_vel_mem a p⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

lemma chi_of_true {p : Prop} (hp : p) (x : ℝ≥0∞) :
    ({ u₀ : ℕ | p }).indicator (fun _ => x) 0 = x :=
  Set.indicator_of_mem (s := { u₀ : ℕ | p }) (a := 0) hp _

lemma chi_of_false {p : Prop} (hp : ¬p) (x : ℝ≥0∞) :
    ({ u₀ : ℕ | p }).indicator (fun _ => x) 0 = 0 :=
  Set.indicator_of_notMem (s := { u₀ : ℕ | p }) (a := 0) hp _

lemma physicalBin_lintegral_eq_iterated {V : ℝ → Vec} (hV : Measurable V)
    (B : OAI.RVM.ClosedConeBin) {a b : ℝ}
    (hband : ∀ t ∈ Icc a b, OAI.RVM.q (V t) ∈ Icc B.wmin B.wmax)
    {g : OAI.RVM.ConeCoordinate → ℝ≥0∞}
    (hg_ind : Measurable ((OAI.RVM.pBB V B (Icc a b)).indicator g)) :
    (∫⁻ z, g z ∂OAI.RVM.pBM V B (Icc a b)) =
      ∫⁻ t in Icc a b, ∫⁻ u in Icc 0 t, ∫⁻ n : OAI.RVM.Sphere,
        ({ u₀ : ℕ | t - u ∈ Icc B.rmin B.rmax ∧
          1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax }).indicator
          (fun _ => g (t, u, n)) 0 ∂OAI.RVM.sphM := by
  have hbase := OAI.RVM.measurableSet_physicalBinBase hV B (measurableSet_Icc : MeasurableSet (Icc a b))
  unfold OAI.RVM.pBM
  rw [← lintegral_indicator hbase, lintegral_prod _ hg_ind.aemeasurable]
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr; intro t
  have hm : Measurable (fun p : ℝ × OAI.RVM.Sphere =>
      (OAI.RVM.pBB V B (Icc a b)).indicator g (t, p)) :=
    hg_ind.comp (measurable_const.prodMk measurable_id)
  by_cases ht : t ∈ Icc a b
  · rw [Set.indicator_of_mem ht, lintegral_prod _ hm.aemeasurable, ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr; intro u
    by_cases hu : u ∈ Icc 0 t
    · rw [Set.indicator_of_mem hu]
      apply lintegral_congr; intro n
      have hiff : (t, u, n) ∈ OAI.RVM.pBB V B (Icc a b) ↔
          t - u ∈ Icc B.rmin B.rmax ∧ 1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax := by
        simp only [OAI.RVM.pBB, Set.mem_setOf_eq, OAI.RVM.dot_eq_inner]
        exact ⟨fun h => ⟨h.2.2.1, h.2.2.2.2⟩, fun ⟨hr, hD⟩ => ⟨ht, hu, hr, hband t ht, hD⟩⟩
      by_cases hc : t - u ∈ Icc B.rmin B.rmax ∧ 1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax
      · rw [Set.indicator_of_mem (hiff.mpr hc), chi_of_true hc]
      · rw [Set.indicator_of_notMem (fun h => hc (hiff.mp h)), chi_of_false hc]
    · rw [Set.indicator_of_notMem hu]
      apply lintegral_eq_zero_of_ae_eq_zero; apply ae_of_all; intro n
      exact Set.indicator_of_notMem (fun hz => hu hz.2.1) _
  · rw [Set.indicator_of_notMem ht]
    apply lintegral_eq_zero_of_ae_eq_zero; apply ae_of_all; intro p
    exact Set.indicator_of_notMem (fun hz => ht hz.1) _

lemma measurable_ind_of_eqOn {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Zero β]
    {S : Set α} (hS : MeasurableSet S) {g g' : α → β}
    (hg' : Measurable g') (heq : ∀ z ∈ S, g z = g' z) :
    Measurable (S.indicator g) := by
  have hind : S.indicator g = S.indicator g' := by
    ext z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, heq z hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  rw [hind]
  exact hg'.indicator hS

lemma measurable_clamped_binDensity {s : OAI.RVM.Solution} {T : ℝ}
    (hs : OAI.RVM.TransportPrefix s T) (hT : 0 ≤ T)
    {X V : ℝ → Vec} (hX : Measurable X) (hV : Measurable V)
    (B : OAI.RVM.ClosedConeBin) :
    Measurable (fun z : OAI.RVM.ConeCoordinate =>
      ∫⁻ v in OAI.RVM.cBMS B z.2.2.1 (OAI.RVM.velocity (V z.1)),
        ENNReal.ofReal (s.f (OAI.RVM.pCl T z.2.1,
          (X z.1 - (z.1 - z.2.1) • z.2.2.1, v)))) := by
  let H : Set (OAI.RVM.ConeCoordinate × Vec) :=
    {p | p.2 ∈ OAI.RVM.cBMS B p.1.2.2.1 (OAI.RVM.velocity (V p.1.1))}
  have ht : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => p.1.1) :=
    measurable_fst.comp measurable_fst
  have hu : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => p.1.2.1) :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hn : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => p.1.2.2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hv : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => OAI.RVM.velocity p.2) :=
    (OAI.RVM.contDiff_velocity (k := 0)).continuous.measurable.comp measurable_snd
  have ha : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => OAI.RVM.velocity (V p.1.1)) :=
    (OAI.RVM.contDiff_velocity (k := 0)).continuous.measurable.comp (hV.comp ht)
  have hH : MeasurableSet H :=
    (measurableSet_Icc.preimage ((OAI.RVM.contDiff_q (k := 0)).continuous.measurable.comp measurable_snd)).inter
      ((measurableSet_Icc.preimage (measurable_const.sub (OAI.RVM.continuous_dot.measurable.comp (hn.prodMk hv)))).inter
        (measurableSet_Icc.preimage (measurable_const.sub (OAI.RVM.continuous_dot.measurable.comp (ha.prodMk hv)))))
  have hf_cl : Continuous (fun q : ℝ × Phase => s.f (OAI.RVM.pCl T q.1, q.2)) :=
    hs.f_smooth.continuousOn.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      (fun q => ⟨OAI.RVM.prefixClamp_mem hT q.1, trivial⟩)
  have harg : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec =>
      (p.1.2.1, (X p.1.1 - (p.1.1 - p.1.2.1) • p.1.2.2.1, p.2))) :=
    hu.prodMk (((hX.comp ht).sub ((ht.sub hu).smul hn)).prodMk measurable_snd)
  have hm := ((hf_cl.measurable.comp harg).ennreal_ofReal.indicator hH).lintegral_prod_right' (ν := (volume : Measure Vec))
  convert hm using 1
  ext z
  rw [← lintegral_indicator (OAI.RVM.measurableSet_coneBinMomentumSet B _ _)]
  rfl

lemma nested_chi_mul {P_red P_ra P_sub : Prop} (w Pint : ℝ≥0∞) :
    ({ _u : ℕ | P_red ∧ P_ra }).indicator
      (fun _ => ({ _u : ℕ | P_sub }).indicator (fun _ => w) 0 * Pint) 0 =
    ({ _u : ℕ | (P_red ∧ P_sub) ∧ P_ra }).indicator (fun _ => w * Pint) 0 := by
  by_cases hsub : P_sub
  · rw [chi_of_true hsub]
    by_cases h1 : P_red ∧ P_ra
    · rw [chi_of_true h1, chi_of_true ⟨⟨h1.1, hsub⟩, h1.2⟩]
    · rw [chi_of_false h1, chi_of_false (fun h => h1 ⟨h.1.1, h.2⟩)]
  · rw [chi_of_false hsub, zero_mul]
    have hnot : ¬((P_red ∧ P_sub) ∧ P_ra) := fun h => hsub h.1.2
    rw [chi_of_false hnot]
    by_cases h1 : P_red ∧ P_ra
    · rw [chi_of_true h1]
    · rw [chi_of_false h1]

lemma chi_bin_congr {P₁ P₂ : Prop} (hP : P₁ ↔ P₂) {v₁ v₂ : ℝ≥0∞} (hv : v₁ = v₂) :
    ({ _u : ℕ | P₁ }).indicator (fun _ => v₁) 0 =
    ({ _u : ℕ | P₂ }).indicator (fun _ => v₂) 0 := by
  by_cases h1 : P₁
  · rw [chi_of_true h1, chi_of_true (hP.mp h1), hv]
  · rw [chi_of_false h1, chi_of_false (fun h2 => h1 (hP.mpr h2))]

lemma chi_nested_congr {P_c P_sub P_ra P_outer : Prop}
    (hP : P_c ∧ P_ra ↔ P_outer) {w₁ w₂ I₁ I₂ : ℝ≥0∞}
    (hw : ({ _u : ℕ | P_sub }).indicator (fun _ => w₁) 0 = w₂) (hI : I₁ = I₂) :
    ({ _u : ℕ | (P_c ∧ P_sub) ∧ P_ra }).indicator (fun _ => w₁ * I₁) 0 =
    ({ _u : ℕ | P_outer }).indicator (fun _ => w₂ * I₂) 0 := by
  rw [← hw, ← hI, ← nested_chi_mul]
  exact chi_bin_congr hP rfl

lemma repBin_weighted_cost_eq {s : OAI.RVM.Solution} {T : ℝ}
    (hs : OAI.RVM.TransportPrefix s T) (hT : 0 ≤ T)
    (Z : ℝ → Phase) (K : ℝ → Vec) (hK_c : ContinuousOn K (Icc 0 T))
    (hZ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (OAI.RVM.velocity (Z t).2, K t) (Icc 0 T) t)
    {a b w : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (hZ_bd : ∀ t ∈ Icc a b, OAI.RVM.q (Z t).2 ∈ Icc (w / 8) (8 * w))
    (k : Fin 4 → ℕ) {S_idx : Set (Fin 4 → ℕ)} {P_red : Prop} (hP : k ∈ S_idx ↔ P_red)
    {cost_fn : (Fin 4 → ℕ) → ℝ≥0∞}
    (c_k : ℝ)
    (w_z : OAI.RVM.ConeCoordinate → ℝ≥0∞) (hw_z : Measurable w_z)
    (w_red : ℝ → ℝ → OAI.RVM.Sphere → ℝ≥0∞)
    (hw_eq : ∀ t ∈ Icc a b, ∀ u ∈ Icc 0 t, ∀ n : OAI.RVM.Sphere,
      ENNReal.ofReal c_k * w_z (t, u, n) = w_red t u n)
    (hcost : cost_fn k =
      let zX := mk_receiverCurve Z K hK_c hZ_ode
      let X := fun t => (OAI.RVM.pCrv T zX t).1
      let V := fun t => (OAI.RVM.pCrv T zX t).2
      let B := OAI.RVM.rCB T w k
      ENNReal.ofReal c_k * ∫⁻ z, w_z z * OAI.RVM.pBD s X V B z.1 z.2.1 z.2.2
        ∂OAI.RVM.pBM V B (Icc a b) := by rfl) :
    S_idx.indicator cost_fn k =
    ∫⁻ t in Icc a b, ∫⁻ u in Icc 0 t, ∫⁻ n : OAI.RVM.Sphere,
      ({ _u : ℕ | P_red ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2) }).indicator
        (fun _ => w_red t u n *
          ∫⁻ p in {p | OAI.RVM.q p / 2 ^ k 0 ∈ Icc (2⁻¹ : ℝ) 2 ∧
            1 - ⟪n.1, OAI.RVM.velocity p⟫ ∈
              Icc (((2⁻¹ : ℝ) ^ k 1) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 1) ^ 2)},
            ENNReal.ofReal (s.f (u, ((Z t).1 - (t - u) • n.1, p)))) 0 ∂OAI.RVM.sphM := by
  let zX := mk_receiverCurve Z K hK_c hZ_ode
  let X := fun t => (OAI.RVM.pCrv T zX t).1
  let V := fun t => (OAI.RVM.pCrv T zX t).2
  let B := OAI.RVM.rCB T w k
  have hcont := zX.continuous_prefixCurve hT
  have hX : Measurable X := hcont.fst.measurable
  have hV : Measurable V := hcont.snd.measurable
  have hband : ∀ t ∈ Icc a b, OAI.RVM.q (V t) ∈ Icc B.wmin B.wmax := by
    intro t ht
    dsimp only [V, B, OAI.RVM.rCB, OAI.RVM.pCrv]
    rw [OAI.RVM.prefixClamp_eq ⟨ha.trans ht.1, ht.2.trans hb⟩]
    exact hZ_bd t ht
  by_cases hk : k ∈ S_idx
  · have hPr : P_red := hP.mp hk
    rw [Set.indicator_of_mem hk, hcost]
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hbase := OAI.RVM.measurableSet_physicalBinBase hV B (measurableSet_Icc : MeasurableSet (Icc a b))
    have hg_ind : Measurable ((OAI.RVM.pBB V B (Icc a b)).indicator
        (fun z => ENNReal.ofReal c_k * (w_z z * OAI.RVM.pBD s X V B z.1 z.2.1 z.2.2))) := by
      refine measurable_ind_of_eqOn hbase
        (((measurable_const : Measurable (fun _ : OAI.RVM.ConeCoordinate => ENNReal.ofReal c_k)).mul
          (hw_z.mul (measurable_clamped_binDensity hs hT hX hV B)))) ?_
      intro z hz
      have huT : z.2.1 ∈ Icc 0 T := ⟨hz.2.1.1, hz.2.1.2.trans (hz.1.2.trans hb)⟩
      simp only [OAI.RVM.pBD, Pi.mul_apply, OAI.RVM.prefixClamp_eq huT]
    rw [physicalBin_lintegral_eq_iterated hV B hband hg_ind]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    refine lintegral_congr fun n => ?_
    have htT : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hXt : X t = (Z t).1 := by dsimp only [X, zX, mk_receiverCurve, OAI.RVM.pCrv]; rw [OAI.RVM.prefixClamp_eq htT]
    have hVt : V t = (Z t).2 := by dsimp only [V, zX, mk_receiverCurve, OAI.RVM.pCrv]; rw [OAI.RVM.prefixClamp_eq htT]
    have hRpos : 0 < max 1 T * (2⁻¹ : ℝ) ^ k 3 :=
      mul_pos (lt_max_of_lt_left zero_lt_one) (by positivity)
    have hrad_iff : t - u ∈ Icc B.rmin B.rmax ↔
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 := by
      rw [rad_div_mem_iff hRpos]
      dsimp only [B, OAI.RVM.rCB, OAI.RVM.cRep]
      have h2 : 2 * (max 1 T * (2⁻¹ : ℝ) ^ k 3) = 2 * max 1 T * (2⁻¹ : ℝ) ^ k 3 := by ring
      rw [h2]
    have hD_iff : 1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax ↔
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2) := by
      rw [hVt]; rfl
    by_cases hc : (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)
    · have hcB : t - u ∈ Icc B.rmin B.rmax ∧
          1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax :=
        ⟨hrad_iff.mpr hc.1, hD_iff.mpr hc.2⟩
      rw [chi_of_true hcB, chi_of_true ⟨hPr, hc⟩, ← mul_assoc, hw_eq t ht u hu n]
      congr 1
      dsimp only [OAI.RVM.pBD]
      rw [hXt, hVt, ← repBin_momentumSet_eq T w k n.1 (Z t).2]
    · have hcB : ¬(t - u ∈ Icc B.rmin B.rmax ∧
          1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax) :=
        fun h => hc ⟨hrad_iff.mp h.1, hD_iff.mp h.2⟩
      rw [chi_of_false hcB, chi_of_false (fun h => hc h.2)]
  · have hnPr : ¬P_red := fun h => hk (hP.mpr h)
    rw [Set.indicator_of_notMem hk]
    symm
    have hnot : ∀ t u (n : OAI.RVM.Sphere), ¬(P_red ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) :=
      fun _ _ _ h => hnPr h.1
    simp_rw [chi_of_false (hnot _ _ _)]
    simp only [lintegral_zero]

lemma improvedWindow_iff_minmax {P p w φ : ℝ} (hp : 0 < p) (hw : 0 < w) :
    (P ^ (0.7 : ℝ) ≤ min p w ∧ φ ∈ Icc ((min p w) ^ (-0.49 : ℝ)) ((max p w) ^ (-0.16 : ℝ))) ↔
      OAI.RVM.ImprovedWindow P p w φ := by
  have he1 : (0.7 : ℝ) = 7 / 10 := by norm_num
  have he2 : (-0.49 : ℝ) = -49 / 100 := by norm_num
  have he3 : (-0.16 : ℝ) = -16 / 100 := by norm_num
  rw [he1, he2, he3, Set.mem_Icc, le_min_iff]
  unfold OAI.RVM.ImprovedWindow
  rcases le_total p w with hpw | hwp
  · rw [min_eq_left hpw, max_eq_right hpw]
    have hlo : w ^ (-49 / 100 : ℝ) ≤ p ^ (-49 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hp hpw (by norm_num)
    have hhi : w ^ (-16 / 100 : ℝ) ≤ p ^ (-16 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hp hpw (by norm_num)
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, h3, h4.trans hhi, hlo.trans h3, h4⟩,
      fun ⟨h1, h2, h3, _, _, h6⟩ => ⟨⟨h1, h2⟩, h3, h6⟩⟩
  · rw [min_eq_right hwp, max_eq_left hwp]
    have hlo : p ^ (-49 / 100 : ℝ) ≤ w ^ (-49 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hw hwp (by norm_num)
    have hhi : p ^ (-16 / 100 : ℝ) ≤ w ^ (-16 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hw hwp (by norm_num)
    exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨h1, h2, hlo.trans h3, h4, h3, h4.trans hhi⟩,
      fun ⟨h1, h2, _, h4, h5, _⟩ => ⟨⟨h1, h2⟩, h5, h4⟩⟩

lemma min_ite_min_ite {α : Type*} [LinearOrder α] (P₁ P₂ : Prop) [Decidable P₁] [Decidable P₂] (m a b : α) :
    min (if P₁ then min m a else m) (if P₂ then min m b else m) =
      min m (min (if P₁ then a else m) (if P₂ then b else m)) := by
  by_cases h1 : P₁ <;> by_cases h2 : P₂
  · rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, min_assoc m a,
      ← min_assoc a m b, min_comm a m, min_assoc m a b, ← min_assoc m m, min_self]
  · rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, min_comm (min m a) m, min_comm a m]
  · rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2]
  · simp only [if_neg h1, if_neg h2, min_self]

lemma mul_pureOccupationEnvelope_eq {P M A p w φ h I : ℝ}
    (hP : 0 < P) (hp : 0 < p) (hw : 0 < w) :
    let r₀ := min p w
    let m := max I h
    let L := Real.log (2 + P)
    p * OAI.RVM.pureOccupationEnvelope P 512 16384 M A p w φ h I =
      min m (min
        (if 512 < r₀ * φ then h * max 1 (m * (16384 * P / r₀ * (M / φ + Real.sqrt (A * L / φ))) ^ 2) else m)
        (if P ^ (0.7 : ℝ) ≤ r₀ ∧ φ ∈ Icc (r₀ ^ (-0.49 : ℝ)) ((max p w) ^ (-0.16 : ℝ)) then
          h * φ ^ (-1.16 : ℝ) * max 1 (m * (P / r₀) ^ 2) else m)) := by
  classical
  intro r₀ m L
  have hr0 : 0 < r₀ := lt_min hp hw
  have hc1 : (512 / min p w < φ) ↔ (512 < r₀ * φ) := by dsimp only [r₀]; rw [div_lt_iff₀ hr0, mul_comm φ (min p w)]
  have hc2 := (improvedWindow_iff_minmax (P := P) (φ := φ) hp hw).symm
  have he116 : (-1.16 : ℝ) = -29 / 25 := by norm_num
  unfold OAI.RVM.pureOccupationEnvelope
  dsimp only
  have hsl : max (I / OAI.RVM.stabilityLength P 16384 M A p w φ)
      (h / OAI.RVM.stabilityLength P 16384 M A p w φ) =
      m * (16384 * P / r₀ * (M / φ + Real.sqrt (A * L / φ))) ^ 2 := by
    rw [OAI.RVM.div_stabilityLength, OAI.RVM.div_stabilityLength,
      ← max_mul_of_nonneg _ _ (sq_nonneg _)]
    dsimp only [m, r₀, L, OAI.RVM.stabilityRate]
    congr 2; ring
  have hrl : max (I / (min p w / P) ^ 2) (h / (min p w / P) ^ 2) = m * (P / r₀) ^ 2 := by
    have heq : (P / r₀) ^ 2 = ((min p w / P) ^ 2)⁻¹ := by dsimp only [r₀]; rw [← inv_pow, inv_div]
    rw [heq, div_eq_mul_inv I, div_eq_mul_inv h, ← max_mul_of_nonneg _ _ (inv_nonneg.mpr (sq_nonneg _))]
  rw [hsl, hrl, ← he116, mul_min_of_nonneg _ _ hp.le]
  have h1 : p * (if 512 / min p w < φ then min (max I h / p) ((h / p) * max 1 (m * (16384 * P / r₀ * (M / φ + Real.sqrt (A * L / φ))) ^ 2)) else max I h / p) =
      if 512 < r₀ * φ then min m (h * max 1 (m * (16384 * P / r₀ * (M / φ + Real.sqrt (A * L / φ))) ^ 2)) else m := by
    by_cases hcond : 512 < r₀ * φ
    · have hc' : 512 / min p w < φ := hc1.mpr hcond
      rw [if_pos hc', if_pos hcond, mul_min_of_nonneg _ _ hp.le]
      congr 1
      · exact mul_div_cancel₀ m hp.ne'
      · field_simp
    · have hc' : ¬(512 / min p w < φ) := fun h => hcond (hc1.mp h)
      rw [if_neg hc', if_neg hcond]
      exact mul_div_cancel₀ m hp.ne'
  have h2 : p * (if OAI.RVM.ImprovedWindow P p w φ then min (max I h / p) ((h / p) * φ ^ (-1.16 : ℝ) * max 1 (m * (P / r₀) ^ 2)) else max I h / p) =
      if P ^ (0.7 : ℝ) ≤ r₀ ∧ φ ∈ Icc (r₀ ^ (-0.49 : ℝ)) ((max p w) ^ (-0.16 : ℝ)) then
        min m (h * φ ^ (-1.16 : ℝ) * max 1 (m * (P / r₀) ^ 2)) else m := by
    by_cases hcond : P ^ (0.7 : ℝ) ≤ r₀ ∧ φ ∈ Icc (r₀ ^ (-0.49 : ℝ)) ((max p w) ^ (-0.16 : ℝ))
    · have hc' : OAI.RVM.ImprovedWindow P p w φ := hc2.mpr hcond
      rw [if_pos hc', if_pos hcond, mul_min_of_nonneg _ _ hp.le]
      congr 1
      · exact mul_div_cancel₀ m hp.ne'
      · field_simp
    · have hc' : ¬OAI.RVM.ImprovedWindow P p w φ := fun h => hcond (hc2.mp h)
      rw [if_neg hc', if_neg hcond]
      exact mul_div_cancel₀ m hp.ne'
  rw [h1, h2]
  exact min_ite_min_ite _ _ m _ _

lemma sel_iff_representativeSelected {P M A w I : ℝ} (hP : 0 < P) (hw : 0 < w) (k : Fin 4 → ℕ) :
    (let p := (64 : ℝ) * 2 ^ k 0; let θ := (2⁻¹ : ℝ) ^ k 1; let φ := (2⁻¹ : ℝ) ^ k 2; let h := (2⁻¹ : ℝ) ^ k 3
     let r₀ := min p w; let m := max I h; let L := Real.log (2 + P)
     P * Real.sqrt I * (φ * h / (P * θ)) ^ (1e-5 : ℝ) <
       min (I * Real.sqrt h * p ^ 2 * φ ^ 2)
         (Real.sqrt I * Real.sqrt (min m (min
           (if 512 < r₀ * φ then h * max 1 (m * (16384 * P / r₀ * (M / φ + Real.sqrt (A * L / φ))) ^ 2) else m)
           (if P ^ (0.7 : ℝ) ≤ r₀ ∧ φ ∈ Icc (r₀ ^ (-0.49 : ℝ)) ((max p w) ^ (-0.16 : ℝ)) then
             h * φ ^ (-1.16 : ℝ) * max 1 (m * (P / r₀) ^ 2) else m))) / (θ * h))) ↔
      OAI.RVM.representativeSelected P M A w I k := by
  dsimp only [OAI.RVM.representativeSelected, OAI.RVM.sRep, OAI.RVM.cRep]
  have hp : 0 < (64 : ℝ) * 2 ^ k 0 := by positivity
  have hθ : 0 < (2⁻¹ : ℝ) ^ k 1 := by positivity
  have hφ : 0 < (2⁻¹ : ℝ) ^ k 2 := by positivity
  have hh : 0 < (2⁻¹ : ℝ) ^ k 3 := by positivity
  rw [← mul_pureOccupationEnvelope_eq hP hp hw]
  have hsw : ((2⁻¹ : ℝ) ^ k 2 * (2⁻¹ : ℝ) ^ k 3 / (P * (2⁻¹ : ℝ) ^ k 1)) ^ (1e-5 : ℝ) =
      OAI.RVM.selectionWeight P ((2⁻¹ : ℝ) ^ k 1) ((2⁻¹ : ℝ) ^ k 2) ((2⁻¹ : ℝ) ^ k 3) := by
    unfold OAI.RVM.selectionWeight
    have he5 : (1e-5 : ℝ) = 1 / 100000 := by norm_num
    have hne : (-1 / 100000 : ℝ) = -(1 / 100000 : ℝ) := by norm_num
    rw [he5, hne, Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hφ.le hh.le, div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
    ring
  rw [hsw]

lemma mk_good_ep {f : Density} {E B : Field} {T V : ℝ} (hV : 0 ≤ V)
    (htp : OAI.RVM.TransportPrefix ⟨f, E, B, V⟩ T)
    (hen : ∀ t ∈ Icc 0 T, ∀ x : Vec,
      (∫⁻ z : Phase, ENNReal.ofReal (OAI.RVM.q z.2 * f (t, z))) +
      (∫⁻ u in Icc 0 t, ∫⁻ n : OAI.RVM.Sphere,
        ENNReal.ofReal ((t - u) ^ 2 *
          (‖E (u, x - (t - u) • n.1) + cross n.1 (B (u, x - (t - u) • n.1))‖ +
            |⟪n.1, B (u, x - (t - u) • n.1)⟫|) ^ 2) ∂OAI.RVM.sphM) ≤
      ENNReal.ofReal V) :
    OAI.RVM.EnergyPrefix ⟨f, E, B, V⟩ T := by
  refine ⟨htp, hV, ?_, ?_⟩
  · intro t ht
    exact le_self_add.trans (hen t ht 0)
  · intro t ht x
    refine (le_trans ?_ (le_add_self.trans (hen t ht x))).trans
      (ENNReal.ofReal_le_ofReal (by linarith))
    dsimp only [OAI.RVM.gFCM, OAI.RVM.goodField]
    simp_rw [OAI.RVM.dot_eq_inner]
    exact le_rfl

lemma mk_ok_zX {T M A P C₀ : ℝ} (Z : ℝ → Phase) (K : ℝ → Vec)
    (hK_c : ContinuousOn K (Icc 0 T))
    (hZ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (OAI.RVM.velocity (Z t).2, K t) (Icc 0 T) t)
    (hZ_P : ∀ t ∈ Icc 0 T, OAI.RVM.q (Z t).2 ≤ P)
    (hokZ : ∀ (n : ℕ) x y,
      let u := Prod.snd ∘ Z; let w : ℝ := 2 ^ n
      0 ≤ x → x ≤ y → y ≤ T →
      (∀ t ∈ Icc x y, OAI.RVM.q (u t) ∈ Icc (w / 8) (8 * w)) →
      ‖u y - u x‖ ≤ M * P * Real.sqrt (y - x) + A * (y - x) * P ^ 2 * Real.log (2 + P) / w ∧
      ∀ δ, y - x ≤ (w / P) ^ 2 → w ∈ Icc (P ^ (3 / 5 : ℝ)) P → δ ∈ Icc (w ^ (-3 / 5 : ℝ)) 1 →
        ∃ N : ℕ, ∃ τ, ↑N ≤ C₀ * (Real.log (2 + P)) ^ 6 / δ ∧ τ 0 = x ∧ τ N = y ∧
          StrictMonoOn τ (Iic N) ∧ ∀ m < N, ∀ t ∈ Icc (τ m) (τ (m + 1)),
            ‖‖u t‖⁻¹ • u t - ‖u (τ m)‖⁻¹ • u (τ m)‖ ≤ δ) :
    OAI.RVM.OkBootstrap (fun t => ((mk_receiverCurve Z K hK_c hZ_ode) t).2)
      T M A P (Real.log (2 + P)) C₀ := by
  refine ⟨?_, hZ_P, ?_⟩
  · intro n x y hx0 hxy hyT hbd
    exact le_of_le_of_eq ((hokZ n x y hx0 hxy hyT hbd).1) (by ring)
  · intro k x y δ hx0 hxy hyT hbd hlen hwP1 hwP2 hδ1 hδ2
    obtain ⟨N, τ, hN, h0, hNy, hstr, hctrl⟩ :=
      (hokZ k x y hx0 hxy hyT hbd).2 δ hlen ⟨hwP1, hwP2⟩ ⟨hδ1, hδ2⟩
    exact ⟨⟨N, τ, h0, hNy, hstr, hctrl⟩, hN⟩

lemma mk_ok_flow {g : Phase → ℝ} {s_sol : OAI.RVM.Solution} {T M A P C₀ : ℝ}
    (hdat : OAI.RVM.Admissible ⟨g, s_sol.E_cap⟩)
    (F : OAI.RVM.PhaseFlowOn s_sol.E s_sol.B T)
    (hscp : OAI.RVM.SmoothClassicalPrefix ⟨g, s_sol.E_cap⟩ s_sol T)
    (hT : 0 ≤ T) (G : Phase → ℝ → Phase)
    (hFG : ∀ y, EqOn (F.flow y) (G y) (Icc 0 T))
    (hphys : ∀ t ∈ Icc 0 T, ∀ y : Phase, s_sol.f (t, y) ≠ 0 → 1024 * OAI.RVM.q y.2 ≤ P)
    (hf_tr : ∀ y, ∀ t ∈ Icc 0 T, s_sol.f (t, G y t) = g y)
    (hokG : ∀ z ∈ tsupport g, ∀ (n : ℕ) x y,
      let u := Prod.snd ∘ G z; let w : ℝ := 2 ^ n
      0 ≤ x → x ≤ y → y ≤ T →
      (∀ t ∈ Icc x y, OAI.RVM.q (u t) ∈ Icc (w / 8) (8 * w)) →
      ‖u y - u x‖ ≤ M * P * Real.sqrt (y - x) + A * (y - x) * P ^ 2 * Real.log (2 + P) / w ∧
      ∀ δ, y - x ≤ (w / P) ^ 2 → w ∈ Icc (P ^ (3 / 5 : ℝ)) P → δ ∈ Icc (w ^ (-3 / 5 : ℝ)) 1 →
        ∃ N : ℕ, ∃ τ, ↑N ≤ C₀ * (Real.log (2 + P)) ^ 6 / δ ∧ τ 0 = x ∧ τ N = y ∧
          StrictMonoOn τ (Iic N) ∧ ∀ m < N, ∀ t ∈ Icc (τ m) (τ (m + 1)),
            ‖‖u t‖⁻¹ • u t - ‖u (τ m)‖⁻¹ • u (τ m)‖ ≤ δ) :
    ∀ z ∈ tsupport g, OAI.RVM.OkBootstrap (fun t => (F.flow z t).2)
      T M A P (Real.log (2 + P)) C₀ := by
  have hsrc : ∀ z, s_sol.f (0, z) ≠ 0 → ∀ r ∈ Icc 0 T, OAI.RVM.q (F.flow z r).2 ≤ P := by
    intro z hz0 r hr
    have hfz : s_sol.f (r, F.flow z r) ≠ 0 := by
      have h0 : s_sol.f (0, z) = g z := hscp.initial_f z
      rw [hFG z hr, hf_tr z r hr, ← h0]
      exact hz0
    have h1024 := hphys r hr (F.flow z r) hfz
    have hq0 := OAI.RVM.q_pos (F.flow z r).2
    linarith
  let _ := hdat
  intro z hz
  refine ⟨?_, fun r hr => F.momentum_le_on_initial_tsupport hscp hT hsrc hz hr, ?_⟩
  · intro n x y hx0 hxy hyT hbd
    have hsub : Icc x y ⊆ Icc 0 T := Icc_subset_Icc hx0 hyT
    have hbdG : ∀ t ∈ Icc x y, OAI.RVM.q (G z t).2 ∈ Icc ((2 : ℝ) ^ n / 8) (8 * (2 : ℝ) ^ n) := by
      intro t ht; rw [← congrArg Prod.snd (hFG z (hsub ht))]; exact hbd t ht
    have hb := (hokG z hz n x y hx0 hxy hyT hbdG).1
    dsimp only [Function.comp_apply] at hb ⊢
    rw [congrArg Prod.snd (hFG z (hsub ⟨le_rfl, hxy⟩)),
      congrArg Prod.snd (hFG z (hsub ⟨hxy, le_rfl⟩))]
    exact le_of_le_of_eq hb (by ring)
  · intro k x y δ hx0 hxy hyT hbd hlen hwP1 hwP2 hδ1 hδ2
    have hsub : Icc x y ⊆ Icc 0 T := Icc_subset_Icc hx0 hyT
    have hbdG : ∀ t ∈ Icc x y, OAI.RVM.q (G z t).2 ∈ Icc ((2 : ℝ) ^ k / 8) (8 * (2 : ℝ) ^ k) := by
      intro t ht; rw [← congrArg Prod.snd (hFG z (hsub ht))]; exact hbd t ht
    obtain ⟨N, τ, hN, h0, hNy, hstr, hctrl⟩ :=
      (hokG z hz k x y hx0 hxy hyT hbdG).2 δ hlen ⟨hwP1, hwP2⟩ ⟨hδ1, hδ2⟩
    refine ⟨⟨N, τ, h0, hNy, hstr, ?_⟩, hN⟩
    intro m hm t ht
    have hcell : Icc (τ m) (τ (m + 1)) ⊆ Icc x y := by
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← h0]; exact (hstr.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.zero_le m)).trans hr.1
      · rw [← hNy]; exact hr.2.trans (hstr.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega))
    have ht_eq : (F.flow z t).2 = (G z t).2 := congrArg Prod.snd (hFG z (hsub (hcell ht)))
    have hm_eq : (F.flow z (τ m)).2 = (G z (τ m)).2 :=
      congrArg Prod.snd (hFG z (hsub (hcell ⟨le_rfl, (hstr.monotoneOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ m))⟩)))
    dsimp only [OAI.RVM.momentumDirection]
    rw [ht_eq, hm_eq]
    exact hctrl m hm t ht

set_option maxHeartbeats 2000000 in
lemma leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro g V H hg_sm hg_cp hg_nn hV s q v d μ e c o γ χ
  let dat : OAI.RVM.Datum := ⟨g, V⟩
  have hdat : OAI.RVM.Admissible dat := ⟨hg_sm, hg_cp, hg_nn, hV⟩
  obtain ⟨Cg, hCg, hgood⟩ := OAI.RVM.Admissible.unselected_good_uniform hdat H
  refine ⟨Cg, hCg, ?_⟩
  intro M hM A hA C₀ hC₀
  filter_upwards [hgood M A C₀ (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hA) hC₀,
    eventually_ge_atTop (3 : ℝ)] with P hgoodP hP3
  intro f E B T G Z K hTpos hTH J L Γ R hG0 hfEB hK_c hen ok hZ_P hokZ hokG
    a b I w ha0 hab hbT hI0 hba hw1 hwP hIP hZ_bd
  obtain ⟨hP1, _hL1⟩ := hP1_hL1_of_hP3 hP3
  obtain ⟨hf_sm, hE_sm, hB_sm⟩ := split_contDiff_fEB hfEB
  have hE2 : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ univ) := hE_sm.of_le (by decide)
  have hB2 : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ univ) := hB_sm.of_le (by decide)
  obtain ⟨F⟩ := OAI.RVM.exists_phaseFlowOn hTpos hE2 hB2
  have hFG := mk_flow_eqOn hTpos.le hE2 hB2 F G hG0 (fun y t ht => ((hen t ht).1 y).2.2)
  let s_sol : OAI.RVM.Solution := ⟨f, E, B, V⟩
  have htp := mk_transportPrefix (V := V) hg_cp hg_nn hTpos.le hf_sm hE_sm hB_sm F G hFG
    (fun y t ht => ((hen t ht).1 y).2.1) (fun y t ht => ((hen t ht).1 y).2.2)
    (fun t ht => (hen t ht).2.1)
  have hep := mk_good_ep hV htp (fun t ht x => (hen t ht).2.2.2 x)
  have hscp : OAI.RVM.SmoothClassicalPrefix dat s_sol T :=
    ⟨hep, fun y => by simpa [hG0 y] using ((hen 0 ⟨le_rfl, hTpos.le⟩).1 y).2.1, rfl⟩
  let zX := mk_receiverCurve Z K hK_c (fun t ht => (hen t ht).2.2.1)
  have hZ_ok := mk_ok_zX Z K hK_c (fun t ht => (hen t ht).2.2.1) hZ_P hokZ
  have hG_ok := mk_ok_flow (s_sol := s_sol) hdat F hscp hTpos.le G hFG
    (fun t ht y hy => ((hen t ht).1 y).1 hy)
    (fun y t ht => ((hen t ht).1 y).2.1) hokG

  let X := fun t => (OAI.RVM.pCrv T zX t).1
  have hX : Measurable X := (zX.continuous_prefixCurve hTpos.le).fst.measurable
  have hm_r : Measurable (fun z : OAI.RVM.ConeCoordinate => ENNReal.ofReal (z.1 - z.2.1)) :=
    (measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal
  have hm_good : Measurable (fun z : OAI.RVM.ConeCoordinate =>
      ENNReal.ofReal (z.1 - z.2.1) * ENNReal.ofReal (OAI.RVM.pCG s_sol T X z)) :=
    hm_r.mul (hep.measurable_prefixConeGood hTpos.le hX).ennreal_ofReal

  have hlhs : (∑' k : Fin 4 → ℕ,
      let p := (64 : ℝ) * 2 ^ k 0; let θ := o (k 1); let φ := o (k 2); let h := o (k 3)
      ∫⁻ t in c a b, ∫⁻ u in c 0 t, ∫⁻ n,
        (let r := t - u; let y := (Z t).1 - r • n.1
         χ (p ≤ P ∧ k 2 + 4 ≤ k 1 ∧ k 1 ≤ k 0 + 6 ∧
            ¬(let ρ := min p w; let m := max I h
              P * s I * (φ * h / (P * θ)) ^ (1e-5 : ℝ) <
                min (I * s h * p ^ 2 * φ ^ 2)
                  (s I * s (min m (min
                    (if 512 < ρ * φ then h * max 1 (m * (16384 * P / ρ * (M / φ + s (A * L / φ))) ^ 2) else m)
                    (if P ^ (0.7 : ℝ) ≤ ρ ∧ φ ∈ c (ρ ^ (-0.49 : ℝ)) ((max p w) ^ (-0.16 : ℝ)) then
                      h * φ ^ (-1.16 : ℝ) * max 1 (m * (P / ρ) ^ 2) else m))) / (θ * h))) ∧
            r / (max 1 T * h) ∈ c 2⁻¹ 2 ∧ d n.1 (v (Z t).2) ∈ γ (k 2))
           (e (φ / (p * θ ^ 2) * r * Γ (u, y) n.1) *
            ∫⁻ p in {p | q p / 2 ^ k 0 ∈ c 2⁻¹ 2 ∧ d n.1 (v p) ∈ γ (k 1)}, e (f (u, y, p)))) ∂μ) =
      ∑' k : Fin 4 → ℕ, ({k | k ∈ OAI.RVM.rSS P ∧
        ¬OAI.RVM.representativeSelected P M A w I k}).indicator
        (fun k => OAI.RVM.rGC s_sol F zX w k a b) k := by
    refine tsum_congr fun k => ?_
    have hsel_k := sel_iff_representativeSelected (P := P) (M := M) (A := A) (w := w) (I := I)
      (zero_lt_one.trans_le hP1) (zero_lt_one.trans_le hw1) k
    have hP_iff : (k ∈ {k | k ∈ OAI.RVM.rSS P ∧
        ¬OAI.RVM.representativeSelected P M A w I k}) ↔
        ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 + 4 ≤ k 1 ∧ k 1 ≤ k 0 + 6 ∧
          ¬OAI.RVM.representativeSelected P M A w I k) := by
      simp only [OAI.RVM.rSS, Set.mem_setOf_eq]
      rw [← nat_le_add_six_iff, ← nat_add_four_le_iff]
      dsimp only [OAI.RVM.sRep]
      tauto
    symm
    refine (repBin_weighted_cost_eq htp hTpos.le Z K hK_c (fun t ht => (hen t ht).2.2.1)
      ha0 hbT hZ_bd k hP_iff
      ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0 * ((2⁻¹ : ℝ) ^ k 1) ^ 2))
      (fun z => ENNReal.ofReal (z.1 - z.2.1) * ENNReal.ofReal (OAI.RVM.pCG s_sol T X z))
      hm_good
      (fun t u n => ENNReal.ofReal ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0 * ((2⁻¹ : ℝ) ^ k 1) ^ 2) *
        (t - u) * Γ (u, (Z t).1 - (t - u) • n.1) n.1))
      (fun t ht u hu n => by
        have htT : t ∈ Icc 0 T := ⟨ha0.trans ht.1, ht.2.trans hbT⟩
        have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans htT.2⟩
        have hXt : X t = (Z t).1 := by
          dsimp only [X, zX, mk_receiverCurve, OAI.RVM.pCrv]
          rw [OAI.RVM.prefixClamp_eq htT]
        dsimp only [OAI.RVM.pCG, OAI.RVM.goodField, OAI.RVM.pFld, s_sol, Γ]
        rw [OAI.RVM.prefixClamp_eq huT, OAI.RVM.dot_eq_inner, rvm_cross_eq, hXt,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hu.2),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring)).trans ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ =>
      setLIntegral_congr_fun measurableSet_Icc fun u _ => lintegral_congr fun n => ?_
    dsimp only [χ, o, c, γ, d, v, s, L] at hsel_k ⊢
    rw [hsel_k]
    have hc_a : (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 + 4 ≤ k 1 ∧ k 1 ≤ k 0 + 6 ∧
        ¬OAI.RVM.representativeSelected P M A w I k) ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) ↔
      ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 + 4 ≤ k 1 ∧ k 1 ≤ k 0 + 6 ∧
        ¬OAI.RVM.representativeSelected P M A w I k ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) := by tauto
    exact chi_bin_congr hc_a rfl

  rw [hlhs]
  have hb := hgoodP s_sol T F hscp hTpos.le hTH zX a b I w hZ_ok ha0 hbT hab hI0 hba
    (zero_lt_one.trans_le hw1) hG_ok
  refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  dsimp only [s]
  have hrem_nn : 0 ≤ (M + Real.sqrt A) * I * P ^ 2 * L / w := by positivity
  nlinarith

end
end OMA.Leaf_H4_H2_R1_H2

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := OMA.Leaf_H4_H2_R1_H2.leaf_main
