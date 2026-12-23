import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
structure Solution where
 f:Particle
 E:Field
 B:Field
 E_cap:ℝ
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
def dyadicCut (x:ℝ):ℝ:=1-Real.smoothTransition (x-1)
def dyadicBump (x:ℝ):ℝ:=dyadicCut x-dyadicCut (2*x)
def dyadicFactor (n:ℕ) (x:ℝ):ℝ:=dyadicBump ((2:ℝ)^n*x)
lemma contDiff_dyadicCut:ContDiff ℝ ∞ dyadicCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
lemma contDiff_dyadicBump:ContDiff ℝ ∞ dyadicBump :=
  contDiff_dyadicCut.sub (contDiff_dyadicCut.comp (contDiff_const.mul contDiff_id))
lemma contDiff_dyadicFactor (n:ℕ):ContDiff ℝ ∞ (dyadicFactor n) :=
  contDiff_dyadicBump.comp (contDiff_const.mul contDiff_id)
lemma dyadicCut_one {x:ℝ} (hx:x≤1):dyadicCut x=1:=by
 simp only [dyadicCut,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx),sub_zero]
lemma dyadicCut_zero {x:ℝ} (hx:2≤x):dyadicCut x=0:=by
 rw [dyadicCut,Real.smoothTransition.one_of_one_le (by linarith),sub_self]
lemma dyadicCut_antitone:Antitone dyadicCut:=by
 intro x y hxy
 exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hxy 1)) 1
lemma dyadicCut_nonneg (x:ℝ):0≤ dyadicCut x:=sub_nonneg.mpr (Real.smoothTransition.le_one _)
lemma dyadicCut_le_one (x:ℝ):dyadicCut x≤1:=sub_le_self _ (Real.smoothTransition.nonneg _)
lemma dyadicBump_zero_left {x:ℝ} (hx:x≤1/2):dyadicBump x=0:=by
 rw [dyadicBump,dyadicCut_one (by linarith),dyadicCut_one (by linarith),sub_self]
lemma dyadicBump_zero_right {x:ℝ} (hx:2≤x):dyadicBump x=0:=by
 rw [dyadicBump,dyadicCut_zero hx,dyadicCut_zero (by linarith),sub_self]
lemma dyadicBump_nonneg (x:ℝ):0≤dyadicBump x:=by
  by_cases hx:x≤1/2
  · rw [dyadicBump_zero_left hx]
  · exact sub_nonneg.mpr (dyadicCut_antitone (by linarith:x≤2*x))
lemma dyadicBump_le_one (x:ℝ):dyadicBump x≤1 :=
  (sub_le_self _ (dyadicCut_nonneg _)).trans (dyadicCut_le_one _)
lemma dyadicBump_support:tsupport dyadicBump ⊆ Icc (1/2) 2:=by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · by_contra hn
    exact hx (dyadicBump_zero_left (le_of_lt (lt_of_not_ge hn)))
  · by_contra hn
    exact hx (dyadicBump_zero_right (le_of_lt (lt_of_not_ge hn)))
lemma dyadicFactor_nonneg (n:ℕ) (x:ℝ):0≤dyadicFactor n x:=dyadicBump_nonneg _
lemma dyadicFactor_le_one (n:ℕ) (x:ℝ):dyadicFactor n x≤1:=dyadicBump_le_one _
lemma dyadicFactor_eq (n:ℕ) (x:ℝ):dyadicFactor n x=dyadicCut ((2:ℝ)^n*x)-dyadicCut ((2:ℝ)^(n+1)*x):=by
 simp only [dyadicFactor,dyadicBump,pow_succ]
 congr 2
 ring
lemma sum_dyadicFactor (N:ℕ) (x:ℝ):∑ n ∈ Finset.range N,dyadicFactor n x=dyadicCut x-dyadicCut ((2:ℝ)^N*x):=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [Finset.sum_range_succ,ih,dyadicFactor_eq]; ring
lemma dyadicFactor_zero_large {x:ℝ} {n:ℕ} (hn:2≤(2:ℝ)^n*x):dyadicFactor n x=0:=dyadicBump_zero_right hn
lemma hasDerivAt_dyadicFactor (n:ℕ) (x:ℝ):HasDerivAt (dyadicFactor n) ((2:ℝ)^n*deriv dyadicBump ((2:ℝ)^n*x)) x:=by
  have hh:=((contDiff_dyadicBump.differentiable (by simp)) _).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul ((2:ℝ)^n))
  change HasDerivAt (fun y=>dyadicBump ((2:ℝ)^n*y)) _ x
  simpa only [Function.comp_def,id_eq,mul_one,one_mul,mul_comm] using hh
lemma dyadicFactor_log_derivative_bound:∃ C:ℝ,0≤ C ∧
    ∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C:=by
  have hd:Continuous (deriv dyadicBump):=contDiff_dyadicBump.continuous_deriv (by simp)
  have hcon:Continuous (fun x:ℝ=>x*deriv dyadicBump x):=continuous_id.mul hd
  obtain ⟨C,hC⟩:=(isCompact_Icc.image hcon).isBounded.exists_norm_le
  refine ⟨max 0 C,le_max_left _ _,fun n x=>?_⟩
  rw [(hasDerivAt_dyadicFactor n x).deriv]
  have he:x*((2:ℝ)^n*deriv dyadicBump ((2:ℝ)^n*x)) =
      ((2:ℝ)^n*x)*deriv dyadicBump ((2:ℝ)^n*x):=by ring
  rw [he]
  by_cases hx:(2:ℝ)^n*x ∈ Icc (1/2:ℝ) 2
  · exact (hC _ ⟨(2:ℝ)^n*x,hx,rfl⟩).trans (le_max_right _ _)
  · rw [deriv_of_notMem_tsupport (fun h=>hx (dyadicBump_support h)),mul_zero,abs_zero]
    exact le_max_left _ _
def DyadicBand (n:ℕ) (x:ℝ):Prop:=1/2≤(2:ℝ)^n*x ∧ (2:ℝ)^n*x≤2
lemma dyadicFactor_tsupport {n:ℕ} {x:ℝ} (hx:x ∈ tsupport (dyadicFactor n)):DyadicBand n x:=by
  have hcl:IsClosed {x:ℝ | DyadicBand n x} :=
    (isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
  apply (closure_minimal (s:=(Function.support (dyadicFactor n))) ?_ hcl) hx
  intro y hy
  constructor
  · by_contra hn
    exact hy (dyadicBump_zero_left (le_of_lt (lt_of_not_ge hn)))
  · by_contra hn
    exact hy (dyadicBump_zero_right (le_of_lt (lt_of_not_ge hn)))
lemma dyadicBand_index_le {n m:ℕ} {x:ℝ} (hn:DyadicBand n x) (hm:DyadicBand m x):m≤ n+2:=by
  by_contra hmn
  have hnm:n+3 ≤ m:=by omega
  have hx:0≤ x:=by
    have hp:0<(2:ℝ)^n:=by positivity
    by_contra hh
    have he:=mul_neg_of_pos_of_neg hp (lt_of_not_ge hh)
    linarith [hn.1]
  have he:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hnm) hx
  rw [pow_add] at he
  norm_num at he
  nlinarith [hn.1,hm.2]
lemma dyadicBand_card_le (S:Finset ℕ) {x:ℝ} (hS:∀ n ∈ S,DyadicBand n x):S.card≤5:=by
  classical
  by_cases hs:S.Nonempty
  · obtain ⟨n,hn⟩:=hs
    have hsub:S ⊆ Finset.Icc (n-2) (n+2):=by
      intro m hm
      have hlo:=dyadicBand_index_le (hS m hm) (hS n hn)
      have hhi:=dyadicBand_index_le (hS n hn) (hS m hm)
      exact Finset.mem_Icc.mpr ⟨by omega,hhi⟩
    have hcard:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp
def dyadicMultiFactor {ι:Type*} [Fintype ι] (n:ι → ℕ) (x:ι → ℝ):ℝ :=
 ∏ i,dyadicFactor (n i) (x i)
def dyadicBox (ι : Type*) [Fintype ι] (N:ℕ):Finset (ι → ℕ) :=
  by classical exact Fintype.piFinset (fun _ : ι=>Finset.range N)
lemma dyadicMultiFactor_nonneg {ι:Type*} [Fintype ι] (n:ι→ℕ) (x:ι→ℝ):0≤dyadicMultiFactor n x:=Finset.prod_nonneg (fun _i _=>dyadicFactor_nonneg _ _)
lemma sum_dyadicMultiFactor {ι : Type*} [Fintype ι] (N:ℕ) (x : ι→ℝ):∑ n∈dyadicBox ι N,dyadicMultiFactor n x =
      ∏ i,(dyadicCut (x i)-dyadicCut ((2:ℝ)^N*x i)):=by
  classical
  unfold dyadicBox dyadicMultiFactor
  convert Finset.sum_prod_piFinset (Finset.range N) (fun i n=>dyadicFactor n (x i)) using 1
  simp only [sum_dyadicFactor]
lemma sum_dyadicMultiFactor_eq_one {ι : Type*} [Fintype ι] (N:ℕ) (x : ι→ℝ)
    (hx:∀ i,x i≤1) (hN:∀ i,2≤(2:ℝ)^N*x i):∑ n∈dyadicBox ι N,dyadicMultiFactor n x=1:=by
  rw [sum_dyadicMultiFactor]
  simp only [dyadicCut_one (hx _),dyadicCut_zero (hN _),sub_zero,Finset.prod_const_one]
lemma differentiableAt_dyadicMultiFactor_curve {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,DifferentiableAt ℝ (g i) t) (n : ι→ℕ):DifferentiableAt ℝ (fun r=>dyadicMultiFactor n (fun i=>g i r)) t:=by
  classical
  exact DifferentiableAt.fun_finsetProd (fun i _ =>
    (contDiff_dyadicFactor (n i)).differentiable (by simp) (g i t) |>.comp t (hg i))
lemma dyadicMultiFactor_positive_bands {ι:Type*} [Fintype ι] {n:ι→ℕ} {x:ι→ℝ} (h:0<dyadicMultiFactor n x):∀ i,DyadicBand (n i) (x i):=by
 classical
 intro i
 apply dyadicFactor_tsupport
 apply subset_tsupport
 intro he
 have hz:dyadicMultiFactor n x=0:=Finset.prod_eq_zero (Finset.mem_univ i) he
 linarith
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
lemma dot_add_left (a b c:Vec):dot (a+b) c=dot a c+dot b c:=by
 simp [dot,add_mul,Finset.sum_add_distrib]
lemma dot_sub_left (a b c:Vec):dot (a - b) c=dot a c - dot b c:=by
 simp [dot,sub_mul,Finset.sum_sub_distrib]
lemma dot_smul_left (r:ℝ) (a b:Vec):dot (r • a) b=r*dot a b:=by
 simp [dot,mul_assoc,Finset.mul_sum]
lemma dot_add_right (a b c:Vec):dot a (b+c)=dot a b+dot a c:=by
 rw [dot_comm,dot_add_left,dot_comm b a,dot_comm c a]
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
lemma hasDerivAt_dot {f g:ℝ → Vec} {f' g':Vec} {s:ℝ} (hf:HasDerivAt f f' s) (hg:HasDerivAt g g' s):HasDerivAt (fun t=>dot (f t) (g t)) (dot (f s) g'+dot f' (g s)) s:=by
 simpa only [dot_eq_inner] using hf.inner ℝ hg
def coneMotion (a u n:Vec):Vec :=
  ((1 - dot n u) / (1 - dot n a)) • (a - n) + n - u
def signedPrimitive (a u n:Vec):Vec :=
  u - ((1 - dot a u) / (1 - dot n a)) • n
def signedPrimitiveRate (a u n a' u' n' : Vec):Vec :=
  u' - (((1 - dot a u) / (1 - dot n a)) • n' +
    ((-(dot a u' + dot a' u) * (1 - dot n a) +
        (1 - dot a u) * (dot n a' + dot n' a)) / (1 - dot n a) ^ 2) • n)
lemma hasDerivAt_signedPrimitive {a u n:ℝ → Vec} {a' u' n' : Vec} {s:ℝ}
    (ha:HasDerivAt a a' s) (hu:HasDerivAt u u' s) (hn:HasDerivAt n n' s)
    (hD:1 - dot (n s) (a s) ≠ 0):HasDerivAt (fun t=>signedPrimitive (a t) (u t) (n t))
      (signedPrimitiveRate (a s) (u s) (n s) a' u' n') s:=by
  have he:=(hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_dot ha hu)
  have hden:=(hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_dot hn ha)
  have h:=hu.sub ((he.div hden hD).smul hn)
  convert h using 1 <;> try rfl
  · dsimp [signedPrimitiveRate]
    congr 3
    ring
def retardedPrimitive (r:ℝ) (a u n:Vec):Vec :=
  (r * (1 - dot n u))⁻¹ • signedPrimitive a u n
def retardedPrimitiveRate (r:ℝ) (a u n:Vec) (r' : ℝ) (a' u' n' : Vec):Vec :=
  (r * (1 - dot n u))⁻¹ • signedPrimitiveRate a u n a' u' n' +
  (-(r' * (1 - dot n u) - r * (dot n u' + dot n' u)) /
    (r * (1 - dot n u)) ^ 2) • signedPrimitive a u n
lemma hasDerivAt_retardedPrimitive {r:ℝ → ℝ} {a u n:ℝ → Vec}
    {r' : ℝ} {a' u' n' : Vec} {s:ℝ}
    (hr:HasDerivAt r r' s) (ha:HasDerivAt a a' s)
    (hu:HasDerivAt u u' s) (hn:HasDerivAt n n' s)
    (hr0:r s ≠ 0) (hd:1 - dot (n s) (u s) ≠ 0)
    (hD:1 - dot (n s) (a s) ≠ 0):HasDerivAt (fun t=>retardedPrimitive (r t) (a t) (u t) (n t))
      (retardedPrimitiveRate (r s) (a s) (u s) (n s) r' a' u' n') s:=by
  have hden:=(hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_dot hn hu)
  have hinv:=(hr.mul hden).inv (mul_ne_zero hr0 hd)
  have h:=hinv.smul (hasDerivAt_signedPrimitive ha hu hn hD)
  convert h using 1 <;> try rfl
  · dsimp [retardedPrimitiveRate]
    congr 3
    ring
def coneTransform (a n b:Vec):Vec:=b + (dot a b / (1 - dot n a)) • n
def sourceVelocityRate (u n u' : Vec):Vec :=
  (1 - dot n u)⁻¹ • u' + (dot n u' / (1 - dot n u)^2) • (u - n)
def signedForceKernel (r:ℝ) (a u n u' : Vec):Vec :=
  -(r⁻¹ • coneTransform a n (sourceVelocityRate u n u')) -
    ((1 - dot u u) / (r^2 * (1 - dot n u))) •
      coneTransform a n ((1 - dot n u)⁻¹ • (u - n))
lemma signed_force_identity (r:ℝ) (a u n u' aₜ : Vec)
    (hr:r ≠ 0) (hd:1 - dot n u ≠ 0) (hD:1 - dot n a ≠ 0):signedForceKernel r a u n u' =
      -retardedPrimitiveRate r a u n
        ((1 - dot n u) / (1 - dot n a) - 1)
        (((1 - dot n u) / (1 - dot n a)) • aₜ) u' (r⁻¹ • coneMotion a u n) +
      ((1 - dot a u) / (r^2 * (1 - dot n a)^2)) •
        (((1 - dot a a) / (1 - dot n a)) • n - a) +
      (dot aₜ (signedPrimitive a u n) / (r * (1 - dot n a)^2)) • n:=by
  ext i
  simp only [signedForceKernel,retardedPrimitiveRate,signedPrimitiveRate,
    sourceVelocityRate,coneTransform,signedPrimitive,coneMotion,
    dot_add_left,dot_sub_left,dot_smul_left,dot_add_right,dot_sub_right,
    dot_smul_right,dot_comm a n,dot_comm u a,dot_comm aₜ n,dot_comm aₜ u,
    PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul]
  field_simp
  ring
lemma scalar_clm_invertible (L : ℝ →L[ℝ] ℝ) (h : L 1 ≠ 0) : L.IsInvertible := by
  let K : ℝ →L[ℝ] ℝ := (L 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := K)
  · apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      K, smul_apply, smul_eq_mul]
    rw [← smul_eq_mul, L.map_smul]
    have hx : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
    rw [smul_eq_mul, hx]
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      K, smul_apply, smul_eq_mul]
    have hx : L x = x * L 1 := by simpa using L.map_smul x (1 : ℝ)
    rw [hx]
    field_simp
def squaredCone (X Y : ℝ → Vec) (z : ℝ × ℝ) : ℝ :=
  (z.2-z.1)^2 - ‖X z.2 - Y z.1‖^2
lemma contDiffAt_squaredCone {X Y : ℝ → Vec} {s t : ℝ}
    (hX : ContDiffAt ℝ 1 X t) (hY : ContDiffAt ℝ 1 Y s) :
    ContDiffAt ℝ 1 (squaredCone X Y) (s,t) := by
  exact (contDiffAt_snd.sub contDiffAt_fst).pow 2 |>.sub
    (((hX.comp (s,t) contDiffAt_snd).sub
      (hY.comp (s,t) contDiffAt_fst)).norm_sq ℝ)
lemma hasDerivAt_squaredCone_receiver {X Y : ℝ → Vec} {a : Vec} {s t : ℝ}
    (hX : HasDerivAt X a t) :
    HasDerivAt (fun t' => squaredCone X Y (s,t'))
      (2*(t-s) - 2*dot (X t-Y s) a) t := by
  have h := ((hasDerivAt_id t).sub_const s).pow 2 |>.sub
    ((hX.sub_const (Y s)).norm_sq)
  convert h using 1 <;> try rfl
  simp [dot_eq_inner]
lemma receiver_partial_squaredCone {X Y : ℝ → Vec} {a : Vec} {s t : ℝ}
    (hX : ContDiffAt ℝ 1 X t) (hY : ContDiffAt ℝ 1 Y s)
    (hXd : HasDerivAt X a t) :
    (fderiv ℝ (squaredCone X Y) (s,t) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ) 1 = 2*(t-s) - 2*dot (X t-Y s) a := by
  have hF := (contDiffAt_squaredCone hX hY).differentiableAt one_ne_zero
  have hpair : HasFDerivAt (fun t' : ℝ => (s,t'))
      (ContinuousLinearMap.inr ℝ ℝ ℝ) t := by
    convert (hasFDerivAt_const s t).prodMk (hasFDerivAt_id t) using 1 <;> try rfl
  exact ((hF.hasFDerivAt.comp t hpair).hasDerivAt.unique
    (hasDerivAt_squaredCone_receiver hXd))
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
lemma exists_local_retarded_branch {X Y : ℝ → Vec} {s t : ℝ} {a : Vec}
    (hst : s < t) (hcone : t-s = ‖X t-Y s‖)
    (hX : ContDiffAt ℝ 1 X t) (hY : ContDiffAt ℝ 1 Y s)
    (hXd : HasDerivAt X a t) (ha : ‖a‖ < 1) :
    ∃ τ : ℝ → ℝ, τ s = t ∧ ContDiffAt ℝ 1 τ s ∧
      ∀ᶠ z in nhds s, z < τ z ∧ τ z-z = ‖X (τ z)-Y z‖ := by
  have hF := contDiffAt_squaredCone hX hY
  have hbound := dot_le_norm (X t-Y s) a
  rw [← hcone] at hbound
  have hpos : 0 < 2*(t-s)-2*dot (X t-Y s) a := by
    have hgap := mul_pos (sub_pos.mpr hst) (sub_pos.mpr ha)
    nlinarith
  have hinv : (fderiv ℝ (squaredCone X Y) (s,t) ∘L
      ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible := by
    apply scalar_clm_invertible
    rw [receiver_partial_squaredCone hX hY hXd]
    exact ne_of_gt hpos
  let τ := hF.implicitFunction one_ne_zero hinv
  have hτ : τ s = t := hF.implicitFunction_apply_self one_ne_zero hinv
  have hτc : ContDiffAt ℝ 1 τ s := hF.contDiffAt_implicitFunction one_ne_zero hinv
  refine ⟨τ, hτ, hτc, ?_⟩
  have hsign : 0 < τ s-s := by rw [hτ]; exact sub_pos.mpr hst
  have hevent : ∀ᶠ z in nhds s, 0 < τ z-z :=
    (hτc.continuousAt.sub continuousAt_id) (isOpen_Ioi.mem_nhds hsign)
  filter_upwards [hF.eventually_apply_implicitFunction one_ne_zero hinv, hevent]
    with z hz hzn
  refine ⟨by linarith, ?_⟩
  dsimp [squaredCone] at hz
  rw [hcone, sub_self] at hz
  change (τ z-z)^2 - ‖X (τ z)-Y z‖^2 = 0 at hz
  have hn := norm_nonneg (X (τ z)-Y z)
  nlinarith
lemma derivative_retarded_branch {X Y : ℝ → Vec} {τ : ℝ → ℝ}
    {s t k : ℝ} {a u n : Vec}
    (hτ : τ s = t) (hst : s < t) (hgeom : X t-Y s = (t-s) • n)
    (hD : 1-dot n a ≠ 0)
    (hXd : HasDerivAt X a t) (hYd : HasDerivAt Y u s)
    (hτd : HasDerivAt τ k s)
    (heq : ∀ᶠ z in nhds s, (τ z-z)^2 = ‖X (τ z)-Y z‖^2) :
    k = (1-dot n u)/(1-dot n a) := by
  have hXτ : HasDerivAt (fun z => X (τ z)) (k • a) s := by
    exact (hτ ▸ hXd).scomp s hτd
  have hleft := (hτd.sub (hasDerivAt_id s)).pow 2
  have hright := ((hXτ.sub hYd).norm_sq)
  have hsame := (hleft.congr_of_eventuallyEq (Filter.EventuallyEq.symm heq)).unique hright
  simp only [Pi.sub_apply, id_eq, hτ, Nat.cast_ofNat, Nat.reduceSub, pow_one, ← dot_eq_inner,
    hgeom, dot_smul_left, dot_sub_right, dot_smul_right] at hsame
  apply (eq_div_iff hD).mpr
  have hr : t-s ≠ 0 := ne_of_gt (sub_pos.mpr hst)
  apply (mul_left_cancel₀ hr)
  nlinarith
lemma exists_local_retarded_branch_with_derivative {X Y : ℝ → Vec}
    {s t : ℝ} {a u n : Vec}
    (hst : s < t) (hgeom : X t-Y s = (t-s) • n) (hn : ‖n‖ = 1)
    (hX : ContDiffAt ℝ 1 X t) (hY : ContDiffAt ℝ 1 Y s)
    (hXd : HasDerivAt X a t) (hYd : HasDerivAt Y u s) (ha : ‖a‖ < 1) :
    ∃ τ : ℝ → ℝ, τ s = t ∧ ContDiffAt ℝ 1 τ s ∧
      HasDerivAt τ ((1-dot n u)/(1-dot n a)) s ∧
      ∀ᶠ z in nhds s, z < τ z ∧ τ z-z = ‖X (τ z)-Y z‖ := by
  have hcone : t-s = ‖X t-Y s‖ := by
    rw [hgeom, norm_smul, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hst), hn, mul_one]
  have hD : 1-dot n a ≠ 0 := by
    have hb := dot_le_norm n a
    rw [hn, one_mul] at hb
    linarith
  obtain ⟨τ, hτ, hτc, hevent⟩ := exists_local_retarded_branch hst hcone hX hY hXd ha
  have hτd := (hτc.differentiableAt one_ne_zero).hasDerivAt
  have heq : ∀ᶠ z in nhds s, (τ z-z)^2 = ‖X (τ z)-Y z‖^2 := by
    filter_upwards [hevent] with z hz using congrArg (fun r : ℝ => r^2) hz.2
  have hk := derivative_retarded_branch hτ hst hgeom hD hXd hYd hτd heq
  rw [hk] at hτd
  exact ⟨τ, hτ, hτc, hτd, hevent⟩
lemma hasDerivAt_cone_direction {X Y:ℝ → Vec} {τ : ℝ → ℝ}
    {s t k:ℝ} {a u n:Vec}
    (hτ : τ s = t) (hst:s < t) (hgeom:X t-Y s = (t-s) • n)
    (hXd:HasDerivAt X a t) (hYd:HasDerivAt Y u s)
    (hτd:HasDerivAt τ k s):HasDerivAt (fun z=>(τ z-z)⁻¹ • (X (τ z)-Y z))
      ((t-s)⁻¹ • (k • (a-n)+n-u)) s:=by
  have hXτ : HasDerivAt (fun z=>X (τ z)) (k • a) s :=
    (hτ ▸ hXd).scomp s hτd
  have hrad:=hτd.sub (hasDerivAt_id s)
  have hr : τ s-s ≠ 0:=by simpa [hτ] using ne_of_gt (sub_pos.mpr hst)
  have h:=(hrad.inv hr).smul (hXτ.sub hYd)
  convert h using 1 <;> try rfl
  simp only [Pi.inv_apply,Pi.sub_apply,id_eq,hτ,hgeom]
  ext i
  simp only [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  have hts:t-s ≠ 0:=ne_of_gt (sub_pos.mpr hst)
  field_simp
  ring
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
lemma intervalIntegral_vec_apply {g:ℝ → Vec} {a b:ℝ}
    (hg:IntervalIntegrable g volume a b) (i:Fin 3):(∫ t in a..b,g t) i = ∫ t in a..b,g t i:=by
  exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).intervalIntegral_comp_comm hg).symm
def signedRemainder (r:ℝ) (a u n aₜ : Vec):Vec :=
  ((1-dot a u)/(r^2*(1-dot n a)^2)) •
    (((1-dot a a)/(1-dot n a)) • n-a) +
  (dot aₜ (signedPrimitive a u n)/(r*(1-dot n a)^2)) • n
lemma continuousOn_signedRemainder {r:ℝ → ℝ} {a u n aₜ : ℝ → Vec} {S:Set ℝ}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S)
    (hu:ContinuousOn u S) (hn:ContinuousOn n S) (haₜ : ContinuousOn aₜ S)
    (hr0:∀ s ∈ S,r s ≠ 0) (hD:∀ s ∈ S,1-dot (n s) (a s) ≠ 0):ContinuousOn (fun s=>signedRemainder (r s) (a s) (u s) (n s) (aₜ s)) S:=by
  have hDa:ContinuousOn (fun s=>1-dot (n s) (a s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (hn.inner ha)
  have hea:ContinuousOn (fun s=>1-dot (a s) (u s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (ha.inner hu)
  have haa:ContinuousOn (fun s=>1-dot (a s) (a s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (ha.inner ha)
  have hp:ContinuousOn (fun s=>signedPrimitive (a s) (u s) (n s)) S :=
    hu.sub ((hea.div hDa hD).smul hn)
  have hatp:ContinuousOn (fun s=>dot (aₜ s) (signedPrimitive (a s) (u s) (n s))) S:=by
    simpa only [dot_eq_inner] using haₜ.inner hp
  exact ((hea.div ((hr.pow 2).mul (hDa.pow 2))
    (fun s hs=>mul_ne_zero (pow_ne_zero _ (hr0 s hs)) (pow_ne_zero _ (hD s hs)))).smul
      (((haa.div hDa hD).smul hn).sub ha)).add
    ((hatp.div (hr.mul (hDa.pow 2))
      (fun s hs=>mul_ne_zero (hr0 s hs) (pow_ne_zero _ (hD s hs)))).smul hn)
lemma continuousOn_signedForceKernel {r:ℝ → ℝ} {a u n u' : ℝ → Vec} {S:Set ℝ}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S)
    (hu:ContinuousOn u S) (hn:ContinuousOn n S) (hu' : ContinuousOn u' S)
    (hr0:∀ s ∈ S,r s ≠ 0) (hd:∀ s ∈ S,1-dot (n s) (u s) ≠ 0)
    (hD:∀ s ∈ S,1-dot (n s) (a s) ≠ 0):ContinuousOn (fun s=>signedForceKernel (r s) (a s) (u s) (n s) (u' s)) S:=by
  have hdu:ContinuousOn (fun s=>1-dot (n s) (u s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (hn.inner hu)
  have hDa:ContinuousOn (fun s=>1-dot (n s) (a s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (hn.inner ha)
  have huu:ContinuousOn (fun s=>1-dot (u s) (u s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (hu.inner hu)
  have hnu' : ContinuousOn (fun s=>dot (n s) (u' s)) S:=by
    simpa only [dot_eq_inner] using hn.inner hu'
  have hv:ContinuousOn (fun s=>sourceVelocityRate (u s) (n s) (u' s)) S :=
    ((hdu.inv₀ hd).smul hu').add
      ((hnu'.div (hdu.pow 2) (fun s hs=>pow_ne_zero _ (hd s hs))).smul (hu.sub hn))
  have hc {w:ℝ → Vec} (hw:ContinuousOn w S):ContinuousOn (fun s=>coneTransform (a s) (n s) (w s)) S:=by
    have haw:ContinuousOn (fun s=>dot (a s) (w s)) S:=by
      simpa only [dot_eq_inner] using ha.inner hw
    exact hw.add ((haw.div hDa hD).smul hn)
  exact (((hr.inv₀ hr0).smul (hc hv)).neg).sub
    ((huu.div ((hr.pow 2).mul hdu)
      (fun s hs=>mul_ne_zero (pow_ne_zero _ (hr0 s hs)) (hd s hs))).smul
        (hc ((hdu.inv₀ hd).smul (hu.sub hn))))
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
lemma compactSupport_of_zero_off {W:Type*} [Zero W] {K:Set Vec} {g:Vec → W} (hK:IsCompact K) (hz:∀ v ∉ K,g v=0):HasCompactSupport g:=by
 apply hK.of_isClosed_subset (isClosed_tsupport _)
 apply closure_minimal _ hK.isClosed
 intro v hv
 by_contra hn
 exact hv (hz v hn)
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
lemma one_le_q (v:Vec):1 ≤ q v:=by
 have:=q_sq v
 have:=q_pos v
 nlinarith [sq_nonneg ‖v‖]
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
def physicalElectricKernel (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(r^2*(1-dot n u)^3)) • (n-u) +
    (r*(1-dot n u)^3)⁻¹ • ((dot n b) • (n-u)-(1-dot n u) • b)
lemma physical_kernel_signed_transform (r:ℝ) (n u b a:Vec)
    (hr:r≠0) (hd:1-dot n u≠0) (hD:1-dot n a≠0):((1-dot n u)/(1-dot n a)) •
      ((1-dot n a) • physicalElectricKernel r n u b +
        (dot a (physicalElectricKernel r n u b)) • n) =
      signedForceKernel r a u n b:=by
  ext i
  simp only [physicalElectricKernel,signedForceKernel,coneTransform,sourceVelocityRate,
    dot_add_right,dot_sub_right,dot_smul_right,PiLp.add_apply,PiLp.sub_apply,
    PiLp.smul_apply,PiLp.neg_apply,smul_eq_mul]
  field_simp
  ring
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
def lorentzField (E B:Field) (z:ℝ × Phase):Phase :=
 lorentzPhase (fun x=>E (z.1,x)) (fun x=>B (z.1,x)) z.2
abbrev Sphere:=sphere (0:Vec) 1
abbrev sphereMeasure:Measure Sphere:=(volume:Measure Vec).toSphere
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
def withinVariationalField (f:ℝ × E → E) (χ:(E →L[ℝ] E) → ℝ) (z:ℝ × (E × (E →L[ℝ] E))):E × (E →L[ℝ] E) :=
 (f (z.1,z.2.1),χ z.2.2 • (spaceDerivative f (z.1,z.2.1)).comp z.2.2)
lemma contDiffOn_withinVariationalField {f:ℝ × E → E} {χ:(E →L[ℝ] E) → ℝ} {T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hχ:ContDiff ℝ 1 χ):ContDiffOn ℝ 1 (withinVariationalField f χ) (Icc 0 T ×ˢ (univ:Set (E × (E →L[ℝ] E)))):=by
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
lemma withinVariationalField_bounded {f:ℝ × E → E} {T L K:ℝ} (hL:0 ≤ L) (hK:0 ≤ K) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hd:∀ t ∈ Icc 0 T,∀ x,‖spaceDerivative f (t,x)‖ ≤ K) (χ:ContDiffBump (0:E →L[ℝ] E)) {t:ℝ} (ht:t ∈ Icc 0 T) (z:E × (E →L[ℝ] E)):‖withinVariationalField f χ (t,z)‖ ≤ max L (K*χ.rOut):=by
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
lemma exists_finite_lorentz_within_volume_flow {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase):∃ α:Phase → ℝ → Phase,∃ A:Phase → ℝ → (Phase →L[ℝ] Phase),(∀ z ∈ ball z₀ (1/2:ℝ),α z 0=z ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (fun y=>α y t) (A z t) z) ∧ (∀ t ∈ Icc 0 T,(A z t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,α z t))).coprod (A z t)) (t,z)) ∧ ∀ t ∈ Icc 0 T,Set.InjOn (fun z=>α z t) (ball z₀ (1/2:ℝ)):=by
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
      cutLorentz E B χ (t,α z t)=lorentzField E B (t,α z t):=by
    simp only [cutLorentz,lorentzField,lorentzPhase,hone hz ht,one_smul]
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
lemma contDiffOn_lorentzField_slab {E B:Field} {T:ℝ} {k:ℕ∞ω} (hE:ContDiffOn ℝ k E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ k B (Icc 0 T ×ˢ (univ:Set Vec))):ContDiffOn ℝ k (lorentzField E B) (Icc 0 T ×ˢ (univ:Set Phase)):=by
 have hx:ContDiff ℝ k (fun z:ℝ × Phase=>(z.1,z.2.1)) :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun z:ℝ × Phase=>(z.1,z.2.1))
   (Icc 0 T ×ˢ (univ:Set Phase)) (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ h=>⟨h.1,mem_univ _⟩
 have hu:ContDiff ℝ k (fun z:ℝ × Phase=>velocity z.2.2) :=
  contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
 exact hu.contDiffOn.prodMk ((hE.comp hx.contDiffOn hm).add
  (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm)) (mapsTo_univ _ _)))
lemma exists_lorentz_ode_on_slab {E B:Field} {T t₀:ℝ} (hT:0 ≤ T) (ht₀:t₀ ∈ Icc 0 T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase):∃ α:ℝ → Phase,α t₀=z₀ ∧ ∀ t ∈ Icc 0 T,HasDerivWithinAt α (lorentzField E B (t,α t)) (Icc 0 T) t:=by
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
 simpa only [cutLorentz,lorentzField,lorentzPhase,hone t ht,one_smul] using hα t ht
lemma exists_global_lorentz_flow_on_slab {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))):∃ α:Phase → ℝ → Phase,∃ A:Phase → ℝ → (Phase →L[ℝ] Phase),(∀ z,α z 0=z ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (α · t) (A z t) z) ∧ (∀ t ∈ Icc 0 T,(A z t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,α z t))).coprod (A z t)) (t,z)) ∧ ∀ t ∈ Icc 0 T,Function.Bijective (α · t):=by
  choose β D hβ _ using fun z₀=>exists_finite_lorentz_within_volume_flow hT hE hB z₀
  let α:Phase → ℝ → Phase:=fun z=>β z z
  let A:Phase → ℝ → (Phase →L[ℝ] Phase):=fun z=>D z z
  have hmem (z:Phase):z ∈ ball z (1/2:ℝ):=mem_ball_self (by norm_num)
  have hinit (z:Phase):α z 0=z:=(hβ z z (hmem z)).1
  have hder (z:Phase):∀ t ∈ Icc 0 T,
      HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t:=(hβ z z (hmem z)).2.1
  have hf:ContDiffOn ℝ 1 (lorentzField E B) (Icc 0 T ×ˢ (univ:Set Phase)) :=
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
def timeFlowDerivative (v:E) (A:E →L[ℝ] E):(ℝ × E) →L[ℝ] (ℝ × E) :=
 (ContinuousLinearMap.fst ℝ ℝ E).prod
  ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A)
lemma timeFlowDerivative_det (v:E) (A:E →L[ℝ] E):(timeFlowDerivative v A).det=A.det:=by
 have hh:=det_time_triangular (timeFlowDerivative v A).toLinearMap (by apply LinearMap.ext; intro p; rfl)
 have he:(LinearMap.snd ℝ ℝ E).comp ((timeFlowDerivative v A).toLinearMap.comp (LinearMap.inr ℝ ℝ E))=A.toLinearMap:=by
  ext x
  simp [timeFlowDerivative]
 rwa [he] at hh
lemma inverse_timeFlowDerivative {v:E} {A:E →L[ℝ] E} (hA:A.det=1):∃ e:(ℝ × E) ≃L[ℝ] (ℝ × E),∃ D:E →L[ℝ] E,(e:(ℝ × E) →L[ℝ] (ℝ × E))=timeFlowDerivative v A ∧ D.det=1 ∧ (ContinuousLinearMap.snd ℝ ℝ E).comp (e.symm:(ℝ × E) →L[ℝ] (ℝ × E))=(ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D:=by
  have hdet:(timeFlowDerivative v A).toLinearMap.det=1:=(timeFlowDerivative_det v A).trans hA
  have hunit:IsUnit (timeFlowDerivative v A).toLinearMap.det:=hdet.symm ▸ isUnit_one
  let e:(ℝ × E) ≃L[ℝ] (ℝ × E):=(LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv
  have he:(e:(ℝ × E) →L[ℝ] (ℝ × E))=timeFlowDerivative v A:=by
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
section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
lemma measurePreserving_of_bijective_det_one {f:E → E} {f' : E → (E →L[ℝ] E)}
    (μ : Measure E) [μ.IsAddHaarMeasure] (hf:∀ x,HasFDerivAt f (f' x) x)
    (hbij:Function.Bijective f) (hdet:∀ x,(f' x).det = 1):MeasurePreserving f μ μ:=by
  have hc:Continuous f:=continuous_iff_continuousAt.mpr (fun x=>(hf x).continuousAt)
  refine ⟨hc.measurable,?_⟩
  have hh:=map_withDensity_abs_det_fderiv_eq_addHaar μ (s:=univ)
    MeasurableSet.univ.nullMeasurableSet (fun x _=>(hf x).hasFDerivWithinAt) hbij.1.injOn
  simp only [Measure.restrict_univ,hdet,abs_one,ENNReal.ofReal_one,
    Set.image_univ,hbij.2.range_eq] at hh
  change Measure.map f (μ.withDensity 1) = μ at hh
  simpa only [withDensity_one] using hh
end
structure PhaseFlowOn (E B:Field) (T:ℝ) where
  flow:Phase → ℝ → Phase
  differential:Phase → ℝ → (Phase →L[ℝ] Phase)
  initial:∀ z,flow z 0=z
  ode:∀ z t,t ∈ Icc 0 T →
    HasDerivWithinAt (flow z) (lorentzField E B (t,flow z t)) (Icc 0 T) t
  label:∀ z t,t ∈ Icc 0 T → HasFDerivAt (flow · t) (differential z t) z
  det_one:∀ z t,t ∈ Icc 0 T → (differential z t).det=1
  joint:∀ z t,t ∈ Ioo 0 T → HasStrictFDerivAt (fun p:ℝ × Phase=>flow p.2 p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,flow z t))).coprod
        (differential z t)) (t,z)
  bijective:∀ t,t ∈ Icc 0 T → Function.Bijective (flow · t)
lemma exists_phaseFlowOn {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))):Nonempty (PhaseFlowOn E B T):=by
 obtain ⟨α,A,hα,hbij⟩:=exists_global_lorentz_flow_on_slab hT hE hB
 exact ⟨⟨α,A,fun z=>(hα z).1,fun z=>(hα z).2.1,fun z=>(hα z).2.2.1,
  fun z=>(hα z).2.2.2.1,fun z=>(hα z).2.2.2.2,hbij⟩⟩
instance phaseVolume_isAddHaarMeasure:(volume:Measure Phase).IsAddHaarMeasure:=by
 change (volume.prod volume:Measure Phase).IsAddHaarMeasure
 infer_instance
lemma PhaseFlowOn.measurePreserving {E B:Field} {T t:ℝ} (F:PhaseFlowOn E B T)
    (ht:t ∈ Icc 0 T):MeasurePreserving (F.flow · t) :=
  measurePreserving_of_bijective_det_one volume (fun z=>F.label z t ht)
    (F.bijective t ht) (fun z=>F.det_one z t ht)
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
lemma PhaseFlowOn.emission_strictMono {E B : Field} {T : ℝ} (F : PhaseFlowOn E B T)
    (hT : 0 ≤ T) (z : Phase) (x : Vec) :
    StrictMonoOn (fun s => s+‖x-(F.flow z s).1‖) (Icc 0 T) := by
  obtain ⟨c,hc,hLip⟩ := F.timelike hT z
  intro a ha b hb hab
  have hbound := hLip.dist_le_mul a ha b hb
  rw [dist_eq_norm,Real.dist_eq,abs_of_neg (sub_neg.mpr hab)] at hbound
  have hn : ‖x-(F.flow z a).1‖ ≤ ‖(F.flow z a).1-(F.flow z b).1‖ + ‖x-(F.flow z b).1‖ := by
    calc
      _ = ‖((F.flow z b).1-(F.flow z a).1)+(x-(F.flow z b).1)‖ := by congr 1; abel
      _ ≤ ‖(F.flow z b).1-(F.flow z a).1‖ + ‖x-(F.flow z b).1‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have hp := mul_pos (sub_pos.mpr hc) (sub_pos.mpr hab)
  nlinarith
lemma PhaseFlowOn.inversePhase_flow {E B : Field} {T s : ℝ} (F : PhaseFlowOn E B T)
    (hs : s ∈ Icc 0 T) (z : Phase) : inversePhase F.flow (s,F.flow z s) = z :=
  Function.leftInverse_invFun (F.bijective s hs).1 z
lemma PhaseFlowOn.flow_inversePhase {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (hs:s ∈ Icc 0 T) (z:Phase):F.flow (inversePhase F.flow (s,z)) s=z :=
 Function.invFun_eq ((F.bijective s hs).2 z)
lemma PhaseFlowOn.tip_null {E B:Field} {T t:ℝ} (F:PhaseFlowOn E B T)
    (ht:t ∈ Icc 0 T) (x:Vec):volume {z:Phase | (F.flow z t).1=x} = 0:=by
  have hz:(volume:Measure Phase) ({x} ×ˢ univ) = 0:=by
    change (volume.prod volume) ({x} ×ˢ (univ:Set Vec)) = 0
    rw [Measure.prod_prod,measure_singleton,zero_mul]
  have he:(F.flow · t) ⁻¹' ({x} ×ˢ univ) = {z:Phase | (F.flow z t).1=x}:=by
    ext z
    simp
  rw [← he]
  exact (F.measurePreserving ht).preimage_null hz
lemma PhaseFlowOn.inverse_differential {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (hs:s ∈ Ioo 0 T) (z:Phase):∃ D:Phase →L[ℝ] Phase,D.det=1 ∧ HasStrictFDerivAt (inversePhase F.flow) ((ContinuousLinearMap.toSpanSingleton ℝ (-D (lorentzField E B (s,z)))).coprod D) (s,z):=by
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
def initialConeLabels (t:ℝ) (x:Vec):Set Phase:={z | ‖x-z.1‖ < t}
lemma PhaseFlowOn.exists_emission {E B:Field} {T t:ℝ} (F:PhaseFlowOn E B T)
    (ht:t ∈ Icc 0 T) (x:Vec) {z:Phase} (hz:z ∈ initialConeLabels t x):∃! s:ℝ,s ∈ Icc 0 t ∧ s+‖x-(F.flow z s).1‖=t:=by
  have hsub:Icc 0 t ⊆ Icc 0 T:=fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hc:ContinuousOn (fun s=>s+‖x-(F.flow z s).1‖) (Icc 0 t) :=
    continuousOn_id.add ((continuousOn_const.sub ((F.continuousOn_time z).mono hsub).fst).norm)
  have hzero:0+‖x-(F.flow z 0).1‖ < t:=by simpa only [F.initial,zero_add,initialConeLabels,mem_ofPred_eq] using hz
  have hend:t ≤ t+‖x-(F.flow z t).1‖:=le_add_of_nonneg_right (norm_nonneg _)
  obtain ⟨s,hs,he⟩:=intermediate_value_Icc ht.1 hc ⟨hzero.le,hend⟩
  refine ⟨s,⟨hs,he⟩,?_⟩
  intro r hr
  apply (F.emission_strictMono (ht.1.trans ht.2) z x).injOn (hsub hr.1) (hsub hs)
  exact hr.2.trans he.symm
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
structure EnergyPrefix (s:Solution) (T:ℝ):Prop extends TransportPrefix s T where
 energy_nonneg:0 ≤ s.E_cap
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
    simpa only [lorentzField,lorentzPhase,heq s hsT] using hh
  obtain ⟨r,_,he⟩:=exists_hasDerivAt_eq_slope (fun s=>f (s,F.flow z s)) (fun _=>0) h hc hd
  have hnum:f (t,F.flow z t)-f (0,F.flow z 0)=0 :=
    (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt h))
  simpa only [F.initial] using sub_eq_zero.mp hnum
lemma abs_dot_le (a b:Vec):|dot a b| ≤ ‖a‖*‖b‖:=by
 rw [dot_eq_inner]
 exact abs_real_inner_le_norm a b
def collisionLabels (α : Phase → ℝ → Phase) (z : ℝ → Phase) (T : ℝ) : Set Phase :=
  {y | ∃ t ∈ Ioo 0 T, (α y t).1 = (z t).1}
def collisionChart (α : Phase → ℝ → Phase) (z : ℝ → Phase) (p : ℝ × Vec) : Phase :=
  inversePhase α (p.1, (z p.1).1, p.2)
lemma PhaseFlowOn.collision_image {E B : Field} {T : ℝ} (F : PhaseFlowOn E B T) (z : ℝ → Phase) :
    collisionLabels F.flow z T = collisionChart F.flow z '' (Ioo 0 T ×ˢ (univ : Set Vec)) := by
  ext y
  constructor
  · rintro ⟨t,ht,hy⟩
    refine ⟨(t,(F.flow y t).2),⟨ht,mem_univ _⟩,?_⟩
    change inversePhase F.flow (t,((z t).1,(F.flow y t).2)) = y
    rw [← hy,Prod.mk.eta,F.inversePhase_flow (Ioo_subset_Icc_self ht)]
  · rintro ⟨⟨t,v⟩,ht,rfl⟩
    refine ⟨t,ht.1,?_⟩
    change (F.flow (inversePhase F.flow (t,(z t).1,v)) t).1=(z t).1
    rw [F.flow_inversePhase (Ioo_subset_Icc_self ht.1)]
lemma PhaseFlowOn.collisionChart_strict {E B : Field} {T : ℝ} (F : PhaseFlowOn E B T)
    (z : ReceiverCurve T) {p : ℝ × Vec} (hp : p.1 ∈ Ioo 0 T) :
    ∃ D : (ℝ × Vec) →L[ℝ] Phase, HasStrictFDerivAt (collisionChart F.flow z) D p := by
  have hX := (z.position_hasStrictDerivAt hp).hasStrictFDerivAt.comp p hasStrictFDerivAt_fst
  have hmap := hasStrictFDerivAt_fst.prodMk (hX.prodMk hasStrictFDerivAt_snd)
  obtain ⟨D,_,hD⟩ := F.inverse_differential hp ((z p.1).1,p.2)
  have hh := hD.comp p hmap
  exact ⟨_,hh⟩
lemma dimH_strict_image_le {A C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [SecondCountableTopology A] [NormedAddCommGroup C] [NormedSpace ℝ C]
    {f : A → C} {s : Set A} (hf : ∀ x ∈ s, ∃ D : A →L[ℝ] C, HasStrictFDerivAt f D x) :
    dimH (f '' s) ≤ dimH s := by
  apply dimH_image_le_of_locally_lipschitzOn
  intro x hx
  obtain ⟨D,hD⟩ := hf x hx
  obtain ⟨K,t,ht,hK⟩ := hD.exists_lipschitzOnWith
  exact ⟨K,t,mem_nhdsWithin_of_mem_nhds ht,hK⟩
lemma PhaseFlowOn.collision_null {E B : Field} {T : ℝ} (F : PhaseFlowOn E B T) (z : ReceiverCurve T) :
    volume (collisionLabels F.flow z T) = 0 := by
  have hdim : dimH (collisionLabels F.flow z T) ≤ 4 := by
    rw [F.collision_image z]
    calc
      _ ≤ dimH (Ioo 0 T ×ˢ (univ : Set Vec)) :=
        dimH_strict_image_le (fun p hp => F.collisionChart_strict z hp.1)
      _ ≤ dimH (univ : Set (ℝ × Vec)) := dimH_mono (subset_univ _)
      _ = 4 := by rw [Real.dimH_univ_eq_finrank]; simp [Vec,Module.finrank_prod]
  have hrank : Module.finrank ℝ Phase = 6 := by simp [Phase,Vec,Module.finrank_prod]
  have hc : (volume : Measure Phase) ≪ Measure.hausdorffMeasure (6 : ℝ) := by
    have hh := Measure.absolutelyContinuous_isAddHaarMeasure (volume : Measure Phase)
      (Measure.hausdorffMeasure (Module.finrank ℝ Phase : ℝ))
    simpa only [hrank,Nat.cast_ofNat] using hh
  apply measure_zero_of_dimH_lt (d := (6 : ℝ≥0)) hc
  exact hdim.trans_lt (by norm_num)
lemma PhaseFlowOn.closed_collision_null {E B : Field} {T : ℝ} (F : PhaseFlowOn E B T)
    (hT : 0 ≤ T) (z : ReceiverCurve T) :
    volume {y : Phase | ∃ t ∈ Icc 0 T, (F.flow y t).1=(z t).1}=0 := by
  apply measure_mono_null (t := collisionLabels F.flow z T ∪
    {y : Phase | (F.flow y 0).1=(z 0).1} ∪
    {y : Phase | (F.flow y T).1=(z T).1})
  · rintro y ⟨t,ht,hy⟩
    rcases eq_or_lt_of_le ht.1 with he | hl
    · exact Or.inl (Or.inr (he.symm ▸ hy))
    rcases eq_or_lt_of_le ht.2 with he | hr
    · exact Or.inr (he ▸ hy)
    · exact Or.inl (Or.inl ⟨t,⟨hl,hr⟩,hy⟩)
  · exact measure_union_null (measure_union_null (F.collision_null z)
      (F.tip_null ⟨le_rfl,hT⟩ (z 0).1))
      (F.tip_null ⟨hT,le_rfl⟩ (z T).1)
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
lemma PhaseFlowOn.isOpen_branchDomain {E B : Field} {T : ℝ} (F : PhaseFlowOn E B T)
    (zX : ℝ → Phase) (zY : Phase) : IsOpen (branchDomain F.flow zX zY T) := by
  apply isOpen_iff_mem_nhds.mpr
  intro s hs
  have hY := ((F.continuousOn_time zY).fst.continuousAt (Icc_mem_nhds hs.1.1 hs.1.2))
  have hc : ContinuousAt (fun r => r+‖(zX T).1-(F.flow zY r).1‖) s :=
    continuousAt_id.add ((continuousAt_const.sub hY).norm)
  exact inter_mem (isOpen_Ioo.mem_nhds hs.1) (hc (isOpen_Iio.mem_nhds hs.2))
lemma PhaseFlowOn.branch_differential {E B : Field} {T s : ℝ} (F : PhaseFlowOn E B T)
    (zX : ReceiverCurve T) (zY : Phase) (hs : s ∈ branchDomain F.flow zX zY T)
    (hne : (zX s).1 ≠ (F.flow zY s).1) :
    let τ := branchTime F.flow zX zY T
    let n := (τ s-s)⁻¹ • ((zX (τ s)).1-(F.flow zY s).1)
    ContDiffAt ℝ 1 τ s ∧ HasDerivAt τ
      ((1-dot n (velocity (F.flow zY s).2))/(1-dot n (velocity (zX (τ s)).2))) s := by
  dsimp only
  let τ := branchTime F.flow zX zY T
  let t := τ s
  let n := (t-s)⁻¹ • ((zX t).1-(F.flow zY s).1)
  have ht := F.branch_time_mem zX zY hs hne
  have hti : t ∈ Ioo 0 T := ⟨hs.1.1.trans ht.1,ht.2⟩
  have hspec := (F.branch_spec zX zY hs).2
  have hgeom : (zX t).1-(F.flow zY s).1=(t-s) • n := by
    dsimp [n]
    rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht.1)),one_smul]
  have hn : ‖n‖=1 := by
    dsimp [n]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr ht.1)),← hspec]
    exact inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht.1))
  have hX := (zX.position_contDiffOn t hti).contDiffAt (isOpen_Ioo.mem_nhds hti)
  have hY := ((F.position_contDiffOn zY) s hs.1).contDiffAt (isOpen_Ioo.mem_nhds hs.1)
  have hXd : HasDerivAt (fun r => (zX r).1) (velocity (zX t).2) t :=
    (zX.ode t (Ioo_subset_Icc_self hti)).hasDerivAt (Icc_mem_nhds hti.1 hti.2)
  have hYd : HasDerivAt (fun r => (F.flow zY r).1) (velocity (F.flow zY s).2) s :=
    ((F.ode zY s (Ioo_subset_Icc_self hs.1)).hasDerivAt (Icc_mem_nhds hs.1.1 hs.1.2)).fst
  obtain ⟨σ,hσ,hσc,hσd,hev⟩ := exists_local_retarded_branch_with_derivative ht.1 hgeom hn
    hX hY hXd hYd (norm_velocity_lt_one (zX t).2)
  have hupper : ∀ᶠ r in 𝓝 s, σ r < T := hσc.continuousAt (isOpen_Iio.mem_nhds (hσ ▸ ht.2))
  have heq : σ =ᶠ[𝓝 s] τ := by
    filter_upwards [hev,hupper,(F.isOpen_branchDomain zX zY).mem_nhds hs] with r hr hu hdom
    exact F.branch_unique zX zY hdom ⟨hr.1.le,hu.le⟩ hr.2
  exact ⟨hσc.congr_of_eventuallyEq heq.symm, hσd.congr_of_eventuallyEq heq.symm⟩
def branchRate (α : Phase → ℝ → Phase) (zX : ℝ → Phase) (zY : Phase) (T s : ℝ) : ℝ :=
  let τ := branchTime α zX zY T s
  let n := (τ-s)⁻¹ • ((zX τ).1-(α zY s).1)
  (1-dot n (velocity (α zY s).2))/(1-dot n (velocity (zX τ).2))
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
   ((1:ℝ) • velocity (zX t).2 - (((0:ℝ) • lorentzField E B (p.1,F.flow p.2 p.1)+F.differential p.2 p.1 0).1))=_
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
lemma sphere_area:sphereMeasure.real univ = 4*Real.pi:=by
  rw [sphereMeasure,Measure.toSphere_real_apply_univ]
  simp only [Vec,finrank_euclideanSpace,Measure.real,EuclideanSpace.volume_ball_fin_three,
    ENNReal.ofReal_one,one_pow,one_mul,ENNReal.toReal_ofReal (by positivity:0≤ Real.pi*4/3)]
  norm_num
  ring
def physicalCutoffCoordinates (T r:ℝ) (n v w:Vec):Fin 4 → ℝ :=
 ![1/q v,Real.sqrt ((1-dot n (velocity v))/2),
  Real.sqrt ((1-dot n (velocity w))/2),r/max 1 T]
lemma physicalCutoffCoordinates_pos {T r:ℝ} {n v w:Vec} (hn:‖n‖=1) (hr:0<r):∀ i,0<physicalCutoffCoordinates T r n v w i:=by
  intro i
  fin_cases i <;> simp only [physicalCutoffCoordinates]
  · exact one_div_pos.mpr (q_pos v)
  · exact Real.sqrt_pos.mpr (div_pos (cone_denom_pos v n hn) (by norm_num))
  · exact Real.sqrt_pos.mpr (div_pos (cone_denom_pos w n hn) (by norm_num))
  · exact div_pos hr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
lemma real_deficit_le_two {n:Vec} (hn:‖n‖=1) (v:Vec):1-dot n (velocity v) ≤ 2:=by
 have h:=(abs_dot_le n (velocity v)).trans (by simpa only [hn,one_mul] using (norm_velocity_lt_one v).le)
 linarith [neg_abs_le (dot n (velocity v))]
lemma physicalCutoffCoordinates_le_one {T r:ℝ} {n v w:Vec} (hn:‖n‖=1) (hr:r ≤ max 1 T):∀ i,physicalCutoffCoordinates T r n v w i≤1:=by
  intro i
  fin_cases i <;> simp only [physicalCutoffCoordinates]
  · apply (div_le_one (q_pos v)).mpr
    have hs:=q_sq v
    nlinarith [q_pos v,sq_nonneg ‖v‖]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [real_deficit_le_two hn v]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [real_deficit_le_two hn w]
  · exact (div_le_one (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).mpr hr
lemma angularCoordinate_log_deriv {d:ℝ→ℝ} {d' t:ℝ}
    (hd:HasDerivAt d d' t) (hp:0<d t):deriv (fun s=>Real.sqrt (d s/2)) t / Real.sqrt (d t/2) = d'/(2*d t):=by
  have hhalf:0<d t/2:=by positivity
  have hs:=((hd.div_const 2).sqrt hhalf.ne').deriv
  rw [hs]
  have hq:=Real.sq_sqrt hhalf.le
  have hn:=(Real.sqrt_pos.mpr hhalf).ne'
  field_simp
  rw [hq]
  ring
lemma dyadicMultiFactor_curve_locally_finite {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,ContinuousAt (g i) t) (hx:∀ i,0<g i t):∃ N:ℕ,(∀ i,2≤(2:ℝ)^N*g i t) ∧
      ∀ᶠ r in 𝓝 t,∀ n : ι→ℕ,n∉dyadicBox ι N → dyadicMultiFactor n (fun i=>g i r)=0:=by
  classical
  have hp (i : ι):=pow_unbounded_of_one_lt (4/g i t) (by norm_num:(1:ℝ)<2)
  choose Ns hNs using hp
  let N:=∑ i,Ns i
  have hN (i : ι):4<(2:ℝ)^N*g i t:=by
    have hNi:Ns i≤ N:=Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    exact ((div_lt_iff₀ (hx i)).mp (hNs i)).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hNi) (hx i).le)
  refine ⟨N,fun i=>by linarith [hN i],?_⟩
  have he:∀ᶠ r in 𝓝 t,∀ i,g i t/2<g i r:=by
    apply Filter.eventually_all.mpr
    intro i
    exact (hg i).eventually (Ioi_mem_nhds (by linarith [hx i]))
  filter_upwards [he] with r hr n hn
  have hb:∃ i,N≤ n i:=by
    by_contra hb
    push Not at hb
    apply hn
    simpa only [dyadicBox,Fintype.mem_piFinset,Finset.mem_range] using hb
  obtain ⟨i,hi⟩:=hb
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply dyadicFactor_zero_large
  have hpN:0<(2:ℝ)^N:=by positivity
  have hpni:(2:ℝ)^N≤(2:ℝ)^(n i):=pow_le_pow_right₀ (by norm_num) hi
  have hgr:0≤ g i r:=le_of_lt ((by linarith [hx i]:0<g i t/2).trans (hr i))
  have hh:=mul_le_mul_of_nonneg_right hpni hgr
  have hh':=mul_lt_mul_of_pos_left (hr i) hpN
  linarith [hN i]
noncomputable def selectedDyadicBox {ι : Type*} [Fintype ι] (N:ℕ) (S:Set (ι→ℕ)):Finset (ι→ℕ):=by
  classical
  exact (dyadicBox ι N).filter (fun n=>n∈S)
def selectedDyadicCutoff {ι : Type*} [Fintype ι] (S:Set (ι→ℕ)) (x : ι→ℝ):ℝ :=
  ∑' n : ι→ℕ,S.indicator (fun n=>dyadicMultiFactor n x) n
lemma selectedDyadicCutoff_curve_eventually {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,ContinuousAt (g i) t) (hx:∀ i,0<g i t)
    (S:Set (ι→ℕ)):∃ N:ℕ,(∀ i,2≤(2:ℝ)^N*g i t) ∧
      (fun r=>selectedDyadicCutoff S (fun i=>g i r)) =ᶠ[𝓝 t]
        (fun r=>∑ n∈selectedDyadicBox N S,dyadicMultiFactor n (fun i=>g i r)):=by
  classical
  obtain ⟨N,hN,he⟩:=dyadicMultiFactor_curve_locally_finite hg hx
  refine ⟨N,hN,?_⟩
  filter_upwards [he] with r hr
  unfold selectedDyadicCutoff
  rw [tsum_eq_sum (s:=dyadicBox ι N) (fun n hn=>?_)]
  · simpa only [selectedDyadicBox,id_eq] using (Finset.sum_indicator_eq_sum_filter (dyadicBox ι N) (fun _ n=>dyadicMultiFactor n (fun i=>g i r)) (fun _=>S) id)
  · by_cases hs:n∈S
    · rw [indicator_of_mem hs,hr n hn]
    · exact indicator_of_notMem hs _
lemma selectedDyadicCutoff_local_box {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} {N:ℕ}
    (he:∀ᶠ r in 𝓝 t,∀ n : ι→ℕ,n∉dyadicBox ι N → dyadicMultiFactor n (fun i=>g i r)=0)
    (S:Set (ι→ℕ)):(fun r=>selectedDyadicCutoff S (fun i=>g i r)) =ᶠ[𝓝 t]
      (fun r=>∑ n∈selectedDyadicBox N S,dyadicMultiFactor n (fun i=>g i r)):=by
  classical
  filter_upwards [he] with r hr
  unfold selectedDyadicCutoff
  rw [tsum_eq_sum (s:=dyadicBox ι N) (fun n hn=>?_)]
  · simpa only [selectedDyadicBox,id_eq] using (Finset.sum_indicator_eq_sum_filter
      (dyadicBox ι N) (fun _ n=>dyadicMultiFactor n (fun i=>g i r)) (fun _=>S) id)
  · by_cases hs:n∈S
    · rw [indicator_of_mem hs,hr n hn]
    · exact indicator_of_notMem hs _
lemma selectedDyadicBox_compl {ι : Type*} [Fintype ι] (N:ℕ) (S:Set (ι→ℕ)):selectedDyadicBox N Sᶜ=dyadicBox ι N \ selectedDyadicBox N S:=by
  classical
  simp only [selectedDyadicBox,mem_compl_iff,Finset.filter_not]
def receiverQ (a n h:Vec):Vec:=(1-dot n a) • h+dot a h • n
lemma receiverQ_add (a n h k:Vec):receiverQ a n (h+k)=receiverQ a n h+receiverQ a n k:=by
 simp only [receiverQ,dot_add_right,smul_add,add_smul]
 module
lemma receiverQ_smul (a n h:Vec) (c:ℝ):receiverQ a n (c • h)=c • receiverQ a n h:=by
 simp only [receiverQ,dot_smul_right,smul_add,smul_smul]
 module
lemma cone_denom_le_two (v n:Vec) (hn:‖n‖=1):1-dot n (velocity v)≤2:=by
 have h:=abs_dot_le n (velocity v)
 rw [hn,one_mul] at h
 have h':=(neg_le_abs (dot n (velocity v))).trans h
 linarith [norm_velocity_lt_one v]
def sourceNumerator (n u b:Vec):Vec:=(dot n b) • (n-u)-(1-dot n u) • b
def branchDirection (α : Phase → ℝ → Phase) (zX : ℝ → Phase) (zY : Phase) (T s : ℝ) : Vec :=
  let t := branchTime α zX zY T s
  (t-s)⁻¹ • ((zX t).1-(α zY s).1)
lemma PhaseFlowOn.branchDirection_norm {E B : Field} {T s : ℝ} (F : PhaseFlowOn E B T)
    (zX : ReceiverCurve T) (zY : Phase) (hs : s ∈ branchDomain F.flow zX zY T)
    (hne : (zX s).1 ≠ (F.flow zY s).1) :
    ‖branchDirection F.flow zX zY T s‖ = 1 := by
  have ht := (F.branch_time_mem zX zY hs hne).1
  have hr := (F.branch_spec zX zY hs).2
  dsimp only [branchDirection]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr ht)),← hr]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht))
lemma PhaseFlowOn.branchRate_pos {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T)
    (zX : ReceiverCurve T) (zY : Phase) (hs:s ∈ branchDomain F.flow zX zY T)
    (hne:(zX s).1 ≠ (F.flow zY s).1):0 < branchRate F.flow zX zY T s:=by
  have hn:=F.branchDirection_norm zX zY hs hne
  have hpos (v:Vec):0 < 1-dot (branchDirection F.flow zX zY T s) (velocity v):=by
    have hd:=dot_le_norm (branchDirection F.flow zX zY T s) (velocity v)
    rw [hn,one_mul] at hd
    linarith [norm_velocity_lt_one v]
  exact div_pos (hpos _) (hpos _)
lemma lintegral_radial_measure {f:ℝ → ENNReal} (hf:Measurable f):(∫⁻ r:Ioi (0:ℝ),f r ∂Measure.volumeIoiPow 2)=∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f r:=by
  have hpow:Measurable (fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ r:Ioi (0:ℝ),ENNReal.ofReal (r.1^2)*f r.1 ∂volume.comap Subtype.val :=
      lintegral_withDensity_eq_lintegral_mul _ hpow (hf.comp measurable_subtype_coe)
    _ = _:=lintegral_subtype_comap (μ:=volume) measurableSet_Ioi
      (fun r:ℝ=>ENNReal.ofReal (r^2)*f r)
lemma lintegral_polar {f:Vec → ENNReal} (hf:Measurable f):(∫⁻ y:Vec,f y)=∫⁻ n:Sphere,∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f (r • n.1) ∂volume ∂sphereMeasure:=by
  calc
    _ = ∫⁻ z:({0}ᶜ:Set Vec),f z.1 ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫⁻ p:Sphere × Ioi (0:ℝ),f (p.2.1 • p.1.1)
        ∂sphereMeasure.prod (Measure.volumeIoiPow 2):=by
      have h:=(volume:Measure Vec).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _)
        (fun p=>f (((homeomorphUnitSphereProd Vec).symm p).1))
      simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
        finrank_euclideanSpace_fin,Nat.reduceSub] using h
    _ = ∫⁻ n:Sphere,∫⁻ r:Ioi (0:ℝ),f (r.1 • n.1) ∂Measure.volumeIoiPow 2
        ∂sphereMeasure:=by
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
    change ‖lorentzField E B (t,F.flow z t)‖ ≤ max 1 M
    rw [lorentzField,lorentzPhase,Prod.norm_def]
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
lemma ReceiverCurve.receiver_polar_lintegral {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) {g:Vec → ENNReal} (hg:Measurable g):(∫⁻ y in ball (z T).1 (T-s),g y)=∫⁻ n:Sphere,∫⁻ r in Ioo (0:ℝ) (T-s),ENNReal.ofReal (r^2*(1-dot n.1 (velocity (z (s+r)).2)))*g ((z (s+r)).1-r • n.1) ∂volume ∂sphereMeasure:=by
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
lemma contDiff_dot_pair {k:ℕ∞ω}:ContDiff ℝ k (fun z:Vec × Vec=>dot z.1 z.2):=by
  unfold dot
  fun_prop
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
lemma PhaseFlowOn.norm_arrivalDirection {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T)
    (zX : ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T) :
    ‖arrivalDirection F.flow zX T p‖=1:=by
  have ht:=F.arrival_time_spec zX hp
  have hr:0 < arrivalRadius F.flow zX T p:=sub_pos.mpr ht.1.1
  rw [arrivalDirection,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),← ht.2]
  exact inv_mul_cancel₀ (ne_of_gt hr)
lemma inverseCoordinate_log_deriv {d:ℝ→ℝ} {d' t:ℝ}
    (hd:HasDerivAt d d' t) (hp:0<d t):deriv (fun s=>1/d s) t / (1/d t) = -d'/d t:=by
  have hh:=((hasDerivAt_const t (1:ℝ)).div hd hp.ne').deriv
  change deriv ((fun _:ℝ=>(1:ℝ))/d) t / (1/d t) = -d'/d t
  rw [hh]
  field_simp
  ring
def phaseAcceleration (E B:Field) (α : Phase → ℝ → Phase) (z:Phase) (t:ℝ):Vec :=
  fderiv ℝ velocity (α z t).2 (E (t,(α z t).1)+cross (velocity (α z t).2) (B (t,(α z t).1)))
lemma PhaseFlowOn.velocity_hasDerivAt {E B:Field} {T t:ℝ}
    (F:PhaseFlowOn E B T) (z:Phase) (ht:t∈Ioo 0 T):HasDerivAt (fun r=>velocity (F.flow z r).2) (phaseAcceleration E B F.flow z t) t:=by
  have hd:=((F.ode z t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).snd
  exact ((contDiff_velocity (k:=1)).differentiable one_ne_zero (F.flow z t).2).hasFDerivAt.comp_hasDerivAt t hd
lemma PhaseFlowOn.branchDirection_hasDerivAt {E B:Field} {T s:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase)
    (hs:s∈branchDomain F.flow zX zY T)
    (hne:(zX s).1≠(F.flow zY s).1):HasDerivAt (branchDirection F.flow zX zY T)
      ((branchTime F.flow zX zY T s-s)⁻¹ •
        coneMotion (velocity (zX (branchTime F.flow zX zY T s)).2)
          (velocity (F.flow zY s).2) (branchDirection F.flow zX zY T s)) s:=by
  let t:=branchTime F.flow zX zY T s
  have ht:=F.branch_time_mem zX zY hs hne
  have hti:t∈Ioo 0 T:=⟨hs.1.1.trans ht.1,ht.2⟩
  have hg:(zX t).1-(F.flow zY s).1=(t-s) • branchDirection F.flow zX zY T s:=by
    unfold branchDirection
    rw [smul_smul,mul_inv_cancel₀ (sub_ne_zero.mpr ht.1.ne'),one_smul]
  exact hasDerivAt_cone_direction rfl ht.1 hg
    (((zX.ode t (Ioo_subset_Icc_self hti)).hasDerivAt (Icc_mem_nhds hti.1 hti.2)))
    (((F.ode zY s (Ioo_subset_Icc_self hs.1)).hasDerivAt (Icc_mem_nhds hs.1.1 hs.1.2)).fst)
    (F.branch_differential zX zY hs hne).2
def phaseTimePullback {W:Type*} [Zero W] (α : Phase→ℝ→Phase) (T:ℝ)
    (g:ℝ×Phase→W):ℝ×Phase→W :=
  (Ioo (0:ℝ) T ×ˢ (univ:Set Phase)).indicator (fun p=>g (p.1,α p.2 p.1))
lemma PhaseFlowOn.measurable_phaseTimePullback {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) {W:Type*} [Zero W] [MeasurableSpace W]
    {g:ℝ×Phase→W} (hg:Measurable g):Measurable (phaseTimePullback F.flow T g):=by
  classical
  have hm:=(hg.comp (measurable_fst.prodMk F.measurable_joint_flow_zero)).indicator
    ((measurableSet_Ioo:MeasurableSet (Ioo (0:ℝ) T)).prod MeasurableSet.univ)
  convert hm using 1
  funext p
  by_cases hp:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase)
  · simp only [phaseTimePullback,Function.comp_apply,indicator_of_mem hp]
  · simp only [phaseTimePullback,indicator_of_notMem hp]
lemma PhaseFlowOn.lintegral_phaseTimePullback {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) {g:ℝ×Phase→ENNReal} (hg:Measurable g):(∫⁻ p:ℝ×Phase,phaseTimePullback F.flow T g p)=
      ∫⁻ p in Ioo (0:ℝ) T ×ˢ (univ:Set Phase),g p:=by
  classical
  have hS:=(measurableSet_Ioo:MeasurableSet (Ioo (0:ℝ) T)).prod (MeasurableSet.univ:MeasurableSet (univ:Set Phase))
  rw [←lintegral_indicator hS]
  calc
    _ = ∫⁻ t:ℝ,∫⁻ z:Phase,phaseTimePullback F.flow T g (t,z) :=
      lintegral_prod _ (F.measurable_phaseTimePullback hg).aemeasurable
    _ = ∫⁻ t:ℝ,∫⁻ z:Phase,(Ioo (0:ℝ) T ×ˢ (univ:Set Phase)).indicator g (t,z):=by
      apply lintegral_congr
      intro t
      by_cases ht:t∈Ioo (0:ℝ) T
      · simpa only [phaseTimePullback,indicator_of_mem (show (t,_)∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase) from ⟨ht,mem_univ _⟩)]
          using F.lintegral_comp (Ioo_subset_Icc_self ht) (fun z=>g (t,z))
      · have hp:∀z:Phase,(t,z)∉Ioo (0:ℝ) T ×ˢ (univ:Set Phase):=fun z h=>ht h.1
        simp only [phaseTimePullback,indicator_of_notMem (hp _)]
    _ = _:=(lintegral_prod _ (hg.indicator hS).aemeasurable).symm
lemma PhaseFlowOn.phaseTimePullback_integrable_iff {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) {W:Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W]
    {g:ℝ×Phase→W} (hg:Measurable g):Integrable (phaseTimePullback F.flow T g) ↔
      IntegrableOn g (Ioo (0:ℝ) T ×ˢ (univ:Set Phase)):=by
  classical
  have hS:=(measurableSet_Ioo:MeasurableSet (Ioo (0:ℝ) T)).prod (MeasurableSet.univ:MeasurableSet (univ:Set Phase))
  have he:(∫⁻ p:ℝ×Phase,ENNReal.ofReal ‖phaseTimePullback F.flow T g p‖)=
      ∫⁻ p in Ioo (0:ℝ) T ×ˢ (univ:Set Phase),ENNReal.ofReal ‖g p‖:=by
    rw [←F.lintegral_phaseTimePullback hg.norm.ennreal_ofReal]
    apply lintegral_congr
    intro p
    by_cases hp:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase)
    · simp only [phaseTimePullback,indicator_of_mem hp]
    · simp only [phaseTimePullback,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero]
  constructor
  · intro h
    refine ⟨hg.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm,←he]
    exact (hasFiniteIntegral_iff_norm _).mp h.2
  · intro h
    refine ⟨(F.measurable_phaseTimePullback hg).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm,he]
    exact (hasFiniteIntegral_iff_norm _).mp h.2
lemma PhaseFlowOn.arrival_polar_mem {E B : Field} {T s r : ℝ}
    (F : PhaseFlowOn E B T) (zX : ReceiverCurve T) (hs : s∈Ioo 0 T)
    (hr : r∈Ioo (0:ℝ) (T-s)) (n : Sphere) :
    (s,(zX (s+r)).1-r • n.1)∈arrivalDomain F.flow zX T := by
  have hn := sphere_norm n
  have hw : r • n.1∈receiverRadialDomain s T := by
    change 0<‖r • n.1‖ ∧ s+‖r • n.1‖<T
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
    exact ⟨hr.1,by linarith [hr.2]⟩
  have him := zX.receiver_image (Ioo_subset_Icc_self hs)
  have hy : receiverRadial zX s (r • n.1) ∈
      ball (zX T).1 (T-s)\{(zX s).1} := by
    rw [←him]
    exact mem_image_of_mem _ hw
  have he : receiverRadial zX s (r • n.1)=
      (zX (s+r)).1-r • n.1 := by
    simp only [receiverRadial,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
  rw [he] at hy
  refine ⟨hs,?_,?_⟩
  · have hh := hy.1
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at hh
    linarith
  · exact fun hh=>hy.2 (mem_singleton_iff.mpr hh.symm)
lemma PhaseFlowOn.arrival_polar_time {E B : Field} {T s r : ℝ}
    (F : PhaseFlowOn E B T) (zX : ReceiverCurve T) (hs : s∈Ioo 0 T)
    (hr : r∈Ioo (0:ℝ) (T-s)) (n : Sphere) :
    arrivalTime F.flow zX T (s,(zX (s+r)).1-r • n.1)=s+r := by
  have hd := F.arrival_polar_mem zX hs hr n
  have hl := F.arrivalLabel_mem zX hd
  have hh : F.flow (arrivalLabel F.flow (s,(zX (s+r)).1-r • n.1)).2 s =
      ((zX (s+r)).1-r • n.1,0) :=
    F.flow_inversePhase (Ioo_subset_Icc_self hs) _
  symm
  apply F.branch_unique (s:=s) zX _ hl.1 ⟨by linarith [hr.1],by linarith [hr.2]⟩
  rw [hh]
  simp only [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,
    sphere_norm,mul_one]
  ring
lemma PhaseFlowOn.arrival_polar_radius {E B : Field} {T s r : ℝ}
    (F : PhaseFlowOn E B T) (zX : ReceiverCurve T) (hs : s∈Ioo 0 T)
    (hr : r∈Ioo (0:ℝ) (T-s)) (n : Sphere) :
    arrivalRadius F.flow zX T (s,(zX (s+r)).1-r • n.1)=r := by
  rw [arrivalRadius,F.arrival_polar_time zX hs hr n]
  ring
lemma PhaseFlowOn.arrival_polar_direction {E B : Field} {T s r : ℝ}
    (F : PhaseFlowOn E B T) (zX : ReceiverCurve T) (hs : s∈Ioo 0 T)
    (hr : r∈Ioo (0:ℝ) (T-s)) (n : Sphere) :
    arrivalDirection F.flow zX T (s,(zX (s+r)).1-r • n.1)=n.1 := by
  rw [arrivalDirection,F.arrival_polar_radius zX hs hr n,F.arrival_polar_time zX hs hr n]
  simp only [sub_sub_cancel,smul_smul,inv_mul_cancel₀ (ne_of_gt hr.1),one_smul]
def arrivalInverseSquare (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Vec→ℝ :=
  (arrivalDomain α zX T).indicator (fun p=>(arrivalRadius α zX T p)⁻¹^2)
lemma PhaseFlowOn.measurable_arrivalInverseSquare {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):Measurable (arrivalInverseSquare F.flow zX T):=by
  classical
  have hc:ContinuousOn (fun p:ℝ×Vec=>(arrivalRadius F.flow zX T p)⁻¹^2)
      (arrivalDomain F.flow zX T):=by
    intro p hp
    apply (((F.arrivalRadius_continuousAt zX hp).inv₀ ?_).pow 2).continuousWithinAt
    exact ne_of_gt (sub_pos.mpr (F.arrival_time_spec zX hp).1.1)
  exact hc.measurable_piecewise continuousOn_const (F.isOpen_arrivalDomain zX).measurableSet
lemma arrivalInverseSquare_nonneg (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (p:ℝ×Vec):0≤ arrivalInverseSquare α zX T p:=by
  classical
  exact indicator_nonneg (fun _ _=>sq_nonneg _) _
lemma PhaseFlowOn.arrivalInverseSquare_lintegral {E B:Field} {T s:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (hs:s∈Ioo 0 T):(∫⁻ y:Vec,ENNReal.ofReal (arrivalInverseSquare F.flow zX T (s,y))) ≤
      (2:ENNReal)*ENNReal.ofReal (T-s)*sphereMeasure univ:=by
  classical
  let g:Vec→ENNReal:=fun y=>ENNReal.ofReal (arrivalInverseSquare F.flow zX T (s,y))
  have hgm:Measurable g:=((F.measurable_arrivalInverseSquare zX).comp
    (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hrestrict:(∫⁻ y:Vec,g y)=∫⁻ y in ball (zX T).1 (T-s),g y:=by
    rw [←lintegral_indicator measurableSet_ball]
    apply lintegral_congr
    intro y
    by_cases hy:y∈ball (zX T).1 (T-s)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      have hh:(s,y)∉arrivalDomain F.flow zX T:=by
        intro h
        apply hy
        rw [mem_ball,dist_eq_norm,norm_sub_rev]
        linarith [h.2.1]
      simp only [g,arrivalInverseSquare,indicator_of_notMem hh,ENNReal.ofReal_zero]
  change (∫⁻ y:Vec,g y)≤_
  rw [hrestrict,zX.receiver_polar_lintegral (Ioo_subset_Icc_self hs) hgm]
  calc
    _ ≤ ∫⁻ _n:Sphere,∫⁻ _r in Ioo (0:ℝ) (T-s),(2:ENNReal) ∂volume ∂sphereMeasure:=by
      apply lintegral_mono
      intro n
      apply lintegral_mono_ae
      apply ae_restrict_of_forall_mem measurableSet_Ioo
      intro r hr
      have hd:=F.arrival_polar_mem zX hs hr n
      have hra:=F.arrival_polar_radius zX hs hr n
      have hD:0≤1-dot n.1 (velocity (zX (s+r)).2) :=
        (cone_denom_pos _ _ (sphere_norm n)).le
      change ENNReal.ofReal (r^2*(1-dot n.1 (velocity (zX (s+r)).2))) *
        ENNReal.ofReal (arrivalInverseSquare F.flow zX T (s,(zX (s+r)).1-r • n.1))≤2
      rw [arrivalInverseSquare,indicator_of_mem hd,hra,←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg r) hD)]
      have he:r^2*(1-dot n.1 (velocity (zX (s+r)).2))*r⁻¹^2=
          1-dot n.1 (velocity (zX (s+r)).2):=by
        field_simp [ne_of_gt hr.1]
      rw [he]
      exact (ENNReal.ofReal_le_ofReal (real_deficit_le_two (sphere_norm n) _)).trans_eq (by norm_num)
    _ = _:=by simp [lintegral_const,Real.volume_Ioo,mul_assoc]
lemma PhaseFlowOn.arrivalInverseSquare_integrable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):Integrable (arrivalInverseSquare F.flow zX T):=by
  classical
  have hm:=F.measurable_arrivalInverseSquare zX
  have hfin:(∫⁻ p:ℝ×Vec,ENNReal.ofReal (arrivalInverseSquare F.flow zX T p))<⊤:=by
    change (∫⁻ p:ℝ×Vec,ENNReal.ofReal (arrivalInverseSquare F.flow zX T p)
      ∂((volume:Measure ℝ).prod (volume:Measure Vec)))<⊤
    rw [lintegral_prod _ hm.ennreal_ofReal.aemeasurable]
    have hr:(∫⁻ s:ℝ,∫⁻ y:Vec,ENNReal.ofReal (arrivalInverseSquare F.flow zX T (s,y)))=
        ∫⁻ s in Ioo (0:ℝ) T,∫⁻ y:Vec,ENNReal.ofReal (arrivalInverseSquare F.flow zX T (s,y)):=by
      rw [←lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro s
      by_cases hs:s∈Ioo (0:ℝ) T
      · rw [indicator_of_mem hs]
      · rw [indicator_of_notMem hs]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro y
        have hh:(s,y)∉arrivalDomain F.flow zX T:=fun h=>hs h.1
        simp only [arrivalInverseSquare,indicator_of_notMem hh,ENNReal.ofReal_zero,Pi.zero_apply]
    rw [hr]
    have hb:∀ s∈Ioo (0:ℝ) T,
        (∫⁻ y:Vec,ENNReal.ofReal (arrivalInverseSquare F.flow zX T (s,y)))≤
          (2:ENNReal)*ENNReal.ofReal T*sphereMeasure univ:=by
      intro s hs
      apply (F.arrivalInverseSquare_lintegral zX hs).trans
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (ENNReal.ofReal_le_ofReal (sub_le_self _ hs.1.le)) zero_le) zero_le
    apply lt_of_le_of_lt (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hb))
    change (∫⁻ _s in Ioo (0:ℝ) T,(2:ENNReal)*ENNReal.ofReal T*sphereMeasure univ)<⊤
    simp only [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top) (measure_lt_top _ _)) ENNReal.ofReal_lt_top
  refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (arrivalInverseSquare_nonneg F.flow zX T _)] using hfin
def phaseArrivalMajorant (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (K:Set Vec) (p:ℝ×Phase):ℝ :=
  arrivalInverseSquare α zX T (p.1,p.2.1)*K.indicator (fun _=>1) p.2.2
lemma PhaseFlowOn.phaseArrivalMajorant_integrable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) {K:Set Vec} (hK:IsCompact K):Integrable (phaseArrivalMajorant F.flow zX T K):=by
  have hk:Integrable (K.indicator (fun _:Vec=>(1:ℝ))) :=
    (integrableOn_const hK.measure_lt_top.ne:IntegrableOn (fun _:Vec=>(1:ℝ)) K).integrable_indicator hK.measurableSet
  have hh:=(F.arrivalInverseSquare_integrable zX).mul_prod hk
  have hm:=(volume_preserving_prodAssoc (α₁:=ℝ) (β₁:=Vec) (γ₁:=Vec)).symm
  exact hm.integrable_comp_of_integrable hh
lemma PhaseFlowOn.source_cone_integrable_of_bound {E B:Field} {T C:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) {K:Set Vec} (hK:IsCompact K)
    {g:ℝ×Phase→Vec} (hg:AEStronglyMeasurable g)
    (hb:∀ᵐ p,‖g p‖≤ C*phaseArrivalMajorant F.flow zX T K p):Integrable g :=
  ((F.phaseArrivalMajorant_integrable zX hK).const_mul C).mono' hg hb
lemma uniform_integral_bound_compact {H W:Type*}
    [TopologicalSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {P:Set H} {K:Set Vec} {F:H × Vec → W}
    (hP:IsCompact P) (hK:IsCompact K)
    (hF:ContinuousOn F (P ×ˢ univ)) (hz:∀ p ∈ P,∀ v ∉ K,F (p,v)=0):∃ C:ℝ,0≤ C ∧ ∀ p ∈ P,‖∫ v:Vec,F (p,v)‖≤ C:=by
  obtain ⟨C,hC⟩:=((hP.prod hK).image_of_continuousOn (hF.mono (by intro z hz; exact ⟨hz.1,mem_univ _⟩))).isBounded.exists_norm_le
  refine ⟨max C 0*volume.real K,mul_nonneg (le_max_right _ _) (measureReal_nonneg),?_⟩
  intro p hp
  have hc:Continuous (fun v:Vec=>F (p,v)) :=
    hF.comp_continuous (continuous_const.prodMk continuous_id) (fun v=>⟨hp,mem_univ _⟩)
  have hi:Integrable (fun v:Vec=>F (p,v)) :=
    hc.integrable_of_hasCompactSupport (compactSupport_of_zero_off hK (hz p hp))
  have hfi:(∫ v:Vec,F (p,v))=∫ v in K,F (p,v):=by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (hz p hp)
  rw [hfi]
  apply le_trans (norm_integral_le_integral_norm _)
  calc
    (∫ v in K,‖F (p,v)‖) ≤ ∫ v in K,max C 0:=by
      apply integral_mono_ae hi.norm.integrableOn
        (integrableOn_const (hK.measure_lt_top.ne))
      filter_upwards [ae_restrict_mem hK.measurableSet] with v hv
      exact le_trans (hC _ ⟨(p,v),⟨hp,hv⟩,rfl⟩) (le_max_left _ _)
    _ = max C 0*volume.real K:=by simp [mul_comm]
def normalisedElectricKernel (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(1-dot n u)^3) • (n-u) +
    (r/(1-dot n u)^3) • ((dot n b) • (n-u)-(1-dot n u) • b)
lemma normalisedElectricKernel_eq {r:ℝ} (hr:r≠0) (n u b:Vec):normalisedElectricKernel r n u b=r^2 • physicalElectricKernel r n u b:=by
  ext i
  simp only [normalisedElectricKernel,physicalElectricKernel,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
lemma continuousOn_normalisedElectricKernel {H:Type*} [TopologicalSpace H]
    {r:H → ℝ} {n u b:H → Vec} {S:Set H}
    (hr:ContinuousOn r S) (hn:ContinuousOn n S) (hu:ContinuousOn u S)
    (hb:ContinuousOn b S) (hd:∀ z ∈ S,1-dot (n z) (u z)≠0):ContinuousOn (fun z=>normalisedElectricKernel (r z) (n z) (u z) (b z)) S:=by
  have hdot (f g:H → Vec) (hf:ContinuousOn f S) (hg:ContinuousOn g S):ContinuousOn (fun z=>dot (f z) (g z)) S :=
    (contDiff_dot_pair (k:=1)).continuous.comp_continuousOn (hf.prodMk hg)
  have hD:ContinuousOn (fun z=>1-dot (n z) (u z)) S :=
    continuousOn_const.sub (hdot n u hn hu)
  have hp:∀ z ∈ S,(1-dot (n z) (u z))^3≠0:=fun z hz=>pow_ne_zero 3 (hd z hz)
  exact (((continuousOn_const.sub (hdot u u hu hu)).div (hD.pow 3) hp).smul (hn.sub hu)).add
    ((hr.div (hD.pow 3) hp).smul (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
lemma PhaseFlowOn.flow_contDiffOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (z:Phase):ContDiffOn ℝ 1 (F.flow z) (Ioo 0 T):=by
  have hf:ContinuousOn (F.flow z) (Ioo 0 T):=(F.continuousOn_time z).mono Ioo_subset_Icc_self
  have hp:ContinuousOn (fun t=>(t,(F.flow z t).1)) (Ioo 0 T):=continuousOn_id.prodMk hf.fst
  have hE:ContinuousOn (fun t=>s.E (t,(F.flow z t).1)) (Ioo 0 T) :=
    hs.E_smooth.continuousOn.comp hp (fun t ht=>⟨Ioo_subset_Icc_self ht,mem_univ _⟩)
  have hB:ContinuousOn (fun t=>s.B (t,(F.flow z t).1)) (Ioo 0 T) :=
    hs.B_smooth.continuousOn.comp hp (fun t ht=>⟨Ioo_subset_Icc_self ht,mem_univ _⟩)
  have hu:ContinuousOn (fun t=>velocity (F.flow z t).2) (Ioo 0 T) :=
    (contDiff_velocity (k:=1)).continuous.comp_continuousOn hf.snd
  have hK:ContinuousOn (fun t=>s.E (t,(F.flow z t).1)+
      cross (velocity (F.flow z t).2) (s.B (t,(F.flow z t).1))) (Ioo 0 T) :=
    hE.add ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.prodMk hB))
  have hd (t:ℝ) (ht:t∈Ioo 0 T):=(F.ode z t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
  refine ⟨fun t ht=>(hd t ht).differentiableWithinAt,?_⟩
  apply (hu.prodMk hK).congr
  intro t ht
  exact (hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht)
def prefixClamp (T t:ℝ):ℝ:=max 0 (min T t)
lemma prefixClamp_mem {T:ℝ} (hT:0≤T) (t:ℝ):prefixClamp T t∈Icc 0 T :=
 ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
lemma prefixClamp_eq {T t:ℝ} (ht:t∈Icc 0 T):prefixClamp T t=t:=by
 simp [prefixClamp,min_eq_right ht.2,max_eq_right ht.1]
def prefixFlow (α:Phase → ℝ → Phase) (T:ℝ) (z:Phase) (t:ℝ):Phase :=
 α z (prefixClamp T t)
def prefixCurve (T:ℝ) (zX:ℝ → Phase) (t:ℝ):Phase :=
 zX (prefixClamp T t)
lemma ReceiverCurve.continuous_prefixCurve {T:ℝ} (zX:ReceiverCurve T) (hT:0 ≤ T):Continuous (prefixCurve T zX) :=
 zX.cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (prefixClamp_mem hT)
lemma PhaseFlowOn.continuous_prefixFlow {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T):Continuous (fun p:ℝ × Phase=>prefixFlow F.flow T p.2 p.1):=by
 apply (F.continuousOn_joint hT hs.E_smooth.continuousOn hs.B_smooth.continuousOn).comp_continuous
  ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
 intro p
 exact ⟨prefixClamp_mem hT p.1,mem_univ _⟩
abbrev ConeCoordinate:=ℝ × ℝ × Sphere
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
def actualCutoffCoordinates (α : Phase→ℝ→Phase) (T:ℝ) (zX : ℝ → Phase) (zY : Phase) (σ : ℝ):Fin 4→ℝ :=
  physicalCutoffCoordinates T (branchTime α zX zY T σ-σ) (branchDirection α zX zY T σ)
    (α zY σ).2 (zX (branchTime α zX zY T σ)).2
lemma PhaseFlowOn.actualCutoffCoordinates_pos {s:Solution} {T σ : ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (zY : Phase)
    (hσ : σ∈branchDomain F.flow zX zY T)
    (hne:(zX σ).1≠(F.flow zY σ).1):∀ i,0<actualCutoffCoordinates F.flow T zX zY σ i :=
  physicalCutoffCoordinates_pos (F.branchDirection_norm zX zY hσ hne)
    (sub_pos.mpr (F.branch_time_mem zX zY hσ hne).1)
lemma PhaseFlowOn.actualCutoffCoordinates_contDiffAt {s:Solution} {T σ : ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (zY : Phase)
    (hσ : σ∈branchDomain F.flow zX zY T)
    (hne:(zX σ).1≠(F.flow zY σ).1):∀ i,ContDiffAt ℝ 1 (fun r=>actualCutoffCoordinates F.flow T zX zY r i) σ:=by
  let τ:=branchTime F.flow zX zY T
  have ht:=F.branch_time_mem zX zY hσ hne
  have hτ : ContDiffAt ℝ 1 τ σ:=(F.branch_differential zX zY hσ hne).1
  have hX:ContDiffAt ℝ 1 (fun r=>zX (τ r)) σ :=
    ((zX.curve_contDiffOn).contDiffAt (isOpen_Ioo.mem_nhds ⟨hσ.1.1.trans ht.1,ht.2⟩)).comp σ hτ
  have hY:=(F.flow_contDiffOn hs zY).contDiffAt (isOpen_Ioo.mem_nhds hσ.1)
  have hr:ContDiffAt ℝ 1 (fun r=>τ r-r) σ:=hτ.sub contDiffAt_id
  have hn:ContDiffAt ℝ 1 (branchDirection F.flow zX zY T) σ :=
    (hr.inv (sub_pos.mpr ht.1).ne').smul (hX.fst.sub hY.fst)
  have hunit:=F.branchDirection_norm zX zY hσ hne
  have hu:=(contDiff_velocity (k:=1)).contDiffAt.comp σ hY.snd
  have ha:=(contDiff_velocity (k:=1)).contDiffAt.comp σ hX.snd
  have hd:=(contDiffAt_const (c:=(1:ℝ))).sub ((contDiff_dot_pair (k:=1)).contDiffAt.comp σ (hn.prodMk hu))
  have hD:=(contDiffAt_const (c:=(1:ℝ))).sub ((contDiff_dot_pair (k:=1)).contDiffAt.comp σ (hn.prodMk ha))
  intro i
  fin_cases i <;> simp only [actualCutoffCoordinates,physicalCutoffCoordinates]
  · exact contDiffAt_const.div ((contDiff_q (k:=1)).contDiffAt.comp σ hY.snd) (q_pos _).ne'
  · exact (hd.div_const 2).sqrt (div_pos (cone_denom_pos _ _ hunit) (by norm_num)).ne'
  · exact (hD.div_const 2).sqrt (div_pos (cone_denom_pos _ _ hunit) (by norm_num)).ne'
  · exact hr.div_const _
def forceTransportKernel (r:ℝ) (n a v:Vec):Vec :=
 (r^2*(q v)^2*(1-dot n (velocity v))^2)⁻¹ • receiverQ a n (n-velocity v)
def forceSourceKernel (r:ℝ) (n a v b:Vec):Vec :=
  (r*(1-dot n (velocity v))^2)⁻¹ • receiverQ a n (sourceNumerator n (velocity v) b)
lemma physical_force_kernel (r:ℝ) (n a v b:Vec) (hr:r≠0) (hn : ‖n‖=1):(1-dot n (velocity v)) • receiverQ a n (physicalElectricKernel r n (velocity v) b) =
      forceTransportKernel r n a v+forceSourceKernel r n a v b:=by
  have hd:=(cone_denom_pos v n hn).ne'
  have hq:=(q_pos v).ne'
  have h1:(1-dot n (velocity v))*((1-dot (velocity v) (velocity v))/(r^2*(1-dot n (velocity v))^3)) =
      (r^2*(q v)^2*(1-dot n (velocity v))^2)⁻¹:=by
    rw [velocity_self]
    field_simp
    ring
  have h2:(1-dot n (velocity v))*(r*(1-dot n (velocity v))^3)⁻¹ =
      (r*(1-dot n (velocity v))^2)⁻¹:=by
    field_simp
  simp only [physicalElectricKernel,receiverQ_add,receiverQ_smul,smul_add,smul_smul,h1,h2,
    forceTransportKernel,forceSourceKernel,sourceNumerator]
lemma dyadicFactor_curve_log_bound {C:ℝ}
    (hC:∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C)
    {g:ℝ → ℝ} {t:ℝ} (hg:DifferentiableAt ℝ g t) (hx:0<g t) (n:ℕ) :
    |deriv (fun r=>dyadicFactor n (g r)) t|≤ C*|deriv g t/g t|:=by
  change |deriv (dyadicFactor n ∘ g) t| ≤ _
  rw [deriv_comp t ((contDiff_dyadicFactor n).differentiable (by simp) (g t)) hg]
  calc
    _ = |(g t*deriv (dyadicFactor n) (g t))*(deriv g t/g t)|:=by
      congr 1
      field_simp [hx.ne']
    _ = |g t*deriv (dyadicFactor n) (g t)| * |deriv g t/g t|:=abs_mul _ _
    _ ≤ _:=mul_le_mul_of_nonneg_right (hC n (g t)) (abs_nonneg _)
lemma dyadicMultiFactor_curve_zero_derivative {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (n : ι→ℕ)
    (hz:dyadicMultiFactor n (fun i=>g i t)=0):deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t=0:=by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall (fun r=>by
    dsimp only
    rw [hz]
    exact dyadicMultiFactor_nonneg _ _)
lemma dyadicMultiFactor_curve_log_bound {C:ℝ}
    (hC:∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C)
    {ι : Type*} [Fintype ι] {g : ι → ℝ → ℝ} {t:ℝ}
    (hg:∀ i,DifferentiableAt ℝ (g i) t) (hx:∀ i,0<g i t) (n : ι→ℕ) :
    |deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t| ≤
      C * ∑ i,|deriv (g i) t/g i t|:=by
  classical
  have hd (i : ι):DifferentiableAt ℝ (fun r=>dyadicFactor (n i) (g i r)) t :=
    ((contDiff_dyadicFactor (n i)).differentiable (by simp) (g i t)).comp t (hg i)
  unfold dyadicMultiFactor
  dsimp only
  rw [deriv_fun_finsetProd (u:=Finset.univ) (fun i _=>hd i)]
  simp only [smul_eq_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp0:0≤∏ j∈Finset.univ.erase i,dyadicFactor (n j) (g j t) :=
    Finset.prod_nonneg (fun j _=>dyadicFactor_nonneg _ _)
  have hp1:(∏ j∈Finset.univ.erase i,dyadicFactor (n j) (g j t))≤1 :=
    Finset.prod_le_one (fun j _=>dyadicFactor_nonneg _ _) (fun j _=>dyadicFactor_le_one _ _)
  rw [abs_mul,abs_of_nonneg hp0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans
    (dyadicFactor_curve_log_bound hC (hg i) (hx i) (n i))
lemma dyadicBand_multi_card_le {ι : Type*} [Fintype ι] (S:Finset (ι→ℕ)) {x : ι→ℝ}
    (hS:∀ n∈S,∀ i,DyadicBand (n i) (x i)):S.card≤5^Fintype.card ι:=by
  classical
  let A : ι→Finset ℕ:=fun i=>S.image (fun n=>n i)
  have hA:∀ i,(A i).card≤5:=by
    intro i
    apply dyadicBand_card_le
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact hS m hm i
  calc
    S.card ≤ (Fintype.piFinset A).card:=Finset.card_le_card (by
      intro n hn
      exact Fintype.mem_piFinset.mpr (fun i=>Finset.mem_image.mpr ⟨n,hn,rfl⟩))
    _ = ∏ i,(A i).card:=Fintype.card_piFinset A
    _ ≤ ∏ _i : ι,5:=Finset.prod_le_prod' (fun i _=>hA i)
    _ = _:=by simp
lemma selectedDyadicCutoff_uniform_log_bound {C:ℝ}
    (hC0:0≤ C) (hC:∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C)
    {ι : Type*} [Fintype ι] {g : ι→ℝ→ℝ} {t:ℝ}
    (hg:∀ i,DifferentiableAt ℝ (g i) t) (hp:∀ i,0<g i t) (S:Set (ι→ℕ)) :
    |deriv (fun r=>selectedDyadicCutoff S (fun i=>g i r)) t| ≤
      (5:ℝ)^Fintype.card ι*C*∑ i,|deriv (g i) t/g i t|:=by
  classical
  obtain ⟨N,_hN,he⟩:=selectedDyadicCutoff_curve_eventually (fun i=>(hg i).continuousAt) hp S
  rw [he.deriv_eq,deriv_fun_sum (fun n _=>differentiableAt_dyadicMultiFactor_curve hg n)]
  let A:=(selectedDyadicBox N S).filter (fun n=>∀ i,DyadicBand (n i) (g i t))
  have hac:A.card≤5^Fintype.card ι:=dyadicBand_multi_card_le A
    (fun n hn=>(Finset.mem_filter.mp hn).2)
  have hz (n : ι→ℕ) (hnb : ¬∀ i,DyadicBand (n i) (g i t)):deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t=0:=by
    apply dyadicMultiFactor_curve_zero_derivative
    by_contra h
    exact hnb (dyadicMultiFactor_positive_bands
      (lt_of_le_of_ne (dyadicMultiFactor_nonneg _ _) (Ne.symm h)))
  have heq:(∑ n∈selectedDyadicBox N S,deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t)=
      ∑ n∈A,deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t:=by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hna
    exact hz n (by simpa only [A,Finset.mem_filter,hn,true_and] using hna)
  rw [heq]
  calc
    _ ≤ ∑ n∈A,|deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n∈A,C*∑ i,|deriv (g i) t/g i t| :=
      Finset.sum_le_sum (fun n _=>dyadicMultiFactor_curve_log_bound hC hg hp n)
    _ = (A.card:ℝ)*(C*∑ i,|deriv (g i) t/g i t|):=by simp
    _ ≤ (5:ℝ)^Fintype.card ι*(C*∑ i,|deriv (g i) t/g i t|):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hac
    _ = _:=by ring
lemma selectedDyadicCutoff_mem_unit {ι : Type*} [Fintype ι] {x : ι→ℝ}
    (hp:∀ i,0<x i) (h1:∀ i,x i≤1) (S:Set (ι→ℕ)):selectedDyadicCutoff S x∈Icc (0:ℝ) 1:=by
  classical
  obtain ⟨N,hN,he⟩:=selectedDyadicCutoff_curve_eventually
    (t:=0) (g:=fun i (_r:ℝ)=>x i) (fun _=>continuousAt_const) hp S
  have hh:=he.eq_of_nhds
  change selectedDyadicCutoff S x = ∑ n∈selectedDyadicBox N S,dyadicMultiFactor n x at hh
  rw [hh]
  refine ⟨Finset.sum_nonneg (fun n _=>dyadicMultiFactor_nonneg n x),?_⟩
  calc
    _ ≤ ∑ n∈dyadicBox ι N,dyadicMultiFactor n x:=Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun n _ _=>dyadicMultiFactor_nonneg n x)
    _ = 1:=sum_dyadicMultiFactor_eq_one N x h1 hN
lemma PhaseFlowOn.retardedMomentum_hasDerivAt {E B:Field} {T σ : ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase)
    (hσ : σ∈branchDomain F.flow zX zY T)
    (hne:(zX σ).1≠(F.flow zY σ).1):let τ:=branchTime F.flow zX zY T
    let n:=branchDirection F.flow zX zY T σ
    let d:=1-dot n (velocity (F.flow zY σ).2)
    let D:=1-dot n (velocity (zX (τ σ)).2)
    HasDerivAt (fun r=>(zX (τ r)).2)
      ((d/D) • (zX.force (τ σ))) σ:=by
  have ht:=F.branch_time_mem zX zY hσ hne
  have hti:branchTime F.flow zX zY T σ∈Ioo 0 T:=⟨hσ.1.1.trans ht.1,ht.2⟩
  have hW:HasDerivAt (fun r=>(zX r).2)
      (zX.force (branchTime F.flow zX zY T σ))
      (branchTime F.flow zX zY T σ) :=
    ((zX.ode_snd _ (Ioo_subset_Icc_self hti)).hasDerivAt (Icc_mem_nhds hti.1 hti.2))
  exact hW.scomp σ (F.branch_differential zX zY hσ hne).2
lemma datum_velocity_support {f:Phase → ℝ} (hc:HasCompactSupport f):∃ K:Set Vec,IsCompact K ∧ ∀ y v,v∉K → f (y,v)=0:=by
  refine ⟨Prod.snd '' tsupport f,hc.image continuous_snd,?_⟩
  intro y v hv
  by_contra h
  exact hv ⟨(y,v),subset_tsupport _ h,rfl⟩
lemma datum_integrand_continuousOn {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f:Phase → ℝ} {H:Vec × Vec → W} (hf:Continuous f)
    (hH:ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ)):ContinuousOn (fun p:(Vec × Vec) × Vec=>f (p.1.1,p.2) • H (p.1.2,p.2))
      ((univ ×ˢ sphere (0:Vec) 1) ×ˢ univ):=by
  exact (hf.comp (continuous_fst.fst.prodMk continuous_snd)).continuousOn.smul
    (hH.comp (continuous_fst.snd.prodMk continuous_snd).continuousOn
      (fun _ h=>⟨h.1.2,mem_univ _⟩))
lemma uniform_datum_velocity_integral_bound {W:Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {f:Phase → ℝ} {H:Vec × Vec → W} (hf:Continuous f) (hc:HasCompactSupport f)
    (hH:ContinuousOn H (sphere (0:Vec) 1 ×ˢ univ)):∃ C:ℝ,0≤ C ∧ ∀ y n:Vec,‖n‖=1 → ‖∫ v:Vec,f (y,v) • H (n,v)‖≤ C:=by
  obtain ⟨K,hK,hz⟩:=datum_velocity_support hc
  let Kx:Set Vec:=Prod.fst '' tsupport f
  have hKx:IsCompact Kx:=hc.image continuous_fst
  have hF:=datum_integrand_continuousOn hf hH
  have hP:IsCompact (Kx ×ˢ sphere (0:Vec) 1):=hKx.prod (isCompact_sphere (0:Vec) 1)
  obtain ⟨C,hC,hbound⟩:=uniform_integral_bound_compact hP hK
    (hF.mono (by intro p hp; exact ⟨⟨mem_univ _,hp.1.2⟩,hp.2⟩))
    (show ∀ p ∈ Kx ×ˢ sphere (0:Vec) 1,∀ v ∉ K,
      f (p.1,v) • H (p.2,v)=0 from by intro p hp v hv; rw [hz p.1 v hv,zero_smul])
  refine ⟨C,hC,?_⟩
  intro y n hn
  by_cases hy:y∈Kx
  · exact hbound (y,n) ⟨hy,by simpa only [mem_sphere,dist_zero_right] using hn⟩
  · have he (v:Vec):f (y,v)=0:=by
      by_contra h
      exact hy ⟨(y,v),subset_tsupport _ h,rfl⟩
    simpa only [he,zero_smul,integral_zero,norm_zero] using hC
lemma continuousOn_receiverQ {H:Type*} [TopologicalSpace H] {S:Set H}
    {a n h:H → Vec} (ha:ContinuousOn a S) (hn:ContinuousOn n S) (hh:ContinuousOn h S):ContinuousOn (fun p=>receiverQ (a p) (n p) (h p)) S:=by
  exact ((continuousOn_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
    (hn.prodMk ha))).smul hh).add
      (((contDiff_dot_pair (k:=1)).continuous.comp_continuousOn (ha.prodMk hh)).smul hn)
abbrev ConeKernelState:=(ℝ×ℝ)×(Vec×Phase)
def coneKernelDomain (T:ℝ):Set ConeKernelState :=
  (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ (sphere (0:Vec) 1 ×ˢ univ)
lemma EnergyPrefix.uniform_cone_kernel_bound {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) {A:ConeKernelState→Vec}
    (hA:ContinuousOn A (coneKernelDomain T)):∃ C:ℝ,0≤ C ∧ ∀ t∈Icc 0 T,∀ σ∈Icc 0 T,∀ n:Vec,‖n‖=1 →
      ∀ z:Phase,‖s.f (σ,z) • A ((t,σ),(n,z))‖≤ C:=by
  obtain ⟨K,hK,hzero⟩:=hs.compact
  let S:Set ConeKernelState:=(Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ (sphere (0:Vec) 1 ×ˢ K)
  have hS:IsCompact S:=(isCompact_Icc.prod isCompact_Icc).prod ((isCompact_sphere _ _).prod hK)
  have hsub:S⊆coneKernelDomain T:=fun p hp=>⟨hp.1,hp.2.1,mem_univ _⟩
  have hf:ContinuousOn (fun p:ConeKernelState=>s.f (p.1.2,p.2.2)) S :=
    hs.f_smooth.continuousOn.comp
      (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn
      (fun _ hp=>⟨hp.1.2,mem_univ _⟩)
  obtain ⟨C,hC⟩:=hS.exists_bound_of_continuousOn (hf.smul (hA.mono hsub))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro t ht σ hσ n hn z
  by_cases hz:z∈K
  · exact (hC ((t,σ),(n,z)) ⟨⟨ht,hσ⟩,⟨by simpa only [mem_sphere,dist_zero_right] using hn,hz⟩⟩).trans (le_max_left _ _)
  · have hf0:s.f (σ,z)=0:=by
      by_contra hne
      exact hz (hzero σ hσ (subset_tsupport _ hne))
    simp only [hf0,zero_smul,norm_zero]
    exact le_max_right _ _
def normalisedSignedForce (r:ℝ) (a u n b:Vec):Vec :=
  ((1-dot n u)/(1-dot n a)) • receiverQ a n (normalisedElectricKernel r n u b)
lemma normalisedSignedForce_eq {r:ℝ} (a u n b:Vec)
    (hr:r≠0) (hd:1-dot n u≠0) (hD:1-dot n a≠0):normalisedSignedForce r a u n b=r^2 • signedForceKernel r a u n b:=by
  rw [normalisedSignedForce,normalisedElectricKernel_eq hr,receiverQ_smul,smul_comm]
  congr 1
  exact physical_kernel_signed_transform _ _ _ _ _ hr hd hD
lemma continuousOn_normalisedSignedForce {Q:Type*} [TopologicalSpace Q]
    {r:Q→ℝ} {a u n b:Q→Vec} {S:Set Q}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S) (hu:ContinuousOn u S)
    (hn:ContinuousOn n S) (hb:ContinuousOn b S)
    (hd:∀p∈S,1-dot (n p) (u p)≠0) (hD:∀p∈S,1-dot (n p) (a p)≠0):ContinuousOn (fun p=>normalisedSignedForce (r p) (a p) (u p) (n p) (b p)) S:=by
  have hdot {f g:Q→Vec} (hf:ContinuousOn f S) (hg:ContinuousOn g S):ContinuousOn (fun p=>dot (f p) (g p)) S:=by
    simpa only [dot_eq_inner] using hf.inner hg
  exact ((continuousOn_const.sub (hdot hn hu)).div
    (continuousOn_const.sub (hdot hn ha)) hD).smul
      (continuousOn_receiverQ ha hn (continuousOn_normalisedElectricKernel hr hn hu hb hd))
def sourceAcceleration (s:Solution) (p:ℝ×Phase):Vec :=
  fderiv ℝ velocity p.2.2 (s.E (p.1,p.2.1)+cross (velocity p.2.2) (s.B (p.1,p.2.1)))
lemma EnergyPrefix.continuousOn_sourceAcceleration {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T):ContinuousOn (sourceAcceleration s) (Icc 0 T ×ˢ (univ:Set Phase)):=by
  have hp:Continuous (fun p:ℝ×Phase=>(p.1,p.2.1)):=continuous_fst.prodMk continuous_snd.fst
  have hE:ContinuousOn (fun p:ℝ×Phase=>s.E (p.1,p.2.1)) (Icc 0 T ×ˢ (univ:Set Phase)) :=
    hs.E_smooth.continuousOn.comp hp.continuousOn (fun _ hp=>⟨hp.1,mem_univ _⟩)
  have hB:ContinuousOn (fun p:ℝ×Phase=>s.B (p.1,p.2.1)) (Icc 0 T ×ˢ (univ:Set Phase)) :=
    hs.B_smooth.continuousOn.comp hp.continuousOn (fun _ hp=>⟨hp.1,mem_univ _⟩)
  have hu:=(contDiff_velocity (k:=1)).continuous.comp (continuous_snd.snd:Continuous (fun p:ℝ×Phase=>p.2.2))
  exact (((contDiff_velocity (k:=1)).continuous_fderiv (by simp)).comp_continuousOn
    continuous_snd.snd.continuousOn).clm_apply
      (hE.add ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.continuousOn.prodMk hB)))
lemma PhaseFlowOn.normalised_source_force_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):ContinuousOn (fun p:ConeKernelState=>normalisedSignedForce (p.1.1-p.1.2)
      (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1
      (sourceAcceleration s (p.1.2,p.2.2))) (coneKernelDomain T):=by
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2)
      (coneKernelDomain T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn
        (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd)
  have hu:Continuous (fun p:ConeKernelState=>velocity p.2.2.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd
  have hb:ContinuousOn (fun p:ConeKernelState=>sourceAcceleration s (p.1.2,p.2.2)) (coneKernelDomain T) :=
    (hs.continuousOn_sourceAcceleration).comp
    (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn (fun _ hp=>⟨hp.1.2,mem_univ _⟩)
  refine continuousOn_normalisedSignedForce (continuous_fst.fst.sub continuous_fst.snd).continuousOn
    ha hu.continuousOn continuous_snd.fst.continuousOn hb ?_ ?_
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
def arrivalPhaseDomain (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):Set (ℝ×Phase) :=
  (fun p=>(p.1,p.2.1)) ⁻¹' arrivalDomain α zX T
def arrivalKernelState (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (p:ℝ×Phase):ConeKernelState :=
  ((arrivalTime α zX T (p.1,p.2.1),p.1),(arrivalDirection α zX T (p.1,p.2.1),p.2))
lemma PhaseFlowOn.isOpen_arrivalPhaseDomain {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):IsOpen (arrivalPhaseDomain F.flow zX T) :=
  (F.isOpen_arrivalDomain zX).preimage (continuous_fst.prodMk continuous_snd.fst)
lemma PhaseFlowOn.arrivalKernelState_mem {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) {p:ℝ×Phase}
    (hp:p∈arrivalPhaseDomain F.flow zX T):arrivalKernelState F.flow zX T p∈coneKernelDomain T:=by
  have ht:=F.arrival_time_spec zX hp
  exact ⟨⟨⟨(hp.1.1.trans ht.1.1).le,ht.1.2.le⟩,Ioo_subset_Icc_self hp.1⟩,
    ⟨by simpa only [arrivalKernelState,mem_sphere,dist_zero_right] using F.norm_arrivalDirection zX hp,mem_univ _⟩⟩
lemma PhaseFlowOn.arrivalKernelState_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):ContinuousOn (arrivalKernelState F.flow zX T) (arrivalPhaseDomain F.flow zX T):=by
  intro p hp
  have hc:ContinuousAt (fun p:ℝ×Phase=>(p.1,p.2.1)) p :=
    continuousAt_fst.prodMk continuousAt_snd.fst
  exact (((F.arrivalTime_continuousAt zX hp).comp (f:=fun p:ℝ×Phase=>(p.1,p.2.1)) hc).prodMk continuousAt_fst).prodMk
    (((F.arrivalDirection_continuousAt zX hp).comp (f:=fun p:ℝ×Phase=>(p.1,p.2.1)) hc).prodMk continuousAt_snd) |>.continuousWithinAt
def arrivalConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (A:ConeKernelState→Vec):ℝ×Phase→Vec :=
  (arrivalPhaseDomain α zX T).indicator (fun p=>
    (arrivalRadius α zX T (p.1,p.2.1))⁻¹^2 • (s.f p • A (arrivalKernelState α zX T p)))
lemma PhaseFlowOn.measurable_arrivalConeKernel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):Measurable (arrivalConeKernel s F.flow zX T A):=by
  classical
  have hr:ContinuousOn (fun p:ℝ×Phase=>arrivalRadius F.flow zX T (p.1,p.2.1))
      (arrivalPhaseDomain F.flow zX T):=by
    intro p hp
    exact ((F.arrivalRadius_continuousAt zX hp).comp (f:=fun p:ℝ×Phase=>(p.1,p.2.1))
      (continuousAt_fst.prodMk continuousAt_snd.fst)).continuousWithinAt
  have hr0:∀p∈arrivalPhaseDomain F.flow zX T,
      arrivalRadius F.flow zX T (p.1,p.2.1)≠0:=fun p hp=>
    (sub_pos.mpr (F.arrival_time_spec zX hp).1.1).ne'
  have hf:ContinuousOn s.f (arrivalPhaseDomain F.flow zX T) :=
    hs.f_smooth.continuousOn.mono (fun _ hp=>⟨Ioo_subset_Icc_self hp.1,mem_univ _⟩)
  have hc:=((hr.inv₀ hr0).pow 2).smul (hf.smul
    (hA.comp (F.arrivalKernelState_continuousOn zX) (fun _ hp=>F.arrivalKernelState_mem zX hp)))
  exact hc.measurable_piecewise continuousOn_const (F.isOpen_arrivalPhaseDomain zX).measurableSet
lemma PhaseFlowOn.arrivalConeKernel_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):Integrable (arrivalConeKernel s F.flow zX T A):=by
  classical
  obtain ⟨K,hK,hzero⟩:=hs.compact
  obtain ⟨C,hC,hb⟩:=hs.uniform_cone_kernel_bound hA
  apply F.source_cone_integrable_of_bound zX (hK.image continuous_snd)
    (F.measurable_arrivalConeKernel hs zX hA).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp:p∈arrivalPhaseDomain F.flow zX T
  · have hspec:=F.arrival_time_spec zX hp
    have ht:arrivalTime F.flow zX T (p.1,p.2.1)∈Icc 0 T :=
      ⟨(hp.1.1.trans hspec.1.1).le,hspec.1.2.le⟩
    have he:(p.1,p.2.1)∈arrivalDomain F.flow zX T:=hp
    rw [arrivalConeKernel,indicator_of_mem hp,phaseArrivalMajorant,arrivalInverseSquare,
      indicator_of_mem he]
    by_cases hv:p.2.2∈Prod.snd '' K
    · rw [indicator_of_mem hv,mul_one,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hh:=hb _ ht _ (Ioo_subset_Icc_self hp.1) _ (F.norm_arrivalDirection zX hp) p.2
      exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (mul_comm _ _)
    · have hf0:s.f p=0:=by
        by_contra hne
        exact hv ⟨p.2,hzero _ (Ioo_subset_Icc_self hp.1) (subset_tsupport _ hne),rfl⟩
      simp only [hf0,zero_smul,smul_zero,norm_zero,indicator_of_notMem hv,mul_zero,le_refl]
  · have he:(p.1,p.2.1)∉arrivalDomain F.flow zX T:=hp
    simp only [arrivalConeKernel,indicator_of_notMem hp,norm_zero,phaseArrivalMajorant,
      arrivalInverseSquare,indicator_of_notMem he,zero_mul,mul_zero,le_refl]
def actualArrivalSignedForce (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Phase→Vec :=
  (arrivalPhaseDomain α zX T).indicator (fun p=>s.f p •
    signedForceKernel (arrivalRadius α zX T (p.1,p.2.1))
      (velocity (zX (arrivalTime α zX T (p.1,p.2.1))).2)
      (velocity p.2.2) (arrivalDirection α zX T (p.1,p.2.1)) (sourceAcceleration s p))
lemma PhaseFlowOn.actualArrivalSignedForce_eq {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T):actualArrivalSignedForce s F.flow zX T=arrivalConeKernel s F.flow zX T
      (fun p=>normalisedSignedForce (p.1.1-p.1.2)
        (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1
        (sourceAcceleration s (p.1.2,p.2.2))):=by
  classical
  funext p
  by_cases hp:p∈arrivalPhaseDomain F.flow zX T
  · have hr:arrivalRadius F.flow zX T (p.1,p.2.1)≠0 :=
      (sub_pos.mpr (F.arrival_time_spec zX hp).1.1).ne'
    have hn:=F.norm_arrivalDirection zX hp
    have hd:=(cone_denom_pos p.2.2 _ hn).ne'
    have hD:=(cone_denom_pos (zX (arrivalTime F.flow zX T (p.1,p.2.1))).2 _ hn).ne'
    simp only [actualArrivalSignedForce,arrivalConeKernel,indicator_of_mem hp,arrivalKernelState]
    change _=(arrivalRadius F.flow zX T (p.1,p.2.1))⁻¹^2 •
      (s.f p • normalisedSignedForce (arrivalRadius F.flow zX T (p.1,p.2.1)) _ _ _ _)
    rw [normalisedSignedForce_eq _ _ _ _ hr hd hD,smul_comm (s.f p),smul_smul,
      ←mul_pow,inv_mul_cancel₀ hr,one_pow,one_smul]
  · simp only [actualArrivalSignedForce,arrivalConeKernel,indicator_of_notMem hp]
lemma PhaseFlowOn.actualArrivalSignedForce_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):Measurable (actualArrivalSignedForce s F.flow zX T):=by
  rw [F.actualArrivalSignedForce_eq zX]
  exact F.measurable_arrivalConeKernel hs zX (F.normalised_source_force_continuousOn hs zX)
lemma PhaseFlowOn.actualArrivalSignedForce_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):Integrable (actualArrivalSignedForce s F.flow zX T):=by
  rw [F.actualArrivalSignedForce_eq zX]
  exact F.arrivalConeKernel_integrable hs zX (F.normalised_source_force_continuousOn hs zX)
def closedBranchDomain (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (zY : Phase) (T:ℝ):Set ℝ :=
  {s | s∈Icc 0 T ∧ s+‖(zX T).1-(α zY s).1‖ ≤ T}
lemma PhaseFlowOn.branch_spec_closed {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T)
    (zX : ReceiverCurve T) (zY : Phase) (hs:s∈closedBranchDomain F.flow zX zY T):branchTime F.flow zX zY T s∈Icc s T ∧
      branchTime F.flow zX zY T s-s=
        ‖(zX (branchTime F.flow zX zY T s)).1-(F.flow zY s).1‖:= by
  classical
  have hsub:Icc s T⊆Icc 0 T:=fun _ ht=>⟨hs.1.1.trans ht.1,ht.2⟩
  have hc:ContinuousOn (fun t=>t-‖(zX t).1-(F.flow zY s).1‖) (Icc s T) :=
    continuousOn_id.sub ((((zX.cont).mono hsub).fst.sub continuousOn_const).norm)
  have hstart:s-‖(zX s).1-(F.flow zY s).1‖ ≤ s:=sub_le_self _ (norm_nonneg _)
  have hend:s ≤ T-‖(zX T).1-(F.flow zY s).1‖:=by linarith [hs.2]
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc hs.1.2 hc ⟨hstart,hend⟩
  have hex:∃ t,t∈Icc s T ∧ t-s=‖(zX t).1-(F.flow zY s).1‖ :=
    ⟨t,ht,by linarith⟩
  simpa only [branchTime,dite_eq_left hex] using hex.choose_spec
lemma PhaseFlowOn.branch_unique_closed {E B:Field} {T s t:ℝ} (F:PhaseFlowOn E B T)
    (zX : ReceiverCurve T) (zY : Phase) (hs:s∈closedBranchDomain F.flow zX zY T)
    (ht:t∈Icc s T) (he:t-s=‖(zX t).1-(F.flow zY s).1‖):t=branchTime F.flow zX zY T s:=by
  obtain ⟨hτ,hcone⟩:=F.branch_spec_closed zX zY hs
  apply (zX.arrival_strictMono (hs.1.1.trans hs.1.2) (F.flow zY s).1).injOn
    ⟨hs.1.1.trans ht.1,ht.2⟩ ⟨hs.1.1.trans hτ.1,hτ.2⟩
  dsimp only
  linarith
lemma PhaseFlowOn.closedBranchDomain_eq {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T)
    (hT:0 ≤ T) (zX : ReceiverCurve T) (zY : Phase) {b:ℝ} (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T):closedBranchDomain F.flow zX zY T=Icc 0 b:=by
  have hm:=F.emission_strictMono hT zY (zX T).1
  ext s
  constructor
  · intro hs
    refine ⟨hs.1.1,?_⟩
    by_contra h
    have hh:=hm hb hs.1 (lt_of_not_ge h)
    linarith [hs.2]
  · intro hs
    have ht:s∈Icc 0 T:=⟨hs.1,hs.2.trans hb.2⟩
    refine ⟨ht,?_⟩
    have hh:=hm.monotoneOn ht hb hs.2
    linarith
lemma PhaseFlowOn.branchDomain_eq {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T)
    (hT:0 ≤ T) (zX : ReceiverCurve T) (zY : Phase) {b:ℝ} (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T):branchDomain F.flow zX zY T=Ioo 0 b:=by
  have hm:=F.emission_strictMono hT zY (zX T).1
  ext s
  constructor
  · intro hs
    refine ⟨hs.1.1,?_⟩
    by_contra h
    have hh:=hm.monotoneOn hb (Ioo_subset_Icc_self hs.1) (le_of_not_gt h)
    linarith [hs.2]
  · intro hs
    have ht:s∈Ioo 0 T:=⟨hs.1,hs.2.trans_le hb.2⟩
    refine ⟨ht,?_⟩
    have hh:=hm (Ioo_subset_Icc_self ht) hb hs.2
    linarith
lemma PhaseFlowOn.branch_final_endpoint {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T)
    (zX : ReceiverCurve T) (zY : Phase) {b:ℝ} (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T):branchTime F.flow zX zY T b=T:=by
  symm
  apply F.branch_unique_closed zX zY ⟨hb,he.le⟩ ⟨hb.2,le_rfl⟩
  linarith
lemma PhaseFlowOn.branch_lipschitzOn_closed {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T)
    (hT:0 ≤ T) (zX : ReceiverCurve T) (zY : Phase):∃ C:ℝ≥0,LipschitzOnWith C (branchTime F.flow zX zY T)
      (closedBranchDomain F.flow zX zY T):=by
  obtain ⟨c,hc,hX⟩:=zX.timelike hT
  obtain ⟨d,hd,hY⟩:=F.timelike hT zY
  let C:ℝ≥0:=⟨2/(1-(c:ℝ)),by positivity⟩
  refine ⟨C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro s hs r hr
  let t:=branchTime F.flow zX zY T s
  let τ:=branchTime F.flow zX zY T r
  obtain ⟨ht,hst⟩:=F.branch_spec_closed zX zY hs
  obtain ⟨hτ,hrt⟩:=F.branch_spec_closed zX zY hr
  have ht0:t∈Icc 0 T:=⟨hs.1.1.trans ht.1,ht.2⟩
  have hτ0 : τ∈Icc 0 T:=⟨hr.1.1.trans hτ.1,hτ.2⟩
  have hdx:=hX.dist_le_mul t ht0 τ hτ0
  have hdy:=hY.dist_le_mul s hs.1 r hr.1
  have hy:dist (F.flow zY s).1 (F.flow zY r).1 ≤ dist s r :=
    hdy.trans (mul_le_of_le_one_left dist_nonneg hd.le)
  have heq:t-τ=(s-r)+(‖(zX t).1-(F.flow zY s).1‖-
      ‖(zX τ).1-(F.flow zY r).1‖):=by
    change t-s=_ at hst
    change τ-r=_ at hrt
    linarith
  have hn:=abs_norm_sub_norm_le ((zX t).1-(F.flow zY s).1)
    ((zX τ).1-(F.flow zY r).1)
  have htriangle : ‖((zX t).1-(F.flow zY s).1)-
      ((zX τ).1-(F.flow zY r).1)‖ ≤
      dist (zX t).1 (zX τ).1+dist (F.flow zY s).1 (F.flow zY r).1:=by
    rw [dist_eq_norm,dist_eq_norm]
    calc
      _ = ‖((zX t).1-(zX τ).1)-((F.flow zY s).1-(F.flow zY r).1)‖:=by congr 1; abel
      _  ≤  _:=norm_sub_le _ _
  have hg:dist t τ ≤ dist s r+(c:ℝ)*dist t τ+dist s r:=by
    have hab:=abs_add_le (s-r)
      (‖(zX t).1-(F.flow zY s).1‖-‖(zX τ).1-(F.flow zY r).1‖)
    rw [← heq,← Real.dist_eq,← Real.dist_eq] at hab
    linarith [hn.trans htriangle]
  change dist t τ ≤ (2/(1-(c:ℝ)))*dist s r
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
  nlinarith
lemma PhaseFlowOn.branch_radius_pos_closed {E B:Field} {T σ : ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase)
    (hσ : σ∈closedBranchDomain F.flow zX zY T)
    (hne:(zX σ).1≠(F.flow zY σ).1):0 < branchTime F.flow zX zY T σ-σ:=by
  obtain ⟨ht,he⟩:=F.branch_spec_closed zX zY hσ
  apply sub_pos.mpr
  by_contra h
  have hh:branchTime F.flow zX zY T σ=σ:=le_antisymm (le_of_not_gt h) ht.1
  rw [hh,sub_self] at he
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp he.symm))
lemma PhaseFlowOn.branchDirection_norm_closed {E B:Field} {T σ : ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase)
    (hσ : σ∈closedBranchDomain F.flow zX zY T)
    (hne:(zX σ).1≠(F.flow zY σ).1) :
    ‖branchDirection F.flow zX zY T σ‖=1:=by
  have hp:=F.branch_radius_pos_closed zX zY hσ hne
  have he:=(F.branch_spec_closed zX zY hσ).2
  dsimp only [branchDirection]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),← he]
  exact inv_mul_cancel₀ hp.ne'
lemma PhaseFlowOn.acceleration_continuousOn_closed {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (z:Phase):ContinuousOn (phaseAcceleration s.E s.B F.flow z) (Icc 0 T):=by
  have hf:=F.continuousOn_time z
  have hp:ContinuousOn (fun t=>(t,(F.flow z t).1)) (Icc 0 T):=continuousOn_id.prodMk hf.fst
  have hE:ContinuousOn (fun t=>s.E (t,(F.flow z t).1)) (Icc 0 T) :=
    hs.E_smooth.continuousOn.comp hp (fun t ht=>⟨ht,mem_univ _⟩)
  have hB:ContinuousOn (fun t=>s.B (t,(F.flow z t).1)) (Icc 0 T) :=
    hs.B_smooth.continuousOn.comp hp (fun t ht=>⟨ht,mem_univ _⟩)
  have hu:ContinuousOn (fun t=>velocity (F.flow z t).2) (Icc 0 T) :=
    (contDiff_velocity (k:=1)).continuous.comp_continuousOn hf.snd
  have hK:ContinuousOn (fun t=>s.E (t,(F.flow z t).1)+
      cross (velocity (F.flow z t).2) (s.B (t,(F.flow z t).1))) (Icc 0 T) :=
    hE.add ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.prodMk hB))
  exact (((contDiff_velocity (k:=1)).continuous_fderiv (by simp)).comp_continuousOn hf.snd).clm_apply hK
lemma continuousOn_retardedPrimitive {r:ℝ → ℝ} {a u n:ℝ → Vec} {S:Set ℝ}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S)
    (hu:ContinuousOn u S) (hn:ContinuousOn n S)
    (hr0:∀ s ∈ S,r s ≠ 0) (hd:∀ s ∈ S,1-dot (n s) (u s) ≠ 0)
    (hD:∀ s ∈ S,1-dot (n s) (a s) ≠ 0):ContinuousOn (fun s=>retardedPrimitive (r s) (a s) (u s) (n s)) S:=by
  have hdu:ContinuousOn (fun s=>1-dot (n s) (u s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (hn.inner hu)
  have hDa:ContinuousOn (fun s=>1-dot (n s) (a s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (hn.inner ha)
  have hea:ContinuousOn (fun s=>1-dot (a s) (u s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:ℝ=>(1:ℝ)) S).sub (ha.inner hu)
  exact ((hr.mul hdu).inv₀ (fun s hs=>mul_ne_zero (hr0 s hs) (hd s hs))).smul
    (hu.sub ((hea.div hDa hD).smul hn))
def labelBranchDomain (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):Set (ℝ×Phase) :=
  {p | p.1∈branchDomain α zX p.2 T ∧ (zX p.1).1≠(α p.2 p.1).1}
lemma labelBranchDomain_iff (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ) (p:ℝ×Phase):p∈labelBranchDomain α zX T ↔ (p.1,α p.2 p.1)∈arrivalPhaseDomain α zX T:=by
  change ((p.1∈Ioo 0 T ∧ p.1+‖(zX T).1-(α p.2 p.1).1‖<T) ∧
    (zX p.1).1≠(α p.2 p.1).1) ↔ _
  change _ ↔ (p.1∈Ioo 0 T ∧ p.1+‖(zX T).1-(α p.2 p.1).1‖<T ∧
    (zX p.1).1≠(α p.2 p.1).1)
  tauto
lemma PhaseFlowOn.arrivalTime_flow_eq_branchTime {E B:Field} {T σ : ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase)
    (hp:(σ,zY)∈labelBranchDomain F.flow zX T):arrivalTime F.flow zX T (σ,(F.flow zY σ).1)=branchTime F.flow zX zY T σ:=by
  have hh:=F.arrival_time_spec zX ((labelBranchDomain_iff _ _ _ _).mp hp)
  exact F.branch_unique zX zY hp.1 (Ioo_subset_Icc_self hh.1) hh.2
def actualLabelSignedForce (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Phase→Vec :=
  (labelBranchDomain α zX T).indicator (fun p=>s.f (0,p.2) •
    signedForceKernel (branchTime α zX p.2 T p.1-p.1)
      (velocity (zX (branchTime α zX p.2 T p.1)).2)
      (velocity (α p.2 p.1).2)
      (branchDirection α zX p.2 T p.1)
      (sourceAcceleration s (p.1,α p.2 p.1)))
lemma PhaseFlowOn.actualLabelSignedForce_eq_pullback {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):actualLabelSignedForce s F.flow zX T =
      phaseTimePullback F.flow T (actualArrivalSignedForce s F.flow zX T):=by
  classical
  funext p
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have he:=(labelBranchDomain_iff _ _ _ _).mp hp
    have ht:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase):=⟨hp.1.1,mem_univ _⟩
    rw [actualLabelSignedForce,indicator_of_mem hp,phaseTimePullback,indicator_of_mem ht,
      actualArrivalSignedForce,indicator_of_mem he]
    rw [F.transport hs.f_smooth hs.vlasov (Ioo_subset_Icc_self hp.1.1) p.2]
    simp only [arrivalRadius,arrivalDirection,branchDirection,F.arrivalTime_flow_eq_branchTime zX p.2 hp]
  · have he:=mt (labelBranchDomain_iff _ _ _ _).mpr hp
    rw [actualLabelSignedForce,indicator_of_notMem hp]
    by_cases ht:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase)
    · rw [phaseTimePullback,indicator_of_mem ht,actualArrivalSignedForce,indicator_of_notMem he]
    · rw [phaseTimePullback,indicator_of_notMem ht]
lemma PhaseFlowOn.actualLabelSignedForce_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):Integrable (actualLabelSignedForce s F.flow zX T):=by
  rw [F.actualLabelSignedForce_eq_pullback hs zX]
  exact (F.phaseTimePullback_integrable_iff (F.actualArrivalSignedForce_measurable hs zX)).mpr
    (F.actualArrivalSignedForce_integrable hs zX).integrableOn
def normalisedPrimitive (r:ℝ) (a u n:Vec):Vec :=
  (r/(1-dot n u)) • signedPrimitive a u n
lemma normalisedPrimitive_eq {r:ℝ} (a u n:Vec) (hr:r≠0):normalisedPrimitive r a u n=r^2 • retardedPrimitive r a u n:=by
  rw [normalisedPrimitive,retardedPrimitive,smul_smul]
  congr 1
  field_simp
def normalisedRemainder (r:ℝ) (a u n b:Vec):Vec :=
  ((1-dot a u)/(1-dot n a)^2) • (((1-dot a a)/(1-dot n a)) • n-a)+
    (r*dot b (signedPrimitive a u n)/(1-dot n a)^2) • n
lemma normalisedRemainder_eq {r:ℝ} (a u n b:Vec) (hr:r≠0):normalisedRemainder r a u n b=r^2 • signedRemainder r a u n b:=by
  simp only [normalisedRemainder,signedRemainder,smul_add,smul_smul]
  congr 2 <;> field_simp
lemma continuousOn_normalisedPrimitive {Q:Type*} [TopologicalSpace Q]
    {r:Q→ℝ} {a u n:Q→Vec} {S:Set Q}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S) (hu:ContinuousOn u S)
    (hn:ContinuousOn n S) (hd:∀p∈S,1-dot (n p) (u p)≠0)
    (hD:∀p∈S,1-dot (n p) (a p)≠0):ContinuousOn (fun p=>normalisedPrimitive (r p) (a p) (u p) (n p)) S:=by
  have hdot {f g:Q→Vec} (hf:ContinuousOn f S) (hg:ContinuousOn g S):ContinuousOn (fun p=>dot (f p) (g p)) S:=by
    simpa only [dot_eq_inner] using hf.inner hg
  exact (hr.div (continuousOn_const.sub (hdot hn hu)) hd).smul
    (hu.sub (((continuousOn_const.sub (hdot ha hu)).div
      (continuousOn_const.sub (hdot hn ha)) hD).smul hn))
lemma continuousOn_normalisedRemainder {Q:Type*} [TopologicalSpace Q]
    {r:Q→ℝ} {a u n b:Q→Vec} {S:Set Q}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S) (hu:ContinuousOn u S)
    (hn:ContinuousOn n S) (hb:ContinuousOn b S)
    (hD:∀p∈S,1-dot (n p) (a p)≠0):ContinuousOn (fun p=>normalisedRemainder (r p) (a p) (u p) (n p) (b p)) S:=by
  have hdot {f g:Q→Vec} (hf:ContinuousOn f S) (hg:ContinuousOn g S):ContinuousOn (fun p=>dot (f p) (g p)) S:=by
    simpa only [dot_eq_inner] using hf.inner hg
  have hden:ContinuousOn (fun p=>1-dot (n p) (a p)) S :=
    continuousOn_const.sub (hdot hn ha)
  have hp:ContinuousOn (fun p=>signedPrimitive (a p) (u p) (n p)) S :=
    hu.sub (((continuousOn_const.sub (hdot ha hu)).div hden hD).smul hn)
  exact (((continuousOn_const.sub (hdot ha hu)).div (hden.pow 2)
    (fun p hp=>pow_ne_zero _ (hD p hp))).smul
      ((((continuousOn_const.sub (hdot ha ha)).div hden hD).smul hn).sub ha)).add
    (((hr.mul (hdot hb hp)).div (hden.pow 2) (fun p hp=>pow_ne_zero _ (hD p hp))).smul hn)
lemma PhaseFlowOn.normalised_primitive_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T):ContinuousOn (fun p:ConeKernelState=>normalisedPrimitive (p.1.1-p.1.2)
      (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1) (coneKernelDomain T):=by
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2)
      (coneKernelDomain T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn
        (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd)
  have hu:Continuous (fun p:ConeKernelState=>velocity p.2.2.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd
  refine continuousOn_normalisedPrimitive (continuous_fst.fst.sub continuous_fst.snd).continuousOn
    ha hu.continuousOn continuous_snd.fst.continuousOn ?_ ?_
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
lemma PhaseFlowOn.normalised_remainder_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):ContinuousOn (fun p:ConeKernelState=>normalisedRemainder (p.1.1-p.1.2)
      (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1
      (receiverAcceleration zX p.1.1)) (coneKernelDomain T):=by
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2)
      (coneKernelDomain T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn
        (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd)
  have hu:Continuous (fun p:ConeKernelState=>velocity p.2.2.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd
  have hb:ContinuousOn (fun p:ConeKernelState=>receiverAcceleration zX p.1.1)
      (coneKernelDomain T):=(zX.acceleration_continuousOn_closed).comp
        continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)
  refine continuousOn_normalisedRemainder (continuous_fst.fst.sub continuous_fst.snd).continuousOn
    ha hu.continuousOn continuous_snd.fst.continuousOn hb ?_
  intro p hp
  exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
def labelKernelState (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ) (p:ℝ×Phase):ConeKernelState :=
  ((branchTime α zX p.2 T p.1,p.1),(branchDirection α zX p.2 T p.1,α p.2 p.1))
def labelConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (A:ConeKernelState→Vec):ℝ×Phase→Vec :=
  (labelBranchDomain α zX T).indicator (fun p=>(branchTime α zX p.2 T p.1-p.1)⁻¹^2 •
    (s.f (0,p.2) • A (labelKernelState α zX T p)))
lemma PhaseFlowOn.labelKernelState_eq_arrival {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) {p:ℝ×Phase}
    (hp:p∈labelBranchDomain F.flow zX T):labelKernelState F.flow zX T p=arrivalKernelState F.flow zX T (p.1,F.flow p.2 p.1):=by
  simp only [labelKernelState,arrivalKernelState,arrivalDirection,arrivalRadius,branchDirection,
    F.arrivalTime_flow_eq_branchTime zX p.2 hp]
lemma PhaseFlowOn.labelConeKernel_eq_pullback {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (A:ConeKernelState→Vec):labelConeKernel s F.flow zX T A=phaseTimePullback F.flow T (arrivalConeKernel s F.flow zX T A):=by
  classical
  funext p
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have he:=(labelBranchDomain_iff _ _ _ _).mp hp
    have ht:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase):=⟨hp.1.1,mem_univ _⟩
    rw [labelConeKernel,indicator_of_mem hp,phaseTimePullback,indicator_of_mem ht,
      arrivalConeKernel,indicator_of_mem he,F.labelKernelState_eq_arrival zX hp,
      F.transport hs.f_smooth hs.vlasov (Ioo_subset_Icc_self hp.1.1) p.2]
    simp only [arrivalRadius,F.arrivalTime_flow_eq_branchTime zX p.2 hp]
  · have he:=mt (labelBranchDomain_iff _ _ _ _).mpr hp
    rw [labelConeKernel,indicator_of_notMem hp]
    by_cases ht:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase)
    · rw [phaseTimePullback,indicator_of_mem ht,arrivalConeKernel,indicator_of_notMem he]
    · rw [phaseTimePullback,indicator_of_notMem ht]
lemma PhaseFlowOn.measurable_labelConeKernel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):Measurable (labelConeKernel s F.flow zX T A):=by
  rw [F.labelConeKernel_eq_pullback hs zX]
  exact F.measurable_phaseTimePullback (F.measurable_arrivalConeKernel hs zX hA)
lemma PhaseFlowOn.labelConeKernel_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):Integrable (labelConeKernel s F.flow zX T A):=by
  rw [F.labelConeKernel_eq_pullback hs zX]
  exact (F.phaseTimePullback_integrable_iff (F.measurable_arrivalConeKernel hs zX hA)).mpr
    (F.arrivalConeKernel_integrable hs zX hA).integrableOn
def actualLabelPrimitive (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Phase→Vec :=
  (labelBranchDomain α zX T).indicator (fun p=>s.f (0,p.2) •
    retardedPrimitive (branchTime α zX p.2 T p.1-p.1)
      (velocity (zX (branchTime α zX p.2 T p.1)).2) (velocity (α p.2 p.1).2)
      (branchDirection α zX p.2 T p.1))
def actualLabelRemainder (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀) (T:ℝ):ℝ×Phase→Vec :=
  (labelBranchDomain α zX T).indicator (fun p=>s.f (0,p.2) •
    signedRemainder (branchTime α zX p.2 T p.1-p.1)
      (velocity (zX (branchTime α zX p.2 T p.1)).2) (velocity (α p.2 p.1).2)
      (branchDirection α zX p.2 T p.1)
      (receiverAcceleration zX (branchTime α zX p.2 T p.1)))
lemma PhaseFlowOn.actualLabelPrimitive_eq_normalised {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T):actualLabelPrimitive s F.flow zX T=labelConeKernel s F.flow zX T
      (fun p=>normalisedPrimitive (p.1.1-p.1.2) (velocity (zX p.1.1).2)
        (velocity p.2.2.2) p.2.1):=by
  classical
  funext p
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have hr:branchTime F.flow zX p.2 T p.1-p.1≠0 :=
      (sub_pos.mpr (F.branch_time_mem zX p.2 hp.1 hp.2).1).ne'
    simp only [actualLabelPrimitive,labelConeKernel,indicator_of_mem hp,labelKernelState,
      normalisedPrimitive_eq _ _ _ hr]
    rw [smul_comm (s.f (0,p.2)),smul_smul,←mul_pow,inv_mul_cancel₀ hr,one_pow,one_smul]
  · simp only [actualLabelPrimitive,labelConeKernel,indicator_of_notMem hp]
lemma PhaseFlowOn.actualLabelRemainder_eq_normalised {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T):actualLabelRemainder s F.flow zX T=labelConeKernel s F.flow zX T
      (fun p=>normalisedRemainder (p.1.1-p.1.2) (velocity (zX p.1.1).2)
        (velocity p.2.2.2) p.2.1 (receiverAcceleration zX p.1.1)):=by
  classical
  funext p
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have hr:branchTime F.flow zX p.2 T p.1-p.1≠0 :=
      (sub_pos.mpr (F.branch_time_mem zX p.2 hp.1 hp.2).1).ne'
    simp only [actualLabelRemainder,labelConeKernel,indicator_of_mem hp,labelKernelState,
      normalisedRemainder_eq _ _ _ _ hr]
    rw [smul_comm (s.f (0,p.2)),smul_smul,←mul_pow,inv_mul_cancel₀ hr,one_pow,one_smul]
  · simp only [actualLabelRemainder,labelConeKernel,indicator_of_notMem hp]
lemma PhaseFlowOn.actualLabelPrimitive_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):Measurable (actualLabelPrimitive s F.flow zX T):=by
  rw [F.actualLabelPrimitive_eq_normalised zX]
  exact F.measurable_labelConeKernel hs zX (F.normalised_primitive_continuousOn zX)
lemma PhaseFlowOn.actualLabelRemainder_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):Integrable (actualLabelRemainder s F.flow zX T):=by
  rw [F.actualLabelRemainder_eq_normalised zX]
  exact F.labelConeKernel_integrable hs zX (F.normalised_remainder_continuousOn hs zX)
lemma PhaseFlowOn.actualLabelRemainder_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):Measurable (actualLabelRemainder s F.flow zX T):=by
  rw [F.actualLabelRemainder_eq_normalised zX]
  exact F.measurable_labelConeKernel hs zX (F.normalised_remainder_continuousOn hs zX)
lemma signedPrimitive_scaled (a u n:Vec) (hD:1-dot n a≠0):(1-dot n a) • signedPrimitive a u n =
      (1-dot n a) • u-(1-dot a u) • n:=by
  rw [signedPrimitive,smul_sub,smul_smul,mul_div_cancel₀ _ hD]
lemma signedPrimitive_scaled_norm (w v n:Vec) (hn : ‖n‖=1) :
    ‖(1-dot n (velocity w)) • signedPrimitive (velocity w) (velocity v) n‖≤4:=by
  rw [signedPrimitive_scaled _ _ _ (cone_denom_pos w n hn).ne']
  have he : |1-dot (velocity w) (velocity v)|≤2 :=
    (abs_sub _ _).trans (by
      have hh:=abs_dot_le (velocity w) (velocity v)
      have hu:=norm_velocity_lt_one w
      have hv:=norm_velocity_lt_one v
      have hprod : ‖velocity w‖*‖velocity v‖≤1 :=
        (mul_le_of_le_one_left (norm_nonneg _) hu.le).trans hv.le
      norm_num only [abs_one]
      linarith)
  calc
    _ ≤ ‖(1-dot n (velocity w)) • velocity v‖+‖(1-dot (velocity w) (velocity v)) • n‖:=norm_sub_le _ _
    _ = (1-dot n (velocity w))*‖velocity v‖+|1-dot (velocity w) (velocity v)|:=by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,hn,mul_one,
        abs_of_pos (cone_denom_pos w n hn)]
    _ ≤ 2*1+2:=by
      gcongr
      · exact cone_denom_le_two w n hn
      · exact (norm_velocity_lt_one v).le
    _ = 4:=by norm_num
def initialSignedBoundaryDensity (f:Phase→ℝ) (x w:Vec) (t ψ χ : ℝ)
    (P:Vec→L[ℝ]Vec) (n v:Vec):Vec :=
  (t^2*(1-dot n (velocity w))*f (x-t • n,v)*ψ*χ) •
    P (retardedPrimitive t (velocity w) (velocity v) n)
lemma initialSignedBoundaryDensity_eq (f:Phase→ℝ) (x w:Vec) (t ψ χ : ℝ)
    (P:Vec→L[ℝ]Vec) (n v:Vec):initialSignedBoundaryDensity f x w t ψ χ P n v =
      (t*ψ*χ*f (x-t • n,v)/(1-dot n (velocity v))) •
        P ((1-dot n (velocity w)) • signedPrimitive (velocity w) (velocity v) n):=by
  simp only [initialSignedBoundaryDensity,retardedPrimitive,map_smul,smul_smul]
  congr 1
  by_cases ht:t=0
  · simp [ht]
  · by_cases hd:1-dot n (velocity v)=0
    · simp [hd]
    · field_simp
lemma initialSignedBoundaryDensity_norm (f:Phase→ℝ) (hf:∀ z,0≤ f z)
    (x w:Vec) {t χ M:ℝ} (ht:0≤ t) (hχ : χ∈Icc (0:ℝ) 1)
    (ψ : ℝ) (P:Vec→L[ℝ]Vec) (hP : ‖P‖≤ M) (n v:Vec) (hn : ‖n‖=1) :
    ‖initialSignedBoundaryDensity f x w t ψ χ P n v‖≤
      (4*t*|ψ| *M)*(f (x-t • n,v)/(1-dot n (velocity v))):=by
  have hM:0≤ M:=(norm_nonneg P).trans hP
  have hd:=cone_denom_pos v n hn
  have hfv:=hf (x-t • n,v)
  have hχ0:=hχ.1
  rw [initialSignedBoundaryDensity_eq f x w t ψ χ P n v,
    norm_smul,Real.norm_eq_abs,abs_div,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg ht,abs_of_nonneg hχ.1,abs_of_nonneg (hf _),abs_of_pos hd]
  calc
    _ ≤ (t*|ψ| *χ*f (x-t • n,v)/(1-dot n (velocity v)))*(M*4):=by
      apply mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm P _).trans
          (mul_le_mul hP (signedPrimitive_scaled_norm w v n hn) (norm_nonneg _) hM))
      positivity
    _ ≤ (t*|ψ| *1*f (x-t • n,v)/(1-dot n (velocity v)))*(M*4):=by
      gcongr
      exact hχ.2
    _ = _:=by ring
lemma datum_reciprocal_cone_bound {f:Phase→ℝ} (hf:Continuous f) (hc:HasCompactSupport f):∃ C:ℝ,0≤ C ∧ ∀ y n:Vec,‖n‖=1 →
      Integrable (fun v:Vec=>f (y,v)/(1-dot n (velocity v))) ∧
      (∫ v:Vec,f (y,v)/(1-dot n (velocity v)))≤ C:=by
  have hu:Continuous (fun p:Vec×Vec=>velocity p.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd
  have hd:Continuous (fun p:Vec×Vec=>1-dot p.1 (velocity p.2)) :=
    continuous_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp (continuous_fst.prodMk hu))
  have hi:ContinuousOn (fun p:Vec×Vec=>(1-dot p.1 (velocity p.2))⁻¹)
      (sphere (0:Vec) 1 ×ˢ univ):=hd.continuousOn.inv₀ (by
        intro p hp
        exact (cone_denom_pos p.2 p.1 (mem_sphere_zero_iff_norm.mp hp.1)).ne')
  obtain ⟨C,hC,hbound⟩:=uniform_datum_velocity_integral_bound hf hc hi
  refine ⟨C,hC,?_⟩
  intro y n hn
  have hdv:Continuous (fun v:Vec=>1-dot n (velocity v)) :=
    hd.comp (continuous_const.prodMk continuous_id)
  have hh:Continuous (fun v:Vec=>f (y,v)/(1-dot n (velocity v))) :=
    (hf.comp (continuous_const.prodMk continuous_id)).div hdv (fun v=>(cone_denom_pos v n hn).ne')
  obtain ⟨K,hK,hz⟩:=datum_velocity_support hc
  refine ⟨hh.integrable_of_hasCompactSupport (compactSupport_of_zero_off hK ?_),?_⟩
  · intro v hv
    rw [hz y v hv,zero_div]
  · have hh:=hbound y n hn
    simp only [smul_eq_mul,← div_eq_mul_inv,Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans hh
lemma absolutelyContinuousOnInterval_of_continuous_derivative
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g g' : ℝ → V} {a b:ℝ} (hab:a<b)
    (hg:ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd:∀ t∈Ioo a b,HasDerivAt g (g' t) t):AbsolutelyContinuousOnInterval g a b:=by
  obtain ⟨C,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn hg'
  let M:ℝ≥0:=⟨max C 0,le_max_right _ _⟩
  have hLip:LipschitzOnWith M g (Ioo a b):=by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun t ht=>(hd t ht).differentiableAt) _ (convex_Ioo a b)
    intro t ht
    rw [(hd t ht).deriv]
    exact_mod_cast (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left C 0)
  have hc:ContinuousOn g (closure (Ioo a b)):=by simpa only [closure_Ioo hab.ne] using hg
  have hLc:=LipschitzOnWith.closure hc hLip
  rw [closure_Ioo hab.ne,← uIcc_of_le hab.le] at hLc
  exact hLc.absolutelyContinuousOnInterval
lemma ac_weighted_vector_ibp_closed {ψ : ℝ → ℝ} {g g' : ℝ → Vec} {a b:ℝ}
    (hab:a≤ b) (hψ : AbsolutelyContinuousOnInterval ψ a b)
    (hg:ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd:∀ t∈Ioo a b,HasDerivAt g (g' t) t):∫ t in a..b,ψ t • g' t =
      ψ b • g b - ψ a • g a - ∫ t in a..b,deriv ψ t • g t:=by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  have hgu:ContinuousOn g (uIcc a b):=by simpa only [uIcc_of_le hab.le] using hg
  have hg'u:ContinuousOn g' (uIcc a b):=by simpa only [uIcc_of_le hab.le] using hg'
  have h₁ : IntervalIntegrable (fun t=>ψ t • g' t) volume a b :=
    (hψ.continuousOn.smul hg'u).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t=>deriv ψ t • g t) volume a b :=
    hψ.intervalIntegrable_deriv.smul_continuousOn hgu
  ext i
  rw [intervalIntegral_vec_apply h₁,PiLp.sub_apply,PiLp.sub_apply,
    PiLp.smul_apply,PiLp.smul_apply,intervalIntegral_vec_apply h₂]
  simp only [PiLp.smul_apply,smul_eq_mul]
  have hdi:∀ t∈Ioo a b,HasDerivAt (fun r=>g r i) (g' t i) t:=fun t ht=>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hgi:AbsolutelyContinuousOnInterval (fun t=>g t i) a b :=
    absolutelyContinuousOnInterval_of_continuous_derivative hab
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn hg)
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn hg') hdi
  have he:(∫ t in a..b,ψ t*g' t i)=∫ t in a..b,ψ t*deriv (fun r=>g r i) t:=by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    have hti:t∈Ioo a b:=by simpa only [uIoo_of_le hab.le] using ht
    exact congrArg (fun x=>ψ t*x) (hdi t hti).deriv.symm
  rw [he]
  exact hψ.integral_mul_deriv_eq_deriv_mul hgi
lemma ac_weighted_signed_ibp_closed {ψ : ℝ → ℝ} {P K R:ℝ → Vec}
    {W W' : ℝ → Vec →L[ℝ] Vec} {a b:ℝ} (hab:a≤ b)
    (hψ : AbsolutelyContinuousOnInterval ψ a b)
    (hP:ContinuousOn P (Icc a b)) (hW:ContinuousOn W (Icc a b))
    (hW' : ContinuousOn W' (Icc a b))
    (hK:ContinuousOn K (Icc a b)) (hR:ContinuousOn R (Icc a b))
    (hPd:∀ t∈Ioo a b,HasDerivAt P (-K t+R t) t)
    (hWd:∀ t∈Ioo a b,HasDerivAt W (W' t) t):∫ t in a..b,ψ t • W t (K t) =
      ψ a • W a (P a)-ψ b • W b (P b)+
      ∫ t in a..b,deriv ψ t • W t (P t)+ψ t • (W' t (P t)+W t (R t)):=by
  have hg:ContinuousOn (fun t=>W t (P t)) (Icc a b):=hW.clm_apply hP
  have hg' : ContinuousOn (fun t=>W' t (P t)+W t (-K t+R t)) (Icc a b) :=
    (hW'.clm_apply hP).add (hW.clm_apply (hK.neg.add hR))
  have h:=ac_weighted_vector_ibp_closed hab hψ hg hg'
    (fun t ht=>(hWd t ht).clm_apply (hPd t ht))
  have hI₁ : IntervalIntegrable (fun t=>ψ t • W t (K t)) volume a b :=
    (hψ.continuousOn.smul (by simpa only [uIcc_of_le hab] using hW.clm_apply hK)).intervalIntegrable
  have hI₂ : IntervalIntegrable (fun t=>ψ t • (W' t (P t)+W t (R t))) volume a b :=
    (hψ.continuousOn.smul (by simpa only [uIcc_of_le hab] using (show ContinuousOn (fun t=>W' t (P t)+W t (R t)) (Icc a b) from (hW'.clm_apply hP).add (hW.clm_apply hR)))).intervalIntegrable
  have hI₃ : IntervalIntegrable (fun t=>deriv ψ t • W t (P t)) volume a b :=
    hψ.intervalIntegrable_deriv.smul_continuousOn (by simpa only [uIcc_of_le hab] using hg)
  have he:(fun t=>ψ t • (W' t (P t)+W t (-K t+R t))) =
      (fun t=>ψ t • (W' t (P t)+W t (R t))-ψ t • W t (K t)):=by
    funext t
    simp only [map_add,map_neg,smul_add,smul_neg]
    abel
  rw [he,intervalIntegral.integral_sub hI₂ hI₁] at h
  rw [intervalIntegral.integral_add hI₃ hI₂]
  have hh:=congrArg (fun v=>(∫ t in a..b,ψ t • (W' t (P t)+W t (R t)))-v) h
  convert hh using 1 <;> abel
lemma PhaseFlowOn.actual_weighted_signed_identity_closed {s:Solution} {T b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T)
    (zX : ReceiverCurve T) (zY : Phase) (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T)
    (hne:∀ σ∈Icc 0 T,(zX σ).1≠(F.flow zY σ).1)
    {ψ : ℝ→ℝ} {W W' : ℝ→Vec→L[ℝ]Vec}
    (hψ : AbsolutelyContinuousOnInterval ψ 0 b)
    (hW:ContinuousOn W (Icc 0 b)) (hW' : ContinuousOn W' (Icc 0 b))
    (hWd:∀ σ∈Ioo 0 b,HasDerivAt W (W' σ) σ):let τ:=branchTime F.flow zX zY T
    let r:=fun σ=>τ σ-σ
    let a:=fun σ=>velocity (zX (τ σ)).2
    let u:=fun σ=>velocity (F.flow zY σ).2
    let n:=branchDirection F.flow zX zY T
    ∫ σ in 0..b,ψ σ • W σ
      (signedForceKernel (r σ) (a σ) (u σ) (n σ) (phaseAcceleration s.E s.B F.flow zY σ)) =
      ψ 0 • W 0 (retardedPrimitive (r 0) (a 0) (u 0) (n 0))-
      ψ b • W b (retardedPrimitive (r b) (a b) (u b) (n b))+
      ∫ σ in 0..b,deriv ψ σ • W σ (retardedPrimitive (r σ) (a σ) (u σ) (n σ))+
        ψ σ • (W' σ (retardedPrimitive (r σ) (a σ) (u σ) (n σ))+
          W σ (signedRemainder (r σ) (a σ) (u σ) (n σ)
            (receiverAcceleration zX (τ σ)))):=by
  let τ:=branchTime F.flow zX zY T
  let r:=fun σ=>τ σ-σ
  let a:=fun σ=>velocity (zX (τ σ)).2
  let u:=fun σ=>velocity (F.flow zY σ).2
  let n:=branchDirection F.flow zX zY T
  let P:=fun σ=>retardedPrimitive (r σ) (a σ) (u σ) (n σ)
  let K:=fun σ=>signedForceKernel (r σ) (a σ) (u σ) (n σ) (phaseAcceleration s.E s.B F.flow zY σ)
  let R:=fun σ=>signedRemainder (r σ) (a σ) (u σ) (n σ) (receiverAcceleration zX (τ σ))
  have hT:0≤ T:=hb.1.trans hb.2
  have hsub:Icc 0 b⊆Icc 0 T:=fun _ hx=>⟨hx.1,hx.2.trans hb.2⟩
  have hclosed:=F.closedBranchDomain_eq hT zX zY hb he
  have hopen:=F.branchDomain_eq hT zX zY hb he
  have hmem:∀ σ∈Icc 0 b,σ∈closedBranchDomain F.flow zX zY T:=by
    intro σ hσ
    rwa [hclosed]
  have htmem:∀ σ∈Icc 0 b,τ σ∈Icc 0 T:=fun σ hσ=>
    ⟨hσ.1.trans (F.branch_spec_closed zX zY (hmem σ hσ)).1.1,
      (F.branch_spec_closed zX zY (hmem σ hσ)).1.2⟩
  have hτ : ContinuousOn τ (Icc 0 b):=by
    obtain ⟨C,hC⟩:=F.branch_lipschitzOn_closed hT zX zY
    simpa only [hclosed] using hC.continuousOn
  have hr:ContinuousOn r (Icc 0 b):=hτ.sub continuousOn_id
  have hX:=(zX.cont).comp hτ htmem
  have hY:=(F.continuousOn_time zY).mono hsub
  have ha:ContinuousOn a (Icc 0 b):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn hX.snd
  have hu:ContinuousOn u (Icc 0 b):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn hY.snd
  have hr0:∀ σ∈Icc 0 b,r σ≠0:=fun σ hσ=>
    (F.branch_radius_pos_closed zX zY (hmem σ hσ) (hne σ (hsub hσ))).ne'
  have hn:ContinuousOn n (Icc 0 b):=(hr.inv₀ hr0).smul (hX.fst.sub hY.fst)
  have hnorm:∀ σ∈Icc 0 b,‖n σ‖=1:=fun σ hσ=>
    F.branchDirection_norm_closed zX zY (hmem σ hσ) (hne σ (hsub hσ))
  have hd:∀ σ∈Icc 0 b,1-dot (n σ) (u σ)≠0:=fun σ hσ=>
    (cone_denom_pos (F.flow zY σ).2 _ (hnorm σ hσ)).ne'
  have hD:∀ σ∈Icc 0 b,1-dot (n σ) (a σ)≠0:=fun σ hσ=>
    (cone_denom_pos (zX (τ σ)).2 _ (hnorm σ hσ)).ne'
  have hP:ContinuousOn P (Icc 0 b):=continuousOn_retardedPrimitive hr ha hu hn hr0 hd hD
  have hK:ContinuousOn K (Icc 0 b):=continuousOn_signedForceKernel hr ha hu hn
    ((F.acceleration_continuousOn_closed hs zY).mono hsub) hr0 hd hD
  have hR:ContinuousOn R (Icc 0 b):=continuousOn_signedRemainder hr ha hu hn
    ((zX.acceleration_continuousOn_closed).comp hτ htmem) hr0 hD
  have hder:∀ σ∈Ioo 0 b,HasDerivAt P (R σ-K σ) σ:=by
    intro σ hσ
    have hσ' : σ∈branchDomain F.flow zX zY T:=by rwa [hopen]
    have hneσ:=hne σ (hsub (Ioo_subset_Icc_self hσ))
    have ht:=F.branch_time_mem zX zY hσ' hneσ
    have hτ':=(F.branch_differential zX zY hσ' hneσ).2
    have hr' : HasDerivAt r ((1-dot (n σ) (u σ))/(1-dot (n σ) (a σ))-1) σ :=
      hτ'.sub (hasDerivAt_id σ)
    have ha' : HasDerivAt a
        (((1-dot (n σ) (u σ))/(1-dot (n σ) (a σ))) • receiverAcceleration zX (τ σ)) σ :=
      (zX.velocity_hasDerivAt ⟨hσ'.1.1.trans ht.1,ht.2⟩).scomp σ hτ'
    have hσc:=Ioo_subset_Icc_self hσ
    have hp:=hasDerivAt_retardedPrimitive hr' ha' (F.velocity_hasDerivAt zY hσ'.1)
      (F.branchDirection_hasDerivAt zX zY hσ' hneσ) (hr0 σ hσc) (hd σ hσc) (hD σ hσc)
    convert hp using 1
    have hh:=signed_force_identity (r σ) (a σ) (u σ) (n σ)
      (phaseAcceleration s.E s.B F.flow zY σ) (receiverAcceleration zX (τ σ))
      (hr0 σ hσc) (hd σ hσc) (hD σ hσc)
    dsimp only [R,K]
    rw [hh]
    unfold signedRemainder
    abel
  apply ac_weighted_signed_ibp_closed hb.1 hψ hP hW hW' hK hR _ hWd
  intro σ hσ
  simpa only [sub_eq_neg_add] using hder σ hσ
lemma PhaseFlowOn.initial_branch_pullback {E B:Field} {T t:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (ht:t∈Ioo 0 T) (n:Sphere) (v:Vec):let y:=(zX t).1-t • n.1
    branchTime F.flow zX (y,v) T 0=t ∧
      branchDirection F.flow zX (y,v) T 0=n.1:=by
  let y:=(zX t).1-t • n.1
  have hT:0≤ T:=ht.1.le.trans ht.2.le
  have hgeom:(zX t).1-y=t • n.1:=by dsimp only [y]; abel
  have hnorm : ‖(zX t).1-y‖=t:=by
    rw [hgeom,norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,sphere_norm n,mul_one]
  have hm:=(zX.arrival_strictMono hT y).monotoneOn
    (Ioo_subset_Icc_self ht) ⟨hT,le_rfl⟩ ht.2.le
  have hclosed:0∈closedBranchDomain F.flow zX (y,v) T:=by
    refine ⟨⟨le_rfl,hT⟩,?_⟩
    rw [F.initial,zero_add]
    rw [hnorm] at hm
    linarith
  have htime:branchTime F.flow zX (y,v) T 0=t:=by
    symm
    apply F.branch_unique_closed zX (y,v) hclosed (Ioo_subset_Icc_self ht)
    rw [F.initial,sub_zero]
    exact hnorm.symm
  refine ⟨htime,?_⟩
  dsimp only [branchDirection]
  rw [htime,F.initial,sub_zero,hgeom,smul_smul,inv_mul_cancel₀ ht.1.ne',one_smul]
lemma PhaseFlowOn.branch_weight_ac {E B:Field} {T b:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase) (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T)
    {ψ : ℝ→ℝ} {L:ℝ≥0} (hψ : LipschitzOnWith L ψ (Icc 0 T)):AbsolutelyContinuousOnInterval (fun σ=>ψ (branchTime F.flow zX zY T σ)) 0 b:=by
  have hT:0≤ T:=hb.1.trans hb.2
  have hclosed:=F.closedBranchDomain_eq hT zX zY hb he
  obtain ⟨C,hC⟩:=F.branch_lipschitzOn_closed hT zX zY
  have hm:MapsTo (branchTime F.flow zX zY T) (closedBranchDomain F.flow zX zY T) (Icc 0 T):=by
    intro σ hσ
    have ht:=(F.branch_spec_closed zX zY hσ).1
    exact ⟨hσ.1.1.trans ht.1,ht.2⟩
  have h:=hψ.comp hC hm
  rw [hclosed,← uIcc_of_le hb.1] at h
  exact h.absolutelyContinuousOnInterval
lemma PhaseFlowOn.actual_temporal_signed_identity_closed {s:Solution} {T b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T)
    (zX : ReceiverCurve T) (zY : Phase) (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T)
    (hne:∀ σ∈Icc 0 T,(zX σ).1≠(F.flow zY σ).1)
    {ψ : ℝ→ℝ} {L:ℝ≥0} (hψ : LipschitzOnWith L ψ (Icc 0 T)) (hψT : ψ T=0)
    {W W' : ℝ→Vec→L[ℝ]Vec}
    (hW:ContinuousOn W (Icc 0 b)) (hW' : ContinuousOn W' (Icc 0 b))
    (hWd:∀ σ∈Ioo 0 b,HasDerivAt W (W' σ) σ):let τ:=branchTime F.flow zX zY T
    let r:=fun σ=>τ σ-σ
    let a:=fun σ=>velocity (zX (τ σ)).2
    let u:=fun σ=>velocity (F.flow zY σ).2
    let n:=branchDirection F.flow zX zY T
    ∫ σ in 0..b,ψ (τ σ) • W σ
      (signedForceKernel (r σ) (a σ) (u σ) (n σ) (phaseAcceleration s.E s.B F.flow zY σ)) =
      ψ (τ 0) • W 0 (retardedPrimitive (r 0) (a 0) (u 0) (n 0))+
      ∫ σ in 0..b,deriv (fun σ=>ψ (τ σ)) σ • W σ (retardedPrimitive (r σ) (a σ) (u σ) (n σ))+
        ψ (τ σ) • (W' σ (retardedPrimitive (r σ) (a σ) (u σ) (n σ))+
          W σ (signedRemainder (r σ) (a σ) (u σ) (n σ)
            (receiverAcceleration zX (τ σ)))):=by
  have h:=F.actual_weighted_signed_identity_closed hs zX zY hb he hne
    (F.branch_weight_ac zX zY hb he hψ) hW hW' hWd
  dsimp only at h ⊢
  simpa only [F.branch_final_endpoint zX zY hb he,hψT,zero_smul,sub_zero] using h
lemma deriv_comp_of_nonzero_strict {f ψ : ℝ→ℝ} {x c:ℝ}
    (hf:HasStrictDerivAt f c x) (hc:c≠0):deriv (fun r=>ψ (f r)) x=deriv ψ (f x)*c:=by
  by_cases hψ : DifferentiableAt ℝ ψ (f x)
  · exact (hψ.hasDerivAt.comp x hf.hasDerivAt).deriv
  · have hnot : ¬DifferentiableAt ℝ (ψ ∘ f) x:=by
      intro h
      let g:=hf.localInverse f c x hc
      have hg:HasStrictDerivAt g c⁻¹ (f x):=hf.to_localInverse hc
      have hleft:g (f x)=x:=(hf.eventually_left_inverse hc).self_of_nhds
      have hh:DifferentiableAt ℝ (ψ ∘ f) (g (f x)):=hleft.symm ▸ h
      have hi:=hh.comp (f x) hg.hasDerivAt.differentiableAt
      apply hψ
      apply hi.congr_of_eventuallyEq
      filter_upwards [hf.eventually_right_inverse hc] with y hy
      exact congrArg ψ hy.symm
    rw [show (fun r=>ψ (f r))=ψ ∘ f from rfl,deriv_zero_of_not_differentiableAt hnot,
      deriv_zero_of_not_differentiableAt hψ,zero_mul]
lemma PhaseFlowOn.branch_weight_deriv {E B:Field} {T σ : ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase)
    (hσ : σ∈branchDomain F.flow zX zY T)
    (hne:(zX σ).1≠(F.flow zY σ).1) (ψ : ℝ→ℝ):deriv (fun r=>ψ (branchTime F.flow zX zY T r)) σ=
      deriv ψ (branchTime F.flow zX zY T σ)*branchRate F.flow zX zY T σ:=by
  obtain ⟨hc,hd⟩:=F.branch_differential zX zY hσ hne
  have hs:HasStrictDerivAt (branchTime F.flow zX zY T)
      (branchRate F.flow zX zY T σ) σ:=hc.hasStrictDerivAt' hd (by norm_num)
  exact deriv_comp_of_nonzero_strict hs (F.branchRate_pos zX zY hσ hne).ne'
lemma PhaseFlowOn.branch_weight_deriv_integral {E B:Field} {T b:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase) (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T)
    (hne:∀ σ∈Icc 0 T,(zX σ).1≠(F.flow zY σ).1)
    (ψ : ℝ→ℝ) (G H:ℝ→Vec):(∫ σ in 0..b,deriv (fun r=>ψ (branchTime F.flow zX zY T r)) σ • G σ+H σ)=
      ∫ σ in 0..b,(deriv ψ (branchTime F.flow zX zY T σ)*branchRate F.flow zX zY T σ) • G σ+H σ:=by
  apply intervalIntegral.integral_congr_uIoo
  intro σ hσ
  have hσo : σ∈Ioo 0 b:=by simpa only [uIoo_of_le hb.1] using hσ
  have hdom : σ∈branchDomain F.flow zX zY T:=by
    rwa [F.branchDomain_eq (hb.1.trans hb.2) zX zY hb he]
  dsimp only
  rw [F.branch_weight_deriv zX zY hdom (hne σ ⟨hσo.1.le,hσo.2.le.trans hb.2⟩) ψ]
lemma PhaseFlowOn.actual_temporal_signed_formula {s:Solution} {T b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T)
    (zX : ReceiverCurve T) (zY : Phase) (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T)
    (hne:∀ σ∈Icc 0 T,(zX σ).1≠(F.flow zY σ).1)
    {ψ : ℝ→ℝ} {L:ℝ≥0} (hψ : LipschitzOnWith L ψ (Icc 0 T)) (hψT : ψ T=0)
    {W W' : ℝ→Vec→L[ℝ]Vec}
    (hW:ContinuousOn W (Icc 0 b)) (hW' : ContinuousOn W' (Icc 0 b))
    (hWd:∀ σ∈Ioo 0 b,HasDerivAt W (W' σ) σ):let τ:=branchTime F.flow zX zY T
    let r:=fun σ=>τ σ-σ
    let a:=fun σ=>velocity (zX (τ σ)).2
    let u:=fun σ=>velocity (F.flow zY σ).2
    let n:=branchDirection F.flow zX zY T
    ∫ σ in 0..b,ψ (τ σ) • W σ
      (signedForceKernel (r σ) (a σ) (u σ) (n σ) (phaseAcceleration s.E s.B F.flow zY σ)) =
      ψ (τ 0) • W 0 (retardedPrimitive (r 0) (a 0) (u 0) (n 0))+
      ∫ σ in 0..b,(deriv ψ (τ σ)*branchRate F.flow zX zY T σ) • W σ (retardedPrimitive (r σ) (a σ) (u σ) (n σ))+
        ψ (τ σ) • (W' σ (retardedPrimitive (r σ) (a σ) (u σ) (n σ))+
          W σ (signedRemainder (r σ) (a σ) (u σ) (n σ)
            (receiverAcceleration zX (τ σ)))):=by
  have h:=F.actual_temporal_signed_identity_closed hs zX zY hb he hne hψ hψT hW hW' hWd
  dsimp only at h ⊢
  rw [F.branch_weight_deriv_integral zX zY hb he hne ψ] at h
  exact h
lemma continuousOn_retardedPrimitive_space {Q:Type*} [TopologicalSpace Q] {r:Q → ℝ} {a u n:Q → Vec} {S:Set Q}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S)
    (hu:ContinuousOn u S) (hn:ContinuousOn n S)
    (hr0:∀ s ∈ S,r s ≠ 0) (hd:∀ s ∈ S,1-dot (n s) (u s) ≠ 0)
    (hD:∀ s ∈ S,1-dot (n s) (a s) ≠ 0):ContinuousOn (fun s=>retardedPrimitive (r s) (a s) (u s) (n s)) S:=by
  have hdu:ContinuousOn (fun s=>1-dot (n s) (u s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:Q=>(1:ℝ)) S).sub (hn.inner hu)
  have hDa:ContinuousOn (fun s=>1-dot (n s) (a s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:Q=>(1:ℝ)) S).sub (hn.inner ha)
  have hea:ContinuousOn (fun s=>1-dot (a s) (u s)) S:=by
    simp only [dot_eq_inner]
    exact (continuousOn_const:ContinuousOn (fun _:Q=>(1:ℝ)) S).sub (ha.inner hu)
  exact ((hr.mul hdu).inv₀ (fun s hs=>mul_ne_zero (hr0 s hs) (hd s hs))).smul
    (hu.sub ((hea.div hDa hD).smul hn))
def initialClosedCone (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):Set Phase :=
  {z | ‖(zX T).1-z.1‖≤ T}
lemma PhaseFlowOn.initial_closed_branch_mem {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T) (zY : Phase)
    (hy:zY∈initialClosedCone F.flow zX T):0∈closedBranchDomain F.flow zX zY T:=by
  refine ⟨⟨le_rfl,hT⟩,?_⟩
  simpa only [initialClosedCone,Set.mem_ofPred,F.initial,zero_add] using hy
lemma PhaseFlowOn.initial_branch_lipschitz {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T):∃ C:ℝ≥0,LipschitzOnWith C (fun z=>branchTime F.flow zX z T 0)
      (initialClosedCone F.flow zX T):=by
  obtain ⟨c,hc,hX⟩:=zX.timelike hT
  let C:ℝ≥0:=⟨1/(1-(c:ℝ)),by positivity⟩
  refine ⟨C,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro z hz w hw
  obtain ⟨ht,het⟩:=F.branch_spec_closed zX z (F.initial_closed_branch_mem hT zX z hz)
  obtain ⟨hu,heu⟩:=F.branch_spec_closed zX w (F.initial_closed_branch_mem hT zX w hw)
  let t:=branchTime F.flow zX z T 0
  let u:=branchTime F.flow zX w T 0
  have htu:=hX.dist_le_mul t ht u hu
  have he:t-u=‖(zX t).1-z.1‖-‖(zX u).1-w.1‖:=by
    rw [F.initial,sub_zero] at het heu
    exact congrArg₂ (fun a b:ℝ=>a-b) het heu
  have hdist:dist t u≤(c:ℝ)*dist t u+dist z w:=by
    have hn:=abs_norm_sub_norm_le ((zX t).1-z.1) ((zX u).1-w.1)
    have hh : ‖((zX t).1-z.1)-((zX u).1-w.1)‖≤
        dist (zX t).1 (zX u).1+dist z.1 w.1:=by
      rw [dist_eq_norm,dist_eq_norm]
      calc
        _ = ‖((zX t).1-(zX u).1)-(z.1-w.1)‖:=by congr 1; abel
        _ ≤ _:=norm_sub_le _ _
    rw [← he,← Real.dist_eq] at hn
    exact (hn.trans hh).trans (add_le_add htu (show dist z.1 w.1≤ dist z w from le_max_left _ _))
  change dist t u≤(1/(1-(c:ℝ)))*dist z w
  rw [div_mul_eq_mul_div,one_mul]
  apply (le_div_iff₀ (sub_pos.mpr hc)).mpr
  nlinarith
lemma PhaseFlowOn.initial_primitive_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T):ContinuousOn (fun z:Phase=>
      retardedPrimitive (branchTime F.flow zX z T 0)
        (velocity (zX (branchTime F.flow zX z T 0)).2)
        (velocity z.2) (branchDirection F.flow zX z T 0))
      (initialClosedCone F.flow zX T ∩ {z:Phase | z.1≠(zX 0).1}):=by
  let A:=initialClosedCone F.flow zX T ∩ {z:Phase | z.1≠(zX 0).1}
  let τ:=fun z=>branchTime F.flow zX z T 0
  have hm:∀ z∈A,0∈closedBranchDomain F.flow zX z T:=fun z hz=>
    F.initial_closed_branch_mem hT zX z hz.1
  have htm:MapsTo τ A (Icc 0 T):=fun z hz=>(F.branch_spec_closed zX z (hm z hz)).1
  have hne:∀ z∈A,(zX 0).1≠(F.flow z 0).1:=by
    intro z hz
    simpa only [F.initial] using Ne.symm hz.2
  have hpos:∀ z∈A,τ z≠0:=by
    intro z hz
    have hh:=F.branch_radius_pos_closed zX z (hm z hz) (hne z hz)
    simpa only [sub_zero] using hh.ne'
  have ht:ContinuousOn τ A:=by
    obtain ⟨C,hC⟩:=F.initial_branch_lipschitz hT zX
    exact hC.continuousOn.mono inter_subset_left
  have hX:=(zX.cont).comp ht htm
  have hn:ContinuousOn (fun z=>branchDirection F.flow zX z T 0) A:=by
    convert (ht.inv₀ hpos).smul (hX.fst.sub continuous_fst.continuousOn) using 1
    funext z
    simp only [branchDirection,sub_zero,F.initial,τ,Function.comp_apply]
    rfl
  have ha:=(contDiff_velocity (k:=1)).continuous.comp_continuousOn hX.snd
  have hu:ContinuousOn (fun z:Phase=>velocity z.2) A :=
    (contDiff_velocity (k:=1)).continuous.comp_continuousOn continuous_snd.continuousOn
  have hn1:∀ z∈A,‖branchDirection F.flow zX z T 0‖=1:=fun z hz=>
    F.branchDirection_norm_closed zX z (hm z hz) (hne z hz)
  exact continuousOn_retardedPrimitive_space ht ha hu hn hpos
    (fun z hz=>(cone_denom_pos z.2 _ (hn1 z hz)).ne')
    (fun z hz=>(cone_denom_pos (zX (τ z)).2 _ (hn1 z hz)).ne')
lemma normalisedSignedForce_flux {r:ℝ} (n a v b:Vec)
    (hr:r≠0) (hn : ‖n‖=1) (hD:1-dot n a≠0):(1-dot n a) • normalisedSignedForce r a (velocity v) n b=
      r^2 • (forceTransportKernel r n a v+forceSourceKernel r n a v b):=by
  rw [normalisedSignedForce,smul_smul]
  have hc:(1-dot n a)*((1-dot n (velocity v))/(1-dot n a))=1-dot n (velocity v):=by
    field_simp
  rw [hc,normalisedElectricKernel_eq hr,receiverQ_smul,smul_comm,
    ←physical_force_kernel r n a v b hr hn]
def CurvatureBound {U W:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f:U → W) (C:ℝ):Prop :=
  ∀ x h,‖f (x+h)+f (x-h)-(2:ℝ) • f x‖≤ C*‖h‖^2
lemma CurvatureBound.prodMk {U V W:Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f:U → V} {g:U → W} {H:ℝ}
    (hf:CurvatureBound f H) (hg:CurvatureBound g H):CurvatureBound (fun x=>(f x,g x)) H:=by
  intro x v
  exact max_le (hf x v) (hg x v)
lemma selectedDyadicCutoff_eventually {ι : Type*} [Fintype ι]
    {x : ι→ℝ} (hx:∀ i,0<x i) (S:Set (ι→ℕ)):∃ N:ℕ,selectedDyadicCutoff S =ᶠ[𝓝 x]
      (fun y=>∑ n∈selectedDyadicBox N S,dyadicMultiFactor n y):=by
  classical
  have hp (i : ι):=pow_unbounded_of_one_lt (4/x i) (by norm_num:(1:ℝ)<2)
  choose Ns hNs using hp
  let N:=∑ i,Ns i
  have hN (i : ι):4<(2:ℝ)^N*x i:=by
    have hNi:Ns i≤ N:=Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    exact ((div_lt_iff₀ (hx i)).mp (hNs i)).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hNi) (hx i).le)
  have he:∀ᶠ y in 𝓝 x,∀ i,x i/2<y i:=by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds (by linarith [hx i]))
  refine ⟨N,?_⟩
  filter_upwards [he] with y hy
  have hz:∀ n : ι→ℕ,n∉dyadicBox ι N → dyadicMultiFactor n y=0:=by
    intro n hn
    have hb:∃ i,N≤ n i:=by
      by_contra hb
      push Not at hb
      apply hn
      simpa only [dyadicBox,Fintype.mem_piFinset,Finset.mem_range] using hb
    obtain ⟨i,hi⟩:=hb
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply dyadicFactor_zero_large
    have hpN:0<(2:ℝ)^N:=by positivity
    have hpni:(2:ℝ)^N≤(2:ℝ)^(n i):=pow_le_pow_right₀ (by norm_num) hi
    have hyr:0≤ y i:=le_of_lt ((by linarith [hx i]:0<x i/2).trans (hy i))
    have hh:=mul_le_mul_of_nonneg_right hpni hyr
    have hh':=mul_lt_mul_of_pos_left (hy i) hpN
    linarith [hN i]
  unfold selectedDyadicCutoff
  rw [tsum_eq_sum (s:=dyadicBox ι N) (fun n hn=>?_)]
  · simpa only [selectedDyadicBox,id_eq] using
      (Finset.sum_indicator_eq_sum_filter (dyadicBox ι N)
        (fun _ n=>dyadicMultiFactor n y) (fun _=>S) id)
  · by_cases hs:n∈S
    · rw [indicator_of_mem hs,hz n hn]
    · exact indicator_of_notMem hs _
lemma contDiffAt_selectedDyadicCutoff {ι : Type*} [Fintype ι]
    {x : ι→ℝ} (hx:∀ i,0<x i) (S:Set (ι→ℕ)):ContDiffAt ℝ ∞ (selectedDyadicCutoff S) x:=by
  classical
  obtain ⟨N,he⟩:=selectedDyadicCutoff_eventually hx S
  apply (ContDiffAt.sum (s:=selectedDyadicBox N S) (fun n _=>?_)).congr_of_eventuallyEq he
  exact contDiffAt_prod (fun i _=>(contDiff_dyadicFactor (n i)).contDiffAt.comp x (contDiff_apply ℝ ℝ i).contDiffAt)
abbrev CutoffState:=ℝ × Vec × Vec × Vec
def stateCutoff (T:ℝ) (Q:Set (Fin 4→ℕ)) (z:CutoffState):ℝ :=
  selectedDyadicCutoff Q (physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2)
lemma contDiffAt_stateCutoff (T:ℝ) (Q:Set (Fin 4→ℕ)) {z:CutoffState}
    (hr:0<z.1) (hn : ‖z.2.1‖=1):ContDiffAt ℝ ∞ (stateCutoff T Q) z:=by
  have hc:ContDiffAt ℝ ∞ (fun z:CutoffState =>
      physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2) z:=by
    apply contDiffAt_pi.mpr
    intro i
    have hv:ContDiffAt ℝ ∞ (fun z:CutoffState=>velocity z.2.2.1) z :=
      (contDiff_velocity (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.fst
    have hw:ContDiffAt ℝ ∞ (fun z:CutoffState=>velocity z.2.2.2) z :=
      (contDiff_velocity (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.snd
    have hd:=(contDiffAt_const (c:=(1:ℝ))).sub
      ((contDiff_dot_pair (k:=∞)).contDiffAt.comp z (contDiffAt_id.snd.fst.prodMk hv))
    have hD:=(contDiffAt_const (c:=(1:ℝ))).sub
      ((contDiff_dot_pair (k:=∞)).contDiffAt.comp z (contDiffAt_id.snd.fst.prodMk hw))
    fin_cases i <;> simp only [physicalCutoffCoordinates]
    · exact contDiffAt_const.div ((contDiff_q (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.fst) (q_pos _).ne'
    · exact (hd.div_const 2).sqrt (div_pos (cone_denom_pos _ _ hn) (by norm_num)).ne'
    · exact (hD.div_const 2).sqrt (div_pos (cone_denom_pos _ _ hn) (by norm_num)).ne'
    · exact contDiffAt_id.fst.div_const _
  exact (contDiffAt_selectedDyadicCutoff (physicalCutoffCoordinates_pos hn hr) Q).comp z hc
lemma stateCutoff_closed_regularity {T a b:ℝ} (Q:Set (Fin 4→ℕ))
    {z z' : ℝ→CutoffState} (hz:ContinuousOn z (Icc a b))
    (hz' : ContinuousOn z' (Icc a b))
    (hr:∀ t∈Icc a b,0<(z t).1) (hn:∀ t∈Icc a b,‖(z t).2.1‖=1)
    (hd:∀ t∈Ioo a b,HasDerivAt z (z' t) t):ContinuousOn (fun t=>stateCutoff T Q (z t)) (Icc a b) ∧
    ContinuousOn (fun t=>fderiv ℝ (stateCutoff T Q) (z t) (z' t)) (Icc a b) ∧
    ∀ t∈Ioo a b,HasDerivAt (fun t=>stateCutoff T Q (z t))
      (fderiv ℝ (stateCutoff T Q) (z t) (z' t)) t:=by
  have hsc t (ht:t∈Icc a b):=contDiffAt_stateCutoff T Q (hr t ht) (hn t ht)
  refine ⟨fun t ht=>(hsc t ht).continuousAt.comp_continuousWithinAt (hz t ht),?_,?_⟩
  · apply ContinuousOn.clm_apply _ hz'
    intro t ht
    exact ((hsc t ht).continuousAt_fderiv (by simp)).comp_continuousWithinAt (hz t ht)
  · intro t ht
    exact ((hsc t (Ioo_subset_Icc_self ht)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hd t ht)
def branchCutoffState (α : Phase→ℝ→Phase) (T:ℝ) (zX : ℝ → Phase) (zY : Phase) (σ : ℝ):CutoffState :=
  (branchTime α zX zY T σ-σ,branchDirection α zX zY T σ,
    (α zY σ).2,(zX (branchTime α zX zY T σ)).2)
def branchCutoffStateRate (E B:Field) (α : Phase→ℝ→Phase) (T:ℝ)
    {T₀ : ℝ} (zX : ReceiverCurve T₀) (zY : Phase) (σ : ℝ):CutoffState :=
  let τ:=branchTime α zX zY T σ
  let n:=branchDirection α zX zY T σ
  let ρ:=branchRate α zX zY T σ
  (ρ-1,(τ-σ)⁻¹ • coneMotion (velocity (zX τ).2) (velocity (α zY σ).2) n,
    (lorentzField E B (σ,α zY σ)).2,ρ • (zX.force τ))
lemma PhaseFlowOn.branchCutoffState_hasDerivAt {E B:Field} {T σ : ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (zY : Phase)
    (hσ : σ∈branchDomain F.flow zX zY T)
    (hne:(zX σ).1≠(F.flow zY σ).1):HasDerivAt (branchCutoffState F.flow T zX zY)
      (branchCutoffStateRate E B F.flow T zX zY σ) σ:=by
  have hτ:=(F.branch_differential zX zY hσ hne).2
  have hY:=((F.ode zY σ (Ioo_subset_Icc_self hσ.1)).hasDerivAt
    (Icc_mem_nhds hσ.1.1 hσ.1.2)).snd
  exact (hτ.sub (hasDerivAt_id σ)).prodMk
    ((F.branchDirection_hasDerivAt zX zY hσ hne).prodMk
      (hY.prodMk (F.retardedMomentum_hasDerivAt zX zY hσ hne)))
lemma PhaseFlowOn.momentumForce_continuousOn_closed {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (z:Phase):ContinuousOn (fun t=>(lorentzField s.E s.B (t,F.flow z t)).2) (Icc 0 T):=by
  have hf:=F.continuousOn_time z
  have hp:ContinuousOn (fun t=>(t,(F.flow z t).1)) (Icc 0 T):=continuousOn_id.prodMk hf.fst
  have hE:ContinuousOn (fun t=>s.E (t,(F.flow z t).1)) (Icc 0 T) :=
    hs.E_smooth.continuousOn.comp hp (fun t ht=>⟨ht,mem_univ _⟩)
  have hB:ContinuousOn (fun t=>s.B (t,(F.flow z t).1)) (Icc 0 T) :=
    hs.B_smooth.continuousOn.comp hp (fun t ht=>⟨ht,mem_univ _⟩)
  have hu:ContinuousOn (fun t=>velocity (F.flow z t).2) (Icc 0 T) :=
    (contDiff_velocity (k:=1)).continuous.comp_continuousOn hf.snd
  exact hE.add ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.prodMk hB))
lemma PhaseFlowOn.branchCutoffState_closed_regularity {s:Solution} {T b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (zY : Phase)
    (hb:b∈Icc 0 T) (he:b+‖(zX T).1-(F.flow zY b).1‖=T)
    (hne:∀ σ∈Icc 0 T,(zX σ).1≠(F.flow zY σ).1):ContinuousOn (branchCutoffState F.flow T zX zY) (Icc 0 b) ∧
    ContinuousOn (branchCutoffStateRate s.E s.B F.flow T zX zY) (Icc 0 b) ∧
    (∀ σ∈Icc 0 b,0<(branchCutoffState F.flow T zX zY σ).1) ∧
    (∀ σ∈Icc 0 b,‖(branchCutoffState F.flow T zX zY σ).2.1‖=1):=by
  let τ:=branchTime F.flow zX zY T
  let r:=fun σ=>τ σ-σ
  let a:=fun σ=>velocity (zX (τ σ)).2
  let u:=fun σ=>velocity (F.flow zY σ).2
  let n:=branchDirection F.flow zX zY T
  have hT:0≤ T:=hb.1.trans hb.2
  have hsub:Icc 0 b⊆Icc 0 T:=fun _ hx=>⟨hx.1,hx.2.trans hb.2⟩
  have hclosed:=F.closedBranchDomain_eq hT zX zY hb he
  have hmem:∀ σ∈Icc 0 b,σ∈closedBranchDomain F.flow zX zY T:=by
    intro σ hσ
    rwa [hclosed]
  have htmem:∀ σ∈Icc 0 b,τ σ∈Icc 0 T:=fun σ hσ=>
    ⟨hσ.1.trans (F.branch_spec_closed zX zY (hmem σ hσ)).1.1,
      (F.branch_spec_closed zX zY (hmem σ hσ)).1.2⟩
  have hτ : ContinuousOn τ (Icc 0 b):=by
    obtain ⟨C,hC⟩:=F.branch_lipschitzOn_closed hT zX zY
    simpa only [hclosed] using hC.continuousOn
  have hr:ContinuousOn r (Icc 0 b):=hτ.sub continuousOn_id
  have hX:=(zX.cont).comp hτ htmem
  have hY:=(F.continuousOn_time zY).mono hsub
  have ha:ContinuousOn a (Icc 0 b):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn hX.snd
  have hu:ContinuousOn u (Icc 0 b):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn hY.snd
  have hrp:∀ σ∈Icc 0 b,0<r σ:=fun σ hσ=>
    F.branch_radius_pos_closed zX zY (hmem σ hσ) (hne σ (hsub hσ))
  have hn:ContinuousOn n (Icc 0 b):=(hr.inv₀ (fun σ hσ=>(hrp σ hσ).ne')).smul (hX.fst.sub hY.fst)
  have hnorm:∀ σ∈Icc 0 b,‖n σ‖=1:=fun σ hσ=>
    F.branchDirection_norm_closed zX zY (hmem σ hσ) (hne σ (hsub hσ))
  have hd:ContinuousOn (fun σ=>1-dot (n σ) (u σ)) (Icc 0 b):=by
    simp only [dot_eq_inner]
    exact (continuousOn_const (c:=(1:ℝ))).sub (hn.inner hu)
  have hD:ContinuousOn (fun σ=>1-dot (n σ) (a σ)) (Icc 0 b):=by
    simp only [dot_eq_inner]
    exact (continuousOn_const (c:=(1:ℝ))).sub (hn.inner ha)
  have hρ : ContinuousOn (branchRate F.flow zX zY T) (Icc 0 b) :=
    hd.div hD (fun σ hσ=>(cone_denom_pos _ _ (hnorm σ hσ)).ne')
  have hN:ContinuousOn (fun σ=>(r σ)⁻¹ • coneMotion (a σ) (u σ) (n σ)) (Icc 0 b) :=
    (hr.inv₀ (fun σ hσ=>(hrp σ hσ).ne')).smul
      (((hρ.smul (ha.sub hn)).add hn).sub hu)
  have hKY:=(F.momentumForce_continuousOn_closed hs zY).mono hsub
  have hKX:=(zX.force_cont).comp hτ htmem
  exact ⟨hr.prodMk (hn.prodMk (hY.snd.prodMk hX.snd)),
    (hρ.sub continuousOn_const).prodMk (hN.prodMk (hKY.prodMk (hρ.smul hKX))),hrp,hnorm⟩
def branchSelectedRate (E B:Field) (α : Phase→ℝ→Phase) (T:ℝ)
    {T₀ : ℝ} (zX : ReceiverCurve T₀) (zY : Phase) (Q:Set (Fin 4→ℕ)) (σ : ℝ):ℝ :=
  fderiv ℝ (stateCutoff T Q) (branchCutoffState α T zX zY σ)
    (branchCutoffStateRate E B α T zX zY σ)
lemma PhaseFlowOn.actual_selected_closed_regularity {s:Solution} {T b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (zY : Phase)
    (hb:b∈Icc 0 T) (he:b+‖(zX T).1-(F.flow zY b).1‖=T)
    (hne:∀ σ∈Icc 0 T,(zX σ).1≠(F.flow zY σ).1) (Q:Set (Fin 4→ℕ)):let χ:=fun σ=>selectedDyadicCutoff Q (actualCutoffCoordinates F.flow T zX zY σ)
    let χ':=branchSelectedRate s.E s.B F.flow T zX zY Q
    ContinuousOn χ (Icc 0 b) ∧ ContinuousOn χ' (Icc 0 b) ∧
      ∀ σ∈Ioo 0 b,HasDerivAt χ (χ' σ) σ:=by
  obtain ⟨hz,hz',hr,hn⟩:=F.branchCutoffState_closed_regularity hs zX zY hb he hne
  apply stateCutoff_closed_regularity Q hz hz' hr hn
  intro σ hσ
  have hdom : σ∈branchDomain F.flow zX zY T:=by
    rwa [F.branchDomain_eq (hb.1.trans hb.2) zX zY hb he]
  exact F.branchCutoffState_hasDerivAt zX zY hdom (hne σ ⟨hσ.1.le,hσ.2.le.trans hb.2⟩)
lemma PhaseFlowOn.actual_selected_temporal_signed_formula {s:Solution} {T b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T)
    (zX : ReceiverCurve T) (zY : Phase) (hb:b∈Icc 0 T)
    (he:b+‖(zX T).1-(F.flow zY b).1‖=T)
    (hne:∀ σ∈Icc 0 T,(zX σ).1≠(F.flow zY σ).1)
    (Q:Set (Fin 4→ℕ))
    {ψ : ℝ→ℝ} {L:NNReal} (hψ : LipschitzOnWith L ψ (Icc 0 T)) (hψT : ψ T=0)
    {W W' : ℝ→Vec→L[ℝ]Vec}
    (hW:ContinuousOn W (Icc 0 b)) (hW' : ContinuousOn W' (Icc 0 b))
    (hWd:∀ σ∈Ioo 0 b,HasDerivAt W (W' σ) σ):let χ:=fun σ=>selectedDyadicCutoff Q (actualCutoffCoordinates F.flow T zX zY σ)
    let χ':=branchSelectedRate s.E s.B F.flow T zX zY Q
    let τ:=branchTime F.flow zX zY T
    let r:=fun σ=>τ σ-σ
    let a:=fun σ=>velocity (zX (τ σ)).2
    let u:=fun σ=>velocity (F.flow zY σ).2
    let n:=branchDirection F.flow zX zY T
    ∫ σ in 0..b,(ψ (τ σ)*χ σ) • W σ
      (signedForceKernel (r σ) (a σ) (u σ) (n σ) (phaseAcceleration s.E s.B F.flow zY σ)) =
      (ψ (τ 0)*χ 0) • W 0 (retardedPrimitive (r 0) (a 0) (u 0) (n 0))+
      ∫ σ in 0..b,(deriv ψ (τ σ)*branchRate F.flow zX zY T σ*χ σ+ψ (τ σ)*χ' σ) •
        W σ (retardedPrimitive (r σ) (a σ) (u σ) (n σ))+
        (ψ (τ σ)*χ σ) • (W' σ (retardedPrimitive (r σ) (a σ) (u σ) (n σ))+
          W σ (signedRemainder (r σ) (a σ) (u σ) (n σ)
            (receiverAcceleration zX (τ σ)))):=by
  obtain ⟨hχ,hχ',hχd⟩:=F.actual_selected_closed_regularity hs zX zY hb he hne Q
  have h:=F.actual_temporal_signed_formula hs zX zY hb he hne hψ hψT
    (hχ.smul hW) ((hχ.smul hW').add (hχ'.smul hW))
    (fun σ hσ=>(hχd σ hσ).smul (hWd σ hσ))
  dsimp only at h ⊢
  simp only [Pi.smul_apply',Pi.add_apply,smul_apply,smul_smul,add_apply,smul_add,add_smul] at h ⊢
  convert h using 1
  congr 1
  apply intervalIntegral.integral_congr
  intro σ hσ
  abel_nf
lemma PhaseFlowOn.branchCutoffState_continuousAt {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) {p:ℝ×Phase}
    (hp:p∈jointBranchDomain F.flow zX T):ContinuousAt (fun q:ℝ×Phase=>branchCutoffState F.flow T zX q.2 q.1) p:=by
  have hτ:=F.joint_branch_continuousAt zX hp
  have ht:=F.branch_time_mem zX p.2 hp.1 hp.2
  have hX:=((zX.cont).continuousAt
    (Icc_mem_nhds (hp.1.1.1.trans ht.1) ht.2)).comp (f:=fun q:ℝ×Phase=>branchTime F.flow zX q.2 T q.1) hτ
  have hY:=(F.joint p.2 p.1 hp.1.1).continuousAt
  have hr:=hτ.sub continuousAt_fst
  have hr0:branchTime F.flow zX p.2 T p.1-p.1≠0:=(sub_pos.mpr ht.1).ne'
  exact hr.prodMk (((hr.inv₀ hr0).smul (hX.fst.sub hY.fst)).prodMk
    (hY.snd.prodMk hX.snd))
lemma PhaseFlowOn.joint_momentumForce_continuousAt {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) {p:ℝ×Phase}
    (hp:p.1∈Ioo 0 T):ContinuousAt (fun q:ℝ×Phase=>(lorentzField s.E s.B (q.1,F.flow q.2 q.1)).2) p:=by
  have hF:=(F.joint p.2 p.1 hp).continuousAt
  have hx:=continuousAt_fst.prodMk hF.fst
  have hm:(p.1,(F.flow p.2 p.1).1)∈interior (Icc 0 T ×ˢ (univ:Set Vec)):=by
    rw [interior_prod_eq,interior_Icc,interior_univ]
    exact ⟨hp,mem_univ _⟩
  have hE:=(hs.E_smooth.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp hm)).comp (f:=fun q:ℝ×Phase=>(q.1,(F.flow q.2 q.1).1)) hx
  have hB:=(hs.B_smooth.continuousOn.continuousAt (mem_interior_iff_mem_nhds.mp hm)).comp (f:=fun q:ℝ×Phase=>(q.1,(F.flow q.2 q.1).1)) hx
  have hu:=(contDiff_velocity (k:=1)).continuous.continuousAt.comp hF.snd
  exact hE.add ((contDiff_cross (k:=1)).continuous.continuousAt.comp (hu.prodMk hB))
lemma PhaseFlowOn.branchCutoffStateRate_continuousAt {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) {p:ℝ×Phase}
    (hp:p∈jointBranchDomain F.flow zX T):ContinuousAt (fun q:ℝ×Phase=>branchCutoffStateRate s.E s.B F.flow T zX q.2 q.1) p:=by
  have hz:=F.branchCutoffState_continuousAt zX hp
  have hτ:=F.joint_branch_continuousAt zX hp
  have ht:=F.branch_time_mem zX p.2 hp.1 hp.2
  have hn:=F.branchDirection_norm zX p.2 hp.1 hp.2
  have ha:=(contDiff_velocity (k:=1)).continuous.continuousAt.comp hz.snd.snd.snd
  have hu:=(contDiff_velocity (k:=1)).continuous.continuousAt.comp hz.snd.snd.fst
  have hd:=(continuousAt_const (y:=(1:ℝ))).sub
    ((contDiff_dot_pair (k:=1)).continuous.continuousAt.comp (hz.snd.fst.prodMk hu))
  have hD:=(continuousAt_const (y:=(1:ℝ))).sub
    ((contDiff_dot_pair (k:=1)).continuous.continuousAt.comp (hz.snd.fst.prodMk ha))
  have hD0:1-dot (branchDirection F.flow zX p.2 T p.1)
      (velocity (zX (branchTime F.flow zX p.2 T p.1)).2)≠0 :=
    (cone_denom_pos _ _ hn).ne'
  have hρ:=hd.div hD hD0
  have hr0:branchTime F.flow zX p.2 T p.1-p.1≠0:=(sub_pos.mpr ht.1).ne'
  have hN:=(hz.fst.inv₀ hr0).smul
    (((hρ.smul (ha.sub hz.snd.fst)).add hz.snd.fst).sub hu)
  have hKY:=F.joint_momentumForce_continuousAt hs hp.1.1
  have hKX:=((zX.force_cont).continuousAt
    (Icc_mem_nhds (hp.1.1.1.trans ht.1) ht.2)).comp (f:=fun q:ℝ×Phase=>branchTime F.flow zX q.2 T q.1) hτ
  exact (hρ.sub continuousAt_const).prodMk (hN.prodMk (hKY.prodMk (hρ.smul hKX)))
lemma PhaseFlowOn.branchSelectedRate_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)):Measurable ((jointBranchDomain F.flow zX T).indicator
      (fun p:ℝ×Phase=>branchSelectedRate s.E s.B F.flow T zX p.2 Q p.1)):=by
  classical
  have hc:ContinuousOn (fun p:ℝ×Phase=>branchSelectedRate s.E s.B F.flow T zX p.2 Q p.1)
      (jointBranchDomain F.flow zX T):=by
    intro p hp
    have hsc:=contDiffAt_stateCutoff T Q (z:=branchCutoffState F.flow T zX p.2 p.1)
      (sub_pos.mpr (F.branch_time_mem zX p.2 hp.1 hp.2).1)
      (F.branchDirection_norm zX p.2 hp.1 hp.2)
    exact (((hsc.continuousAt_fderiv (by simp)).comp (f:=fun q:ℝ×Phase=>branchCutoffState F.flow T zX q.2 q.1)
      (F.branchCutoffState_continuousAt zX hp)).clm_apply
        (F.branchCutoffStateRate_continuousAt hs zX hp)).continuousWithinAt
  exact hc.measurable_piecewise continuousOn_const (F.isOpen_jointBranchDomain zX).measurableSet
lemma PhaseFlowOn.selectedCutoff_measurable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ)):Measurable ((jointBranchDomain F.flow zX T).indicator
      (fun p:ℝ×Phase=>selectedDyadicCutoff Q (actualCutoffCoordinates F.flow T zX p.2 p.1))):=by
  classical
  have hc:ContinuousOn (fun p:ℝ×Phase=>stateCutoff T Q (branchCutoffState F.flow T zX p.2 p.1))
      (jointBranchDomain F.flow zX T):=by
    intro p hp
    exact ((contDiffAt_stateCutoff T Q (z:=branchCutoffState F.flow T zX p.2 p.1)
      (sub_pos.mpr (F.branch_time_mem zX p.2 hp.1 hp.2).1)
      (F.branchDirection_norm zX p.2 hp.1 hp.2)).continuousAt.comp (f:=fun q:ℝ×Phase=>branchCutoffState F.flow T zX q.2 q.1)
        (F.branchCutoffState_continuousAt zX hp)).continuousWithinAt
  exact hc.measurable_piecewise continuousOn_const (F.isOpen_jointBranchDomain zX).measurableSet
lemma norm_fderiv_velocity_apply_le (v h:Vec) :
    ‖fderiv ℝ velocity v h‖≤‖h‖:=by
  apply ((fderiv ℝ velocity v).le_opNorm h).trans
  have hi:(q v)⁻¹≤1:=inv_le_one_of_one_le₀ (one_le_q v)
  exact (mul_le_mul_of_nonneg_right (norm_fderiv_velocity_le v) (norm_nonneg h)).trans
    (by simpa using mul_le_mul_of_nonneg_right hi (norm_nonneg h))
lemma deficit_rate_bound {N V:ℝ→Vec} {n' v' : Vec} {t:ℝ}
    (hN:HasDerivAt N n' t) (hV:HasDerivAt V v' t) (hn : ‖N t‖=1) :
    |deriv (fun s=>1-dot (N s) (velocity (V s))) t|≤‖n'‖+‖v'‖:=by
  have hu:=((contDiff_velocity (k:=1)).differentiable one_ne_zero (V t)).hasFDerivAt.comp_hasDerivAt t hV
  have hd:=(hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_dot hN hu)
  change HasDerivAt (fun s=>1-dot (N s) (velocity (V s))) _ t at hd
  rw [hd.deriv]
  simp only [zero_sub,abs_neg]
  apply (abs_add_le _ _).trans
  have ha : |dot (N t) (fderiv ℝ velocity (V t) v')|≤‖v'‖:=by
    apply (abs_dot_le _ _).trans
    rw [hn,one_mul]
    exact norm_fderiv_velocity_apply_le _ _
  have hb : |dot n' (velocity (V t))|≤‖n'‖ :=
    (abs_dot_le _ _).trans (by
      simpa using mul_le_mul_of_nonneg_left (norm_velocity_lt_one (V t)).le (norm_nonneg n'))
  simpa only [Function.comp_apply] using add_le_add ha hb |>.trans (le_of_eq (add_comm _ _))
lemma physical_cutoff_coarse_rates {T t:ℝ} {V W N:ℝ→Vec} {R:ℝ→ℝ}
    {v' w' n' : Vec} {r' : ℝ} (hn : ‖N t‖=1) (hr:0<R t)
    (hV:HasDerivAt V v' t) (hW:HasDerivAt W w' t)
    (hN:HasDerivAt N n' t) (hR:HasDerivAt R r' t):∑ i:Fin 4,|deriv (fun s=>physicalCutoffCoordinates T (R s) (N s) (V s) (W s) i) t /
        physicalCutoffCoordinates T (R t) (N t) (V t) (W t) i| ≤
      ‖v'‖+(‖n'‖+‖v'‖)/(2*(1-dot (N t) (velocity (V t))))+
        (‖n'‖+‖w'‖)/(2*(1-dot (N t) (velocity (W t))))+|r'|/R t:=by
  have hq:=((contDiff_q (k:=1)).differentiable one_ne_zero (V t)).hasFDerivAt.comp_hasDerivAt t hV
  rw [fderiv_q_apply] at hq
  change HasDerivAt (fun s=>q (V s)) _ t at hq
  have hu:=((contDiff_velocity (k:=1)).differentiable one_ne_zero (V t)).hasFDerivAt.comp_hasDerivAt t hV
  have ha:=((contDiff_velocity (k:=1)).differentiable one_ne_zero (W t)).hasFDerivAt.comp_hasDerivAt t hW
  have hd:=(hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_dot hN hu)
  change HasDerivAt (fun s=>1-dot (N s) (velocity (V s))) _ t at hd
  have hD:=(hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_dot hN ha)
  change HasDerivAt (fun s=>1-dot (N s) (velocity (W s))) _ t at hD
  have hdp:=cone_denom_pos (V t) (N t) hn
  have hDp:=cone_denom_pos (W t) (N t) hn
  have hed:=angularCoordinate_log_deriv hd hdp
  have heD:=angularCoordinate_log_deriv hD hDp
  have heq:=inverseCoordinate_log_deriv hq (q_pos (V t))
  have hdb:=deficit_rate_bound hN hV hn
  have hDb:=deficit_rate_bound hN hW hn
  rw [hd.deriv] at hdb
  rw [hD.deriv] at hDb
  have hqb : |-dot (velocity (V t)) v'/q (V t)|≤‖v'‖:=by
    rw [abs_div,abs_neg,abs_of_pos (q_pos _)]
    apply (div_le_iff₀ (q_pos _)).mpr
    apply (abs_dot_le _ _).trans
    apply (mul_le_mul_of_nonneg_right (norm_velocity_lt_one _).le (norm_nonneg _)).trans
    rw [one_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) (one_le_q _)
  have her:deriv (fun s=>R s/max 1 T) t/(R t/max 1 T)=r'/R t:=by
    rw [(hR.div_const (max 1 T)).deriv]
    have hm:max 1 T≠0:=(lt_of_lt_of_le (by norm_num:(0:ℝ)<1) (le_max_left _ _)).ne'
    field_simp
  simp only [Fin.sum_univ_succ,Fin.isValue,physicalCutoffCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero]
  rw [heq,hed,heD,her]
  rw [abs_div,abs_neg,abs_of_pos (q_pos _)] at hqb
  simp only [abs_div,abs_neg,abs_of_pos (q_pos _),abs_of_pos (mul_pos (by norm_num:(0:ℝ)<2) hdp),
    abs_of_pos (mul_pos (by norm_num:(0:ℝ)<2) hDp),abs_of_pos hr]
  have hddiv:=div_le_div_of_nonneg_right hdb (mul_pos (by norm_num:(0:ℝ)<2) hdp).le
  have hDdiv:=div_le_div_of_nonneg_right hDb (mul_pos (by norm_num:(0:ℝ)<2) hDp).le
  linarith
def cutoffRateMajorant (r:ℝ) (a u n vy vx:Vec):ℝ :=
  let ρ:=(1-dot n u)/(1-dot n a)
  |r| *‖vy‖+(‖coneMotion a u n‖+|r| *‖vy‖)/(2*(1-dot n u))+
    (‖coneMotion a u n‖+|r| *‖ρ • vx‖)/(2*(1-dot n a))+|ρ-1|
lemma cutoffRateMajorant_eq {r:ℝ} (hr:0<r) (a u n vy vx:Vec):cutoffRateMajorant r a u n vy vx =
    r*(‖vy‖+(‖r⁻¹ • coneMotion a u n‖+‖vy‖)/(2*(1-dot n u))+
      (‖r⁻¹ • coneMotion a u n‖+‖((1-dot n u)/(1-dot n a)) • vx‖)/(2*(1-dot n a))+
        |(1-dot n u)/(1-dot n a)-1|/r):=by
  simp only [cutoffRateMajorant,abs_of_pos hr,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
  field_simp [hr.ne']
lemma PhaseFlowOn.branchSelectedRate_coarse_bound {s:Solution} {T σ C:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (zY : Phase)
    (hσ : σ∈branchDomain F.flow zX zY T)
    (hne:(zX σ).1≠(F.flow zY σ).1)
    (Q:Set (Fin 4→ℕ)) (hC0:0≤ C)
    (hC:∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C):let τ:=branchTime F.flow zX zY T σ
    (τ-σ)*|branchSelectedRate s.E s.B F.flow T zX zY Q σ| ≤
      (5:ℝ)^4*C*cutoffRateMajorant (τ-σ) (velocity (zX τ).2)
        (velocity (F.flow zY σ).2) (branchDirection F.flow zX zY T σ)
        (lorentzField s.E s.B (σ,F.flow zY σ)).2
        (zX.force τ):=by
  dsimp only
  have hr:0<branchTime F.flow zX zY T σ-σ :=
    sub_pos.mpr (F.branch_time_mem zX zY hσ hne).1
  have hn:=F.branchDirection_norm zX zY hσ hne
  have hχ:=((contDiffAt_stateCutoff T Q
    (z:=branchCutoffState F.flow T zX zY σ) hr hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt σ
      (F.branchCutoffState_hasDerivAt zX zY hσ hne)
  have hχeq:deriv (fun r=>selectedDyadicCutoff Q (actualCutoffCoordinates F.flow T zX zY r)) σ=
      branchSelectedRate s.E s.B F.flow T zX zY Q σ:=hχ.deriv
  have hb:=selectedDyadicCutoff_uniform_log_bound hC0 hC
    (fun i=>(F.actualCutoffCoordinates_contDiffAt hs zX zY hσ hne i).differentiableAt one_ne_zero)
    (F.actualCutoffCoordinates_pos zX zY hσ hne) Q
  rw [hχeq] at hb
  have hY:=((F.ode zY σ (Ioo_subset_Icc_self hσ.1)).hasDerivAt
    (Icc_mem_nhds hσ.1.1 hσ.1.2)).snd
  have hX:=F.retardedMomentum_hasDerivAt zX zY hσ hne
  have hN:=F.branchDirection_hasDerivAt zX zY hσ hne
  have hR:=(F.branch_differential zX zY hσ hne).2.sub (hasDerivAt_id σ)
  have hsumb:=physical_cutoff_coarse_rates (T:=T)
    (R:=fun t=>branchTime F.flow zX zY T t-t) hn hr hY hX hN hR
  change ∑ i:Fin 4,|deriv (fun r=>actualCutoffCoordinates F.flow T zX zY r i) σ /
      actualCutoffCoordinates F.flow T zX zY σ i| ≤ _ at hsumb
  rw [cutoffRateMajorant_eq hr]
  simp only [Fintype.card_fin] at hb
  have hm:=mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_left hsumb (by positivity))) hr.le
  rw [mul_left_comm (5^4*C)]
  exact hm
lemma retardedPrimitive_eq_inverse_smul (r:ℝ) (a u n:Vec):retardedPrimitive r a u n=r⁻¹ • normalisedPrimitive 1 a u n:=by
  simp only [retardedPrimitive,normalisedPrimitive,smul_smul,one_div,mul_inv]
lemma cutoff_primitive_norm_bound {r c B:ℝ} (hr:0<r) (a u n:Vec)
    (hb:r*|c|≤ B) :
    ‖c • retardedPrimitive r a u n‖≤ r⁻¹^2*‖B • normalisedPrimitive 1 a u n‖:=by
  have hB:0≤ B:=(mul_nonneg hr.le (abs_nonneg _)).trans hb
  rw [retardedPrimitive_eq_inverse_smul,norm_smul,norm_smul,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),norm_smul,Real.norm_eq_abs,abs_of_nonneg hB]
  calc
    |c| * (r⁻¹ * ‖normalisedPrimitive 1 a u n‖) =
        (r*|c|)*(r⁻¹^2*‖normalisedPrimitive 1 a u n‖):=by
      field_simp [ne_of_gt hr]
    _ ≤ B*(r⁻¹^2*‖normalisedPrimitive 1 a u n‖) :=
      mul_le_mul_of_nonneg_right hb (by positivity)
    _ = r⁻¹^2*(B*‖normalisedPrimitive 1 a u n‖):=by ring
lemma continuousOn_cutoffRateMajorant {Q:Type*} [TopologicalSpace Q]
    {r:Q→ℝ} {a u n vy vx:Q→Vec} {S:Set Q}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S) (hu:ContinuousOn u S)
    (hn:ContinuousOn n S) (hvy:ContinuousOn vy S) (hvx:ContinuousOn vx S)
    (hd:∀p∈S,1-dot (n p) (u p)≠0) (hD:∀p∈S,1-dot (n p) (a p)≠0):ContinuousOn (fun p=>cutoffRateMajorant (r p) (a p) (u p) (n p) (vy p) (vx p)) S:=by
  have hdot {f g:Q→Vec} (hf:ContinuousOn f S) (hg:ContinuousOn g S):ContinuousOn (fun p=>dot (f p) (g p)) S:=by
    simpa only [dot_eq_inner] using hf.inner hg
  have hdc:=(continuousOn_const (c:=(1:ℝ))).sub (hdot hn hu)
  have hDc:=(continuousOn_const (c:=(1:ℝ))).sub (hdot hn ha)
  have hρ:=hdc.div hDc hD
  have hm:ContinuousOn (fun p=>coneMotion (a p) (u p) (n p)) S :=
    ((hρ.smul (ha.sub hn)).add hn).sub hu
  exact (((hr.abs.mul hvy.norm).add
    ((hm.norm.add (hr.abs.mul hvy.norm)).div (continuousOn_const.mul hdc)
      (fun p hp=>mul_ne_zero (by norm_num) (hd p hp)))).add
    ((hm.norm.add (hr.abs.mul (hρ.smul hvx).norm)).div (continuousOn_const.mul hDc)
      (fun p hp=>mul_ne_zero (by norm_num) (hD p hp)))).add
        (hρ.sub continuousOn_const).abs
lemma EnergyPrefix.continuousOn_momentumForce {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T):ContinuousOn (fun p:ℝ×Phase=>(lorentzField s.E s.B p).2)
      (Icc 0 T ×ˢ (univ:Set Phase)):=by
  have hp:Continuous (fun p:ℝ×Phase=>(p.1,p.2.1)):=continuous_fst.prodMk continuous_snd.fst
  have hE:ContinuousOn (fun p:ℝ×Phase=>s.E (p.1,p.2.1)) (Icc 0 T ×ˢ (univ:Set Phase)) :=
    hs.E_smooth.continuousOn.comp hp.continuousOn (fun _ hp=>⟨hp.1,mem_univ _⟩)
  have hB:ContinuousOn (fun p:ℝ×Phase=>s.B (p.1,p.2.1)) (Icc 0 T ×ˢ (univ:Set Phase)) :=
    hs.B_smooth.continuousOn.comp hp.continuousOn (fun _ hp=>⟨hp.1,mem_univ _⟩)
  have hu:=(contDiff_velocity (k:=1)).continuous.comp (continuous_snd.snd:Continuous (fun p:ℝ×Phase=>p.2.2))
  exact hE.add ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.continuousOn.prodMk hB))
def normalisedCutoffPrimitive (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (K:ℝ) (p:ConeKernelState):Vec :=
  (K*cutoffRateMajorant (p.1.1-p.1.2) (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1
    (lorentzField s.E s.B (p.1.2,p.2.2)).2 (zX.force p.1.1)) •
    normalisedPrimitive 1 (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1
lemma PhaseFlowOn.normalisedCutoffPrimitive_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (K:ℝ):ContinuousOn (normalisedCutoffPrimitive s F.flow zX K) (coneKernelDomain T):=by
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2)
      (coneKernelDomain T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn
        (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd)
  have hu:Continuous (fun p:ConeKernelState=>velocity p.2.2.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd
  have hn:Continuous (fun p:ConeKernelState=>p.2.1):=continuous_snd.fst
  have hvy:ContinuousOn (fun p:ConeKernelState=>(lorentzField s.E s.B (p.1.2,p.2.2)).2)
      (coneKernelDomain T):=hs.continuousOn_momentumForce.comp
        (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn (fun _ hp=>⟨hp.1.2,mem_univ _⟩)
  have hvx:ContinuousOn (fun p:ConeKernelState=>(zX.force p.1.1))
      (coneKernelDomain T):=(zX.force_cont).comp
        continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)
  have hd:∀p∈coneKernelDomain T,1-dot p.2.1 (velocity p.2.2.2)≠0:=fun p hp=>
    (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
  have hD:∀p∈coneKernelDomain T,1-dot p.2.1 (velocity (zX p.1.1).2)≠0:=fun p hp=>
    (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
  exact (continuousOn_const.mul (continuousOn_cutoffRateMajorant
    (continuous_fst.fst.sub continuous_fst.snd).continuousOn ha hu.continuousOn hn.continuousOn hvy hvx hd hD)).smul
      (continuousOn_normalisedPrimitive continuousOn_const ha hu.continuousOn hn.continuousOn hd hD)
def actualLabelCutoffCost (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (p:ℝ×Phase):Vec :=
  (jointBranchDomain α zX T).indicator
    (fun p=>branchSelectedRate s.E s.B α T zX p.2 Q p.1) p • actualLabelPrimitive s α zX T p
lemma PhaseFlowOn.actualLabelCutoffCost_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ)):Measurable (actualLabelCutoffCost s F.flow zX T Q) :=
  (F.branchSelectedRate_measurable hs zX Q).smul (F.actualLabelPrimitive_measurable hs zX)
lemma PhaseFlowOn.actualLabelCutoffCost_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ)):Integrable (actualLabelCutoffCost s F.flow zX T Q):=by
  classical
  obtain ⟨C,hC,hcb⟩:=dyadicFactor_log_derivative_bound
  let A:=normalisedCutoffPrimitive s F.flow zX (5^4*C)
  have hA:=F.normalisedCutoffPrimitive_continuousOn hs zX (5^4*C)
  apply (F.labelConeKernel_integrable hs zX hA).norm.mono'
    (F.actualLabelCutoffCost_measurable hs zX Q).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have hj:p∈jointBranchDomain F.flow zX T:=hp
    have hr:0<branchTime F.flow zX p.2 T p.1-p.1 :=
      sub_pos.mpr (F.branch_time_mem zX p.2 hp.1 hp.2).1
    have hb:=F.branchSelectedRate_coarse_bound hs zX p.2 hp.1 hp.2 Q hC hcb
    have hv:=cutoff_primitive_norm_bound hr (velocity (zX (branchTime F.flow zX p.2 T p.1)).2)
      (velocity (F.flow p.2 p.1).2) (branchDirection F.flow zX p.2 T p.1) hb
    rw [actualLabelCutoffCost,indicator_of_mem hj,actualLabelPrimitive,indicator_of_mem hp,
      labelConeKernel,indicator_of_mem hp]
    rw [smul_comm (branchSelectedRate s.E s.B F.flow T zX p.2 Q p.1) (s.f (0,p.2))]
    simp only [norm_smul,Real.norm_eq_abs] at hv ⊢
    rw [abs_of_nonneg (sq_nonneg ((branchTime F.flow zX p.2 T p.1-p.1)⁻¹))]
    convert mul_le_mul_of_nonneg_left hv (abs_nonneg (s.f (0,p.2))) using 1
    all_goals (first | rfl | ((try dsimp only [A]); simp only [normalisedCutoffPrimitive,labelKernelState,norm_smul,Real.norm_eq_abs]; ring))
  · have hj:p∉jointBranchDomain F.flow zX T:=hp
    simp only [actualLabelCutoffCost,indicator_of_notMem hj,zero_smul,norm_zero,labelConeKernel,
      indicator_of_notMem hp,le_refl]
def labelReceiverTime (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Phase→ℝ :=
  (labelBranchDomain α zX T).indicator (fun p=>branchTime α zX p.2 T p.1)
lemma PhaseFlowOn.labelReceiverTime_measurable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):Measurable (labelReceiverTime F.flow zX T):=by
  classical
  apply ContinuousOn.measurable_piecewise _ continuousOn_const (F.isOpen_jointBranchDomain zX).measurableSet
  intro p hp
  exact (F.joint_branch_continuousAt zX hp).continuousWithinAt
lemma PhaseFlowOn.labelReceiverTime_mem {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T) (p:ℝ×Phase):labelReceiverTime F.flow zX T p∈Icc 0 T:=by
  classical
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · rw [labelReceiverTime,indicator_of_mem hp]
    have ht:=F.branch_time_mem zX p.2 hp.1 hp.2
    exact ⟨(hp.1.1.1.trans ht.1).le,ht.2.le⟩
  · simp only [labelReceiverTime,indicator_of_notMem hp,mem_Icc,le_refl,hT,and_self]
def labelSelectedCutoff (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)):ℝ×Phase→ℝ :=
  (jointBranchDomain α zX T).indicator
    (fun p=>selectedDyadicCutoff Q (actualCutoffCoordinates α T zX p.2 p.1))
lemma PhaseFlowOn.labelSelectedCutoff_bound {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ)) (p:ℝ×Phase) :
    |labelSelectedCutoff F.flow zX T Q p|≤1:=by
  classical
  by_cases hp:p∈jointBranchDomain F.flow zX T
  · rw [labelSelectedCutoff,indicator_of_mem hp]
    have ht:=F.branch_time_mem zX p.2 hp.1 hp.2
    have hn:=F.branchDirection_norm zX p.2 hp.1 hp.2
    have hm:selectedDyadicCutoff Q
        (actualCutoffCoordinates F.flow T zX p.2 p.1)∈Icc (0:ℝ) 1:=by
      apply selectedDyadicCutoff_mem_unit
      · exact physicalCutoffCoordinates_pos hn (sub_pos.mpr ht.1)
      · exact physicalCutoffCoordinates_le_one hn
          (by linarith [le_max_right (1:ℝ) T,hp.1.1.1])
    exact (abs_of_nonneg hm.1).le.trans hm.2
  · simp only [labelSelectedCutoff,indicator_of_notMem hp,abs_zero,zero_le_one]
def actualLabelRatePrimitive (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T:ℝ) (p:ℝ×Phase):Vec :=
  branchRate α zX p.2 T p.1 • actualLabelPrimitive s α zX T p
def normalisedRatePrimitive (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (p:ConeKernelState):Vec :=
  ((1-dot p.2.1 (velocity p.2.2.2))/(1-dot p.2.1 (velocity (zX p.1.1).2))) •
    normalisedPrimitive (p.1.1-p.1.2) (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1
lemma PhaseFlowOn.normalisedRatePrimitive_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):ContinuousOn (normalisedRatePrimitive F.flow zX) (coneKernelDomain T):=by
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2)
      (coneKernelDomain T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn
        (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd)
  have hu:Continuous (fun p:ConeKernelState=>velocity p.2.2.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd
  have hn:Continuous (fun p:ConeKernelState=>p.2.1):=continuous_snd.fst
  have hD:∀p∈coneKernelDomain T,1-dot p.2.1 (velocity (zX p.1.1).2)≠0:=fun p hp=>
    (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
  have hr:ContinuousOn (fun p:ConeKernelState=>(1-dot p.2.1 (velocity p.2.2.2))/
      (1-dot p.2.1 (velocity (zX p.1.1).2))) (coneKernelDomain T):=by
    simp only [dot_eq_inner]
    exact (continuousOn_const.sub (hn.continuousOn.inner hu.continuousOn)).div
      (continuousOn_const.sub (hn.continuousOn.inner ha))
      (fun p hp=>by simpa only [dot_eq_inner] using hD p hp)
  refine hr.smul (continuousOn_normalisedPrimitive
    (continuous_fst.fst.sub continuous_fst.snd).continuousOn ha hu.continuousOn hn.continuousOn ?_ hD)
  intro p hp
  exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
lemma PhaseFlowOn.actualLabelRatePrimitive_eq {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (s:Solution) (zX : ReceiverCurve T):actualLabelRatePrimitive s F.flow zX T =
      labelConeKernel s F.flow zX T (normalisedRatePrimitive F.flow zX):=by
  classical
  funext p
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have hr:branchTime F.flow zX p.2 T p.1-p.1≠0 :=
      (sub_pos.mpr (F.branch_time_mem zX p.2 hp.1 hp.2).1).ne'
    rw [actualLabelRatePrimitive,actualLabelPrimitive,indicator_of_mem hp,labelConeKernel,indicator_of_mem hp]
    simp only [normalisedRatePrimitive,labelKernelState,normalisedPrimitive_eq _ _ _ hr]
    simp only [branchRate,smul_smul]
    congr 1
    simp only [branchDirection]
    field_simp
  · simp only [actualLabelRatePrimitive,actualLabelPrimitive,labelConeKernel,indicator_of_notMem hp,smul_zero]
lemma PhaseFlowOn.actualLabelRatePrimitive_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):Integrable (actualLabelRatePrimitive s F.flow zX T):=by
  rw [F.actualLabelRatePrimitive_eq s zX]
  exact F.labelConeKernel_integrable hs zX (F.normalisedRatePrimitive_continuousOn zX)
lemma PhaseFlowOn.actualLabelRatePrimitive_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):Measurable (actualLabelRatePrimitive s F.flow zX T):=by
  rw [F.actualLabelRatePrimitive_eq s zX]
  exact F.measurable_labelConeKernel hs zX (F.normalisedRatePrimitive_continuousOn zX)
def labelWeight (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (p:ℝ×Phase):ℝ :=
  ψ (labelReceiverTime α zX T p)*labelSelectedCutoff α zX T Q p
def selectedLabelSignedForce (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (p:ℝ×Phase):Vec :=
  labelWeight α zX T Q ψ p • actualLabelSignedForce s α zX T p
def selectedLabelCosts (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (p:ℝ×Phase):Vec :=
  labelWeight α zX T Q (deriv ψ) p • actualLabelRatePrimitive s α zX T p +
    ψ (labelReceiverTime α zX T p) • actualLabelCutoffCost s α zX T Q p +
      labelWeight α zX T Q ψ p • actualLabelRemainder s α zX T p
lemma PhaseFlowOn.labelWeight_measurable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {ψ : ℝ→ℝ} (hψ : Measurable ψ):Measurable (labelWeight F.flow zX T Q ψ) :=
  (hψ.comp (F.labelReceiverTime_measurable zX)).mul (F.selectedCutoff_measurable zX Q)
lemma PhaseFlowOn.labelWeight_bound {E B:Field} {T C:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {ψ : ℝ→ℝ} (hψ : ∀t∈Icc 0 T,|ψ t|≤ C) (p:ℝ×Phase) :
    |labelWeight F.flow zX T Q ψ p|≤ C:=by
  rw [labelWeight,abs_mul]
  exact (mul_le_mul_of_nonneg_left (F.labelSelectedCutoff_bound zX Q p) (abs_nonneg _)).trans
    (by simpa only [mul_one] using hψ _ (F.labelReceiverTime_mem hT zX p))
lemma PhaseFlowOn.selectedLabelSignedForce_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ} (hψ : Measurable ψ)
    (hψb:∀t∈Icc 0 T,|ψ t|≤1):Integrable (selectedLabelSignedForce s F.flow zX T Q ψ):=by
  apply (F.actualLabelSignedForce_integrable hs zX).bdd_smul 1
    (F.labelWeight_measurable zX Q hψ).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p=>by
    simpa only [Real.norm_eq_abs] using F.labelWeight_bound hT zX Q hψb p)
lemma PhaseFlowOn.selectedLabelCosts_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ} {L:NNReal} (hψ : LipschitzWith L ψ)
    (hψb:∀t∈Icc 0 T,|ψ t|≤1):Integrable (selectedLabelCosts s F.flow zX T Q ψ):=by
  have hd:∀t∈Icc 0 T,|deriv ψ t|≤(L:ℝ):=fun t _=>by
    simpa only [Real.norm_eq_abs] using
      norm_deriv_le_of_lipschitzOn (x₀:=t) (s:=univ) Filter.univ_mem hψ.lipschitzOnWith
  have hi₁:=(F.actualLabelRatePrimitive_integrable hs zX).bdd_smul (L:ℝ)
    (F.labelWeight_measurable zX Q (measurable_deriv ψ)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p=>by
      simpa only [Real.norm_eq_abs] using F.labelWeight_bound hT zX Q hd p))
  have hi₂:=(F.actualLabelCutoffCost_integrable hs zX Q).bdd_smul 1
    (hψ.continuous.measurable.comp (F.labelReceiverTime_measurable zX)).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p=>by
      simpa only [Real.norm_eq_abs,Function.comp_apply] using hψb _ (F.labelReceiverTime_mem hT zX p)))
  have hi₃:=(F.actualLabelRemainder_integrable hs zX).bdd_smul 1
    (F.labelWeight_measurable zX Q hψ.continuous.measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun p=>by
      simpa only [Real.norm_eq_abs] using F.labelWeight_bound hT zX Q hψb p))
  exact (hi₁.add hi₂).add hi₃
lemma initialSignedBoundary_velocity_lintegral_bound {f:Phase→ℝ}
    (hf:Continuous f) (hc:HasCompactSupport f) (hpos:∀ z,0≤ f z):∃ C:ℝ,0≤ C ∧ ∀ (x w:Vec) (t ψ M:ℝ) (χ : Vec→ℝ)
      (P:Vec→L[ℝ]Vec) (n:Vec),0≤ t → (∀ v,χ v∈Icc (0:ℝ) 1) →
      ‖P‖≤ M → ‖n‖=1 →
      (∫⁻ v:Vec,ENNReal.ofReal ‖initialSignedBoundaryDensity f x w t ψ (χ v) P n v‖)
        ≤ ENNReal.ofReal (C*t*|ψ| *M):=by
  obtain ⟨C,hC,hbound⟩:=datum_reciprocal_cone_bound hf hc
  refine ⟨4*C,by positivity,?_⟩
  intro x w t ψ M χ P n ht hχ hP hn
  have hM:0≤ M:=(norm_nonneg P).trans hP
  obtain ⟨hgi,hgb⟩:=hbound (x-t • n) n hn
  have hgn (v:Vec):0≤ f (x-t • n,v)/(1-dot n (velocity v)) :=
    div_nonneg (hpos _) (cone_denom_pos v n hn).le
  calc
    _ ≤ ∫⁻ v:Vec,ENNReal.ofReal
        ((4*t*|ψ| *M)*(f (x-t • n,v)/(1-dot n (velocity v)))):=by
      apply lintegral_mono
      intro v
      exact ENNReal.ofReal_le_ofReal (initialSignedBoundaryDensity_norm f hpos x w ht (hχ v) ψ P hP n v hn)
    _ = ENNReal.ofReal (∫ v:Vec,
        (4*t*|ψ| *M)*(f (x-t • n,v)/(1-dot n (velocity v)))) :=
      (ofReal_integral_eq_lintegral_ofReal (hgi.const_mul _)
        (ae_of_all _ (fun v=>mul_nonneg (by positivity) (hgn v)))).symm
    _ ≤ ENNReal.ofReal ((4*C)*t*|ψ| *M):=by
      apply ENNReal.ofReal_le_ofReal
      rw [integral_const_mul]
      nlinarith [mul_le_mul_of_nonneg_left hgb (show 0≤4*t*|ψ| *M by positivity)]
lemma initialSignedBoundary_lintegral_bound {f:Phase→ℝ}
    (hf:Continuous f) (hc:HasCompactSupport f) (hpos:∀ z,0≤ f z):∃ C:ℝ,0≤ C ∧ ∀ (T M:ℝ) (J:Set ℝ) (X V:ℝ→Vec)
      (ψ : ℝ→ℝ) (χ : ℝ→Sphere→Vec→ℝ) (P:ℝ→Vec→L[ℝ]Vec),
      0≤ T → 0≤ M → MeasurableSet J → J⊆Icc 0 T → IntegrableOn ψ J →
      (∀ t∈J,∀ n v,χ t n v∈Icc (0:ℝ) 1) → (∀ t∈J,‖P t‖≤ M) →
      (∫⁻ t in J,∫⁻ n:Sphere,∫⁻ v:Vec,
        ENNReal.ofReal ‖initialSignedBoundaryDensity f (X t) (V t) t (ψ t)
          (χ t n v) (P t) n.1 v‖ ∂volume ∂sphereMeasure)
        ≤ ENNReal.ofReal (C*T*M*(∫ t in J,|ψ t|)):=by
  obtain ⟨C,hC,hb⟩:=initialSignedBoundary_velocity_lintegral_bound hf hc hpos
  refine ⟨C*(4*Real.pi),by positivity,?_⟩
  intro T M J X V ψ χ P hT hM hJ hJT hψ hχ hP
  calc
    _ ≤ ∫⁻ t in J,∫⁻ _n:Sphere,ENNReal.ofReal (C*t*|ψ t| *M) ∂sphereMeasure:=by
      apply setLIntegral_mono' hJ
      intro t ht
      apply lintegral_mono
      intro n
      exact hb (X t) (V t) t (ψ t) M (χ t n) (P t) n.1 (hJT ht).1 (hχ t ht n) (hP t ht) (sphere_norm n)
    _ = ∫⁻ t in J,ENNReal.ofReal (C*t*|ψ t| *M*(4*Real.pi)):=by
      apply setLIntegral_congr_fun hJ
      intro t ht
      have ht0:=(hJT ht).1
      dsimp only
      rw [lintegral_const,← ofReal_measureReal,sphere_area,← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∫⁻ t in J,ENNReal.ofReal ((C*(4*Real.pi)*T*M)*|ψ t|):=by
      apply setLIntegral_mono' hJ
      intro t ht
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_le_mul_of_nonneg_right (hJT ht).2
        (show 0≤ C*|ψ t| *M*(4*Real.pi) by positivity)]
    _ = ENNReal.ofReal ((C*(4*Real.pi))*T*M*(∫ t in J,|ψ t|)):=by
      rw [← ofReal_integral_eq_lintegral_ofReal (hψ.abs.const_mul _)
        (ae_of_all _ (fun t=>by positivity)),integral_const_mul]
lemma PhaseFlowOn.arrivalConeKernel_polar_norm {s:Solution} {T σ : ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T))
    (hσ : σ∈Ioo 0 T):(∫⁻z:Phase,ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖)=
      ∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),
        ENNReal.ofReal (1-dot n.1 (velocity (zX (σ+r)).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX (σ+r)).1-r • n.1,v)) •
          A ((σ+r,σ),(n.1,((zX (σ+r)).1-r • n.1,v)))‖ ∂volume ∂volume ∂sphereMeasure:=by
  classical
  let g:Vec→ENNReal:=fun y=>∫⁻v:Vec,ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,(y,v))‖
  have hm:Measurable (fun z:Phase=>ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖) :=
    (((F.measurable_arrivalConeKernel hs zX hA).comp (measurable_const.prodMk measurable_id)).norm).ennreal_ofReal
  have hg:Measurable g:=hm.lintegral_prod_right'
  calc
    _ = ∫⁻y:Vec,g y:=lintegral_prod _ hm.aemeasurable
    _ = ∫⁻y in ball (zX T).1 (T-σ),g y:=by
      rw [←lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y∈ball (zX T).1 (T-σ)
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro v
        have hp:(σ,(y,v))∉arrivalPhaseDomain F.flow zX T:=by
          intro hp
          apply hy
          rw [mem_ball,dist_eq_norm,norm_sub_rev]
          linarith [hp.2.1]
        simp only [arrivalConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero,Pi.zero_apply]
    _ = _:=by
      rw [zX.receiver_polar_lintegral (Ioo_subset_Icc_self hσ) hg]
      apply lintegral_congr
      intro n
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      have hd:0≤1-dot n.1 (velocity (zX (σ+r)).2):=(cone_denom_pos _ _ (sphere_norm n)).le
      have he:r^2*(1-dot n.1 (velocity (zX (σ+r)).2))*r⁻¹^2=
          1-dot n.1 (velocity (zX (σ+r)).2):=by
        field_simp [hr.1.ne']
      dsimp only [g]
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro v
      have hp:(σ,((zX (σ+r)).1-r • n.1,v))∈arrivalPhaseDomain F.flow zX T :=
        F.arrival_polar_mem zX hσ hr n
      rw [arrivalConeKernel,indicator_of_mem hp,F.arrival_polar_radius zX hσ hr n]
      simp only [arrivalKernelState,F.arrival_polar_time zX hσ hr n,F.arrival_polar_direction zX hσ hr n,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (r⁻¹))]
      rw [ENNReal.ofReal_mul (sq_nonneg (r⁻¹)),←mul_assoc,
        ←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg r) hd),he]
lemma PhaseFlowOn.lintegral_norm_labelConeKernel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻σ in Ioo (0:ℝ) T,∫⁻z:Phase,ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖:=by
  classical
  have hm:=(F.measurable_arrivalConeKernel hs zX hA).norm.ennreal_ofReal
  rw [F.labelConeKernel_eq_pullback hs zX]
  have he:(fun p:ℝ×Phase=>ENNReal.ofReal ‖phaseTimePullback F.flow T (arrivalConeKernel s F.flow zX T A) p‖)=
      phaseTimePullback F.flow T (fun p=>ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A p‖):=by
    funext p
    by_cases hp:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase)
    · simp only [phaseTimePullback,indicator_of_mem hp]
    · simp only [phaseTimePullback,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero]
  rw [he,F.lintegral_phaseTimePullback hm]
  change (∫⁻ p,ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A p‖
    ∂((volume:Measure ℝ).prod (volume:Measure Phase)).restrict (Ioo 0 T ×ˢ univ)) = _
  rw [←Measure.restrict_prod_eq_prod_univ]
  exact lintegral_prod _ hm.aemeasurable
lemma PhaseFlowOn.labelConeKernel_polar_norm {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻σ in Ioo (0:ℝ) T,∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),
        ENNReal.ofReal (1-dot n.1 (velocity (zX (σ+r)).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX (σ+r)).1-r • n.1,v)) •
          A ((σ+r,σ),(n.1,((zX (σ+r)).1-r • n.1,v)))‖ ∂volume ∂volume ∂sphereMeasure:=by
  rw [F.lintegral_norm_labelConeKernel hs zX hA]
  exact setLIntegral_congr_fun measurableSet_Ioo (fun σ hσ=>F.arrivalConeKernel_polar_norm hs zX hA hσ)
lemma PhaseFlowOn.labelConeKernel_triangle_norm {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖ ∂volume ∂sphereMeasure:=by
  let X:=prefixCurve T zX
  have hc:Continuous (prefixClamp T):=continuous_const.max (continuous_const.min continuous_id)
  have hX:Continuous X:=(zX.cont).comp_continuous hc (prefixClamp_mem hT)
  let S:(ℝ×ℝ×Sphere)×Vec → ConeKernelState:=fun p=>
    ((prefixClamp T p.1.1,prefixClamp T p.1.2.1),
      (p.1.2.2.1,((X p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))
  have hS:Continuous S:=by dsimp [S]; fun_prop
  have hSA:Continuous (fun p=>A (S p)):=hA.comp_continuous hS (fun p=>
    ⟨⟨prefixClamp_mem hT _,prefixClamp_mem hT _⟩,⟨p.1.2.2.2,mem_univ _⟩⟩)
  have hSf:Continuous (fun p=>s.f ((S p).1.2,(S p).2.2)) :=
    hs.f_smooth.continuousOn.comp_continuous (hS.fst.snd.prodMk hS.snd.snd)
      (fun p=>⟨prefixClamp_mem hT _,mem_univ _⟩)
  let f:ℝ×ℝ×Sphere → ENNReal:=fun p=>
    ENNReal.ofReal (1-dot p.2.2.1 (velocity (X p.1).2))*
      ∫⁻v:Vec,ENNReal.ofReal ‖s.f ((S (p,v)).1.2,(S (p,v)).2.2) • A (S (p,v))‖
  have hD:Continuous (fun p:ℝ×ℝ×Sphere=>1-dot p.2.2.1 (velocity (X p.1).2)):=by
    simp only [dot_eq_inner]
    exact continuous_const.sub ((continuous_subtype_val.comp continuous_snd.snd).inner
      ((contDiff_velocity (k:=1)).continuous.comp (hX.comp continuous_fst).snd))
  have hf:Measurable f:=hD.measurable.ennreal_ofReal.mul
    ((hSf.smul hSA).norm.measurable.ennreal_ofReal.lintegral_prod_right')
  have he:∀t∈Icc 0 T,∀σ∈Icc 0 T,∀n:Sphere,
      f (t,σ,n)=ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖:=by
    intro t ht σ hσ n
    simp only [f,S,X,prefixCurve,prefixClamp_eq ht,prefixClamp_eq hσ]
  rw [F.labelConeKernel_polar_norm hs zX hA]
  calc
    _ = ∫⁻σ in Ioo (0:ℝ) T,∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),f (σ+r,σ,n) ∂volume ∂sphereMeasure:=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro σ hσ
      apply lintegral_congr
      intro n
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      rw [he _ ⟨by linarith [hσ.1,hr.1],by linarith [hr.2]⟩ _ (Ioo_subset_Icc_self hσ)]
      simp only [add_sub_cancel_left]
    _ = ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,f (t,σ,n) ∂sphereMeasure :=
      lintegral_retarded_triangle_parameter sphereMeasure T hf
    _ = _:=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro σ hσ
      exact lintegral_congr (fun n=>he _ (Ioo_subset_Icc_self ht) _ ⟨hσ.1.le,hσ.2.le.trans ht.2.le⟩ n)
lemma PhaseFlowOn.measurable_arrivalConeKernel_borel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:Measurable A):Measurable (arrivalConeKernel s F.flow zX T A):=by
  classical
  let D:=arrivalPhaseDomain F.flow zX T
  have hD:MeasurableSet D:=(F.isOpen_arrivalPhaseDomain zX).measurableSet
  have hr:ContinuousOn (fun p:ℝ×Phase=>(arrivalRadius F.flow zX T (p.1,p.2.1))⁻¹^2) D:=by
    apply ContinuousOn.pow
    apply ContinuousOn.inv₀
    · intro p hp
      exact ((F.arrivalRadius_continuousAt zX hp).comp (f:=fun p:ℝ×Phase=>(p.1,p.2.1))
        (continuousAt_fst.prodMk continuousAt_snd.fst)).continuousWithinAt
    · intro p hp
      exact (sub_pos.mpr (F.arrival_time_spec zX hp).1.1).ne'
  have hf:ContinuousOn s.f D :=
    hs.f_smooth.continuousOn.mono (fun _ hp=>⟨Ioo_subset_Icc_self hp.1,mem_univ _⟩)
  have hR:Measurable (D.indicator (fun p:ℝ×Phase=>(arrivalRadius F.flow zX T (p.1,p.2.1))⁻¹^2)) :=
    hr.measurable_piecewise continuousOn_const hD
  have hF:Measurable (D.indicator s.f):=hf.measurable_piecewise continuousOn_const hD
  have hS:Measurable (D.indicator (arrivalKernelState F.flow zX T)) :=
    (F.arrivalKernelState_continuousOn zX).measurable_piecewise continuousOn_const hD
  convert hR.smul (hF.smul (hA.comp hS)) using 1
  funext p
  change D.indicator (fun p=>(arrivalRadius F.flow zX T (p.1,p.2.1))⁻¹^2 •
      (s.f p • A (arrivalKernelState F.flow zX T p))) p=
    (D.indicator (fun p:ℝ×Phase=>(arrivalRadius F.flow zX T (p.1,p.2.1))⁻¹^2) p) •
      ((D.indicator s.f p) • A (D.indicator (arrivalKernelState F.flow zX T) p))
  by_cases hp:p∈D
  · simp only [indicator_of_mem hp]
  · simp only [indicator_of_notMem hp,zero_smul]
lemma PhaseFlowOn.arrivalConeKernel_polar_norm_borel {s:Solution} {T σ : ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:Measurable A)
    (hσ : σ∈Ioo 0 T):(∫⁻z:Phase,ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖)=
      ∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),
        ENNReal.ofReal (1-dot n.1 (velocity (zX (σ+r)).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX (σ+r)).1-r • n.1,v)) •
          A ((σ+r,σ),(n.1,((zX (σ+r)).1-r • n.1,v)))‖ ∂volume ∂volume ∂sphereMeasure:=by
  classical
  let g:Vec→ENNReal:=fun y=>∫⁻v:Vec,ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,(y,v))‖
  have hm:Measurable (fun z:Phase=>ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖) :=
    (((F.measurable_arrivalConeKernel_borel hs zX hA).comp (measurable_const.prodMk measurable_id)).norm).ennreal_ofReal
  have hg:Measurable g:=hm.lintegral_prod_right'
  calc
    _ = ∫⁻y:Vec,g y:=lintegral_prod _ hm.aemeasurable
    _ = ∫⁻y in ball (zX T).1 (T-σ),g y:=by
      rw [←lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y∈ball (zX T).1 (T-σ)
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro v
        have hp:(σ,(y,v))∉arrivalPhaseDomain F.flow zX T:=by
          intro hp
          apply hy
          rw [mem_ball,dist_eq_norm,norm_sub_rev]
          linarith [hp.2.1]
        simp only [arrivalConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero,Pi.zero_apply]
    _ = _:=by
      rw [zX.receiver_polar_lintegral (Ioo_subset_Icc_self hσ) hg]
      apply lintegral_congr
      intro n
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      have hd:0≤1-dot n.1 (velocity (zX (σ+r)).2):=(cone_denom_pos _ _ (sphere_norm n)).le
      have he:r^2*(1-dot n.1 (velocity (zX (σ+r)).2))*r⁻¹^2=
          1-dot n.1 (velocity (zX (σ+r)).2):=by
        field_simp [hr.1.ne']
      dsimp only [g]
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro v
      have hp:(σ,((zX (σ+r)).1-r • n.1,v))∈arrivalPhaseDomain F.flow zX T :=
        F.arrival_polar_mem zX hσ hr n
      rw [arrivalConeKernel,indicator_of_mem hp,F.arrival_polar_radius zX hσ hr n]
      simp only [arrivalKernelState,F.arrival_polar_time zX hσ hr n,F.arrival_polar_direction zX hσ hr n,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (r⁻¹))]
      rw [ENNReal.ofReal_mul (sq_nonneg (r⁻¹)),←mul_assoc,
        ←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg r) hd),he]
lemma PhaseFlowOn.lintegral_norm_labelConeKernel_borel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:Measurable A):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻σ in Ioo (0:ℝ) T,∫⁻z:Phase,ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖:=by
  classical
  have hm:=(F.measurable_arrivalConeKernel_borel hs zX hA).norm.ennreal_ofReal
  rw [F.labelConeKernel_eq_pullback hs zX]
  have he:(fun p:ℝ×Phase=>ENNReal.ofReal ‖phaseTimePullback F.flow T (arrivalConeKernel s F.flow zX T A) p‖)=
      phaseTimePullback F.flow T (fun p=>ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A p‖):=by
    funext p
    by_cases hp:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase)
    · simp only [phaseTimePullback,indicator_of_mem hp]
    · simp only [phaseTimePullback,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero]
  rw [he,F.lintegral_phaseTimePullback hm]
  change (∫⁻ p,ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A p‖
    ∂((volume:Measure ℝ).prod (volume:Measure Phase)).restrict (Ioo 0 T ×ˢ univ)) = _
  rw [←Measure.restrict_prod_eq_prod_univ]
  exact lintegral_prod _ hm.aemeasurable
lemma PhaseFlowOn.labelConeKernel_polar_norm_borel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:Measurable A):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻σ in Ioo (0:ℝ) T,∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),
        ENNReal.ofReal (1-dot n.1 (velocity (zX (σ+r)).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX (σ+r)).1-r • n.1,v)) •
          A ((σ+r,σ),(n.1,((zX (σ+r)).1-r • n.1,v)))‖ ∂volume ∂volume ∂sphereMeasure:=by
  rw [F.lintegral_norm_labelConeKernel_borel hs zX hA]
  exact setLIntegral_congr_fun measurableSet_Ioo (fun σ hσ=>F.arrivalConeKernel_polar_norm_borel hs zX hA hσ)
lemma PhaseFlowOn.labelConeKernel_triangle_norm_borel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:Measurable A):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖ ∂volume ∂sphereMeasure:=by
  let X:=prefixCurve T zX
  have hc:Continuous (prefixClamp T):=continuous_const.max (continuous_const.min continuous_id)
  have hX:Continuous X:=(zX.cont).comp_continuous hc (prefixClamp_mem hT)
  let S:(ℝ×ℝ×Sphere)×Vec → ConeKernelState:=fun p=>
    ((prefixClamp T p.1.1,prefixClamp T p.1.2.1),
      (p.1.2.2.1,((X p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))
  have hS:Continuous S:=by dsimp [S]; fun_prop
  have hSA:Measurable (fun p=>A (S p)):=hA.comp hS.measurable
  have hSf:Continuous (fun p=>s.f ((S p).1.2,(S p).2.2)) :=
    hs.f_smooth.continuousOn.comp_continuous (hS.fst.snd.prodMk hS.snd.snd)
      (fun p=>⟨prefixClamp_mem hT _,mem_univ _⟩)
  let f:ℝ×ℝ×Sphere → ENNReal:=fun p=>
    ENNReal.ofReal (1-dot p.2.2.1 (velocity (X p.1).2))*
      ∫⁻v:Vec,ENNReal.ofReal ‖s.f ((S (p,v)).1.2,(S (p,v)).2.2) • A (S (p,v))‖
  have hD:Continuous (fun p:ℝ×ℝ×Sphere=>1-dot p.2.2.1 (velocity (X p.1).2)):=by
    simp only [dot_eq_inner]
    exact continuous_const.sub ((continuous_subtype_val.comp continuous_snd.snd).inner
      ((contDiff_velocity (k:=1)).continuous.comp (hX.comp continuous_fst).snd))
  have hf:Measurable f:=hD.measurable.ennreal_ofReal.mul
    ((hSf.measurable.smul hSA).norm.ennreal_ofReal.lintegral_prod_right')
  have he:∀t∈Icc 0 T,∀σ∈Icc 0 T,∀n:Sphere,
      f (t,σ,n)=ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖:=by
    intro t ht σ hσ n
    simp only [f,S,X,prefixCurve,prefixClamp_eq ht,prefixClamp_eq hσ]
  rw [F.labelConeKernel_polar_norm_borel hs zX hA]
  calc
    _ = ∫⁻σ in Ioo (0:ℝ) T,∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),f (σ+r,σ,n) ∂volume ∂sphereMeasure:=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro σ hσ
      apply lintegral_congr
      intro n
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      dsimp only
      rw [he _ ⟨by linarith [hσ.1,hr.1],by linarith [hr.2]⟩ _ (Ioo_subset_Icc_self hσ)]
      simp only [add_sub_cancel_left]
    _ = ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,f (t,σ,n) ∂sphereMeasure :=
      lintegral_retarded_triangle_parameter sphereMeasure T hf
    _ = _:=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro σ hσ
      exact lintegral_congr (fun n=>he _ (Ioo_subset_Icc_self ht) _ ⟨hσ.1.le,hσ.2.le.trans ht.2.le⟩ n)
def coneKernelInterior (T:ℝ):Set ConeKernelState :=
  coneKernelDomain T ∩ {p | p.1.2<p.1.1}
lemma measurableSet_coneKernelInterior (T:ℝ):MeasurableSet (coneKernelInterior T) :=
  (((measurableSet_Icc.prod measurableSet_Icc).prod
    (isClosed_sphere.measurableSet.prod MeasurableSet.univ))).inter
      (isOpen_lt continuous_fst.snd continuous_fst.fst).measurableSet
lemma PhaseFlowOn.labelKernelState_mem_interior {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) {p:ℝ×Phase}
    (hp:p∈labelBranchDomain F.flow zX T):labelKernelState F.flow zX T p∈coneKernelInterior T:=by
  have ha:=(labelBranchDomain_iff _ _ _ _).mp hp
  rw [F.labelKernelState_eq_arrival zX hp]
  exact ⟨F.arrivalKernelState_mem zX ha,(F.arrival_time_spec zX ha).1.1⟩
lemma PhaseFlowOn.labelConeKernel_interior_indicator {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (A:ConeKernelState→Vec):labelConeKernel s F.flow zX T ((coneKernelInterior T).indicator A)=
      labelConeKernel s F.flow zX T A:=by
  classical
  funext p
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · simp only [labelConeKernel,indicator_of_mem hp,
      indicator_of_mem (F.labelKernelState_mem_interior zX hp)]
  · simp only [labelConeKernel,indicator_of_notMem hp]
def coneCutoffState (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (p:ConeKernelState):CutoffState :=
  (p.1.1-p.1.2,p.2.1,p.2.2.2,(zX p.1.1).2)
def coneCutoffRate (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (p:ConeKernelState):CutoffState :=
  let a:=velocity (zX p.1.1).2
  let u:=velocity p.2.2.2
  let n:=p.2.1
  let ρ:=(1-dot n u)/(1-dot n a)
  (ρ-1,(p.1.1-p.1.2)⁻¹ • coneMotion a u n,
    (lorentzField s.E s.B (p.1.2,p.2.2)).2,
    ρ • (zX.force p.1.1))
lemma PhaseFlowOn.coneCutoffState_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):ContinuousOn (coneCutoffState F.flow zX) (coneKernelInterior T):=by
  exact (continuous_fst.fst.sub continuous_fst.snd).continuousOn.prodMk
    (continuous_snd.fst.continuousOn.prodMk (continuous_snd.snd.snd.continuousOn.prodMk
      (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1.1)).snd)))
lemma PhaseFlowOn.coneCutoffRate_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):ContinuousOn (coneCutoffRate s F.flow zX) (coneKernelInterior T):=by
  let S:=coneKernelInterior T
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2) S :=
    (contDiff_velocity (k:=1)).continuous.comp_continuousOn
      (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1.1)).snd)
  have hu:ContinuousOn (fun p:ConeKernelState=>velocity p.2.2.2) S :=
    ((contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd).continuousOn
  have hn:ContinuousOn (fun p:ConeKernelState=>p.2.1) S:=continuous_snd.fst.continuousOn
  have hD:∀p∈S,1-dot p.2.1 (velocity (zX p.1.1).2)≠0:=fun p hp=>
    (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.1.2.1)).ne'
  have hρ : ContinuousOn (fun p:ConeKernelState=>
      (1-dot p.2.1 (velocity p.2.2.2))/(1-dot p.2.1 (velocity (zX p.1.1).2))) S:=by
    simp only [dot_eq_inner] at hD ⊢
    exact (continuousOn_const.sub (hn.inner hu)).div (continuousOn_const.sub (hn.inner ha)) hD
  have hN:=(hρ.smul (ha.sub hn)).add hn |>.sub hu
  have hr:=(continuous_fst.fst.sub continuous_fst.snd).continuousOn.inv₀
    (show ∀p∈S,p.1.1-p.1.2≠0 from fun _ hp=>(sub_pos.mpr hp.2).ne')
  have hKY:ContinuousOn (fun p:ConeKernelState=>(lorentzField s.E s.B (p.1.2,p.2.2)).2) S :=
    hs.continuousOn_momentumForce.comp (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn
      (fun _ hp=>⟨hp.1.1.2,mem_univ _⟩)
  have hKX:ContinuousOn (fun p:ConeKernelState=>(zX.force p.1.1)) S :=
    (zX.force_cont).comp continuous_fst.fst.continuousOn
      (fun _ hp=>hp.1.1.1)
  exact (hρ.sub continuousOn_const).prodMk ((hr.smul hN).prodMk (hKY.prodMk (hρ.smul hKX)))
lemma PhaseFlowOn.initial_label_lintegral {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T)
    {g:Phase→ENNReal} (hg:Measurable g):(∫⁻ z in initialConeLabels T (zX T).1,g z) =
      ∫⁻ t in Ioo (0:ℝ) T,∫⁻ n:Sphere,∫⁻ v:Vec,
        ENNReal.ofReal (t^2*(1-dot n.1 (velocity (zX t).2))) *
          g ((zX t).1-t • n.1,v) ∂volume ∂sphereMeasure:=by
  classical
  let A:=initialConeLabels T (zX T).1
  have hA:MeasurableSet A :=
    (isOpen_lt ((continuous_const.sub continuous_fst).norm) continuous_const).measurableSet
  have hX:Continuous (prefixCurve T zX):=by
    exact (zX.cont).comp_continuous
      (continuous_const.max (continuous_const.min continuous_id)) (prefixClamp_mem hT)
  let k:Sphere→ℝ→ENNReal:=fun n t=>
    ENNReal.ofReal (t^2*(1-dot n.1 (velocity (prefixCurve T zX t).2))) *
      ∫⁻ v:Vec,g ((prefixCurve T zX t).1-t • n.1,v)
  have hk:Measurable (Function.uncurry k):=by
    have hn:Measurable (fun p:Sphere×ℝ=>(p.1:Vec)) :=
      measurable_subtype_coe.comp measurable_fst
    have hx:=hX.measurable.comp (measurable_snd:Measurable (Prod.snd:Sphere×ℝ→ℝ))
    have hv:=(contDiff_velocity (k:=1)).continuous.measurable.comp hx.snd
    have hr:Measurable (fun p:Sphere×ℝ =>
        p.2^2*(1-dot (p.1:Vec) (velocity (prefixCurve T zX p.2).2))):=by
      simp only [dot_eq_inner]
      exact (measurable_snd.pow_const 2).mul
        ((measurable_const (a:=(1:ℝ))).sub (hn.inner hv))
    have hg' : Measurable (fun p:(Sphere×ℝ)×Vec =>
        g ((prefixCurve T zX p.1.2).1-p.1.2 • (p.1.1:Vec),p.2)):=by
      exact hg.comp (((hx.fst.sub (measurable_snd.smul hn)).comp measurable_fst).prodMk measurable_snd)
    exact hr.ennreal_ofReal.mul hg'.lintegral_prod_right'
  calc
    _ = ∫⁻ y:Vec,∫⁻ v:Vec,A.indicator g (y,v):=by
      rw [← lintegral_indicator hA]
      exact lintegral_prod _ (hg.indicator hA).aemeasurable
    _ = ∫⁻ y in ball (zX T).1 T,∫⁻ v:Vec,g (y,v):=by
      rw [← lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y∈ball (zX T).1 T
      · rw [indicator_of_mem hy]
        apply lintegral_congr
        intro v
        apply indicator_of_mem
        simpa only [A,initialConeLabels,mem_ofPred_eq,mem_ball,dist_eq_norm,norm_sub_rev] using hy
      · rw [indicator_of_notMem hy]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro v
        apply indicator_of_notMem
        intro hz
        apply hy
        simpa only [A,initialConeLabels,mem_ofPred_eq,mem_ball,dist_eq_norm,norm_sub_rev] using hz
    _ = ∫⁻ n:Sphere,∫⁻ t in Ioo (0:ℝ) T,k n t ∂volume ∂sphereMeasure:=by
      have hh:=zX.receiver_polar_lintegral (s:=0) ⟨le_rfl,hT⟩ (hg.lintegral_prod_right' (ν:=volume))
      simp only [sub_zero,zero_add] at hh
      rw [hh]
      apply lintegral_congr
      intro n
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      simp only [k,prefixCurve,prefixClamp_eq (Ioo_subset_Icc_self ht)]
    _ = ∫⁻ t in Ioo (0:ℝ) T,∫⁻ n:Sphere,k n t ∂sphereMeasure :=
      lintegral_lintegral_swap hk.aemeasurable
    _ = _:=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply lintegral_congr
      intro n
      simp only [k,prefixCurve,prefixClamp_eq (Ioo_subset_Icc_self ht)]
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
def initialPuncturedCone (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):Set Phase :=
  initialConeLabels T (zX T).1 ∩ {z:Phase | z.1≠(zX 0).1}
lemma isOpen_initialPuncturedCone (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):IsOpen (initialPuncturedCone α zX T) :=
  (isOpen_lt ((continuous_const.sub continuous_fst).norm) continuous_const).inter
    (isClosed_eq continuous_fst continuous_const).isOpen_compl
lemma initialPuncturedCone_sub (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):initialPuncturedCone α zX T ⊆ initialClosedCone α zX T ∩ {z:Phase | z.1≠(zX 0).1} :=
  by
    intro z hz
    refine ⟨?_,hz.2⟩
    change ‖(zX T).1-z.1‖≤ T
    exact le_of_lt hz.1
lemma PhaseFlowOn.initial_spherical_label_mem {E B:Field} {T t:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (ht:t∈Ioo 0 T) (n:Sphere) (v:Vec):((zX t).1-t • n.1,v)∈initialPuncturedCone F.flow zX T:=by
  have hT:0≤ T:=ht.1.le.trans ht.2.le
  have hn : ‖t • n.1‖=t:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,sphere_norm n,mul_one]
  have hm:t • n.1 ∈ receiverRadialDomain 0 T:=by
    change 0<‖t • n.1‖ ∧ 0+‖t • n.1‖<T
    simpa only [hn,zero_add,mem_Ioo] using ht
  have hi:=mem_image_of_mem (receiverRadial zX 0) hm
  rw [zX.receiver_image ⟨le_rfl,hT⟩] at hi
  simp only [receiverRadial,hn,zero_add,sub_zero,F.initial,Set.mem_sdiff,mem_singleton_iff] at hi
  refine ⟨?_,hi.2⟩
  simpa only [initialConeLabels,mem_ofPred_eq,mem_ball,dist_eq_norm,norm_sub_rev] using hi.1
def initialConeState (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ) (z:Phase):CutoffState :=
  let t:=branchTime α zX z T 0
  (t,branchDirection α zX z T 0,z.2,(zX t).2)
lemma PhaseFlowOn.initial_state_regular {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T):ContinuousOn (initialConeState F.flow zX T) (initialPuncturedCone F.flow zX T) ∧
    ∀ z∈initialPuncturedCone F.flow zX T,
      0<(initialConeState F.flow zX T z).1 ∧
      (initialConeState F.flow zX T z).1≤ T ∧
      ‖(initialConeState F.flow zX T z).2.1‖=1:=by
  let A:=initialPuncturedCone F.flow zX T
  let τ:=fun z=>branchTime F.flow zX z T 0
  have hm:∀ z∈A,0∈closedBranchDomain F.flow zX z T:=fun z hz=>
    F.initial_closed_branch_mem hT zX z ((initialPuncturedCone_sub F.flow zX T hz).1)
  have htm:MapsTo τ A (Icc 0 T):=fun z hz=>(F.branch_spec_closed zX z (hm z hz)).1
  have hne:∀ z∈A,(zX 0).1≠(F.flow z 0).1:=by
    intro z hz
    simpa only [F.initial] using Ne.symm hz.2
  have hpos:∀ z∈A,0<τ z:=by
    intro z hz
    simpa only [sub_zero] using F.branch_radius_pos_closed zX z (hm z hz) (hne z hz)
  have ht:ContinuousOn τ A:=by
    obtain ⟨C,hC⟩:=F.initial_branch_lipschitz hT zX
    exact hC.continuousOn.mono (fun z hz=>(initialPuncturedCone_sub F.flow zX T hz).1)
  have hX:=(zX.cont).comp ht htm
  have hn:ContinuousOn (fun z=>branchDirection F.flow zX z T 0) A:=by
    convert (ht.inv₀ (fun z hz=>(hpos z hz).ne')).smul
      (hX.fst.sub continuous_fst.continuousOn) using 1
    funext z
    simp only [branchDirection,sub_zero,F.initial,τ,Function.comp_apply]
    rfl
  refine ⟨ht.prodMk (hn.prodMk (continuous_snd.continuousOn.prodMk hX.snd)),?_⟩
  intro z hz
  exact ⟨hpos z hz,(htm hz).2,F.branchDirection_norm_closed zX z (hm z hz) (hne z hz)⟩
lemma PhaseFlowOn.initial_selected_cutoff {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ)):ContinuousOn (fun z=>stateCutoff T Q (initialConeState F.flow zX T z))
      (initialPuncturedCone F.flow zX T) ∧
    ∀ z∈initialPuncturedCone F.flow zX T,
      stateCutoff T Q (initialConeState F.flow zX T z)∈Icc (0:ℝ) 1:=by
  obtain ⟨hc,hb⟩:=F.initial_state_regular hT zX
  constructor
  · intro z hz
    exact ((contDiffAt_stateCutoff T Q (hb z hz).1 (hb z hz).2.2).continuousAt).comp_continuousWithinAt (hc z hz)
  · intro z hz
    apply selectedDyadicCutoff_mem_unit
    · exact physicalCutoffCoordinates_pos (hb z hz).2.2 (hb z hz).1
    · exact physicalCutoffCoordinates_le_one (hb z hz).2.2 ((hb z hz).2.1.trans (le_max_right _ _))
def selectedInitialKernel (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (f:Phase→ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (W:ℝ→Vec→L[ℝ]Vec):Phase→Vec :=
  (initialPuncturedCone α zX T).indicator (fun z=>
    let t:=branchTime α zX z T 0
    (f z*ψ t*stateCutoff T Q (initialConeState α zX T z)) •
      W t (retardedPrimitive t (velocity (zX t).2) (velocity z.2)
        (branchDirection α zX z T 0)))
lemma PhaseFlowOn.selected_initial_kernel_measurable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T) {f:Phase→ℝ}
    (hf:Continuous f) (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ}
    (hψ : ContinuousOn ψ (Icc 0 T)) {W:ℝ→Vec→L[ℝ]Vec}
    (hW:ContinuousOn W (Icc 0 T)):Measurable (selectedInitialKernel F.flow zX T f Q ψ W):=by
  classical
  let A:=initialPuncturedCone F.flow zX T
  let τ:=fun z=>branchTime F.flow zX z T 0
  have htm:MapsTo τ A (Icc 0 T):=fun z hz=>
    (F.branch_spec_closed zX z (F.initial_closed_branch_mem hT zX z
      ((initialPuncturedCone_sub F.flow zX T hz).1))).1
  have ht:ContinuousOn τ A:=(F.initial_state_regular hT zX).1.fst
  have hχ:=(F.initial_selected_cutoff hT zX Q).1
  have hp:=(F.initial_primitive_continuousOn hT zX).mono (initialPuncturedCone_sub F.flow zX T)
  have hc:=((hf.continuousOn.mul (hψ.comp ht htm)).mul hχ).smul
    ((hW.comp ht htm).clm_apply hp)
  have h:=hc.measurable_piecewise (continuousOn_const (c:=(0:Vec)))
    (isOpen_initialPuncturedCone F.flow zX T).measurableSet
  convert h using 1
  funext z
  rfl
lemma PhaseFlowOn.selected_initial_kernel_pullback {E B:Field} {T t:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (ht:t∈Ioo 0 T)
    (f:Phase→ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (W:ℝ→Vec→L[ℝ]Vec)
    (n:Sphere) (v:Vec):(t^2*(1-dot n.1 (velocity (zX t).2))) •
      selectedInitialKernel F.flow zX T f Q ψ W ((zX t).1-t • n.1,v) =
    initialSignedBoundaryDensity f (zX t).1 (zX t).2 t (ψ t)
      (stateCutoff T Q (t,n.1,v,(zX t).2)) (W t) n.1 v:=by
  rw [selectedInitialKernel,indicator_of_mem (F.initial_spherical_label_mem zX ht n v)]
  obtain ⟨hτ,hn⟩:=F.initial_branch_pullback zX ht n v
  simp only [initialConeState,hτ,hn]
  simp only [initialSignedBoundaryDensity,smul_smul]
  congr 1
  ring
lemma selectedInitialKernel_integrable_bound {f:Phase→ℝ}
    (hf:Continuous f) (hc:HasCompactSupport f) (hpos:∀ z,0≤ f z):∃ C:ℝ,0≤ C ∧ ∀ (E B:Field) (T:ℝ) (F:PhaseFlowOn E B T)
      (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ)
      (W:ℝ→Vec→L[ℝ]Vec) (M:ℝ),
      0≤ T → 0≤ M → ContinuousOn ψ (Icc 0 T) → ContinuousOn W (Icc 0 T) →
      (∀ t∈Icc 0 T,‖W t‖≤ M) →
      Integrable (selectedInitialKernel F.flow zX T f Q ψ W) ∧
      ‖∫ z:Phase,selectedInitialKernel F.flow zX T f Q ψ W z‖ ≤
        C*T*M*(∫ t in Ioo (0:ℝ) T,|ψ t|):=by
  obtain ⟨C,hC,hb⟩:=initialSignedBoundary_lintegral_bound hf hc hpos
  refine ⟨C,hC,?_⟩
  intro E B T F zX Q ψ W M hT hM hψ hW hWM
  let G:=selectedInitialKernel F.flow zX T f Q ψ W
  have hG:Measurable G:=F.selected_initial_kernel_measurable hT zX hf Q hψ hW
  have hψi:IntegrableOn ψ (Ioo 0 T) :=
    (hψ.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  let χ:=fun t (n:Sphere) v=>stateCutoff T Q (t,n.1,v,(zX t).2)
  have hχ : ∀ t∈Ioo (0:ℝ) T,∀ n v,χ t n v∈Icc (0:ℝ) 1:=by
    intro t ht n v
    apply selectedDyadicCutoff_mem_unit
    · exact physicalCutoffCoordinates_pos (sphere_norm n) ht.1
    · exact physicalCutoffCoordinates_le_one (sphere_norm n) (ht.2.le.trans (le_max_right _ _))
  have heq:(∫⁻ z:Phase,ENNReal.ofReal ‖G z‖) =
      ∫⁻ t in Ioo (0:ℝ) T,∫⁻ n:Sphere,∫⁻ v:Vec,
        ENNReal.ofReal ‖initialSignedBoundaryDensity f (zX t).1 (zX t).2 t
          (ψ t) (χ t n v) (W t) n.1 v‖ ∂volume ∂sphereMeasure:=by
    calc
      _ = ∫⁻ z in initialConeLabels T (zX T).1,ENNReal.ofReal ‖G z‖:=by
        have hA:MeasurableSet (initialConeLabels T (zX T).1) :=
          (isOpen_lt ((continuous_const.sub continuous_fst).norm) continuous_const).measurableSet
        rw [← lintegral_indicator hA]
        apply lintegral_congr
        intro z
        by_cases hz:z∈initialConeLabels T (zX T).1
        · rw [indicator_of_mem hz]
        · rw [indicator_of_notMem hz]
          have hz' : z∉initialPuncturedCone F.flow zX T:=fun hh=>hz hh.1
          simp only [G,selectedInitialKernel,indicator_of_notMem hz',norm_zero,ENNReal.ofReal_zero]
      _ = _:=by
        rw [F.initial_label_lintegral hT zX hG.norm.ennreal_ofReal]
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro t ht
        apply lintegral_congr
        intro n
        apply lintegral_congr
        intro v
        have hr:0≤ t^2*(1-dot n.1 (velocity (zX t).2)) :=
          mul_nonneg (sq_nonneg _) (cone_denom_pos _ _ (sphere_norm n)).le
        have hp:=congrArg (fun x:Vec=>ENNReal.ofReal ‖x‖)
          (F.selected_initial_kernel_pullback zX ht f Q ψ W n v)
        simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,ENNReal.ofReal_mul hr] using hp
  have hbound:(∫⁻ z:Phase,ENNReal.ofReal ‖G z‖) ≤
      ENNReal.ofReal (C*T*M*(∫ t in Ioo (0:ℝ) T,|ψ t|)):=by
    rw [heq]
    exact hb T M (Ioo 0 T) (fun t=>(zX t).1) (fun t=>(zX t).2)
      ψ χ W hT hM measurableSet_Ioo Ioo_subset_Icc_self hψi hχ
      (fun t ht=>hWM t (Ioo_subset_Icc_self ht))
  have hfinite:(∫⁻ z:Phase,ENNReal.ofReal ‖G z‖)<⊤ :=
    hbound.trans_lt ENNReal.ofReal_lt_top
  refine ⟨⟨hG.aestronglyMeasurable,(hasFiniteIntegral_iff_norm G).mpr hfinite⟩,?_⟩
  apply (norm_integral_le_lintegral_norm G).trans
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound).trans
    (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
lemma PhaseFlowOn.selected_label_branch_formula {s:Solution} {T b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (z : Phase)
    (hb:b∈Icc 0 T) (he:b+‖(zX T).1-(F.flow z b).1‖=T)
    (hne:∀σ∈Icc 0 T,(zX σ).1≠(F.flow z σ).1)
    (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ} {L:NNReal}
    (hψ : LipschitzOnWith L ψ (Icc 0 T)) (hψT : ψ T=0):(∫σ : ℝ,selectedLabelSignedForce s F.flow zX T Q ψ (σ,z)) =
      (s.f (0,z)*ψ (branchTime F.flow zX z T 0)*
        selectedDyadicCutoff Q (actualCutoffCoordinates F.flow T zX z 0)) •
      retardedPrimitive (branchTime F.flow zX z T 0) (velocity (zX (branchTime F.flow zX z T 0)).2)
        (velocity z.2) (branchDirection F.flow zX z T 0)+
        ∫σ : ℝ,selectedLabelCosts s F.flow zX T Q ψ (σ,z):=by
  classical
  have hT:0≤ T:=hb.1.trans hb.2
  let χ:=fun σ=>selectedDyadicCutoff Q (actualCutoffCoordinates F.flow T zX z σ)
  let τ:=branchTime F.flow zX z T
  let P:=fun σ=>retardedPrimitive (τ σ-σ) (velocity (zX (τ σ)).2)
    (velocity (F.flow z σ).2) (branchDirection F.flow zX z T σ)
  let K:=fun σ=>signedForceKernel (τ σ-σ) (velocity (zX (τ σ)).2)
    (velocity (F.flow z σ).2) (branchDirection F.flow zX z T σ)
    (phaseAcceleration s.E s.B F.flow z σ)
  let R:=fun σ=>signedRemainder (τ σ-σ) (velocity (zX (τ σ)).2)
    (velocity (F.flow z σ).2) (branchDirection F.flow zX z T σ)
    (receiverAcceleration zX (τ σ))
  let G:=fun σ=>(ψ (τ σ)*χ σ) • K σ
  let H:=fun σ=>(deriv ψ (τ σ)*branchRate F.flow zX z T σ*χ σ+
      ψ (τ σ)*branchSelectedRate s.E s.B F.flow T zX z Q σ) • P σ +
      (ψ (τ σ)*χ σ) • R σ
  have hd:∀σ,(σ,z)∈labelBranchDomain F.flow zX T ↔ σ∈Ioo 0 b:=by
    intro σ
    change (σ∈branchDomain F.flow zX z T ∧ _) ↔ _
    rw [F.branchDomain_eq hT zX z hb he]
    constructor
    · exact And.left
    · intro hσ
      exact ⟨hσ,hne σ ⟨hσ.1.le,hσ.2.le.trans hb.2⟩⟩
  have hK:(fun σ=>selectedLabelSignedForce s F.flow zX T Q ψ (σ,z))=
      (Ioo (0:ℝ) b).indicator (fun σ=>s.f (0,z) • G σ):=by
    funext σ
    by_cases hσ : σ∈Ioo (0:ℝ) b
    · have hp:=(hd σ).mpr hσ
      have hp' : (σ,z)∈jointBranchDomain F.flow zX T:=hp
      simp only [selectedLabelSignedForce,labelWeight,labelReceiverTime,labelSelectedCutoff,
        actualLabelSignedForce,indicator_of_mem hp,indicator_of_mem hp',indicator_of_mem hσ,
        G,K,τ,χ,sourceAcceleration,receiverAcceleration, phaseAcceleration,smul_smul]
      congr 1
      ring
    · have hp:=mt (hd σ).mp hσ
      simp only [selectedLabelSignedForce,actualLabelSignedForce,indicator_of_notMem hp,
        indicator_of_notMem hσ,smul_zero]
  have hH:(fun σ=>selectedLabelCosts s F.flow zX T Q ψ (σ,z))=
      (Ioo (0:ℝ) b).indicator (fun σ=>s.f (0,z) • H σ):=by
    funext σ
    by_cases hσ : σ∈Ioo (0:ℝ) b
    · have hp:=(hd σ).mpr hσ
      have hp' : (σ,z)∈jointBranchDomain F.flow zX T:=hp
      simp only [selectedLabelCosts,labelWeight,labelReceiverTime,labelSelectedCutoff,
        actualLabelRatePrimitive,actualLabelCutoffCost,actualLabelPrimitive,actualLabelRemainder,
        indicator_of_mem hp,indicator_of_mem hp',indicator_of_mem hσ,H,P,R,τ,χ,
        smul_smul,smul_add,add_smul]
      module
    · have hp:=mt (hd σ).mp hσ
      simp only [selectedLabelCosts,actualLabelRatePrimitive,actualLabelCutoffCost,
        actualLabelPrimitive,actualLabelRemainder,indicator_of_notMem hp,
        indicator_of_notMem hσ,smul_zero,add_zero]
  have hI:(∫σ in 0..b,G σ)=(ψ (τ 0)*χ 0) • P 0+∫σ in 0..b,H σ:=by
    simpa only [G,H,K,P,R,τ,χ,ContinuousLinearMap.id_apply,zero_apply,zero_add]
      using F.actual_selected_temporal_signed_formula hs zX z hb he hne Q hψ hψT
        (W:=fun _=>ContinuousLinearMap.id ℝ Vec) (W':=fun _=>0) continuousOn_const continuousOn_const
        (fun σ _=>hasDerivAt_const σ (ContinuousLinearMap.id ℝ Vec))
  rw [hK,hH,integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,
    integral_smul,integral_smul,restrict_Ioo_eq_restrict_Ioc,
    ←intervalIntegral.integral_of_le hb.1,←intervalIntegral.integral_of_le hb.1,hI,smul_add]
  congr 1
  simp only [P,τ,χ,sub_zero,F.initial,smul_smul]
  congr 1
  ring
lemma PhaseFlowOn.branchDomain_empty_of_not_initial {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (hT:0≤ T) (zX : ReceiverCurve T) (z : Phase)
    (hz:z∉initialConeLabels T (zX T).1):branchDomain F.flow zX z T=∅:=by
  apply eq_empty_iff_forall_notMem.mpr
  intro σ hσ
  have ht:T≤‖(zX T).1-z.1‖:=le_of_not_gt hz
  have hh:=F.emission_strictMono hT z (zX T).1 ⟨le_rfl,hT⟩
    (Ioo_subset_Icc_self hσ.1) hσ.1.1
  simp only [F.initial,zero_add] at hh
  linarith [hσ.2]
lemma PhaseFlowOn.ae_selected_label_formula {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ} {L:NNReal}
    (hψ : LipschitzOnWith L ψ (Icc 0 T)) (hψT : ψ T=0):∀ᵐ z:Phase,(∫σ : ℝ,selectedLabelSignedForce s F.flow zX T Q ψ (σ,z)) =
      selectedInitialKernel F.flow zX T (fun z=>s.f (0,z)) Q ψ (fun _=>ContinuousLinearMap.id ℝ Vec) z+
        ∫σ : ℝ,selectedLabelCosts s F.flow zX T Q ψ (σ,z):=by
  classical
  have hn:∀ᵐ z ∂(volume:Measure Phase),
      z∉{y:Phase | ∃t∈Icc 0 T,(F.flow y t).1=(zX t).1} :=
    ae_iff.mpr (by simpa only [mem_ofPred_eq,not_not] using F.closed_collision_null hT zX)
  filter_upwards [hn] with z hz
  have hne:∀t∈Icc 0 T,(zX t).1≠(F.flow z t).1:=fun t ht he=>hz ⟨t,ht,he.symm⟩
  by_cases hy:z∈initialConeLabels T (zX T).1
  · obtain ⟨b,⟨hb,he⟩,_⟩:=F.exists_emission ⟨hT,le_rfl⟩ (zX T).1 hy
    have hp:z∈initialPuncturedCone F.flow zX T:=⟨hy,by
      have hn0:=hne 0 ⟨le_rfl,hT⟩
      change (zX 0).1 ≠ (F.flow z 0).1 at hn0
      simpa only [F.initial,mem_ofPred_eq,ne_eq,eq_comm] using hn0⟩
    rw [F.selected_label_branch_formula hs zX z hb he hne Q hψ hψT]
    congr 1
    simp only [selectedInitialKernel,indicator_of_mem hp,ContinuousLinearMap.id_apply,
      actualCutoffCoordinates,sub_zero,F.initial,stateCutoff,initialConeState]
  · have hd:=F.branchDomain_empty_of_not_initial hT zX z hy
    have hp:z∉initialPuncturedCone F.flow zX T:=fun hz=>hy hz.1
    have he:∀σ,(σ,z)∉labelBranchDomain F.flow zX T:=fun σ hh=>by
      have hh':=hh.1
      rw [hd] at hh'
      exact hh'
    have hK:(fun σ=>selectedLabelSignedForce s F.flow zX T Q ψ (σ,z))=0:=by
      funext σ
      simp only [selectedLabelSignedForce,actualLabelSignedForce,indicator_of_notMem (he σ),
        smul_zero,Pi.zero_apply]
    have hC:(fun σ=>selectedLabelCosts s F.flow zX T Q ψ (σ,z))=0:=by
      funext σ
      simp only [selectedLabelCosts,actualLabelCutoffCost,actualLabelRatePrimitive,
        actualLabelPrimitive,actualLabelRemainder,indicator_of_notMem (he σ),
        smul_zero,add_zero,Pi.zero_apply]
    simp only [hK,hC,selectedInitialKernel,indicator_of_notMem hp]
    simp
lemma PhaseFlowOn.selected_signed_fubini {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ} {L:NNReal} (hψ : LipschitzWith L ψ)
    (hψb:∀t∈Icc 0 T,|ψ t|≤1) (hψT : ψ T=0):(∫σ : ℝ,∫z:Phase,selectedLabelSignedForce s F.flow zX T Q ψ (σ,z)) =
      (∫z:Phase,selectedInitialKernel F.flow zX T (fun z=>s.f (0,z)) Q ψ
        (fun _=>ContinuousLinearMap.id ℝ Vec) z)+
      ∫σ : ℝ,∫z:Phase,selectedLabelCosts s F.flow zX T Q ψ (σ,z):=by
  have hiK:=F.selectedLabelSignedForce_integrable hs hT zX Q hψ.continuous.measurable hψb
  have hiC:=F.selectedLabelCosts_integrable hs hT zX Q hψ hψb
  have hfc:Continuous (fun z=>s.f (0,z)):=hs.f_smooth.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _=>⟨⟨le_rfl,hT⟩,mem_univ _⟩)
  obtain ⟨K,hK,hcompact⟩:=hs.compact
  have hfs:HasCompactSupport (fun z=>s.f (0,z)):=hK.of_isClosed_subset (isClosed_tsupport _)
    (hcompact 0 ⟨le_rfl,hT⟩)
  obtain ⟨C,_,hb⟩:=selectedInitialKernel_integrable_bound hfc hfs (hs.nonnegative 0 ⟨le_rfl,hT⟩)
  have hiB:=(hb s.E s.B T F zX Q ψ (fun _=>ContinuousLinearMap.id ℝ Vec) 1 hT zero_le_one
    hψ.continuous.continuousOn continuousOn_const (fun _ _=>by simp)).1
  have hKi:Integrable (Function.uncurry (fun σ z=>selectedLabelSignedForce s F.flow zX T Q ψ (σ,z)))
      (volume.prod volume):=hiK
  have hCi:Integrable (Function.uncurry (fun σ z=>selectedLabelCosts s F.flow zX T Q ψ (σ,z)))
      (volume.prod volume):=hiC
  rw [integral_integral_swap hKi]
  rw [integral_congr_ae (F.ae_selected_label_formula hs hT zX Q hψ.lipschitzOnWith hψT),
    integral_add hiB hiC.integral_prod_right,←integral_integral_swap hCi]
def selectedMultiplierCosts (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (G G' : ℝ→Vec→L[ℝ]Vec) (p:ℝ×Phase):Vec :=
  G (labelReceiverTime α zX T p) (selectedLabelCosts s α zX T Q ψ p)+
    G' (labelReceiverTime α zX T p)
      (labelWeight α zX T Q ψ p • actualLabelRatePrimitive s α zX T p)
def cutoffSourceTangent (K:Vec):CutoffState:=(0,0,K,0)
def cutoffGeometryTangent (r ρ : ℝ) (a u n:Vec):CutoffState :=
  (ρ-1,r⁻¹ • coneMotion a u n,0,0)
def cutoffReceiverTangent (ρ : ℝ) (K:Vec):CutoffState:=(0,0,0,ρ • K)
lemma branchCutoffStateRate_split (E B:Field) (α : Phase→ℝ→Phase)
    (T:ℝ) {T₀ : ℝ} (zX : ReceiverCurve T₀) (zY : Phase) (σ : ℝ):branchCutoffStateRate E B α T zX zY σ =
      cutoffSourceTangent (lorentzField E B (σ,α zY σ)).2 +
      cutoffGeometryTangent (branchTime α zX zY T σ-σ) (branchRate α zX zY T σ)
        (velocity (zX (branchTime α zX zY T σ)).2) (velocity (α zY σ).2)
        (branchDirection α zX zY T σ) +
      cutoffReceiverTangent (branchRate α zX zY T σ)
        (zX.force (branchTime α zX zY T σ)):=by
  simp only [branchCutoffStateRate,cutoffSourceTangent,cutoffGeometryTangent,
    cutoffReceiverTangent,Prod.mk_add_mk,zero_add,add_zero]
lemma branchSelectedRate_split (E B:Field) (α : Phase→ℝ→Phase)
    (T:ℝ) {T₀ : ℝ} (zX : ReceiverCurve T₀) (zY : Phase) (σ : ℝ) (Q:Set (Fin 4→ℕ)):branchSelectedRate E B α T zX zY Q σ =
      fderiv ℝ (stateCutoff T Q) (branchCutoffState α T zX zY σ)
        (cutoffSourceTangent (lorentzField E B (σ,α zY σ)).2) +
      fderiv ℝ (stateCutoff T Q) (branchCutoffState α T zX zY σ)
        (cutoffGeometryTangent (branchTime α zX zY T σ-σ) (branchRate α zX zY T σ)
          (velocity (zX (branchTime α zX zY T σ)).2) (velocity (α zY σ).2)
          (branchDirection α zX zY T σ)) +
      fderiv ℝ (stateCutoff T Q) (branchCutoffState α T zX zY σ)
        (cutoffReceiverTangent (branchRate α zX zY T σ)
          (zX.force (branchTime α zX zY T σ))):=by
  rw [branchSelectedRate,branchCutoffStateRate_split,map_add,map_add]
def partialCutoffLabelCost (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (H:ℝ×Phase→CutoffState) (p:ℝ×Phase):Vec :=
  (jointBranchDomain α zX T).indicator
    (fun p=>fderiv ℝ (stateCutoff T Q) (branchCutoffState α T zX p.2 p.1) (H p)) p •
      actualLabelPrimitive s α zX T p
lemma actualLabelCutoffCost_split (s:Solution) (α : Phase→ℝ→Phase)
    {T₀ : ℝ} (zX : ReceiverCurve T₀) (T:ℝ) (Q:Set (Fin 4→ℕ)) (p:ℝ×Phase):actualLabelCutoffCost s α zX T Q p =
      partialCutoffLabelCost s α zX T Q
        (fun p=>cutoffSourceTangent (lorentzField s.E s.B (p.1,α p.2 p.1)).2) p +
      partialCutoffLabelCost s α zX T Q
        (fun p=>cutoffGeometryTangent (branchTime α zX p.2 T p.1-p.1) (branchRate α zX p.2 T p.1)
          (velocity (zX (branchTime α zX p.2 T p.1)).2) (velocity (α p.2 p.1).2)
          (branchDirection α zX p.2 T p.1)) p +
      partialCutoffLabelCost s α zX T Q
        (fun p=>cutoffReceiverTangent (branchRate α zX p.2 T p.1)
          (zX.force (branchTime α zX p.2 T p.1))) p:=by
  classical
  by_cases hp:p∈jointBranchDomain α zX T
  · simp only [actualLabelCutoffCost,partialCutoffLabelCost,indicator_of_mem hp,
      branchSelectedRate_split,add_smul]
  · simp only [actualLabelCutoffCost,partialCutoffLabelCost,indicator_of_notMem hp,zero_smul,add_zero]
def positiveCoordinate (i:Fin 3) (v:Vec):Vec:=max (v i) 0 • basis 0
lemma positiveCoordinate_continuous (i:Fin 3):Continuous (positiveCoordinate i):=by
  exact (((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous).max continuous_const).smul continuous_const
lemma positiveCoordinate_norm (i:Fin 3) (v:Vec) :
    ‖positiveCoordinate i v‖=max (v i) 0:=by
  simp only [positiveCoordinate,norm_smul,Real.norm_eq_abs,abs_of_nonneg (le_max_right (v i) (0:ℝ))]
  simp [basis,PiLp.norm_single]
lemma positiveCoordinate_zero (i:Fin 3):positiveCoordinate i 0=0:=by
  simp [positiveCoordinate]
lemma positiveCoordinate_smul (i:Fin 3) {c:ℝ} (hc:0≤ c) (v:Vec):positiveCoordinate i (c • v)=c • positiveCoordinate i v:=by
  simp only [positiveCoordinate,PiLp.smul_apply,smul_eq_mul,smul_smul]
  rw [mul_max_of_nonneg (v i) 0 hc,mul_zero]
lemma integral_eq_of_positiveCoordinate {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α→Vec} {g : β→Vec}
    (hf:Integrable f μ) (hg:Integrable g ν)
    (hp:∀i,(∫⁻x,ENNReal.ofReal ‖positiveCoordinate i (f x)‖ ∂μ)=
      ∫⁻y,ENNReal.ofReal ‖positiveCoordinate i (g y)‖ ∂ν)
    (hn:∀i,(∫⁻x,ENNReal.ofReal ‖positiveCoordinate i (-f x)‖ ∂μ)=
      ∫⁻y,ENNReal.ofReal ‖positiveCoordinate i (-g y)‖ ∂ν):∫x,f x ∂μ=∫y,g y ∂ν:=by
  ext i
  let C:=PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i
  change C (∫x,f x ∂μ)=C (∫y,g y ∂ν)
  rw [←C.integral_comp_comm hf,←C.integral_comp_comm hg]
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (C.integrable_comp hf),
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (C.integrable_comp hg)]
  have hp':=hp i
  have hn':=hn i
  have hmax (x:ℝ):max (ENNReal.ofReal x) 0=ENNReal.ofReal x:=max_eq_left (by positivity)
  simp only [positiveCoordinate_norm,ENNReal.ofReal_max,ENNReal.ofReal_zero,hmax,PiLp.neg_apply] at hp' hn'
  simp only [C,PiLp.proj_apply,hp',hn']
abbrev TrianglePhase:=ConeCoordinate×Vec
def trianglePhaseDomain (T:ℝ):Set TrianglePhase :=
 {p | p.1.1∈Ioo 0 T ∧ p.1.2.1∈Ioo 0 p.1.1}
def trianglePhaseMeasure:Measure TrianglePhase :=
 ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod sphereMeasure)).prod volume
def triangleKernelState (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (p:TrianglePhase):ConeKernelState :=
  ((p.1.1,p.1.2.1),(p.1.2.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))
def triangleConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (A:ConeKernelState→Vec):TrianglePhase→Vec :=
  (trianglePhaseDomain T).indicator (fun p=>
    (1-dot p.1.2.2.1 (velocity (zX p.1.1).2)) •
      (s.f ((triangleKernelState α zX p).1.2,(triangleKernelState α zX p).2.2) •
        A (triangleKernelState α zX p)))
lemma measurableSet_trianglePhaseDomain (T:ℝ):MeasurableSet (trianglePhaseDomain T) :=
 ((measurable_fst.fst measurableSet_Ioo).inter
  ((measurableSet_lt measurable_const measurable_fst.snd.fst).inter
   (measurableSet_lt measurable_fst.snd.fst measurable_fst.fst)))
lemma PhaseFlowOn.triangleKernelState_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):ContinuousOn (triangleKernelState F.flow zX) (trianglePhaseDomain T):=by
  have hX:ContinuousOn (fun p:TrianglePhase=>zX p.1.1) (trianglePhaseDomain T) :=
    (zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>Ioo_subset_Icc_self hp.1)
  exact (continuous_fst.fst.prodMk continuous_fst.snd.fst).continuousOn.prodMk
    (continuous_fst.snd.snd.subtype_val.continuousOn.prodMk
      ((hX.fst.sub ((continuous_fst.fst.sub continuous_fst.snd.fst).continuousOn.smul
        continuous_fst.snd.snd.subtype_val.continuousOn)).prodMk continuous_snd.continuousOn))
lemma triangleKernelState_mem (α : Phase→ℝ→Phase) (zX : ℝ → Phase) {T:ℝ} {p:TrianglePhase}
    (hp:p∈trianglePhaseDomain T):triangleKernelState α zX p∈coneKernelDomain T:=by
  exact ⟨⟨Ioo_subset_Icc_self hp.1,⟨hp.2.1.le,hp.2.2.le.trans hp.1.2.le⟩⟩,
    ⟨p.1.2.2.2,mem_univ _⟩⟩
lemma PhaseFlowOn.triangleConeKernel_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):Measurable (triangleConeKernel s F.flow zX T A):=by
  classical
  have hS:=F.triangleKernelState_continuousOn zX
  have hSA:=hA.comp hS (fun _ hp=>triangleKernelState_mem _ _ hp)
  have hSf:=hs.f_smooth.continuousOn.comp (hS.fst.snd.prodMk hS.snd.snd)
    (fun _ hp=>⟨(triangleKernelState_mem F.flow zX hp).1.2,mem_univ _⟩)
  have hV:ContinuousOn (fun p:TrianglePhase=>(zX p.1.1).2) (trianglePhaseDomain T) :=
    ((zX.cont).comp continuous_fst.fst.continuousOn
      (fun _ hp=>Ioo_subset_Icc_self hp.1)).snd
  have hD:ContinuousOn (fun p:TrianglePhase=>1-dot p.1.2.2.1 (velocity (zX p.1.1).2))
      (trianglePhaseDomain T):=by
    simp only [dot_eq_inner]
    exact continuousOn_const.sub (continuous_fst.snd.snd.subtype_val.continuousOn.inner
      ((contDiff_velocity (k:=1)).continuous.comp_continuousOn hV))
  exact (hD.smul (hSf.smul hSA)).measurable_piecewise continuousOn_const
    (measurableSet_trianglePhaseDomain T)
lemma PhaseFlowOn.triangleConeKernel_lintegral_norm {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):(∫⁻p,ENNReal.ofReal ‖triangleConeKernel s F.flow zX T A p‖ ∂trianglePhaseMeasure)=
      ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖ ∂volume ∂sphereMeasure:=by
  classical
  let g:TrianglePhase→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖triangleConeKernel s F.flow zX T A p‖
  have hg:Measurable g:=(F.triangleConeKernel_measurable hs zX hA).norm.ennreal_ofReal
  have hm:Measurable (fun z:ConeCoordinate=>∫⁻v:Vec,g (z,v)):=hg.lintegral_prod_right'
  have he:(∫⁻p,g p ∂trianglePhaseMeasure)=
      ∫⁻t:ℝ,∫⁻σ : ℝ,∫⁻n:Sphere,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂sphereMeasure:=by
    rw [trianglePhaseMeasure,lintegral_prod _ hg.aemeasurable,lintegral_prod _ hm.aemeasurable]
    apply lintegral_congr
    intro t
    exact lintegral_prod _ ((hm.comp (measurable_const.prodMk measurable_id)).aemeasurable)
  rw [he]
  rw [←lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases ht:t∈Ioo 0 T
  · rw [indicator_of_mem ht,←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro σ
    by_cases hσ : σ∈Ioo 0 t
    · rw [indicator_of_mem hσ]
      apply lintegral_congr
      intro n
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro v
      have hp:((t,σ,n),v)∈trianglePhaseDomain T:=⟨ht,hσ⟩
      simp only [g,triangleConeKernel,indicator_of_mem hp,triangleKernelState,
        norm_smul,Real.norm_eq_abs,abs_of_pos (cone_denom_pos _ _ (sphere_norm n)),
        ENNReal.ofReal_mul (cone_denom_pos _ _ (sphere_norm n)).le]
    · rw [indicator_of_notMem hσ]
      have hz:∀n:Sphere,∀v:Vec,g ((t,σ,n),v)=0:=by
        intro n v
        have hp:((t,σ,n),v)∉trianglePhaseDomain T:=fun hp=>hσ hp.2
        simp only [g,triangleConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero]
      simp only [hz,lintegral_zero]
  · rw [indicator_of_notMem ht]
    have hz:∀σ : ℝ,∀n:Sphere,∀v:Vec,g ((t,σ,n),v)=0:=by
      intro σ n v
      have hp:((t,σ,n),v)∉trianglePhaseDomain T:=fun hp=>ht hp.1
      simp only [g,triangleConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero]
    simp only [hz,lintegral_zero]
lemma PhaseFlowOn.triangleConeKernel_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):Integrable (triangleConeKernel s F.flow zX T A) trianglePhaseMeasure:=by
  refine ⟨(F.triangleConeKernel_measurable hs zX hA).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  rw [F.triangleConeKernel_lintegral_norm hs zX hA,←F.labelConeKernel_triangle_norm hs hT zX hA]
  exact ((hasFiniteIntegral_iff_norm _).mp (F.labelConeKernel_integrable hs zX hA).2)
lemma labelConeKernel_positiveCoordinate {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) (hT:0≤ T) (α : Phase→ℝ→Phase) (zX : ReceiverCurve T)
    (A:ConeKernelState→Vec) (i:Fin 3) (p:ℝ×Phase):labelConeKernel s α zX T (fun q=>positiveCoordinate i (A q)) p=
      positiveCoordinate i (labelConeKernel s α zX T A p):=by
  classical
  by_cases hp:p∈labelBranchDomain α zX T
  · simp only [labelConeKernel,indicator_of_mem hp,
      positiveCoordinate_smul i (sq_nonneg _),positiveCoordinate_smul i (hs.nonnegative 0 ⟨le_rfl,hT⟩ p.2)]
  · simp only [labelConeKernel,indicator_of_notMem hp,positiveCoordinate_zero]
lemma triangleConeKernel_positiveCoordinate {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) (α : Phase→ℝ→Phase) (zX : ReceiverCurve T)
    (A:ConeKernelState→Vec) (i:Fin 3) (p:TrianglePhase):triangleConeKernel s α zX T (fun q=>positiveCoordinate i (A q)) p=
      positiveCoordinate i (triangleConeKernel s α zX T A p):=by
  classical
  by_cases hp:p∈trianglePhaseDomain T
  · have hσ:=(triangleKernelState_mem α zX hp).1.2
    simp only [triangleConeKernel,indicator_of_mem hp,
      positiveCoordinate_smul i (cone_denom_pos _ _ (sphere_norm p.1.2.2)).le,
      positiveCoordinate_smul i (hs.nonnegative _ hσ _)]
  · simp only [triangleConeKernel,indicator_of_notMem hp,positiveCoordinate_zero]
lemma labelConeKernel_neg (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (A:ConeKernelState→Vec) (p:ℝ×Phase):labelConeKernel s α zX T (fun q=>-A q) p=-labelConeKernel s α zX T A p:=by
  classical
  by_cases hp:p∈labelBranchDomain α zX T
  · simp only [labelConeKernel,indicator_of_mem hp,smul_neg]
  · simp only [labelConeKernel,indicator_of_notMem hp,neg_zero]
lemma triangleConeKernel_neg (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (A:ConeKernelState→Vec) (p:TrianglePhase):triangleConeKernel s α zX T (fun q=>-A q) p=-triangleConeKernel s α zX T A p:=by
  classical
  by_cases hp:p∈trianglePhaseDomain T
  · simp only [triangleConeKernel,indicator_of_mem hp,smul_neg]
  · simp only [triangleConeKernel,indicator_of_notMem hp,neg_zero]
lemma PhaseFlowOn.labelConeKernel_triangle_positiveCoordinate {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)) (i:Fin 3):(∫⁻p,ENNReal.ofReal ‖positiveCoordinate i (labelConeKernel s F.flow zX T A p)‖)=
      ∫⁻p,ENNReal.ofReal ‖positiveCoordinate i (triangleConeKernel s F.flow zX T A p)‖ ∂trianglePhaseMeasure:=by
  have hAP:=(positiveCoordinate_continuous i).comp_continuousOn hA
  calc
    _ = ∫⁻p,ENNReal.ofReal ‖labelConeKernel s F.flow zX T (fun q=>positiveCoordinate i (A q)) p‖:=by
      simp only [labelConeKernel_positiveCoordinate hs hT]
    _ = ∫⁻p,ENNReal.ofReal ‖triangleConeKernel s F.flow zX T (fun q=>positiveCoordinate i (A q)) p‖ ∂trianglePhaseMeasure :=
      (F.labelConeKernel_triangle_norm hs hT zX hAP).trans (F.triangleConeKernel_lintegral_norm hs zX hAP).symm
    _ = _:=by simp only [triangleConeKernel_positiveCoordinate hs]
lemma PhaseFlowOn.labelConeKernel_triangle_integral {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T)):(∫p,labelConeKernel s F.flow zX T A p)=
      ∫p,triangleConeKernel s F.flow zX T A p ∂trianglePhaseMeasure:=by
  apply integral_eq_of_positiveCoordinate (F.labelConeKernel_integrable hs zX hA)
    (F.triangleConeKernel_integrable hs hT zX hA)
  · exact F.labelConeKernel_triangle_positiveCoordinate hs hT zX hA
  · intro i
    simpa only [labelConeKernel_neg,triangleConeKernel_neg] using
      F.labelConeKernel_triangle_positiveCoordinate hs hT zX (A:=fun p=>-A p) hA.neg i
def sourceForceConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (p:ConeKernelState):Vec :=
  normalisedSignedForce (p.1.1-p.1.2) (velocity (zX p.1.1).2)
    (velocity p.2.2.2) p.2.1 (sourceAcceleration s (p.1.2,p.2.2))
lemma PhaseFlowOn.actualLabelSignedForce_eq_normalised {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T):actualLabelSignedForce s F.flow zX T=
      labelConeKernel s F.flow zX T (sourceForceConeKernel s F.flow zX):=by
  classical
  funext p
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have hr:branchTime F.flow zX p.2 T p.1-p.1≠0 :=
      (sub_pos.mpr (F.branch_time_mem zX p.2 hp.1 hp.2).1).ne'
    have hn:=F.branchDirection_norm zX p.2 hp.1 hp.2
    simp only [actualLabelSignedForce,labelConeKernel,indicator_of_mem hp,
      sourceForceConeKernel,labelKernelState,normalisedSignedForce_eq _ _ _ _ hr
        (cone_denom_pos _ _ hn).ne' (cone_denom_pos _ _ hn).ne']
    rw [smul_comm (s.f (0,p.2)),smul_smul,←mul_pow,inv_mul_cancel₀ hr,one_pow,one_smul]
  · simp only [actualLabelSignedForce,labelConeKernel,indicator_of_notMem hp]
def unselectedLabelSignedForce (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (p:ℝ×Phase):Vec :=
  (1-labelSelectedCutoff α zX T Q p) •
    (ψ (labelReceiverTime α zX T p) • actualLabelSignedForce s α zX T p)
lemma split_label_force (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (p:ℝ×Phase) :
    ψ (labelReceiverTime α zX T p) • actualLabelSignedForce s α zX T p=
      unselectedLabelSignedForce s α zX T Q ψ p+selectedLabelSignedForce s α zX T Q ψ p:=by
  rw [unselectedLabelSignedForce,selectedLabelSignedForce,labelWeight,mul_smul,
    smul_comm (ψ (labelReceiverTime α zX T p)),←add_smul]
  simp
lemma PhaseFlowOn.weightedLabelSignedForce_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {ψ : ℝ→ℝ} (hψ : Measurable ψ) (hψb:∀t∈Icc 0 T,|ψ t|≤1):Integrable (fun p=>ψ (labelReceiverTime F.flow zX T p) • actualLabelSignedForce s F.flow zX T p):=by
  apply (F.actualLabelSignedForce_integrable hs zX).bdd_smul 1
    (hψ.comp (F.labelReceiverTime_measurable zX)).aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun p=>by
    simpa only [Real.norm_eq_abs,Function.comp_apply] using hψb _ (F.labelReceiverTime_mem hT zX p))
lemma PhaseFlowOn.unselectedLabelSignedForce_integrable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ} (hψ : Measurable ψ) (hψb:∀t∈Icc 0 T,|ψ t|≤1):Integrable (unselectedLabelSignedForce s F.flow zX T Q ψ):=by
  have he:unselectedLabelSignedForce s F.flow zX T Q ψ=
      (fun p=>ψ (labelReceiverTime F.flow zX T p) • actualLabelSignedForce s F.flow zX T p)-
        selectedLabelSignedForce s F.flow zX T Q ψ:=by
    funext p
    exact (eq_sub_iff_add_eq.mpr (split_label_force s F.flow zX T Q ψ p).symm)
  rw [he]
  exact (F.weightedLabelSignedForce_integrable hs hT zX hψ hψb).sub
    (F.selectedLabelSignedForce_integrable hs hT zX Q hψ hψb)
lemma PhaseFlowOn.split_label_force_integral {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ} {L:NNReal} (hψ : LipschitzWith L ψ)
    (hψb:∀t∈Icc 0 T,|ψ t|≤1) (hψT : ψ T=0):(∫p,ψ (labelReceiverTime F.flow zX T p) • actualLabelSignedForce s F.flow zX T p)=
      (∫p,unselectedLabelSignedForce s F.flow zX T Q ψ p)+
      (∫z:Phase,selectedInitialKernel F.flow zX T (fun z=>s.f (0,z)) Q ψ
        (fun _=>ContinuousLinearMap.id ℝ Vec) z)+
      ∫p,selectedLabelCosts s F.flow zX T Q ψ p:=by
  simp_rw [split_label_force s F.flow zX T Q ψ]
  rw [integral_add (F.unselectedLabelSignedForce_integrable hs hT zX Q hψ.continuous.measurable hψb)
    (F.selectedLabelSignedForce_integrable hs hT zX Q hψ.continuous.measurable hψb)]
  rw [show (∫p,selectedLabelSignedForce s F.flow zX T Q ψ p)=
      ∫σ : ℝ,∫z:Phase,selectedLabelSignedForce s F.flow zX T Q ψ (σ,z) from
        integral_prod _ (F.selectedLabelSignedForce_integrable hs hT zX Q hψ.continuous.measurable hψb),
    F.selected_signed_fubini hs hT zX Q hψ hψb hψT,
    ←integral_prod _ (F.selectedLabelCosts_integrable hs hT zX Q hψ hψb),add_assoc]
  rw [←Measure.volume_eq_prod]
lemma triangleConeKernel_receiver_multiplier (s:Solution) (α : Phase→ℝ→Phase)
    (zX : ℝ → Phase) (T:ℝ) (A:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec)
    (p:ConeCoordinate×Vec):triangleConeKernel s α zX T (fun q=>W q.1.1 (A q)) p=
      W p.1.1 (triangleConeKernel s α zX T A p):=by
  classical
  by_cases hp:p∈trianglePhaseDomain T
  · simp only [triangleConeKernel,indicator_of_mem hp,triangleKernelState,map_smul]
  · simp only [triangleConeKernel,indicator_of_notMem hp,map_zero]
lemma labelConeKernel_receiver_multiplier (s:Solution) (α : Phase→ℝ→Phase)
    (zX : ℝ → Phase) (T:ℝ) (A:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec)
    (p:ℝ×Phase):labelConeKernel s α zX T (fun q=>W q.1.1 (A q)) p=
      W (labelReceiverTime α zX T p) (labelConeKernel s α zX T A p):=by
  classical
  by_cases hp:p∈labelBranchDomain α zX T
  · simp only [labelConeKernel,labelReceiverTime,indicator_of_mem hp,labelKernelState,map_smul]
  · simp only [labelConeKernel,indicator_of_notMem hp,map_zero]
lemma PhaseFlowOn.triangleConeKernel_multiplier_fiber {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T))
    {W:ℝ→Vec→L[ℝ]Vec} (hW:ContinuousOn W (Icc 0 T)):(∫p,triangleConeKernel s F.flow zX T (fun q=>W q.1.1 (A q)) p ∂trianglePhaseMeasure)=
      ∫t:ℝ,W t (∫p:ℝ×Sphere,∫v:Vec,
        triangleConeKernel s F.flow zX T A ((t,p),v) ∂volume ∂volume.prod sphereMeasure):=by
  let g:=triangleConeKernel s F.flow zX T A
  let B:ConeKernelState→Vec:=fun q=>W q.1.1 (A q)
  have hB:ContinuousOn B (coneKernelDomain T) :=
    (hW.comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).clm_apply hA
  have hg:=F.triangleConeKernel_integrable hs hT zX hA
  have hb:=F.triangleConeKernel_integrable hs hT zX hB
  have hi:Integrable (fun z:ConeCoordinate=>∫v:Vec,g (z,v))
      (volume.prod (volume.prod sphereMeasure)):=hg.integral_prod_left
  rw [trianglePhaseMeasure,integral_prod _ hb,integral_prod _ hb.integral_prod_left]
  apply integral_congr_ae
  have hvi:=Measure.ae_ae_of_ae_prod hg.prod_right_ae
  filter_upwards [hi.prod_right_ae,hvi] with t ht hvt
  rw [←(W t).integral_comp_comm ht]
  apply integral_congr_ae
  filter_upwards [hvt] with p hp
  rw [←(W t).integral_comp_comm hp]
  apply integral_congr_ae
  exact ae_of_all _ (fun v=>triangleConeKernel_receiver_multiplier s F.flow zX T A W ((t,p),v))
lemma PhaseFlowOn.triangleConeKernel_fiber_sphere {s:Solution} {T t:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (A:ConeKernelState→Vec)
    (ht:t∈Ioo 0 T)
    (hi:Integrable (fun p:ℝ×Sphere=>∫v:Vec,
      triangleConeKernel s F.flow zX T A ((t,p),v)) (volume.prod sphereMeasure)):(∫p:ℝ×Sphere,∫v:Vec,triangleConeKernel s F.flow zX T A ((t,p),v)
      ∂volume ∂volume.prod sphereMeasure)=
      ∫n:Sphere,∫σ in Ioo (0:ℝ) t,
        (1-dot n.1 (velocity (zX t).2)) •
        ∫v:Vec,s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v))) ∂volume ∂volume ∂sphereMeasure:=by
  classical
  rw [integral_prod_symm _ hi]
  apply integral_congr_ae
  exact ae_of_all _ (fun n=>by
    dsimp only
    rw [←integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    exact ae_of_all _ (fun σ=>by
      dsimp only
      by_cases hσ : σ∈Ioo 0 t
      · rw [indicator_of_mem hσ,←integral_smul]
        apply integral_congr_ae
        exact ae_of_all _ (fun v=>by
          have hp:((t,σ,n),v)∈trianglePhaseDomain T:=⟨ht,hσ⟩
          simp only [triangleConeKernel,indicator_of_mem hp,triangleKernelState])
      · rw [indicator_of_notMem hσ]
        have hz:∀v:Vec,triangleConeKernel s F.flow zX T A ((t,σ,n),v)=0:=by
          intro v
          have hp:((t,σ,n),v)∉trianglePhaseDomain T:=fun hp=>hσ hp.2
          simp only [triangleConeKernel,indicator_of_notMem hp]
        simp only [hz,integral_zero]))
lemma PhaseFlowOn.labelConeKernel_triangle_norm_localBorel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hm:Measurable ((coneKernelInterior T).indicator A)):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖ ∂volume ∂sphereMeasure:=by
  classical
  rw [←F.labelConeKernel_interior_indicator zX A,
    F.labelConeKernel_triangle_norm_borel hs hT zX hm]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro t ht
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro σ hσ
  apply lintegral_congr
  intro n
  congr 1
  apply lintegral_congr
  intro v
  have hp:((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))∈coneKernelInterior T :=
    ⟨⟨⟨Ioo_subset_Icc_self ht,⟨hσ.1.le,(hσ.2.trans ht.2).le⟩⟩,
      ⟨n.2,mem_univ _⟩⟩,hσ.2⟩
  rw [indicator_of_mem hp]
def normalisedPartialCutoff (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (H:ConeKernelState→CutoffState) (p:ConeKernelState):Vec :=
  fderiv ℝ (stateCutoff T Q) (coneCutoffState α zX p) (H p) •
    normalisedPrimitive (p.1.1-p.1.2) (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1
lemma PhaseFlowOn.normalisedPartialCutoff_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {H:ConeKernelState→CutoffState} (hH:ContinuousOn H (coneKernelInterior T)):ContinuousOn (normalisedPartialCutoff F.flow zX T Q H) (coneKernelInterior T):=by
  have hz:=F.coneCutoffState_continuousOn zX
  have hder:ContinuousOn (fun p=>fderiv ℝ (stateCutoff T Q) (coneCutoffState F.flow zX p))
      (coneKernelInterior T):=by
    intro p hp
    exact ((contDiffAt_stateCutoff T Q (z:=coneCutoffState F.flow zX p)
      (sub_pos.mpr hp.2) (by simpa only [coneCutoffState,mem_sphere,dist_zero_right] using hp.1.2.1)).continuousAt_fderiv
        (by simp)).comp_continuousWithinAt (hz p hp)
  exact (hder.clm_apply hH).smul ((F.normalised_primitive_continuousOn zX).mono inter_subset_left)
lemma PhaseFlowOn.partialCutoffLabelCost_eq_normalised {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    (H:ConeKernelState→CutoffState):partialCutoffLabelCost s F.flow zX T Q (H ∘ labelKernelState F.flow zX T)=
      labelConeKernel s F.flow zX T (normalisedPartialCutoff F.flow zX T Q H):=by
  classical
  funext p
  rw [partialCutoffLabelCost,F.actualLabelPrimitive_eq_normalised zX]
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have hj:p∈jointBranchDomain F.flow zX T:=hp
    rw [indicator_of_mem hj]
    simp only [labelConeKernel,indicator_of_mem hp]
    simp only [normalisedPartialCutoff,coneCutoffState,labelKernelState,
      branchCutoffState,Function.comp_apply]
    module
  · have hj:p∉jointBranchDomain F.flow zX T:=hp
    simp only [indicator_of_notMem hj,labelConeKernel,indicator_of_notMem hp,zero_smul]
lemma localBorel_clm_apply {T:ℝ} {A:ConeKernelState→Vec}
    (hA:Measurable ((coneKernelInterior T).indicator A))
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W):Measurable ((coneKernelInterior T).indicator (fun p=>W p.1.1 (A p))):=by
  classical
  have he:(coneKernelInterior T).indicator (fun p=>W p.1.1 (A p))=
      fun p=>W p.1.1 ((coneKernelInterior T).indicator A p):=by
    funext p
    by_cases hp:p∈coneKernelInterior T
    · rw [indicator_of_mem hp,indicator_of_mem hp]
    · rw [indicator_of_notMem hp,indicator_of_notMem hp,map_zero]
  rw [he]
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp ((hW.comp measurable_fst.fst).prodMk hA)
lemma PhaseFlowOn.partialCutoffLabelCost_multiplier_polar {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {H:ConeKernelState→CutoffState}
    (hH:ContinuousOn H (coneKernelInterior T))
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖W (labelReceiverTime F.flow zX T p)
      (partialCutoffLabelCost s F.flow zX T Q (H ∘ labelKernelState F.flow zX T) p)‖)=
      ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖W t (s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          normalisedPartialCutoff F.flow zX T Q H
            ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v))))‖ ∂volume ∂sphereMeasure:=by
  classical
  have hh:=F.normalisedPartialCutoff_continuousOn zX Q hH
  have hm:Measurable ((coneKernelInterior T).indicator
      (normalisedPartialCutoff F.flow zX T Q H)) :=
    hh.measurable_piecewise continuousOn_const (measurableSet_coneKernelInterior T)
  have he:=F.labelConeKernel_triangle_norm_localBorel hs hT zX (localBorel_clm_apply hm hW)
  simpa only [labelConeKernel_receiver_multiplier,F.partialCutoffLabelCost_eq_normalised zX Q H,map_smul] using he
lemma PhaseFlowOn.triangleConeKernel_measurable_interior {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelInterior T)):Measurable (triangleConeKernel s F.flow zX T A):=by
  classical
  have hS:=F.triangleKernelState_continuousOn zX
  have hSA:=hA.comp hS (fun _ hp=>⟨triangleKernelState_mem _ _ hp,hp.2.2⟩)
  have hSf:=hs.f_smooth.continuousOn.comp (hS.fst.snd.prodMk hS.snd.snd)
    (fun _ hp=>⟨(triangleKernelState_mem F.flow zX hp).1.2,mem_univ _⟩)
  have hV:ContinuousOn (fun p:TrianglePhase=>(zX p.1.1).2) (trianglePhaseDomain T) :=
    ((zX.cont).comp continuous_fst.fst.continuousOn
      (fun _ hp=>Ioo_subset_Icc_self hp.1)).snd
  have hD:ContinuousOn (fun p:TrianglePhase=>1-dot p.1.2.2.1 (velocity (zX p.1.1).2))
      (trianglePhaseDomain T):=by
    simp only [dot_eq_inner]
    exact continuousOn_const.sub (continuous_fst.snd.snd.subtype_val.continuousOn.inner
      ((contDiff_velocity (k:=1)).continuous.comp_continuousOn hV))
  exact (hD.smul (hSf.smul hSA)).measurable_piecewise continuousOn_const
    (measurableSet_trianglePhaseDomain T)
def partialCutoffTriangle (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (H:ConeKernelState→CutoffState)
    (W:ℝ→Vec→L[ℝ]Vec) (J:Set ℝ):TrianglePhase→Vec :=
  {p:TrianglePhase | p.1.1∈J}.indicator (fun p=>W p.1.1
    (triangleConeKernel s α zX T (normalisedPartialCutoff α zX T Q H) p))
lemma partialCutoffTriangle_of_mem {s:Solution} {α : Phase→ℝ→Phase} {zX : ℝ → Phase} {T:ℝ}
    {Q:Set (Fin 4→ℕ)} {H:ConeKernelState→CutoffState} {W:ℝ→Vec→L[ℝ]Vec}
    {J:Set ℝ} {p:TrianglePhase} (ht:p.1.1∈J):partialCutoffTriangle s α zX T Q H W J p =
      W p.1.1 (triangleConeKernel s α zX T (normalisedPartialCutoff α zX T Q H) p) :=
  indicator_of_mem (show p∈{p:TrianglePhase | p.1.1∈J} from ht) _
lemma partialCutoffTriangle_of_notMem {s:Solution} {α : Phase→ℝ→Phase} {zX : ℝ → Phase} {T:ℝ}
    {Q:Set (Fin 4→ℕ)} {H:ConeKernelState→CutoffState} {W:ℝ→Vec→L[ℝ]Vec}
    {J:Set ℝ} {p:TrianglePhase} (ht:p.1.1∉J):partialCutoffTriangle s α zX T Q H W J p = 0 :=
  indicator_of_notMem (show p∉{p:TrianglePhase | p.1.1∈J} from ht) _
lemma PhaseFlowOn.partialCutoffTriangle_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {H:ConeKernelState→CutoffState}
    (hH:ContinuousOn H (coneKernelInterior T)) {W:ℝ→Vec→L[ℝ]Vec}
    (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J):Measurable (partialCutoffTriangle s F.flow zX T Q H W J):=by
  apply Measurable.indicator _ (hJ.preimage measurable_fst.fst)
  exact (continuous_fst.clm_apply continuous_snd).measurable.comp
    ((hW.comp measurable_fst.fst).prodMk (F.triangleConeKernel_measurable_interior hs zX
      (F.normalisedPartialCutoff_continuousOn zX Q hH)))
def coneReceiverCutoffTangent (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (p:ConeKernelState):CutoffState :=
  (0,0,0,(coneCutoffRate s α zX p).2.2.2)
lemma PhaseFlowOn.coneReceiverCutoffTangent_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):ContinuousOn (coneReceiverCutoffTangent s F.flow zX) (coneKernelInterior T) :=
  continuousOn_const.prodMk (continuousOn_const.prodMk (continuousOn_const.prodMk
    (F.coneCutoffRate_continuousOn hs zX).snd.snd.snd))
lemma PhaseFlowOn.triangleConeKernel_lintegral_norm_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hK:Measurable (triangleConeKernel s F.flow zX T A)):(∫⁻p,ENNReal.ofReal ‖triangleConeKernel s F.flow zX T A p‖ ∂trianglePhaseMeasure)=
      ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖ ∂volume ∂sphereMeasure:=by
  classical
  let g:TrianglePhase→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖triangleConeKernel s F.flow zX T A p‖
  have hg:Measurable g:=hK.norm.ennreal_ofReal
  have hm:Measurable (fun z:ConeCoordinate=>∫⁻v:Vec,g (z,v)):=hg.lintegral_prod_right'
  have he:(∫⁻p,g p ∂trianglePhaseMeasure)=
      ∫⁻t:ℝ,∫⁻σ : ℝ,∫⁻n:Sphere,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂sphereMeasure:=by
    rw [trianglePhaseMeasure,lintegral_prod _ hg.aemeasurable,lintegral_prod _ hm.aemeasurable]
    apply lintegral_congr
    intro t
    exact lintegral_prod _ ((hm.comp (measurable_const.prodMk measurable_id)).aemeasurable)
  rw [he]
  rw [←lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro t
  by_cases ht:t∈Ioo 0 T
  · rw [indicator_of_mem ht,←lintegral_indicator measurableSet_Ioo]
    apply lintegral_congr
    intro σ
    by_cases hσ : σ∈Ioo 0 t
    · rw [indicator_of_mem hσ]
      apply lintegral_congr
      intro n
      rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro v
      have hp:((t,σ,n),v)∈trianglePhaseDomain T:=⟨ht,hσ⟩
      simp only [g,triangleConeKernel,indicator_of_mem hp,triangleKernelState,
        norm_smul,Real.norm_eq_abs,abs_of_pos (cone_denom_pos _ _ (sphere_norm n)),
        ENNReal.ofReal_mul (cone_denom_pos _ _ (sphere_norm n)).le]
    · rw [indicator_of_notMem hσ]
      have hz:∀n:Sphere,∀v:Vec,g ((t,σ,n),v)=0:=by
        intro n v
        have hp:((t,σ,n),v)∉trianglePhaseDomain T:=fun hp=>hσ hp.2
        simp only [g,triangleConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero]
      simp only [hz,lintegral_zero]
  · rw [indicator_of_notMem ht]
    have hz:∀σ : ℝ,∀n:Sphere,∀v:Vec,g ((t,σ,n),v)=0:=by
      intro σ n v
      have hp:((t,σ,n),v)∉trianglePhaseDomain T:=fun hp=>ht hp.1
      simp only [g,triangleConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero]
    simp only [hz,lintegral_zero]
lemma partialCutoffTriangle_eq_kernel (s:Solution) (α : Phase→ℝ→Phase)
    (zX : ℝ → Phase) (T:ℝ) (Q:Set (Fin 4→ℕ)) (H:ConeKernelState→CutoffState)
    (W:ℝ→Vec→L[ℝ]Vec) (J:Set ℝ):partialCutoffTriangle s α zX T Q H W J =
      triangleConeKernel s α zX T (fun p=>J.indicator W p.1.1 (normalisedPartialCutoff α zX T Q H p)):=by
  classical
  funext p
  rw [triangleConeKernel_receiver_multiplier]
  by_cases ht:p.1.1∈J
  · rw [partialCutoffTriangle_of_mem ht,indicator_of_mem ht]
  · rw [partialCutoffTriangle_of_notMem ht,indicator_of_notMem ht]
    rfl
lemma PhaseFlowOn.partialCutoffLabelCost_triangle {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {H:ConeKernelState→CutoffState}
    (hH:ContinuousOn H (coneKernelInterior T)) {W:ℝ→Vec→L[ℝ]Vec}
    (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖J.indicator W (labelReceiverTime F.flow zX T p)
      (partialCutoffLabelCost s F.flow zX T Q (H ∘ labelKernelState F.flow zX T) p)‖)=
      ∫⁻p,ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q H W J p‖ ∂trianglePhaseMeasure:=by
  have hm:=F.partialCutoffTriangle_measurable hs zX Q hH hW hJ
  rw [partialCutoffTriangle_eq_kernel] at hm ⊢
  rw [F.triangleConeKernel_lintegral_norm_measurable zX hm,
    F.partialCutoffLabelCost_multiplier_polar hs hT zX Q hH (hW.indicator hJ)]
  simp only [map_smul]
lemma coneReceiverCutoffTangent_pullback (s:Solution) (α : Phase→ℝ→Phase)
    {T₀ : ℝ} (zX : ReceiverCurve T₀) (T:ℝ):coneReceiverCutoffTangent s α zX ∘ labelKernelState α zX T =
      fun p=>cutoffReceiverTangent (branchRate α zX p.2 T p.1)
        (zX.force (branchTime α zX p.2 T p.1)):=by
  rfl
def coneSourceCutoffTangent (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (p:ConeKernelState):CutoffState :=
  (0,0,(coneCutoffRate s α zX p).2.2.1,0)
def coneGeometryCutoffTangent (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (p:ConeKernelState):CutoffState :=
  ((coneCutoffRate s α zX p).1,(coneCutoffRate s α zX p).2.1,0,0)
lemma PhaseFlowOn.coneSourceCutoffTangent_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):ContinuousOn (coneSourceCutoffTangent s F.flow zX) (coneKernelInterior T) :=
  continuousOn_const.prodMk (continuousOn_const.prodMk
    ((F.coneCutoffRate_continuousOn hs zX).snd.snd.fst.prodMk continuousOn_const))
lemma PhaseFlowOn.coneGeometryCutoffTangent_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):ContinuousOn (coneGeometryCutoffTangent s F.flow zX) (coneKernelInterior T) :=
  (F.coneCutoffRate_continuousOn hs zX).fst.prodMk
    ((F.coneCutoffRate_continuousOn hs zX).snd.fst.prodMk
      (continuousOn_const.prodMk continuousOn_const))
lemma coneSourceCutoffTangent_pullback (s:Solution) (α : Phase→ℝ→Phase)
    {T₀ : ℝ} (zX : ReceiverCurve T₀) (T:ℝ):coneSourceCutoffTangent s α zX ∘ labelKernelState α zX T =
      fun p=>cutoffSourceTangent (lorentzField s.E s.B (p.1,α p.2 p.1)).2:=rfl
lemma coneGeometryCutoffTangent_pullback (s:Solution) (α : Phase→ℝ→Phase)
    {T₀ : ℝ} (zX : ReceiverCurve T₀) (T:ℝ):coneGeometryCutoffTangent s α zX ∘ labelKernelState α zX T =
      fun p=>cutoffGeometryTangent (branchTime α zX p.2 T p.1-p.1) (branchRate α zX p.2 T p.1)
        (velocity (zX (branchTime α zX p.2 T p.1)).2) (velocity (α p.2 p.1).2)
        (branchDirection α zX p.2 T p.1):=rfl
def selectedConeKernel (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (A:ConeKernelState→Vec) (p:ConeKernelState):Vec :=
  stateCutoff T Q (coneCutoffState α zX p) • A p
def selectedConeTriangle (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (A:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec)
    (J:Set ℝ) (p:TrianglePhase):Vec :=
  J.indicator W p.1.1 (triangleConeKernel s α zX T (selectedConeKernel α zX T Q A) p)
lemma PhaseFlowOn.selectedConeKernel_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelInterior T)):ContinuousOn (selectedConeKernel F.flow zX T Q A) (coneKernelInterior T):=by
  have hcut:ContinuousOn (fun p=>stateCutoff T Q (coneCutoffState F.flow zX p))
      (coneKernelInterior T):=by
    intro p hp
    exact ((contDiffAt_stateCutoff T Q (sub_pos.mpr hp.2)
      (by simpa only [coneCutoffState,mem_sphere,dist_zero_right] using hp.1.2.1)).continuousAt).comp_continuousWithinAt
        (F.coneCutoffState_continuousOn zX p hp)
  exact hcut.smul hA
lemma labelConeKernel_selected (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (A:ConeKernelState→Vec) (p:ℝ×Phase):labelConeKernel s α zX T (selectedConeKernel α zX T Q A) p=
      labelSelectedCutoff α zX T Q p • labelConeKernel s α zX T A p:=by
  classical
  by_cases hp:p∈labelBranchDomain α zX T
  · have hj:p∈jointBranchDomain α zX T:=hp
    simp only [labelConeKernel,Set.indicator_of_mem hp,labelSelectedCutoff,Set.indicator_of_mem hj,
      selectedConeKernel,stateCutoff,coneCutoffState,labelKernelState,actualCutoffCoordinates]
    module
  · simp only [labelConeKernel,Set.indicator_of_notMem hp,smul_zero]
lemma selectedConeTriangle_eq_kernel (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (A:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec) (J:Set ℝ):selectedConeTriangle s α zX T Q A W J=
      triangleConeKernel s α zX T (fun p=>J.indicator W p.1.1 (selectedConeKernel α zX T Q A p)):=by
  funext p
  exact (triangleConeKernel_receiver_multiplier s α zX T _ (J.indicator W) p).symm
lemma PhaseFlowOn.selectedConeTriangle_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelInterior T))
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J):Measurable (selectedConeTriangle s F.flow zX T Q A W J) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp
    (((hW.indicator hJ).comp measurable_fst.fst).prodMk
      (F.triangleConeKernel_measurable_interior hs zX (F.selectedConeKernel_continuousOn zX Q hA)))
lemma PhaseFlowOn.selectedConeTriangle_norm_transfer {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelInterior T))
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖J.indicator W (labelReceiverTime F.flow zX T p)
      (labelSelectedCutoff F.flow zX T Q p • labelConeKernel s F.flow zX T A p)‖)=
      ∫⁻p,ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q A W J p‖ ∂trianglePhaseMeasure:=by
  classical
  have hm:=F.selectedConeTriangle_measurable hs zX Q hA hW hJ
  rw [selectedConeTriangle_eq_kernel] at hm ⊢
  rw [F.triangleConeKernel_lintegral_norm_measurable zX hm]
  have ha:=F.selectedConeKernel_continuousOn zX Q hA
  have hmA:Measurable ((coneKernelInterior T).indicator (selectedConeKernel F.flow zX T Q A)) :=
    ha.measurable_piecewise continuousOn_const (measurableSet_coneKernelInterior T)
  have he:=F.labelConeKernel_triangle_norm_localBorel hs hT zX
    (localBorel_clm_apply hmA (hW.indicator hJ))
  simpa only [labelConeKernel_receiver_multiplier,labelConeKernel_selected] using he
def directTriangleDomain (T:ℝ) (J:Set ℝ):Set TrianglePhase :=
 trianglePhaseDomain T ∩ {p | p.1.1∈J}
lemma directTriangle_lintegral_polar {T:ℝ} {J:Set ℝ} (hJ:MeasurableSet J) {g:TrianglePhase → ℝ≥0∞} (hg:Measurable g) (hsupp:∀p,p∉directTriangleDomain T J → g p=0):(∫⁻p,g p ∂trianglePhaseMeasure)= ∫⁻t in Ioo (0:ℝ) T∩J,∫⁻n:Sphere,∫⁻σ in Ioo (0:ℝ) t,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂volume ∂sphereMeasure:=by
  have hm:Measurable (fun z:ConeCoordinate=>∫⁻v:Vec,g (z,v)):=hg.lintegral_prod_right'
  have he:(∫⁻p,g p ∂trianglePhaseMeasure)=
      ∫⁻t:ℝ,∫⁻σ:ℝ,∫⁻n:Sphere,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂sphereMeasure:=by
    rw [trianglePhaseMeasure,lintegral_prod _ hg.aemeasurable,lintegral_prod _ hm.aemeasurable]
    apply lintegral_congr
    intro t
    exact lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [he,←lintegral_indicator (measurableSet_Ioo.inter hJ)]
  apply lintegral_congr
  intro t
  by_cases ht:t∈Ioo 0 T∩J
  · rw [indicator_of_mem ht]
    have hh:(∫⁻σ:ℝ,∫⁻n:Sphere,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂sphereMeasure)=
        ∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,∫⁻v:Vec,g ((t,σ,n),v) ∂volume ∂sphereMeasure:=by
      rw [←lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro σ
      by_cases hσ:σ∈Ioo 0 t
      · rw [indicator_of_mem hσ]
      · rw [indicator_of_notMem hσ]
        have hz (n:Sphere) (v:Vec):g ((t,σ,n),v)=0 :=
          hsupp _ (fun hp=>hσ hp.1.2)
        simp only [hz,lintegral_zero]
    rw [hh]
    exact lintegral_lintegral_swap
      ((hm.comp (measurable_const.prodMk measurable_id)).aemeasurable)
  · rw [indicator_of_notMem ht]
    have hz (σ:ℝ) (n:Sphere) (v:Vec):g ((t,σ,n),v)=0 :=
      hsupp _ (fun hp=>ht ⟨hp.1.1,hp.2⟩)
    simp only [hz,lintegral_zero]
def remainderConeKernel (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀) (p:ConeKernelState):Vec :=
  normalisedRemainder (p.1.1-p.1.2) (velocity (zX p.1.1).2)
    (velocity p.2.2.2) p.2.1 (receiverAcceleration zX p.1.1)
def selectedMultiplierBulkDensity (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (W:ℝ→Vec→L[ℝ]Vec) (p:ℝ×Phase):ℝ≥0∞ :=
  ENNReal.ofReal ‖W (labelReceiverTime α zX T p) (actualLabelCutoffCost s α zX T Q p)‖ +
  ENNReal.ofReal ‖W (labelReceiverTime α zX T p)
    (labelSelectedCutoff α zX T Q p • actualLabelRemainder s α zX T p)‖
def selectedMultiplierWeightDensity (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (W:ℝ→Vec→L[ℝ]Vec) (p:ℝ×Phase):ℝ≥0∞ :=
  ENNReal.ofReal ‖W (labelReceiverTime α zX T p)
    (labelWeight α zX T Q (deriv ψ) p • actualLabelRatePrimitive s α zX T p)‖
def selectedMultiplierMovingDensity (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (W' : ℝ→Vec→L[ℝ]Vec) (p:ℝ×Phase):ℝ≥0∞ :=
  ENNReal.ofReal ‖W' (labelReceiverTime α zX T p)
    (labelWeight α zX T Q ψ p • actualLabelRatePrimitive s α zX T p)‖
lemma selectedMultiplierCosts_norm_le (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (W W' : ℝ→Vec→L[ℝ]Vec) (p:ℝ×Phase):ENNReal.ofReal ‖selectedMultiplierCosts s α zX T Q ψ W W' p‖ ≤
      selectedMultiplierWeightDensity s α zX T Q ψ W p +
      ENNReal.ofReal |ψ (labelReceiverTime α zX T p)| *
        selectedMultiplierBulkDensity s α zX T Q W p +
      selectedMultiplierMovingDensity s α zX T Q ψ W' p:=by
  let τ:=labelReceiverTime α zX T p
  have he:selectedMultiplierCosts s α zX T Q ψ W W' p =
      W τ (labelWeight α zX T Q (deriv ψ) p • actualLabelRatePrimitive s α zX T p) +
      (ψ τ • W τ (actualLabelCutoffCost s α zX T Q p) +
       ψ τ • W τ (labelSelectedCutoff α zX T Q p • actualLabelRemainder s α zX T p)) +
      W' τ (labelWeight α zX T Q ψ p • actualLabelRatePrimitive s α zX T p):=by
    simp only [selectedMultiplierCosts,selectedLabelCosts,map_add,map_smul,
      labelWeight,mul_smul,add_assoc,τ]
  rw [he]
  have hn (x y:Vec):ENNReal.ofReal ‖x+y‖ ≤ ENNReal.ofReal ‖x‖+ENNReal.ofReal ‖y‖:=by
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  dsimp only [selectedMultiplierWeightDensity,selectedMultiplierMovingDensity]
  apply (hn _ _).trans
  apply add_le_add _ le_rfl
  apply (hn _ _).trans
  apply add_le_add le_rfl
  apply (hn _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,ENNReal.ofReal_mul (abs_nonneg _),
    selectedMultiplierBulkDensity,mul_add,τ,le_refl]
lemma measurable_vec_clm_apply {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω→Vec→L[ℝ]Vec} {f : Ω→Vec} (hW:Measurable W) (hf:Measurable f):Measurable (fun p=>W p (f p)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hW.prodMk hf)
lemma PhaseFlowOn.selectedMultiplierBulkDensity_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {W:ℝ→Vec→L[ℝ]Vec}
    (hW:Measurable (fun p:ℝ×Phase=>W (labelReceiverTime F.flow zX T p))):Measurable (selectedMultiplierBulkDensity s F.flow zX T Q W):=by
  have hWt:=hW
  exact ((measurable_vec_clm_apply hWt (F.actualLabelCutoffCost_measurable hs zX Q)).norm.ennreal_ofReal).add
    ((measurable_vec_clm_apply hWt ((F.selectedCutoff_measurable zX Q).smul
      (F.actualLabelRemainder_measurable hs zX))).norm.ennreal_ofReal)
lemma PhaseFlowOn.selectedMultiplierWeightDensity_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) {W:ℝ→Vec→L[ℝ]Vec}
    (hW:Measurable (fun p:ℝ×Phase=>W (labelReceiverTime F.flow zX T p))):Measurable (selectedMultiplierWeightDensity s F.flow zX T Q ψ W):=by
  exact ((measurable_vec_clm_apply hW
    ((F.labelWeight_measurable zX Q (measurable_deriv ψ)).smul
      (F.actualLabelRatePrimitive_measurable hs zX))).norm.ennreal_ofReal)
lemma PhaseFlowOn.selectedMultiplierCosts_integral_bound {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {ψ : ℝ→ℝ} (hψ : Measurable ψ)
    {W W' : ℝ→Vec→L[ℝ]Vec}
    (hW:Measurable (fun p:ℝ×Phase=>W (labelReceiverTime F.flow zX T p))):ENNReal.ofReal ‖∫p,selectedMultiplierCosts s F.flow zX T Q ψ W W' p‖ ≤
      (∫⁻p,selectedMultiplierWeightDensity s F.flow zX T Q ψ W p) +
      (∫⁻p,ENNReal.ofReal |ψ (labelReceiverTime F.flow zX T p)| *
        selectedMultiplierBulkDensity s F.flow zX T Q W p) +
      ∫⁻p,selectedMultiplierMovingDensity s F.flow zX T Q ψ W' p:=by
  have hm₁:=F.selectedMultiplierWeightDensity_measurable hs zX Q ψ hW
  have hm₂ : Measurable (fun p:ℝ×Phase =>
      ENNReal.ofReal |ψ (labelReceiverTime F.flow zX T p)| *
        selectedMultiplierBulkDensity s F.flow zX T Q W p):=by
    convert ((hψ.comp (F.labelReceiverTime_measurable zX)).norm.ennreal_ofReal).mul
        (F.selectedMultiplierBulkDensity_measurable hs zX Q hW) using 1
    funext p
    simp only [Pi.mul_apply,Function.comp_apply,Real.norm_eq_abs]
  have hm₁₂ : Measurable (fun p:ℝ×Phase =>
      selectedMultiplierWeightDensity s F.flow zX T Q ψ W p +
      ENNReal.ofReal |ψ (labelReceiverTime F.flow zX T p)| *
        selectedMultiplierBulkDensity s F.flow zX T Q W p):=hm₁.add hm₂
  calc
    _ ≤ ∫⁻p,ENNReal.ofReal ‖selectedMultiplierCosts s F.flow zX T Q ψ W W' p‖:=by
      simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm
        (selectedMultiplierCosts s F.flow zX T Q ψ W W')
    _ ≤ ∫⁻p,selectedMultiplierWeightDensity s F.flow zX T Q ψ W p +
      ENNReal.ofReal |ψ (labelReceiverTime F.flow zX T p)| *
        selectedMultiplierBulkDensity s F.flow zX T Q W p +
      selectedMultiplierMovingDensity s F.flow zX T Q ψ W' p :=
        lintegral_mono (selectedMultiplierCosts_norm_le s F.flow zX T Q ψ W W')
    _ = _:=by rw [lintegral_add_left hm₁₂,lintegral_add_left hm₁]
lemma PhaseFlowOn.measurable_labelConeKernel_localBorel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:Measurable ((coneKernelInterior T).indicator A)):Measurable (labelConeKernel s F.flow zX T A):=by
  rw [←F.labelConeKernel_interior_indicator zX A,F.labelConeKernel_eq_pullback hs zX]
  exact F.measurable_phaseTimePullback (F.measurable_arrivalConeKernel_borel hs zX hA)
lemma PhaseFlowOn.partialCutoffLabelCost_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {H:ConeKernelState→CutoffState}
    (hH:ContinuousOn H (coneKernelInterior T)):Measurable (partialCutoffLabelCost s F.flow zX T Q (H ∘ labelKernelState F.flow zX T)):=by
  classical
  rw [F.partialCutoffLabelCost_eq_normalised zX Q H]
  exact F.measurable_labelConeKernel_localBorel hs zX
    ((F.normalisedPartialCutoff_continuousOn zX Q hH).measurable_piecewise
      continuousOn_const (measurableSet_coneKernelInterior T))
lemma PhaseFlowOn.cutoff_label_integral_split {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖W (labelReceiverTime F.flow zX T p)
      (actualLabelCutoffCost s F.flow zX T Q p)‖)≤
    (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖W (labelReceiverTime F.flow zX T p)
      (partialCutoffLabelCost s F.flow zX T Q
        (fun p=>cutoffSourceTangent (lorentzField s.E s.B (p.1,F.flow p.2 p.1)).2) p)‖)+
    (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖W (labelReceiverTime F.flow zX T p)
      (partialCutoffLabelCost s F.flow zX T Q
        (fun p=>cutoffGeometryTangent (branchTime F.flow zX p.2 T p.1-p.1) (branchRate F.flow zX p.2 T p.1)
          (velocity (zX (branchTime F.flow zX p.2 T p.1)).2) (velocity (F.flow p.2 p.1).2)
          (branchDirection F.flow zX p.2 T p.1)) p)‖)+
    (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖W (labelReceiverTime F.flow zX T p)
      (partialCutoffLabelCost s F.flow zX T Q
        (fun p=>cutoffReceiverTangent (branchRate F.flow zX p.2 T p.1)
          (zX.force (branchTime F.flow zX p.2 T p.1))) p)‖):=by
  have hWt:=hW.comp (F.labelReceiverTime_measurable zX)
  have hm (H:ConeKernelState→CutoffState) (hH:ContinuousOn H (coneKernelInterior T)) :=
    (measurable_vec_clm_apply hWt (F.partialCutoffLabelCost_measurable hs zX Q hH)).norm.ennreal_ofReal
  have hs':=hm _ (F.coneSourceCutoffTangent_continuousOn hs zX)
  have hg':=hm _ (F.coneGeometryCutoffTangent_continuousOn hs zX)
  have hr':=hm _ (F.coneReceiverCutoffTangent_continuousOn hs zX)
  rw [coneSourceCutoffTangent_pullback] at hs'
  rw [coneGeometryCutoffTangent_pullback] at hg'
  rw [coneReceiverCutoffTangent_pullback] at hr'
  simp only [Function.comp_apply] at hs' hg' hr'
  rw [←lintegral_add_left hs' _,←lintegral_add_right _ hr']
  apply lintegral_mono
  intro p
  dsimp only
  rw [actualLabelCutoffCost_split,map_add,map_add]
  have hn (x y:Vec):ENNReal.ofReal ‖x+y‖≤ ENNReal.ofReal ‖x‖+ENNReal.ofReal ‖y‖:=by
    rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
  exact (hn _ _).trans (add_le_add (hn _ _) le_rfl)
lemma selectedDyadicCutoff_compl {ι : Type*} [Fintype ι] {x : ι→ℝ}
    (hp:∀i,0<x i) (h1:∀i,x i≤1) (Q:Set (ι→ℕ)):selectedDyadicCutoff Qᶜ x=1-selectedDyadicCutoff Q x:=by
  classical
  obtain ⟨N,hN,he⟩:=dyadicMultiFactor_curve_locally_finite
    (g:=fun i (_t:ℝ)=>x i) (t:=0) (fun _=>continuousAt_const) hp
  have hQ:=(selectedDyadicCutoff_local_box he Q).eq_of_nhds
  have hQc:=(selectedDyadicCutoff_local_box he Qᶜ).eq_of_nhds
  change selectedDyadicCutoff Q x=∑k∈selectedDyadicBox N Q,dyadicMultiFactor k x at hQ
  change selectedDyadicCutoff Qᶜ x=∑k∈selectedDyadicBox N Qᶜ,dyadicMultiFactor k x at hQc
  rw [hQ,hQc,selectedDyadicBox_compl]
  apply eq_sub_iff_add_eq.mpr
  have hs:selectedDyadicBox N Q ⊆ dyadicBox ι N:=Finset.filter_subset _ _
  rw [Finset.sum_sdiff hs]
  exact sum_dyadicMultiFactor_eq_one N x h1 hN
lemma PhaseFlowOn.labelCutoff_compl_smul {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    (A:ConeKernelState→Vec) (p:ℝ×Phase):labelSelectedCutoff F.flow zX T Qᶜ p • labelConeKernel s F.flow zX T A p=
      (1-labelSelectedCutoff F.flow zX T Q p) • labelConeKernel s F.flow zX T A p:=by
  classical
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have ht:=F.branch_time_mem zX p.2 hp.1 hp.2
    have hr:0<branchTime F.flow zX p.2 T p.1-p.1:=sub_pos.mpr ht.1
    have hrT:branchTime F.flow zX p.2 T p.1-p.1≤ max 1 T:=by
      have hσ:=hp.1.1.1
      linarith only [ht.2,hσ,le_max_right (1:ℝ) T]
    have hn:=F.branchDirection_norm zX p.2 hp.1 hp.2
    have hj:p∈jointBranchDomain F.flow zX T:=hp
    simp only [labelSelectedCutoff,Set.indicator_of_mem hj,actualCutoffCoordinates]
    rw [selectedDyadicCutoff_compl (physicalCutoffCoordinates_pos hn hr)
      (physicalCutoffCoordinates_le_one hn hrT)]
  · simp only [labelConeKernel,Set.indicator_of_notMem hp,smul_zero]
def transportOnlyConeKernel (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (p:ConeKernelState):Vec :=
  normalisedSignedForce (p.1.1-p.1.2) (velocity (zX p.1.1).2)
    (velocity p.2.2.2) p.2.1 0
def sourceOnlyConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (p:ConeKernelState):Vec :=
  sourceForceConeKernel s α zX p-transportOnlyConeKernel α zX p
lemma forceSourceKernel_zero (r:ℝ) (n a v:Vec):forceSourceKernel r n a v 0=0:=by
  simp [forceSourceKernel,sourceNumerator,dot,receiverQ]
lemma normalised_transport_flux {r:ℝ} (n W v:Vec) (hr:r≠0) (hn : ‖n‖=1):(1-dot n (velocity W)) • normalisedSignedForce r (velocity W) (velocity v) n 0=
      r^2 • forceTransportKernel r n (velocity W) v:=by
  rw [normalisedSignedForce_flux _ _ _ _ hr hn (cone_denom_pos W n hn).ne',
    forceSourceKernel_zero,add_zero]
lemma normalised_source_flux {r:ℝ} (n W v b:Vec) (hr:r≠0) (hn : ‖n‖=1):(1-dot n (velocity W)) •
      (normalisedSignedForce r (velocity W) (velocity v) n b-
       normalisedSignedForce r (velocity W) (velocity v) n 0)=
      r^2 • forceSourceKernel r n (velocity W) v b:=by
  rw [smul_sub,normalisedSignedForce_flux _ _ _ _ hr hn (cone_denom_pos W n hn).ne',
    normalised_transport_flux n W v hr hn,smul_add,add_sub_cancel_left]
lemma PhaseFlowOn.transportOnlyConeKernel_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):ContinuousOn (transportOnlyConeKernel F.flow zX) (coneKernelDomain T):=by
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2)
      (coneKernelDomain T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn
        (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd)
  have hu:Continuous (fun p:ConeKernelState=>velocity p.2.2.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd
  refine continuousOn_normalisedSignedForce (continuous_fst.fst.sub continuous_fst.snd).continuousOn
    ha hu.continuousOn continuous_snd.fst.continuousOn continuousOn_const ?_ ?_
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
lemma PhaseFlowOn.sourceOnlyConeKernel_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):ContinuousOn (sourceOnlyConeKernel s F.flow zX) (coneKernelDomain T) :=
  (F.normalised_source_force_continuousOn hs zX).sub (F.transportOnlyConeKernel_continuousOn zX)
lemma labelConeKernel_add (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (A B:ConeKernelState→Vec) (p:ℝ×Phase):labelConeKernel s α zX T (fun q=>A q+B q) p=
      labelConeKernel s α zX T A p+labelConeKernel s α zX T B p:=by
  classical
  by_cases hp:p∈labelBranchDomain α zX T
  · simp only [labelConeKernel,Set.indicator_of_mem hp,smul_add]
  · simp only [labelConeKernel,Set.indicator_of_notMem hp,add_zero]
lemma triangleConeKernel_transport {s:Solution} {α : Phase→ℝ→Phase} {zX : ℝ → Phase} {T:ℝ}
    {p:TrianglePhase} (hp:p∈trianglePhaseDomain T):triangleConeKernel s α zX T (transportOnlyConeKernel α zX) p=
      (p.1.1-p.1.2.1)^2 • (s.f (p.1.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)) •
        forceTransportKernel (p.1.1-p.1.2.1) p.1.2.2.1 (velocity (zX p.1.1).2) p.2):=by
  simp only [triangleConeKernel,Set.indicator_of_mem hp,transportOnlyConeKernel,triangleKernelState]
  rw [smul_comm,normalised_transport_flux _ _ _ (sub_pos.mpr hp.2.2).ne' (sphere_norm _),smul_comm]
lemma triangleConeKernel_source {s:Solution} {α : Phase→ℝ→Phase} {zX : ℝ → Phase} {T:ℝ}
    {p:TrianglePhase} (hp:p∈trianglePhaseDomain T):triangleConeKernel s α zX T (sourceOnlyConeKernel s α zX) p=
      (p.1.1-p.1.2.1)^2 • (s.f (p.1.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)) •
        forceSourceKernel (p.1.1-p.1.2.1) p.1.2.2.1 (velocity (zX p.1.1).2) p.2
          (sourceAcceleration s (p.1.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))):=by
  simp only [triangleConeKernel,Set.indicator_of_mem hp,sourceOnlyConeKernel,sourceForceConeKernel,
    transportOnlyConeKernel,triangleKernelState]
  rw [smul_comm,normalised_source_flux _ _ _ _ (sub_pos.mpr hp.2.2).ne' (sphere_norm _),smul_comm]
lemma PhaseFlowOn.unselected_force_norm_split {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    (W:ℝ→Vec→L[ℝ]Vec) (J:Set ℝ) (p:ℝ×Phase):ENNReal.ofReal ‖J.indicator W (labelReceiverTime F.flow zX T p)
      ((1-labelSelectedCutoff F.flow zX T Q p) • actualLabelSignedForce s F.flow zX T p)‖≤
      ENNReal.ofReal ‖J.indicator W (labelReceiverTime F.flow zX T p)
        (labelSelectedCutoff F.flow zX T Qᶜ p • labelConeKernel s F.flow zX T (transportOnlyConeKernel F.flow zX) p)‖+
      ENNReal.ofReal ‖J.indicator W (labelReceiverTime F.flow zX T p)
        (labelSelectedCutoff F.flow zX T Qᶜ p • labelConeKernel s F.flow zX T (sourceOnlyConeKernel s F.flow zX) p)‖:=by
  rw [F.actualLabelSignedForce_eq_normalised zX,←F.labelCutoff_compl_smul zX Q]
  have he:sourceForceConeKernel s F.flow zX=
      fun q=>transportOnlyConeKernel F.flow zX q+sourceOnlyConeKernel s F.flow zX q:=by
    funext q
    dsimp only [sourceOnlyConeKernel]
    abel
  rw [he,labelConeKernel_add,smul_add,map_add,←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
lemma PhaseFlowOn.unselected_force_label_integral_split {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J):(∫⁻p:ℝ×Phase,ENNReal.ofReal ‖J.indicator W (labelReceiverTime F.flow zX T p)
      ((1-labelSelectedCutoff F.flow zX T Q p) • actualLabelSignedForce s F.flow zX T p)‖)≤
    (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖J.indicator W (labelReceiverTime F.flow zX T p)
      (labelSelectedCutoff F.flow zX T Qᶜ p • labelConeKernel s F.flow zX T (transportOnlyConeKernel F.flow zX) p)‖)+
    (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖J.indicator W (labelReceiverTime F.flow zX T p)
      (labelSelectedCutoff F.flow zX T Qᶜ p • labelConeKernel s F.flow zX T (sourceOnlyConeKernel s F.flow zX) p)‖):=by
  apply (lintegral_mono (F.unselected_force_norm_split zX Q W J)).trans_eq
  apply lintegral_add_left
  exact ((continuous_fst.clm_apply continuous_snd).measurable.comp
    (((hW.indicator hJ).comp (F.labelReceiverTime_measurable zX)).prodMk
      ((F.selectedCutoff_measurable zX Qᶜ).smul
        (F.measurable_labelConeKernel hs zX (F.transportOnlyConeKernel_continuousOn zX))))).norm.ennreal_ofReal
lemma labelConeKernel_const_smul (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T c:ℝ) (A:ConeKernelState→Vec) (p:ℝ×Phase):labelConeKernel s α zX T (fun x=>c • A x) p=c • labelConeKernel s α zX T A p:=by
  by_cases hp:p∈labelBranchDomain α zX T
  · simp only [labelConeKernel,indicator_of_mem hp]
    simp only [smul_smul]
    congr 1
    ring
  · simp only [labelConeKernel,indicator_of_notMem hp,smul_zero]
lemma PhaseFlowOn.selected_weight_cost_bound {s:Solution} {T I D a b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T)
    (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ)) (hI:0<I) (hD:0≤ D)
    {ψ : ℝ→ℝ} (hψd:∀t∈Icc a b,|deriv ψ t|≤ D/I)
    (hψout:∀t∉Icc a b,deriv ψ t=0):(∫⁻p:ℝ×Phase,selectedMultiplierWeightDensity s F.flow zX T Q ψ
      (fun _=>ContinuousLinearMap.id ℝ Vec) p)≤
      ENNReal.ofReal D*(∫⁻p,ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q
        (fun p=>I⁻¹ • normalisedRatePrimitive F.flow zX p)
        (fun _=>ContinuousLinearMap.id ℝ Vec) (Icc a b) p‖ ∂trianglePhaseMeasure):=by
  have ht:=F.selectedConeTriangle_norm_transfer (J:=Icc a b)
    (A:=fun p=>I⁻¹ • normalisedRatePrimitive F.flow zX p)
    hs hT zX Q ((continuousOn_const:ContinuousOn (fun _:ConeKernelState=>I⁻¹) (coneKernelInterior T)).smul
      ((F.normalisedRatePrimitive_continuousOn zX).mono inter_subset_left))
    (W:=fun _=>ContinuousLinearMap.id ℝ Vec) measurable_const measurableSet_Icc
  rw [←ht,←lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top)]
  apply lintegral_mono
  intro p
  let τ:=labelReceiverTime F.flow zX T p
  by_cases hp : τ∈Icc a b
  · simp only [selectedMultiplierWeightDensity,ContinuousLinearMap.id_apply,
      labelWeight,←smul_smul,norm_smul,Real.norm_eq_abs]
    rw [indicator_of_mem hp,ContinuousLinearMap.id_apply,labelConeKernel_const_smul,
      ←F.actualLabelRatePrimitive_eq s zX,smul_comm (labelSelectedCutoff F.flow zX T Q p),
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hI),
      ENNReal.ofReal_mul (inv_nonneg.mpr hI.le)]
    rw [ENNReal.ofReal_mul (abs_nonneg _)]
    apply (mul_le_mul' (ENNReal.ofReal_le_ofReal (hψd τ hp)) le_rfl).trans_eq
    rw [div_eq_mul_inv,ENNReal.ofReal_mul hD,mul_assoc,norm_smul,Real.norm_eq_abs]
  · have hz:=hψout τ hp
    change deriv ψ (labelReceiverTime F.flow zX T p)=0 at hz
    simp only [selectedMultiplierWeightDensity,labelWeight,hz,zero_mul,zero_smul,
      ContinuousLinearMap.id_apply,norm_zero,ENNReal.ofReal_zero]
    exact bot_le
lemma selected_bulk_weight_le (s : Solution) (α : Phase → ℝ → Phase) {T : ℝ} (zX : ReceiverCurve T)
    (Q : Set (Fin 4 → ℕ)) {a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : ∀ t, |ψ t| ≤ 1) (hout : ∀ t ∉ Icc a b, ψ t = 0) (p : ℝ × Phase) :
    ENNReal.ofReal |ψ (labelReceiverTime α zX T p)| *
      selectedMultiplierBulkDensity s α zX T Q (fun _ => ContinuousLinearMap.id ℝ Vec) p ≤
    selectedMultiplierBulkDensity s α zX T Q
      ((Icc a b).indicator (fun _ => ContinuousLinearMap.id ℝ Vec)) p := by
  by_cases hp : labelReceiverTime α zX T p ∈ Icc a b
  · simp only [selectedMultiplierBulkDensity, indicator_of_mem hp, ContinuousLinearMap.id_apply]
    have hb : ENNReal.ofReal |ψ (labelReceiverTime α zX T p)| ≤ 1 := by
      simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_le_ofReal (hψ (labelReceiverTime α zX T p)))
    exact (mul_le_mul' hb le_rfl).trans_eq (one_mul _)
  · rw [hout _ hp, abs_zero, ENNReal.ofReal_zero, zero_mul]
    exact bot_le
lemma bounded_supported_test_mass {a b T:ℝ} {ψ : ℝ→ℝ}
    (hab:a≤ b) (hψ : Continuous ψ) (hψ1:∀t,|ψ t|≤1)
    (hout:∀t∉Icc a b,ψ t=0):(∫t in Ioo (0:ℝ) T,|ψ t|)≤ b-a:=by
  have hs:tsupport ψ⊆Icc a b:=by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra hn
    exact ht (hout t hn)
  have hc:HasCompactSupport ψ:=isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ) hs
  have hi:Integrable ψ:=hψ.integrable_of_hasCompactSupport hc
  have hone:Integrable ((Icc a b).indicator (fun _:ℝ=>(1:ℝ))) :=
    (integrableOn_const (measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
  calc
    _≤∫t:ℝ,|ψ t|:=setIntegral_le_integral hi.norm (ae_of_all _ (fun t=>abs_nonneg _))
    _≤∫t:ℝ,(Icc a b).indicator (fun _:ℝ=>(1:ℝ)) t:=by
      apply integral_mono hi.norm hone
      intro t
      by_cases ht:t∈Icc a b
      · rw [indicator_of_mem ht]; exact hψ1 t
      · simp [indicator_of_notMem ht,hout t ht]
    _=b-a:=by rw [integral_indicator measurableSet_Icc,integral_const]; simp [hab]
lemma ofReal_norm_three_add (u v w:Vec):ENNReal.ofReal ‖u+v+w‖≤ ENNReal.ofReal ‖u‖+ENNReal.ofReal ‖v‖+ENNReal.ofReal ‖w‖:=by
  rw [←ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),
    ←ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
end
end OAI.RVM

namespace OMA.Leaf_H4_H1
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

lemma dyadicFactor_eq_st (m : ℕ) (x : ℝ) :
    Real.smoothTransition (2 ^ (m + 1) * x - 1) - Real.smoothTransition (2 ^ m * x - 1) =
      OAI.RVM.dyadicFactor m x := by
  simp only [OAI.RVM.dyadicFactor, OAI.RVM.dyadicBump, OAI.RVM.dyadicCut]
  rw [pow_succ', mul_assoc]
  ring

lemma sc_eq_stateCutoff_set (T : ℝ) (S : Set (Fin 4 → ℕ)) :
    (fun (z : ℝ × Vec × Vec × Vec) =>
      ∑' k : Fin 4 → ℕ,
        S.indicator (fun k =>
          ∏ i : Fin 4,
            let c₁ := fun m => Real.smoothTransition (2 ^ m *
              ![(OAI.RVM.q z.2.2.1)⁻¹,
                Real.sqrt ((1 - ⟪z.2.1, OAI.RVM.velocity z.2.2.1⟫) / 2),
                Real.sqrt ((1 - ⟪z.2.1, OAI.RVM.velocity z.2.2.2⟫) / 2),
                z.1 / max 1 T] i - 1)
            c₁ (k i + 1) - c₁ (k i)) k) =
      OAI.RVM.stateCutoff T S := by
  funext ⟨r, n, p, u⟩
  dsimp only [OAI.RVM.stateCutoff, OAI.RVM.selectedDyadicCutoff,
    OAI.RVM.dyadicMultiFactor, OAI.RVM.physicalCutoffCoordinates]
  congr 1; ext k
  by_cases hk : k ∈ S
  · simp only [Set.indicator_of_mem hk]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dyadicFactor_eq_st]
    fin_cases i <;> simp [OAI.RVM.dot_eq_inner, one_div]
  · simp only [Set.indicator_of_notMem hk]

lemma triangle_lintegral_eq_iterated_Ioo {T : ℝ} {J : Set ℝ} (hJ : MeasurableSet J)
    {g : OAI.RVM.TrianglePhase → ℝ≥0∞} (hg : Measurable g)
    (hsupp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T J → g p = 0) :
    (∫⁻ p, g p ∂OAI.RVM.trianglePhaseMeasure) =
      ∫⁻ t in Ioo (0 : ℝ) T ∩ J, ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ n : OAI.RVM.Sphere,
        ∫⁻ v : Vec, g ((t, u, n), v) ∂volume ∂OAI.RVM.sphereMeasure ∂volume ∂volume := by
  rw [OAI.RVM.directTriangle_lintegral_polar hJ hg hsupp]
  apply setLIntegral_congr_fun (measurableSet_Ioo.inter hJ)
  intro t _
  have hm_cone : Measurable (fun z : OAI.RVM.ConeCoordinate => ∫⁻ v : Vec, g (z, v)) :=
    hg.lintegral_prod_right' (ν := (volume : Measure Vec))
  have hm_inner : Measurable (fun z : OAI.RVM.Sphere × ℝ => ∫⁻ v : Vec, g ((t, z.2, z.1), v)) :=
    hm_cone.comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))
  exact lintegral_lintegral_swap hm_inner.aemeasurable

lemma selectedConeTriangle_eq_sc_smul {s : OAI.RVM.Solution} {α : Phase → ℝ → Phase}
    {zX : ℝ → Phase} {T : ℝ} (S : Set (Fin 4 → ℕ)) (A : OAI.RVM.ConeKernelState → Vec)
    {J : Set ℝ} {p : OAI.RVM.TrianglePhase} (ht : p.1.1 ∈ J)
    (hp : p ∈ OAI.RVM.trianglePhaseDomain T) :
    OAI.RVM.selectedConeTriangle s α zX T S A (fun _ => ContinuousLinearMap.id ℝ Vec) J p =
      OAI.RVM.stateCutoff T S (p.1.1 - p.1.2.1, p.1.2.2.1, p.2, (zX p.1.1).2) •
        OAI.RVM.triangleConeKernel s α zX T A p := by
  simp only [OAI.RVM.selectedConeTriangle, Set.indicator_of_mem ht,
    ContinuousLinearMap.id_apply, OAI.RVM.triangleConeKernel, Set.indicator_of_mem hp,
    OAI.RVM.selectedConeKernel, OAI.RVM.coneCutoffState, OAI.RVM.triangleKernelState]
  rw [smul_comm (s.f _), smul_comm (1 - OAI.RVM.dot _ _)]

lemma partialCutoffTriangle_eq_fderiv_smul {s : OAI.RVM.Solution} {α : Phase → ℝ → Phase}
    {zX : ℝ → Phase} {T : ℝ} (Q : Set (Fin 4 → ℕ))
    (H : OAI.RVM.ConeKernelState → OAI.RVM.CutoffState)
    {J : Set ℝ} {p : OAI.RVM.TrianglePhase} (ht : p.1.1 ∈ J)
    (hp : p ∈ OAI.RVM.trianglePhaseDomain T) :
    OAI.RVM.partialCutoffTriangle s α zX T Q H (fun _ => ContinuousLinearMap.id ℝ Vec) J p =
      let r := p.1.1 - p.1.2.1
      let l := OAI.RVM.velocity (zX p.1.1).2
      let u' := OAI.RVM.velocity p.2
      let k := 1 - OAI.RVM.dot p.1.2.2.1 u'
      let Δ := 1 - OAI.RVM.dot p.1.2.2.1 l
      (s.f (p.1.2.1, ((zX p.1.1).1 - r • p.1.2.2.1, p.2)) * (Δ * r / k) *
        fderiv ℝ (OAI.RVM.stateCutoff T Q) (r, p.1.2.2.1, p.2, (zX p.1.1).2)
          (H (OAI.RVM.triangleKernelState α zX p))) •
        OAI.RVM.signedPrimitive l u' p.1.2.2.1 := by
  have hpJ : p ∈ {q : OAI.RVM.TrianglePhase | q.1.1 ∈ J} := ht
  simp only [OAI.RVM.partialCutoffTriangle, Set.indicator_of_mem hpJ,
    ContinuousLinearMap.id_apply, OAI.RVM.triangleConeKernel, Set.indicator_of_mem hp,
    OAI.RVM.normalisedPartialCutoff, OAI.RVM.normalisedPrimitive,
    OAI.RVM.coneCutoffState, OAI.RVM.triangleKernelState, smul_smul]
  congr 1
  ring

lemma tri_rate_pointwise {s : OAI.RVM.Solution} {α : Phase → ℝ → Phase}
    {T : ℝ} {zX : OAI.RVM.ReceiverCurve T} (Q : Set (Fin 4 → ℕ))
    {D I : ℝ} (hD : 0 ≤ D) (hI : 0 < I) {a b t u : ℝ} {n : OAI.RVM.Sphere} {p : Vec}
    (ht : t ∈ Ioo 0 T ∩ Icc a b) (hu : u ∈ Ioo 0 t)
    (hf_nn : 0 ≤ s.f (u, ((zX t).1 - (t - u) • n.1, p))) :
    ENNReal.ofReal D * ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s α zX T Q
      (fun q => I⁻¹ • OAI.RVM.normalisedRatePrimitive α zX q)
      (fun _ => ContinuousLinearMap.id ℝ Vec) (Icc a b) ((t, u, n), p)‖ =
    let r := t - u; let y := (zX t).1 - r • n.1; let l := OAI.RVM.velocity (zX t).2
    let u' := OAI.RVM.velocity p; let Δ := 1 - ⟪n.1, l⟫
    let z := (r, n.1, p, (zX t).2); let sp := u' - ((1 - ⟪l, u'⟫) / Δ) • n.1
    ENNReal.ofReal (s.f (u, (y, p)) * (D * |OAI.RVM.stateCutoff T Q z| * (r / I) * ‖sp‖)) := by
  have hp_dom : ((t, u, n), p) ∈ OAI.RVM.trianglePhaseDomain T := ⟨ht.1, hu⟩
  have hr_pos : 0 < t - u := sub_pos.mpr hu.2
  have hk_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p) :=
    OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)
  have hΔ_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2) :=
    OAI.RVM.cone_denom_pos (zX t).2 n.1 (OAI.RVM.sphere_norm n)
  rw [← ENNReal.ofReal_mul hD, selectedConeTriangle_eq_sc_smul Q _ ht.2 hp_dom]
  simp only [OAI.RVM.triangleConeKernel, Set.indicator_of_mem hp_dom,
    OAI.RVM.triangleKernelState, OAI.RVM.normalisedRatePrimitive,
    OAI.RVM.normalisedPrimitive, OAI.RVM.signedPrimitive,
    norm_smul, Real.norm_eq_abs,
    abs_of_pos hΔ_pos, abs_of_nonneg hf_nn, abs_of_pos (inv_pos.mpr hI),
    abs_of_pos (div_pos hk_pos hΔ_pos), abs_of_pos (div_pos hr_pos hk_pos)]
  simp only [OAI.RVM.dot_eq_inner] at hk_pos hΔ_pos ⊢
  congr 1
  field_simp [hI.ne', hk_pos.ne', hΔ_pos.ne']
  try ring

lemma tri_remainder_pointwise {s : OAI.RVM.Solution} {α : Phase → ℝ → Phase}
    {T : ℝ} {zX : OAI.RVM.ReceiverCurve T} (Q : Set (Fin 4 → ℕ))
    {a b t u : ℝ} {n : OAI.RVM.Sphere} {p : Vec}
    (ht : t ∈ Ioo 0 T ∩ Icc a b) (hu : u ∈ Ioo 0 t)
    (hf_nn : 0 ≤ s.f (u, ((zX t).1 - (t - u) • n.1, p))) :
    ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s α zX T Q
      (OAI.RVM.remainderConeKernel s α zX)
      (fun _ => ContinuousLinearMap.id ℝ Vec) (Icc a b) ((t, u, n), p)‖ =
    let r := t - u; let y := (zX t).1 - r • n.1; let l := OAI.RVM.velocity (zX t).2
    let u' := OAI.RVM.velocity p; let Δ := 1 - ⟪n.1, l⟫
    let z := (r, n.1, p, (zX t).2); let sp := u' - ((1 - ⟪l, u'⟫) / Δ) • n.1
    ENNReal.ofReal (s.f (u, (y, p)) * (|OAI.RVM.stateCutoff T Q z| *
      ‖((1 - ⟪l, u'⟫) / Δ) • (((1 - ⟪l, l⟫) / Δ) • n.1 - l) +
        (r * ⟪fderiv ℝ OAI.RVM.velocity (zX t).2 (zX.force t), sp⟫ / Δ) • n.1‖)) := by
  have hp_dom : ((t, u, n), p) ∈ OAI.RVM.trianglePhaseDomain T := ⟨ht.1, hu⟩
  have hΔ_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2) :=
    OAI.RVM.cone_denom_pos (zX t).2 n.1 (OAI.RVM.sphere_norm n)
  rw [selectedConeTriangle_eq_sc_smul Q _ ht.2 hp_dom]
  simp only [OAI.RVM.triangleConeKernel, Set.indicator_of_mem hp_dom,
    OAI.RVM.triangleKernelState, OAI.RVM.remainderConeKernel,
    OAI.RVM.receiverAcceleration, OAI.RVM.normalisedRemainder, OAI.RVM.signedPrimitive]
  rw [smul_comm (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) (s.f _),
    smul_add (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)),
    smul_smul (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)),
    smul_smul (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2))]
  have h1 : (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) *
      ((1 - OAI.RVM.dot (OAI.RVM.velocity (zX t).2) (OAI.RVM.velocity p)) /
        (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) ^ 2) =
      (1 - OAI.RVM.dot (OAI.RVM.velocity (zX t).2) (OAI.RVM.velocity p)) /
        (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) := by
    field_simp [hΔ_pos.ne']
  have h2 : (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) *
      ((t - u) * OAI.RVM.dot (fderiv ℝ OAI.RVM.velocity (zX t).2 (zX.force t))
        (OAI.RVM.velocity p - ((1 - OAI.RVM.dot (OAI.RVM.velocity (zX t).2) (OAI.RVM.velocity p)) /
          (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2))) • n.1) /
        (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) ^ 2) =
      (t - u) * OAI.RVM.dot (fderiv ℝ OAI.RVM.velocity (zX t).2 (zX.force t))
        (OAI.RVM.velocity p - ((1 - OAI.RVM.dot (OAI.RVM.velocity (zX t).2) (OAI.RVM.velocity p)) /
          (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2))) • n.1) /
        (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) := by
    field_simp [hΔ_pos.ne']
  rw [h1, h2]
  simp only [OAI.RVM.dot_eq_inner, norm_smul, Real.norm_eq_abs, abs_of_nonneg hf_nn]
  congr 1; ring

lemma cone_fiber_pointwise (s : OAI.RVM.Solution) (α : Phase → ℝ → Phase)
    {T : ℝ} (zX : OAI.RVM.ReceiverCurve T) (t u : ℝ) (n : OAI.RVM.Sphere) (p : Vec) :
    let r := t - u; let y := (zX t).1 - r • n.1
    let l := OAI.RVM.velocity (zX t).2; let u' := OAI.RVM.velocity p
    let m := n.1 - u'; let k := 1 - ⟪n.1, u'⟫
    let b := fderiv ℝ OAI.RVM.velocity p (s.E (u, y) + cross u' (s.B (u, y)))
    let h := (OAI.RVM.q p * k)⁻¹ ^ 2 • m + (r / k ^ 2) • (⟪n.1, b⟫ • m - k • b)
    (1 - OAI.RVM.dot n.1 l) •
      (s.f (u, (y, p)) • OAI.RVM.sourceForceConeKernel s α zX ((t, u), (n.1, (y, p)))) =
    s.f (u, (y, p)) • ((1 - ⟪n.1, l⟫) • h + ⟪l, h⟫ • n.1) := by
  have hΔ : 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2) ≠ 0 :=
    (OAI.RVM.cone_denom_pos (zX t).2 n.1 (OAI.RVM.sphere_norm n)).ne'
  have hk : 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p) ≠ 0 :=
    (OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)).ne'
  have hq : OAI.RVM.q p ≠ 0 := (OAI.RVM.q_pos p).ne'
  dsimp only [OAI.RVM.sourceForceConeKernel, OAI.RVM.normalisedSignedForce,
    OAI.RVM.receiverQ, OAI.RVM.normalisedElectricKernel, OAI.RVM.sourceAcceleration]
  rw [smul_comm (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) (s.f _)]
  congr 1
  rw [smul_smul, mul_div_cancel₀ _ hΔ]
  let ek := ((1 - OAI.RVM.dot (OAI.RVM.velocity p) (OAI.RVM.velocity p)) /
      (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) ^ 3) • (n.1 - OAI.RVM.velocity p) +
    ((t - u) / (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) ^ 3) •
      (OAI.RVM.dot n.1 (fderiv ℝ OAI.RVM.velocity p
        (s.E (u, (zX t).1 - (t - u) • n.1) + cross (OAI.RVM.velocity p) (s.B (u, (zX t).1 - (t - u) • n.1)))) •
          (n.1 - OAI.RVM.velocity p) -
        (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) •
          fderiv ℝ OAI.RVM.velocity p
            (s.E (u, (zX t).1 - (t - u) • n.1) + cross (OAI.RVM.velocity p) (s.B (u, (zX t).1 - (t - u) • n.1))))
  change (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) •
    ((1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)) • ek +
      OAI.RVM.dot (OAI.RVM.velocity (zX t).2) ek • n.1) = _
  rw [smul_add,
    smul_comm (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p))
      (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (zX t).2)),
    smul_smul (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p))
      (OAI.RVM.dot (OAI.RVM.velocity (zX t).2) ek),
    ← OAI.RVM.dot_smul_right]
  suffices hek : (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) • ek =
      (OAI.RVM.q p * (1 - ⟪n.1, OAI.RVM.velocity p⟫))⁻¹ ^ 2 • (n.1 - OAI.RVM.velocity p) +
      ((t - u) / (1 - ⟪n.1, OAI.RVM.velocity p⟫) ^ 2) •
        (⟪n.1, fderiv ℝ OAI.RVM.velocity p
          (s.E (u, (zX t).1 - (t - u) • n.1) + cross (OAI.RVM.velocity p) (s.B (u, (zX t).1 - (t - u) • n.1)))⟫ •
            (n.1 - OAI.RVM.velocity p) -
          (1 - ⟪n.1, OAI.RVM.velocity p⟫) •
            fderiv ℝ OAI.RVM.velocity p
              (s.E (u, (zX t).1 - (t - u) • n.1) + cross (OAI.RVM.velocity p) (s.B (u, (zX t).1 - (t - u) • n.1)))) by
    rw [hek, OAI.RVM.dot_eq_inner, OAI.RVM.dot_eq_inner]
  dsimp only [ek]
  rw [smul_add, smul_smul, smul_smul, OAI.RVM.velocity_self p]
  have h1 : (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) *
      ((1 - (1 - (OAI.RVM.q p)⁻¹ ^ 2)) / (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) ^ 3) =
      (OAI.RVM.q p * (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)))⁻¹ ^ 2 := by
    field_simp [hk, hq]; ring
  have h2 : (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) *
      ((t - u) / (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) ^ 3) =
      (t - u) / (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p)) ^ 2 := by
    field_simp [hk]
  rw [h1, h2]
  simp only [OAI.RVM.dot_eq_inner, rvm_cross_eq]

set_option maxHeartbeats 2400000 in
lemma leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  intro g D hg_sm hg_cp hg_nn hD s q v d μ e c
  obtain ⟨Ci, hCi, hinit⟩ := OAI.RVM.selectedInitialKernel_integrable_bound hg_sm.continuous hg_cp hg_nn
  refine ⟨Ci, hCi, ?_⟩
  intro f E B T G Z K hTpos J F_lor R hG hfEB hK_c hsurZ
    a b I habJ hab hI0 hba ψ l_lip hψ hψ1 hout hψd hdout hψT sc Tri Q
  have ha0 : 0 ≤ a := (habJ ⟨le_rfl, hab⟩).1
  have hbT : b ≤ T := (habJ ⟨hab, le_rfl⟩).2
  obtain ⟨hf_sm, hE_sm, hB_sm⟩ := split_contDiff_fEB hfEB
  have hE2 : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ univ) := hE_sm.of_le (by decide)
  have hB2 : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ univ) := hB_sm.of_le (by decide)
  obtain ⟨F⟩ := OAI.RVM.exists_phaseFlowOn hTpos hE2 hB2
  have hFG := mk_flow_eqOn hTpos.le hE2 hB2 F G (fun y => (hG y).1) (fun y t ht => ((hG y).2 t ht).2)
  let s_sol : OAI.RVM.Solution := ⟨f, E, B, 0⟩
  have htp := mk_transportPrefix (V := 0) hg_cp hg_nn hTpos.le hf_sm hE_sm hB_sm F G hFG
    (fun y t ht => ((hG y).2 t ht).1) (fun y t ht => ((hG y).2 t ht).2)
    (fun t ht => (hsurZ t ht).1)
  have hep : OAI.RVM.EnergyPrefix s_sol T := ⟨htp, le_rfl⟩
  let zX := mk_receiverCurve Z K hK_c (fun t ht => (hsurZ t ht).2)
  have hscQ : sc Q = OAI.RVM.stateCutoff T Q := sc_eq_stateCutoff_set T Q
  have hscQc : sc Qᶜ = OAI.RVM.stateCutoff T Qᶜ := sc_eq_stateCutoff_set T Qᶜ

  -- Step A: Ur integral equals label signed force integral!
  have hUr_eq : (∫ t in Ioo 0 T, ψ t • ∫ n, (∫ u in Ioo 0 t, ∫ p : Vec,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
      let m := n.1 - u'; let k := d n.1 u'; let b := fderiv ℝ v p (F_lor (u, y, p))
      let h := (q p * k)⁻¹ ^ 2 • m + (r / k ^ 2) • (⟪n.1, b⟫ • m - k • b)
      f (u, y, p) • (d n.1 l • h + ⟪l, h⟫ • n.1)) ∂μ) =
      ∫ p, ψ (OAI.RVM.labelReceiverTime F.flow zX T p) •
        OAI.RVM.actualLabelSignedForce s_sol F.flow zX T p := by
    let W_ψ : ℝ → Vec →L[ℝ] Vec := fun t => ψ t • ContinuousLinearMap.id ℝ Vec
    have hW_ψ : ContinuousOn W_ψ (Icc 0 T) := (hψ.continuous.smul continuous_const).continuousOn
    let A := OAI.RVM.sourceForceConeKernel s_sol F.flow zX
    have hA : ContinuousOn A (OAI.RVM.coneKernelDomain T) :=
      F.normalised_source_force_continuousOn hep zX
    let B_k : OAI.RVM.ConeKernelState → Vec := fun q_st => W_ψ q_st.1.1 (A q_st)
    have hB_k : ContinuousOn B_k (OAI.RVM.coneKernelDomain T) :=
      (hW_ψ.comp continuous_fst.fst.continuousOn (fun _ hp => hp.1.1)).clm_apply hA
    have hlabel : (fun p => ψ (OAI.RVM.labelReceiverTime F.flow zX T p) •
        OAI.RVM.actualLabelSignedForce s_sol F.flow zX T p) =
        OAI.RVM.labelConeKernel s_sol F.flow zX T B_k := by
      funext p
      change W_ψ (OAI.RVM.labelReceiverTime F.flow zX T p)
        (OAI.RVM.actualLabelSignedForce s_sol F.flow zX T p) = _
      rw [OAI.RVM.PhaseFlowOn.actualLabelSignedForce_eq_normalised (s := s_sol) F zX]
      exact (OAI.RVM.labelConeKernel_receiver_multiplier s_sol F.flow zX T A W_ψ p).symm
    symm
    rw [hlabel, F.labelConeKernel_triangle_integral hep hTpos.le zX hB_k]
    dsimp only [B_k]
    rw [F.triangleConeKernel_multiplier_fiber hep hTpos.le zX hA hW_ψ,
      ← integral_indicator measurableSet_Ioo]
    have hg := F.triangleConeKernel_integrable hep hTpos.le zX hA
    have hi : Integrable (fun z : OAI.RVM.ConeCoordinate =>
        ∫ p_v : Vec, OAI.RVM.triangleConeKernel s_sol F.flow zX T A (z, p_v))
      (volume.prod (volume.prod OAI.RVM.sphereMeasure)) := hg.integral_prod_left
    apply integral_congr_ae
    filter_upwards [hi.prod_right_ae] with t ht
    by_cases htT : t ∈ Ioo 0 T
    · rw [Set.indicator_of_mem htT, OAI.RVM.PhaseFlowOn.triangleConeKernel_fiber_sphere (s := s_sol) F zX A htT ht]
      simp only [W_ψ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
      congr 1
      apply integral_congr_ae; refine ae_of_all _ fun n => ?_
      apply setIntegral_congr_fun measurableSet_Ioo; intro u _; dsimp only
      rw [← integral_smul]
      congr 1; funext p
      exact cone_fiber_pointwise s_sol F.flow zX t u n p
    · rw [Set.indicator_of_notMem htT]
      have hz : ∀ p_rs : ℝ × OAI.RVM.Sphere, ∀ p_v : Vec,
          OAI.RVM.triangleConeKernel s_sol F.flow zX T A ((t, p_rs), p_v) = 0 := by
        intro p_rs p_v
        have hp : ((t, p_rs), p_v) ∉ OAI.RVM.trianglePhaseDomain T := fun hp => htT hp.1
        simp only [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hp]
      simp only [hz, integral_zero, map_zero]

  -- Step B: Split label integral into unselected + initial + costs!
  let Id : ℝ → Vec →L[ℝ] Vec := fun _ => ContinuousLinearMap.id ℝ Vec
  have hId_m : Measurable Id := measurable_const
  rw [hUr_eq, F.split_label_force_integral hep hTpos.le zX Q hψ (fun t _ => hψ1 t) hψT]
  refine (OAI.RVM.ofReal_norm_three_add _ _ _).trans ?_

  -- B1: Initial term <= e (Ci * T * I)
  have hf0_eq : (fun z => s_sol.f (0, z)) = g :=
    funext fun y => by simpa [(hG y).1] using ((hG y).2 0 ⟨le_rfl, hTpos.le⟩).1
  have h_init : e ‖∫ z : Phase, OAI.RVM.selectedInitialKernel F.flow zX T
      (fun z => s_sol.f (0, z)) Q ψ Id z‖ ≤ e (Ci * T * I) := by
    rw [hf0_eq]
    have hi := (hinit E B T F zX Q ψ Id 1 hTpos.le zero_le_one hψ.continuous.continuousOn
      continuous_const.continuousOn (fun _ _ => ContinuousLinearMap.norm_id_le)).2
    rw [mul_one] at hi
    have hmass := (OAI.RVM.bounded_supported_test_mass hab hψ.continuous hψ1 hout (T := T)).trans hba
    exact ENNReal.ofReal_le_ofReal (hi.trans (mul_le_mul_of_nonneg_left hmass (mul_nonneg hCi hTpos.le)))

  -- B2: Unselected term <= Tri Q 0 + Tri Q 1
  have h_unsel : e ‖∫ p, OAI.RVM.unselectedLabelSignedForce s_sol F.flow zX T Q ψ p‖ ≤
      Tri Q 0 + Tri Q 1 := by
    have hn : ENNReal.ofReal ‖∫ p, OAI.RVM.unselectedLabelSignedForce s_sol F.flow zX T Q ψ p‖ ≤
        ∫⁻ p, ENNReal.ofReal ‖OAI.RVM.unselectedLabelSignedForce s_sol F.flow zX T Q ψ p‖ := by
      simpa only [ofReal_norm] using
        (enorm_integral_le_lintegral_enorm (f := OAI.RVM.unselectedLabelSignedForce s_sol F.flow zX T Q ψ))
    have hpt : ∀ p, ENNReal.ofReal ‖OAI.RVM.unselectedLabelSignedForce s_sol F.flow zX T Q ψ p‖ ≤
        ENNReal.ofReal ‖(Icc a b).indicator Id (OAI.RVM.labelReceiverTime F.flow zX T p)
          ((1 - OAI.RVM.labelSelectedCutoff F.flow zX T Q p) •
            OAI.RVM.actualLabelSignedForce s_sol F.flow zX T p)‖ := by
      intro p
      by_cases hp : OAI.RVM.labelReceiverTime F.flow zX T p ∈ Icc a b
      · rw [Set.indicator_of_mem hp]
        dsimp only [OAI.RVM.unselectedLabelSignedForce, Id, ContinuousLinearMap.id_apply]
        rw [smul_comm, norm_smul, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (norm_nonneg _) (hψ1 _)))
      · simp [OAI.RVM.unselectedLabelSignedForce, hout _ hp]
    have hsplit := F.unselected_force_label_integral_split hep zX Q (J := Icc a b) hId_m measurableSet_Icc
    rw [F.selectedConeTriangle_norm_transfer hep hTpos.le zX Qᶜ
          ((F.transportOnlyConeKernel_continuousOn zX).mono inter_subset_left) hId_m measurableSet_Icc,
        F.selectedConeTriangle_norm_transfer hep hTpos.le zX Qᶜ
          ((F.sourceOnlyConeKernel_continuousOn hep zX).mono inter_subset_left) hId_m measurableSet_Icc] at hsplit
    refine (hn.trans ((lintegral_mono hpt).trans hsplit)).trans (le_of_eq ?_)
    congr 1
    · -- Tri Q 0 (transport)
      let gt0 : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Qᶜ
          (OAI.RVM.transportOnlyConeKernel F.flow zX) Id (Icc a b) p‖
      have hgt0_m : Measurable gt0 :=
        (F.selectedConeTriangle_measurable hep zX Qᶜ
          ((F.transportOnlyConeKernel_continuousOn zX).mono inter_subset_left) hId_m measurableSet_Icc).norm.ennreal_ofReal
      have hgt0_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → gt0 p = 0 := by
        intro p hp; dsimp only [gt0, OAI.RVM.selectedConeTriangle]
        by_cases ht : p.1.1 ∈ Icc a b
        · have hd : p ∉ OAI.RVM.trianglePhaseDomain T := fun h => hp ⟨h, ht⟩
          simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hd]
        · simp [Set.indicator_of_notMem ht]
      change (∫⁻ p, gt0 p ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 0
      dsimp only [Tri, c, Matrix.cons_val_zero]
      rw [triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hgt0_m hgt0_supp]
      refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      refine lintegral_congr fun n => lintegral_congr fun p => ?_
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
      have hp_dom : ((t, u, n), p) ∈ OAI.RVM.trianglePhaseDomain T := ⟨ht.1, hu⟩
      have hr_pos : 0 < t - u := sub_pos.mpr hu.2
      have hf_nn : 0 ≤ f (u, (Z t).1 - (t - u) • n.1, p) := htp.nonnegative u huT _
      have hq_pos : 0 < OAI.RVM.q p := OAI.RVM.q_pos p
      have hk_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p) :=
        OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)
      dsimp only [gt0, e]
      rw [selectedConeTriangle_eq_sc_smul Qᶜ _ ht.2 hp_dom,
        OAI.RVM.triangleConeKernel_transport hp_dom, ← hscQc]
      have hq_eq : q = OAI.RVM.q := rfl
      have hv_eq : v = OAI.RVM.velocity := rfl
      rw [hq_eq, hv_eq]
      dsimp only [OAI.RVM.forceTransportKernel, OAI.RVM.receiverQ, zX, mk_receiverCurve, s_sol, d]
      simp only [OAI.RVM.dot_eq_inner] at hk_pos ⊢
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (t - u)), abs_of_nonneg hf_nn,
        abs_of_pos (inv_pos.mpr (mul_pos (mul_pos (sq_pos_of_pos hr_pos) (sq_pos_of_pos hq_pos)) (sq_pos_of_pos hk_pos)))]
      congr 1; field_simp [hr_pos.ne', hq_pos.ne', hk_pos.ne']
    · -- Tri Q 1 (source)
      let gt1 : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Qᶜ
          (OAI.RVM.sourceOnlyConeKernel s_sol F.flow zX) Id (Icc a b) p‖
      have hgt1_m : Measurable gt1 :=
        (F.selectedConeTriangle_measurable hep zX Qᶜ
          ((F.sourceOnlyConeKernel_continuousOn hep zX).mono inter_subset_left) hId_m measurableSet_Icc).norm.ennreal_ofReal
      have hgt1_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → gt1 p = 0 := by
        intro p hp; dsimp only [gt1, OAI.RVM.selectedConeTriangle]
        by_cases ht : p.1.1 ∈ Icc a b
        · have hd : p ∉ OAI.RVM.trianglePhaseDomain T := fun h => hp ⟨h, ht⟩
          simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hd]
        · simp [Set.indicator_of_notMem ht]
      change (∫⁻ p, gt1 p ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 1
      dsimp only [Tri, c, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hgt1_m hgt1_supp]
      refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      refine lintegral_congr fun n => lintegral_congr fun p => ?_
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
      have hp_dom : ((t, u, n), p) ∈ OAI.RVM.trianglePhaseDomain T := ⟨ht.1, hu⟩
      have hr_pos : 0 < t - u := sub_pos.mpr hu.2
      have hf_nn : 0 ≤ f (u, (Z t).1 - (t - u) • n.1, p) := htp.nonnegative u huT _
      have hk_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p) :=
        OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)
      dsimp only [gt1, e]
      rw [selectedConeTriangle_eq_sc_smul Qᶜ _ ht.2 hp_dom,
        OAI.RVM.triangleConeKernel_source hp_dom, ← hscQc]
      dsimp only [OAI.RVM.forceSourceKernel, OAI.RVM.receiverQ, OAI.RVM.sourceNumerator,
        OAI.RVM.sourceAcceleration, zX, mk_receiverCurve, F_lor, s_sol, d]
      have hv_eq : v = OAI.RVM.velocity := rfl
      rw [hv_eq]
      simp only [OAI.RVM.dot_eq_inner, rvm_cross_eq] at hk_pos ⊢
      simp only [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (t - u)), abs_of_nonneg hf_nn,
        abs_of_pos (inv_pos.mpr (mul_pos hr_pos (sq_pos_of_pos hk_pos)))]
      congr 1; field_simp [hr_pos.ne', hk_pos.ne']

  -- B3: Selected costs <= Tri Q 2 + Tri Q 3 + Tri Q 4 + Tri Q 5 + Tri Q 6
  have h_costs : e ‖∫ p, OAI.RVM.selectedLabelCosts s_sol F.flow zX T Q ψ p‖ ≤
      Tri Q 2 + Tri Q 3 + Tri Q 4 + Tri Q 5 + Tri Q 6 := by
    have hcost_eq : OAI.RVM.selectedLabelCosts s_sol F.flow zX T Q ψ =
        OAI.RVM.selectedMultiplierCosts s_sol F.flow zX T Q ψ Id (fun _ => 0) := by
      funext p
      simp [OAI.RVM.selectedMultiplierCosts, Id]
    rw [hcost_eq]
    have hc := F.selectedMultiplierCosts_integral_bound hep zX Q hψ.continuous.measurable
      (W := Id) (W' := fun _ => 0) measurable_const
    have hz : (∫⁻ p : ℝ × Phase, OAI.RVM.selectedMultiplierMovingDensity s_sol F.flow zX T Q ψ (fun _ => 0) p) = 0 := by
      simp [OAI.RVM.selectedMultiplierMovingDensity]
    rw [hz, add_zero] at hc
    have hwc := F.selected_weight_cost_bound hep hTpos.le zX Q hI0 hD hψd hdout
    have hbl := lintegral_mono (μ := (volume : Measure (ℝ × OAI.RVM.Phase)))
      (OAI.RVM.selected_bulk_weight_le s_sol F.flow zX Q hψ1 hout)
    let V_ind := (Icc a b).indicator Id
    have hV_m : Measurable V_ind := hId_m.indicator measurableSet_Icc
    have hmeas := (OAI.RVM.measurable_vec_clm_apply (hV_m.comp (F.labelReceiverTime_measurable zX))
      (F.actualLabelCutoffCost_measurable hep zX Q)).norm.ennreal_ofReal
    change Measurable (fun x => ENNReal.ofReal ‖V_ind (OAI.RVM.labelReceiverTime F.flow zX T x)
      (OAI.RVM.actualLabelCutoffCost s_sol F.flow zX T Q x)‖) at hmeas
    have hbulk_split : (∫⁻ p : ℝ × Phase, OAI.RVM.selectedMultiplierBulkDensity s_sol F.flow zX T Q V_ind p) ≤
        (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q
          (OAI.RVM.coneSourceCutoffTangent s_sol F.flow zX) Id (Icc a b) p‖ ∂OAI.RVM.trianglePhaseMeasure) +
        (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q
          (OAI.RVM.coneGeometryCutoffTangent s_sol F.flow zX) Id (Icc a b) p‖ ∂OAI.RVM.trianglePhaseMeasure) +
        (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q
          (OAI.RVM.coneReceiverCutoffTangent s_sol F.flow zX) Id (Icc a b) p‖ ∂OAI.RVM.trianglePhaseMeasure) +
        (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Q
          (OAI.RVM.remainderConeKernel s_sol F.flow zX) Id (Icc a b) p‖ ∂OAI.RVM.trianglePhaseMeasure) := by
      simp only [OAI.RVM.selectedMultiplierBulkDensity]
      rw [lintegral_add_left hmeas]
      refine add_le_add ?_ ?_
      · have hcut := F.cutoff_label_integral_split hep zX Q hV_m
        have hts := F.partialCutoffLabelCost_triangle (J := Icc a b) hep hTpos.le zX Q
          (F.coneSourceCutoffTangent_continuousOn hep zX) hId_m measurableSet_Icc
        have htg := F.partialCutoffLabelCost_triangle (J := Icc a b) hep hTpos.le zX Q
          (F.coneGeometryCutoffTangent_continuousOn hep zX) hId_m measurableSet_Icc
        have htr := F.partialCutoffLabelCost_triangle (J := Icc a b) hep hTpos.le zX Q
          (F.coneReceiverCutoffTangent_continuousOn hep zX) hId_m measurableSet_Icc
        rw [OAI.RVM.coneSourceCutoffTangent_pullback] at hts
        rw [OAI.RVM.coneGeometryCutoffTangent_pullback] at htg
        rw [OAI.RVM.coneReceiverCutoffTangent_pullback] at htr
        dsimp only [V_ind] at hcut
        rw [hts, htg, htr] at hcut
        exact hcut
      · rw [OAI.RVM.PhaseFlowOn.actualLabelRemainder_eq_normalised (s := s_sol) F zX]
        have hrem := F.selectedConeTriangle_norm_transfer (J := Icc a b)
          (A := OAI.RVM.remainderConeKernel s_sol F.flow zX) hep hTpos.le zX Q
          ((F.normalised_remainder_continuousOn hep zX).mono inter_subset_left) hId_m measurableSet_Icc
        exact hrem.le

    refine (hc.trans (add_le_add hwc (hbl.trans hbulk_split))).trans (le_of_eq ?_)
    -- Equate each of the 5 triangle integrals to Tri Q 2..6!
    have hpct_tri : ∀ (H : OAI.RVM.ConeKernelState → OAI.RVM.CutoffState)
        (hH : ContinuousOn H (OAI.RVM.coneKernelInterior T))
        (H_red : ℝ → ℝ → OAI.RVM.Sphere → Vec → OAI.RVM.CutoffState)
        (hH_eq : ∀ t ∈ Ioo 0 T ∩ Icc a b, ∀ u ∈ Ioo 0 t, ∀ (n : OAI.RVM.Sphere) (p : Vec),
          H (OAI.RVM.triangleKernelState F.flow zX ((t, u, n), p)) = H_red t u n p),
        (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q H Id (Icc a b) p‖
          ∂OAI.RVM.trianglePhaseMeasure) =
        ∫⁻ t in Ioo 0 T ∩ c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
          let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
          let k := d n.1 u'; let Δ := d n.1 l; let z := (r, n.1, p, (Z t).2)
          let sp := u' - (d l u' / Δ) • n.1; let κ := Δ * r / k * ‖sp‖
          e (f (u, y, p) * (κ * |fderiv ℝ (sc Q) z (H_red t u n p)|))) ∂μ := by
      intro H hH H_red hH_eq
      let gp : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q H Id (Icc a b) p‖
      have hgp_m : Measurable gp :=
        (F.partialCutoffTriangle_measurable hep zX Q hH hId_m measurableSet_Icc).norm.ennreal_ofReal
      have hgp_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → gp p = 0 := by
        intro p hp; dsimp only [gp, OAI.RVM.partialCutoffTriangle]
        by_cases ht : p.1.1 ∈ Icc a b
        · have hd : p ∉ OAI.RVM.trianglePhaseDomain T := fun h => hp ⟨h, ht⟩
          simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hd]
        · simp
          exact fun ha1 hb1 => False.elim (ht ⟨ha1, hb1⟩)
      change (∫⁻ p, gp p ∂OAI.RVM.trianglePhaseMeasure) = _
      dsimp only [c]
      rw [triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hgp_m hgp_supp]
      refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      refine lintegral_congr fun n => lintegral_congr fun p => ?_
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
      have hp_dom : ((t, u, n), p) ∈ OAI.RVM.trianglePhaseDomain T := ⟨ht.1, hu⟩
      have hr_pos : 0 < t - u := sub_pos.mpr hu.2
      have hf_nn : 0 ≤ f (u, (Z t).1 - (t - u) • n.1, p) := htp.nonnegative u huT _
      have hk_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p) :=
        OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)
      have hΔ_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (Z t).2) :=
        OAI.RVM.cone_denom_pos (Z t).2 n.1 (OAI.RVM.sphere_norm n)
      dsimp only [gp, e]
      rw [partialCutoffTriangle_eq_fderiv_smul Q H ht.2 hp_dom, hH_eq t ht u hu n p, hscQ]
      have hv_eq : v = OAI.RVM.velocity := rfl
      rw [hv_eq]
      dsimp only [zX, mk_receiverCurve, s_sol, OAI.RVM.signedPrimitive, d]
      simp only [OAI.RVM.dot_eq_inner] at hk_pos hΔ_pos ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg hf_nn (div_nonneg (mul_nonneg hΔ_pos.le hr_pos.le) hk_pos.le))]
      congr 1; ring

    have htri2 : ENNReal.ofReal D * (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Q
        (fun q => I⁻¹ • OAI.RVM.normalisedRatePrimitive F.flow zX q) Id (Icc a b) p‖
        ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 2 := by
      let gt2 : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Q
          (fun q => I⁻¹ • OAI.RVM.normalisedRatePrimitive F.flow zX q) Id (Icc a b) p‖
      have hA2 : ContinuousOn (fun q => I⁻¹ • OAI.RVM.normalisedRatePrimitive F.flow zX q)
          (OAI.RVM.coneKernelInterior T) :=
        (continuousOn_const : ContinuousOn (fun _ : OAI.RVM.ConeKernelState => I⁻¹)
          (OAI.RVM.coneKernelInterior T)).smul ((F.normalisedRatePrimitive_continuousOn zX).mono inter_subset_left)
      have hgt2_m : Measurable gt2 :=
        (F.selectedConeTriangle_measurable hep zX Q hA2 hId_m measurableSet_Icc).norm.ennreal_ofReal
      have hgt2_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → gt2 p = 0 := by
        intro p hp; dsimp only [gt2, OAI.RVM.selectedConeTriangle]
        by_cases ht : p.1.1 ∈ Icc a b
        · have hd : p ∉ OAI.RVM.trianglePhaseDomain T := fun h => hp ⟨h, ht⟩
          simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hd]
        · simp [Set.indicator_of_notMem ht]
      change ENNReal.ofReal D * (∫⁻ p, gt2 p ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 2
      dsimp only [Tri, c]
      rw [triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hgt2_m hgt2_supp,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun n => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p => ?_
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
      dsimp only [gt2, Id]
      rw [hscQ]
      exact tri_rate_pointwise (s := s_sol) (α := F.flow) (zX := zX) Q hD hI0 ht hu (htp.nonnegative u huT _)

    have htri3 : (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q
        (OAI.RVM.coneSourceCutoffTangent s_sol F.flow zX) Id (Icc a b) p‖
        ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 3 :=
      hpct_tri (OAI.RVM.coneSourceCutoffTangent s_sol F.flow zX)
        (F.coneSourceCutoffTangent_continuousOn hep zX)
        (fun t u n p => (0, 0, F_lor (u, (Z t).1 - (t - u) • n.1, p), 0))
        (fun _ _ _ _ _ _ => by dsimp only [OAI.RVM.coneSourceCutoffTangent, OAI.RVM.coneCutoffRate, OAI.RVM.triangleKernelState, OAI.RVM.lorentzField, OAI.RVM.lorentzPhase, zX, mk_receiverCurve, F_lor, s_sol, v]; simp only [rvm_cross_eq]; rfl)

    have htri4 : (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q
        (OAI.RVM.coneGeometryCutoffTangent s_sol F.flow zX) Id (Icc a b) p‖
        ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 4 :=
      hpct_tri (OAI.RVM.coneGeometryCutoffTangent s_sol F.flow zX)
        (F.coneGeometryCutoffTangent_continuousOn hep zX)
        (fun t u n p =>
          let r := t - u; let l := v (Z t).2; let u' := v p; let ρ := d n.1 u' / d n.1 l
          (ρ - 1, r⁻¹ • (ρ • (l - n.1) + (n.1 - u')), 0, 0))
        (fun t _ u _ n p => by
          dsimp only [OAI.RVM.coneGeometryCutoffTangent, OAI.RVM.coneCutoffRate,
            OAI.RVM.triangleKernelState, OAI.RVM.coneMotion, zX, mk_receiverCurve, v, d]
          simp only [OAI.RVM.dot_eq_inner, add_sub_assoc]; rfl)

    have htri5 : (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q
        (OAI.RVM.coneReceiverCutoffTangent s_sol F.flow zX) Id (Icc a b) p‖
        ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 5 :=
      hpct_tri (OAI.RVM.coneReceiverCutoffTangent s_sol F.flow zX)
        (F.coneReceiverCutoffTangent_continuousOn hep zX)
        (fun t _ n p => (0, 0, 0, (d n.1 (v p) / d n.1 (v (Z t).2)) • K t))
        (fun t _ _ _ n p => by
          dsimp only [OAI.RVM.coneReceiverCutoffTangent, OAI.RVM.coneCutoffRate,
            OAI.RVM.triangleKernelState, zX, mk_receiverCurve, v, d]
          simp only [OAI.RVM.dot_eq_inner]; rfl)

    have htri6 : (∫⁻ p, ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Q
        (OAI.RVM.remainderConeKernel s_sol F.flow zX) Id (Icc a b) p‖
        ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 6 := by
      let gt6 : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
        ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Q
          (OAI.RVM.remainderConeKernel s_sol F.flow zX) Id (Icc a b) p‖
      have hgt6_m : Measurable gt6 :=
        (F.selectedConeTriangle_measurable hep zX Q
          ((F.normalised_remainder_continuousOn hep zX).mono inter_subset_left) hId_m measurableSet_Icc).norm.ennreal_ofReal
      have hgt6_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → gt6 p = 0 := by
        intro p hp; dsimp only [gt6, OAI.RVM.selectedConeTriangle]
        by_cases ht : p.1.1 ∈ Icc a b
        · have hd : p ∉ OAI.RVM.trianglePhaseDomain T := fun h => hp ⟨h, ht⟩
          simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hd]
        · simp [Set.indicator_of_notMem ht]
      change (∫⁻ p, gt6 p ∂OAI.RVM.trianglePhaseMeasure) = Tri Q 6
      dsimp only [Tri, c]
      rw [triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hgt6_m hgt6_supp]
      refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      refine lintegral_congr fun n => lintegral_congr fun p => ?_
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
      dsimp only [gt6, Id]
      rw [hscQ]
      exact tri_remainder_pointwise (s := s_sol) (α := F.flow) (zX := zX) Q ht hu (htp.nonnegative u huT _)

    rw [htri2, htri3, htri4, htri5, htri6]
    ac_rfl

  have h7_expand : ∑ i : Fin 7, Tri Q i =
      Tri Q 0 + (Tri Q 1 + (Tri Q 2 + (Tri Q 3 + (Tri Q 4 + (Tri Q 5 + Tri Q 6))))) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
  refine (add_le_add (add_le_add h_unsel h_init) h_costs).trans (le_of_eq ?_)
  rw [h7_expand]
  ac_rfl

end
end OMA.Leaf_H4_H1

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := OMA.Leaf_H4_H1.leaf_main
