import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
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
lemma hasDerivAt_dyadicCut_zero_left {x:ℝ} (hx:x≤1):HasDerivAt dyadicCut 0 x:=by
  have hm:IsLocalMax dyadicCut x:=Filter.Eventually.of_forall (fun y=>by
    rw [dyadicCut_one hx]
    exact dyadicCut_le_one y)
  rw [← hm.deriv_eq_zero]
  exact (contDiff_dyadicCut.differentiable (by simp) x).hasDerivAt
lemma hasDerivAt_dyadicCut_zero_right {x:ℝ} (hx:2≤ x):HasDerivAt dyadicCut 0 x:=by
  have hm:IsLocalMin dyadicCut x:=Filter.Eventually.of_forall (fun y=>by
    rw [dyadicCut_zero hx]
    exact dyadicCut_nonneg y)
  rw [← hm.deriv_eq_zero]
  exact (contDiff_dyadicCut.differentiable (by simp) x).hasDerivAt
lemma hasDerivAt_sum_dyadicFactor_zero {x:ℝ} (N:ℕ) (hx:x≤1)
    (hN:2≤(2:ℝ)^N*x):HasDerivAt (fun y=>∑ n∈Finset.range N,dyadicFactor n y) 0 x:=by
  have h:=(hasDerivAt_dyadicCut_zero_left hx).sub
    ((hasDerivAt_dyadicCut_zero_right hN).comp x ((hasDerivAt_id x).const_mul ((2:ℝ)^N)))
  convert h using 1 <;> first | rfl | (simp [sum_dyadicFactor] <;> rfl)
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
lemma differentiableAt_dyadicMultiFactor_curve {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,DifferentiableAt ℝ (g i) t) (n : ι→ℕ):DifferentiableAt ℝ (fun r=>dyadicMultiFactor n (fun i=>g i r)) t:=by
  classical
  exact DifferentiableAt.fun_finsetProd (fun i _ =>
    (contDiff_dyadicFactor (n i)).differentiable (by simp) (g i t) |>.comp t (hg i))
lemma hasDerivAt_sum_dyadicMultiFactor_zero {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,DifferentiableAt ℝ (g i) t)
    (N:ℕ) (hx:∀ i,g i t≤1) (hN:∀ i,2≤(2:ℝ)^N*g i t):HasDerivAt (fun r=>∑ n∈dyadicBox ι N,dyadicMultiFactor n (fun i=>g i r)) 0 t:=by
  classical
  have hd (i : ι):HasDerivAt (fun r=>∑ n∈Finset.range N,dyadicFactor n (g i r)) 0 t:=by
    simpa only [Function.comp_def,zero_mul] using
      (hasDerivAt_sum_dyadicFactor_zero N (hx i) (hN i)).comp t (hg i).hasDerivAt
  have H:=HasDerivAt.fun_finsetProd (u:=Finset.univ) (fun i _=>hd i)
  simpa only [smul_zero,Finset.sum_const_zero,sum_dyadicFactor,← sum_dyadicMultiFactor] using H
lemma selected_dyadic_derivative_cancel {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,DifferentiableAt ℝ (g i) t)
    (N:ℕ) (hx:∀ i,g i t≤1) (hN:∀ i,2≤(2:ℝ)^N*g i t)
    (S:Finset (ι→ℕ)) (hS:S⊆dyadicBox ι N):deriv (fun r=>∑ n∈S,dyadicMultiFactor n (fun i=>g i r)) t =
      -(∑ n∈dyadicBox ι N \ S,deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t):=by
  classical
  have hd:=differentiableAt_dyadicMultiFactor_curve hg
  rw [deriv_fun_sum (fun n _=>hd n)]
  have hall:=(hasDerivAt_sum_dyadicMultiFactor_zero hg N hx hN).deriv
  rw [deriv_fun_sum (fun n _=>hd n)] at hall
  have he:=Finset.sum_sdiff (f:=fun n=>deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t) hS
  rw [hall] at he
  linarith
lemma selected_dyadic_derivative_boundary {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,DifferentiableAt ℝ (g i) t)
    (N:ℕ) (hx:∀ i,g i t≤1) (hN:∀ i,2≤(2:ℝ)^N*g i t)
    (S:Finset (ι→ℕ)) (hS:S⊆dyadicBox ι N)
    (hne:deriv (fun r=>∑ n∈S,dyadicMultiFactor n (fun i=>g i r)) t ≠ 0):(∃ n∈S,0<dyadicMultiFactor n (fun i=>g i t)) ∧
    (∃ n∈dyadicBox ι N \ S,0<dyadicMultiFactor n (fun i=>g i t)):=by
  classical
  have pos_of_ne (U:Finset (ι→ℕ))
      (hu:deriv (fun r=>∑ n∈U,dyadicMultiFactor n (fun i=>g i r)) t≠0):∃ n∈U,0<dyadicMultiFactor n (fun i=>g i t):=by
    by_contra hh
    push Not at hh
    have he:∑ n∈U,dyadicMultiFactor n (fun i=>g i t)=0 :=
      Finset.sum_eq_zero (fun n hn=>le_antisymm (hh n hn) (dyadicMultiFactor_nonneg _ _))
    apply hu
    apply IsLocalMin.deriv_eq_zero
    exact Filter.Eventually.of_forall (fun r=>by
      dsimp only
      rw [he]
      exact Finset.sum_nonneg (fun n _=>dyadicMultiFactor_nonneg _ _))
  refine ⟨pos_of_ne S hne,pos_of_ne (dyadicBox ι N \ S) ?_⟩
  intro he
  apply hne
  rw [selected_dyadic_derivative_cancel hg N hx hN S hS,
    ← deriv_fun_sum (fun n _=>differentiableAt_dyadicMultiFactor_curve hg n),he,neg_zero]
lemma dyadicMultiFactor_positive_bands {ι:Type*} [Fintype ι] {n:ι→ℕ} {x:ι→ℝ} (h:0<dyadicMultiFactor n x):∀ i,DyadicBand (n i) (x i):=by
 classical
 intro i
 apply dyadicFactor_tsupport
 apply subset_tsupport
 intro he
 have hz:dyadicMultiFactor n x=0:=Finset.prod_eq_zero (Finset.mem_univ i) he
 linarith
lemma dyadicMultiFactor_positive_index_comparison {ι : Type*} [Fintype ι]
    {n m : ι→ℕ} {x : ι→ℝ} (hn:0<dyadicMultiFactor n x)
    (hm:0<dyadicMultiFactor m x):∀ i,m i ≤ n i + 2 ∧ n i ≤ m i + 2:=by
  intro i
  exact ⟨dyadicBand_index_le (dyadicMultiFactor_positive_bands hn i)
    (dyadicMultiFactor_positive_bands hm i),dyadicBand_index_le
      (dyadicMultiFactor_positive_bands hm i) (dyadicMultiFactor_positive_bands hn i)⟩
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
def retardedPrimitive (r:ℝ) (a u n:Vec):Vec :=
  (r * (1 - dot n u))⁻¹ • signedPrimitive a u n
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
lemma contDiff_lorentz (E B:Vec) {k:ℕ∞ω}:ContDiff ℝ k (fun v=>E+cross (velocity v) B):=by
 exact contDiff_const.add (contDiff_cross.comp (contDiff_velocity.prodMk contDiff_const))
lemma divergence_lorentz (v E B:Vec):divergence (fun w=>E+cross (velocity w) B) v=0:=by
 have hh (i:Fin 3):spatialPartial (fun w=>(E+cross (velocity w) B) i) v i =
   spatialPartial (fun w=>cross (velocity w) B i) v i:=by
  simp only [PiLp.add_apply,spatialPartial]
  rw [fderiv_const_add]
 simpa only [divergence,hh] using divergence_magnetic_force v B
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
lemma PhaseFlowOn.transport_inverse {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):f (t,z)=f (0,inversePhase F.flow (t,z)):=by
 have hh:=F.transport hf heq ht (inversePhase F.flow (t,z))
 simpa only [F.flow_inversePhase ht] using hh
lemma continuous_dot:Continuous (fun p:Vec × Vec=>dot p.1 p.2):=by
 simp only [dot_eq_inner]
 exact continuous_fst.inner continuous_snd
def velocityProjection (u b:Vec):Vec:=b - dot u b • u
lemma velocityProjection_add (u b c:Vec):velocityProjection u (b+c) = velocityProjection u b + velocityProjection u c:=by
  simp only [velocityProjection,dot_add_right,add_smul]
  module
lemma velocityProjection_norm (u b:Vec) (hu:‖u‖ ≤ 1):‖velocityProjection u b‖ ≤ ‖b‖:=by
 have hsq:‖u‖^2 ≤ 1:=by nlinarith [norm_nonneg u]
 have he:‖velocityProjection u b‖^2 =
   ‖b‖^2 - 2*(dot u b)^2+(dot u b)^2*‖u‖^2:=by
  rw [velocityProjection,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
   mul_pow,sq_abs,inner_smul_right,← dot_eq_inner,dot_comm b u]
  ring
 have hh:=mul_le_mul_of_nonneg_left hsq (sq_nonneg (dot u b))
 nlinarith [norm_nonneg (velocityProjection u b),norm_nonneg b]
lemma velocityProjection_dot_symm (u b n:Vec):dot n (velocityProjection u b) = dot (velocityProjection u n) b:=by
  simp only [velocityProjection,dot_sub_right,dot_sub_left,dot_smul_left,dot_smul_right]
  rw [dot_comm n u]
  ring
lemma norm_velocityProjection_normal (u n:Vec) (hu : ‖u‖ ≤ 1) (hn : ‖n‖=1) :
    ‖velocityProjection u n‖ ≤ Real.sqrt (2*(1-dot n u)):=by
  have hs : ‖u‖^2 ≤ 1:=by nlinarith [norm_nonneg u]
  have hdot:=dot_le_norm n u
  rw [hn,one_mul] at hdot
  have hd:0 ≤ 2*(1-dot n u):=by linarith
  have he : ‖velocityProjection u n‖^2 =
      1-2*(dot n u)^2+(dot n u)^2*‖u‖^2:=by
    rw [velocityProjection,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,inner_smul_right,← dot_eq_inner,dot_comm u n,hn]
    ring
  have hh:=mul_le_mul_of_nonneg_left hs (sq_nonneg (dot n u))
  have hsq:=Real.sq_sqrt hd
  nlinarith [Real.sqrt_nonneg (2*(1-dot n u)),sq_nonneg (1-dot n u)]
lemma abs_dot_le (a b:Vec):|dot a b| ≤ ‖a‖*‖b‖:=by
 rw [dot_eq_inner]
 exact abs_real_inner_le_norm a b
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
lemma selectedDyadicCutoff_derivative_boundary {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ}
    (hg:∀ i,DifferentiableAt ℝ (g i) t) (hp:∀ i,0<g i t)
    (h1:∀ i,g i t≤1) (S:Set (ι→ℕ))
    (hne:deriv (fun r=>selectedDyadicCutoff S (fun i=>g i r)) t≠0):∃ n∈S,∃ m∉S,0<dyadicMultiFactor n (fun i=>g i t) ∧
      0<dyadicMultiFactor m (fun i=>g i t) ∧ ∀ i,m i ≤ n i+2 ∧ n i ≤ m i+2:=by
  classical
  obtain ⟨N,hN,he⟩:=dyadicMultiFactor_curve_locally_finite (fun i=>(hg i).continuousAt) hp
  rw [(selectedDyadicCutoff_local_box he S).deriv_eq] at hne
  obtain ⟨⟨n,hn,hnpos⟩,⟨m,hm,hmpos⟩⟩:=selected_dyadic_derivative_boundary hg N h1 hN
    (selectedDyadicBox N S) (Finset.filter_subset _ _) hne
  have hnS:n∈S:=(Finset.mem_filter.mp hn).2
  have hmS:m∉S:=by
    intro hmS
    exact (Finset.mem_sdiff.mp hm).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hm).1,hmS⟩)
  exact ⟨n,hnS,m,hmS,hnpos,hmpos,dyadicMultiFactor_positive_index_comparison hnpos hmpos⟩
def transverseProjection (w h:Vec):Vec:=velocityProjection (‖w‖⁻¹ • w) h
lemma transverseProjection_norm (w h:Vec) : ‖transverseProjection w h‖≤‖h‖:=by
  apply velocityProjection_norm
  by_cases hw:w=0
  · simp [hw]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
lemma velocityProjection_smul (u h:Vec) (c:ℝ):velocityProjection u (c • h)=c • velocityProjection u h:=by
  simp only [velocityProjection,dot_smul_right,smul_sub,smul_smul]
lemma transverseProjection_velocity (w:Vec):transverseProjection w (velocity w)=0:=by
  by_cases hw:w=0
  · simp [hw,transverseProjection,velocityProjection,velocity,dot]
  · have hn:=norm_ne_zero_iff.mpr hw
    have hq:=(q_pos w).ne'
    ext i
    simp only [transverseProjection,velocityProjection,velocity,dot_smul_left,dot_smul_right,
      dot_self,PiLp.sub_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul]
    field_simp
    ring
def branchDirection (α : Phase → ℝ → Phase) (zX : ℝ → Phase) (zY : Phase) (T s : ℝ) : Vec :=
  let t := branchTime α zX zY T s
  (t-s)⁻¹ • ((zX t).1-(α zY s).1)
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
lemma dot_zero_right_rvm (a:Vec):dot a 0=0:=by simp [dot]
lemma dot_zero_left_rvm (a:Vec):dot 0 a=0:=by simp [dot]
lemma hasDerivAt_norm_nonzero {Y:ℝ → Vec} {u:Vec} {s:ℝ}
    (hY:HasDerivAt Y u s) (h0:Y s≠0):HasDerivAt (fun t=>‖Y t‖) (dot (Y s) u / ‖Y s‖) s:=by
  have hn:=(hY.differentiableAt.norm ℝ h0).hasDerivAt
  have he:=(hn.pow 2).unique hY.norm_sq
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,← dot_eq_inner] at he
  have hr : ‖Y s‖≠0:=norm_ne_zero_iff.mpr h0
  have he' : deriv (fun t=>‖Y t‖) s = dot (Y s) u / ‖Y s‖:=by
    apply (eq_div_iff hr).mpr
    linarith
  rwa [he'] at hn
lemma hasDerivAt_line_rvm (y u:Vec):HasDerivAt (fun s:ℝ=>y+s • u) u 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  change HasDerivAt (fun s:ℝ=>y+s • u) (0+(1:ℝ) • u) 0 at hh
  simpa only [zero_add,one_smul] using hh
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
structure ClosedConeBin where
 (rmin rmax qmin qmax wmin wmax dmin dmax Dmin Dmax emin emax:ℝ)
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
lemma sphere_cap_area {δ:ℝ} (hδ:0≤δ) (a:Vec):sphereMeasure {n:Sphere | ‖n.1-a‖≤δ}≤ENNReal.ofReal (24*δ^2):=by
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
def coneBinMomentumSet (B:ClosedConeBin) (n a:Vec):Set Vec :=
 {v | q v ∈ Icc B.qmin B.qmax ∧ 1-dot n (velocity v) ∈ Icc B.dmin B.dmax ∧
  1-dot a (velocity v) ∈ Icc B.emin B.emax}
lemma measurableSet_coneBinMomentumSet (B:ClosedConeBin) (n a:Vec):MeasurableSet (coneBinMomentumSet B n a):=by
 exact ((measurableSet_Icc.preimage (contDiff_q (k:=0)).continuous.measurable).inter
  ((measurableSet_Icc.preimage (continuous_const.sub (continuous_dot.comp
   (continuous_const.prodMk (contDiff_velocity (k:=0)).continuous))).measurable).inter
   (measurableSet_Icc.preimage (continuous_const.sub (continuous_dot.comp
   (continuous_const.prodMk (contDiff_velocity (k:=0)).continuous))).measurable)))
lemma coneBin_density_small_bound {B:ClosedConeBin} {n a:Vec} {P θ C:ℝ}
    (hn : ‖n‖ ≤ 1) (hP:0 ≤ P) (hθ : 0 ≤ θ) (hC:0 ≤ C)
    (hq:B.qmax ≤ P) (hd:B.dmax ≤ 8*θ^2)
    {g:Vec → ℝ} (hg:∀ v,g v ≤ C):(∫⁻ v in coneBinMomentumSet B n a,ENNReal.ofReal (g v))  ≤
      ENNReal.ofReal (128*C*P^3*θ^2):=by
  have hsub:coneBinMomentumSet B n a⊆{v | q v ≤ P ∧ ‖velocity v-n‖ ≤ 4*θ}:=by
    intro v hv
    refine ⟨hv.1.2.trans hq,?_⟩
    apply norm_sub_le_of_deficit (norm_velocity_lt_one v).le hn (by positivity)
    rw [dot_comm]
    nlinarith [hv.2.1.2]
  convert lintegral_velocity_cap_density hP (by positivity:0 ≤ 4*θ) hC n hg hsub using 1
  congr 1
  ring
def physicalBinDensity (s:Solution) (X V:ℝ → Vec) (B:ClosedConeBin) (t r:ℝ) (n:Sphere):ℝ≥0∞ :=
 ∫⁻ v in coneBinMomentumSet B n.1 (velocity (V t)),
  ENNReal.ofReal (s.f (r,(X t-(t-r) • n.1,v)))
abbrev ConeCoordinate:=ℝ × ℝ × Sphere
def physicalBinBase (V:ℝ → Vec) (B:ClosedConeBin) (J:Set ℝ):Set ConeCoordinate :=
 {z | z.1 ∈ J ∧ z.2.1 ∈ Icc 0 z.1 ∧ z.1-z.2.1 ∈ Icc B.rmin B.rmax ∧
  q (V z.1) ∈ Icc B.wmin B.wmax ∧
  1-dot z.2.2.1 (velocity (V z.1)) ∈ Icc B.Dmin B.Dmax}
def physicalBinMeasure (V:ℝ → Vec) (B:ClosedConeBin) (J:Set ℝ):Measure ConeCoordinate :=
 (volume.prod (volume.prod sphereMeasure)).restrict (physicalBinBase V B J)
lemma measurableSet_physicalBinBase {V:ℝ → Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J):MeasurableSet (physicalBinBase V B J):=by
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
lemma signedPrimitive_decomposition (a u n:Vec) (hD:1-dot n a ≠ 0):signedPrimitive a u n = (u-n)+
      ((1-dot n a-(1-dot a u))/(1-dot n a)) • n:=by
  ext i
  simp only [signedPrimitive,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring
lemma small_deficit_difference {a u n:Vec} {θ φ : ℝ}
    (hn : ‖n‖=1) (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hsmall : θ ≤ φ)
    (hd0:0 ≤ 1-dot n u) (hd:1-dot n u ≤ 8*θ^2)
    (hun : ‖u-n‖ ≤ 4*θ) (han : ‖a-n‖ ≤ 4*φ) :
    |(1-dot a u)-(1-dot n a)| ≤ 24*φ*θ:=by
  have he:(1-dot a u)-(1-dot n a)=(1-dot n u)+dot (a-n) (n-u):=by
    simp only [dot_sub_left,dot_sub_right,dot_self,hn,one_pow,dot_comm a n]
    ring
  rw [he]
  calc
    _ ≤ |1-dot n u|+|dot (a-n) (n-u)|:=abs_add_le _ _
    _ ≤ 8*θ^2+‖a-n‖*‖n-u‖:=by
      gcongr
      · rwa [abs_of_nonneg hd0]
      · rw [dot_eq_inner]
        exact abs_real_inner_le_norm _ _
    _ ≤ 8*θ^2+(4*φ)*(4*θ):=by
      gcongr
      rwa [norm_sub_rev]
    _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_right hsmall hθ]
lemma transverseProjection_add (w h k:Vec):transverseProjection w (h+k)=transverseProjection w h+transverseProjection w k :=
  velocityProjection_add _ _ _
lemma transverseProjection_smul (w h:Vec) (c:ℝ):transverseProjection w (c • h)=c • transverseProjection w h:=velocityProjection_smul _ _ _
lemma transverseProjection_normal_dist (w n:Vec) :
    ‖transverseProjection w n‖ ≤ ‖n-velocity w‖:=by
  have he:transverseProjection w n=transverseProjection w (n-velocity w):=by
    have hh:=transverseProjection_add w (n-velocity w) (velocity w)
    rw [sub_add_cancel,transverseProjection_velocity,add_zero] at hh
    exact hh
  rw [he]
  exact transverseProjection_norm _ _
lemma small_primitive_transverse {w u n:Vec} {θ φ : ℝ}
    (hθ : 0 ≤ θ) (hφ : 0 < φ)
    (hD : φ^2/2 ≤ 1-dot n (velocity w))
    (hun : ‖u-n‖ ≤ 4*θ) (han : ‖velocity w-n‖ ≤ 4*φ)
    (he : |(1-dot (velocity w) u)-(1-dot n (velocity w))| ≤ 24*φ*θ) :
    ‖transverseProjection w (signedPrimitive (velocity w) u n)‖ ≤ 196*θ:=by
  have hDpos:0 < 1-dot n (velocity w):=lt_of_lt_of_le (by positivity) hD
  have hratio : |(1-dot n (velocity w)-(1-dot (velocity w) u))/(1-dot n (velocity w))| ≤ 48*θ/φ:=by
    rw [abs_div,abs_of_pos hDpos,abs_sub_comm]
    apply (div_le_iff₀ hDpos).mpr
    have hm:=mul_le_mul_of_nonneg_left hD (by positivity:0 ≤ 48*θ/φ)
    have hh:48*θ/φ*(φ^2/2)=24*φ*θ:=by field_simp; ring
    rw [hh] at hm
    exact he.trans hm
  have hpn : ‖transverseProjection w n‖ ≤ 4*φ :=
    (transverseProjection_normal_dist w n).trans (by rwa [norm_sub_rev])
  rw [signedPrimitive_decomposition _ _ _ hDpos.ne',transverseProjection_add,transverseProjection_smul]
  calc
    _ ≤ ‖transverseProjection w (u-n)‖+
        ‖((1-dot n (velocity w)-(1-dot (velocity w) u))/(1-dot n (velocity w))) • transverseProjection w n‖:=norm_add_le _ _
    _ ≤ 4*θ+(48*θ/φ)*(4*φ):=by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add ((transverseProjection_norm _ _).trans hun) (mul_le_mul hratio hpn (norm_nonneg _) (by positivity))
    _ = _:=by field_simp; ring
lemma receiver_acceleration_bounds (w K n:Vec) {φ : ℝ}
    (hn : ‖n‖=1) (hφ : 0 ≤ φ) (hD:1-dot n (velocity w) ≤ 8*φ^2) :
    ‖fderiv ℝ velocity w K‖ ≤ ‖K‖/q w ∧
    |dot (fderiv ℝ velocity w K) n| ≤ 4*φ*(‖K‖/q w):=by
  have hp : ‖velocityProjection (velocity w) n‖ ≤ 4*φ:=by
    apply (norm_velocityProjection_normal _ _ (norm_velocity_lt_one w).le hn).trans
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  have he:fderiv ℝ velocity w K=(q w)⁻¹ • velocityProjection (velocity w) K:=by
    rw [fderiv_velocity_apply]
    rfl
  constructor
  · rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q_pos w))]
    have hh:=mul_le_mul_of_nonneg_left
      (velocityProjection_norm (velocity w) K (norm_velocity_lt_one w).le)
      (inv_pos.mpr (q_pos w)).le
    simpa only [div_eq_mul_inv,mul_comm] using hh
  · rw [he,dot_smul_left,abs_mul,abs_of_pos (inv_pos.mpr (q_pos w)),
      dot_comm (velocityProjection _ _) n,velocityProjection_dot_symm]
    calc
      _ ≤ (q w)⁻¹*(‖velocityProjection (velocity w) n‖*‖K‖):=by
        apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (q_pos w)).le
        rw [dot_eq_inner]
        exact abs_real_inner_le_norm _ _
      _ ≤ (q w)⁻¹*((4*φ)*‖K‖):=by
        gcongr
        exact (inv_pos.mpr (q_pos w)).le
      _ = _:=by ring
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
lemma receiver_cutoff_logarithmic_rate (v w K n:Vec) (hn : ‖n‖=1):let d:=1-dot n (velocity v)
    let D:=1-dot n (velocity w)
    let θ:=Real.sqrt (d/2)
    let φ:=Real.sqrt (D/2)
    |dot n (fderiv ℝ velocity w K)*(d/D)/(2*D)| ≤
      θ^2*‖K‖/(q w*φ^3):=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity w)
  let θ:=Real.sqrt (d/2)
  let φ:=Real.sqrt (D/2)
  have hd:0<d:=cone_denom_pos v n hn
  have hD:0<D:=cone_denom_pos w n hn
  have hφ : 0<φ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=d/2:=Real.sq_sqrt (by positivity)
  have hφsq : φ^2=D/2:=Real.sq_sqrt (by positivity)
  have hb : |dot n (fderiv ℝ velocity w K)|≤4*φ*(‖K‖/q w):=by
    rw [dot_comm]
    exact (receiver_acceleration_bounds w K n hn hφ.le (by dsimp only [D] at hφsq; nlinarith)).2
  change |dot n (fderiv ℝ velocity w K)*(d/D)/(2*D)|≤θ^2*‖K‖/(q w*φ^3)
  rw [abs_div,abs_mul,abs_of_pos (div_pos hd hD),abs_of_pos (by positivity:0<2*D)]
  calc
    _ ≤ (4*φ*(‖K‖/q w))*(d/D)/(2*D):=by gcongr
    _ = _:=by
      have hdθ : d=2*θ^2:=by linarith
      have hDφ : D=2*φ^2:=by linarith
      rw [hdθ,hDφ]
      field_simp
      ring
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
def momentumDirection (v:Vec):Vec:=‖v‖⁻¹ • v
lemma hasDerivAt_momentumDirection {V:ℝ → Vec} {K:Vec} {t:ℝ}
    (hV:HasDerivAt V K t) (hv:V t ≠ 0):HasDerivAt (momentumDirection ∘ V)
      (‖V t‖⁻¹ • transverseProjection (V t) K) t:=by
  have hn:=hasDerivAt_norm_nonzero hV hv
  have hh:=(hn.inv (norm_ne_zero_iff.mpr hv)).smul hV
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,transverseProjection,velocityProjection,dot_smul_left,
      PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring
def angularMultiplier (w:ℝ) (v h:Vec):Vec :=
  (w/‖v‖) • transverseProjection v h
lemma hasDerivAt_angularMultiplier {V:ℝ → Vec} {K:Vec} {t:ℝ}
    (hV:HasDerivAt V K t) (hv:V t ≠ 0) (w:ℝ) (h:Vec):HasDerivAt (fun r=>angularMultiplier w (V r) h)
      ((-w/‖V t‖^2) •
        (dot (momentumDirection (V t)) K • transverseProjection (V t) h +
         dot (momentumDirection (V t)) h • transverseProjection (V t) K +
         dot (transverseProjection (V t) K) h • momentumDirection (V t))) t:=by
  have hn:=hasDerivAt_norm_nonzero hV hv
  have hξ:=hasDerivAt_momentumDirection hV hv
  have hP:=(hasDerivAt_const t h).sub
    ((hasDerivAt_dot hξ (hasDerivAt_const t h)).smul hξ)
  have hh:=((hasDerivAt_const t w).div hn (norm_ne_zero_iff.mpr hv)).smul hP
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.div_apply,Pi.sub_apply,Pi.smul_apply',momentumDirection,transverseProjection,velocityProjection,dot_smul_left,
      dot_sub_left,dot_zero_right_rvm,Function.comp_apply,zero_add,zero_sub,
      PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.neg_apply,smul_eq_mul,
      zero_mul]
  field_simp
  ring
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
def sourceRepresentative (n:ℕ):ℝ:=64*(2:ℝ)^n
def cappedRepresentative (n:ℕ):ℝ:=(2:ℝ)⁻¹^n
lemma dyadicBand_capped_range {n:ℕ} {x:ℝ} (h:DyadicBand n x):cappedRepresentative n/2≤x ∧ x≤2*cappedRepresentative n:=by
  have hp:0<(2:ℝ)^n:=by positivity
  have he:cappedRepresentative n=((2:ℝ)^n)⁻¹:=by simp [cappedRepresentative,inv_pow]
  rw [he]
  constructor
  · rw [inv_eq_one_div,div_div]
    exact (div_le_iff₀ (mul_pos hp (by norm_num))).mpr (by nlinarith [h.1])
  · rw [inv_eq_one_div,mul_one_div]
    exact (le_div_iff₀ hp).mpr (by nlinarith [h.2])
lemma dyadicBand_source_range {n:ℕ} {v:Vec} (h:DyadicBand n (1/q v)):sourceRepresentative n/128≤q v ∧ q v≤ sourceRepresentative n/32:=by
 have hlo:=h.1
 have hhi:=h.2
 rw [mul_one_div] at hlo hhi
 have ha:=(le_div_iff₀ (q_pos v)).mp hlo
 have hb:=(div_le_iff₀ (q_pos v)).mp hhi
 dsimp [sourceRepresentative]
 constructor <;> linarith
lemma dyadicBand_angular_range {n:ℕ} {d:ℝ} (hd:0≤d) (h:DyadicBand n (Real.sqrt (d/2))):(cappedRepresentative n)^2/2≤d ∧ d≤8*(cappedRepresentative n)^2:=by
 have hh:=dyadicBand_capped_range h
 have hp:0<cappedRepresentative n:=by dsimp [cappedRepresentative]; positivity
 have hs:=Real.sq_sqrt (by positivity:0≤d/2)
 have hn:=Real.sqrt_nonneg (d/2)
 have hlo:=mul_self_le_mul_self (by positivity:0≤cappedRepresentative n/2) hh.1
 have hhi:=mul_self_le_mul_self hn hh.2
 constructor <;> nlinarith
lemma dyadicBand_radius_range {n:ℕ} {T r:ℝ} (h:DyadicBand n (r/max 1 T)):max 1 T*cappedRepresentative n/2≤r ∧ r≤2*max 1 T*cappedRepresentative n:=by
 have hm:0 < max (1:ℝ) T:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
 have hh:=dyadicBand_capped_range h
 have ha:=(le_div_iff₀ hm).mp hh.1
 have hb:=(div_le_iff₀ hm).mp hh.2
 constructor <;> nlinarith
def transverseCLM (v:Vec):Vec→L[ℝ]Vec :=
  ContinuousLinearMap.id ℝ Vec -
    ((InnerProductSpace.toDual ℝ Vec) (momentumDirection v)).smulRight (momentumDirection v)
lemma transverseCLM_apply (v h:Vec):transverseCLM v h=transverseProjection v h:=by
  simp only [transverseCLM,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,InnerProductSpace.toDual_apply_apply,← dot_eq_inner]
  rfl
def angularMultiplierCLM (w:ℝ) (v:Vec):Vec→L[ℝ]Vec:=(w/‖v‖) • transverseCLM v
lemma angularMultiplierCLM_apply (w:ℝ) (v h:Vec):angularMultiplierCLM w v h=angularMultiplier w v h:=by
  simp only [angularMultiplierCLM,smul_apply,transverseCLM_apply,angularMultiplier]
lemma contDiffAt_transverseCLM {v:Vec} (hv:v≠0) {k:ℕ∞ω}
    (hk:k≤((⊤ : ℕ∞):ℕ∞ω)):ContDiffAt ℝ k transverseCLM v:=by
  have hξ : ContDiffAt ℝ k momentumDirection v :=
    ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id
  exact contDiffAt_const.sub (((InnerProductSpace.toDual ℝ Vec).contDiff.of_le hk).contDiffAt.comp v hξ |>.smulRight hξ)
lemma contDiffAt_angularMultiplierCLM (w:ℝ) {v:Vec} (hv:v≠0) {k:ℕ∞ω}
    (hk:k≤((⊤ : ℕ∞):ℕ∞ω)):ContDiffAt ℝ k (angularMultiplierCLM w) v:=by
  exact (contDiffAt_const.div (contDiffAt_id.norm ℝ hv) (norm_ne_zero_iff.mpr hv)).smul
    (contDiffAt_transverseCLM hv hk)
def angularDerivativeCLM (w:ℝ) (v K:Vec):Vec→L[ℝ] Vec :=
  (-w/‖v‖^2) •
    (dot (momentumDirection v) K • transverseCLM v +
     ((InnerProductSpace.toDual ℝ Vec) (momentumDirection v)).smulRight (transverseProjection v K) +
     ((InnerProductSpace.toDual ℝ Vec) (transverseProjection v K)).smulRight (momentumDirection v))
lemma angularDerivativeCLM_apply (w:ℝ) (v K h:Vec):angularDerivativeCLM w v K h = (-w/‖v‖^2) •
      (dot (momentumDirection v) K • transverseProjection v h +
       dot (momentumDirection v) h • transverseProjection v K +
       dot (transverseProjection v K) h • momentumDirection v):=by
  simp only [angularDerivativeCLM,smul_apply,add_apply,
    transverseCLM_apply,ContinuousLinearMap.smulRight_apply,InnerProductSpace.toDual_apply_apply,← dot_eq_inner]
lemma hasDerivAt_angularMultiplierCLM {V:ℝ→Vec} {K:Vec} {t:ℝ}
    (hV:HasDerivAt V K t) (hv:V t≠0) (w:ℝ):HasDerivAt (fun r=>angularMultiplierCLM w (V r)) (angularDerivativeCLM w (V t) K) t:=by
  have hd:=((contDiffAt_angularMultiplierCLM w hv (k:=1) (by simp)).differentiableAt one_ne_zero).comp t hV.differentiableAt
  have he:deriv (fun r=>angularMultiplierCLM w (V r)) t=angularDerivativeCLM w (V t) K:=by
    apply ContinuousLinearMap.ext
    intro h
    have hh:=hd.hasDerivAt.clm_apply (hasDerivAt_const t h)
    simp only [ContinuousLinearMap.map_zero,add_zero,Function.comp_apply,angularMultiplierCLM_apply] at hh
    exact hh.unique (by simpa only [angularDerivativeCLM_apply] using hasDerivAt_angularMultiplier hV hv w h)
  rw [←he]
  exact hd.hasDerivAt
abbrev ConeKernelState:=(ℝ×ℝ)×(Vec×Phase)
def coneKernelDomain (T:ℝ):Set ConeKernelState :=
  (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ (sphere (0:Vec) 1 ×ˢ univ)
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
lemma Admissible.uniform_particle_density_constant {d:Datum} (hd:Admissible d):∃ C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (t:ℝ),t ∈ Icc 0 T → ∀ (z:Phase),0 ≤ s.f (t,z) ∧ s.f (t,z) ≤ C:=by
 obtain ⟨C,hC⟩:=hd.1.continuous.bounded_above_of_compact_support hd.2.1
 refine ⟨max 0 C,le_max_left _ _,?_⟩
 intro s T F hs h0 t ht z
 refine ⟨hs.nonnegative t ht z,?_⟩
 rw [F.transport_inverse hs.f_smooth hs.vlasov ht,h0]
 exact (le_abs_self _).trans ((hC _).trans (le_max_right _ _))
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
def normalisedPrimitive (r:ℝ) (a u n:Vec):Vec :=
  (r/(1-dot n u)) • signedPrimitive a u n
lemma normalisedPrimitive_eq {r:ℝ} (a u n:Vec) (hr:r≠0):normalisedPrimitive r a u n=r^2 • retardedPrimitive r a u n:=by
  rw [normalisedPrimitive,retardedPrimitive,smul_smul]
  congr 1
  field_simp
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
def actualLabelPrimitive (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Phase→Vec :=
  (labelBranchDomain α zX T).indicator (fun p=>s.f (0,p.2) •
    retardedPrimitive (branchTime α zX p.2 T p.1-p.1)
      (velocity (zX (branchTime α zX p.2 T p.1)).2) (velocity (α p.2 p.1).2)
      (branchDirection α zX p.2 T p.1))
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
def angularZeroBump (w:ℝ) (hw:0<w):ContDiffBump (0:Vec) :=
  ⟨w/64,w/32,by positivity,by linarith⟩
def extendedAngularCLM (w:ℝ) (hw:0<w) (v:Vec):Vec→L[ℝ]Vec :=
  (1-angularZeroBump w hw v) • angularMultiplierCLM w v
lemma extendedAngularCLM_contDiff (w:ℝ) (hw:0<w):ContDiff ℝ ∞ (extendedAngularCLM w hw):=by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv:v=0
  · subst v
    apply (contDiffAt_const (c:=(0:Vec→L[ℝ]Vec))).congr_of_eventuallyEq
    have he:=(angularZeroBump w hw).eventuallyEq_one_of_mem_ball
      (show (0:Vec)∈ball 0 (angularZeroBump w hw).rIn by simpa only [mem_ball,dist_self,angularZeroBump] using div_pos hw (by norm_num:(0:ℝ)<64))
    filter_upwards [he] with v hv
    change (1-angularZeroBump w hw v) • angularMultiplierCLM w v=0
    simp only [hv,Pi.one_apply,sub_self]
    exact zero_smul ℝ (angularMultiplierCLM w v)
  · exact ((contDiffAt_const.sub (angularZeroBump w hw).contDiff.contDiffAt).smul
      (contDiffAt_angularMultiplierCLM w hv le_rfl))
lemma extendedAngularCLM_eq (w:ℝ) (hw:0<w) {v:Vec} (hv:w/32≤‖v‖):extendedAngularCLM w hw v=angularMultiplierCLM w v:=by
  have hz:=(angularZeroBump w hw).zero_of_le_dist (by simpa only [dist_zero_right,angularZeroBump] using hv)
  simp only [extendedAngularCLM,hz,sub_zero,one_smul]
lemma extendedAngularCLM_eventuallyEq (w:ℝ) (hw:0<w) {v:Vec} (hv:w/32<‖v‖):extendedAngularCLM w hw =ᶠ[𝓝 v] angularMultiplierCLM w:=by
  have he:∀ᶠ z:Vec in 𝓝 v,w/32<‖z‖:=continuous_norm.continuousAt.eventually (lt_mem_nhds hv)
  filter_upwards [he] with z hz
  exact extendedAngularCLM_eq w hw hz.le
lemma hasDerivAt_extendedAngularCLM {V:ℝ→Vec} {K:Vec} {t:ℝ}
    (hV:HasDerivAt V K t) (w:ℝ) (hw:0<w):HasDerivAt (fun r=>extendedAngularCLM w hw (V r))
      (fderiv ℝ (extendedAngularCLM w hw) (V t) K) t :=
  ((extendedAngularCLM_contDiff w hw).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hV
lemma extendedAngularCLM_fderiv (w:ℝ) (hw:0<w) {v:Vec} (hv:w/32<‖v‖) (K:Vec):fderiv ℝ (extendedAngularCLM w hw) v K=angularDerivativeCLM w v K:=by
  have hv0:v≠0:=norm_pos_iff.mp ((div_pos hw (by norm_num:(0:ℝ)<32)).trans hv)
  have hcurve:HasDerivAt (fun r:ℝ=>v+r • K) K 0:=by
    convert (hasDerivAt_const (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const K) using 1 <;> first | rfl | simp only [one_smul,zero_add]
  have ht:Tendsto (fun r:ℝ=>v+r • K) (𝓝 0) (𝓝 v):=by
    have hc:Tendsto (fun r:ℝ=>v+r • K) (𝓝 0) (𝓝 (v+(0:ℝ) • K)):=hcurve.continuousAt
    simpa only [zero_smul,add_zero] using hc
  have he:=(extendedAngularCLM_eventuallyEq w hw hv).comp_tendsto ht
  have ha:=(hasDerivAt_angularMultiplierCLM hcurve (by simpa using hv0) w).congr_of_eventuallyEq he
  have hb:=hasDerivAt_extendedAngularCLM hcurve w hw
  simpa only [zero_smul,add_zero] using hb.unique ha
def prefixMomentumForce (_s:Solution) (_α:Phase → ℝ → Phase) (T:ℝ) (z:ReceiverCurve T) (t:ℝ):Vec :=
 z.force (prefixClamp T t)
lemma PhaseFlowOn.continuous_prefixMomentumForce {s:Solution} {T:ℝ}
 (_F:PhaseFlowOn s.E s.B T) (_hs:EnergyPrefix s T) (hT:0 ≤ T) (z:ReceiverCurve T):
 Continuous (prefixMomentumForce s _F.flow T z) :=
 z.force_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (prefixClamp_mem hT)
lemma PhaseFlowOn.prefixMomentum_hasDerivAt {E B:Field} {T t:ℝ}
 (_F:PhaseFlowOn E B T) (z:ReceiverCurve T) (ht:t ∈ Ioo 0 T):
 HasDerivAt (fun r=>(prefixCurve T z r).2) (z.force t) t:=by
 have hd:HasDerivAt (fun r=>(z r).2) (z.force t) t :=
  (z.ode_snd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
 apply hd.congr_of_eventuallyEq
 filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
 simp only [prefixCurve,prefixClamp_eq hr]
def prefixAngularMultiplier (_s:Solution) (_α:Phase → ℝ → Phase) (T w:ℝ)
 (hw:0 < w) (z:ReceiverCurve T) (t:ℝ):Vec →L[ℝ] Vec :=
 extendedAngularCLM w hw (prefixCurve T z t).2
def prefixAngularRate (s:Solution) (α:Phase → ℝ → Phase) (T w:ℝ)
 (hw:0 < w) (z:ReceiverCurve T) (t:ℝ):Vec →L[ℝ] Vec :=
 fderiv ℝ (extendedAngularCLM w hw) (prefixCurve T z t).2 (prefixMomentumForce s α T z t)
lemma PhaseFlowOn.prefixAngular_regular {s:Solution} {T w:ℝ}
 (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (hw:0 < w) (z:ReceiverCurve T):
 Continuous (prefixAngularMultiplier s F.flow T w hw z) ∧
 Continuous (prefixAngularRate s F.flow T w hw z) ∧
 ∀ t ∈ Ioo 0 T,HasDerivAt (prefixAngularMultiplier s F.flow T w hw z)
  (prefixAngularRate s F.flow T w hw z t) t:=by
 have hV:Continuous (fun t=>(prefixCurve T z t).2):=(z.continuous_prefixCurve hT).snd
 have hd:=extendedAngularCLM_contDiff w hw
 refine ⟨hd.continuous.comp hV,((hd.continuous_fderiv (by simp)).comp hV).clm_apply
  (F.continuous_prefixMomentumForce hs hT z),?_⟩
 intro t ht
 change HasDerivAt (fun r=>extendedAngularCLM w hw (prefixCurve T z r).2)
  (fderiv ℝ (extendedAngularCLM w hw) (prefixCurve T z t).2 (prefixMomentumForce s F.flow T z t)) t
 have he:prefixMomentumForce s F.flow T z t=z.force t:=by
  simp only [prefixMomentumForce,prefixClamp_eq (Ioo_subset_Icc_self ht)]
 rw [he]
 exact hasDerivAt_extendedAngularCLM (F.prefixMomentum_hasDerivAt z ht) w hw
lemma prefixAngular_highband {s:Solution} {α:Phase → ℝ → Phase} {T t w:ℝ}
 (hw:0 < w) (z:ReceiverCurve T) (ht:t ∈ Icc 0 T) (hv:w/16 ≤ ‖(z t).2‖):
 prefixAngularMultiplier s α T w hw z t=angularMultiplierCLM w (z t).2 ∧
 prefixAngularRate s α T w hw z t=angularDerivativeCLM w (z t).2 (z.force t):=by
 have hnorm:w/32 < ‖(z t).2‖:=by linarith
 simp only [prefixAngularMultiplier,prefixAngularRate,prefixMomentumForce,prefixCurve,prefixClamp_eq ht]
 exact ⟨extendedAngularCLM_eq w hw hnorm.le,extendedAngularCLM_fderiv w hw hnorm _⟩
lemma physicalBinMeasure_receiver_weight {V:ℝ→Vec} (hV:Measurable V)
    (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {φ : ℝ}
    (hφ : 0≤φ) (hD:B.Dmax≤8*φ^2) {g:ℝ→ℝ≥0∞} (hg:Measurable g):(∫⁻z:ConeCoordinate,g z.1 ∂physicalBinMeasure V B J)≤
      (∫⁻t in J,g t)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2):=by
  let A:Set ConeCoordinate:={z | z.1∈J ∧
    z.2.1∈Icc (z.1-B.rmax) (z.1-B.rmin) ∧
    ‖z.2.2.1-velocity (V z.1)‖≤4*φ}
  have hA:MeasurableSet A:=by
    exact (hJ.preimage measurable_fst).inter
      (((measurableSet_le (measurable_fst.sub_const _) (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.sub_const _))).inter
      (measurableSet_le (((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).sub
        ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst))).norm) measurable_const))
  have hsub:physicalBinBase V B J⊆A:=by
    intro z hz
    refine ⟨hz.1,⟨by linarith [hz.2.2.1.2],by linarith [hz.2.2.1.1]⟩,?_⟩
    apply norm_sub_le_of_deficit (sphere_norm z.2.2).le (norm_velocity_lt_one _).le (by positivity)
    nlinarith [hz.2.2.2.2.2]
  have hm:(∫⁻z:ConeCoordinate,A.indicator (fun z=>g z.1) z ∂volume.prod (volume.prod sphereMeasure))=
      ∫⁻t in J,g t*(ENNReal.ofReal (B.rmax-B.rmin)*
        sphereMeasure {n:Sphere | ‖n.1-velocity (V t)‖≤4*φ}):=by
    have hmg:Measurable (A.indicator (fun z:ConeCoordinate=>g z.1)) :=
      (hg.comp measurable_fst).indicator hA
    rw [lintegral_prod _ hmg.aemeasurable,←lintegral_indicator hJ]
    apply lintegral_congr
    intro t
    by_cases ht:t∈J
    · rw [indicator_of_mem ht]
      have he:(fun p:ℝ×Sphere=>A.indicator (fun z=>g z.1) (t,p))=
          ((Icc (t-B.rmax) (t-B.rmin))×ˢ{n:Sphere | ‖n.1-velocity (V t)‖≤4*φ}).indicator
            (fun _=>g t):=by
        funext p
        simp [A,ht,indicator]
      change (∫⁻p:ℝ×Sphere,A.indicator (fun z=>g z.1) (t,p) ∂volume.prod sphereMeasure)=_
      rw [he,lintegral_indicator]
      · rw [lintegral_const,Measure.restrict_apply_univ,Measure.prod_prod,Real.volume_Icc]
        congr 2
        ring_nf
      · exact measurableSet_Icc.prod (measurableSet_le
          ((continuous_subtype_val.sub continuous_const).norm.measurable) measurable_const)
    · rw [indicator_of_notMem ht]
      have he:(fun p:ℝ×Sphere=>A.indicator (fun z=>g z.1) (t,p))=0:=by
        funext p
        simp [A,ht,indicator]
      change (∫⁻p:ℝ×Sphere,A.indicator (fun z=>g z.1) (t,p) ∂volume.prod sphereMeasure)=_
      rw [he]
      exact lintegral_zero
  calc
    _ ≤ ∫⁻z:ConeCoordinate,g z.1 ∂(volume.prod (volume.prod sphereMeasure)).restrict A :=
      lintegral_mono_set hsub
    _ = ∫⁻z:ConeCoordinate,A.indicator (fun z=>g z.1) z ∂volume.prod (volume.prod sphereMeasure) :=
      (lintegral_indicator hA _).symm
    _ = _:=hm
    _ ≤ ∫⁻t in J,g t*(ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2)):=by
      apply lintegral_mono
      intro t
      apply mul_le_mul' le_rfl
      apply mul_le_mul' le_rfl
      convert sphere_cap_area (by positivity:0≤4*φ) (velocity (V t)) using 1
      congr 1
      ring
    _ = _:=by
      rw [lintegral_mul_const _ hg]
      ac_rfl
lemma physicalBin_radial_density_near {s:Solution} {X V:ℝ→Vec}
    (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J)
    {C p θ φ : ℝ} (_hC:0≤ C) (_hp:0≤ p) (_hθ : 0≤θ) (hφ : 0≤φ)
    (hr:0≤ B.rmax) (hD:B.Dmax≤8*φ^2)
    (hdensity:∀z∈physicalBinBase V B J,
      physicalBinDensity s X V B z.1 z.2.1 z.2.2≤ ENNReal.ofReal (128*C*p^3*θ^2))
    {g:ℝ→ℝ≥0∞} (hg:Measurable g):(∫⁻z:ConeCoordinate,g z.1*ENNReal.ofReal (z.1-z.2.1)*
      physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B J)≤
      (∫⁻t in J,g t)*ENNReal.ofReal (49152*C*p^3*θ^2*φ^2*B.rmax*(B.rmax-B.rmin)):=by
  have hm:=physicalBinMeasure_receiver_weight hV B hJ hφ hD hg
  have hbound:(∫⁻z:ConeCoordinate,g z.1*ENNReal.ofReal (z.1-z.2.1)*
      physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B J)≤
      (∫⁻z:ConeCoordinate,g z.1 ∂physicalBinMeasure V B J)*
        (ENNReal.ofReal B.rmax*ENNReal.ofReal (128*C*p^3*θ^2)):=by
    calc
      _ ≤ ∫⁻z:ConeCoordinate,g z.1*(ENNReal.ofReal B.rmax*ENNReal.ofReal (128*C*p^3*θ^2))
          ∂physicalBinMeasure V B J:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV B hJ)] with z hz
        have hr' : ENNReal.ofReal (z.1-z.2.1)≤ ENNReal.ofReal B.rmax:=ENNReal.ofReal_le_ofReal hz.2.2.1.2
        have hd:=hdensity z hz
        simpa only [mul_assoc] using mul_le_mul' (mul_le_mul' le_rfl hr') hd
      _ = _:=lintegral_mul_const _ (hg.comp measurable_fst)
  by_cases hwidth:B.rmin≤ B.rmax
  · calc
      _ ≤ (∫⁻z:ConeCoordinate,g z.1 ∂physicalBinMeasure V B J)*
          (ENNReal.ofReal B.rmax*ENNReal.ofReal (128*C*p^3*θ^2)):=hbound
      _ ≤ (∫⁻t in J,g t)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2)*
          (ENNReal.ofReal B.rmax*ENNReal.ofReal (128*C*p^3*θ^2)):=mul_le_mul' hm le_rfl
      _ = _:=by
        have he:49152*C*p^3*θ^2*φ^2*B.rmax*(B.rmax-B.rmin)=
            (B.rmax-B.rmin)*(384*φ^2)*(B.rmax*(128*C*p^3*θ^2)):=by ring
        rw [he,ENNReal.ofReal_mul (by positivity:0≤(B.rmax-B.rmin)*(384*φ^2)),
          ENNReal.ofReal_mul (sub_nonneg.mpr hwidth),ENNReal.ofReal_mul hr]
        ac_rfl
  · have hw:ENNReal.ofReal (B.rmax-B.rmin)=0:=ENNReal.ofReal_eq_zero.mpr (by linarith)
    have hzero:(∫⁻z:ConeCoordinate,g z.1 ∂physicalBinMeasure V B J)=0:=by
      apply le_antisymm
      · change (∫⁻z:ConeCoordinate,g z.1 ∂physicalBinMeasure V B J)≤(0:ℝ≥0∞)
        simpa only [hw,mul_zero,zero_mul] using hm
      · exact bot_le
    calc
      _ ≤ (0:ℝ≥0∞):=by simpa only [hzero,zero_mul] using hbound
      _ ≤ _:=bot_le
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
def branchSelectedRate (E B:Field) (α : Phase→ℝ→Phase) (T:ℝ)
    {T₀ : ℝ} (zX : ReceiverCurve T₀) (zY : Phase) (Q:Set (Fin 4→ℕ)) (σ : ℝ):ℝ :=
  fderiv ℝ (stateCutoff T Q) (branchCutoffState α T zX zY σ)
    (branchCutoffStateRate E B α T zX zY σ)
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
def actualLabelCutoffCost (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (T:ℝ) (Q:Set (Fin 4→ℕ)) (p:ℝ×Phase):Vec :=
  (jointBranchDomain α zX T).indicator
    (fun p=>branchSelectedRate s.E s.B α T zX p.2 Q p.1) p • actualLabelPrimitive s α zX T p
def labelReceiverTime (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Phase→ℝ :=
  (labelBranchDomain α zX T).indicator (fun p=>branchTime α zX p.2 T p.1)
lemma PhaseFlowOn.labelReceiverTime_measurable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):Measurable (labelReceiverTime F.flow zX T):=by
  classical
  apply ContinuousOn.measurable_piecewise _ continuousOn_const (F.isOpen_jointBranchDomain zX).measurableSet
  intro p hp
  exact (F.joint_branch_continuousAt zX hp).continuousWithinAt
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
lemma projected_time_weight_small_kernel {w f r θ φ : ℝ} {v u n:Vec}
    (hf:0≤ f) (hr:0<r) (hθ : 0≤θ) (hφ : 0<φ)
    (hD : φ^2/2≤1-dot n (velocity v)) (hun : ‖u-n‖≤4*θ)
    (han : ‖velocity v-n‖≤4*φ)
    (he : |(1-dot (velocity v) u)-(1-dot n (velocity v))|≤24*φ*θ) :
    ‖(f/r) • angularMultiplierCLM w v (signedPrimitive (velocity v) u n)‖ ≤
      196*f*|w| *θ/(r*‖v‖):=by
  rw [angularMultiplierCLM_apply,angularMultiplier,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hf hr.le),
    abs_div,abs_norm]
  calc
    _ ≤ (f/r)*(|w|/‖v‖*(196*θ)):=by
      gcongr
      exact small_primitive_transverse hθ hφ hD hun han he
    _ = _:=by ring
lemma projected_primitive_highband_kernel {w f r θ φ : ℝ} {v u n:Vec}
    (hw:0<w) (hv:w/16≤‖v‖) (hf:0≤ f) (hr:0<r)
    (hθ : 0≤θ) (hφ : 0<φ) (hD : φ^2/2≤1-dot n (velocity v))
    (hun : ‖u-n‖≤4*θ) (han : ‖velocity v-n‖≤4*φ)
    (he : |(1-dot (velocity v) u)-(1-dot n (velocity v))|≤24*φ*θ) :
    ‖(f/r) • angularMultiplierCLM w v (signedPrimitive (velocity v) u n)‖≤
      (3136*θ/r)*f:=by
  have hvp:0<‖v‖:=(div_pos hw (by norm_num:(0:ℝ)<16)).trans_le hv
  have hratio:w/‖v‖≤16:=(div_le_iff₀ hvp).mpr (by linarith)
  calc
    _ ≤ 196*f*|w| *θ/(r*‖v‖):=projected_time_weight_small_kernel hf hr hθ hφ hD hun han he
    _ = (f/r)*((w/‖v‖)*(196*θ)):=by rw [abs_of_pos hw]; ring
    _ ≤ (f/r)*(16*(196*θ)):=by gcongr
    _ = _:=by ring
lemma selected_radial_factor {x h:ℝ} (hx:0≤ x) (hh:0≤ h)
    (hsel:x*Real.sqrt h≤1):x^3*h^2≤ Real.sqrt h:=by
  have hs:0≤ Real.sqrt h:=Real.sqrt_nonneg h
  have hsq:=Real.sq_sqrt hh
  calc
    x^3*h^2 = (x*Real.sqrt h)^3*Real.sqrt h:=by
      nth_rw 1 [←hsq]
      ring
    _ ≤ 1^3*Real.sqrt h:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hx hs) hsel 3) hs
    _ = _:=by norm_num
lemma selected_radial_width {x h r R:ℝ} (hx:0≤ x) (hh:0≤ h)
    (hsel:x*Real.sqrt h≤1) (_hR:0≤ R) (hwidth:r≤ R)
    (hhi:R≤2*h) (hw:R-r≤2*h):x^3*R*(R-r)≤4*Real.sqrt h:=by
  calc
    _ = x^3*(R*(R-r)):=by ring
    _ ≤ x^3*((2*h)*(2*h)):=mul_le_mul_of_nonneg_left
      (mul_le_mul hhi hw (sub_nonneg.mpr hwidth) (by positivity)) (by positivity)
    _ = 4*(x^3*h^2):=by ring
    _ ≤ _:=mul_le_mul_of_nonneg_left (selected_radial_factor hx hh hsel) (by norm_num)
lemma selected_moving_coefficient {C p θ φ w h r R:ℝ}
    (hC:0≤ C) (hp:0≤ p) (hθ : 0≤θ) (hφ : 0≤φ) (hw₀ : 0≤ w) (hh:0≤ h)
    (hsel:p*θ*Real.sqrt h≤1) (hR:0≤ R) (hwidth:r≤ R)
    (hhi:R≤2*h) (hw:R-r≤2*h):C*(p*θ)^3*φ/w*R*(R-r)≤4*C*Real.sqrt h*φ/w:=by
  have h:=mul_le_mul_of_nonneg_left (selected_radial_width (mul_nonneg hp hθ) hh hsel hR hwidth hhi hw)
    (div_nonneg (mul_nonneg hC hφ) hw₀)
  convert h using 1 <;> first | rfl | ring
lemma radial_half_decay (n:ℕ):Real.sqrt ((1/2:ℝ)^n)≤(3/4:ℝ)^n:=by
  have hs:Real.sqrt (1/2:ℝ)≤3/4:=(Real.sqrt_le_iff).mpr (by norm_num)
  induction n with
  | zero=>norm_num
  | succ n ih =>
      rw [pow_succ,Real.sqrt_mul (by positivity),pow_succ]
      exact mul_le_mul ih hs (Real.sqrt_nonneg _) (by positivity)
lemma sum_radial_half_decay (N:ℕ):∑n∈Finset.range N,Real.sqrt ((1/2:ℝ)^n)≤4:=by
  calc
    _ ≤ ∑n∈Finset.range N,(3/4:ℝ)^n:=Finset.sum_le_sum (fun n _=>radial_half_decay n)
    _ ≤ ∑'n:ℕ,(3/4:ℝ)^n:=(summable_geometric_of_norm_lt_one (by norm_num : ‖(3/4:ℝ)‖<1)).sum_le_tsum
      (Finset.range N) (fun n _=>by positivity)
    _ = 4:=by rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(3/4:ℝ)‖<1)]; norm_num
lemma sum_angular_half_decay (N:ℕ):∑n∈Finset.range N,(1/2:ℝ)^n≤2:=by
  calc
    _ ≤ ∑'n:ℕ,(1/2:ℝ)^n:=(summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)).sum_le_tsum
      (Finset.range N) (fun n _=>by positivity)
    _ = 2:=by rw [tsum_geometric_of_norm_lt_one (by norm_num : ‖(1/2:ℝ)‖<1)]; norm_num
lemma contDiffAt_physicalCutoffCoordinates {T:ℝ} {z:CutoffState}
    (_hr:0<z.1) (hn : ‖z.2.1‖=1):ContDiffAt ℝ ∞ (fun z:CutoffState =>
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
lemma hasDerivAt_cutoffRay (z h:CutoffState):HasDerivAt (fun s:ℝ=>z+s • h) h 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id (0:ℝ)).smul_const h)
  change HasDerivAt (fun s:ℝ=>z+s • h) (0+(1:ℝ) • h) 0 at hh
  simpa only [zero_add,one_smul] using hh
lemma stateCutoff_ray_deriv {T:ℝ} {z:CutoffState} (Q:Set (Fin 4→ℕ))
    (hr:0<z.1) (hn : ‖z.2.1‖=1) (h:CutoffState):deriv (fun s:ℝ=>stateCutoff T Q (z+s • h)) 0 =
      fderiv ℝ (stateCutoff T Q) z h:=by
  have hd:=((contDiffAt_stateCutoff T Q hr hn).differentiableAt (by simp)).hasFDerivAt
  have hd' : HasFDerivAt (stateCutoff T Q) (fderiv ℝ (stateCutoff T Q) z) (z+(0:ℝ) • h):=by
    simpa only [zero_smul,add_zero] using hd
  exact (hd'.comp_hasDerivAt 0 (hasDerivAt_cutoffRay z h)).deriv
lemma stateCutoff_partial_boundary {T:ℝ} {z:CutoffState} (Q:Set (Fin 4→ℕ))
    (hr:0<z.1) (hT:z.1≤ max 1 T) (hn : ‖z.2.1‖=1) (h:CutoffState)
    (hne:fderiv ℝ (stateCutoff T Q) z h≠0):∃j∈Q,∃k∉Q,
      0<dyadicMultiFactor j (physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
      0<dyadicMultiFactor k (physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2) ∧
      ∀i,k i≤ j i+2 ∧ j i≤ k i+2:=by
  let g:Fin 4→ℝ→ℝ:=fun i s=>
    physicalCutoffCoordinates T (z+s • h).1 (z+s • h).2.1 (z+s • h).2.2.1 (z+s • h).2.2.2 i
  have hg:∀i,DifferentiableAt ℝ (g i) 0:=by
    intro i
    have hc:=(contDiffAt_physicalCutoffCoordinates (T:=T) hr hn).differentiableAt (by simp)
    have hc' : DifferentiableAt ℝ (fun z:CutoffState=>
        physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2) (z+(0:ℝ) • h):=by
      simpa only [zero_smul,add_zero] using hc
    exact differentiableAt_pi.mp (hc'.comp (f:=fun s:ℝ=>z+s • h) 0 (hasDerivAt_cutoffRay z h).differentiableAt) i
  have hp:∀i,0<g i 0:=by simpa only [g,zero_smul,add_zero] using physicalCutoffCoordinates_pos (T:=T) hn hr
  have h1:∀i,g i 0≤1:=by simpa only [g,zero_smul,add_zero] using physicalCutoffCoordinates_le_one hn hT
  have hd:deriv (fun s=>selectedDyadicCutoff Q (fun i=>g i s)) 0≠0:=by
    change deriv (fun s=>stateCutoff T Q (z+s • h)) 0≠0
    rwa [stateCutoff_ray_deriv Q hr hn h]
  simpa only [g,zero_smul,add_zero] using selectedDyadicCutoff_derivative_boundary hg hp h1 Q hd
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
lemma stateCutoff_curve_log_bound {C T t:ℝ}
    (hC0:0≤ C) (hC:∀n:ℕ,∀x:ℝ,|x*deriv (dyadicFactor n) x|≤ C)
    {z:ℝ→CutoffState} {h:CutoffState}
    (hz:HasDerivAt z h t) (hr:0<(z t).1) (hn : ‖(z t).2.1‖=1)
    (Q:Set (Fin 4→ℕ)) :
    |fderiv ℝ (stateCutoff T Q) (z t) h| ≤
      625*C*∑i:Fin 4,|deriv (fun s=>physicalCutoffCoordinates T
        (z s).1 (z s).2.1 (z s).2.2.1 (z s).2.2.2 i) t /
        physicalCutoffCoordinates T (z t).1 (z t).2.1 (z t).2.2.1 (z t).2.2.2 i|:=by
  have hd:=((contDiffAt_stateCutoff T Q hr hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hz
  rw [←hd.deriv]
  change |deriv (fun s=>selectedDyadicCutoff Q (physicalCutoffCoordinates T
    (z s).1 (z s).2.1 (z s).2.2.1 (z s).2.2.2)) t| ≤ _
  have hc:=(contDiffAt_physicalCutoffCoordinates (T:=T) hr hn).differentiableAt (by simp)
  have hh:=selectedDyadicCutoff_uniform_log_bound hC0 hC
    (fun i=>differentiableAt_pi.mp (hc.comp t hz.differentiableAt) i)
    (physicalCutoffCoordinates_pos (T:=T) hn hr) Q
  simpa only [stateCutoff,Function.comp_apply,Fintype.card_fin,show (5:ℝ)^4=625 by norm_num] using hh
lemma stateCutoff_receiver_bound {C T r:ℝ} {n v w K:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hr:0<r) (hn : ‖n‖=1) (Q:Set (Fin 4→ℕ)) :
    |fderiv ℝ (stateCutoff T Q) (r,n,v,w)
      (cutoffReceiverTangent ((1-dot n (velocity v))/(1-dot n (velocity w))) K)| ≤
      625*C*(Real.sqrt ((1-dot n (velocity v))/2)^2*‖K‖/
        (q w*Real.sqrt ((1-dot n (velocity w))/2)^3)):=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity w)
  let W:ℝ→Vec:=fun s=>w+s • ((d/D) • K)
  have hW:HasDerivAt W ((d/D) • K) 0:=hasDerivAt_line_rvm w _
  have hw0:W 0=w:=by simp [W]
  have hz:HasDerivAt (fun s:ℝ=>(r,n,v,W s)) (cutoffReceiverTangent (d/D) K) 0 :=
    (hasDerivAt_const 0 r).prodMk ((hasDerivAt_const 0 n).prodMk ((hasDerivAt_const 0 v).prodMk hW))
  have hb:=stateCutoff_curve_log_bound (T:=T) hC0 hC hz hr hn Q
  simp only [hw0] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ha:HasDerivAt (fun s=>velocity (W s)) ((d/D) • fderiv ℝ velocity w K) 0:=by
    have hv:HasFDerivAt velocity (fderiv ℝ velocity w) (W 0):=by
      rw [hw0]
      exact ((contDiff_velocity (k:=1)).differentiable one_ne_zero w).hasFDerivAt
    convert hv.comp_hasDerivAt 0 hW using 1 <;> first | rfl | simp only [map_smul]
  have hD:HasDerivAt (fun s=>1-dot n (velocity (W s)))
      (-(d/D)*dot n (fderiv ℝ velocity w K)) 0:=by
    have hh:=(hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_dot (hasDerivAt_const 0 n) ha)
    convert hh using 1 <;> first | rfl | simp only [dot_zero_left_rvm,add_zero,dot_smul_right,zero_sub,neg_mul]
  have heD:=angularCoordinate_log_deriv hD (by rw [hw0]; exact cone_denom_pos _ _ hn)
  simp only [hw0] at heD
  simp only [Fin.sum_univ_succ,Fin.isValue,physicalCutoffCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero,
    deriv_const,zero_div,abs_zero,zero_add]
  rw [heD]
  simpa only [neg_mul,neg_div,abs_neg,mul_comm] using receiver_cutoff_logarithmic_rate v w K n hn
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
lemma projected_physical_small_primitive {v W n:Vec} {w:ℝ}
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16≤‖W‖)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) :
    ‖angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖ ≤
      3136*Real.sqrt ((1-dot n (velocity v))/2):=by
  let θ:=Real.sqrt ((1-dot n (velocity v))/2)
  let φ:=Real.sqrt ((1-dot n (velocity W))/2)
  have hd:=cone_denom_pos v n hn
  have hD:=cone_denom_pos W n hn
  have hθ : 0<θ:=Real.sqrt_pos.mpr (by positivity)
  have hφ : 0<φ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=(1-dot n (velocity v))/2:=Real.sq_sqrt (by positivity)
  have hφsq : φ^2=(1-dot n (velocity W))/2:=Real.sq_sqrt (by positivity)
  have hθφ : θ≤φ:=Real.sqrt_le_sqrt (by linarith)
  have hun : ‖velocity v-n‖≤4*θ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one _).le hn.le (by positivity)
    rw [dot_comm]
    nlinarith
  have han : ‖velocity W-n‖≤4*φ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one _).le hn.le (by positivity)
    rw [dot_comm]
    nlinarith
  have he:=small_deficit_difference hn hθ.le hφ.le hθφ hd.le (by nlinarith) hun han
  simpa only [one_div_one,one_smul,div_one,mul_one] using
    projected_primitive_highband_kernel (w:=w) (f:=1) (r:=1) hw hW (by norm_num) (by norm_num)
      hθ.le hφ (by nlinarith) hun han he
lemma projected_physical_cutoff_cost {v W n:Vec} {w r f c L:ℝ}
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16≤‖W‖) (hr:0<r) (hf:0≤ f)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (hL : |L|≤ c):let θ:=Real.sqrt ((1-dot n (velocity v))/2)
    let φ:=Real.sqrt ((1-dot n (velocity W))/2)
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*L) •
      angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖ ≤
      3136*(f/r)*(φ^2/θ)*c:=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity W)
  let θ:=Real.sqrt (d/2)
  let φ:=Real.sqrt (D/2)
  have hd:0<d:=cone_denom_pos v n hn
  have hD:0<D:=cone_denom_pos W n hn
  have hθ : 0<θ:=Real.sqrt_pos.mpr (by positivity)
  have hφ : 0<φ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=d/2:=Real.sq_sqrt (by positivity)
  have hφsq : φ^2=D/2:=Real.sq_sqrt (by positivity)
  have hcb:0≤ c:=(abs_nonneg _).trans hL
  have hp:=projected_physical_small_primitive hn hw hW hsmall
  change ‖(f*D/(r*d)*L) • _‖≤3136*(f/r)*(φ^2/θ)*c
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤ f*D/(r*d))]
  calc
    _ ≤ (f*D/(r*d)*c)*(3136*θ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hp (norm_nonneg _) (by positivity)
    _ = _:=by
      have he:d=2*θ^2:=by linarith
      have hE:D=2*φ^2:=by linarith
      rw [he,hE]
      field_simp
lemma projected_receiver_cutoff_cost {C T r f w:ℝ} {n v W K:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16≤‖W‖) (hr:0<r) (hf:0≤ f)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (Q:Set (Fin 4→ℕ)):let θ:=Real.sqrt ((1-dot n (velocity v))/2)
    let φ:=Real.sqrt ((1-dot n (velocity W))/2)
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffReceiverTangent ((1-dot n (velocity v))/(1-dot n (velocity W))) K)) •
      angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖ ≤
      1960000*C*f*θ*‖K‖/(r*q W*φ):=by
  have hd:=cone_denom_pos v n hn
  have hD:=cone_denom_pos W n hn
  have hθ : 0<Real.sqrt ((1-dot n (velocity v))/2):=Real.sqrt_pos.mpr (by positivity)
  have hφ : 0<Real.sqrt ((1-dot n (velocity W))/2):=Real.sqrt_pos.mpr (by positivity)
  have hb:=projected_physical_cutoff_cost hn hw hW hr hf hsmall
    (stateCutoff_receiver_bound (T:=T) (v:=v) (w:=W) (K:=K) hC0 hC hr hn Q)
  exact hb.trans_eq (by field_simp; ring)
def dyadicSelectionBoundary {ι : Type*} (Q:Set (ι→ℕ)):Set (ι→ℕ) :=
  {k | (∃j∈Q,∀i,j i≤ k i+2 ∧ k i≤ j i+2) ∧
       (∃j∉Q,∀i,j i≤ k i+2 ∧ k i≤ j i+2)}
lemma projected_receiver_cutoff_bin_cost {A T r f w θ φ : ℝ} {n v W K:Vec}
    (hA0:0 ≤ A) (hA:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x| ≤ A)
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16 ≤ ‖W‖) (hr:0<r) (hf:0 ≤ f)
    (hθ : 0 ≤ θ) (hφ : 0<φ) (hd:1-dot n (velocity v) ≤ 8*θ^2)
    (hD : φ^2/2 ≤ 1-dot n (velocity W))
    (hsmall:1-dot n (velocity v) ≤ 1-dot n (velocity W)) (Q:Set (Fin 4→ℕ)) :
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffReceiverTangent ((1-dot n (velocity v))/(1-dot n (velocity W))) K)) •
      angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖  ≤
      (125440000*A*θ/(w*φ)*‖K‖/r)*f:=by
  let θa:=Real.sqrt ((1-dot n (velocity v))/2)
  let φa:=Real.sqrt ((1-dot n (velocity W))/2)
  have hθa:0 ≤ θa:=Real.sqrt_nonneg _
  have hφa:0<φa:=Real.sqrt_pos.mpr (div_pos (cone_denom_pos W n hn) (by norm_num))
  have hθl : θa ≤ 2*θ:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  have hφl : φ/2 ≤ φa:=by
    apply (Real.le_sqrt (by positivity) (div_nonneg (cone_denom_pos W n hn).le (by norm_num))).mpr
    nlinarith
  have hq:w/16 ≤ q W:=hW.trans (norm_lt_q _).le
  have hb:=projected_receiver_cutoff_cost (T:=T) (K:=K) hA0 hA hn hw hW hr hf hsmall Q
  change _ ≤ 1960000*A*f*θa*‖K‖/(r*q W*φa) at hb
  have hden:r*(w/16)*(φ/2) ≤ r*q W*φa:=by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hq hr.le) hφl (by positivity) (mul_nonneg hr.le (q_pos W).le)
  have hden0:0<r*(w/16)*(φ/2):=by positivity
  calc
    _  ≤  1960000*A*f*θa*‖K‖/(r*q W*φa):=hb
    _  ≤  1960000*A*f*(2*θ)*‖K‖/(r*(w/16)*(φ/2)):=by
      exact div_le_div₀ (by positivity) (by gcongr) hden0 hden
    _ = _:=by field_simp; ring
def physicalReceiverCutoffDensity (s:Solution) (X V:ℝ→Vec)
    (B:ClosedConeBin) (T w:ℝ) (Q:Set (Fin 4→ℕ)) (K:ℝ→Vec)
    (z:ConeCoordinate):ℝ≥0∞ :=
  ENNReal.ofReal ((z.1-z.2.1)^2) *
    ∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
      ENNReal.ofReal ‖(s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))*
        (1-dot z.2.2.1 (velocity (V z.1)))/((z.1-z.2.1)*(1-dot z.2.2.1 (velocity v)))*
        fderiv ℝ (stateCutoff T Q) (z.1-z.2.1,z.2.2.1,v,V z.1)
          (cutoffReceiverTangent ((1-dot z.2.2.1 (velocity v))/(1-dot z.2.2.1 (velocity (V z.1)))) (K z.1))) •
        angularMultiplierCLM w (V z.1) (signedPrimitive (velocity (V z.1)) (velocity v) z.2.2.1)‖
lemma physicalReceiverCutoffDensity_bound {s:Solution} {X V K:ℝ→Vec}
    {B:ClosedConeBin} {A T w θ φ : ℝ} {z:ConeCoordinate}
    (hA0:0 ≤ A) (hA:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x| ≤ A)
    (hw:0<w) (hv:w/16 ≤ ‖V z.1‖) (hr:0<z.1-z.2.1)
    (hθ : 0 ≤ θ) (hφ : 0<φ) (hd:B.dmax ≤ 8*θ^2)
    (hDlo : φ^2/2 ≤ 1-dot z.2.2.1 (velocity (V z.1)))
    (hsmall:B.dmax ≤ 1-dot z.2.2.1 (velocity (V z.1)))
    (hf:∀v,0 ≤ s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v)))
    (Q:Set (Fin 4→ℕ)):physicalReceiverCutoffDensity s X V B T w Q K z ≤
      ENNReal.ofReal (125440000*A*θ/(w*φ)*‖K z.1‖)*ENNReal.ofReal (z.1-z.2.1)*
        physicalBinDensity s X V B z.1 z.2.1 z.2.2:=by
  have hp:∀v∈coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
      ENNReal.ofReal ‖(s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))*
        (1-dot z.2.2.1 (velocity (V z.1)))/((z.1-z.2.1)*(1-dot z.2.2.1 (velocity v)))*
        fderiv ℝ (stateCutoff T Q) (z.1-z.2.1,z.2.2.1,v,V z.1)
          (cutoffReceiverTangent ((1-dot z.2.2.1 (velocity v))/(1-dot z.2.2.1 (velocity (V z.1)))) (K z.1))) •
        angularMultiplierCLM w (V z.1) (signedPrimitive (velocity (V z.1)) (velocity v) z.2.2.1)‖ ≤
      ENNReal.ofReal (125440000*A*θ/(w*φ)*‖K z.1‖/(z.1-z.2.1))*
        ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):=by
    intro v hvbin
    rw [←ENNReal.ofReal_mul (by positivity:0 ≤ 125440000*A*θ/(w*φ)*‖K z.1‖/(z.1-z.2.1))]
    exact ENNReal.ofReal_le_ofReal (projected_receiver_cutoff_bin_cost hA0 hA (sphere_norm z.2.2)
      hw hv hr (hf v) hθ hφ (hvbin.2.1.2.trans hd) hDlo (hvbin.2.1.2.trans hsmall) Q)
  unfold physicalReceiverCutoffDensity
  calc
    _  ≤  ENNReal.ofReal ((z.1-z.2.1)^2)* ∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
        ENNReal.ofReal (125440000*A*θ/(w*φ)*‖K z.1‖/(z.1-z.2.1))*
          ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))) :=
      mul_le_mul' le_rfl (setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _) hp)
    _ = _:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,←ENNReal.ofReal_mul (sq_nonneg _)]
      have he:(z.1-z.2.1)^2*(125440000*A*θ/(w*φ)*‖K z.1‖/(z.1-z.2.1))=
          (125440000*A*θ/(w*φ)*‖K z.1‖)*(z.1-z.2.1):=by field_simp [hr.ne']
      rw [he,ENNReal.ofReal_mul (by positivity:0 ≤ 125440000*A*θ/(w*φ)*‖K z.1‖)]
      rfl
lemma physicalReceiverCutoff_near {s:Solution} {T:ℝ} (hs:EnergyPrefix s T)
    {X V K:ℝ→Vec} (hV:Measurable V) (hK:Measurable K) (B:ClosedConeBin)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T)
    {A w C p θ φ : ℝ}
    (hA0:0 ≤ A) (hA:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x| ≤ A) (hw:0<w) (hC:0 ≤ C) (hp:0 ≤ p) (hθ : 0 ≤ θ) (hφ : 0<φ)
    (hsmall:B.dmax ≤ B.Dmin) (hr:0<B.rmin) (hDlo : φ^2/2 ≤ B.Dmin)
    (hDhi:B.Dmax ≤ 8*φ^2) (hd:B.dmax ≤ 8*θ^2)
    (hband:∀t∈J,w/16 ≤ ‖V t‖)
    (Q:Set (Fin 4→ℕ))
    (hdensity:∀z∈physicalBinBase V B J,
      physicalBinDensity s X V B z.1 z.2.1 z.2.2 ≤ ENNReal.ofReal (128*C*p^3*θ^2)):(∫⁻z:ConeCoordinate,physicalReceiverCutoffDensity s X V B T w Q K z
      ∂physicalBinMeasure V B J) ≤
    (∫⁻t in J,ENNReal.ofReal ‖K t‖)*
      ENNReal.ofReal ((125440000*49152)*A*C*(p*θ)^3*φ/w*B.rmax*(B.rmax-B.rmin)):=by
  by_cases hwidth:B.rmin ≤ B.rmax
  · have hb:=physicalBin_radial_density_near hV B hJ hC hp hθ hφ.le (hr.le.trans hwidth) hDhi hdensity hK.norm.ennreal_ofReal
    calc
      _  ≤  ∫⁻z:ConeCoordinate,ENNReal.ofReal (125440000*A*θ/(w*φ))*
          (ENNReal.ofReal ‖K z.1‖*ENNReal.ofReal (z.1-z.2.1)*physicalBinDensity s X V B z.1 z.2.1 z.2.2)
          ∂physicalBinMeasure V B J:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV B hJ)] with z hz
        have hzT:z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩
        have hk:=physicalReceiverCutoffDensity_bound (X:=X) (s:=s) (z:=z) (K:=K) (T:=T) hA0 hA hw (hband z.1 hz.1)
          (hr.trans_le hz.2.2.1.1) hθ hφ hd (hDlo.trans hz.2.2.2.2.1)
          (hsmall.trans hz.2.2.2.2.1) (fun v=>hs.nonnegative _ hzT _) Q
        rw [ENNReal.ofReal_mul (by positivity:0 ≤ 125440000*A*θ/(w*φ))] at hk
        convert hk using 1; ac_rfl
      _ = ENNReal.ofReal (125440000*A*θ/(w*φ))*
          (∫⁻z:ConeCoordinate,ENNReal.ofReal ‖K z.1‖*ENNReal.ofReal (z.1-z.2.1)*physicalBinDensity s X V B z.1 z.2.1 z.2.2
            ∂physicalBinMeasure V B J):=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _  ≤  ENNReal.ofReal (125440000*A*θ/(w*φ))*((∫⁻t in J,ENNReal.ofReal ‖K t‖)*
          ENNReal.ofReal (49152*C*p^3*θ^2*φ^2*B.rmax*(B.rmax-B.rmin))):=mul_le_mul' le_rfl hb
      _ = _:=by
        have he:(125440000*49152)*A*C*(p*θ)^3*φ/w*B.rmax*(B.rmax-B.rmin)=
            (125440000*A*θ/(w*φ))*(49152*C*p^3*θ^2*φ^2*B.rmax*(B.rmax-B.rmin)):=by
          field_simp
        rw [he,ENNReal.ofReal_mul (by positivity:0 ≤ 125440000*A*θ/(w*φ))]
        ac_rfl
  · have he:physicalBinBase V B J=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hwidth (hz.2.2.1.1.trans hz.2.2.1.2)
    simp only [physicalBinMeasure,he,Measure.restrict_empty,lintegral_zero_measure]
    exact bot_le
lemma Admissible.receiver_cutoff_near_constant {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0 ≤ C ∧ ∀(s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(X V K:ℝ→Vec) (B:ClosedConeBin) (J:Set ℝ) (w p θ φ : ℝ)
        (Q:Set (Fin 4→ℕ)),
      Measurable V → Measurable K → MeasurableSet J → J⊆Icc 0 T →
      0<w → 0 ≤ p → 0 ≤ θ → 0<φ → B.dmax ≤ B.Dmin → 0<B.rmin →
      φ^2/2 ≤ B.Dmin → B.Dmax ≤ 8*φ^2 → B.dmax ≤ 8*θ^2 → B.qmax ≤ p →
      (∀t∈J,w/16 ≤ ‖V t‖) →
      (∫⁻z:ConeCoordinate,physicalReceiverCutoffDensity s X V B T w Q K z
        ∂physicalBinMeasure V B J) ≤
      (∫⁻t in J,ENNReal.ofReal ‖K t‖)*
        ENNReal.ofReal (C*(p*θ)^3*φ/w*B.rmax*(B.rmax-B.rmin)):=by
  obtain ⟨A,hA,hAb⟩:=dyadicFactor_log_derivative_bound
  obtain ⟨C,hC,hb⟩:=hd₀.uniform_particle_density_constant
  refine ⟨(125440000*49152)*A*C,by positivity,?_⟩
  intro s T F hs h0 X V K B J w p θ φ Q hV hK hJ hJT hw hp hθ hφ hsmall hr hDlo hDhi hd hq hband
  apply physicalReceiverCutoff_near hs hV hK B hJ hJT hA hAb hw hC hp hθ hφ hsmall hr hDlo hDhi hd hband Q
  intro z hz
  exact coneBin_density_small_bound (sphere_norm z.2.2).le hp hθ hC hq hd
    (fun v=>(hb s T F hs h0 z.2.1 ⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩ _).2)
def representativeClosedBin (T w:ℝ) (k:Fin 4→ℕ):ClosedConeBin where
 rmin:=max 1 T*cappedRepresentative (k 3)/2
 rmax:=2*max 1 T*cappedRepresentative (k 3)
 qmin:=sourceRepresentative (k 0)/128
 qmax:=sourceRepresentative (k 0)/32
 wmin:=w/8
 wmax:=8*w
 dmin:=cappedRepresentative (k 1)^2/2
 dmax:=8*cappedRepresentative (k 1)^2
 Dmin:=cappedRepresentative (k 2)^2/2
 Dmax:=8*cappedRepresentative (k 2)^2
 emin:=0
 emax:=2
lemma representativeClosedBin_radius_pos (T w:ℝ) (k:Fin 4→ℕ):0<(representativeClosedBin T w k).rmin:=by
 have h:0 < max (1:ℝ) T:=zero_lt_one.trans_le (le_max_left _ _)
 dsimp [representativeClosedBin,cappedRepresentative]
 positivity
lemma velocity_deficit_mem_unit2 (v w:Vec):1-dot (velocity w) (velocity v)∈Icc (0:ℝ) 2:=by
 have hd:=abs_real_inner_le_norm (velocity w) (velocity v)
 rw [←dot_eq_inner] at hd
 have hn:‖velocity w‖*‖velocity v‖≤1 :=
  (mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one w).le).trans
   (norm_velocity_lt_one v).le
 have ha:=(abs_le.mp (hd.trans hn))
 constructor <;> linarith
lemma physicalCutoff_positive_closedBin {T w t σ:ℝ} {V:ℝ→Vec} {J:Set ℝ} (ht:t∈J) (hσ:σ∈Icc 0 t) (hband:q (V t)∈Icc (w/8) (8*w)) {k:Fin 4→ℕ} {n:Sphere} {v:Vec} (hk:0<dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))):(t,σ,n)∈physicalBinBase V (representativeClosedBin T w k) J ∧ v∈coneBinMomentumSet (representativeClosedBin T w k) n.1 (velocity (V t)):=by
 have hh:=dyadicMultiFactor_positive_bands hk
 have hq:=dyadicBand_source_range (show DyadicBand (k 0) (1/q v) from hh 0)
 have hd:=dyadicBand_angular_range (cone_denom_pos v n.1 (sphere_norm n)).le
  (show DyadicBand (k 1) (Real.sqrt ((1-dot n.1 (velocity v))/2)) from hh 1)
 have hD:=dyadicBand_angular_range (cone_denom_pos (V t) n.1 (sphere_norm n)).le
  (show DyadicBand (k 2) (Real.sqrt ((1-dot n.1 (velocity (V t)))/2)) from hh 2)
 have hr:=dyadicBand_radius_range
  (show DyadicBand (k 3) ((t-σ)/max 1 T) from hh 3)
 exact ⟨⟨ht,hσ,hr,hband,hD⟩,⟨hq,hd,velocity_deficit_mem_unit2 v (V t)⟩⟩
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
lemma finset_subset_dyadicBox {ι : Type*} [Fintype ι] (S:Finset (ι→ℕ)):∃M:ℕ,S⊆dyadicBox ι M:=by
  classical
  obtain ⟨M,hM⟩:=(S.biUnion (fun k=>Finset.univ.image k)).exists_nat_subset_range
  refine ⟨M,?_⟩
  intro k hk
  simp only [dyadicBox,Fintype.mem_piFinset]
  intro i
  apply hM
  exact Finset.mem_biUnion.mpr ⟨k,hk,Finset.mem_image.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩
def directionWeightMajorant (N:ℕ) (k:Fin 4→ℕ):ℝ :=
  (if k 0<N then 1 else 0)*(if k 1<N then 1 else 0)*
    (1/2:ℝ)^(k 2)*Real.sqrt ((1/2:ℝ)^(k 3))
lemma directionWeightMajorant_nonneg (N:ℕ) (k:Fin 4→ℕ):0≤ directionWeightMajorant N k:=by
  unfold directionWeightMajorant
  positivity
lemma sum_range_indicator_lt (M N:ℕ):(∑i∈Finset.range M,if i<N then (1:ℝ) else 0)≤ N:=by
  classical
  rw [Finset.sum_boole,Nat.cast_le]
  have h:(Finset.range M).filter (fun i=>i<N)⊆Finset.range N:=by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  simpa only [Finset.card_range] using Finset.card_le_card h
lemma sum_directionWeightMajorant_box (M N:ℕ):∑k∈dyadicBox (Fin 4) M,directionWeightMajorant N k≤8*(N:ℝ)^2:=by
  classical
  let g:Fin 4→ℕ→ℝ:=![fun i=>if i<N then 1 else 0,
    fun i=>if i<N then 1 else 0,fun i=>(1/2:ℝ)^i,fun i=>Real.sqrt ((1/2:ℝ)^i)]
  have he:∑k∈dyadicBox (Fin 4) M,directionWeightMajorant N k=
      ∏j,∑i∈Finset.range M,g j i:=by
    have heq:(instDecidableEqFin 4:DecidableEq (Fin 4))=
        (fun a b=>Classical.propDecidable (a=b)):=Subsingleton.elim _ _
    have hh:=Finset.sum_prod_piFinset (Finset.range M) g
    rw [heq] at hh
    simpa [dyadicBox,Fin.prod_univ_four,directionWeightMajorant,g] using hh
  rw [he,Fin.prod_univ_four]
  change (∑i∈Finset.range M,if i<N then (1:ℝ) else 0)*
    (∑i∈Finset.range M,if i<N then (1:ℝ) else 0)*
    (∑i∈Finset.range M,(1/2:ℝ)^i)*(∑i∈Finset.range M,Real.sqrt ((1/2:ℝ)^i))≤_
  have hN:0≤(∑i∈Finset.range M,if i<N then (1:ℝ) else 0) :=
    Finset.sum_nonneg (fun i _=>by positivity)
  have ha:0≤∑i∈Finset.range M,(1/2:ℝ)^i:=Finset.sum_nonneg (fun i _=>by positivity)
  have hs:0≤∑i∈Finset.range M,Real.sqrt ((1/2:ℝ)^i):=Finset.sum_nonneg (fun i _=>by positivity)
  have h:=mul_le_mul
    (mul_le_mul (mul_le_mul (sum_range_indicator_lt M N) (sum_range_indicator_lt M N) hN (by positivity))
      (sum_angular_half_decay M) ha (by positivity))
    (sum_radial_half_decay M) hs (by positivity)
  exact h.trans_eq (by ring)
lemma sum_directionWeightMajorant (S:Finset (Fin 4→ℕ)) (N:ℕ):∑k∈S,directionWeightMajorant N k≤8*(N:ℝ)^2:=by
  obtain ⟨M,hM⟩:=finset_subset_dyadicBox S
  exact (Finset.sum_le_sum_of_subset_of_nonneg hM
    (fun k _ _=>directionWeightMajorant_nonneg N k)).trans (sum_directionWeightMajorant_box M N)
lemma tsum_directionWeightMajorant (N:ℕ):(∑'k:Fin 4→ℕ,ENNReal.ofReal (directionWeightMajorant N k))≤ ENNReal.ofReal (8*(N:ℝ)^2):=by
  have hs:Summable (directionWeightMajorant N) :=
    summable_of_sum_le (directionWeightMajorant_nonneg N) (fun S=>sum_directionWeightMajorant S N)
  rw [←ENNReal.ofReal_tsum_of_nonneg (directionWeightMajorant_nonneg N) hs]
  exact ENNReal.ofReal_le_ofReal (hs.tsum_le_of_sum_le (fun S=>sum_directionWeightMajorant S N))
lemma sourceRepresentative_le_four {a b:ℕ} (h:a ≤ b+2):sourceRepresentative a ≤ 4*sourceRepresentative b:=by
  have hp:=pow_le_pow_right₀ (by norm_num:(1:ℝ) ≤ 2) h
  dsimp only [sourceRepresentative]
  calc
    64*(2:ℝ)^a ≤ 64*(2:ℝ)^(b+2):=mul_le_mul_of_nonneg_left hp (by norm_num)
    _ = _:=by rw [pow_add]; ring
lemma cappedRepresentative_le_four {a b:ℕ} (h:b ≤ a+2):cappedRepresentative a ≤ 4*cappedRepresentative b:=by
  have hp:=pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 2⁻¹) (by norm_num:(2:ℝ)⁻¹ ≤ 1) h
  dsimp only [cappedRepresentative]
  rw [pow_add] at hp
  norm_num at hp
  nlinarith
lemma dyadicSelectionBoundary_direction {T κ : ℝ} (hκ : 0 ≤ κ)
    {Q:Set (Fin 4→ℕ)}
    (hQ:∀j∈Q,cappedRepresentative (j 1) ≤ κ*cappedRepresentative (j 2) ∧
      sourceRepresentative (j 0)*cappedRepresentative (j 1)*
        Real.sqrt (max 1 T*cappedRepresentative (j 3)) ≤ 1)
    {k:Fin 4→ℕ} (hk:k∈dyadicSelectionBoundary Q):cappedRepresentative (k 1) ≤ 16*κ*cappedRepresentative (k 2) ∧
      sourceRepresentative (k 0)*cappedRepresentative (k 1)*
        Real.sqrt (max 1 T*cappedRepresentative (k 3)) ≤ 32:=by
  obtain ⟨⟨j,hj,hnear⟩,_⟩:=hk
  have hT:0 ≤ max (1:ℝ) T:=le_trans (by norm_num) (le_max_left _ _)
  have hc (i:Fin 4):0<cappedRepresentative (j i):=by dsimp [cappedRepresentative]; positivity
  have hp:0<sourceRepresentative (j 0):=by dsimp [sourceRepresentative]; positivity
  have hφ:=cappedRepresentative_le_four (hnear 2).2
  have hθ:=cappedRepresentative_le_four (hnear 1).1
  have hr:=cappedRepresentative_le_four (hnear 3).1
  have hq:=sourceRepresentative_le_four (hnear 0).2
  have hsqrt:Real.sqrt (max 1 T*cappedRepresentative (k 3)) ≤
      2*Real.sqrt (max 1 T*cappedRepresentative (j 3)):=by
    calc
      _ ≤ Real.sqrt (max 1 T*(4*cappedRepresentative (j 3))) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hr hT)
      _ = _:=by
        rw [show max 1 T*(4*cappedRepresentative (j 3))=4*(max 1 T*cappedRepresentative (j 3)) by ring,
          Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4)]
        norm_num
  constructor
  · calc
      _ ≤ 4*cappedRepresentative (j 1):=hθ
      _ ≤ 4*(κ*cappedRepresentative (j 2)):=mul_le_mul_of_nonneg_left (hQ j hj).1 (by norm_num)
      _ ≤ 4*(κ*(4*cappedRepresentative (k 2))):=by gcongr
      _ = _:=by ring
  · have hkc (i:Fin 4):0<cappedRepresentative (k i):=by dsimp [cappedRepresentative]; positivity
    have hkp:0<sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
    calc
      _ ≤ (4*sourceRepresentative (j 0))*(4*cappedRepresentative (j 1))*
          (2*Real.sqrt (max 1 T*cappedRepresentative (j 3))) :=
          mul_le_mul (mul_le_mul hq hθ (hkc 1).le (by positivity)) hsqrt
            (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hc 1).le))
      _ = 32*(sourceRepresentative (j 0)*cappedRepresentative (j 1)*
          Real.sqrt (max 1 T*cappedRepresentative (j 3))):=by ring
      _ ≤ 32*1:=mul_le_mul_of_nonneg_left (hQ j hj).2 (by norm_num)
      _ = _:=by norm_num
lemma representativeClosedBin_small_of_angle {T w:ℝ} {k:Fin 4→ℕ}
    (h:cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/4):(representativeClosedBin T w k).dmax ≤ (representativeClosedBin T w k).Dmin:=by
  have hc (i:Fin 4):0<cappedRepresentative (k i):=by dsimp [cappedRepresentative]; positivity
  dsimp only [representativeClosedBin]
  nlinarith [mul_self_le_mul_self (hc 1).le h]
lemma dyadicSelectionBoundary_small {T w κ : ℝ} (hκ : 0 ≤ κ) (hκsmall : κ ≤ 1/64)
    {Q:Set (Fin 4→ℕ)}
    (hQ:∀j∈Q,cappedRepresentative (j 1) ≤ κ*cappedRepresentative (j 2) ∧
      sourceRepresentative (j 0)*cappedRepresentative (j 1)*
        Real.sqrt (max 1 T*cappedRepresentative (j 3)) ≤ 1)
    {k:Fin 4→ℕ} (hk:k∈dyadicSelectionBoundary Q):(representativeClosedBin T w k).dmax ≤ (representativeClosedBin T w k).Dmin:=by
  have h:=(dyadicSelectionBoundary_direction hκ hQ hk).1
  apply representativeClosedBin_small_of_angle
  have hc:0<cappedRepresentative (k 2):=by dsimp [cappedRepresentative]; positivity
  nlinarith [mul_le_mul_of_nonneg_right hκsmall hc.le]
lemma relaxed_representative_moving_bound {T C w:ℝ} {k:Fin 4→ℕ} {N:ℕ}
    (hC:0 ≤ C) (hw:0 ≤ w) (h0:k 0<N) (h1:k 1<N)
    (hsel:sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3)) ≤ 32):C*(sourceRepresentative (k 0)*cappedRepresentative (k 1))^3*
      cappedRepresentative (k 2)/w*(representativeClosedBin T w k).rmax*
      ((representativeClosedBin T w k).rmax-(representativeClosedBin T w k).rmin) ≤
      (131072*C*Real.sqrt (max 1 T)/w)*directionWeightMajorant N k:=by
  have hT:0 < max (1:ℝ) T:=zero_lt_one.trans_le (le_max_left _ _)
  have hp:0<sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
  have hc (i:Fin 4):0<cappedRepresentative (k i):=by dsimp [cappedRepresentative]; positivity
  have hsel' : (sourceRepresentative (k 0)/32)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3)) ≤ 1:=by nlinarith
  have hb:=selected_moving_coefficient (C:=32768*C) (by positivity)
    (p:=sourceRepresentative (k 0)/32) (by positivity) (hc 1).le (hc 2).le hw
    (mul_nonneg hT.le (hc 3).le) hsel'
    (R:=(representativeClosedBin T w k).rmax) (r:=(representativeClosedBin T w k).rmin)
    (by exact mul_nonneg (mul_nonneg (by norm_num) hT.le) (hc 3).le)
    (by dsimp [representativeClosedBin]; nlinarith [mul_pos hT (hc 3)])
    (by dsimp [representativeClosedBin]; ring_nf; exact le_rfl)
    (by dsimp [representativeClosedBin]; nlinarith [mul_pos hT (hc 3)])
  calc
    _ = (32768*C)*((sourceRepresentative (k 0)/32)*cappedRepresentative (k 1))^3*
        cappedRepresentative (k 2)/w*(representativeClosedBin T w k).rmax*
        ((representativeClosedBin T w k).rmax-(representativeClosedBin T w k).rmin):=by ring
    _ ≤ 4*(32768*C)*Real.sqrt (max 1 T*cappedRepresentative (k 3))*cappedRepresentative (k 2)/w:=hb
    _ = _:=by
      rw [Real.sqrt_mul hT.le]
      simp only [directionWeightMajorant,ite_eq_left h0,ite_eq_left h1,one_mul,cappedRepresentative]
      norm_num
      ring
def receiverBoundaryBinCost (s:Solution) (X V K:ℝ→Vec) (T w:ℝ)
    (J:Set ℝ) (Q:Set (Fin 4→ℕ)) (k:Fin 4→ℕ):ℝ≥0∞ :=
  ∫⁻z:ConeCoordinate,physicalReceiverCutoffDensity s X V
    (representativeClosedBin T w k) T w Q K z
    ∂physicalBinMeasure V (representativeClosedBin T w k) J
lemma Admissible.receiver_cutoff_boundary_sum {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0 ≤ C ∧ ∀(s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(X V K:ℝ→Vec) (J:Set ℝ) (w κ : ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)),
      Measurable V → Measurable K → MeasurableSet J → J⊆Icc 0 T →
      0<w → 0 ≤ κ → κ ≤ 1/64 →
      (∀j∈Q,cappedRepresentative (j 1) ≤ κ*cappedRepresentative (j 2) ∧
        sourceRepresentative (j 0)*cappedRepresentative (j 1)*
          Real.sqrt (max 1 T*cappedRepresentative (j 3)) ≤ 1) →
      (∀t∈J,w/16 ≤ ‖V t‖) →
      (∑'k:Fin 4→ℕ,(dyadicSelectionBoundary Q∩{k | k 0<N ∧ k 1<N}).indicator
        (receiverBoundaryBinCost s X V K T w J Q) k) ≤
      (∫⁻t in J,ENNReal.ofReal ‖K t‖)*
        ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2/w):=by
  classical
  obtain ⟨C,hC,hnear⟩:=hd₀.receiver_cutoff_near_constant
  refine ⟨1048576*C,by positivity,?_⟩
  intro s T F hs h0 X V K J w κ N Q hV hK hJ hJT hw hκ hκsm hQ hband
  let W:=∫⁻t in J,ENNReal.ofReal ‖K t‖
  have hb (k:Fin 4→ℕ) (hk:k∈dyadicSelectionBoundary Q) (hk0:k 0<N) (hk1:k 1<N):receiverBoundaryBinCost s X V K T w J Q k ≤
        W*(ENNReal.ofReal (131072*C*Real.sqrt (max 1 T)/w)*ENNReal.ofReal (directionWeightMajorant N k)):=by
    have hc (i:Fin 4):0<cappedRepresentative (k i):=by dsimp [cappedRepresentative]; positivity
    have hp:0<sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
    have hn:=hnear s T F hs h0 X V K (representativeClosedBin T w k) J w
      (sourceRepresentative (k 0)) (cappedRepresentative (k 1)) (cappedRepresentative (k 2)) Q
      hV hK hJ hJT hw hp.le (hc 1).le (hc 2)
      (dyadicSelectionBoundary_small hκ hκsm hQ hk) (representativeClosedBin_radius_pos T w k)
      le_rfl le_rfl le_rfl (by change sourceRepresentative (k 0)/32 ≤ sourceRepresentative (k 0); linarith) hband
    refine hn.trans (mul_le_mul' (a:=W) (b:=W) le_rfl ?_)
    rw [←ENNReal.ofReal_mul (by positivity:0 ≤ 131072*C*Real.sqrt (max 1 T)/w)]
    exact ENNReal.ofReal_le_ofReal (relaxed_representative_moving_bound hC hw.le hk0 hk1
      (dyadicSelectionBoundary_direction hκ hQ hk).2)
  calc
    _ ≤ ∑'k:Fin 4→ℕ,W*(ENNReal.ofReal (131072*C*Real.sqrt (max 1 T)/w)*
        ENNReal.ofReal (directionWeightMajorant N k)):=by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk:k∈dyadicSelectionBoundary Q∩{k | k 0<N ∧ k 1<N}
      · simpa only [indicator_of_mem hk] using hb k hk.1 hk.2.1 hk.2.2
      · rw [indicator_of_notMem hk]
        exact bot_le
    _ = W*(ENNReal.ofReal (131072*C*Real.sqrt (max 1 T)/w)*
        ∑'k:Fin 4→ℕ,ENNReal.ofReal (directionWeightMajorant N k)):=by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    _ ≤ W*(ENNReal.ofReal (131072*C*Real.sqrt (max 1 T)/w)*ENNReal.ofReal (8*(N:ℝ)^2)) :=
      mul_le_mul' (a:=W) (b:=W) le_rfl (mul_le_mul' (a:=ENNReal.ofReal (131072*C*Real.sqrt (max 1 T)/w))
        (b:=ENNReal.ofReal (131072*C*Real.sqrt (max 1 T)/w)) le_rfl (tsum_directionWeightMajorant N))
    _ = _:=by
      rw [←ENNReal.ofReal_mul (by positivity:0 ≤ 131072*C*Real.sqrt (max 1 T)/w)]
      congr 2
      ring
lemma source_angle_coordinate_lower (v n:Vec) (hn:‖n‖=1):1/2≤q v*Real.sqrt ((1-dot n (velocity v))/2):=by
 have hq:=q_pos v
 have hv:=norm_velocity_lt_one v
 have hdot:=dot_le_norm n (velocity v)
 rw [hn,one_mul] at hdot
 have hs:=velocity_self v
 rw [dot_self] at hs
 have hinv:(q v)^2*((q v)⁻¹)^2=1:=by field_simp
 have hd:((q v)⁻¹)^2≤2*(1-dot n (velocity v)):=by
  nlinarith [sq_nonneg (1-‖velocity v‖)]
 have hdq:=mul_le_mul_of_nonneg_left hd (sq_nonneg (q v))
 rw [hinv] at hdq
 have hroot:=Real.sq_sqrt (div_nonneg (cone_denom_pos v n hn).le (by norm_num:(0:ℝ)≤2))
 have hp:0≤q v*Real.sqrt ((1-dot n (velocity v))/2):=by positivity
 have hsq:1≤4*(q v*Real.sqrt ((1-dot n (velocity v))/2))^2:=by
  nlinarith [sq_nonneg (q v)]
 nlinarith
lemma source_energy_index_lt {n N:ℕ} {v:Vec} (h:DyadicBand n (1/q v)) (hP:1024*q v≤(2:ℝ)^N):n<N:=by
 by_contra hc
 have hn:N≤n:=Nat.le_of_not_gt hc
 have hpow:(2:ℝ)^N≤(2:ℝ)^n:=pow_le_pow_right₀ (by norm_num) hn
 have hr:=(dyadicBand_source_range h).1
 dsimp [sourceRepresentative] at hr
 nlinarith [q_pos v]
lemma source_angle_index_lt {n N:ℕ} {v nu:Vec} (hnu:‖nu‖=1) (h:DyadicBand n (Real.sqrt ((1-dot nu (velocity v))/2))) (hP:1024*q v≤(2:ℝ)^N):n<N:=by
 by_contra hc
 have hn:N≤n:=Nat.le_of_not_gt hc
 have hpow:(2:ℝ)^N≤(2:ℝ)^n:=pow_le_pow_right₀ (by norm_num) hn
 have hm:=mul_le_mul_of_nonneg_right (hP.trans hpow)
  (Real.sqrt_nonneg ((1-dot nu (velocity v))/2))
 have hl:=source_angle_coordinate_lower v nu hnu
 nlinarith [h.2]
lemma physicalCutoff_positive_source_indices {T r:ℝ} {v w n:Vec} {k:Fin 4→ℕ} {N:ℕ} (hn:‖n‖=1) (hP:1024*q v≤(2:ℝ)^N) (hk:0<dyadicMultiFactor k (physicalCutoffCoordinates T r n v w)):k 0<N ∧ k 1<N:=by
 have hb:=dyadicMultiFactor_positive_bands hk
 exact ⟨source_energy_index_lt (hb 0) hP,source_angle_index_lt hn (hb 1) hP⟩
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
lemma measurableSet_coneMomentumFiber {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin):MeasurableSet {p:ConeCoordinate×Vec | p.2∈coneBinMomentumSet B p.1.2.2.1 (velocity (V p.1.1))}:=by
 have hn:Measurable (fun p:ConeCoordinate×Vec=>p.1.2.2.1) :=
  measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
 have hv:Measurable (fun p:ConeCoordinate×Vec=>velocity p.2) :=
  (contDiff_velocity (k:=0)).continuous.measurable.comp measurable_snd
 have ha:Measurable (fun p:ConeCoordinate×Vec=>velocity (V p.1.1)) :=
  (contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst.fst)
 exact (measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp measurable_snd)).inter
  ((measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hv)))).inter
   (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (ha.prodMk hv)))))
def physicalBinPhaseSet (V:ℝ→Vec) (B:ClosedConeBin) (J:Set ℝ):Set TrianglePhase :=
 {p | p.1∈physicalBinBase V B J ∧ p.2∈coneBinMomentumSet B p.1.2.2.1 (velocity (V p.1.1))}
lemma measurableSet_physicalBinPhaseSet {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J):MeasurableSet (physicalBinPhaseSet V B J) :=
 ((measurableSet_physicalBinBase hV B hJ).preimage measurable_fst).inter
  (measurableSet_coneMomentumFiber hV B)
lemma physicalBinPhase_integral {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {g:TrianglePhase→ℝ≥0∞} (hg:Measurable g):(∫⁻p in physicalBinPhaseSet V B J,g p ∂trianglePhaseMeasure)= ∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),g (z,v) ∂volume ∂physicalBinMeasure V B J:=by
  classical
  rw [←lintegral_indicator (measurableSet_physicalBinPhaseSet hV B hJ)]
  rw [trianglePhaseMeasure,lintegral_prod _ (hg.indicator (measurableSet_physicalBinPhaseSet hV B hJ)).aemeasurable]
  rw [physicalBinMeasure,←lintegral_indicator (measurableSet_physicalBinBase hV B hJ)]
  apply lintegral_congr
  intro z
  by_cases hz:z∈physicalBinBase V B J
  · rw [indicator_of_mem hz,←lintegral_indicator (measurableSet_coneBinMomentumSet B _ _)]
    apply lintegral_congr
    intro v
    by_cases hv:v∈coneBinMomentumSet B z.2.2.1 (velocity (V z.1))
    · rw [indicator_of_mem (show (z,v)∈physicalBinPhaseSet V B J from ⟨hz,hv⟩),indicator_of_mem hv]
    · rw [indicator_of_notMem (show (z,v)∉physicalBinPhaseSet V B J from fun h=>hv h.2),indicator_of_notMem hv]
  · rw [indicator_of_notMem hz]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ (fun v=>indicator_of_notMem (show (z,v)∉physicalBinPhaseSet V B J from fun h=>hz h.1) _)
lemma stateCutoff_derivative_physical_cover {T w t σ : ℝ} {V:ℝ→Vec}
    {J:Set ℝ} (ht:t∈J) (htT:t≤ T) (hσ : σ∈Ico 0 t)
    (hband:q (V t)∈Icc (w/8) (8*w)) {n:Sphere} {v:Vec} {N:ℕ}
    (hP:1024*q v≤(2:ℝ)^N) (Q:Set (Fin 4→ℕ)) (H:CutoffState)
    (hd:fderiv ℝ (stateCutoff T Q) (t-σ,n.1,v,V t) H≠0):∃k∈dyadicSelectionBoundary Q∩{k | k 0<N ∧ k 1<N},
      ((t,σ,n),v)∈physicalBinPhaseSet V (representativeClosedBin T w k) J:=by
  have hr:0<t-σ:=sub_pos.mpr hσ.2
  have hrT:t-σ ≤ max 1 T:=by linarith [hσ.1,le_max_right (1:ℝ) T]
  obtain ⟨j,hj,k,hk,hjp,hkp,_⟩:=stateCutoff_partial_boundary (z:=(t-σ,n.1,v,V t)) Q hr hrT (sphere_norm n) H hd
  have hnear:=dyadicMultiFactor_positive_index_comparison hjp hkp
  have hjb:j∈dyadicSelectionBoundary Q :=
    ⟨⟨j,hj,fun i=>⟨Nat.le_add_right (j i) 2,Nat.le_add_right (j i) 2⟩⟩,⟨k,hk,fun i=>hnear i⟩⟩
  exact ⟨j,⟨hjb,physicalCutoff_positive_source_indices (sphere_norm n) hP hjp⟩,
    physicalCutoff_positive_closedBin ht ⟨hσ.1,hσ.2.le⟩ hband hjp⟩
lemma physicalBinPhase_cover_lintegral {V:ℝ→Vec} (hV:Measurable V)
    {J:Set ℝ} (hJ:MeasurableSet J) (T w:ℝ) (R:Set (Fin 4→ℕ))
    {g:TrianglePhase→ℝ≥0∞} (hg:Measurable g)
    (hcover:∀p,g p≠0→∃k∈R,p∈physicalBinPhaseSet V (representativeClosedBin T w k) J):(∫⁻p,g p ∂trianglePhaseMeasure)≤
      ∑'k:Fin 4→ℕ,R.indicator (fun k=>
        ∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (representativeClosedBin T w k)
          z.2.2.1 (velocity (V z.1)),g (z,v) ∂volume
          ∂physicalBinMeasure V (representativeClosedBin T w k) J) k:=by
  classical
  let f:(Fin 4→ℕ)→TrianglePhase→ℝ≥0∞:=fun k=>
    if k∈R then (physicalBinPhaseSet V (representativeClosedBin T w k) J).indicator g else 0
  have hm (k:Fin 4→ℕ):Measurable (f k):=by
    dsimp only [f]
    split_ifs
    · exact hg.indicator (measurableSet_physicalBinPhaseSet hV _ hJ)
    · exact measurable_const
  calc
    _ ≤ ∫⁻p,∑'k:Fin 4→ℕ,f k p ∂trianglePhaseMeasure:=by
      apply lintegral_mono
      intro p
      by_cases hp:g p=0
      · rw [hp]; exact bot_le
      · obtain ⟨k,hk,hpk⟩:=hcover p hp
        calc
          _ = f k p:=by simp only [f,ite_eq_left hk,indicator_of_mem hpk]
          _ ≤ _:=ENNReal.le_tsum (f:=fun index=>f index p) k
    _ = ∑'k:Fin 4→ℕ,∫⁻p,f k p ∂trianglePhaseMeasure:=lintegral_tsum (fun k=>(hm k).aemeasurable)
    _ = _:=by
      apply tsum_congr
      intro k
      by_cases hk:k∈R
      · simp only [f,ite_eq_left hk,indicator_of_mem hk]
        rw [lintegral_indicator (measurableSet_physicalBinPhaseSet hV _ hJ),physicalBinPhase_integral hV _ hJ hg]
      · simp only [f,ite_eq_right hk,Pi.zero_apply,lintegral_zero,indicator_of_notMem hk]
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
lemma PhaseFlowOn.partialCutoffTriangle_support {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    (H:ConeKernelState→CutoffState) (W:ℝ→Vec→L[ℝ]Vec)
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (N:ℕ) (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤(2:ℝ)^N)
    {p:TrianglePhase} (hp:partialCutoffTriangle s F.flow zX T Q H W J p≠0):∃k∈dyadicSelectionBoundary Q∩{k | k 0<N ∧ k 1<N},
      p∈physicalBinPhaseSet (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) J:=by
  classical
  have ht:p.1.1∈J:=by
    by_contra hc
    exact hp (partialCutoffTriangle_of_notMem hc)
  have hc:p∈trianglePhaseDomain T:=by
    by_contra hh
    apply hp
    simp only [partialCutoffTriangle_of_mem ht,triangleConeKernel,indicator_of_notMem hh,map_zero]
  have hf:s.f ((triangleKernelState F.flow zX p).1.2,(triangleKernelState F.flow zX p).2.2)≠0:=by
    intro hh
    apply hp
    simp only [partialCutoffTriangle_of_mem ht,triangleConeKernel,indicator_of_mem hc,hh,
      zero_smul,smul_zero,map_zero]
  have hd:fderiv ℝ (stateCutoff T Q) (coneCutoffState F.flow zX (triangleKernelState F.flow zX p))
      (H (triangleKernelState F.flow zX p))≠0:=by
    intro hh
    apply hp
    simp only [partialCutoffTriangle_of_mem ht,triangleConeKernel,indicator_of_mem hc,
      normalisedPartialCutoff,hh,zero_smul,smul_zero,map_zero]
  have he:(prefixCurve T zX p.1.1).2=(zX p.1.1).2:=by
    simp only [prefixCurve,prefixClamp_eq (hJT ht)]
  have hdp:fderiv ℝ (stateCutoff T Q)
      (p.1.1-p.1.2.1,p.1.2.2.1,p.2,(prefixCurve T zX p.1.1).2)
      (H (triangleKernelState F.flow zX p))≠0:=by
    rw [he]
    exact hd
  exact stateCutoff_derivative_physical_cover ht (hJT ht).2 ⟨hc.2.1.le,hc.2.2⟩
    (by rw [he]; exact hband _ ht)
    (hP _ ⟨hc.2.1.le,hc.2.2.le.trans hc.1.2.le⟩ _ hf) Q _ hdp
lemma PhaseFlowOn.partialCutoffTriangle_boundary_sum {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {H:ConeKernelState→CutoffState}
    (hH:ContinuousOn H (coneKernelInterior T)) {W:ℝ→Vec→L[ℝ]Vec}
    (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T)
    (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (N:ℕ) (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤(2:ℝ)^N):(∫⁻p,ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q H W J p‖ ∂trianglePhaseMeasure)≤
      ∑'k:Fin 4→ℕ,(dyadicSelectionBoundary Q∩{k | k 0<N ∧ k 1<N}).indicator (fun k=>
        ∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (representativeClosedBin T w k)
          z.2.2.1 (velocity (prefixCurve T zX z.1).2),
          ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q H W J (z,v)‖ ∂volume
          ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) J) k:=by
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  apply physicalBinPhase_cover_lintegral hV hJ T w _
    (F.partialCutoffTriangle_measurable hs zX Q hH hW hJ).norm.ennreal_ofReal
  intro p hp
  apply F.partialCutoffTriangle_support zX Q H W hJT hband N hP
  intro hh
  exact hp (by rw [hh,norm_zero,ENNReal.ofReal_zero])
lemma normalised_partial_kernel_eq {r f D l:ℝ} {a u n:Vec}
    (hr:r≠0) (hd:1-dot n u≠0) (W:Vec→L[ℝ]Vec):W (D • (f • (l • normalisedPrimitive r a u n)))=
      r^2 • ((f*D/(r*(1-dot n u))*l) • W (signedPrimitive a u n)):=by
  simp only [normalisedPrimitive,map_smul,smul_smul]
  congr 1
  field_simp
def coneReceiverCutoffTangent (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (p:ConeKernelState):CutoffState :=
  (0,0,0,(coneCutoffRate s α zX p).2.2.2)
lemma PhaseFlowOn.coneReceiverCutoffTangent_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T):ContinuousOn (coneReceiverCutoffTangent s F.flow zX) (coneKernelInterior T) :=
  continuousOn_const.prodMk (continuousOn_const.prodMk (continuousOn_const.prodMk
    (F.coneCutoffRate_continuousOn hs zX).snd.snd.snd))
lemma PhaseFlowOn.partialCutoffTriangle_receiver_density_le {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hw:0<w) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,w/16≤‖(zX t).2‖)
    (B:ClosedConeBin) {z:ConeCoordinate}
    (hz:z∈physicalBinBase (fun t=>(prefixCurve T zX t).2) B J):(∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q (coneReceiverCutoffTangent s F.flow zX)
        (prefixAngularMultiplier s F.flow T w hw zX) J (z,v)‖)≤
      physicalReceiverCutoffDensity s (fun t=>(prefixCurve T zX t).1)
        (fun t=>(prefixCurve T zX t).2) B T w Q (prefixMomentumForce s F.flow T zX) z:=by
  classical
  unfold physicalReceiverCutoffDensity
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  dsimp only
  by_cases hp:(z,v)∈trianglePhaseDomain T
  · have htime:=hJT hz.1
    have hprefix:prefixCurve T zX z.1=zX z.1:=by
      simp only [prefixCurve,prefixClamp_eq htime]
    have hK:prefixMomentumForce s F.flow T zX z.1=
        (zX.force z.1):=by
      simp only [prefixMomentumForce,hprefix,prefixClamp_eq htime]
    have he:=normalised_partial_kernel_eq (sub_pos.mpr hp.2.2).ne'
      (cone_denom_pos v z.2.2.1 (sphere_norm z.2.2)).ne'
      (angularMultiplierCLM w (zX z.1).2)
      (f:=s.f (z.2.1,((zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)))
      (D:=1-dot z.2.2.1 (velocity (zX z.1).2))
      (l:=fderiv ℝ (stateCutoff T Q) (z.1-z.2.1,z.2.2.1,v,(zX z.1).2)
        (cutoffReceiverTangent ((1-dot z.2.2.1 (velocity v))/(1-dot z.2.2.1 (velocity (zX z.1).2)))
          (zX.force z.1)))
      (a:=velocity (zX z.1).2)
    have htriangle:partialCutoffTriangle s F.flow zX T Q (coneReceiverCutoffTangent s F.flow zX)
        (prefixAngularMultiplier s F.flow T w hw zX) J (z,v)=
      (z.1-z.2.1)^2 • ((s.f (z.2.1,((zX z.1).1-(z.1-z.2.1) • z.2.2.1,v))*
        (1-dot z.2.2.1 (velocity (zX z.1).2))/((z.1-z.2.1)*(1-dot z.2.2.1 (velocity v)))*
          fderiv ℝ (stateCutoff T Q) (z.1-z.2.1,z.2.2.1,v,(zX z.1).2)
            (cutoffReceiverTangent ((1-dot z.2.2.1 (velocity v))/(1-dot z.2.2.1 (velocity (zX z.1).2)))
              (zX.force z.1))) •
        angularMultiplierCLM w (zX z.1).2 (signedPrimitive (velocity (zX z.1).2) (velocity v) z.2.2.1)):=by
      simpa only [partialCutoffTriangle_of_mem (p:=(z,v)) hz.1,triangleConeKernel,indicator_of_mem hp,
        (prefixAngular_highband hw zX htime (hband _ hz.1)).1,normalisedPartialCutoff,
        coneReceiverCutoffTangent,coneCutoffRate,coneCutoffState,triangleKernelState,cutoffReceiverTangent] using he
    rw [htriangle,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),ENNReal.ofReal_mul (sq_nonneg _),hprefix,hK]
  · simp only [partialCutoffTriangle_of_mem (p:=(z,v)) hz.1,triangleConeKernel,indicator_of_notMem hp,map_zero,
      norm_zero,ENNReal.ofReal_zero]
    exact bot_le
lemma Admissible.actual_receiverCutoff_triangle_bound {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → (∀z,s.f (0,z)=d.f₀ z) → 0≤ T →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w κ : ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)) (hw:0<w),
      MeasurableSet J → J⊆Icc 0 T → 0≤κ → κ≤1/64 →
      (∀j∈Q,cappedRepresentative (j 1)≤κ*cappedRepresentative (j 2) ∧
        sourceRepresentative (j 0)*cappedRepresentative (j 1)*
          Real.sqrt (max 1 T*cappedRepresentative (j 3))≤1) →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      (∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤(2:ℝ)^N) →
      (∫⁻p,ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q
        (coneReceiverCutoffTangent s F.flow zX) (prefixAngularMultiplier s F.flow T w hw zX) J p‖
        ∂trianglePhaseMeasure)≤
      (∫⁻t in J,ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX t‖)*
        ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2/w):=by
  classical
  obtain ⟨C,hC,hbound⟩:=hd₀.receiver_cutoff_boundary_sum
  refine ⟨C,hC,?_⟩
  intro s T F hs h0 hT zX J w κ N Q hw hJ hJT hκ hκsmall hQ hq hband hP
  let X:ℝ→Vec:=fun t=>(prefixCurve T zX t).1
  let V:ℝ→Vec:=fun t=>(prefixCurve T zX t).2
  let K:=prefixMomentumForce s F.flow T zX
  have hα : Continuous (prefixCurve T zX) :=
    (zX.continuous_prefixCurve hT)
  have hV:Measurable V:=hα.snd.measurable
  have hK:Measurable K:=(F.continuous_prefixMomentumForce hs hT zX).measurable
  have hW:=(F.prefixAngular_regular hs hT hw zX).1.measurable
  have hmain:=F.partialCutoffTriangle_boundary_sum hs hT zX Q
    (F.coneReceiverCutoffTangent_continuousOn hs zX) hW hJ hJT hq N hP
  apply hmain.trans
  apply le_trans _ (hbound s T F hs h0 X V K J w κ N Q hV hK hJ hJT hw hκ hκsmall hQ (fun t ht=>by
    simpa only [V,prefixCurve,prefixClamp_eq (hJT ht)] using hband t ht))
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk:k∈dyadicSelectionBoundary Q∩{k | k 0<N ∧ k 1<N}
  · simp only [indicator_of_mem hk]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV (representativeClosedBin T w k) hJ)] with z hz
    exact F.partialCutoffTriangle_receiver_density_le hw zX Q hJT hband _ hz
  · simp only [indicator_of_notMem hk]
    exact le_rfl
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
lemma Admissible.actual_receiverCutoff_label_bound {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → (∀z,s.f (0,z)=d.f₀ z) → 0≤ T →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w κ : ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)) (hw:0<w),
      MeasurableSet J → J⊆Icc 0 T → 0≤κ → κ≤1/64 →
      (∀j∈Q,cappedRepresentative (j 1)≤κ*cappedRepresentative (j 2) ∧
        sourceRepresentative (j 0)*cappedRepresentative (j 1)*
          Real.sqrt (max 1 T*cappedRepresentative (j 3))≤1) →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      (∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤(2:ℝ)^N) →
      (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖J.indicator (prefixAngularMultiplier s F.flow T w hw zX)
        (labelReceiverTime F.flow zX T p)
        (partialCutoffLabelCost s F.flow zX T Q
          (fun p=>cutoffReceiverTangent (branchRate F.flow zX p.2 T p.1)
            (zX.force (branchTime F.flow zX p.2 T p.1))) p)‖)≤
      (∫⁻t in J,ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX t‖)*
        ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2/w):=by
  obtain ⟨C,hC,hbound⟩:=hd₀.actual_receiverCutoff_triangle_bound
  refine ⟨C,hC,?_⟩
  intro s T F hs h0 hT zX J w κ N Q hw hJ hJT hκ hκsmall hQ hq hband hP
  have he:=F.partialCutoffLabelCost_triangle hs hT zX Q
    (F.coneReceiverCutoffTangent_continuousOn hs zX)
    (F.prefixAngular_regular hs hT hw zX).1.measurable hJ
  rw [coneReceiverCutoffTangent_pullback] at he
  rw [he]
  exact hbound s T F hs h0 hT zX J w κ N Q hw hJ hJT hκ hκsmall hQ hq hband hP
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
lemma cappedRepresentative_pos (n:ℕ):0 < cappedRepresentative n:=by
 dsimp [cappedRepresentative]
 positivity
lemma exists_dyadic_count_log {B:ℝ} (hB:1 ≤ B):∃N:ℕ,B < (2:ℝ)^N ∧ (N:ℝ) ≤ 2+Real.log B/Real.log 2:=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have h0:0 ≤ Real.log B/Real.log 2:=div_nonneg (Real.log_nonneg hB) h2.le
  let n:=⌈Real.log B/Real.log 2⌉₊
  refine ⟨n+1,?_,?_⟩
  · apply (Real.log_lt_log_iff (zero_lt_one.trans_le hB) (by positivity)).mp
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    have hc:Real.log B/Real.log 2 < (n:ℝ)+1:=by
      have hh:=Nat.le_ceil (Real.log B/Real.log 2)
      dsimp [n]
      linarith only [hh]
    exact (div_lt_iff₀ h2).mp hc
  · have hh:(n:ℝ) < Real.log B/Real.log 2+1:=Nat.ceil_lt_add_one h0
    push_cast
    linarith only [hh]
lemma exists_far_dyadic_count (T:ℝ):∃C:ℝ,0 ≤ C ∧ ∀P:ℝ,0 < P → 1 ≤ Real.log (2+P) → ∃N:ℕ,2*P < (2:ℝ)^N ∧ 4096*P*Real.sqrt (max 1 T) < (2:ℝ)^N ∧ (4096*P)^2*max 1 T < (2:ℝ)^N ∧ (N:ℝ) ≤ C*Real.log (2+P):=by
  let H:=max 1 T
  let D:=16777216*H
  let C:=2+Real.log D/Real.log 2+2/Real.log 2
  have hH1:1 ≤ H:=le_max_left _ _
  have hH:0 < H:=zero_lt_one.trans_le hH1
  have hD1:1 ≤ D:=by dsimp [D]; linarith only [hH1]
  have hD:0 < D:=zero_lt_one.trans_le hD1
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hlogD:0 ≤ Real.log D:=Real.log_nonneg hD1
  have hC:0 ≤ C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P hP hL
  let B:=D*(2+P)^2
  have hB1:1 ≤ B:=by
    have hs:1 ≤ (2+P)^2:=by nlinarith only [hP,sq_nonneg P]
    simpa only [one_mul] using (mul_le_mul hD1 hs (by norm_num) hD.le:(1:ℝ)*1 ≤ D*(2+P)^2)
  obtain ⟨N,hN,hNc⟩:=exists_dyadic_count_log hB1
  refine ⟨N,?_,?_,?_,?_⟩
  · have hh:2*P < D*(2+P)^2:=by
      have hd:(2:ℝ) ≤ D:=by dsimp [D]; linarith only [hH1]
      have hx:2*(2+P)^2 ≤ D*(2+P)^2:=mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      nlinarith only [hx,hP,sq_nonneg P]
    exact hh.trans hN
  · have hsH:1 ≤ Real.sqrt H:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH1
    have hsqH:(Real.sqrt H)^2=H:=Real.sq_sqrt hH.le
    have hterm:4096*P*Real.sqrt H < D*(2+P)^2:=by
      have hx:0 ≤ P*(Real.sqrt H)*(Real.sqrt H-1):=mul_nonneg (mul_nonneg hP.le (Real.sqrt_nonneg _)) (sub_nonneg.mpr hsH)
      have hy:0 ≤ H*P^2:=mul_nonneg hH.le (sq_nonneg _)
      dsimp [D]
      nlinarith only [hx,hy,hsqH,hH1,hP,mul_pos hP hH]
    exact hterm.trans hN
  · have hterm:(4096*P)^2*H < D*(2+P)^2:=by
      have hh:P^2 < (2+P)^2:=by nlinarith only [hP]
      have hm:=mul_lt_mul_of_pos_left hh (show 0 < 16777216*H by positivity)
      dsimp [D]
      nlinarith only [hm]
    exact hterm.trans hN
  · have hlog:Real.log B=Real.log D+2*Real.log (2+P):=by
      dsimp [B]
      rw [Real.log_mul (ne_of_gt hD) (ne_of_gt (sq_pos_of_pos (by linarith only [hP]))),Real.log_pow]
      norm_num
    rw [hlog] at hNc
    apply hNc.trans
    have hcoeff:0 ≤ 2+Real.log D/Real.log 2:=by positivity
    have hh:=mul_le_mul_of_nonneg_left hL hcoeff
    dsimp [C]
    calc
      _ = (2+Real.log D/Real.log 2)+(2/Real.log 2)*Real.log (2+P):=by ring
      _ ≤ (2+Real.log D/Real.log 2)*Real.log (2+P)+(2/Real.log 2)*Real.log (2+P):=by linarith only [hh]
      _ = _:=by ring
lemma PhaseFlowOn.eulerian_supported_momentum {s:Solution} {T P:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T)
    (hP:∀z,s.f (0,z)≠0→∀r∈Icc 0 T,q (F.flow z r).2≤ P)
    {r:ℝ} (hr:r∈Icc 0 T) (x v:Vec) (hf:s.f (r,(x,v))≠0):q v≤ P:=by
  have hf0:s.f (0,inversePhase F.flow (r,(x,v)))≠0:=by
    rwa [←F.transport_inverse hs.f_smooth hs.vlasov hr]
  have hh:=hP (inversePhase F.flow (r,(x,v))) hf0 r hr
  simpa only [F.flow_inversePhase hr] using hh
lemma exists_source_dyadic_count:∃C:ℝ,0≤ C ∧ ∀P:ℝ,
    0<P → 1≤ Real.log (2+P) → ∃N:ℕ,1024*P≤(2:ℝ)^N ∧ (N:ℝ)≤ C*Real.log (2+P):=by
  obtain ⟨C,hC,hcount⟩:=exists_far_dyadic_count 0
  refine ⟨C,hC,?_⟩
  intro P hP hL
  obtain ⟨N,_hN0,hN1,_hN3,hNc⟩:=hcount P hP hL
  refine ⟨N,?_,hNc⟩
  norm_num at hN1
  linarith only [hN1,hP]
def directionSelection (T:ℝ):Set (Fin 4→ℕ) :=
  {k | cappedRepresentative (k 1)≤(1/1024)*cappedRepresentative (k 2) ∧
    sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1}
lemma dyadic_neighbor_product_le {T:ℝ} {j k:Fin 4→ℕ}
    (h:∀i,j i≤ k i+2 ∧ k i≤ j i+2):sourceRepresentative (j 0)*cappedRepresentative (j 1)*
      Real.sqrt (max 1 T*cappedRepresentative (j 3)) ≤
    32*(sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3))):=by
  have hH:0≤ max (1:ℝ) T:=le_trans (by norm_num) (le_max_left _ _)
  have hp:=sourceRepresentative_le_four (h 0).1
  have hθ:=cappedRepresentative_le_four (h 1).2
  have hr:=cappedRepresentative_le_four (h 3).2
  have hsqrt:Real.sqrt (max 1 T*cappedRepresentative (j 3)) ≤
      2*Real.sqrt (max 1 T*cappedRepresentative (k 3)):=by
    calc
      _ ≤ Real.sqrt (max 1 T*(4*cappedRepresentative (k 3))):=by gcongr
      _ = _:=by
        rw [show max 1 T*(4*cappedRepresentative (k 3))=4*(max 1 T*cappedRepresentative (k 3)) by ring,
          Real.sqrt_mul (by norm_num:(0:ℝ)≤4)]
        norm_num
  calc
    _ ≤ (4*sourceRepresentative (k 0))*(4*cappedRepresentative (k 1))*
        (2*Real.sqrt (max 1 T*cappedRepresentative (k 3))):=by
      have hpk:0 < sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
      have hθk:=cappedRepresentative_pos (k 1)
      exact mul_le_mul (mul_le_mul hp hθ (cappedRepresentative_pos _).le (by positivity))
        hsqrt (Real.sqrt_nonneg _) (by positivity)
    _ = _:=by ring
lemma directionSelection_boundary_split {T:ℝ} {k:Fin 4→ℕ}
    (hk:k∈dyadicSelectionBoundary (directionSelection T)):cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/64 ∧
    (cappedRepresentative (k 2)≤16384*cappedRepresentative (k 1) ∨
      1/32≤ sourceRepresentative (k 0)*cappedRepresentative (k 1)*
        Real.sqrt (max 1 T*cappedRepresentative (k 3))):=by
  have hu:=dyadicSelectionBoundary_direction (T:=T) (κ:=1/1024) (by norm_num)
    (Q:=directionSelection T) (fun j hj=>hj) hk
  refine ⟨by linarith only [hu.1],?_⟩
  by_cases hs:cappedRepresentative (k 2)≤16384*cappedRepresentative (k 1)
  · exact Or.inl hs
  · right
    obtain ⟨j,hjn,hnear⟩:=hk.2
    have hjθ:=cappedRepresentative_le_four (hnear 1).2
    have hkφ:=cappedRepresentative_le_four (hnear 2).1
    have hjselect:cappedRepresentative (j 1)≤(1/1024)*cappedRepresentative (j 2):=by
      linarith only [hjθ,hkφ,lt_of_not_ge hs]
    have hjprod:1< sourceRepresentative (j 0)*cappedRepresentative (j 1)*
        Real.sqrt (max 1 T*cappedRepresentative (j 3)):=by
      by_contra hh
      exact hjn ⟨hjselect,le_of_not_gt hh⟩
    have hp:=dyadic_neighbor_product_le (T:=T) hnear
    linarith only [hjprod,hp]
lemma measurable_vec_clm_apply {Ω : Type*} [MeasurableSpace Ω]
    {W : Ω→Vec→L[ℝ]Vec} {f : Ω→Vec} (hW:Measurable W) (hf:Measurable f):Measurable (fun p=>W p (f p)) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hW.prodMk hf)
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
lemma Admissible.direction_receiverCutoff_label_log_bound {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → (∀z,s.f (0,z)=d.f₀ z) → 0≤ T →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w P:ℝ) (hw:0<w),
      MeasurableSet J → J⊆Icc 0 T → 0<P → 1≤ Real.log (2+P) →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      (∀z,s.f (0,z)≠0→∀r∈Icc 0 T,q (F.flow z r).2≤ P) →
      (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖J.indicator (prefixAngularMultiplier s F.flow T w hw zX)
        (labelReceiverTime F.flow zX T p)
        (partialCutoffLabelCost s F.flow zX T (directionSelection T)
          (fun p=>cutoffReceiverTangent (branchRate F.flow zX p.2 T p.1)
            (zX.force (branchTime F.flow zX p.2 T p.1))) p)‖)≤
      (∫⁻t in J,ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX t‖)*
        ENNReal.ofReal (C*Real.sqrt (max 1 T)*(Real.log (2+P))^2/w):=by
  obtain ⟨C,hC,hbound⟩:=hd₀.actual_receiverCutoff_label_bound
  obtain ⟨Cn,hCn,hcount⟩:=exists_source_dyadic_count
  refine ⟨C*Cn^2,by positivity,?_⟩
  intro s T F hs h0 hT zX J w P hw hJ hJT hP hL hq hW hsource
  obtain ⟨N,hN,hNc⟩:=hcount P hP hL
  have hEuler (σ : ℝ) (hσ : σ∈Icc 0 T) (z:Phase) (hf:s.f (σ,z)≠0):1024*q z.2≤(2:ℝ)^N :=
    (mul_le_mul_of_nonneg_left (F.eulerian_supported_momentum hs hsource hσ z.1 z.2 hf)
      (by norm_num:(0:ℝ)≤1024)).trans hN
  apply (hbound s T F hs h0 hT zX J w (1/1024) N (directionSelection T) hw hJ hJT
    (by norm_num) (by norm_num) (fun k hk=>hk) hq hW hEuler).trans
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C*Real.sqrt (max 1 T)*(Cn*Real.log (2+P))^2/w:=by gcongr
    _ = _:=by ring
lemma physicalBin_integral_le_cone {V:ℝ→Vec} (hV:Measurable V)
    (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J)
    {g:ConeCoordinate→ℝ≥0∞} (hg:Measurable g):(∫⁻z,g z ∂physicalBinMeasure V B J)≤
      ∫⁻t in J,∫⁻σ in Icc 0 t,∫⁻n:Sphere,g (t,σ,n) ∂sphereMeasure:=by
  have hbase:=measurableSet_physicalBinBase hV B hJ
  unfold physicalBinMeasure
  rw [←lintegral_indicator hbase,lintegral_prod _ (hg.indicator hbase).aemeasurable]
  rw [←lintegral_indicator hJ]
  apply lintegral_mono
  intro t
  by_cases ht:t∈J
  · rw [indicator_of_mem ht]
    have hm:Measurable (fun p:ℝ×Sphere=>(physicalBinBase V B J).indicator g (t,p)) :=
      (hg.indicator hbase).comp (measurable_const.prodMk measurable_id)
    dsimp only
    rw [lintegral_prod _ hm.aemeasurable,←lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro σ
    by_cases hσ : σ∈Icc 0 t
    · rw [indicator_of_mem hσ]
      exact lintegral_mono (fun n=>indicator_le_self _ _ (t,σ,n))
    · rw [indicator_of_notMem hσ]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      exact ae_of_all _ (fun n=>indicator_of_notMem (fun hz=>hσ hz.2.1) _)
  · rw [indicator_of_notMem ht]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ (fun p=>indicator_of_notMem (fun hz=>ht hz.1) _)
end
end OAI.RVM

namespace OMA.Leaf_H1_R1_H4_R1_H1
noncomputable section
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology

lemma hL1_of_hP {P : ℝ} (hP : 1 ≤ P) : 1 ≤ Real.log (2 + P) := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma am_eq_clm (w : ℝ) (p h : Vec) :
    (w / ‖p‖) • (h - (⟪p, h⟫ / ‖p‖ ^ 2) • p) = OAI.RVM.angularMultiplierCLM w p h := by
  simp only [OAI.RVM.angularMultiplierCLM_apply, OAI.RVM.angularMultiplier,
    OAI.RVM.transverseProjection, OAI.RVM.velocityProjection, OAI.RVM.dot_eq_inner]
  rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
  congr 3
  ring

lemma split_contDiff_fEB {f : Density} {E B : Field} {T : ℝ}
    (hfEB : ContDiffOn ℝ ∞ (fun x : ℝ × Phase => (f x, E (x.1, x.2.1), B (x.1, x.2.1))) (Icc 0 T ×ˢ univ)) :
    ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ E (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ B (Icc 0 T ×ˢ univ) := by
  have hemb : ContDiff ℝ ∞ (fun p : ℝ × Vec => (p.1, (p.2, (0 : Vec)))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hcomp := hfEB.comp hemb.contDiffOn (fun p (hp : p ∈ Icc 0 T ×ˢ univ) => ⟨hp.1, trivial⟩)
  exact ⟨contDiff_fst.comp_contDiffOn hfEB,
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hcomp,
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hcomp⟩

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

lemma mem_directionSelection_iff (T : ℝ) (k : Fin 4 → ℕ) :
    (k 2 + 10 ≤ k 1 ∧ max 1 T * 4 ^ (k 0 + 6) ≤ 4 ^ k 1 * 2 ^ k 3) ↔
      k ∈ OAI.RVM.directionSelection T := by
  dsimp only [OAI.RVM.directionSelection, Set.mem_setOf_eq,
    OAI.RVM.cappedRepresentative, OAI.RVM.sourceRepresentative]
  have h10 : (1 / 1024 : ℝ) * (2⁻¹ : ℝ) ^ k 2 = (2⁻¹ : ℝ) ^ (k 2 + 10) := by
    rw [pow_add]; ring
  have hpos : 0 < (4 : ℝ) ^ k 1 * 2 ^ k 3 := by positivity
  have hB : 0 ≤ max 1 T * (2⁻¹ : ℝ) ^ k 3 :=
    mul_nonneg (zero_le_one.trans (le_max_left 1 T)) (by positivity)
  have heq : (64 * (2 : ℝ) ^ k 0 * (2⁻¹ : ℝ) ^ k 1) ^ 2 * (max 1 T * (2⁻¹ : ℝ) ^ k 3) =
      (max 1 T * 4 ^ (k 0 + 6)) / (4 ^ k 1 * 2 ^ k 3) := by
    rw [pow_add]
    have h40 : (4 : ℝ) ^ k 0 = ((2 : ℝ) ^ k 0) ^ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    have h41 : (4 : ℝ) ^ k 1 = ((2 : ℝ) ^ k 1) ^ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    rw [h40, h41, inv_pow, inv_pow]
    field_simp
    ring
  constructor
  · rintro ⟨hk12, hk03⟩
    refine ⟨?_, ?_⟩
    · rw [h10]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk12
    · refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
      rw [mul_pow, Real.sq_sqrt hB, one_pow, heq]
      exact (div_le_one hpos).mpr hk03
  · rintro ⟨hk12, hk03⟩
    refine ⟨?_, ?_⟩
    · rw [h10] at hk12
      exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp hk12
    · have hsq := (sq_le_sq₀ (by positivity) zero_le_one).mpr hk03
      rw [mul_pow, Real.sq_sqrt hB, one_pow, heq] at hsq
      exact (div_le_one hpos).mp hsq

lemma sc_eq_stateCutoff (T : ℝ) :
    (fun (z : ℝ × Vec × Vec × Vec) =>
      ∑' k : Fin 4 → ℕ,
        if k 2 + 10 ≤ k 1 ∧ max 1 T * 4 ^ (k 0 + 6) ≤ 4 ^ k 1 * 2 ^ k 3 then
          ∏ i : Fin 4,
            let x := ![(OAI.RVM.q z.2.2.1)⁻¹,
              Real.sqrt ((1 - ⟪z.2.1, OAI.RVM.velocity z.2.2.1⟫) / 2),
              Real.sqrt ((1 - ⟪z.2.1, OAI.RVM.velocity z.2.2.2⟫) / 2),
              z.1 / max 1 T] i
            Real.smoothTransition (2 ^ (k i + 1) * x - 1) - Real.smoothTransition (2 ^ (k i) * x - 1)
        else 0) = OAI.RVM.stateCutoff T (OAI.RVM.directionSelection T) := by
  funext ⟨r, n, p, u⟩
  dsimp only [OAI.RVM.stateCutoff, OAI.RVM.selectedDyadicCutoff,
    OAI.RVM.dyadicMultiFactor, OAI.RVM.physicalCutoffCoordinates]
  congr 1; ext k
  by_cases hk : k 2 + 10 ≤ k 1 ∧ max 1 T * 4 ^ (k 0 + 6) ≤ 4 ^ k 1 * 2 ^ k 3
  · have hkm : k ∈ OAI.RVM.directionSelection T := (mem_directionSelection_iff T k).mp hk
    simp only [hk.1, hk.2, and_self, ↓reduceIte, Set.indicator_of_mem hkm]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [dyadicFactor_eq_st]
    fin_cases i <;> simp [OAI.RVM.dot_eq_inner, one_div]
  · have hkm : k ∉ OAI.RVM.directionSelection T := fun h => hk ((mem_directionSelection_iff T k).mpr h)
    simp only [hk, ↓reduceIte, Set.indicator_of_notMem hkm]

lemma sc_set_eq_stateCutoff (T : ℝ) (S : Set (Fin 4 → ℕ)) :
    (fun (z : ℝ × Vec × Vec × Vec) =>
      ∑' k : Fin 4 → ℕ, S.indicator (fun k =>
        ∏ i : Fin 4,
          let x := ![(OAI.RVM.q z.2.2.1)⁻¹,
            Real.sqrt ((1 - ⟪z.2.1, OAI.RVM.velocity z.2.2.1⟫) / 2),
            Real.sqrt ((1 - ⟪z.2.1, OAI.RVM.velocity z.2.2.2⟫) / 2),
            z.1 / max 1 T] i
          Real.smoothTransition (2 ^ (k i + 1) * x - 1) - Real.smoothTransition (2 ^ (k i) * x - 1)) k) =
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

lemma E0_eq_empty_of_zero {Z : ℝ → Phase} {G : Phase → ℝ → Phase} (p : ℝ × Phase) :
    {t ∈ Ioo p.1 (0 : ℝ) | 0 < p.1 ∧ t - p.1 = ‖(Z t).1 - (G p.2 p.1).1‖} = ∅ := by
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_Ioo, Set.mem_empty_iff_false, iff_false, not_and]
  intro ht hp0 _
  linarith [ht.1, ht.2]

lemma branch_bridge {E B : Field} {T : ℝ} (hTpos : 0 < T)
    (F : OAI.RVM.PhaseFlowOn E B T) (zX : OAI.RVM.ReceiverCurve T)
    (G : Phase → ℝ → Phase) (hFG : ∀ y, EqOn (F.flow y) (G y) (Icc 0 T)) (p : ℝ × Phase) :
    let E0 := {t ∈ Ioo p.1 T | 0 < p.1 ∧ t - p.1 = ‖(zX t).1 - (G p.2 p.1).1‖}
    (E0 ≠ ∅ ↔ p ∈ OAI.RVM.labelBranchDomain F.flow zX T) ∧
    (p ∈ OAI.RVM.labelBranchDomain F.flow zX T →
      sSup E0 = OAI.RVM.branchTime F.flow zX p.2 T p.1 ∧
      OAI.RVM.branchTime F.flow zX p.2 T p.1 ∈ Ioo p.1 T ∧
      F.flow p.2 p.1 = G p.2 p.1) := by
  intro E0
  have hdom_imp : p ∈ OAI.RVM.labelBranchDomain F.flow zX T →
      E0 = {OAI.RVM.branchTime F.flow zX p.2 T p.1} ∧
      OAI.RVM.branchTime F.flow zX p.2 T p.1 ∈ Ioo p.1 T ∧
      F.flow p.2 p.1 = G p.2 p.1 := by
    rintro ⟨hs, hne⟩
    have hfg_p : F.flow p.2 p.1 = G p.2 p.1 := hFG p.2 (Ioo_subset_Icc_self hs.1)
    have hsp := F.branch_spec zX p.2 hs
    have hmem := F.branch_time_mem zX p.2 hs hne
    refine ⟨?_, hmem, hfg_p⟩
    ext t
    simp only [E0, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨htI, _, hteq⟩
      rw [← hfg_p] at hteq
      exact F.branch_unique zX p.2 hs (Ioo_subset_Icc_self htI) hteq
    · rintro rfl
      exact ⟨hmem, hs.1.1, by rw [← hfg_p]; exact hsp.2⟩
  refine ⟨⟨?_, fun hp => by rw [(hdom_imp hp).1]; exact Set.singleton_ne_empty _⟩,
    fun hp => ⟨by rw [(hdom_imp hp).1, csSup_singleton], (hdom_imp hp).2.1, (hdom_imp hp).2.2⟩⟩
  intro hne_set
  obtain ⟨t, htI, hp0, hteq⟩ := Set.nonempty_iff_ne_empty.mpr hne_set
  have hpI : p.1 ∈ Ioo 0 T := ⟨hp0, htI.1.trans htI.2⟩
  have hfg_p : F.flow p.2 p.1 = G p.2 p.1 := hFG p.2 (Ioo_subset_Icc_self hpI)
  rw [← hfg_p] at hteq
  have hmono := zX.arrival_strictMono hTpos.le (F.flow p.2 p.1).1
  have hlt1 := hmono (Ioo_subset_Icc_self hpI) ⟨hp0.le.trans htI.1.le, htI.2.le⟩ htI.1
  have hlt2 := hmono ⟨hp0.le.trans htI.1.le, htI.2.le⟩ ⟨hTpos.le, le_rfl⟩ htI.2
  dsimp only at hlt1 hlt2
  refine ⟨⟨hpI, by linarith⟩, ?_⟩
  intro heq_pos
  rw [heq_pos, sub_self, norm_zero] at hlt1
  linarith

lemma measurable_coneBin_lintegral_loc {V : ℝ → Vec} (hV : Measurable V)
    (B : OAI.RVM.ClosedConeBin) {g : OAI.RVM.TrianglePhase → ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun z : OAI.RVM.ConeCoordinate =>
      ∫⁻ p in OAI.RVM.coneBinMomentumSet B z.2.2.1 (OAI.RVM.velocity (V z.1)), g (z, p)) := by
  let H : Set (OAI.RVM.ConeCoordinate × Vec) :=
    {p | p.2 ∈ OAI.RVM.coneBinMomentumSet B p.1.2.2.1 (OAI.RVM.velocity (V p.1.1))}
  have hn : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => p.1.2.2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hv : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => OAI.RVM.velocity p.2) :=
    (OAI.RVM.contDiff_velocity (k := 0)).continuous.measurable.comp measurable_snd
  have ha : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => OAI.RVM.velocity (V p.1.1)) :=
    (OAI.RVM.contDiff_velocity (k := 0)).continuous.measurable.comp
      (hV.comp (measurable_fst.comp measurable_fst))
  have hH : MeasurableSet H :=
    (measurableSet_Icc.preimage ((OAI.RVM.contDiff_q (k := 0)).continuous.measurable.comp measurable_snd)).inter
      ((measurableSet_Icc.preimage (measurable_const.sub (OAI.RVM.continuous_dot.measurable.comp (hn.prodMk hv)))).inter
        (measurableSet_Icc.preimage (measurable_const.sub (OAI.RVM.continuous_dot.measurable.comp (ha.prodMk hv)))))
  have hm : Measurable (fun z : OAI.RVM.ConeCoordinate => ∫⁻ p : Vec, H.indicator g (z, p)) :=
    (hg.indicator hH).lintegral_prod_right'
  convert hm using 1
  ext z
  rw [← lintegral_indicator (OAI.RVM.measurableSet_coneBinMomentumSet B _ _)]
  rfl

lemma coneBinMomentumSet_rep_eq_loc (T w : ℝ) (k : Fin 4 → ℕ) (n w_vec : Vec) :
    {p : Vec | OAI.RVM.q p ∈ Icc ((2 : ℝ) ^ k 0 / 2) (2 * (2 : ℝ) ^ k 0) ∧
      1 - ⟪n, OAI.RVM.velocity p⟫ ∈ Icc (OAI.RVM.cappedRepresentative (k 1) ^ 2 / 2)
        (8 * OAI.RVM.cappedRepresentative (k 1) ^ 2)} =
    OAI.RVM.coneBinMomentumSet (OAI.RVM.representativeClosedBin T w k) n
      (OAI.RVM.velocity w_vec) := by
  ext p
  simp only [OAI.RVM.coneBinMomentumSet, OAI.RVM.representativeClosedBin,
    OAI.RVM.sourceRepresentative, Set.mem_setOf_eq]
  rw [OAI.RVM.dot_eq_inner]
  have hq1 : (64 : ℝ) * 2 ^ k 0 / 128 = 2 ^ k 0 / 2 := by ring
  have hq2 : (64 : ℝ) * 2 ^ k 0 / 32 = 2 * 2 ^ k 0 := by ring
  rw [hq1, hq2]
  have he : 1 - OAI.RVM.dot (OAI.RVM.velocity w_vec) (OAI.RVM.velocity p) ∈ Icc (0 : ℝ) 2 := by
    have h1 : |OAI.RVM.dot (OAI.RVM.velocity w_vec) (OAI.RVM.velocity p)| ≤ 1 := by
      rw [OAI.RVM.dot_eq_inner]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_one₀ (OAI.RVM.norm_velocity_lt_one _).le (norm_nonneg _)
          (OAI.RVM.norm_velocity_lt_one _).le)
    rw [abs_le] at h1
    exact ⟨by linarith, by linarith⟩
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, he⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩

lemma bdry_split_nat {T : ℝ} {k : Fin 4 → ℕ}
    (hk : k ∈ OAI.RVM.dyadicSelectionBoundary (OAI.RVM.directionSelection T)) :
    (k 2 + 4 ≤ k 1 ∧ k 1 ≤ k 2 + 14) ∨
      (k 2 + 4 ≤ k 1 ∧ (4 : ℝ) ^ k 1 * 2 ^ k 3 ≤ max 1 T * 4 ^ (k 0 + 11)) := by
  obtain ⟨h64, hbranch⟩ := OAI.RVM.directionSelection_boundary_split hk
  have hk4 : k 2 + 4 ≤ k 1 := by
    dsimp only [OAI.RVM.cappedRepresentative] at h64
    have h1 : (2⁻¹ : ℝ) ^ k 2 / 64 = (2⁻¹ : ℝ) ^ (k 2 + 6) := by rw [pow_add]; ring
    rw [h1] at h64
    have hk6 := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h64
    omega
  rcases hbranch with h14 | hprod
  · left
    refine ⟨hk4, ?_⟩
    dsimp only [OAI.RVM.cappedRepresentative] at h14
    have h1 : (2⁻¹ : ℝ) ^ (k 2 + 14) ≤ (2⁻¹ : ℝ) ^ k 1 := by
      have h2 : (2⁻¹ : ℝ) ^ (k 2 + 14) = (1 / 16384) * (2⁻¹ : ℝ) ^ k 2 := by rw [pow_add]; ring
      linarith
    have hk14 := (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h1
    omega
  · right
    refine ⟨hk4, ?_⟩
    dsimp only [OAI.RVM.sourceRepresentative, OAI.RVM.cappedRepresentative] at hprod
    have hB : 0 ≤ max 1 T * (2⁻¹ : ℝ) ^ k 3 :=
      mul_nonneg (zero_le_one.trans (le_max_left 1 T)) (by positivity)
    have hsq := (sq_le_sq₀ (by norm_num) (by positivity)).mpr hprod
    rw [mul_pow, Real.sq_sqrt hB] at hsq
    have hpos : 0 < (4 : ℝ) ^ k 1 * 2 ^ k 3 := by positivity
    have h40 : (4 : ℝ) ^ k 0 = ((2 : ℝ) ^ k 0) ^ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    have h41 : (4 : ℝ) ^ k 1 = ((2 : ℝ) ^ k 1) ^ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
    have heq : (64 * (2 : ℝ) ^ k 0 * (2⁻¹ : ℝ) ^ k 1) ^ 2 * (max 1 T * (2⁻¹ : ℝ) ^ k 3) =
        (max 1 T * 4 ^ (k 0 + 6)) / (4 ^ k 1 * 2 ^ k 3) := by
      simp only [pow_add, h40, h41, inv_pow]
      field_simp
      ring
    rw [heq] at hsq
    have hmul := (le_div_iff₀ hpos).mp hsq
    have h11 : max 1 T * (4 : ℝ) ^ (k 0 + 11) = 1024 * (max 1 T * 4 ^ (k 0 + 6)) := by
      rw [show k 0 + 11 = (k 0 + 6) + 5 by omega, pow_add]; ring
    rw [h11]
    linarith

set_option maxHeartbeats 1200000 in
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
  classical
  intro g H hg_sm hg_cp hg_nn s q v d e c_fn o_fn A_ang h_st
  let dat : OAI.RVM.Datum := ⟨g, 0⟩
  have hd : OAI.RVM.Admissible dat := ⟨hg_sm, hg_cp, hg_nn, le_rfl⟩
  obtain ⟨C₀, hC₀, hrec_bnd⟩ := hd.direction_receiverCutoff_label_log_bound
  obtain ⟨_, _, hcount⟩ := OAI.RVM.exists_source_dyadic_count
  let C : ℝ := C₀ * Real.sqrt (max 1 H)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro P hP L f E B T G Z K hTH J M_max F_lf R_dr hG hfEB hen hKc
    a b w ha0 hab hbT hw0 hZbw W m_fn χ S_set τ δ I_fn N_fn
  have hP0 : 0 < P := zero_lt_one.trans_le hP
  rcases eq_or_lt_of_le hTH.1 with rfl | hTpos
  · have hemp : {p : ℝ × Phase | S_set p ≠ ∅ ∧ τ p ∈ c_fn a b} = ∅ := by
      ext p
      simp only [S_set, Set.mem_setOf_eq, E0_eq_empty_of_zero, ne_eq, not_true_eq_false,
        false_and, Set.mem_empty_iff_false]
    dsimp only [I_fn]
    simp [hemp]
  · obtain ⟨hf_sm, hE_sm, hB_sm⟩ := split_contDiff_fEB hfEB
    let sol : OAI.RVM.Solution := ⟨f, E, B, 0⟩
    obtain ⟨F⟩ := OAI.RVM.exists_phaseFlowOn (E := sol.E) (B := sol.B) hTpos
      (hE_sm.of_le (by decide)) (hB_sm.of_le (by decide))
    have hFG : ∀ y, EqOn (F.flow y) (G y) (Icc 0 T) :=
      mk_flow_eqOn hTpos.le (hE_sm.of_le (by decide)) (hB_sm.of_le (by decide)) F G
        (fun y => (hG y).1) (fun y t ht => ((hG y).2 t ht).2)
    have htp : OAI.RVM.TransportPrefix sol T :=
      mk_transportPrefix hg_cp hg_nn hTpos.le hf_sm hE_sm hB_sm F G hFG
        (fun y t ht => ((hG y).2 t ht).1) (fun y t ht => ((hG y).2 t ht).2)
        (fun t ht => (hen t ht).1)
    have hs : OAI.RVM.EnergyPrefix sol T := ⟨htp, le_rfl⟩
    let zX : OAI.RVM.ReceiverCurve T :=
      { atTime := Z
        ode := fun t ht => ((hen t ht).2.2).fst
        cont := fun t ht => ((hen t ht).2.2).continuousWithinAt
        force := K
        ode_snd := fun t ht => ((hen t ht).2.2).snd
        force_cont := hKc }
    have hf0 : ∀ y₀ : Phase, sol.f (0, y₀) = dat.f₀ y₀ := by
      intro y₀; dsimp only [sol, dat]
      have h0 := ((hG y₀).2 0 ⟨le_rfl, hTpos.le⟩).1
      rwa [(hG y₀).1] at h0
    have hsource : ∀ z, sol.f (0, z) ≠ 0 → ∀ σ ∈ Icc 0 T, OAI.RVM.q (F.flow z σ).2 ≤ P := by
      intro z hz σ hσ
      have hgz : g z ≠ 0 := by rwa [hf0 z] at hz
      have hfz : f (σ, F.flow z σ) ≠ 0 := by
        rw [hFG z hσ, ((hG z).2 σ hσ).1]; exact hgz
      have h1024 := (hen σ hσ).2.1 (F.flow z σ) hfz
      have hq0 := (OAI.RVM.q_pos (F.flow z σ).2).le
      change OAI.RVM.q (F.flow z σ).2 ≤ P
      dsimp only [OAI.RVM.q, q, s] at h1024 hq0 ⊢
      linarith
    let Q : Set (Fin 4 → ℕ) := OAI.RVM.directionSelection T
    have hχ_eq : χ = OAI.RVM.stateCutoff T Q := sc_eq_stateCutoff T
    have hJ : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
    have hq_band : ∀ t ∈ Icc a b, OAI.RVM.q (zX t).2 ∈ Icc (w / 8) (8 * w) :=
      fun t ht => (hZbw t ht).1
    have hnorm_band : ∀ t ∈ Icc a b, w / 16 ≤ ‖(zX t).2‖ :=
      fun t ht => by have := (hZbw t ht).2; dsimp only [zX]; linarith
    have hL1 : 1 ≤ L := hL1_of_hP hP
    obtain ⟨N_src, hN_src, _⟩ := hcount P hP0 hL1
    have hEuler : ∀ σ ∈ Icc 0 T, ∀ z : Phase, sol.f (σ, z) ≠ 0 →
        1024 * OAI.RVM.q z.2 ≤ (2 : ℝ) ^ N_src := by
      intro σ hσ z hfz
      have h1024 := (hen σ hσ).2.1 z hfz
      change 1024 * OAI.RVM.q z.2 ≤ (2 : ℝ) ^ N_src
      dsimp only [OAI.RVM.q, q, s] at h1024 ⊢
      linarith
    let W_ext := OAI.RVM.prefixAngularMultiplier sol F.flow T w hw0 zX
    have hW_meas : Measurable W_ext := (F.prefixAngular_regular hs hTpos.le hw0 zX).1.measurable
    have hW_ind : Measurable ((Icc a b).indicator W_ext) := hW_meas.indicator measurableSet_Icc
    -- 1) I true <= actualLabelCutoffCost integral
    have hlhs_le : I_fn true ≤
        ∫⁻ p : ℝ × Phase, ENNReal.ofReal
          ‖(Icc a b).indicator W_ext (OAI.RVM.labelReceiverTime F.flow zX T p)
            (OAI.RVM.actualLabelCutoffCost sol F.flow zX T Q p)‖ := by
      dsimp only [I_fn]
      refine lintegral_mono fun p => ?_
      by_cases hpS : p ∈ {p : ℝ × Phase | S_set p ≠ ∅ ∧ τ p ∈ c_fn a b}
      · have hbr := branch_bridge hTpos F zX G hFG p
        have hp : p ∈ OAI.RVM.labelBranchDomain F.flow zX T := hbr.1.mp hpS.1
        have hpj : p ∈ OAI.RVM.jointBranchDomain F.flow zX T := hp
        have hbt_ab : τ p ∈ Icc a b := hpS.2
        obtain ⟨hbt_eq, _, hfg_p⟩ := hbr.2 hp
        have hbt_Z : OAI.RVM.branchTime F.flow Z p.2 T p.1 = τ p := hbt_eq.symm
        have hbt_zX : OAI.RVM.branchTime F.flow zX p.2 T p.1 = τ p := hbt_eq.symm
        rw [Set.indicator_of_mem hpS]
        have hτ : OAI.RVM.labelReceiverTime F.flow zX T p = τ p := by
          dsimp only [OAI.RVM.labelReceiverTime]; rw [Set.indicator_of_mem hp, hbt_zX]
        dsimp only [W_ext]
        rw [hτ, Set.indicator_of_mem hbt_ab,
          (OAI.RVM.prefixAngular_highband hw0 zX (hJ hbt_ab) (hnorm_band (τ p) hbt_ab)).1]
        have hcut : OAI.RVM.actualLabelCutoffCost sol F.flow zX T Q p =
            (δ (τ p - p.1, (τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1), (G p.2 p.1).2, (Z (τ p)).2)
              (d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (G p.2 p.1).2) /
                d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (Z (τ p)).2) - 1,
               (τ p - p.1)⁻¹ •
                ((d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (G p.2 p.1).2) /
                  d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (Z (τ p)).2)) •
                  (v (Z (τ p)).2 - (τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) +
                  (τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1) - v (G p.2 p.1).2),
               F_lf (p.1, G p.2 p.1),
               (d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (G p.2 p.1).2) /
                 d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (Z (τ p)).2)) • K (τ p)) *
              (g p.2 / (τ p - p.1)) /
              d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (G p.2 p.1).2)) •
            m_fn (v (Z (τ p)).2) (v (G p.2 p.1).2) ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) := by
          dsimp only [OAI.RVM.actualLabelCutoffCost, OAI.RVM.branchSelectedRate,
            OAI.RVM.branchCutoffState, OAI.RVM.branchCutoffStateRate, OAI.RVM.coneMotion,
            OAI.RVM.actualLabelPrimitive, OAI.RVM.retardedPrimitive, OAI.RVM.signedPrimitive,
            OAI.RVM.branchRate, OAI.RVM.branchDirection, OAI.RVM.lorentzField, OAI.RVM.lorentzPhase]
          rw [Set.indicator_of_mem hpj, Set.indicator_of_mem hp, hf0 p.2, ← hχ_eq,
            show OAI.RVM.velocity = v from rfl, show OAI.RVM.cross = cross from rfl,
            smul_smul, smul_smul]
          dsimp only [zX, dat, sol, F_lf, d, δ, m_fn]
          simp only [OAI.RVM.dot_eq_inner, hbt_Z, hfg_p]
          congr 1
          rw [mul_inv]; ring
        rw [hcut]
        dsimp only [e, W, zX]
        simp only [↓reduceIte, am_eq_clm, le_rfl]
      · rw [Set.indicator_of_notMem hpS]; exact bot_le
    -- 2) Split into source + geometry + receiver
    have hsplit := F.cutoff_label_integral_split hs zX Q hW_ind
    -- 3) Geometry <= I false
    have hgeom_le : (∫⁻ p : ℝ × Phase, ENNReal.ofReal
        ‖(Icc a b).indicator W_ext (OAI.RVM.labelReceiverTime F.flow zX T p)
          (OAI.RVM.partialCutoffLabelCost sol F.flow zX T Q
            (fun p => OAI.RVM.cutoffGeometryTangent
              (OAI.RVM.branchTime F.flow zX p.2 T p.1 - p.1)
              (OAI.RVM.branchRate F.flow zX p.2 T p.1)
              (OAI.RVM.velocity (zX (OAI.RVM.branchTime F.flow zX p.2 T p.1)).2)
              (OAI.RVM.velocity (F.flow p.2 p.1).2)
              (OAI.RVM.branchDirection F.flow zX p.2 T p.1)) p)‖) ≤ I_fn false := by
      dsimp only [I_fn]
      refine lintegral_mono fun p => ?_
      have hbr := branch_bridge hTpos F zX G hFG p
      by_cases hp : p ∈ OAI.RVM.labelBranchDomain F.flow zX T
      · have hpj : p ∈ OAI.RVM.jointBranchDomain F.flow zX T := hp
        obtain ⟨hbt_eq, _, hfg_p⟩ := hbr.2 hp
        have hbt_Z : OAI.RVM.branchTime F.flow Z p.2 T p.1 = τ p := hbt_eq.symm
        have hbt_zX : OAI.RVM.branchTime F.flow zX p.2 T p.1 = τ p := hbt_eq.symm
        have hτ : OAI.RVM.labelReceiverTime F.flow zX T p = τ p := by
          dsimp only [OAI.RVM.labelReceiverTime]; rw [Set.indicator_of_mem hp, hbt_zX]
        rw [hτ]
        by_cases hbt_ab : τ p ∈ Icc a b
        · have hpS : p ∈ {p : ℝ × Phase | S_set p ≠ ∅ ∧ τ p ∈ c_fn a b} := ⟨hbr.1.mpr hp, hbt_ab⟩
          rw [Set.indicator_of_mem hbt_ab, Set.indicator_of_mem hpS]
          dsimp only [W_ext]
          rw [(OAI.RVM.prefixAngular_highband hw0 zX (hJ hbt_ab) (hnorm_band (τ p) hbt_ab)).1]
          have hgeom : OAI.RVM.partialCutoffLabelCost sol F.flow zX T Q
              (fun p => OAI.RVM.cutoffGeometryTangent
                (OAI.RVM.branchTime F.flow zX p.2 T p.1 - p.1)
                (OAI.RVM.branchRate F.flow zX p.2 T p.1)
                (OAI.RVM.velocity (zX (OAI.RVM.branchTime F.flow zX p.2 T p.1)).2)
                (OAI.RVM.velocity (F.flow p.2 p.1).2)
                (OAI.RVM.branchDirection F.flow zX p.2 T p.1)) p =
              (δ (τ p - p.1, (τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1), (G p.2 p.1).2, (Z (τ p)).2)
                (d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (G p.2 p.1).2) /
                  d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (Z (τ p)).2) - 1,
                 (τ p - p.1)⁻¹ •
                  ((d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (G p.2 p.1).2) /
                    d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (Z (τ p)).2)) •
                    (v (Z (τ p)).2 - (τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) +
                    (τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1) - v (G p.2 p.1).2),
                 0, 0) * (g p.2 / (τ p - p.1)) /
                d ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) (v (G p.2 p.1).2)) •
              m_fn (v (Z (τ p)).2) (v (G p.2 p.1).2) ((τ p - p.1)⁻¹ • ((Z (τ p)).1 - (G p.2 p.1).1)) := by
            dsimp only [OAI.RVM.partialCutoffLabelCost, OAI.RVM.cutoffGeometryTangent,
              OAI.RVM.branchCutoffState, OAI.RVM.coneMotion, OAI.RVM.actualLabelPrimitive,
              OAI.RVM.retardedPrimitive, OAI.RVM.signedPrimitive, OAI.RVM.branchRate,
              OAI.RVM.branchDirection]
            rw [Set.indicator_of_mem hpj, Set.indicator_of_mem hp, hf0 p.2, ← hχ_eq,
              show OAI.RVM.velocity = v from rfl, smul_smul, smul_smul]
            dsimp only [zX, dat, d, δ, m_fn]
            simp only [OAI.RVM.dot_eq_inner, hbt_Z, hfg_p]
            congr 1
            rw [mul_inv]; ring
          rw [hgeom]
          dsimp only [e, W, zX]
          simp only [Bool.false_eq_true, ↓reduceIte, am_eq_clm, le_rfl]
        · simp only [Set.indicator_of_notMem hbt_ab, ContinuousLinearMap.zero_apply,
            norm_zero, ENNReal.ofReal_zero]; exact bot_le
      · dsimp only [OAI.RVM.partialCutoffLabelCost, OAI.RVM.actualLabelPrimitive]
        rw [Set.indicator_of_notMem hp, smul_zero, map_zero, norm_zero, ENNReal.ofReal_zero]
        exact bot_le
    -- 4) Receiver <= force integral
    have hrec_le : (∫⁻ p : ℝ × Phase, ENNReal.ofReal
        ‖(Icc a b).indicator W_ext (OAI.RVM.labelReceiverTime F.flow zX T p)
          (OAI.RVM.partialCutoffLabelCost sol F.flow zX T Q
            (fun p => OAI.RVM.cutoffReceiverTangent (OAI.RVM.branchRate F.flow zX p.2 T p.1)
              (zX.force (OAI.RVM.branchTime F.flow zX p.2 T p.1))) p)‖) ≤
        (∫⁻ t in c_fn a b, e ‖K t‖) * e (C * L ^ 2 / w) := by
      have h1 := hrec_bnd sol T F hs hf0 hTpos.le zX (Icc a b) w P hw0
        measurableSet_Icc hJ hP0 hL1 hq_band hnorm_band hsource
      refine h1.trans ?_
      have hK_eq : (∫⁻ t in Icc a b, ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce sol F.flow T zX t‖) =
          ∫⁻ t in c_fn a b, e ‖K t‖ := by
        dsimp only [c_fn, e]
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        simp only [OAI.RVM.prefixMomentumForce, OAI.RVM.prefixClamp_eq (hJ ht), zX]
      rw [hK_eq]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [C, L]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hw0.le
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (max_le_max_left 1 hTH.2)) hC₀
    -- 5) Source <= N U1 + N U2
    have hH_cont := F.coneSourceCutoffTangent_continuousOn hs zX
    have he_tri := F.partialCutoffLabelCost_triangle hs hTpos.le zX Q hH_cont hW_meas
      (J := Icc a b) measurableSet_Icc
    rw [OAI.RVM.coneSourceCutoffTangent_pullback] at he_tri
    have hbdry := F.partialCutoffTriangle_boundary_sum hs hTpos.le zX Q hH_cont hW_meas
      measurableSet_Icc hJ hq_band N_src hEuler
    let V_fn := fun t => (OAI.RVM.prefixCurve T zX t).2
    have hV_meas : Measurable V_fn := (zX.continuous_prefixCurve hTpos.le).snd.measurable
    let Bk := fun k : Fin 4 → ℕ => OAI.RVM.representativeClosedBin T w k
    let g_pct : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
      ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle sol F.flow zX T Q
        (OAI.RVM.coneSourceCutoffTangent sol F.flow zX) W_ext (Icc a b) p‖
    have hg_pct : Measurable g_pct :=
      (F.partialCutoffTriangle_measurable hs zX Q hH_cont hW_meas
        (J := Icc a b) measurableSet_Icc).norm.ennreal_ofReal
    let k_int := fun k : Fin 4 → ℕ =>
      ∫⁻ t in c_fn a b, ∫⁻ u in c_fn 0 t, ∫⁻ n,
        (let r := t - u; let l := v (Z t).2;
        if r ∈ c_fn (M_max * o_fn (k 3) / 2) (2 * M_max * o_fn (k 3)) ∧ d n.1 l ∈ A_ang (k 2) then
          e (r ^ 2) * ∫⁻ p in {p | q p ∈ c_fn (2 ^ k 0 / 2) (2 * 2 ^ k 0) ∧ d n.1 (v p) ∈ A_ang (k 1)},
            let y := (Z t).1 - r • n.1;
            e (|f (u, y, p)| * ‖(d n.1 l / (r * d n.1 (v p)) * δ (r, n.1, p, (Z t).2) (0, 0, F_lf (u, y, p), 0)) •
              W t (m_fn l (v p) n.1)‖)
        else 0) ∂volume.toSphere
    have hk_cone : ∀ k : Fin 4 → ℕ,
        (∫⁻ z : OAI.RVM.ConeCoordinate,
          ∫⁻ p in OAI.RVM.coneBinMomentumSet (Bk k) z.2.2.1 (OAI.RVM.velocity (V_fn z.1)),
            g_pct (z, p) ∂volume
          ∂OAI.RVM.physicalBinMeasure V_fn (Bk k) (Icc a b)) ≤ k_int k := by
      intro k
      let base_k := OAI.RVM.physicalBinBase V_fn (Bk k) (Icc a b)
      have hbase_k : MeasurableSet base_k :=
        OAI.RVM.measurableSet_physicalBinBase hV_meas (Bk k) measurableSet_Icc
      let g_sel : OAI.RVM.ConeCoordinate → ℝ≥0∞ := fun z =>
        ∫⁻ p in OAI.RVM.coneBinMomentumSet (Bk k) z.2.2.1 (OAI.RVM.velocity (V_fn z.1)), g_pct (z, p)
      have hg_ind : Measurable (base_k.indicator g_sel) :=
        (measurable_coneBin_lintegral_loc hV_meas (Bk k) hg_pct).indicator hbase_k
      have h1 : (∫⁻ z, g_sel z ∂OAI.RVM.physicalBinMeasure V_fn (Bk k) (Icc a b)) =
          ∫⁻ z, base_k.indicator g_sel z ∂OAI.RVM.physicalBinMeasure V_fn (Bk k) (Icc a b) :=
        setLIntegral_congr_fun hbase_k fun z hz => (Set.indicator_of_mem hz _).symm
      rw [h1]
      refine (OAI.RVM.physicalBin_integral_le_cone hV_meas (Bk k) measurableSet_Icc hg_ind).trans ?_
      dsimp only [k_int, c_fn, OAI.RVM.sphereMeasure]
      refine setLIntegral_mono' measurableSet_Icc fun t ht =>
        setLIntegral_mono' measurableSet_Icc fun u _ => lintegral_mono fun n => ?_
      by_cases hzb : (t, u, n) ∈ base_k
      · rw [Set.indicator_of_mem hzb]
        have hVt : V_fn t = (Z t).2 := by
          simp only [V_fn, OAI.RVM.prefixCurve, OAI.RVM.prefixClamp_eq (hJ ht), zX]
        have hrd : t - u ∈ Icc (M_max * o_fn (k 3) / 2) (2 * M_max * o_fn (k 3)) ∧
            d n.1 (v (Z t).2) ∈ A_ang (k 2) := by
          refine ⟨hzb.2.2.1, ?_⟩
          have hD := hzb.2.2.2.2
          rw [hVt, OAI.RVM.dot_eq_inner, show OAI.RVM.velocity = v from rfl] at hD
          exact hD
        rw [if_pos hrd]
        dsimp only [g_sel]
        have hpset : OAI.RVM.coneBinMomentumSet (Bk k) n.1 (OAI.RVM.velocity (V_fn t)) =
            {p | q p ∈ Icc (2 ^ k 0 / 2) (2 * 2 ^ k 0) ∧ d n.1 (v p) ∈ A_ang (k 1)} := by
          rw [← coneBinMomentumSet_rep_eq_loc T w k n.1 (V_fn t)]
          rfl
        rw [hpset, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun p => ?_
        by_cases hp : ((t, u, n), p) ∈ OAI.RVM.trianglePhaseDomain T
        · have he := OAI.RVM.normalised_partial_kernel_eq (sub_pos.mpr hp.2.2).ne'
            (OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)).ne'
            (OAI.RVM.angularMultiplierCLM w (Z t).2)
            (f := f (u, (Z t).1 - (t - u) • n.1, p))
            (D := 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (Z t).2))
            (l := fderiv ℝ (OAI.RVM.stateCutoff T Q) (t - u, n.1, p, (Z t).2)
              (OAI.RVM.cutoffSourceTangent
                (E (u, (Z t).1 - (t - u) • n.1) +
                  OAI.RVM.cross (OAI.RVM.velocity p) (B (u, (Z t).1 - (t - u) • n.1)))))
            (a := OAI.RVM.velocity (Z t).2)
          have htri : OAI.RVM.partialCutoffTriangle sol F.flow zX T Q
              (OAI.RVM.coneSourceCutoffTangent sol F.flow zX) W_ext (Icc a b) ((t, u, n), p) =
              (t - u) ^ 2 • ((f (u, (Z t).1 - (t - u) • n.1, p) *
                (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (Z t).2)) /
                  ((t - u) * (1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p))) *
                fderiv ℝ (OAI.RVM.stateCutoff T Q) (t - u, n.1, p, (Z t).2)
                  (OAI.RVM.cutoffSourceTangent
                    (E (u, (Z t).1 - (t - u) • n.1) +
                      OAI.RVM.cross (OAI.RVM.velocity p) (B (u, (Z t).1 - (t - u) • n.1))))) •
                OAI.RVM.angularMultiplierCLM w (Z t).2
                  (OAI.RVM.signedPrimitive (OAI.RVM.velocity (Z t).2) (OAI.RVM.velocity p) n.1)) := by
            dsimp only [W_ext]
            simpa only [OAI.RVM.partialCutoffTriangle_of_mem (p := ((t, u, n), p)) ht,
              OAI.RVM.triangleConeKernel, Set.indicator_of_mem hp,
              (OAI.RVM.prefixAngular_highband hw0 zX (hJ ht) (hnorm_band t ht)).1,
              OAI.RVM.normalisedPartialCutoff, OAI.RVM.coneSourceCutoffTangent,
              OAI.RVM.coneCutoffRate, OAI.RVM.coneCutoffState, OAI.RVM.triangleKernelState,
              OAI.RVM.cutoffSourceTangent, OAI.RVM.lorentzField, OAI.RVM.lorentzPhase,
              sol, zX] using he
          dsimp only [g_pct, e]
          rw [htri, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
            ENNReal.ofReal_mul (sq_nonneg _), ← hχ_eq]
          apply le_of_eq
          congr 2
          dsimp only [W, F_lf, d, δ, m_fn, OAI.RVM.cutoffSourceTangent, OAI.RVM.signedPrimitive]
          simp only [am_eq_clm, OAI.RVM.dot_eq_inner]
          rw [← show OAI.RVM.velocity = v from rfl, ← show OAI.RVM.cross = cross from rfl,
            show f (u, (Z t).1 - (t - u) • n.1, p) * (1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫) /
                ((t - u) * (1 - ⟪n.1, OAI.RVM.velocity p⟫)) *
                (fderiv ℝ χ (t - u, n.1, p, (Z t).2)) (0, 0,
                  E (u, (Z t).1 - (t - u) • n.1) + OAI.RVM.cross (OAI.RVM.velocity p) (B (u, (Z t).1 - (t - u) • n.1)), 0) =
              f (u, (Z t).1 - (t - u) • n.1, p) *
                ((1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫) / ((t - u) * (1 - ⟪n.1, OAI.RVM.velocity p⟫)) *
                  (fderiv ℝ χ (t - u, n.1, p, (Z t).2)) (0, 0,
                    E (u, (Z t).1 - (t - u) • n.1) + OAI.RVM.cross (OAI.RVM.velocity p) (B (u, (Z t).1 - (t - u) • n.1)), 0)) by ring,
            mul_smul, norm_smul, Real.norm_eq_abs]
        · dsimp only [g_pct]
          simp only [OAI.RVM.partialCutoffTriangle_of_mem (p := ((t, u, n), p)) ht,
            OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hp, map_zero,
            norm_zero, ENNReal.ofReal_zero]
          exact bot_le
      · rw [Set.indicator_of_notMem hzb]; exact bot_le
    let U1 : Set (Fin 4 → ℕ) := {k | k 1 ≤ k 2 + 14 ∧ k 2 + 4 ≤ k 1}
    let U2 : Set (Fin 4 → ℕ) := {k | k 2 + 4 ≤ k 1 ∧ (2 : ℝ) ^ k 3 * 4 ^ k 1 ≤ M_max * 4 ^ (k 0 + 11)}
    have hsrc_le : (∫⁻ p : ℝ × Phase, ENNReal.ofReal
        ‖(Icc a b).indicator W_ext (OAI.RVM.labelReceiverTime F.flow zX T p)
          (OAI.RVM.partialCutoffLabelCost sol F.flow zX T Q
            (fun p => OAI.RVM.cutoffSourceTangent
              (OAI.RVM.lorentzField sol.E sol.B (p.1, F.flow p.2 p.1)).2) p)‖) ≤
        N_fn U1 + N_fn U2 := by
      rw [he_tri]
      refine (hbdry.trans ?_).trans_eq (ENNReal.tsum_add)
      refine ENNReal.tsum_le_tsum fun k => ?_
      by_cases hk : k ∈ OAI.RVM.dyadicSelectionBoundary Q ∩ {k | k 0 < N_src ∧ k 1 < N_src}
      · rw [Set.indicator_of_mem hk]
        rcases bdry_split_nat hk.1 with h1 | h2
        · have hk1 : k ∈ U1 := ⟨h1.2, h1.1⟩
          refine (hk_cone k).trans ?_
          rw [← Set.indicator_of_mem hk1 k_int]
          exact le_self_add
        · have hk2 : k ∈ U2 := ⟨h2.1, by dsimp only [M_max]; rw [mul_comm ((2 : ℝ) ^ k 3)]; exact h2.2⟩
          refine (hk_cone k).trans ?_
          rw [← Set.indicator_of_mem hk2 k_int]
          exact le_add_self
      · rw [Set.indicator_of_notMem hk]; exact bot_le
    exact (hlhs_le.trans hsplit).trans
      ((add_le_add (add_le_add hsrc_le hgeom_le) hrec_le).trans_eq (by ac_rfl))

end
end OMA.Leaf_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := OMA.Leaf_H1_R1_H4_R1_H1.leaf_main
