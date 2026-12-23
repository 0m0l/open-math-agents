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
class SelCarrier where
  sel : Set (Fin 4 → ℕ)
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
lemma sum_dyadicMultiFactor_eq_one {ι : Type*} [Fintype ι] (N:ℕ) (x : ι→ℝ)
    (hx:∀ i,x i≤1) (hN:∀ i,2≤(2:ℝ)^N*x i):∑ n∈dyadicBox ι N,dyadicMultiFactor n x=1:=by
  rw [sum_dyadicMultiFactor]
  simp only [dyadicCut_one (hx _),dyadicCut_zero (hN _),sub_zero,Finset.prod_const_one]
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
lemma cone_angle_identity (v n:Vec) (hn:‖n‖=1):2*(1 - dot n (velocity v))=‖n - velocity v‖ ^ 2+(q v)⁻¹ ^ 2:=by
 rw [norm_sub_sq_real,← dot_eq_inner,hn,← dot_self (velocity v),velocity_self]
 ring
lemma hasDerivAt_dot {f g:ℝ → Vec} {f' g':Vec} {s:ℝ} (hf:HasDerivAt f f' s) (hg:HasDerivAt g g' s):HasDerivAt (fun t=>dot (f t) (g t)) (dot (f s) g'+dot f' (g s)) s:=by
 simpa only [dot_eq_inner] using hf.inner ℝ hg
def coneMotion (a u n:Vec):Vec :=
  ((1 - dot n u) / (1 - dot n a)) • (a - n) + n - u
def signedPrimitive (a u n:Vec):Vec :=
  u - ((1 - dot a u) / (1 - dot n a)) • n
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
lemma dot_cross_self_left (a b:Vec):dot a (cross a b)=0:=by
 simp [dot,cross,Fin.sum_univ_succ]
 ring
lemma hasDerivAt_lorentz_energy {V:ℝ → Vec} {E B:Vec} {s:ℝ}
    (hV:HasDerivAt V (E+cross (velocity (V s)) B) s):HasDerivAt (fun t=>q (V t)) (dot (velocity (V s)) E) s:=by
  simpa only [dot_add_right,dot_cross_self_left,add_zero] using hasDerivAt_particle_energy hV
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
def signedRemainder (r:ℝ) (a u n aₜ : Vec):Vec :=
  ((1-dot a u)/(r^2*(1-dot n a)^2)) •
    (((1-dot a a)/(1-dot n a)) • n-a) +
  (dot aₜ (signedPrimitive a u n)/(r*(1-dot n a)^2)) • n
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
lemma sphere_norm (n:Sphere):‖n.1‖=1:=by
 simpa only [mem_sphere,dist_zero_right] using n.2
structure TransportPrefix (s:Solution) (T:ℝ):Prop where
 f_smooth:ContDiffOn ℝ 1 s.f (Icc 0 T ×ˢ (univ:Set Phase))
 E_smooth:ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ:Set Vec))
 B_smooth:ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ:Set Vec))
 nonnegative:∀ t ∈ Icc 0 T,∀ z,0 ≤ s.f (t,z)
def goodField (E B:Vec) (n:Vec):ℝ:=‖E+cross n B‖+|dot n B|
structure EnergyPrefix (s:Solution) (T:ℝ):Prop extends TransportPrefix s T where
 energy_nonneg:0 ≤ s.E_cap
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
lemma cross_sub_left (a b c:Vec):cross (a-b) c = cross a c-cross b c:=by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma magnetic_projection_normal_identity (u n B:Vec):dot n (velocityProjection u (cross (u-n) B)) =
      (1-dot n u)*dot n (cross (u-n) B):=by
  have hc:dot u (cross (u-n) B) = dot n (cross (u-n) B):=by
    have hh:=dot_cross_self_left (u-n) B
    rw [dot_sub_left] at hh
    linarith
  simp only [velocityProjection,dot_sub_right,dot_smul_right,hc]
  ring
lemma abs_dot_le (a b:Vec):|dot a b| ≤ ‖a‖*‖b‖:=by
 rw [dot_eq_inner]
 exact abs_real_inner_le_norm a b
lemma velocity_normal_distance_bound (v n:Vec) (hn:‖n‖=1):‖velocity v-n‖ ≤ Real.sqrt (2*(1-dot n (velocity v))):=by
 have hi:=cone_angle_identity v n hn
 rw [norm_sub_rev] at hi
 have hd:=(cone_denom_pos v n hn).le
 have hh:=Real.sq_sqrt (mul_nonneg (by norm_num:(0:ℝ) ≤ 2) hd)
 nlinarith [sq_nonneg ((q v)⁻¹),Real.sqrt_nonneg (2*(1-dot n (velocity v))),
  norm_nonneg (velocity v-n)]
lemma source_energy_rate_bound (v E B n:Vec) (hn : ‖n‖=1) :
    |dot (velocity v) E| ≤ goodField E B n +
      Real.sqrt (2*(1-dot n (velocity v)))*‖B‖:=by
  let u:=velocity v
  have he:dot u E = dot u (E+cross n B)-dot (u-n) (cross n B):=by
    rw [dot_add_right,dot_sub_left,dot_cross_self_left]
    ring
  have hh:=(abs_sub _ _).trans (add_le_add (abs_dot_le u (E+cross n B))
    (abs_dot_le (u-n) (cross n B)))
  rw [← he] at hh
  have hu : ‖u‖ ≤ 1:=(norm_velocity_lt_one v).le
  have hcross : ‖cross n B‖ ≤ ‖B‖:=by simpa only [hn,one_mul] using norm_cross_le n B
  have hb:=mul_le_mul (velocity_normal_distance_bound v n hn) hcross
    (norm_nonneg _) (Real.sqrt_nonneg _)
  have hg:=mul_le_mul_of_nonneg_right hu (norm_nonneg (E+cross n B))
  dsimp [goodField]
  dsimp only [u] at hh hg
  linarith [abs_nonneg (dot n B)]
lemma lorentz_source_normal_acceleration_bound (v E B n:Vec) (hn : ‖n‖=1) :
    |dot n (fderiv ℝ velocity v (E+cross (velocity v) B))| ≤
      (q v)⁻¹*Real.sqrt (2*(1-dot n (velocity v)))*
        (goodField E B n+(1-dot n (velocity v))*‖B‖):=by
  let u:=velocity v
  let d:=1-dot n u
  let θ:=Real.sqrt (2*d)
  have hd:0 ≤ d:=(cone_denom_pos v n hn).le
  have ht:0 ≤ θ:=Real.sqrt_nonneg _
  have he:E+cross u B = (E+cross n B)+cross (u-n) B:=by
    rw [cross_sub_left]
    module
  have hg : |dot n (velocityProjection u (E+cross n B))| ≤ θ*‖E+cross n B‖:=by
    rw [velocityProjection_dot_symm]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_velocityProjection_normal u n (norm_velocity_lt_one v).le hn) (norm_nonneg _))
  have hb : |dot n (velocityProjection u (cross (u-n) B))| ≤ d*θ*‖B‖:=by
    rw [magnetic_projection_normal_identity,abs_mul,abs_of_nonneg hd]
    have hc : |dot n (cross (u-n) B)| ≤ θ*‖B‖:=by
      have hh:=abs_dot_le n (cross (u-n) B)
      rw [hn,one_mul] at hh
      exact hh.trans ((norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right
        (velocity_normal_distance_bound v n hn) (norm_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_left hc hd]
  have hsum : |dot n (velocityProjection u (E+cross u B))| ≤
      θ*(goodField E B n+d*‖B‖):=by
    rw [he,velocityProjection_add,dot_add_right]
    have hh:=abs_add_le (dot n (velocityProjection u (E+cross n B)))
      (dot n (velocityProjection u (cross (u-n) B)))
    dsimp only [goodField]
    nlinarith [mul_nonneg ht (abs_nonneg (dot n B))]
  rw [fderiv_velocity_apply,dot_smul_right,abs_mul,
    abs_of_pos (inv_pos.mpr (q_pos v))]
  have h:=mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (q_pos v).le)
  convert! h using 1; ring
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
lemma cone_denom_le_two (v n:Vec) (hn:‖n‖=1):1-dot n (velocity v)≤2:=by
 have h:=abs_dot_le n (velocity v)
 rw [hn,one_mul] at h
 have h':=(neg_le_abs (dot n (velocity v))).trans h
 linarith [norm_velocity_lt_one v]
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
lemma dot_zero_right_rvm (a:Vec):dot a 0=0:=by simp [dot]
lemma dot_zero_left_rvm (a:Vec):dot 0 a=0:=by simp [dot]
lemma hasDerivAt_line_rvm (y u:Vec):HasDerivAt (fun s:ℝ=>y+s • u) u 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  change HasDerivAt (fun s:ℝ=>y+s • u) (0+(1:ℝ) • u) 0 at hh
  simpa only [zero_add,one_smul] using hh
lemma contDiff_dot_pair {k:ℕ∞ω}:ContDiff ℝ k (fun z:Vec × Vec=>dot z.1 z.2):=by
  unfold dot
  fun_prop
lemma inverseCoordinate_log_deriv {d:ℝ→ℝ} {d' t:ℝ}
    (hd:HasDerivAt d d' t) (hp:0<d t):deriv (fun s=>1/d s) t / (1/d t) = -d'/d t:=by
  have hh:=((hasDerivAt_const t (1:ℝ)).div hd hp.ne').deriv
  change deriv ((fun _:ℝ=>(1:ℝ))/d) t / (1/d t) = -d'/d t
  rw [hh]
  field_simp
  ring
lemma source_cutoff_logarithmic_rates {V:ℝ→Vec} {E B n:Vec} {t:ℝ}
    (hV:HasDerivAt V (E+cross (velocity (V t)) B) t) (hn : ‖n‖=1):let θ:=Real.sqrt ((1-dot n (velocity (V t)))/2)
    |deriv (fun s=>1/q (V s)) t / (1/q (V t))| +
      |deriv (fun s=>Real.sqrt ((1-dot n (velocity (V s)))/2)) t / θ| ≤
      (3/q (V t))*(goodField E B n/θ+θ*‖B‖):=by
  let d:=1-dot n (velocity (V t))
  let θ:=Real.sqrt (d/2)
  let U:=fderiv ℝ velocity (V t) (E+cross (velocity (V t)) B)
  have hdpos:0<d:=cone_denom_pos (V t) n hn
  have hθ : 0<θ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=d/2:=Real.sq_sqrt (by positivity)
  have hθ1 : θ≤1:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,by nlinarith [real_deficit_le_two hn (V t)]⟩
  have htwo:Real.sqrt (2*d)=2*θ:=by
    have hs:=Real.sq_sqrt (show 0≤2*d by positivity)
    nlinarith [Real.sqrt_nonneg (2*d)]
  have hu:HasDerivAt (fun s=>velocity (V s)) U t :=
    ((contDiff_velocity (k:=1)).differentiable one_ne_zero (V t)).hasFDerivAt.comp_hasDerivAt t hV
  have hd:HasDerivAt (fun s=>1-dot n (velocity (V s))) (-dot n U) t:=by
    simpa only [dot_eq_inner,inner_zero_left,add_zero] using ((hasDerivAt_const t n).inner ℝ hu).const_sub (1:ℝ)
  have hq:=inverseCoordinate_log_deriv (hasDerivAt_lorentz_energy hV) (q_pos (V t))
  have ha:=angularCoordinate_log_deriv hd hdpos
  change |deriv (fun s=>1/q (V s)) t / (1/q (V t))|+
      |deriv (fun s=>Real.sqrt ((1-dot n (velocity (V s)))/2)) t/θ| ≤ _
  rw [hq]
  change |-dot (velocity (V t)) E/q (V t)|+
    |deriv (fun s=>Real.sqrt ((1-dot n (velocity (V s)))/2)) t/Real.sqrt ((1-dot n (velocity (V t)))/2)| ≤ _
  rw [ha,abs_div,abs_neg,abs_of_pos (q_pos (V t)),abs_div,abs_neg]
  change |dot (velocity (V t)) E|/q (V t)+|dot n U|/|2*d| ≤ _
  rw [abs_of_pos (by positivity:0<2*d)]
  have he : |dot (velocity (V t)) E|≤ goodField E B n+2*θ*‖B‖:=by
    simpa only [← htwo] using source_energy_rate_bound (V t) E B n hn
  have hu' : |dot n U|≤(q (V t))⁻¹*(2*θ)*(goodField E B n+d*‖B‖):=by
    simpa only [U,← htwo] using lorentz_source_normal_acceleration_bound (V t) E B n hn
  have hG:0≤ goodField E B n:=by unfold goodField; positivity
  calc
    _ ≤ (goodField E B n+2*θ*‖B‖)/q (V t)+
        ((q (V t))⁻¹*(2*θ)*(goodField E B n+d*‖B‖))/(2*d) :=
      add_le_add (div_le_div_of_nonneg_right he (q_pos _).le)
        (div_le_div_of_nonneg_right hu' (by positivity))
    _ = (q (V t))⁻¹*(goodField E B n+goodField E B n/(2*θ)+3*θ*‖B‖):=by
      have hdθ : d=2*θ^2:=by linarith
      rw [hdθ]
      field_simp
      ring
    _ ≤ (q (V t))⁻¹*(3*(goodField E B n/θ+θ*‖B‖)):=by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (q_pos _).le)
      apply (mul_le_mul_iff_right₀ hθ).mp
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hθ1 hG]
    _ = _:=by ring
lemma coneMotion_tangent {a u n:Vec} (hn : ‖n‖=1) (hD:1-dot n a≠0):dot n (coneMotion a u n)=0:=by
  simp only [coneMotion,dot_add_right,dot_sub_right,dot_smul_right,dot_self,hn,one_pow]
  field_simp
  ring
lemma geometric_cutoff_logarithmic_rates {v w n:Vec} {r:ℝ}
    (hn : ‖n‖=1) (hr:0<r)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity w)):let d:=1-dot n (velocity v)
    let D:=1-dot n (velocity w)
    let N:=r⁻¹ • coneMotion (velocity w) (velocity v) n
    |(d/D-1)/r| + |dot N (velocity v)/(2*d)| +
      |dot N (velocity w)/(2*D)| ≤ 5/r:=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity w)
  let θ:=Real.sqrt (d/2)
  let φ:=Real.sqrt (D/2)
  let N:=r⁻¹ • coneMotion (velocity w) (velocity v) n
  have hd:0<d:=cone_denom_pos v n hn
  have hD:0<D:=cone_denom_pos w n hn
  have hθ : 0<θ:=Real.sqrt_pos.mpr (by positivity)
  have hφ : 0<φ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=d/2:=Real.sq_sqrt (by positivity)
  have hφsq : φ^2=D/2:=Real.sq_sqrt (by positivity)
  have hdθ : d=2*θ^2:=by linarith
  have hDφ : D=2*φ^2:=by linarith
  have hθφ : θ≤φ:=Real.sqrt_le_sqrt (by dsimp [d,D]; linarith)
  have hun : ‖velocity v-n‖≤2*θ:=by
    apply (velocity_normal_distance_bound v n hn).trans_eq
    change Real.sqrt (2*d)=2*θ
    have hh:=Real.sq_sqrt (show 0≤2*d by positivity)
    nlinarith [Real.sqrt_nonneg (2*d)]
  have han : ‖velocity w-n‖≤2*φ:=by
    apply (velocity_normal_distance_bound w n hn).trans_eq
    change Real.sqrt (2*D)=2*φ
    have hh:=Real.sq_sqrt (show 0≤2*D by positivity)
    nlinarith [Real.sqrt_nonneg (2*D)]
  have hfac:(d/D)*(2*φ)≤2*θ:=by
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hD).mpr
    rw [hdθ,hDφ]
    nlinarith [mul_nonneg (show 0≤4*θ*φ by positivity) (sub_nonneg.mpr hθφ)]
  have hmotion : ‖coneMotion (velocity w) (velocity v) n‖≤4*θ:=by
    have he:coneMotion (velocity w) (velocity v) n =
        (d/D) • (velocity w-n)-(velocity v-n):=by unfold coneMotion; dsimp [d,D]; module
    rw [he]
    calc
      _ ≤ ‖(d/D) • (velocity w-n)‖+‖velocity v-n‖:=norm_sub_le _ _
      _ ≤ (d/D)*(2*φ)+2*θ:=by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hd hD)]
        exact add_le_add (mul_le_mul_of_nonneg_left han (div_nonneg hd.le hD.le)) hun
      _ ≤ _:=by linarith
  have hnorm : ‖N‖≤4*θ/r:=by
    dsimp only [N]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)]
    exact (mul_le_mul_of_nonneg_left hmotion (inv_nonneg.mpr hr.le)).trans_eq (by ring)
  have htan:dot N n=0:=by
    dsimp only [N]
    rw [dot_smul_left,dot_comm _ n,coneMotion_tangent hn hD.ne',mul_zero]
  have hsDot : |dot N (velocity v)|≤(4*θ/r)*(2*θ):=by
    have he:dot N (velocity v)=dot N (velocity v-n):=by rw [dot_sub_right,htan,sub_zero]
    rw [he]
    exact (abs_dot_le _ _).trans (mul_le_mul hnorm hun (norm_nonneg _) (by positivity))
  have hrDot : |dot N (velocity w)|≤(4*θ/r)*(2*φ):=by
    have he:dot N (velocity w)=dot N (velocity w-n):=by rw [dot_sub_right,htan,sub_zero]
    rw [he]
    exact (abs_dot_le _ _).trans (mul_le_mul hnorm han (norm_nonneg _) (by positivity))
  have hsRate : |dot N (velocity v)/(2*d)|≤2/r:=by
    rw [abs_div,abs_of_pos (by positivity:0<2*d)]
    apply (div_le_iff₀ (by positivity:0<2*d)).mpr
    apply hsDot.trans_eq
    rw [hdθ]
    ring
  have hrRate : |dot N (velocity w)/(2*D)|≤2/r:=by
    rw [abs_div,abs_of_pos (by positivity:0<2*D)]
    apply (div_le_iff₀ (by positivity:0<2*D)).mpr
    apply hrDot.trans
    rw [hDφ]
    have hh:=mul_le_mul_of_nonneg_right hθφ (show 0≤8*φ/r by positivity)
    convert hh using 1 <;> ring
  have hrad : |(d/D-1)/r|≤1/r:=by
    rw [abs_div,abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    apply abs_le.mpr
    constructor
    · linarith [div_nonneg hd.le hD.le]
    · have hh:d/D≤1:=(div_le_one hD).mpr hsmall
      linarith
  change |(d/D-1)/r|+|dot N (velocity v)/(2*d)|+|dot N (velocity w)/(2*D)|≤5/r
  exact (add_le_add (add_le_add hrad hsRate) hrRate).trans_eq (by ring)
def phaseAcceleration (E B:Field) (α : Phase → ℝ → Phase) (z:Phase) (t:ℝ):Vec :=
  fderiv ℝ velocity (α z t).2 (E (t,(α z t).1)+cross (velocity (α z t).2) (B (t,(α z t).1)))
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
def prefixParticle (s:Solution) (T:ℝ) (p:ℝ × Phase):ℝ :=
 s.f (prefixClamp T p.1,p.2)
def prefixField (E : Field) (T : ℝ) (p : ℝ × Vec) : Vec :=
  E (prefixClamp T p.1,p.2)
lemma EnergyPrefix.continuous_prefixParticle {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0 ≤ T):Continuous (prefixParticle s T) :=
 hs.f_smooth.continuousOn.comp_continuous
  ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
  (fun p=>⟨prefixClamp_mem hT p.1,mem_univ _⟩)
lemma continuous_prefixField {E : Field} {T : ℝ}
    (hE : ContinuousOn E (Icc 0 T ×ˢ (univ : Set Vec))) (hT : 0 ≤ T) :
    Continuous (prefixField E T) :=
  hE.comp_continuous
    ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
    (fun p => ⟨prefixClamp_mem hT p.1,mem_univ _⟩)
lemma measurable_coneBinDensity {g:Particle} (hg:Measurable g) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin):Measurable (fun z:ConeCoordinate=>∫⁻ v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),ENNReal.ofReal (g (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v)))):=by
 let H:Set (ConeCoordinate × Vec) :=
  {p | p.2∈coneBinMomentumSet B p.1.2.2.1 (velocity (V p.1.1))}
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
    AEMeasurable (fun z : ConeCoordinate => physicalBinDensity s X V B z.1 z.2.1 z.2.2)
      (physicalBinMeasure V B J) := by
  have hm := (measurable_coneBinDensity (hs.continuous_prefixParticle hT).measurable hX hV B).aemeasurable
    (μ := physicalBinMeasure V B J)
  apply hm.congr
  apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV B hJ)
  intro z hz
  unfold physicalBinDensity
  apply lintegral_congr
  intro v
  rw [prefixParticle,prefixClamp_eq (show z.2.1∈Icc 0 T from ⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩)]
def prefixConeGood (s : Solution) (T : ℝ) (X : ℝ → Vec) (z : ConeCoordinate) : ℝ :=
  goodField (prefixField s.E T (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
    (prefixField s.B T (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1
lemma EnergyPrefix.measurable_prefixConeGood {s : Solution} {T : ℝ}
    (hs : EnergyPrefix s T) (hT : 0 ≤ T) {X : ℝ → Vec} (hX : Measurable X) :
    Measurable (prefixConeGood s T X) := by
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
lemma small_primitive_norm {a u n:Vec} {θ φ : ℝ}
    (hn : ‖n‖=1) (hθ : 0 ≤ θ) (hφ : 0 < φ) (hφ1 : φ ≤ 1)
    (hD : φ^2/2 ≤ 1-dot n a)
    (hun : ‖u-n‖ ≤ 4*θ)
    (he : |(1-dot a u)-(1-dot n a)| ≤ 24*φ*θ) :
    ‖signedPrimitive a u n‖ ≤ 52*θ/φ:=by
  have hDpos:0 < 1-dot n a:=lt_of_lt_of_le (by positivity) hD
  have hratio : |(1-dot n a-(1-dot a u))/(1-dot n a)| ≤ 48*θ/φ:=by
    rw [abs_div,abs_of_pos hDpos,abs_sub_comm]
    apply (div_le_iff₀ hDpos).mpr
    have hm:=mul_le_mul_of_nonneg_left hD (by positivity:0 ≤ 48*θ/φ)
    have hh:48*θ/φ*(φ^2/2)=24*φ*θ:=by field_simp; ring
    rw [hh] at hm
    exact he.trans hm
  rw [signedPrimitive_decomposition a u n hDpos.ne']
  calc
    _ ≤ ‖u-n‖+‖((1-dot n a-(1-dot a u))/(1-dot n a)) • n‖:=norm_add_le _ _
    _ ≤ 4*θ+48*θ/φ:=by simpa only [norm_smul,Real.norm_eq_abs,hn,mul_one] using add_le_add hun hratio
    _ ≤ _:=by
      apply (le_div_iff₀ hφ).mpr
      have hm:=mul_le_mul_of_nonneg_left hφ1 (by positivity:0 ≤ 4*θ)
      field_simp
      nlinarith
lemma small_primitive_acceleration_pairing {a u n b:Vec} {θ φ K:ℝ}
    (hθ : 0 ≤ θ) (hφ : 0 < φ) (hK:0 ≤ K)
    (hD : φ^2/2 ≤ 1-dot n a) (hun : ‖u-n‖ ≤ 4*θ)
    (he : |(1-dot a u)-(1-dot n a)| ≤ 24*φ*θ)
    (hb : ‖b‖ ≤ K) (hbn : |dot b n| ≤ 20*φ*K) :
    |dot b (signedPrimitive a u n)| ≤ 964*θ*K:=by
  have hDpos:0 < 1-dot n a:=lt_of_lt_of_le (by positivity) hD
  have hratio : |(1-dot n a-(1-dot a u))/(1-dot n a)| ≤ 48*θ/φ:=by
    rw [abs_div,abs_of_pos hDpos,abs_sub_comm]
    apply (div_le_iff₀ hDpos).mpr
    have hm:=mul_le_mul_of_nonneg_left hD (by positivity:0 ≤ 48*θ/φ)
    have hh:48*θ/φ*(φ^2/2)=24*φ*θ:=by field_simp; ring
    rw [hh] at hm
    exact he.trans hm
  rw [signedPrimitive_decomposition _ _ _ hDpos.ne',dot_add_right,dot_smul_right]
  calc
    _ ≤ |dot b (u-n)|+|(1-dot n a-(1-dot a u))/(1-dot n a)*dot b n|:=abs_add_le _ _
    _ ≤ ‖b‖*‖u-n‖+|(1-dot n a-(1-dot a u))/(1-dot n a)| *|dot b n|:=by
      rw [abs_mul]
      apply add_le_add _ le_rfl
      rw [dot_eq_inner]
      exact abs_real_inner_le_norm _ _
    _ ≤ K*(4*θ)+(48*θ/φ)*(20*φ*K):=by gcongr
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
lemma receiver_small_primitive_pairing (w K u n:Vec) {θ φ : ℝ}
    (hn : ‖n‖=1) (hθ : 0 ≤ θ) (hφ : 0 < φ)
    (hD : φ^2/2 ≤ 1-dot n (velocity w))
    (hDu:1-dot n (velocity w) ≤ 8*φ^2)
    (hun : ‖u-n‖ ≤ 4*θ)
    (he : |(1-dot (velocity w) u)-(1-dot n (velocity w))| ≤ 24*φ*θ) :
    |dot (fderiv ℝ velocity w K) (signedPrimitive (velocity w) u n)| ≤
      964*θ*(‖K‖/q w):=by
  have hb:=receiver_acceleration_bounds w K n hn hφ.le hDu
  have hK:0 ≤ ‖K‖/q w:=div_nonneg (norm_nonneg _) (q_pos w).le
  apply small_primitive_acceleration_pairing hθ hφ hK hD hun he hb.1
  exact hb.2.trans (mul_le_mul_of_nonneg_right (by nlinarith) hK)
lemma receiver_bulk_vector_bound {w n:Vec} (hn : ‖n‖=1) :
    ‖((1-dot (velocity w) (velocity w))/(1-dot n (velocity w))) • n-velocity w‖ ≤ 3:=by
  have hD:0 < 1-dot n (velocity w):=cone_denom_pos w n hn
  have hnon:0 ≤ 1-dot (velocity w) (velocity w):=by
    rw [dot_self]
    nlinarith [norm_velocity_lt_one w,norm_nonneg (velocity w)]
  have hfrac : |(1-dot (velocity w) (velocity w))/(1-dot n (velocity w))| ≤ 2:=by
    rw [abs_of_nonneg (div_nonneg hnon hD.le)]
    apply (div_le_iff₀ hD).mpr
    have hh:=sq_nonneg ‖n-velocity w‖
    rw [norm_sub_sq_real,← dot_eq_inner,hn,one_pow] at hh
    rw [dot_self]
    linarith
  calc
    _ ≤ ‖((1-dot (velocity w) (velocity w))/(1-dot n (velocity w))) • n‖+
        ‖velocity w‖:=norm_sub_le _ _
    _ ≤ 2+1:=by
      rw [norm_smul,Real.norm_eq_abs,hn,mul_one]
      exact add_le_add hfrac (norm_velocity_lt_one w).le
    _ = _:=by norm_num
lemma small_energy_ratio {a u n:Vec} {θ φ : ℝ}
    (_hθ : 0 ≤ θ) (hφ : 0 < φ) (hsmall : θ ≤ φ)
    (hD : φ^2/2 ≤ 1-dot n a)
    (he : |(1-dot a u)-(1-dot n a)| ≤ 24*φ*θ) :
    |(1-dot a u)/(1-dot n a)| ≤ 49:=by
  have hDp:0<1-dot n a:=lt_of_lt_of_le (by positivity) hD
  rw [abs_div,abs_of_pos hDp]
  apply (div_le_iff₀ hDp).mpr
  have hab : |1-dot a u| ≤ |(1-dot a u)-(1-dot n a)|+|1-dot n a| :=
    calc
      _ = |((1-dot a u)-(1-dot n a))+(1-dot n a)|:=by congr 1; ring
      _ ≤ _:=abs_add_le _ _
  rw [abs_of_pos hDp] at hab
  have hm:=mul_le_mul_of_nonneg_left hsmall (by positivity:0≤24*φ)
  nlinarith
lemma signedRemainder_physical_decomposition {r f:ℝ} {a u n b:Vec}
    (hr:r≠0) (hD:1-dot n a≠0):(f*(1-dot n a)) • signedRemainder r a u n b =
      (f/r^2*((1-dot a u)/(1-dot n a))) •
        (((1-dot a a)/(1-dot n a)) • n-a) +
      (f/r*(dot b (signedPrimitive a u n)/(1-dot n a))) • n:=by
  ext i
  simp only [signedRemainder,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
lemma signedRemainder_small_norm {r f θ φ : ℝ} (w K u n:Vec)
    (hr:0<r) (hf:0≤ f) (hn : ‖n‖=1) (hθ : 0≤θ) (hφ : 0<φ)
    (hsmall : θ≤φ) (hD : φ^2/2≤1-dot n (velocity w))
    (hDu:1-dot n (velocity w)≤8*φ^2) (hun : ‖u-n‖≤4*θ)
    (he : |(1-dot (velocity w) u)-(1-dot n (velocity w))|≤24*φ*θ) :
    ‖(f*(1-dot n (velocity w))) •
      signedRemainder r (velocity w) u n (fderiv ℝ velocity w K)‖ ≤
      147*f/r^2+1928*f*θ*(‖K‖/q w)/(r*φ^2):=by
  have hDp:0<1-dot n (velocity w):=cone_denom_pos w n hn
  have hpair:=receiver_small_primitive_pairing w K u n hn hθ hφ hD hDu hun he
  have hratio:=small_energy_ratio hθ hφ hsmall hD he
  have hK:0≤‖K‖/q w:=div_nonneg (norm_nonneg _) (q_pos w).le
  have hpairD : |dot (fderiv ℝ velocity w K) (signedPrimitive (velocity w) u n)/
      (1-dot n (velocity w))| ≤ 1928*θ*(‖K‖/q w)/φ^2:=by
    rw [abs_div,abs_of_pos hDp]
    apply (div_le_iff₀ hDp).mpr
    have hm:=mul_le_mul_of_nonneg_left hD
      (by positivity:0≤1928*θ*(‖K‖/q w)/φ^2)
    have heq:1928*θ*(‖K‖/q w)/φ^2*(φ^2/2)=964*θ*(‖K‖/q w):=by field_simp; ring
    rw [heq] at hm
    exact hpair.trans hm
  rw [signedRemainder_physical_decomposition hr.ne' hDp.ne']
  calc
    _ ≤ ‖(f/r^2*((1-dot (velocity w) u)/(1-dot n (velocity w)))) •
        (((1-dot (velocity w) (velocity w))/(1-dot n (velocity w))) • n-velocity w)‖+
      ‖(f/r*(dot (fderiv ℝ velocity w K) (signedPrimitive (velocity w) u n)/(1-dot n (velocity w)))) • n‖ :=
      norm_add_le _ _
    _ ≤ (f/r^2*49)*3+(f/r*(1928*θ*(‖K‖/q w)/φ^2))*1:=by
      simp only [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg hf (sq_nonneg r)),
        abs_of_nonneg (div_nonneg hf hr.le)]
      exact add_le_add (mul_le_mul
        (mul_le_mul_of_nonneg_left hratio (by positivity)) (receiver_bulk_vector_bound hn)
        (norm_nonneg _) (by positivity))
        (by rw [hn,mul_one,mul_one]; exact mul_le_mul_of_nonneg_left hpairD (by positivity))
    _ = _:=by field_simp; ring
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
lemma sourceRepresentative_mem_range {n:ℕ} {v:Vec} {P:ℝ} (h:DyadicBand n (1/q v)) (hP:1024*q v≤P):sourceRepresentative n∈Icc (64:ℝ) P:=by
  have hh:=dyadicBand_source_range h
  have hp:(1:ℝ)≤(2:ℝ)^n:=one_le_pow₀ (by norm_num)
  constructor
  · dsimp [sourceRepresentative]; linarith
  · nlinarith [q_pos v]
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
abbrev ConeKernelState:=(ℝ×ℝ)×(Vec×Phase)
def coneKernelDomain (T:ℝ):Set ConeKernelState :=
  (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ (sphere (0:Vec) 1 ×ˢ univ)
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
def normalisedPrimitive (r:ℝ) (a u n:Vec):Vec :=
  (r/(1-dot n u)) • signedPrimitive a u n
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
def prefixMomentumForce (_s:Solution) (_α:Phase → ℝ → Phase) (T:ℝ) (z:ReceiverCurve T) (t:ℝ):Vec :=
 z.force (prefixClamp T t)
lemma PhaseFlowOn.continuous_prefixMomentumForce {s:Solution} {T:ℝ}
 (_F:PhaseFlowOn s.E s.B T) (_hs:EnergyPrefix s T) (hT:0 ≤ T) (z:ReceiverCurve T):
 Continuous (prefixMomentumForce s _F.flow T z) :=
 z.force_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (prefixClamp_mem hT)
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
def coneKernelInterior (T:ℝ):Set ConeKernelState :=
  coneKernelDomain T ∩ {p | p.1.2<p.1.1}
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
lemma stateCutoff_source_bound {C T r:ℝ} {n v w E B:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hr:0<r) (hn : ‖n‖=1) (Q:Set (Fin 4→ℕ)) :
    |fderiv ℝ (stateCutoff T Q) (r,n,v,w)
      (cutoffSourceTangent (E+cross (velocity v) B))| ≤
      625*C*((3/q v)*(goodField E B n/Real.sqrt ((1-dot n (velocity v))/2)+
        Real.sqrt ((1-dot n (velocity v))/2)*‖B‖)):=by
  let V:ℝ→Vec:=fun t=>v+t • (E+cross (velocity v) B)
  have hV:HasDerivAt V (E+cross (velocity v) B) 0:=hasDerivAt_line_rvm v _
  have hv0:V 0=v:=by simp [V]
  have hz:HasDerivAt (fun t:ℝ=>(r,n,V t,w))
      (cutoffSourceTangent (E+cross (velocity v) B)) 0 :=
    (hasDerivAt_const 0 r).prodMk ((hasDerivAt_const 0 n).prodMk (hV.prodMk (hasDerivAt_const 0 w)))
  have hb:=stateCutoff_curve_log_bound (T:=T) hC0 hC hz hr hn Q
  have hs:=source_cutoff_logarithmic_rates (hV.congr_deriv (by rw [hv0])) hn
  simp only [hv0] at hb hs
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Fin.sum_univ_succ,Fin.isValue,physicalCutoffCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero,
    deriv_const,zero_div,abs_zero] using hs
lemma stateCutoff_geometry_bound {C T r:ℝ} {n v w:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hr:0<r) (hn : ‖n‖=1)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity w)) (Q:Set (Fin 4→ℕ)) :
    |fderiv ℝ (stateCutoff T Q) (r,n,v,w)
      (cutoffGeometryTangent r ((1-dot n (velocity v))/(1-dot n (velocity w)))
        (velocity w) (velocity v) n)| ≤ 625*C*(5/r):=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity w)
  let M:=r⁻¹ • coneMotion (velocity w) (velocity v) n
  let N:ℝ→Vec:=fun s=>n+s • M
  let R:ℝ→ℝ:=fun s=>r+s*(d/D-1)
  have hN:HasDerivAt N M 0:=hasDerivAt_line_rvm n M
  have hR:HasDerivAt R (d/D-1) 0:=by
    convert (hasDerivAt_const (0:ℝ) r).add ((hasDerivAt_id (0:ℝ)).mul_const (d/D-1)) using 1 <;>
      first | rfl | simp only [zero_add,one_mul]
  have hn0:N 0=n:=by simp [N]
  have hr0:R 0=r:=by simp [R]
  have hz:HasDerivAt (fun s:ℝ=>(R s,N s,v,w))
      (cutoffGeometryTangent r (d/D) (velocity w) (velocity v) n) 0 :=
    hR.prodMk (hN.prodMk ((hasDerivAt_const 0 v).prodMk (hasDerivAt_const 0 w)))
  have hb:=stateCutoff_curve_log_bound (T:=T) hC0 hC hz (by rwa [hr0]) (by rwa [hn0]) Q
  simp only [hr0,hn0] at hb
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd:HasDerivAt (fun s=>1-dot (N s) (velocity v)) (-dot M (velocity v)) 0:=by
    have hh:=(hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_dot hN (hasDerivAt_const 0 (velocity v)))
    convert hh using 1 <;> first | rfl | simp only [dot_zero_right_rvm,zero_add,zero_sub]
  have hD:HasDerivAt (fun s=>1-dot (N s) (velocity w)) (-dot M (velocity w)) 0:=by
    have hh:=(hasDerivAt_const (0:ℝ) (1:ℝ)).sub (hasDerivAt_dot hN (hasDerivAt_const 0 (velocity w)))
    convert hh using 1 <;> first | rfl | simp only [dot_zero_right_rvm,zero_add,zero_sub]
  have hed:=angularCoordinate_log_deriv hd (by rw [hn0]; exact cone_denom_pos _ _ hn)
  have heD:=angularCoordinate_log_deriv hD (by rw [hn0]; exact cone_denom_pos _ _ hn)
  have her:deriv (fun s=>R s/max 1 T) 0/(r/max 1 T)=(d/D-1)/r:=by
    rw [(hR.div_const (max 1 T)).deriv]
    have hm:max 1 T≠0:=(lt_of_lt_of_le (by norm_num:(0:ℝ)<1) (le_max_left _ _)).ne'
    field_simp
  simp only [hn0] at hed heD
  simp only [Fin.sum_univ_succ,Fin.isValue,physicalCutoffCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero,
    deriv_const,zero_div,abs_zero,zero_add]
  rw [hed,heD,her]
  simp only [neg_div,abs_neg]
  have hh:=geometric_cutoff_logarithmic_rates (v:=v) (w:=w) hn hr hsmall
  dsimp only at hh
  dsimp only [d,D,M]
  linarith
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
lemma unprojected_physical_small_primitive {v W n:Vec}
    (hn : ‖n‖=1) (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) :
    ‖signedPrimitive (velocity W) (velocity v) n‖ ≤
      52*Real.sqrt ((1-dot n (velocity v))/2)/Real.sqrt ((1-dot n (velocity W))/2):=by
  let θ:=Real.sqrt ((1-dot n (velocity v))/2)
  let φ:=Real.sqrt ((1-dot n (velocity W))/2)
  have hd:=cone_denom_pos v n hn
  have hD:=cone_denom_pos W n hn
  have hθ : 0<θ:=Real.sqrt_pos.mpr (by positivity)
  have hφ : 0<φ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=(1-dot n (velocity v))/2:=Real.sq_sqrt (by positivity)
  have hφsq : φ^2=(1-dot n (velocity W))/2:=Real.sq_sqrt (by positivity)
  have hφ1 : φ≤1:=(Real.sqrt_le_iff).mpr ⟨by norm_num,by nlinarith [cone_denom_le_two W n hn]⟩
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
  exact small_primitive_norm hn hθ.le hφ hφ1 (by nlinarith) hun he
lemma unprojected_physical_cutoff_cost {v W n:Vec} {r f c L:ℝ}
    (hn : ‖n‖=1) (hr:0<r) (hf:0≤ f)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (hL : |L|≤ c):let θ:=Real.sqrt ((1-dot n (velocity v))/2)
    let φ:=Real.sqrt ((1-dot n (velocity W))/2)
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*L) •
      signedPrimitive (velocity W) (velocity v) n‖ ≤
      52*(f/r)*(φ/θ)*c:=by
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
  have hp:=unprojected_physical_small_primitive hn hsmall
  change ‖(f*D/(r*d)*L) • _‖≤52*(f/r)*(φ/θ)*c
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤ f*D/(r*d))]
  calc
    _ ≤ (f*D/(r*d)*c)*(52*θ/φ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hp (norm_nonneg _) (by positivity)
    _ = _:=by
      have he:d=2*θ^2:=by linarith
      have hE:D=2*φ^2:=by linarith
      rw [he,hE]
      field_simp
lemma unprojected_source_cutoff_cost {C T r f:ℝ} {n v W E B:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hr:0<r) (hf:0≤ f)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (Q:Set (Fin 4→ℕ)):let θ:=Real.sqrt ((1-dot n (velocity v))/2)
    let φ:=Real.sqrt ((1-dot n (velocity W))/2)
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffSourceTangent (E+cross (velocity v) B))) •
      signedPrimitive (velocity W) (velocity v) n‖ ≤
      97500*C*(f/r)*(φ/q v)*(goodField E B n/θ^2+‖B‖):=by
  have hd:=cone_denom_pos v n hn
  have hθ : 0<Real.sqrt ((1-dot n (velocity v))/2):=Real.sqrt_pos.mpr (by positivity)
  have hb:=unprojected_physical_cutoff_cost hn hr hf hsmall
    (stateCutoff_source_bound (T:=T) (v:=v) (w:=W) (E:=E) (B:=B) hC0 hC hr hn Q)
  exact hb.trans_eq (by field_simp; ring)
lemma unprojected_geometry_cutoff_cost {C T r f:ℝ} {n v W:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hr:0<r) (hf:0≤ f)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (Q:Set (Fin 4→ℕ)):let θ:=Real.sqrt ((1-dot n (velocity v))/2)
    let φ:=Real.sqrt ((1-dot n (velocity W))/2)
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffGeometryTangent r ((1-dot n (velocity v))/(1-dot n (velocity W)))
          (velocity W) (velocity v) n)) •
      signedPrimitive (velocity W) (velocity v) n‖ ≤
      162500*C*f*φ/(r^2*θ):=by
  have hb:=unprojected_physical_cutoff_cost hn hr hf hsmall
    (stateCutoff_geometry_bound (T:=T) (v:=v) (w:=W) hC0 hC hr hn hsmall Q)
  exact hb.trans_eq (by field_simp; ring)
lemma unprojected_receiver_cutoff_cost {C T r f:ℝ} {n v W K:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hr:0<r) (hf:0≤ f)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (Q:Set (Fin 4→ℕ)):let θ:=Real.sqrt ((1-dot n (velocity v))/2)
    let φ:=Real.sqrt ((1-dot n (velocity W))/2)
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffReceiverTangent ((1-dot n (velocity v))/(1-dot n (velocity W))) K)) •
      signedPrimitive (velocity W) (velocity v) n‖ ≤
      32500*C*f*θ*‖K‖/(r*q W*φ^2):=by
  have hd:=cone_denom_pos v n hn
  have hD:=cone_denom_pos W n hn
  have hθ : 0<Real.sqrt ((1-dot n (velocity v))/2):=Real.sqrt_pos.mpr (by positivity)
  have hφ : 0<Real.sqrt ((1-dot n (velocity W))/2):=Real.sqrt_pos.mpr (by positivity)
  have hb:=unprojected_physical_cutoff_cost hn hr hf hsmall
    (stateCutoff_receiver_bound (T:=T) (v:=v) (w:=W) (K:=K) hC0 hC hr hn Q)
  exact hb.trans_eq (by field_simp; ring)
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
lemma cappedRepresentative_le_four {a b:ℕ} (h:b ≤ a+2):cappedRepresentative a ≤ 4*cappedRepresentative b:=by
  have hp:=pow_le_pow_of_le_one (by norm_num:(0:ℝ) ≤ 2⁻¹) (by norm_num:(2:ℝ)⁻¹ ≤ 1) h
  dsimp only [cappedRepresentative]
  rw [pow_add] at hp
  norm_num at hp
  nlinarith
def coneFoot (X : ℝ→Vec) (z : ConeCoordinate) : ℝ×Vec :=
  (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)
lemma measurable_coneFoot {X : ℝ→Vec} (hX : Measurable X) : Measurable (coneFoot X) := by
  exact (measurable_fst.comp measurable_snd).prodMk
    ((hX.comp measurable_fst).sub ((measurable_fst.sub (measurable_fst.comp measurable_snd)).smul
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))))
def prefixConeMagnetic (s : Solution) (T : ℝ) (X : ℝ→Vec) (z : ConeCoordinate) : ℝ :=
  ‖prefixField s.B T (coneFoot X z)‖
lemma EnergyPrefix.measurable_prefixConeMagnetic {s : Solution} {T : ℝ}
    (hs : EnergyPrefix s T) (hT : 0≤T) {X : ℝ→Vec} (hX : Measurable X) :
    Measurable (prefixConeMagnetic s T X) :=
  ((continuous_prefixField hs.B_smooth.continuousOn hT).measurable.comp
    (measurable_coneFoot hX)).norm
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
lemma selectedDyadicCutoff_active {ι : Type*} [Fintype ι] {Q:Set (ι→ℕ)} {x : ι→ℝ}
    (h:selectedDyadicCutoff Q x≠0):∃k∈Q,0<dyadicMultiFactor k x:=by
  classical
  by_contra hh
  push Not at hh
  apply h
  suffices hz:∀k,Q.indicator (fun k=>dyadicMultiFactor k x) k=0 by
    simp only [selectedDyadicCutoff,hz,tsum_zero]
  intro k
  by_cases hk:k∈Q
  · rw [Set.indicator_of_mem hk]
    exact le_antisymm (hh k hk) (dyadicMultiFactor_nonneg _ _)
  · exact Set.indicator_of_notMem hk _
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
lemma PhaseFlowOn.selectedConeTriangle_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelInterior T))
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J):Measurable (selectedConeTriangle s F.flow zX T Q A W J) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp
    (((hW.indicator hJ).comp measurable_fst.fst).prodMk
      (F.triangleConeKernel_measurable_interior hs zX (F.selectedConeKernel_continuousOn zX Q hA)))
lemma cappedRepresentative_pos (n:ℕ):0 < cappedRepresentative n:=by
 dsimp [cappedRepresentative]
 positivity
lemma cappedRepresentative_le_one (n:ℕ):cappedRepresentative n ≤ 1:=by
 exact pow_le_one₀ (by norm_num) (by norm_num)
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
lemma restrict_inside_finite_prefix {T:ℝ} {J:Set ℝ} (hJT:J⊆Icc 0 T):(volume:Measure ℝ).restrict J=volume.restrict (Ioo 0 T∩J):=by
  apply Measure.restrict_congr_set
  filter_upwards [Ioo_ae_eq_Icc (μ:=(volume:Measure ℝ)) (a:=0) (b:=T)] with t ht
  apply propext
  constructor
  · intro hj
    exact ⟨ht.mpr (hJT hj),hj⟩
  · exact fun h=>h.2
def remainderConeKernel (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀) (p:ConeKernelState):Vec :=
  normalisedRemainder (p.1.1-p.1.2) (velocity (zX p.1.1).2)
    (velocity p.2.2.2) p.2.1 (receiverAcceleration zX p.1.1)
lemma selectedConeTriangle_norm_le {s:Solution} {α : Phase→ℝ→Phase} {zX : ℝ → Phase} {T:ℝ}
    (Q:Set (Fin 4→ℕ)) (A:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec) (J:Set ℝ)
    (p:TrianglePhase) :
    ‖selectedConeTriangle s α zX T Q A W J p‖≤
      ‖J.indicator W p.1.1 (triangleConeKernel s α zX T A p)‖:=by
  classical
  by_cases hp:p∈trianglePhaseDomain T
  · have hr:0<p.1.1-p.1.2.1:=sub_pos.mpr hp.2.2
    have hrT:p.1.1-p.1.2.1≤ max 1 T:=by
      linarith only [hp.1.2,hp.2.1,le_max_right (1:ℝ) T]
    have hu:=selectedDyadicCutoff_mem_unit
      (physicalCutoffCoordinates_pos (T:=T) (v:=p.2) (w:=(zX p.1.1).2) (sphere_norm p.1.2.2) hr)
      (physicalCutoffCoordinates_le_one (T:=T) (sphere_norm p.1.2.2) hrT) Q
    have he:selectedConeTriangle s α zX T Q A W J p=
        stateCutoff T Q (p.1.1-p.1.2.1,p.1.2.2.1,p.2,(zX p.1.1).2) •
          J.indicator W p.1.1 (triangleConeKernel s α zX T A p):=by
      simp only [selectedConeTriangle,triangleConeKernel,Set.indicator_of_mem hp,
        selectedConeKernel,coneCutoffState,triangleKernelState,map_smul]
      module
    rw [he,norm_smul,Real.norm_eq_abs]
    change |selectedDyadicCutoff Q _| * _ ≤ _
    rw [abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)).trans_eq (one_mul _)
  · simp only [selectedConeTriangle,triangleConeKernel,Set.indicator_of_notMem hp,map_zero]
    exact le_rfl
def representativeGoodCost {T : ℝ} (s : Solution) (_F : PhaseFlowOn s.E s.B T)
    (zX : ReceiverCurve T) (w : ℝ) (k : Fin 4→ℕ) (a b : ℝ) : ℝ≥0∞ :=
  let p := sourceRepresentative (k 0)
  let θ := cappedRepresentative (k 1)
  let φ := cappedRepresentative (k 2)
  let X := fun t=>(prefixCurve T zX t).1
  let V := fun t=>(prefixCurve T zX t).2
  let B := representativeClosedBin T w k
  ENNReal.ofReal (φ/(p*θ^2)) *
    (∫⁻z : ConeCoordinate, ENNReal.ofReal (z.1-z.2.1)*
      ENNReal.ofReal (prefixConeGood s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2
        ∂physicalBinMeasure V B (Icc a b))
def representativeSelected [SelCarrier] (_P _M _A _w _I : ℝ) (k : Fin 4 → ℕ) : Prop := k ∈ SelCarrier.sel
def representativeSmallSector (P:ℝ):Set (Fin 4→ℕ) :=
 {k | sourceRepresentative (k 0)≤P ∧
  1/sourceRepresentative (k 0)≤cappedRepresentative (k 1) ∧
  cappedRepresentative (k 1)≤cappedRepresentative (k 2)/16}
def representativeCentralCost {T:ℝ} (s:Solution) (_F:PhaseFlowOn s.E s.B T) (zX:ℝ → Phase) (w:ℝ) (k:Fin 4→ℕ) (a b:ℝ):ℝ≥0∞ :=
 let X:=fun t=>(prefixCurve T zX t).1
 let V:=fun t=>(prefixCurve T zX t).2
 let B:=representativeClosedBin T w k
 ∫⁻z:ConeCoordinate,physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B (Icc a b)
def representativeSpatialCost {T:ℝ} (s:Solution) (F:PhaseFlowOn s.E s.B T)
    (zX : ReceiverCurve T) (w:ℝ) (k:Fin 4→ℕ) (a b:ℝ):ℝ≥0∞ :=
  ENNReal.ofReal (cappedRepresentative (k 2)/cappedRepresentative (k 1))*
    representativeCentralCost s F zX w k a b
def centralIndexSector (P:ℝ):Set (Fin 4→ℕ) :=
 {k | sourceRepresentative (k 0)≤P ∧
  1/sourceRepresentative (k 0)≤cappedRepresentative (k 2) ∧
  cappedRepresentative (k 1)≤cappedRepresentative (k 2)/16}
lemma representativeSmallSector_subset_centralIndexSector (P:ℝ):representativeSmallSector P⊆centralIndexSector P:=by
 intro k hk
 refine ⟨hk.1,hk.2.1.trans (hk.2.2.trans ?_),hk.2.2⟩
 have hφ:=(cappedRepresentative_pos (k 2)).le
 linarith
def representativeReceiverCost (s:Solution) {T:ℝ} (F:PhaseFlowOn s.E s.B T)
    (zX : ReceiverCurve T) (w:ℝ) (k:Fin 4→ℕ) (a b:ℝ) (g:ℝ→ℝ≥0∞):ℝ≥0∞ :=
  let θ:=cappedRepresentative (k 1)
  let φ:=cappedRepresentative (k 2)
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let B:=representativeClosedBin T w k
  ENNReal.ofReal (θ/(w*φ^2)) *
    (∫⁻z:ConeCoordinate,g z.1*ENNReal.ofReal (z.1-z.2.1)*
      physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B (Icc a b))
def representativeTimeWeightCost (s:Solution) {T:ℝ} (F:PhaseFlowOn s.E s.B T)
    (zX : ReceiverCurve T) (w I:ℝ) (k:Fin 4→ℕ) (a b:ℝ):ℝ≥0∞ :=
  let θ:=cappedRepresentative (k 1)
  let φ:=cappedRepresentative (k 2)
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let B:=representativeClosedBin T w k
  ENNReal.ofReal (θ/(I*φ)) *
    (∫⁻z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1)*
      physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B (Icc a b))
lemma PhaseFlowOn.bulkRemainder_density {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (hw:0<w)
    (Q:Set (Fin 4→ℕ)) {J:Set ℝ} (hJT:J⊆Icc 0 T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈J,‖W t‖≤1)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16)
    {z:ConeCoordinate} (hz:z∈physicalBinBase (fun t=>(prefixCurve T zX t).2)
      (representativeClosedBin T w k) J):(∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
      (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q (remainderConeKernel s F.flow zX) W J (z,v)‖)≤
      ENNReal.ofReal 147*physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
        (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2+
      ENNReal.ofReal (15424*(cappedRepresentative (k 1)/(w*(cappedRepresentative (k 2))^2)))*
        (ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX z.1‖*ENNReal.ofReal (z.1-z.2.1)*
          physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
            (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2):=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have hr:0≤ z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2
  let c:=15424*(cappedRepresentative (k 1)/(w*(cappedRepresentative (k 2))^2))
  have hc:0≤ c:=by dsimp [c]; positivity
  have hcoeff:0≤147+c*‖prefixMomentumForce s F.flow T zX z.1‖*(z.1-z.2.1):=by positivity
  have hb:(∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
      (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q (remainderConeKernel s F.flow zX) W J (z,v)‖)≤
      ENNReal.ofReal (147+c*‖prefixMomentumForce s F.flow T zX z.1‖*(z.1-z.2.1))*
        physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
          (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2:=by
    unfold physicalBinDensity
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _)
    intro v hv
    rw [←ENNReal.ofReal_mul hcoeff]
    apply ENNReal.ofReal_le_ofReal
    have hcost {radius density theta phi speed:ℝ} {normal momentum receiver force:Vec}
        (hnormal : ‖normal‖=1) (hradius:0<radius) (hdensity:0≤ density)
        (htheta:0<theta) (hphi:0<phi) (hspeed:0<speed)
        (hsector:theta≤ phi/16)
        (hdeficit:1-dot normal (velocity momentum)∈Icc (theta^2/2) (8*theta^2))
        (hreceiver:1-dot normal (velocity receiver)∈Icc (phi^2/2) (8*phi^2))
        (hquantum:speed/8≤ q receiver) :
        ‖(density*(1-dot normal (velocity receiver))) •
          normalisedRemainder radius (velocity receiver) (velocity momentum) normal
            (fderiv ℝ velocity receiver force)‖≤
          147*density+15424*(theta/(speed*phi^2))*‖force‖*radius*density:=by
      have hsector' : theta≤ phi:=by linarith
      have hnormalBound {input:Vec} {angle:ℝ} (hangle:0≤ angle)
          (hbound:1-dot normal (velocity input)≤8*angle^2) :
          ‖velocity input-normal‖≤4*angle:=by
        apply norm_sub_le_of_deficit (norm_velocity_lt_one input).le hnormal.le (by positivity)
        rw [dot_comm]
        nlinarith
      have hmomentum:=hnormalBound htheta.le hdeficit.2
      have hreceiverNorm:=hnormalBound hphi.le hreceiver.2
      have hdifference:=small_deficit_difference hnormal htheta.le hphi.le hsector'
        (cone_denom_pos momentum normal hnormal).le hdeficit.2 hmomentum hreceiverNorm
      have hremainder:=signedRemainder_small_norm receiver force (velocity momentum) normal
        hradius hdensity hnormal htheta.le hphi hsector' hreceiver.1 hreceiver.2
        hmomentum hdifference
      have hforce : ‖force‖/q receiver≤8*‖force‖/speed:=by
        calc
          _≤‖force‖/(speed/8):=div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hquantum
          _=_:=by ring
      rw [normalisedRemainder_eq _ _ _ _ hradius.ne',
        smul_comm (density*(1-dot normal (velocity receiver))),
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg radius)]
      calc
        _≤ radius^2*(147*density/radius^2+1928*density*theta*(‖force‖/q receiver)/(radius*phi^2)) :=
          mul_le_mul_of_nonneg_left hremainder (sq_nonneg radius)
        _≤ radius^2*(147*density/radius^2+1928*density*theta*(8*‖force‖/speed)/(radius*phi^2)):=by
          gcongr
        _=_:=by field_simp; ring
    have htime:=hJT hz.1
    have hsourceTime:z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans htime.2⟩
    have hdensity:=hs.nonnegative _ hsourceTime
      ((prefixCurve T zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)
    by_cases hphase:(z,v)∈trianglePhaseDomain T
    · have hflow:prefixCurve T zX z.1=zX z.1:=by
        simp only [prefixCurve,prefixClamp_eq htime]
      have hforce:prefixMomentumForce s F.flow T zX z.1=
          (zX.force z.1):=by
        simp only [prefixMomentumForce,hflow,prefixClamp_eq htime]
      have hdeficit:1-dot z.2.2.1 (velocity (zX z.1).2)∈
          Icc ((cappedRepresentative (k 2))^2/2) (8*(cappedRepresentative (k 2))^2):=by
        simpa only [hflow,representativeClosedBin] using hz.2.2.2.2
      have hquantum:w/8≤ q (zX z.1).2:=by
        simpa only [hflow,representativeClosedBin] using hz.2.2.2.1.1
      dsimp only
      rw [hflow] at hv ⊢
      rw [hforce]
      apply (selectedConeTriangle_norm_le Q (remainderConeKernel s F.flow zX) W J (z,v)).trans
      rw [indicator_of_mem hz.1]
      apply ((W z.1).le_opNorm _).trans
      apply (mul_le_mul_of_nonneg_right (hW _ hz.1) (norm_nonneg _)).trans
      rw [one_mul,triangleConeKernel,indicator_of_mem hphase,smul_smul,mul_comm]
      have hbound:=hcost (force:=(zX.force z.1))
        (sphere_norm z.2.2) (sub_pos.mpr hphase.2.2)
        (by simpa only [hflow] using hdensity) hθ hφ hw hsmall hv.2.1 hdeficit hquantum
      simp only [triangleKernelState,remainderConeKernel,receiverAcceleration,lorentzField,lorentzPhase] at hbound ⊢
      convert hbound using 1
      all_goals (first | rfl | (dsimp [c]; ring))
    · simp only [selectedConeTriangle,triangleConeKernel,indicator_of_notMem hphase,map_zero,norm_zero]
      positivity
  apply hb.trans_eq
  rw [ENNReal.ofReal_add (by norm_num) (by positivity),add_mul,
    ENNReal.ofReal_mul (mul_nonneg hc (norm_nonneg _)),ENNReal.ofReal_mul hc]
  simp only [c,mul_assoc]
lemma PhaseFlowOn.bulkRemainder_bin_integral {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T) (hw:0<w)
    (Q:Set (Fin 4→ℕ)) {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈Icc a b,‖W t‖≤1)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16):(∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
        (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q
        (remainderConeKernel s F.flow zX) W (Icc a b) (z,v)‖
      ∂volume ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b))≤
      ENNReal.ofReal 147*representativeCentralCost s F zX w k a b+
      ENNReal.ofReal 15424*representativeReceiverCost s F zX w k a b
        (fun t=>ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX t‖):=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  have hX:Measurable (fun t=>(prefixCurve T zX t).1) :=
    ((zX.continuous_prefixCurve hT)).fst.measurable
  have hN:=physicalBinDensity_aemeasurable hs hT hX hV (representativeClosedBin T w k)
    measurableSet_Icc (Icc_subset_Icc ha hb)
  have hcost:=fun z hz=>F.bulkRemainder_density hs zX hw Q (Icc_subset_Icc ha hb) W hW k hsmall (z:=z) hz
  have hbnd:=setLIntegral_mono' (μ:=volume.prod (volume.prod sphereMeasure)) (measurableSet_physicalBinBase hV (representativeClosedBin T w k) measurableSet_Icc) hcost
  apply hbnd.trans_eq
  unfold physicalBinMeasure at hN
  rw [lintegral_add_left' (hN.const_mul _),lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold representativeCentralCost representativeReceiverCost
  dsimp only
  rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤15424),mul_assoc]
  rfl
lemma PhaseFlowOn.bulkRate_bin_integral {s:Solution} {T w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T) (hI:0<I)
    (Q:Set (Fin 4→ℕ)) {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈Icc a b,‖W t‖≤1)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16):(∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
        (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q
        (fun p=>I⁻¹ • normalisedRatePrimitive F.flow zX p) W (Icc a b) (z,v)‖
      ∂volume ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b))≤
      ENNReal.ofReal 52*representativeTimeWeightCost s F zX w I k a b:=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  rw [representativeTimeWeightCost,←mul_assoc,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤52)]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (measurableSet_physicalBinBase hV _ measurableSet_Icc)
  intro z hz
  unfold physicalBinDensity
  rw [←mul_assoc,←lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _)
  intro v hv
  have hr:0≤ z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2
  have hn:0≤52*(cappedRepresentative (k 1)/(I*cappedRepresentative (k 2))):=by positivity
  rw [←ENNReal.ofReal_mul hn,←ENNReal.ofReal_mul (mul_nonneg hn hr)]
  apply ENNReal.ofReal_le_ofReal
  have hcost {radius density theta phi duration:ℝ} {normal momentum receiver:Vec}
      (hnormal : ‖normal‖=1) (hradius:0<radius) (hdensity:0≤ density)
      (htheta:0<theta) (hphi:0<phi) (hphiOne:phi≤1) (hduration:0<duration)
      (hsector:theta≤ phi/16)
      (hdeficit:1-dot normal (velocity momentum)∈Icc (theta^2/2) (8*theta^2))
      (hreceiver:1-dot normal (velocity receiver)∈Icc (phi^2/2) (8*phi^2)) :
      ‖(density*(1-dot normal (velocity receiver))) •
        (duration⁻¹ • (((1-dot normal (velocity momentum))/(1-dot normal (velocity receiver))) •
          normalisedPrimitive radius (velocity receiver) (velocity momentum) normal))‖≤
        52*(theta/(duration*phi))*radius*density:=by
    have hsector' : theta≤ phi:=by linarith
    have hnormalBound {input:Vec} {angle:ℝ} (hangle:0≤ angle)
        (hbound:1-dot normal (velocity input)≤8*angle^2) :
        ‖velocity input-normal‖≤4*angle:=by
      apply norm_sub_le_of_deficit (norm_velocity_lt_one input).le hnormal.le (by positivity)
      rw [dot_comm]
      nlinarith
    have hmomentum:=hnormalBound htheta.le hdeficit.2
    have hreceiverNorm:=hnormalBound hphi.le hreceiver.2
    have hdifference:=small_deficit_difference hnormal htheta.le hphi.le hsector'
      (cone_denom_pos momentum normal hnormal).le hdeficit.2 hmomentum hreceiverNorm
    have hprimitive:=small_primitive_norm hnormal htheta.le hphi hphiOne hreceiver.1
      hmomentum hdifference
    have hdenom:=(cone_denom_pos momentum normal hnormal).ne'
    have hreceiverDenom:=(cone_denom_pos receiver normal hnormal).ne'
    have hscalar:(density*(1-dot normal (velocity receiver)))*duration⁻¹*
        ((1-dot normal (velocity momentum))/(1-dot normal (velocity receiver)))*
          (radius/(1-dot normal (velocity momentum)))=density*radius/duration:=by field_simp
    simp only [normalisedPrimitive,smul_smul]
    rw [show (density*(1-dot normal (velocity receiver)))*
      (duration⁻¹*((1-dot normal (velocity momentum))/(1-dot normal (velocity receiver))*
        (radius/(1-dot normal (velocity momentum)))))=density*radius/duration by
      convert hscalar using 1
      ring]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤ density*radius/duration)]
    calc
      _≤(density*radius/duration)*(52*theta/phi):=mul_le_mul_of_nonneg_left hprimitive (by positivity)
      _=_:=by ring
  have htime:=(Icc_subset_Icc ha hb) hz.1
  have hsourceTime:z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans htime.2⟩
  have hdensity:=hs.nonnegative _ hsourceTime
    ((prefixCurve T zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)
  by_cases hphase:(z,v)∈trianglePhaseDomain T
  · have hflow:prefixCurve T zX z.1=zX z.1:=by
      simp only [prefixCurve,prefixClamp_eq htime]
    have hdeficit:1-dot z.2.2.1 (velocity (zX z.1).2)∈
        Icc ((cappedRepresentative (k 2))^2/2) (8*(cappedRepresentative (k 2))^2):=by
      simpa only [hflow,representativeClosedBin] using hz.2.2.2.2
    dsimp only
    rw [hflow] at hv ⊢
    apply (selectedConeTriangle_norm_le Q
      (fun state=>I⁻¹ • normalisedRatePrimitive F.flow zX state) W (Icc a b) (z,v)).trans
    rw [indicator_of_mem hz.1]
    apply ((W z.1).le_opNorm _).trans
    apply (mul_le_mul_of_nonneg_right (hW _ hz.1) (norm_nonneg _)).trans
    rw [one_mul,triangleConeKernel,indicator_of_mem hphase,smul_smul,mul_comm]
    simpa only [triangleKernelState,normalisedRatePrimitive] using
      hcost (sphere_norm z.2.2) (sub_pos.mpr hphase.2.2)
        (by simpa only [hflow] using hdensity) hθ hφ (cappedRepresentative_le_one _)
        hI hsmall hv.2.1 hdeficit
  · simp only [selectedConeTriangle,triangleConeKernel,indicator_of_notMem hphase,map_zero,norm_zero]
    positivity
lemma deficit_sqrt_representative_bounds {d θ : ℝ} (hθ : 0<θ)
    (hd:d∈Icc (θ^2/2) (8*θ^2)) :
    θ/2≤ Real.sqrt (d/2) ∧ Real.sqrt (d/2)≤2*θ:=by
  have hd0:0≤ d:=by nlinarith [sq_nonneg θ,hd.1]
  constructor
  · apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    nlinarith [hd.1]
  · apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith [hd.2]⟩
lemma small_bin_deficit_order {d D θ φ : ℝ} (hθ : 0<θ) (hφ : 0<φ)
    (hsmall : θ≤φ/16) (hd:d∈Icc (θ^2/2) (8*θ^2))
    (hD:D∈Icc (φ^2/2) (8*φ^2)):d≤ D:=by
  have hh:=(sq_le_sq₀ hθ.le (by positivity:0≤φ/16)).mpr hsmall
  nlinarith [hd.2,hD.1]
lemma unprojected_geometry_bin_cost {C T r f θ φ : ℝ} {n v W:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hr:0<r) (hf:0≤ f) (hθ : 0<θ) (hφ : 0<φ)
    (hsmall : θ≤φ/16) (hd:1-dot n (velocity v)∈Icc (θ^2/2) (8*θ^2))
    (hD:1-dot n (velocity W)∈Icc (φ^2/2) (8*φ^2)) (Q:Set (Fin 4→ℕ)):r^2*‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffGeometryTangent r ((1-dot n (velocity v))/(1-dot n (velocity W)))
          (velocity W) (velocity v) n)) •
      signedPrimitive (velocity W) (velocity v) n‖ ≤
      650000*C*(φ/θ)*f:=by
  have hdsmall:=small_bin_deficit_order hθ hφ hsmall hd hD
  have ht:=(deficit_sqrt_representative_bounds hθ hd).1
  have hp:=(deficit_sqrt_representative_bounds hφ hD).2
  have hta:0<Real.sqrt ((1-dot n (velocity v))/2):=Real.sqrt_pos.mpr (by nlinarith [hd.1,sq_pos_of_pos hθ])
  have hb:=unprojected_geometry_cutoff_cost (T:=T) hC0 hC hn hr hf hdsmall Q
  dsimp only at hb
  calc
    _ ≤ r^2*(162500*C*f*Real.sqrt ((1-dot n (velocity W))/2)/
      (r^2*Real.sqrt ((1-dot n (velocity v))/2))):=mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ = 162500*C*f*(Real.sqrt ((1-dot n (velocity W))/2)/Real.sqrt ((1-dot n (velocity v))/2)):=by field_simp
    _ ≤ 162500*C*f*((2*φ)/(θ/2)):=mul_le_mul_of_nonneg_left
      (div_le_div₀ (by positivity) hp (by positivity) ht) (by positivity)
    _ = _:=by field_simp; ring
lemma unprojected_source_bin_cost {C T r f p θ φ : ℝ} {n v W E B:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hr:0<r) (hf:0≤ f) (hp:0<p) (hθ : 0<θ) (hφ : 0<φ)
    (hpv:p/128≤ q v)
    (hsmall : θ≤φ/16) (hd:1-dot n (velocity v)∈Icc (θ^2/2) (8*θ^2))
    (hD:1-dot n (velocity W)∈Icc (φ^2/2) (8*φ^2)) (Q:Set (Fin 4→ℕ)):r^2*‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffSourceTangent (E+cross (velocity v) B))) •
      signedPrimitive (velocity W) (velocity v) n‖ ≤
      99840000*C*r*(φ/(p*θ^2)*goodField E B n+φ/p*‖B‖)*f:=by
  have hGood:0≤ goodField E B n:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hsmall':=small_bin_deficit_order hθ hφ hsmall hd hD
  have ht:=(deficit_sqrt_representative_bounds hθ hd).1
  have hφ':=(deficit_sqrt_representative_bounds hφ hD).2
  have hθa:0<Real.sqrt ((1-dot n (velocity v))/2) :=
    Real.sqrt_pos.mpr (by nlinarith [hd.1,sq_pos_of_pos hθ])
  have hratio:Real.sqrt ((1-dot n (velocity W))/2)/q v≤256*φ/p:=by
    calc
      _ ≤ (2*φ)/(p/128):=div_le_div₀ (by positivity) hφ' (by positivity) hpv
    _ = _:=by field_simp; norm_num
  have hden : θ^2/4 ≤ (Real.sqrt ((1-dot n (velocity v))/2))^2:=by
    nlinarith [(sq_le_sq₀ (by positivity:0≤θ/2) hθa.le).mpr ht]
  have hg:goodField E B n/(Real.sqrt ((1-dot n (velocity v))/2))^2 ≤
      4*(goodField E B n/θ^2):=by
    calc
      _ ≤ goodField E B n/(θ^2/4):=div_le_div_of_nonneg_left hGood (by positivity) hden
    _ = _:=by field_simp
  have hsum:goodField E B n/(Real.sqrt ((1-dot n (velocity v))/2))^2+‖B‖ ≤
      4*(goodField E B n/θ^2+‖B‖):=by nlinarith [norm_nonneg B]
  have hb:=unprojected_source_cutoff_cost (T:=T) (E:=E) (B:=B) hC0 hC hn hr hf hsmall' Q
  dsimp only at hb
  calc
    _ ≤ r^2*(97500*C*(f/r)*
      (Real.sqrt ((1-dot n (velocity W))/2)/q v)*
        (goodField E B n/(Real.sqrt ((1-dot n (velocity v))/2))^2+‖B‖)) :=
      mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ r^2*(97500*C*(f/r)*(256*φ/p)*(4*(goodField E B n/θ^2+‖B‖))):=by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hratio (by positivity)) hsum (by positivity) (by positivity)
    _ = _:=by field_simp; ring
lemma trianglePartial_eq_polar {s:Solution} {α : Phase→ℝ→Phase} {zX : ℝ → Phase} {T:ℝ}
    (Q:Set (Fin 4→ℕ)) (H:ConeKernelState→CutoffState)
    {p:TrianglePhase} (hp:p∈trianglePhaseDomain T):triangleConeKernel s α zX T (normalisedPartialCutoff α zX T Q H) p=
      (p.1.1-p.1.2.1)^2 •
        ((s.f ((triangleKernelState α zX p).1.2,(triangleKernelState α zX p).2.2)*
          (1-dot p.1.2.2.1 (velocity (zX p.1.1).2))/
          ((p.1.1-p.1.2.1)*(1-dot p.1.2.2.1 (velocity p.2)))*
          fderiv ℝ (stateCutoff T Q) (coneCutoffState α zX (triangleKernelState α zX p))
            (H (triangleKernelState α zX p))) •
          signedPrimitive (velocity (zX p.1.1).2) (velocity p.2) p.1.2.2.1):=by
  have he:=normalised_partial_kernel_eq (sub_pos.mpr hp.2.2).ne'
    (cone_denom_pos p.2 p.1.2.2.1 (sphere_norm p.1.2.2)).ne'
    (ContinuousLinearMap.id ℝ Vec)
    (f:=s.f ((triangleKernelState α zX p).1.2,(triangleKernelState α zX p).2.2))
    (D:=1-dot p.1.2.2.1 (velocity (zX p.1.1).2))
    (l:=fderiv ℝ (stateCutoff T Q) (coneCutoffState α zX (triangleKernelState α zX p))
      (H (triangleKernelState α zX p))) (a:=velocity (zX p.1.1).2)
  simpa only [triangleConeKernel,indicator_of_mem hp,normalisedPartialCutoff,
    triangleKernelState,ContinuousLinearMap.id_apply] using he
lemma partialCutoffTriangle_norm_le_polar {s:Solution} {α : Phase→ℝ→Phase} {zX : ℝ → Phase} {T:ℝ}
    (Q:Set (Fin 4→ℕ)) (H:ConeKernelState→CutoffState)
    (W:ℝ→Vec→L[ℝ]Vec) {J:Set ℝ} {p:TrianglePhase}
    (ht:p.1.1∈J) (hp:p∈trianglePhaseDomain T) (hW : ‖W p.1.1‖≤1) :
    ‖partialCutoffTriangle s α zX T Q H W J p‖≤
      (p.1.1-p.1.2.1)^2 *
        ‖((s.f ((triangleKernelState α zX p).1.2,(triangleKernelState α zX p).2.2)*
          (1-dot p.1.2.2.1 (velocity (zX p.1.1).2))/
          ((p.1.1-p.1.2.1)*(1-dot p.1.2.2.1 (velocity p.2)))*
          fderiv ℝ (stateCutoff T Q) (coneCutoffState α zX (triangleKernelState α zX p))
            (H (triangleKernelState α zX p))) •
          signedPrimitive (velocity (zX p.1.1).2) (velocity p.2) p.1.2.2.1)‖:=by
  rw [partialCutoffTriangle_of_mem ht]
  calc
    _≤‖triangleConeKernel s α zX T (normalisedPartialCutoff α zX T Q H) p‖ :=
      ((W p.1.1).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right hW (norm_nonneg _))
    _=_:=by rw [trianglePartial_eq_polar Q H hp,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
def representativeMagneticCost (s : Solution) {T : ℝ} (_F : PhaseFlowOn s.E s.B T)
    (zX : ReceiverCurve T) (w : ℝ) (k : Fin 4→ℕ) (a b : ℝ) : ℝ≥0∞ :=
  let p := sourceRepresentative (k 0)
  let φ := cappedRepresentative (k 2)
  let X := fun t=>(prefixCurve T zX t).1
  let V := fun t=>(prefixCurve T zX t).2
  let B := representativeClosedBin T w k
  ENNReal.ofReal (φ/p) *
    (∫⁻z : ConeCoordinate, ENNReal.ofReal (z.1-z.2.1)*
      ENNReal.ofReal (prefixConeMagnetic s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2
        ∂physicalBinMeasure V B (Icc a b))
lemma PhaseFlowOn.bulkSource_pointwise {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {J:Set ℝ} (hJT:J⊆Icc 0 T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈J,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16)
    {z:ConeCoordinate} (hz:z∈physicalBinBase (fun t=>(prefixCurve T zX t).2)
      (representativeClosedBin T w k) J) {v:Vec}
    (hv:v∈coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
      (velocity (prefixCurve T zX z.1).2)) :
    ‖partialCutoffTriangle s F.flow zX T Q (coneSourceCutoffTangent s F.flow zX) W J (z,v)‖≤
      (99840000*C)*(z.1-z.2.1)*
        (cappedRepresentative (k 2)/(sourceRepresentative (k 0)*(cappedRepresentative (k 1))^2)*
          prefixConeGood s T (fun t=>(prefixCurve T zX t).1) z+
         cappedRepresentative (k 2)/sourceRepresentative (k 0)*
          prefixConeMagnetic s T (fun t=>(prefixCurve T zX t).1) z)*
          s.f (z.2.1,((prefixCurve T zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)):=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have hp0:0<sourceRepresentative (k 0):=by unfold sourceRepresentative; positivity
  have ht:=hJT hz.1
  have hσ : z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans ht.2⟩
  have hf:=hs.nonnegative _ hσ ((prefixCurve T zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)
  by_cases hp:(z,v)∈trianglePhaseDomain T
  · have heq:prefixCurve T zX z.1=zX z.1:=by
      simp only [prefixCurve,prefixClamp_eq ht]
    have hD:1-dot z.2.2.1 (velocity (zX z.1).2)∈
        Icc ((cappedRepresentative (k 2))^2/2) (8*(cappedRepresentative (k 2))^2):=by
      simpa only [heq,representativeClosedBin] using hz.2.2.2.2
    rw [heq] at hv ⊢
    apply (partialCutoffTriangle_norm_le_polar Q (coneSourceCutoffTangent s F.flow zX)
      W hz.1 hp (hW _ hz.1)).trans
    simpa only [coneCutoffState,triangleKernelState,coneSourceCutoffTangent,coneCutoffRate,
      cutoffSourceTangent,prefixConeGood,prefixConeMagnetic,prefixField,coneFoot,
      prefixClamp_eq hσ,heq,lorentzField,lorentzPhase] using unprojected_source_bin_cost (T:=T)
        (E:=s.E (z.2.1,(zX z.1).1-(z.1-z.2.1) • z.2.2.1))
        (B:=s.B (z.2.1,(zX z.1).1-(z.1-z.2.1) • z.2.2.1)) hC0 hC (sphere_norm z.2.2)
        (sub_pos.mpr hp.2.2) (by simpa only [heq] using hf) hp0 hθ hφ hv.1.1 hsmall hv.2.1 hD Q
  · rw [partialCutoffTriangle_of_mem (p:=(z,v)) hz.1]
    simp only [triangleConeKernel,indicator_of_notMem hp,map_zero,norm_zero]
    have hr:0≤ z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2
    have hg:0≤ prefixConeGood s T (fun t=>(prefixCurve T zX t).1) z :=
      add_nonneg (norm_nonneg _) (abs_nonneg _)
    have hb:0≤ prefixConeMagnetic s T (fun t=>(prefixCurve T zX t).1) z:=norm_nonneg _
    positivity
def representativeSpatialTransition [SelCarrier] (P M A w I:ℝ) (k:Fin 4→ℕ):Prop :=
  ¬ representativeSelected P M A w I k ∧
    ∃j:Fin 4→ℕ,representativeSelected P M A w I j ∧
      ∀i,j i≤ k i+2 ∧ k i≤ j i+2
def bulkSelection [SelCarrier] (P M A w I:ℝ):Set (Fin 4→ℕ) :=
  {k | cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/1024 ∧
    representativeSelected P M A w I k}
lemma physicalCutoff_positive_source_floor {T r:ℝ} {v W n:Vec} {k:Fin 4→ℕ} (hn:‖n‖=1) (hk:0<dyadicMultiFactor k (physicalCutoffCoordinates T r n v W)):1/sourceRepresentative (k 0)≤cappedRepresentative (k 1):=by
 have hb:=dyadicMultiFactor_positive_bands hk
 have hq:=(dyadicBand_source_range (hb 0)).2
 have hθ:=(dyadicBand_capped_range (hb 1)).2
 have hl:=source_angle_coordinate_lower v n hn
 change Real.sqrt ((1-dot n (velocity v))/2)≤2*cappedRepresentative (k 1) at hθ
 have hp:0<sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
 have hθ0:=cappedRepresentative_pos (k 1)
 have hm:=mul_le_mul hq hθ (Real.sqrt_nonneg _) (by positivity:0≤ sourceRepresentative (k 0)/32)
 apply (div_le_iff₀ hp).mpr
 nlinarith
lemma bulkSelection_neighbor_aperture [SelCarrier] {P M A w I:ℝ} {j k:Fin 4→ℕ}
    (hj:j∈bulkSelection P M A w I)
    (hjk:∀i,j i≤ k i+2 ∧ k i≤ j i+2):cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/64:=by
  have hθ:=cappedRepresentative_le_four (hjk 1).1
  have hφ:=cappedRepresentative_le_four (hjk 2).2
  have hsmall:=hj.1
  linarith
lemma bulkSelection_derivative_physical_cover [SelCarrier] {T P M A w I t σ : ℝ} {V:ℝ→Vec}
    {J:Set ℝ} (ht:t∈J) (htT:t≤ T) (hσ : σ∈Ico 0 t)
    (hband:q (V t)∈Icc (w/8) (8*w)) {n:Sphere} {v:Vec}
    (hP:1024*q v≤ P) (H:CutoffState)
    (hd:fderiv ℝ (stateCutoff T (bulkSelection P M A w I)) (t-σ,n.1,v,V t) H≠0):∃k∈centralIndexSector P,
      (cappedRepresentative (k 2)/16384≤ cappedRepresentative (k 1) ∨
        representativeSpatialTransition P M A w I k) ∧
      ((t,σ,n),v)∈physicalBinPhaseSet V (representativeClosedBin T w k) J:=by
  have hr:0<t-σ:=sub_pos.mpr hσ.2
  have hrT:t-σ≤ max 1 T:=by linarith [hσ.1,le_max_right (1:ℝ) T]
  obtain ⟨j,hj,k,hk,hjp,hkp,_⟩:=stateCutoff_partial_boundary
    (z:=(t-σ,n.1,v,V t)) (bulkSelection P M A w I) hr hrT (sphere_norm n) H hd
  have hc:=dyadicMultiFactor_positive_index_comparison hjp hkp
  have hnear:∀i,j i≤ k i+2 ∧ k i≤ j i+2:=fun i=>(hc i).symm
  have hangle:=bulkSelection_neighbor_aperture hj hnear
  have hfloor:=physicalCutoff_positive_source_floor (sphere_norm n) hkp
  have hsource:=(sourceRepresentative_mem_range (dyadicMultiFactor_positive_bands hkp 0) hP).2
  have hφ:=cappedRepresentative_pos (k 2)
  have hsector:k∈centralIndexSector P:=⟨hsource,by linarith,by linarith⟩
  refine ⟨k,hsector,?_,physicalCutoff_positive_closedBin ht ⟨hσ.1,hσ.2.le⟩ hband hkp⟩
  by_cases hs:cappedRepresentative (k 2)/16384≤ cappedRepresentative (k 1)
  · exact Or.inl hs
  · right
    refine ⟨?_,j,hj.2,hnear⟩
    intro hsel
    apply hk
    exact ⟨by linarith [lt_of_not_ge hs],hsel⟩
lemma bulkSelection_positive_smallSector [SelCarrier] {T P M A w I r:ℝ} {v W n:Vec} {k:Fin 4→ℕ}
    (hn : ‖n‖=1) (hP:1024*q v≤ P) (hsel:k∈bulkSelection P M A w I)
    (hk:0<dyadicMultiFactor k (physicalCutoffCoordinates T r n v W)):k∈representativeSmallSector P:=by
  refine ⟨(sourceRepresentative_mem_range (dyadicMultiFactor_positive_bands hk 0) hP).2,
    physicalCutoff_positive_source_floor hn hk,?_⟩
  have hθ:=hsel.1
  have hφ:=cappedRepresentative_pos (k 2)
  linarith
lemma partialCutoffTriangle_nonzero_data {s:Solution} {α : Phase→ℝ→Phase}
    {zX : ℝ → Phase} {T:ℝ} {Q:Set (Fin 4→ℕ)}
    {H:ConeKernelState→CutoffState} {W:ℝ→Vec→L[ℝ]Vec} {J:Set ℝ}
    {p:TrianglePhase} (hp:partialCutoffTriangle s α zX T Q H W J p≠0):p.1.1∈J ∧ p∈trianglePhaseDomain T ∧
      s.f ((triangleKernelState α zX p).1.2,(triangleKernelState α zX p).2.2)≠0 ∧
      fderiv ℝ (stateCutoff T Q) (coneCutoffState α zX (triangleKernelState α zX p))
        (H (triangleKernelState α zX p))≠0:=by
  have ht:p.1.1∈J:=by
    by_contra hc
    exact hp (partialCutoffTriangle_of_notMem hc)
  have hc:p∈trianglePhaseDomain T:=by
    by_contra hh
    apply hp
    simp only [partialCutoffTriangle_of_mem ht,triangleConeKernel,indicator_of_notMem hh,map_zero]
  have hf:s.f ((triangleKernelState α zX p).1.2,(triangleKernelState α zX p).2.2)≠0:=by
    intro hh
    apply hp
    simp only [partialCutoffTriangle_of_mem ht,triangleConeKernel,indicator_of_mem hc,hh,
      zero_smul,smul_zero,map_zero]
  have hd:fderiv ℝ (stateCutoff T Q) (coneCutoffState α zX (triangleKernelState α zX p))
      (H (triangleKernelState α zX p))≠0:=by
    intro hh
    apply hp
    simp only [partialCutoffTriangle_of_mem ht,triangleConeKernel,indicator_of_mem hc,
      normalisedPartialCutoff,hh,zero_smul,smul_zero,map_zero]
  exact ⟨ht,hc,hf,hd⟩
lemma PhaseFlowOn.partialCutoffTriangle_physical_nonzero {s:Solution} {T P w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) (H:ConeKernelState→CutoffState) (W:ℝ→Vec→L[ℝ]Vec)
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {p:TrianglePhase} (hp:partialCutoffTriangle s F.flow zX T Q H W J p≠0):p.1.1∈J ∧ p.1.1≤ T ∧ p.1.2.1∈Ico 0 p.1.1 ∧
      q (prefixCurve T zX p.1.1).2∈Icc (w/8) (8*w) ∧ 1024*q p.2≤ P ∧
      fderiv ℝ (stateCutoff T Q)
        (p.1.1-p.1.2.1,p.1.2.2.1,p.2,(prefixCurve T zX p.1.1).2)
        (H (triangleKernelState F.flow zX p))≠0:=by
  obtain ⟨ht,hc,hf,hd⟩:=partialCutoffTriangle_nonzero_data hp
  have he:(prefixCurve T zX p.1.1).2=(zX p.1.1).2:=by
    simp only [prefixCurve,prefixClamp_eq (hJT ht)]
  refine ⟨ht,(hJT ht).2,⟨hc.2.1.le,hc.2.2⟩,?_,?_,?_⟩
  · rw [he]; exact hband _ ht
  · exact hP p.1.2.1 ⟨hc.2.1.le,hc.2.2.le.trans hc.1.2.le⟩
      ((triangleKernelState F.flow zX p).2.2) hf
  · rw [he]; exact hd
lemma PhaseFlowOn.bulkCutoffTriangle_support [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T)
    (H:ConeKernelState→CutoffState) (W:ℝ→Vec→L[ℝ]Vec)
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {p:TrianglePhase} (hp:partialCutoffTriangle s F.flow zX T (bulkSelection P M A w I) H W J p≠0):∃k∈centralIndexSector P,
      (cappedRepresentative (k 2)/16384≤ cappedRepresentative (k 1) ∨
        representativeSpatialTransition P M A w I k) ∧
      p∈physicalBinPhaseSet (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) J:=by
  obtain ⟨ht,htT,hσ,hb,hv,hd⟩:=F.partialCutoffTriangle_physical_nonzero zX
    (bulkSelection P M A w I) H W hJT hband hP hp
  exact bulkSelection_derivative_physical_cover (P:=P) (M:=M) (A:=A) (w:=w) (I:=I)
    (V:=fun t=>(prefixCurve T zX t).2) (n:=p.1.2.2) ht htT hσ hb hv _ hd
lemma bulkSelection_derivative_small_cover [SelCarrier] {T P M A w I t σ : ℝ} {V:ℝ→Vec}
    {J:Set ℝ} (ht:t∈J) (htT:t≤ T) (hσ : σ∈Ico 0 t)
    (hband:q (V t)∈Icc (w/8) (8*w)) {n:Sphere} {v:Vec}
    (hP:1024*q v≤ P) (H:CutoffState)
    (hd:fderiv ℝ (stateCutoff T (bulkSelection P M A w I)) (t-σ,n.1,v,V t) H≠0):∃k∈representativeSmallSector P,
      (cappedRepresentative (k 2)/16384≤ cappedRepresentative (k 1) ∨
        representativeSpatialTransition P M A w I k) ∧
      ((t,σ,n),v)∈physicalBinPhaseSet V (representativeClosedBin T w k) J:=by
  have hr:0<t-σ:=sub_pos.mpr hσ.2
  have hrT:t-σ≤ max 1 T:=by linarith [hσ.1,le_max_right (1:ℝ) T]
  obtain ⟨j,hj,k,hk,hjp,hkp,_⟩:=stateCutoff_partial_boundary
    (z:=(t-σ,n.1,v,V t)) (bulkSelection P M A w I) hr hrT (sphere_norm n) H hd
  have hc:=dyadicMultiFactor_positive_index_comparison hjp hkp
  have hnear:∀i,j i≤ k i+2 ∧ k i≤ j i+2:=fun i=>(hc i).symm
  have hangle:=bulkSelection_neighbor_aperture hj hnear
  have hfloor:=physicalCutoff_positive_source_floor (sphere_norm n) hkp
  have hsource:=(sourceRepresentative_mem_range (dyadicMultiFactor_positive_bands hkp 0) hP).2
  have hφ:=cappedRepresentative_pos (k 2)
  have hsector:k∈representativeSmallSector P:=⟨hsource,hfloor,by linarith⟩
  refine ⟨k,hsector,?_,physicalCutoff_positive_closedBin ht ⟨hσ.1,hσ.2.le⟩ hband hkp⟩
  by_cases hs:cappedRepresentative (k 2)/16384≤ cappedRepresentative (k 1)
  · exact Or.inl hs
  · right
    refine ⟨?_,j,hj.2,hnear⟩
    intro hsel
    apply hk
    exact ⟨by linarith [lt_of_not_ge hs],hsel⟩
lemma PhaseFlowOn.bulkCutoffTriangle_small_support [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T)
    (H:ConeKernelState→CutoffState) (W:ℝ→Vec→L[ℝ]Vec)
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {p:TrianglePhase} (hp:partialCutoffTriangle s F.flow zX T (bulkSelection P M A w I) H W J p≠0):∃k∈representativeSmallSector P,
      (cappedRepresentative (k 2)/16384≤ cappedRepresentative (k 1) ∨
        representativeSpatialTransition P M A w I k) ∧
      p∈physicalBinPhaseSet (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) J:=by
  obtain ⟨ht,htT,hσ,hb,hv,hd⟩:=F.partialCutoffTriangle_physical_nonzero zX
    (bulkSelection P M A w I) H W hJT hband hP hp
  exact bulkSelection_derivative_small_cover (P:=P) (M:=M) (A:=A) (w:=w) (I:=I)
    (V:=fun t=>(prefixCurve T zX t).2) (n:=p.1.2.2) ht htT hσ hb hv _ hd
def bulkSourceBoundary [SelCarrier] (P M A w I:ℝ):Set (Fin 4→ℕ) :=
  {k | k∈representativeSmallSector P ∧
    (cappedRepresentative (k 2)/16384≤ cappedRepresentative (k 1) ∨
      representativeSpatialTransition P M A w I k)}
lemma PhaseFlowOn.bulkSource_density {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {J:Set ℝ} (hJT:J⊆Icc 0 T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈J,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16)
    {z:ConeCoordinate} (hz:z∈physicalBinBase (fun t=>(prefixCurve T zX t).2)
      (representativeClosedBin T w k) J):(∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
        (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q
        (coneSourceCutoffTangent s F.flow zX) W J (z,v)‖)≤
      ENNReal.ofReal ((99840000*C)*(cappedRepresentative (k 2)/(sourceRepresentative (k 0)*(cappedRepresentative (k 1))^2)))*
        (ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (prefixConeGood s T (fun t=>(prefixCurve T zX t).1) z)*
          physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
            (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2)+
      ENNReal.ofReal ((99840000*C)*(cappedRepresentative (k 2)/sourceRepresentative (k 0)))*
        (ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (prefixConeMagnetic s T (fun t=>(prefixCurve T zX t).1) z)*
          physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
            (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2):=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have hp:0<sourceRepresentative (k 0):=by unfold sourceRepresentative; positivity
  have hr:0≤ z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2
  let u:=cappedRepresentative (k 2)/(sourceRepresentative (k 0)*(cappedRepresentative (k 1))^2)
  let v:=cappedRepresentative (k 2)/sourceRepresentative (k 0)
  let g:=prefixConeGood s T (fun t=>(prefixCurve T zX t).1) z
  let m:=prefixConeMagnetic s T (fun t=>(prefixCurve T zX t).1) z
  have hu:0≤ u:=by dsimp [u]; positivity
  have hv:0≤ v:=by dsimp [v]; positivity
  have hg:0≤ g:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hm:0 ≤ m:=norm_nonneg _
  have hc:0≤99840000*C:=by positivity
  have hcoeff:0≤(99840000*C)*(z.1-z.2.1)*(u*g+v*m):=by positivity
  have hb:(∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
        (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q (coneSourceCutoffTangent s F.flow zX) W J (z,v)‖)≤
      ENNReal.ofReal ((99840000*C)*(z.1-z.2.1)*(u*g+v*m))*
        physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
          (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2:=by
    unfold physicalBinDensity
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _)
    intro vv hvv
    rw [←ENNReal.ofReal_mul hcoeff]
    exact ENNReal.ofReal_le_ofReal (F.bulkSource_pointwise hs zX Q hJT W hW hC0 hC k hsmall hz hvv)
  apply hb.trans_eq
  change ENNReal.ofReal ((99840000*C)*(z.1-z.2.1)*(u*g+v*m))*_ =
    ENNReal.ofReal ((99840000*C)*u)*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal g*_)+
    ENNReal.ofReal ((99840000*C)*v)*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal m*_)
  rw [ENNReal.ofReal_mul (mul_nonneg hc hr),ENNReal.ofReal_add (mul_nonneg hu hg) (mul_nonneg hv hm),
    ENNReal.ofReal_mul hu,ENNReal.ofReal_mul hv,ENNReal.ofReal_mul hc,
    ENNReal.ofReal_mul hc,ENNReal.ofReal_mul hc]
  ring
lemma PhaseFlowOn.bulkSource_bin_integral {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈Icc a b,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16):(∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
        (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q
        (coneSourceCutoffTangent s F.flow zX) W (Icc a b) (z,v)‖
      ∂volume ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b))≤
      ENNReal.ofReal (99840000*C)*(representativeGoodCost s F zX w k a b+
        representativeMagneticCost s F zX w k a b):=by
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  have hX:Measurable (fun t=>(prefixCurve T zX t).1) :=
    ((zX.continuous_prefixCurve hT)).fst.measurable
  have hN:=physicalBinDensity_aemeasurable hs hT hX hV (representativeClosedBin T w k)
    measurableSet_Icc (Icc_subset_Icc ha hb)
  have hG:=hs.measurable_prefixConeGood hT hX
  have hr:Measurable (fun z:ConeCoordinate=>ENNReal.ofReal (z.1-z.2.1)) :=
    (measurable_fst.sub measurable_snd.fst).ennreal_ofReal
  have hcost:=fun z hz=>F.bulkSource_density (w:=w) hs zX Q (Icc_subset_Icc ha hb) W hW hC0 hC k hsmall (z:=z) hz
  have hbnd:=setLIntegral_mono' (μ:=volume.prod (volume.prod sphereMeasure))
    (measurableSet_physicalBinBase hV (representativeClosedBin T w k) measurableSet_Icc) hcost
  apply hbnd.trans_eq
  unfold physicalBinMeasure at hN
  have hGN:AEMeasurable (fun z:ConeCoordinate=>
      ENNReal.ofReal ((99840000*C)*(cappedRepresentative (k 2)/(sourceRepresentative (k 0)*(cappedRepresentative (k 1))^2)))*
        (ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (prefixConeGood s T (fun t=>(prefixCurve T zX t).1) z)*
          physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
            (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2))
      ((volume.prod (volume.prod sphereMeasure)).restrict
        (physicalBinBase (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b))):=by
    exact (((hr.mul hG.ennreal_ofReal).aemeasurable.mul hN).const_mul _)
  rw [lintegral_add_left' hGN,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold representativeGoodCost representativeMagneticCost
  dsimp only
  rw [ENNReal.ofReal_mul (by positivity:0≤99840000*C),ENNReal.ofReal_mul (by positivity:0≤99840000*C),mul_add]
  simp only [mul_assoc,physicalBinMeasure]
lemma PhaseFlowOn.bulkRemainder_selected_sum [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T) (hw:0<w)
    {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (hband:∀t∈Icc a b,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) (hW1:∀t∈Icc a b,‖W t‖≤1):(∫⁻p,ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T (bulkSelection P M A w I)
      (remainderConeKernel s F.flow zX) W (Icc a b) p‖ ∂trianglePhaseMeasure)≤
      ENNReal.ofReal 147*(∑'k:Fin 4→ℕ,(centralIndexSector P).indicator
        (fun k=>representativeCentralCost s F zX w k a b) k)+
      ENNReal.ofReal 15424*(∑'k:Fin 4→ℕ,({k | k∈representativeSmallSector P ∧ representativeSelected P M A w I k}).indicator
        (fun k=>representativeReceiverCost s F zX w k a b (fun t=>ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX t‖)) k):=by
  let Q:={k | k∈representativeSmallSector P ∧ representativeSelected P M A w I k}
  have hV:Measurable (fun time=>(prefixCurve T zX time).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  have hcover:∀point,ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T
      (bulkSelection P M A w I) (remainderConeKernel s F.flow zX) W (Icc a b) point‖≠0→
      ∃index∈Q,point∈physicalBinPhaseSet (fun time=>(prefixCurve T zX time).2)
        (representativeClosedBin T w index) (Icc a b):=by
    intro point hnonzero
    have htriangle:selectedConeTriangle s F.flow zX T (bulkSelection P M A w I)
        (remainderConeKernel s F.flow zX) W (Icc a b) point≠0:=by
      intro hzero
      exact hnonzero (by rw [hzero,norm_zero,ENNReal.ofReal_zero])
    have htime:point.1.1∈Icc a b:=by
      by_contra houtside
      exact htriangle (by simp only [selectedConeTriangle,indicator_of_notMem houtside,zero_apply])
    have hdomain:point∈trianglePhaseDomain T:=by
      by_contra houtside
      exact htriangle (by simp only [selectedConeTriangle,triangleConeKernel,indicator_of_notMem houtside,map_zero])
    have hdensity:s.f ((triangleKernelState F.flow zX point).1.2,
        (triangleKernelState F.flow zX point).2.2)≠0:=by
      intro hzero
      apply htriangle
      simp only [selectedConeTriangle,triangleConeKernel,indicator_of_mem hdomain,hzero,
        zero_smul,smul_zero,map_zero]
    have hcutoff:stateCutoff T (bulkSelection P M A w I)
        (coneCutoffState F.flow zX (triangleKernelState F.flow zX point))≠0:=by
      intro hzero
      apply htriangle
      simp only [selectedConeTriangle,triangleConeKernel,indicator_of_mem hdomain,selectedConeKernel,
        hzero,zero_smul,smul_zero,map_zero]
    have hprefix:(prefixCurve T zX point.1.1).2=(zX point.1.1).2:=by
      simp only [prefixCurve,prefixClamp_eq (Icc_subset_Icc ha hb htime)]
    change stateCutoff T (bulkSelection P M A w I)
      (point.1.1-point.1.2.1,point.1.2.2.1,point.2,(zX point.1.1).2)≠0 at hcutoff
    rw [←hprefix] at hcutoff
    obtain ⟨index,hindex,hpositive⟩:=selectedDyadicCutoff_active hcutoff
    have hmomentum:1024*q point.2≤ P:=hP point.1.2.1
      ⟨hdomain.2.1.le,hdomain.2.2.le.trans hdomain.1.2.le⟩
      ((triangleKernelState F.flow zX point).2.2) hdensity
    refine ⟨index,⟨bulkSelection_positive_smallSector (sphere_norm point.1.2.2)
      hmomentum hindex hpositive,hindex.2⟩,?_⟩
    exact physicalCutoff_positive_closedBin htime ⟨hdomain.2.1.le,hdomain.2.2.le⟩
      (by rw [hprefix]; exact hband _ htime) hpositive
  apply (physicalBinPhase_cover_lintegral hV measurableSet_Icc T w Q
    (F.selectedConeTriangle_measurable hs zX (bulkSelection P M A w I)
      ((F.normalised_remainder_continuousOn hs zX).mono inter_subset_left)
      hW measurableSet_Icc).norm.ennreal_ofReal hcover).trans
  rw [←ENNReal.tsum_mul_left,←ENNReal.tsum_mul_left,←ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk:k∈Q
  · rw [indicator_of_mem hk,indicator_of_mem hk,
      indicator_of_mem (representativeSmallSector_subset_centralIndexSector P hk.1)]
    exact F.bulkRemainder_bin_integral hs hT zX hw _ ha hb W hW1 k hk.1.2.2
  · rw [indicator_of_notMem hk]
    exact bot_le
lemma PhaseFlowOn.bulkRate_selected_sum [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T) (hI:0<I)
    {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (hband:∀t∈Icc a b,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) (hW1:∀t∈Icc a b,‖W t‖≤1):(∫⁻p,ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T (bulkSelection P M A w I)
      (fun p=>I⁻¹ • normalisedRatePrimitive F.flow zX p) W (Icc a b) p‖ ∂trianglePhaseMeasure)≤
      ENNReal.ofReal 52*(∑'k:Fin 4→ℕ,({k | k∈representativeSmallSector P ∧ representativeSelected P M A w I k}).indicator
        (fun k=>representativeTimeWeightCost s F zX w I k a b) k):=by
  let Q:={k | k∈representativeSmallSector P ∧ representativeSelected P M A w I k}
  have hK:ContinuousOn (fun p=>I⁻¹ • normalisedRatePrimitive F.flow zX p) (coneKernelInterior T) :=
    (continuousOn_const:ContinuousOn (fun _:ConeKernelState=>I⁻¹) (coneKernelInterior T)).smul
      ((F.normalisedRatePrimitive_continuousOn zX).mono inter_subset_left)
  have hV:Measurable (fun time=>(prefixCurve T zX time).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  have hcover:∀point,ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T
      (bulkSelection P M A w I) (fun state=>I⁻¹ • normalisedRatePrimitive F.flow zX state)
      W (Icc a b) point‖≠0→
      ∃index∈Q,point∈physicalBinPhaseSet (fun time=>(prefixCurve T zX time).2)
        (representativeClosedBin T w index) (Icc a b):=by
    intro point hnonzero
    have htriangle:selectedConeTriangle s F.flow zX T (bulkSelection P M A w I)
        (fun state=>I⁻¹ • normalisedRatePrimitive F.flow zX state) W (Icc a b) point≠0:=by
      intro hzero
      exact hnonzero (by rw [hzero,norm_zero,ENNReal.ofReal_zero])
    have htime:point.1.1∈Icc a b:=by
      by_contra houtside
      exact htriangle (by simp only [selectedConeTriangle,indicator_of_notMem houtside,zero_apply])
    have hdomain:point∈trianglePhaseDomain T:=by
      by_contra houtside
      exact htriangle (by simp only [selectedConeTriangle,triangleConeKernel,indicator_of_notMem houtside,map_zero])
    have hdensity:s.f ((triangleKernelState F.flow zX point).1.2,
        (triangleKernelState F.flow zX point).2.2)≠0:=by
      intro hzero
      apply htriangle
      simp only [selectedConeTriangle,triangleConeKernel,indicator_of_mem hdomain,hzero,
        zero_smul,smul_zero,map_zero]
    have hcutoff:stateCutoff T (bulkSelection P M A w I)
        (coneCutoffState F.flow zX (triangleKernelState F.flow zX point))≠0:=by
      intro hzero
      apply htriangle
      simp only [selectedConeTriangle,triangleConeKernel,indicator_of_mem hdomain,selectedConeKernel,
        hzero,zero_smul,smul_zero,map_zero]
    have hprefix:(prefixCurve T zX point.1.1).2=(zX point.1.1).2:=by
      simp only [prefixCurve,prefixClamp_eq (Icc_subset_Icc ha hb htime)]
    change stateCutoff T (bulkSelection P M A w I)
      (point.1.1-point.1.2.1,point.1.2.2.1,point.2,(zX point.1.1).2)≠0 at hcutoff
    rw [←hprefix] at hcutoff
    obtain ⟨index,hindex,hpositive⟩:=selectedDyadicCutoff_active hcutoff
    have hmomentum:1024*q point.2≤ P:=hP point.1.2.1
      ⟨hdomain.2.1.le,hdomain.2.2.le.trans hdomain.1.2.le⟩
      ((triangleKernelState F.flow zX point).2.2) hdensity
    refine ⟨index,⟨bulkSelection_positive_smallSector (sphere_norm point.1.2.2)
      hmomentum hindex hpositive,hindex.2⟩,?_⟩
    exact physicalCutoff_positive_closedBin htime ⟨hdomain.2.1.le,hdomain.2.2.le⟩
      (by rw [hprefix]; exact hband _ htime) hpositive
  apply (physicalBinPhase_cover_lintegral hV measurableSet_Icc T w Q
    (F.selectedConeTriangle_measurable hs zX (bulkSelection P M A w I)
      hK hW measurableSet_Icc).norm.ennreal_ofReal hcover).trans
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk:k∈Q
  · rw [indicator_of_mem hk,indicator_of_mem hk]
    exact F.bulkRate_bin_integral hs hT zX hI _ ha hb W hW1 k hk.1.2.2
  · rw [indicator_of_notMem hk,indicator_of_notMem hk,mul_zero]
lemma receiver_bin_ratio {d D θ φ w qW:ℝ} (hθ : 0<θ) (hφ : 0<φ) (hw:0<w)
    (hd:d∈Icc (θ^2/2) (8*θ^2)) (hD:D∈Icc (φ^2/2) (8*φ^2))
    (hq:w/8≤ qW):Real.sqrt (d/2)/(qW*(Real.sqrt (D/2))^2)≤64*(θ/(w*φ^2)):=by
  have hdt:=(deficit_sqrt_representative_bounds hθ hd).2
  have hDφ:=(deficit_sqrt_representative_bounds hφ hD).1
  have hlo:(w/8)*(φ/2)^2≤ qW*(Real.sqrt (D/2))^2 :=
    mul_le_mul hq ((sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mpr hDφ)
      (sq_nonneg _) ((by positivity:0≤ w/8).trans hq)
  calc
    _≤(2*θ)/((w/8)*(φ/2)^2):=div_le_div₀ (by positivity) hdt (by positivity) hlo
    _=_:=by field_simp; ring
lemma unprojected_receiver_bin_cost {C T r f θ φ w:ℝ} {n v W K:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hr:0<r) (hf:0≤ f) (hθ : 0<θ) (hφ : 0<φ) (hw:0<w)
    (hsmall : θ≤φ/16) (hd:1-dot n (velocity v)∈Icc (θ^2/2) (8*θ^2))
    (hD:1-dot n (velocity W)∈Icc (φ^2/2) (8*φ^2)) (hq:w/8≤ q W)
    (Q:Set (Fin 4→ℕ)):r^2*‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffReceiverTangent ((1-dot n (velocity v))/(1-dot n (velocity W))) K)) •
      signedPrimitive (velocity W) (velocity v) n‖≤
      (2080000*C)*(θ/(w*φ^2))*‖K‖*r*f:=by
  have hdsmall:=small_bin_deficit_order hθ hφ hsmall hd hD
  have hb:=unprojected_receiver_cutoff_cost (T:=T) (K:=K) hC0 hC hn hr hf hdsmall Q
  dsimp only at hb
  calc
    _≤ r^2*(32500*C*f*Real.sqrt ((1-dot n (velocity v))/2)*‖K‖/
      (r*q W*(Real.sqrt ((1-dot n (velocity W))/2))^2)):=mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _=(32500*C*r*f*‖K‖)*(Real.sqrt ((1-dot n (velocity v))/2)/
      (q W*(Real.sqrt ((1-dot n (velocity W))/2))^2)):=by field_simp
    _≤(32500*C*r*f*‖K‖)*(64*(θ/(w*φ^2))) :=
      mul_le_mul_of_nonneg_left (receiver_bin_ratio hθ hφ hw hd hD hq) (by positivity)
    _=_:=by ring
lemma PhaseFlowOn.bulkReceiver_pointwise {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T) (hw:0<w)
    (Q:Set (Fin 4→ℕ)) {J:Set ℝ} (hJT:J⊆Icc 0 T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈J,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16)
    {z:ConeCoordinate} (hz:z∈physicalBinBase (fun t=>(prefixCurve T zX t).2)
      (representativeClosedBin T w k) J) {v:Vec}
    (hv:v∈coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
      (velocity (prefixCurve T zX z.1).2)) :
    ‖partialCutoffTriangle s F.flow zX T Q (coneReceiverCutoffTangent s F.flow zX) W J (z,v)‖≤
      (2080000*C)*(cappedRepresentative (k 1)/(w*(cappedRepresentative (k 2))^2))*
        ‖prefixMomentumForce s F.flow T zX z.1‖*(z.1-z.2.1)*
          s.f (z.2.1,((prefixCurve T zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)):=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have ht:=hJT hz.1
  have hσ : z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans ht.2⟩
  have hf:=hs.nonnegative _ hσ ((prefixCurve T zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)
  by_cases hp:(z,v)∈trianglePhaseDomain T
  · have heq:prefixCurve T zX z.1=zX z.1:=by
      simp only [prefixCurve,prefixClamp_eq ht]
    have hK:prefixMomentumForce s F.flow T zX z.1=
        (zX.force z.1):=by
      simp only [prefixMomentumForce,heq,prefixClamp_eq ht]
    have hD:1-dot z.2.2.1 (velocity (zX z.1).2)∈
        Icc ((cappedRepresentative (k 2))^2/2) (8*(cappedRepresentative (k 2))^2):=by
      simpa only [heq,representativeClosedBin] using hz.2.2.2.2
    have hq:w/8≤ q (zX z.1).2:=by
      simpa only [heq,representativeClosedBin] using hz.2.2.2.1.1
    rw [heq] at hv ⊢
    rw [hK]
    apply (partialCutoffTriangle_norm_le_polar Q (coneReceiverCutoffTangent s F.flow zX)
      W hz.1 hp (hW _ hz.1)).trans
    simpa only [coneCutoffState,triangleKernelState,coneReceiverCutoffTangent,coneCutoffRate,
      cutoffReceiverTangent] using unprojected_receiver_bin_cost (T:=T) hC0 hC (sphere_norm z.2.2)
        (sub_pos.mpr hp.2.2) (by simpa only [heq] using hf) hθ hφ hw hsmall hv.2.1 hD hq Q
  · rw [partialCutoffTriangle_of_mem (p:=(z,v)) hz.1]
    simp only [triangleConeKernel,indicator_of_notMem hp,map_zero,norm_zero]
    have hr:0≤ z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2
    positivity
lemma PhaseFlowOn.bulkReceiver_bin_integral {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T) (hw:0<w)
    (Q:Set (Fin 4→ℕ)) {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈Icc a b,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16):(∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
        (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q
        (coneReceiverCutoffTangent s F.flow zX) W (Icc a b) (z,v)‖
      ∂volume ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b))≤
      ENNReal.ofReal (2080000*C)*representativeReceiverCost s F zX w k a b
        (fun t=>ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX t‖):=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  rw [representativeReceiverCost,←mul_assoc,←ENNReal.ofReal_mul (by positivity:0≤2080000*C)]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (measurableSet_physicalBinBase hV _ measurableSet_Icc)
  intro z hz
  unfold physicalBinDensity
  rw [←mul_assoc,←lintegral_const_mul' _ _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))]
  apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _)
  intro v hv
  have hr:0≤ z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2
  have hn:0≤(2080000*C)*(cappedRepresentative (k 1)/(w*(cappedRepresentative (k 2))^2)):=by positivity
  simp only [←mul_assoc]
  rw [←ENNReal.ofReal_mul hn,←ENNReal.ofReal_mul (mul_nonneg hn (norm_nonneg _)),
    ←ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hn (norm_nonneg _)) hr)]
  exact ENNReal.ofReal_le_ofReal (F.bulkReceiver_pointwise hs zX hw Q (Icc_subset_Icc ha hb) W hW hC0 hC k hsmall hz hv)
lemma PhaseFlowOn.bulkReceiver_selected_sum [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T) (hw:0<w)
    {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (hband:∀t∈Icc a b,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) (hW1:∀t∈Icc a b,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C):(∫⁻p,ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T (bulkSelection P M A w I)
      (coneReceiverCutoffTangent s F.flow zX) W (Icc a b) p‖ ∂trianglePhaseMeasure)≤
      ENNReal.ofReal (2080000*C)*(∑'k:Fin 4→ℕ,({k | k∈representativeSmallSector P ∧ representativeSelected P M A w I k}).indicator
        (fun k=>representativeReceiverCost s F zX w k a b (fun t=>ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX t‖)) k):=by
  let Q:=bulkSelection P M A w I
  let R:={k | k∈representativeSmallSector P ∧ representativeSelected P M A w I k}
  let g:=fun p=>ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q
    (coneReceiverCutoffTangent s F.flow zX) W (Icc a b) p‖
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  have hg:Measurable g :=
    (F.partialCutoffTriangle_measurable hs zX Q (F.coneReceiverCutoffTangent_continuousOn hs zX) hW measurableSet_Icc).norm.ennreal_ofReal
  have hc:∀p,g p≠0→∃k∈R,p∈physicalBinPhaseSet
      (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b):=by
    intro p hp
    have hpn:partialCutoffTriangle s F.flow zX T Q (coneReceiverCutoffTangent s F.flow zX) W (Icc a b) p≠0:=by
      intro h; apply hp; simp only [g,h,norm_zero,ENNReal.ofReal_zero]
    obtain ⟨ht,htT,hσ,hbandPrefix,hv,hd⟩:=F.partialCutoffTriangle_physical_nonzero
      zX Q _ W (Icc_subset_Icc ha hb) hband hP hpn
    have hr:0<p.1.1-p.1.2.1:=sub_pos.mpr hσ.2
    have hrT:p.1.1-p.1.2.1≤ max 1 T:=by linarith [hσ.1,le_max_right (1:ℝ) T]
    obtain ⟨bin,hbin,_,_,hpositive,_,_⟩:=stateCutoff_partial_boundary
      (z:=(p.1.1-p.1.2.1,p.1.2.2.1,p.2,(prefixCurve T zX p.1.1).2))
      Q hr hrT (sphere_norm p.1.2.2) _ hd
    exact ⟨bin,⟨bulkSelection_positive_smallSector (sphere_norm p.1.2.2) hv hbin hpositive,hbin.2⟩,
      physicalCutoff_positive_closedBin (V:=fun time=>(prefixCurve T zX time).2)
        (n:=p.1.2.2) ht ⟨hσ.1,hσ.2.le⟩ hbandPrefix hpositive⟩
  apply (physicalBinPhase_cover_lintegral hV measurableSet_Icc T w R hg hc).trans
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk:k∈R
  · rw [indicator_of_mem hk,indicator_of_mem hk]
    exact F.bulkReceiver_bin_integral hs hT zX hw Q ha hb W hW1 hC0 hC k hk.1.2.2
  · rw [indicator_of_notMem hk,indicator_of_notMem hk,mul_zero]
def bulkSpatialBoundary [SelCarrier] (P M A w I:ℝ):Set (Fin 4→ℕ) :=
  {k | k∈centralIndexSector P ∧
    (cappedRepresentative (k 2)/16384≤ cappedRepresentative (k 1) ∨
      representativeSpatialTransition P M A w I k)}
lemma PhaseFlowOn.bulkGeometry_pointwise {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {J:Set ℝ} (hJT:J⊆Icc 0 T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈J,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16)
    {z:ConeCoordinate} (hz:z∈physicalBinBase (fun t=>(prefixCurve T zX t).2)
      (representativeClosedBin T w k) J) {v:Vec}
    (hv:v∈coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
      (velocity (prefixCurve T zX z.1).2)) :
    ‖partialCutoffTriangle s F.flow zX T Q (coneGeometryCutoffTangent s F.flow zX) W J (z,v)‖≤
      (650000*C*(cappedRepresentative (k 2)/cappedRepresentative (k 1)))*
        s.f (z.2.1,((prefixCurve T zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)):=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have ht:=hJT hz.1
  have hσ : z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans ht.2⟩
  have hf:=hs.nonnegative _ hσ ((prefixCurve T zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)
  by_cases hp:(z,v)∈trianglePhaseDomain T
  · have heq:prefixCurve T zX z.1=zX z.1:=by
      simp only [prefixCurve,prefixClamp_eq ht]
    rw [heq] at hv ⊢
    have he:=normalised_partial_kernel_eq (sub_pos.mpr hp.2.2).ne'
      (cone_denom_pos v z.2.2.1 (sphere_norm z.2.2)).ne'
      (ContinuousLinearMap.id ℝ Vec)
      (f:=s.f (z.2.1,((zX z.1).1-(z.1-z.2.1) • z.2.2.1,v)))
      (D:=1-dot z.2.2.1 (velocity (zX z.1).2))
      (l:=fderiv ℝ (stateCutoff T Q) (z.1-z.2.1,z.2.2.1,v,(zX z.1).2)
        (cutoffGeometryTangent (z.1-z.2.1)
          ((1-dot z.2.2.1 (velocity v))/(1-dot z.2.2.1 (velocity (zX z.1).2)))
          (velocity (zX z.1).2) (velocity v) z.2.2.1))
      (a:=velocity (zX z.1).2)
    have htriangle:triangleConeKernel s F.flow zX T
        (normalisedPartialCutoff F.flow zX T Q (coneGeometryCutoffTangent s F.flow zX)) (z,v)=
      (z.1-z.2.1)^2 • ((s.f (z.2.1,((zX z.1).1-(z.1-z.2.1) • z.2.2.1,v))*
        (1-dot z.2.2.1 (velocity (zX z.1).2))/((z.1-z.2.1)*(1-dot z.2.2.1 (velocity v)))*
          fderiv ℝ (stateCutoff T Q) (z.1-z.2.1,z.2.2.1,v,(zX z.1).2)
            (cutoffGeometryTangent (z.1-z.2.1)
              ((1-dot z.2.2.1 (velocity v))/(1-dot z.2.2.1 (velocity (zX z.1).2)))
              (velocity (zX z.1).2) (velocity v) z.2.2.1)) •
        signedPrimitive (velocity (zX z.1).2) (velocity v) z.2.2.1):=by
      simpa only [triangleConeKernel,indicator_of_mem hp,normalisedPartialCutoff,
        coneGeometryCutoffTangent,coneCutoffRate,coneCutoffState,triangleKernelState,cutoffGeometryTangent,
        ContinuousLinearMap.id_apply] using he
    have hD:1-dot z.2.2.1 (velocity (zX z.1).2)∈
        Icc ((cappedRepresentative (k 2))^2/2) (8*(cappedRepresentative (k 2))^2):=by
      simpa only [heq,representativeClosedBin] using hz.2.2.2.2
    have hb:=unprojected_geometry_bin_cost (T:=T) hC0 hC (sphere_norm z.2.2)
      (sub_pos.mpr hp.2.2) (by simpa only [heq] using hf) (cappedRepresentative_pos _)
      (cappedRepresentative_pos _) hsmall hv.2.1 hD Q
    rw [partialCutoffTriangle_of_mem (p:=(z,v)) hz.1]
    calc
      _≤‖triangleConeKernel s F.flow zX T
          (normalisedPartialCutoff F.flow zX T Q (coneGeometryCutoffTangent s F.flow zX)) (z,v)‖:=by
        exact ((W z.1).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hW _ hz.1) (norm_nonneg _))
      _≤_:=by rw [htriangle,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact hb
  · rw [partialCutoffTriangle_of_mem (p:=(z,v)) hz.1]
    simp only [triangleConeKernel,indicator_of_notMem hp,map_zero,norm_zero]
    exact mul_nonneg (by positivity) hf
lemma PhaseFlowOn.bulkGeometry_bin_integral {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈Icc a b,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (k:Fin 4→ℕ) (hsmall:cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16):(∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1
        (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q
        (coneGeometryCutoffTangent s F.flow zX) W (Icc a b) (z,v)‖
      ∂volume ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b))≤
      ENNReal.ofReal (650000*C)*representativeSpatialCost s F zX w k a b:=by
  have hθ:=cappedRepresentative_pos (k 1)
  have hφ:=cappedRepresentative_pos (k 2)
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  rw [representativeSpatialCost,←mul_assoc,←ENNReal.ofReal_mul (by positivity:0≤650000*C)]
  unfold representativeCentralCost
  dsimp only
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (measurableSet_physicalBinBase hV _ measurableSet_Icc)
  intro z hz
  unfold physicalBinDensity
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _)
  intro v hv
  rw [←ENNReal.ofReal_mul (by positivity:0≤650000*C*(cappedRepresentative (k 2)/cappedRepresentative (k 1)))]
  exact ENNReal.ofReal_le_ofReal (F.bulkGeometry_pointwise hs zX Q (Icc_subset_Icc ha hb) W hW hC0 hC k hsmall hz hv)
lemma PhaseFlowOn.bulkGeometry_spatial_sum [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (hband:∀t∈Icc a b,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) (hW1:∀t∈Icc a b,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C):(∫⁻p,ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T (bulkSelection P M A w I)
      (coneGeometryCutoffTangent s F.flow zX) W (Icc a b) p‖ ∂trianglePhaseMeasure)≤
      ENNReal.ofReal (650000*C)*(∑'k:Fin 4→ℕ,(bulkSpatialBoundary P M A w I).indicator
        (fun k=>representativeSpatialCost s F zX w k a b) k):=by
  let Q:=bulkSelection P M A w I
  let R:=bulkSpatialBoundary P M A w I
  let g:=fun p=>ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q
    (coneGeometryCutoffTangent s F.flow zX) W (Icc a b) p‖
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  have hg:Measurable g :=
    (F.partialCutoffTriangle_measurable hs zX Q (F.coneGeometryCutoffTangent_continuousOn hs zX) hW measurableSet_Icc).norm.ennreal_ofReal
  have hc:∀p,g p≠0→∃k∈R,p∈physicalBinPhaseSet
      (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b):=by
    intro p hp
    have hpn:partialCutoffTriangle s F.flow zX T Q (coneGeometryCutoffTangent s F.flow zX) W (Icc a b) p≠0:=by
      intro h; apply hp; simp only [g,h,norm_zero,ENNReal.ofReal_zero]
    obtain ⟨k,hk,hr,hpk⟩:=F.bulkCutoffTriangle_support zX _ W (Icc_subset_Icc ha hb) hband hP hpn
    exact ⟨k,⟨hk,hr⟩,hpk⟩
  apply (physicalBinPhase_cover_lintegral hV measurableSet_Icc T w R hg hc).trans
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk:k∈R
  · rw [indicator_of_mem hk,indicator_of_mem hk]
    exact F.bulkGeometry_bin_integral hs hT zX Q ha hb W hW1 hC0 hC k hk.1.2.2
  · rw [indicator_of_notMem hk,indicator_of_notMem hk,mul_zero]
lemma PhaseFlowOn.bulkSource_cost_sum [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {a b:ℝ} (ha:0≤ a) (hb:b≤ T)
    (hband:∀t∈Icc a b,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) (hW1:∀t∈Icc a b,‖W t‖≤1)
    {C:ℝ} (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C):(∫⁻p,ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T (bulkSelection P M A w I)
      (coneSourceCutoffTangent s F.flow zX) W (Icc a b) p‖ ∂trianglePhaseMeasure)≤
      ENNReal.ofReal (99840000*C)*(∑'k:Fin 4→ℕ,(bulkSourceBoundary P M A w I).indicator
        (fun k=>representativeGoodCost s F zX w k a b+representativeMagneticCost s F zX w k a b) k):=by
  let Q:=bulkSelection P M A w I
  let R:=bulkSourceBoundary P M A w I
  let g:=fun p=>ENNReal.ofReal ‖partialCutoffTriangle s F.flow zX T Q
    (coneSourceCutoffTangent s F.flow zX) W (Icc a b) p‖
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  have hg:Measurable g :=
    (F.partialCutoffTriangle_measurable hs zX Q (F.coneSourceCutoffTangent_continuousOn hs zX) hW measurableSet_Icc).norm.ennreal_ofReal
  have hc:∀p,g p≠0→∃k∈R,p∈physicalBinPhaseSet
      (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b):=by
    intro p hp
    have hpn:partialCutoffTriangle s F.flow zX T Q (coneSourceCutoffTangent s F.flow zX) W (Icc a b) p≠0:=by
      intro h; apply hp; simp only [g,h,norm_zero,ENNReal.ofReal_zero]
    obtain ⟨k,hk,hr,hpk⟩:=F.bulkCutoffTriangle_small_support zX _ W (Icc_subset_Icc ha hb) hband hP hpn
    exact ⟨k,⟨hk,hr⟩,hpk⟩
  apply (physicalBinPhase_cover_lintegral hV measurableSet_Icc T w R hg hc).trans
  rw [←ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro k
  by_cases hk:k∈R
  · rw [indicator_of_mem hk,indicator_of_mem hk]
    exact F.bulkSource_bin_integral hs hT zX Q ha hb W hW1 hC0 hC k hk.1.2.2
  · rw [indicator_of_notMem hk,indicator_of_notMem hk,mul_zero]
end
end OAI.RVM

namespace OMA.Leaf_H4_H2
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

lemma nat_le_add_six_iff (a b : ℕ) :
    b ≤ a + 6 ↔ 1 / OAI.RVM.sourceRepresentative a ≤ OAI.RVM.cappedRepresentative b := by
  dsimp only [OAI.RVM.sourceRepresentative, OAI.RVM.cappedRepresentative]
  have h1 : 1 / (64 * (2 : ℝ) ^ a) = (2⁻¹ : ℝ) ^ (a + 6) := by
    rw [one_div, mul_inv, pow_add, inv_pow]; norm_num; ring
  rw [h1]
  exact ⟨fun h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h,
    fun h => (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h⟩

lemma nat_add_four_le_iff (a b : ℕ) :
    b + 4 ≤ a ↔ OAI.RVM.cappedRepresentative a ≤ OAI.RVM.cappedRepresentative b / 16 := by
  dsimp only [OAI.RVM.cappedRepresentative]
  have h1 : (2⁻¹ : ℝ) ^ b / 16 = (2⁻¹ : ℝ) ^ (b + 4) := by rw [pow_add]; ring
  rw [h1]
  exact ⟨fun h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h,
    fun h => (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h⟩

lemma nat_add_ten_le_iff (a b : ℕ) :
    b + 10 ≤ a ↔ OAI.RVM.cappedRepresentative a ≤ OAI.RVM.cappedRepresentative b / 1024 := by
  dsimp only [OAI.RVM.cappedRepresentative]
  have h1 : (2⁻¹ : ℝ) ^ b / 1024 = (2⁻¹ : ℝ) ^ (b + 10) := by rw [pow_add]; ring
  rw [h1]
  exact ⟨fun h => pow_le_pow_of_le_one (by norm_num) (by norm_num) h,
    fun h => (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp h⟩

lemma nat_le_add_fourteen_iff (a b : ℕ) :
    a ≤ b + 14 ↔ OAI.RVM.cappedRepresentative b / 16384 ≤ OAI.RVM.cappedRepresentative a := by
  dsimp only [OAI.RVM.cappedRepresentative]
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
      x ∈ Icc (OAI.RVM.sourceRepresentative n / 128) (OAI.RVM.sourceRepresentative n / 32) := by
  have hR : 0 < (2 : ℝ) ^ n := by positivity
  rw [rad_div_mem_iff hR]
  dsimp only [OAI.RVM.sourceRepresentative]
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
    OAI.RVM.coneBinMomentumSet (OAI.RVM.representativeClosedBin T w k) n (OAI.RVM.velocity a) := by
  ext p
  simp only [Set.mem_setOf_eq, OAI.RVM.coneBinMomentumSet, OAI.RVM.representativeClosedBin,
    OAI.RVM.cappedRepresentative, OAI.RVM.dot_eq_inner, qp_div_mem_iff]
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
    (hg_ind : Measurable ((OAI.RVM.physicalBinBase V B (Icc a b)).indicator g)) :
    (∫⁻ z, g z ∂OAI.RVM.physicalBinMeasure V B (Icc a b)) =
      ∫⁻ t in Icc a b, ∫⁻ u in Icc 0 t, ∫⁻ n : OAI.RVM.Sphere,
        ({ u₀ : ℕ | t - u ∈ Icc B.rmin B.rmax ∧
          1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax }).indicator
          (fun _ => g (t, u, n)) 0 ∂OAI.RVM.sphereMeasure := by
  have hbase := OAI.RVM.measurableSet_physicalBinBase hV B (measurableSet_Icc : MeasurableSet (Icc a b))
  unfold OAI.RVM.physicalBinMeasure
  rw [← lintegral_indicator hbase, lintegral_prod _ hg_ind.aemeasurable]
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr; intro t
  have hm : Measurable (fun p : ℝ × OAI.RVM.Sphere =>
      (OAI.RVM.physicalBinBase V B (Icc a b)).indicator g (t, p)) :=
    hg_ind.comp (measurable_const.prodMk measurable_id)
  by_cases ht : t ∈ Icc a b
  · rw [Set.indicator_of_mem ht, lintegral_prod _ hm.aemeasurable, ← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr; intro u
    by_cases hu : u ∈ Icc 0 t
    · rw [Set.indicator_of_mem hu]
      apply lintegral_congr; intro n
      have hiff : (t, u, n) ∈ OAI.RVM.physicalBinBase V B (Icc a b) ↔
          t - u ∈ Icc B.rmin B.rmax ∧ 1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax := by
        simp only [OAI.RVM.physicalBinBase, Set.mem_setOf_eq, OAI.RVM.dot_eq_inner]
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
      ∫⁻ v in OAI.RVM.coneBinMomentumSet B z.2.2.1 (OAI.RVM.velocity (V z.1)),
        ENNReal.ofReal (s.f (OAI.RVM.prefixClamp T z.2.1,
          (X z.1 - (z.1 - z.2.1) • z.2.2.1, v)))) := by
  let H : Set (OAI.RVM.ConeCoordinate × Vec) :=
    {p | p.2 ∈ OAI.RVM.coneBinMomentumSet B p.1.2.2.1 (OAI.RVM.velocity (V p.1.1))}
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
  have hf_cl : Continuous (fun q : ℝ × Phase => s.f (OAI.RVM.prefixClamp T q.1, q.2)) :=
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
      let X := fun t => (OAI.RVM.prefixCurve T zX t).1
      let V := fun t => (OAI.RVM.prefixCurve T zX t).2
      let B := OAI.RVM.representativeClosedBin T w k
      ENNReal.ofReal c_k * ∫⁻ z, w_z z * OAI.RVM.physicalBinDensity s X V B z.1 z.2.1 z.2.2
        ∂OAI.RVM.physicalBinMeasure V B (Icc a b) := by rfl) :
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
            ENNReal.ofReal (s.f (u, ((Z t).1 - (t - u) • n.1, p)))) 0 ∂OAI.RVM.sphereMeasure := by
  let zX := mk_receiverCurve Z K hK_c hZ_ode
  let X := fun t => (OAI.RVM.prefixCurve T zX t).1
  let V := fun t => (OAI.RVM.prefixCurve T zX t).2
  let B := OAI.RVM.representativeClosedBin T w k
  have hcont := zX.continuous_prefixCurve hT
  have hX : Measurable X := hcont.fst.measurable
  have hV : Measurable V := hcont.snd.measurable
  have hband : ∀ t ∈ Icc a b, OAI.RVM.q (V t) ∈ Icc B.wmin B.wmax := by
    intro t ht
    dsimp only [V, B, OAI.RVM.representativeClosedBin, OAI.RVM.prefixCurve]
    rw [OAI.RVM.prefixClamp_eq ⟨ha.trans ht.1, ht.2.trans hb⟩]
    exact hZ_bd t ht
  by_cases hk : k ∈ S_idx
  · have hPr : P_red := hP.mp hk
    rw [Set.indicator_of_mem hk, hcost]
    dsimp only
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hbase := OAI.RVM.measurableSet_physicalBinBase hV B (measurableSet_Icc : MeasurableSet (Icc a b))
    have hg_ind : Measurable ((OAI.RVM.physicalBinBase V B (Icc a b)).indicator
        (fun z => ENNReal.ofReal c_k * (w_z z * OAI.RVM.physicalBinDensity s X V B z.1 z.2.1 z.2.2))) := by
      refine measurable_ind_of_eqOn hbase
        (((measurable_const : Measurable (fun _ : OAI.RVM.ConeCoordinate => ENNReal.ofReal c_k)).mul
          (hw_z.mul (measurable_clamped_binDensity hs hT hX hV B)))) ?_
      intro z hz
      have huT : z.2.1 ∈ Icc 0 T := ⟨hz.2.1.1, hz.2.1.2.trans (hz.1.2.trans hb)⟩
      simp only [OAI.RVM.physicalBinDensity, Pi.mul_apply, OAI.RVM.prefixClamp_eq huT]
    rw [physicalBin_lintegral_eq_iterated hV B hband hg_ind]
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
    refine lintegral_congr fun n => ?_
    have htT : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hXt : X t = (Z t).1 := by dsimp only [X, zX, mk_receiverCurve, OAI.RVM.prefixCurve]; rw [OAI.RVM.prefixClamp_eq htT]
    have hVt : V t = (Z t).2 := by dsimp only [V, zX, mk_receiverCurve, OAI.RVM.prefixCurve]; rw [OAI.RVM.prefixClamp_eq htT]
    have hRpos : 0 < max 1 T * (2⁻¹ : ℝ) ^ k 3 :=
      mul_pos (lt_max_of_lt_left zero_lt_one) (by positivity)
    have hrad_iff : t - u ∈ Icc B.rmin B.rmax ↔
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 := by
      rw [rad_div_mem_iff hRpos]
      dsimp only [B, OAI.RVM.representativeClosedBin, OAI.RVM.cappedRepresentative]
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
      dsimp only [OAI.RVM.physicalBinDensity]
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

lemma repBin_tw_add_rc_eq {s : OAI.RVM.Solution} {T : ℝ}
    (F : OAI.RVM.PhaseFlowOn s.E s.B T) (hep : OAI.RVM.EnergyPrefix s T) (hT : 0 ≤ T)
    (Z : ℝ → Phase) (K : ℝ → Vec) (hK_c : ContinuousOn K (Icc 0 T))
    (hZ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (OAI.RVM.velocity (Z t).2, K t) (Icc 0 T) t)
    {a b I w D : ℝ} (ha : 0 ≤ a) (hb : b ≤ T) (hI : 0 < I) (hw : 0 < w) (hD : 0 ≤ D)
    (hZ_bd : ∀ t ∈ Icc a b, OAI.RVM.q (Z t).2 ∈ Icc (w / 8) (8 * w))
    (k : Fin 4 → ℕ) {S_idx : Set (Fin 4 → ℕ)} {P_c P_sub : Prop}
    (hS : k ∈ S_idx ↔ P_c ∧ P_sub) :
    let zX := mk_receiverCurve Z K hK_c hZ_ode
    S_idx.indicator
      (fun k => ENNReal.ofReal D * OAI.RVM.representativeTimeWeightCost s F zX w I k a b +
        OAI.RVM.representativeReceiverCost s F zX w k a b
          (fun t => ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s F.flow T zX t‖)) k =
    ∫⁻ t in Icc a b, ∫⁻ u in Icc 0 t, ∫⁻ n : OAI.RVM.Sphere,
      ({ _u : ℕ | P_c ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2) }).indicator
        (fun _ => ({ _u : ℕ | P_sub }).indicator
          (fun _ => ENNReal.ofReal ((t - u) * (2⁻¹ : ℝ) ^ k 1 / (2⁻¹ : ℝ) ^ k 2 *
            (D / I + ‖K t‖ / (w * (2⁻¹ : ℝ) ^ k 2)))) 0 *
          ∫⁻ p in {p | OAI.RVM.q p / 2 ^ k 0 ∈ Icc (2⁻¹ : ℝ) 2 ∧
            1 - ⟪n.1, OAI.RVM.velocity p⟫ ∈
              Icc (((2⁻¹ : ℝ) ^ k 1) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 1) ^ 2)},
            ENNReal.ofReal (s.f (u, ((Z t).1 - (t - u) • n.1, p)))) 0
      ∂OAI.RVM.sphereMeasure := by
  intro zX
  let X := fun t => (OAI.RVM.prefixCurve T zX t).1
  let V := fun t => (OAI.RVM.prefixCurve T zX t).2
  let B := OAI.RVM.representativeClosedBin T w k
  have hcont := zX.continuous_prefixCurve hT
  have hX : Measurable X := hcont.fst.measurable
  have hV : Measurable V := hcont.snd.measurable
  have hm_r : Measurable (fun z : OAI.RVM.ConeCoordinate => ENNReal.ofReal (z.1 - z.2.1)) :=
    (measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal
  have hm_f : Measurable (fun z : OAI.RVM.ConeCoordinate =>
      ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s F.flow T zX z.1‖) :=
    ((F.continuous_prefixMomentumForce hep hT zX).comp continuous_fst).measurable.norm.ennreal_ofReal
  let θ := (2⁻¹ : ℝ) ^ k 1
  let φ := (2⁻¹ : ℝ) ^ k 2
  let w1 : OAI.RVM.ConeCoordinate → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (D * (θ / (I * φ))) * ENNReal.ofReal (z.1 - z.2.1)
  let w2 : OAI.RVM.ConeCoordinate → ℝ≥0∞ :=
    fun z => ENNReal.ofReal (θ / (w * φ ^ 2)) *
      (ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s F.flow T zX z.1‖ * ENNReal.ofReal (z.1 - z.2.1))
  have hw1_m : Measurable w1 := measurable_const.mul hm_r
  have hw2_m : Measurable w2 := measurable_const.mul (hm_f.mul hm_r)
  have hcomb_ind : S_idx.indicator
      (fun k => ENNReal.ofReal D * OAI.RVM.representativeTimeWeightCost s F zX w I k a b +
        OAI.RVM.representativeReceiverCost s F zX w k a b
          (fun t => ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s F.flow T zX t‖)) k =
      S_idx.indicator (fun _ => ENNReal.ofReal 1 *
        ∫⁻ z : OAI.RVM.ConeCoordinate, (w1 z + w2 z) *
          OAI.RVM.physicalBinDensity s X V B z.1 z.2.1 z.2.2
        ∂OAI.RVM.physicalBinMeasure V B (Icc a b)) k := by
    by_cases hk : k ∈ S_idx
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, ENNReal.ofReal_one, one_mul]
      dsimp only [OAI.RVM.representativeTimeWeightCost, OAI.RVM.representativeReceiverCost,
        OAI.RVM.cappedRepresentative]
      rw [← mul_assoc, ← ENNReal.ofReal_mul hD,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hbase := OAI.RVM.measurableSet_physicalBinBase hV B (measurableSet_Icc : MeasurableSet (Icc a b))
      unfold OAI.RVM.physicalBinMeasure
      rw [← lintegral_indicator hbase, ← lintegral_indicator hbase]
      have hg1_m : Measurable ((OAI.RVM.physicalBinBase V B (Icc a b)).indicator
          (fun z => ENNReal.ofReal (D * (θ / (I * φ))) *
            (ENNReal.ofReal (z.1 - z.2.1) * OAI.RVM.physicalBinDensity s X V B z.1 z.2.1 z.2.2))) := by
        refine measurable_ind_of_eqOn hbase
          (((measurable_const : Measurable (fun _ : OAI.RVM.ConeCoordinate => ENNReal.ofReal (D * (θ / (I * φ))))).mul
            (hm_r.mul (measurable_clamped_binDensity hep.toTransportPrefix hT hX hV B)))) ?_
        intro z hz
        have huT : z.2.1 ∈ Icc 0 T := ⟨hz.2.1.1, hz.2.1.2.trans (hz.1.2.trans hb)⟩
        simp only [OAI.RVM.physicalBinDensity, Pi.mul_apply, OAI.RVM.prefixClamp_eq huT]
      rw [← lintegral_add_left hg1_m, ← lintegral_indicator hbase]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ OAI.RVM.physicalBinBase V B (Icc a b)
      · simp only [Set.indicator_of_mem hz, w1, w2, θ, φ, X, V, B, add_mul, mul_assoc]
      · simp only [Set.indicator_of_notMem hz, add_zero]
    · simp only [Set.indicator_of_notMem hk]
  rw [hcomb_ind]
  refine (repBin_weighted_cost_eq hep.toTransportPrefix hT Z K hK_c hZ_ode ha hb hZ_bd k hS 1
    (fun z => w1 z + w2 z) (hw1_m.add hw2_m)
    (fun t u _ => ENNReal.ofReal ((t - u) * θ / φ * (D / I + ‖K t‖ / (w * φ))))
    (fun t ht u hu _ => by
      have htT : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
      have hr0 : 0 ≤ t - u := sub_nonneg.mpr hu.2
      have hθ0 : 0 < θ := by dsimp [θ]; positivity
      have hφ0 : 0 < φ := by dsimp [φ]; positivity
      dsimp only [w1, w2, OAI.RVM.prefixMomentumForce, zX, mk_receiverCurve]
      rw [ENNReal.ofReal_one, one_mul, OAI.RVM.prefixClamp_eq htT,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring)).trans ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun u _ => ?_
  refine lintegral_congr fun n => ?_
  exact (nested_chi_mul _ _).symm

lemma smallSector_iff_central_and_le (P : ℝ) (k : Fin 4 → ℕ) :
    k ∈ OAI.RVM.representativeSmallSector P ↔
      k ∈ OAI.RVM.centralIndexSector P ∧ k 1 ≤ k 0 + 6 := by
  refine ⟨fun hk => ⟨OAI.RVM.representativeSmallSector_subset_centralIndexSector P hk,
      (nat_le_add_six_iff _ _).mpr hk.2.1⟩,
    fun ⟨hc, hle⟩ => ⟨hc.1, (nat_le_add_six_iff _ _).mp hle, hc.2.2⟩⟩

set_option maxHeartbeats 2400000 in
lemma leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
  unfold OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2
  obtain ⟨Cd, hCd, hder⟩ := OAI.RVM.dyadicFactor_log_derivative_bound
  let C : ℝ := 52 + 99840000 * Cd + 650000 * Cd + (2080000 * Cd + 15424) + 147
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro D hD s q v d μ e c o γ χ P hP1 f E B T Z K hTpos J Γ F_lor hfEB hK_c hnog
    a b I w ha0 hab hbT hI0 hw1 hwP hZ_bd sc sel Q
  letI : OAI.RVM.SelCarrier := ⟨sel⟩
  have hQ_eq : Q = OAI.RVM.bulkSelection P 1 1 w 1 := by
    ext k
    simp only [Q, OAI.RVM.bulkSelection, OAI.RVM.representativeSelected,
      Set.mem_sep_iff, Set.mem_setOf_eq, ← nat_add_ten_le_iff]
    exact and_comm
  have hscQ : sc Q = OAI.RVM.stateCutoff T (OAI.RVM.bulkSelection P 1 1 w 1) := by
    rw [hQ_eq]
    exact sc_eq_stateCutoff_set T (OAI.RVM.bulkSelection P 1 1 w 1)
  obtain ⟨hf_sm, hE_sm, hB_sm⟩ := split_contDiff_fEB hfEB
  have hE2 : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ univ) := hE_sm.of_le (by decide)
  have hB2 : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ univ) := hB_sm.of_le (by decide)
  obtain ⟨F⟩ := OAI.RVM.exists_phaseFlowOn hTpos hE2 hB2
  let s_sol : OAI.RVM.Solution := ⟨f, E, B, 0⟩
  have htp : OAI.RVM.TransportPrefix s_sol T :=
    ⟨hf_sm.of_le (by simp), hE_sm.of_le (by simp), hB_sm.of_le (by simp),
      fun t ht z => ((hnog t ht).2 z).1⟩
  have hep : OAI.RVM.EnergyPrefix s_sol T := ⟨htp, le_rfl⟩
  let zX := mk_receiverCurve Z K hK_c (fun t ht => (hnog t ht).1)
  let Id : ℝ → Vec →L[ℝ] Vec := fun _ => ContinuousLinearMap.id ℝ Vec
  have hId_m : Measurable Id := measurable_const
  have hId_1 : ∀ t ∈ Icc a b, ‖Id t‖ ≤ 1 := fun _ _ => ContinuousLinearMap.norm_id_le
  let Q_b := OAI.RVM.bulkSelection P 1 1 w 1
  have hphys : ∀ σ ∈ Icc 0 T, ∀ z : Phase, s_sol.f (σ, z) ≠ 0 → 1024 * OAI.RVM.q z.2 ≤ P :=
    fun σ hσ z hz => ((hnog σ hσ).2 z).2 hz

  have hA_rate : ContinuousOn (fun p => I⁻¹ • OAI.RVM.normalisedRatePrimitive F.flow zX p)
      (OAI.RVM.coneKernelInterior T) :=
    (continuousOn_const : ContinuousOn (fun _ : OAI.RVM.ConeKernelState => I⁻¹)
      (OAI.RVM.coneKernelInterior T)).smul ((F.normalisedRatePrimitive_continuousOn zX).mono inter_subset_left)
  let g0 : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Q_b
      (fun q => I⁻¹ • OAI.RVM.normalisedRatePrimitive F.flow zX q) Id (Icc a b) p‖
  have hg0_m : Measurable g0 :=
    (F.selectedConeTriangle_measurable hep zX Q_b hA_rate hId_m measurableSet_Icc).norm.ennreal_ofReal
  have hg0_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → g0 p = 0 := by
    intro p hp; dsimp only [g0, OAI.RVM.selectedConeTriangle]
    by_cases ht : p.1.1 ∈ Icc a b
    · have hd : p ∉ OAI.RVM.trianglePhaseDomain T := fun h => hp ⟨h, ht⟩
      simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hd]
    · simp [Set.indicator_of_notMem ht]
  have hi0 : (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
      let Δ := d n.1 l; let z := (r, n.1, p, (Z t).2); let sp := u' - (d l u' / Δ) • n.1
      e (f (u, y, p) * (D * |sc Q z| * (r / I) * ‖sp‖))) ∂μ) ≤
      ENNReal.ofReal 52 * ∑' k : Fin 4 → ℕ,
        ({k | k ∈ OAI.RVM.representativeSmallSector P ∧ OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
          (fun k => ENNReal.ofReal D * OAI.RVM.representativeTimeWeightCost s_sol F zX w I k a b) k := by
    have heq : (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
        let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
        let Δ := d n.1 l; let z := (r, n.1, p, (Z t).2); let sp := u' - (d l u' / Δ) • n.1
        e (f (u, y, p) * (D * |sc Q z| * (r / I) * ‖sp‖))) ∂μ) =
        ENNReal.ofReal D * ∫⁻ p, g0 p ∂OAI.RVM.trianglePhaseMeasure := by
      dsimp only [c]
      rw [OAI.RVM.restrict_inside_finite_prefix (Icc_subset_Icc ha0 hbT),
        triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hg0_m hg0_supp,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun n => ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun p => ?_
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
      dsimp only [g0, Id]
      rw [hscQ]
      exact (tri_rate_pointwise (s := s_sol) (α := F.flow) (zX := zX) Q_b hD hI0 ht hu (htp.nonnegative u huT _)).symm
    rw [heq]
    refine ((mul_le_mul' le_rfl (F.bulkRate_selected_sum (P := P) (M := 1) (A := 1) (w := w) (I := I)
      hep hTpos.le zX hI0 ha0 hbT hZ_bd hphys hId_m hId_1))).trans ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal D) (ENNReal.ofReal 52), mul_assoc, ← ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun k => ?_)
    dsimp only [OAI.RVM.representativeSelected]
    by_cases hk : k ∈ {k | k ∈ OAI.RVM.representativeSmallSector P ∧ k ∈ OAI.RVM.SelCarrier.sel}
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk]
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, mul_zero]

  have hpct_eq : ∀ (H : OAI.RVM.ConeKernelState → OAI.RVM.CutoffState)
      (hH : ContinuousOn H (OAI.RVM.coneKernelInterior T))
      (H_red : ℝ → ℝ → OAI.RVM.Sphere → Vec → OAI.RVM.CutoffState)
      (hH_eq : ∀ t ∈ Ioo 0 T ∩ Icc a b, ∀ u ∈ Ioo 0 t, ∀ (n : OAI.RVM.Sphere) (p : Vec),
        H (OAI.RVM.triangleKernelState F.flow zX ((t, u, n), p)) = H_red t u n p),
      (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
        let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
        let k := d n.1 u'; let Δ := d n.1 l; let z := (r, n.1, p, (Z t).2)
        let sp := u' - (d l u' / Δ) • n.1; let κ := Δ * r / k * ‖sp‖
        e (f (u, y, p) * (κ * |fderiv ℝ (sc Q) z (H_red t u n p)|))) ∂μ) =
      ∫⁻ p, ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q_b H Id (Icc a b) p‖
        ∂OAI.RVM.trianglePhaseMeasure := by
    intro H hH H_red hH_eq
    let gp : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
      ENNReal.ofReal ‖OAI.RVM.partialCutoffTriangle s_sol F.flow zX T Q_b H Id (Icc a b) p‖
    have hgp_m : Measurable gp :=
      (F.partialCutoffTriangle_measurable hep zX Q_b hH hId_m measurableSet_Icc).norm.ennreal_ofReal
    have hgp_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → gp p = 0 := by
      intro p hp; dsimp only [gp, OAI.RVM.partialCutoffTriangle]
      by_cases ht : p.1.1 ∈ Icc a b
      · have hd : p ∉ OAI.RVM.trianglePhaseDomain T := fun h => hp ⟨h, ht⟩
        simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hd]
      · simp
        exact fun ha1 hb1 => False.elim (ht ⟨ha1, hb1⟩)
    dsimp only [c]
    rw [OAI.RVM.restrict_inside_finite_prefix (Icc_subset_Icc ha0 hbT),
      triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hgp_m hgp_supp]
    refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    refine lintegral_congr fun n => ?_
    refine lintegral_congr fun p => ?_
    have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
    have hp_dom : ((t, u, n), p) ∈ OAI.RVM.trianglePhaseDomain T := ⟨ht.1, hu⟩
    have hr_pos : 0 < t - u := sub_pos.mpr hu.2
    have hf_nn : 0 ≤ f (u, (Z t).1 - (t - u) • n.1, p) := htp.nonnegative u huT _
    have hk_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p) :=
      OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)
    have hΔ_pos : 0 < 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity (Z t).2) :=
      OAI.RVM.cone_denom_pos (Z t).2 n.1 (OAI.RVM.sphere_norm n)
    dsimp only [gp, e]
    rw [partialCutoffTriangle_eq_fderiv_smul Q_b H ht.2 hp_dom, hH_eq t ht u hu n p, hscQ]
    have hv_eq : v = OAI.RVM.velocity := rfl
    rw [hv_eq]
    dsimp only [zX, mk_receiverCurve, s_sol, OAI.RVM.signedPrimitive, Q_b, d]
    simp only [OAI.RVM.dot_eq_inner] at hk_pos hΔ_pos ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mul_nonneg hf_nn (div_nonneg (mul_nonneg hΔ_pos.le hr_pos.le) hk_pos.le))]
    congr 1; ring

  have hi1 : (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
      let k := d n.1 u'; let Δ := d n.1 l; let z := (r, n.1, p, (Z t).2)
      let sp := u' - (d l u' / Δ) • n.1; let δ := fderiv ℝ (sc Q) z; let κ := Δ * r / k * ‖sp‖
      e (f (u, y, p) * (κ * |δ (0, 0, F_lor (u, y, p), 0)|))) ∂μ) ≤
      ENNReal.ofReal (99840000 * Cd) * ∑' k : Fin 4 → ℕ,
        (OAI.RVM.bulkSourceBoundary P 1 1 w 1).indicator
          (fun k => OAI.RVM.representativeGoodCost s_sol F zX w k a b +
            OAI.RVM.representativeMagneticCost s_sol F zX w k a b) k := by
    rw [hpct_eq (OAI.RVM.coneSourceCutoffTangent s_sol F.flow zX)
      (F.coneSourceCutoffTangent_continuousOn hep zX)
      (fun t u n p => (0, 0, F_lor (u, (Z t).1 - (t - u) • n.1, p), 0))
      (fun _ _ _ _ _ _ => by dsimp only [OAI.RVM.coneSourceCutoffTangent, OAI.RVM.coneCutoffRate, OAI.RVM.triangleKernelState, OAI.RVM.lorentzField, OAI.RVM.lorentzPhase, zX, mk_receiverCurve, F_lor, s_sol, v]; simp only [rvm_cross_eq]; rfl)]
    exact F.bulkSource_cost_sum (P := P) (M := 1) (A := 1) (w := w) (I := 1)
      hep hTpos.le zX ha0 hbT hZ_bd hphys hId_m hId_1 hCd hder

  have hi2 : (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
      let m := n.1 - u'; let k := d n.1 u'; let Δ := d n.1 l; let ρ := k / Δ
      let z := (r, n.1, p, (Z t).2); let sp := u' - (d l u' / Δ) • n.1
      let δ := fderiv ℝ (sc Q) z; let κ := Δ * r / k * ‖sp‖
      e (f (u, y, p) * (κ * |δ (ρ - 1, r⁻¹ • (ρ • (l - n.1) + m), 0, 0)|))) ∂μ) ≤
      ENNReal.ofReal (650000 * Cd) * ∑' k : Fin 4 → ℕ,
        (OAI.RVM.bulkSpatialBoundary P 1 1 w 1).indicator
          (fun k => OAI.RVM.representativeSpatialCost s_sol F zX w k a b) k := by
    rw [hpct_eq (OAI.RVM.coneGeometryCutoffTangent s_sol F.flow zX)
      (F.coneGeometryCutoffTangent_continuousOn hep zX)
      (fun t u n p =>
        let r := t - u; let l := v (Z t).2; let u' := v p; let ρ := d n.1 u' / d n.1 l
        (ρ - 1, r⁻¹ • (ρ • (l - n.1) + (n.1 - u')), 0, 0))
      (fun t _ u _ n p => by
        dsimp only [OAI.RVM.coneGeometryCutoffTangent, OAI.RVM.coneCutoffRate,
          OAI.RVM.triangleKernelState, OAI.RVM.coneMotion, zX, mk_receiverCurve, v, d]
        simp only [OAI.RVM.dot_eq_inner, add_sub_assoc]; rfl)]
    exact F.bulkGeometry_spatial_sum (P := P) (M := 1) (A := 1) (w := w) (I := 1)
      hep hTpos.le zX ha0 hbT hZ_bd hphys hId_m hId_1 hCd hder

  have hi3 : (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
      let k := d n.1 u'; let Δ := d n.1 l; let ρ := k / Δ; let z := (r, n.1, p, (Z t).2)
      let sp := u' - (d l u' / Δ) • n.1; let δ := fderiv ℝ (sc Q) z; let κ := Δ * r / k * ‖sp‖
      e (f (u, y, p) * (κ * |δ (0, 0, 0, ρ • K t)|))) ∂μ) ≤
      ENNReal.ofReal (2080000 * Cd) * ∑' k : Fin 4 → ℕ,
        ({k | k ∈ OAI.RVM.representativeSmallSector P ∧ OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
          (fun k => OAI.RVM.representativeReceiverCost s_sol F zX w k a b
            (fun t => ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s_sol F.flow T zX t‖)) k := by
    rw [hpct_eq (OAI.RVM.coneReceiverCutoffTangent s_sol F.flow zX)
      (F.coneReceiverCutoffTangent_continuousOn hep zX)
      (fun t _ n p => (0, 0, 0, (d n.1 (v p) / d n.1 (v (Z t).2)) • K t))
      (fun t _ _ _ n p => by
        dsimp only [OAI.RVM.coneReceiverCutoffTangent, OAI.RVM.coneCutoffRate,
          OAI.RVM.triangleKernelState, zX, mk_receiverCurve, v, d]
        simp only [OAI.RVM.dot_eq_inner]; rfl)]
    exact F.bulkReceiver_selected_sum (P := P) (M := 1) (A := 1) (w := w) (I := 1)
      hep hTpos.le zX (zero_lt_one.trans_le hw1) ha0 hbT hZ_bd hphys hId_m hId_1 hCd hder

  have hA_rem : ContinuousOn (OAI.RVM.remainderConeKernel s_sol F.flow zX) (OAI.RVM.coneKernelInterior T) :=
    (F.normalised_remainder_continuousOn hep zX).mono inter_subset_left
  let g4 : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T Q_b
      (OAI.RVM.remainderConeKernel s_sol F.flow zX) Id (Icc a b) p‖
  have hg4_m : Measurable g4 :=
    (F.selectedConeTriangle_measurable hep zX Q_b hA_rem hId_m measurableSet_Icc).norm.ennreal_ofReal
  have hg4_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → g4 p = 0 := by
    intro p hp; dsimp only [g4, OAI.RVM.selectedConeTriangle]
    by_cases ht : p.1.1 ∈ Icc a b
    · have hd : p ∉ OAI.RVM.trianglePhaseDomain T := fun h => hp ⟨h, ht⟩
      simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hd]
    · simp [Set.indicator_of_notMem ht]
  have hi4 : (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
      let Δ := d n.1 l; let z := (r, n.1, p, (Z t).2); let sp := u' - (d l u' / Δ) • n.1
      e (f (u, y, p) * (|sc Q z| *
        ‖(d l u' / Δ) • ((d l l / Δ) • n.1 - l) + (r * ⟪fderiv ℝ v (Z t).2 (K t), sp⟫ / Δ) • n.1‖))) ∂μ) ≤
      ENNReal.ofReal 147 * (∑' k : Fin 4 → ℕ, (OAI.RVM.centralIndexSector P).indicator
        (fun k => OAI.RVM.representativeCentralCost s_sol F zX w k a b) k) +
      ENNReal.ofReal 15424 * (∑' k : Fin 4 → ℕ,
        ({k | k ∈ OAI.RVM.representativeSmallSector P ∧ OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
          (fun k => OAI.RVM.representativeReceiverCost s_sol F zX w k a b
            (fun t => ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s_sol F.flow T zX t‖)) k) := by
    have heq : (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
        let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
        let Δ := d n.1 l; let z := (r, n.1, p, (Z t).2); let sp := u' - (d l u' / Δ) • n.1
        e (f (u, y, p) * (|sc Q z| *
          ‖(d l u' / Δ) • ((d l l / Δ) • n.1 - l) + (r * ⟪fderiv ℝ v (Z t).2 (K t), sp⟫ / Δ) • n.1‖))) ∂μ) =
        ∫⁻ p, g4 p ∂OAI.RVM.trianglePhaseMeasure := by
      dsimp only [c]
      rw [OAI.RVM.restrict_inside_finite_prefix (Icc_subset_Icc ha0 hbT),
        triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hg4_m hg4_supp]
      refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      refine lintegral_congr fun n => ?_
      refine lintegral_congr fun p => ?_
      have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
      dsimp only [g4, Id]
      rw [hscQ]
      exact (tri_remainder_pointwise (s := s_sol) (α := F.flow) (zX := zX) Q_b ht hu (htp.nonnegative u huT _)).symm
    rw [heq]
    exact F.bulkRemainder_selected_sum (P := P) (M := 1) (A := 1) (w := w) (I := 1)
      hep hTpos.le zX (zero_lt_one.trans_le hw1) ha0 hbT hZ_bd hphys hId_m hId_1

  have h5_expand : ∀ f5 : Fin 5 → ℝ≥0∞, ∑ i : Fin 5, f5 i = f5 0 + f5 1 + f5 2 + f5 3 + f5 4 := by
    intro f5
    have hr : ∑ i : Fin 5, f5 i = f5 0 + (f5 1 + (f5 2 + (f5 3 + f5 4))) := by
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]; rfl
    rw [hr]; ac_rfl
  rw [h5_expand]
  refine (add_le_add (add_le_add (add_le_add (add_le_add hi0 hi1) hi2) hi3) hi4).trans ?_
  have hC0 : ENNReal.ofReal 52 ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith [hCd])
  have hC1 : ENNReal.ofReal (99840000 * Cd) ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith [hCd])
  have hC2 : ENNReal.ofReal (650000 * Cd) ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith [hCd])
  have hC34 : ENNReal.ofReal (2080000 * Cd) + ENNReal.ofReal 15424 ≤ ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith [hCd])
  have hC4 : ENNReal.ofReal 147 ≤ ENNReal.ofReal C := ENNReal.ofReal_le_ofReal (by dsimp [C]; linarith [hCd])

  let S_mag := fun k => (OAI.RVM.centralIndexSector P).indicator
    (fun k => OAI.RVM.representativeMagneticCost s_sol F zX w k a b) k
  let S_good := fun k => ({k | k ∈ OAI.RVM.centralIndexSector P ∧
    (k 1 ≤ k 2 + 14 ∨ k ∉ sel ∧ k 1 ≤ k 0 + 6)}).indicator
    (fun k => OAI.RVM.representativeGoodCost s_sol F zX w k a b) k
  let S_cent := fun k => (OAI.RVM.centralIndexSector P).indicator
    (fun k => OAI.RVM.representativeCentralCost s_sol F zX w k a b) k
  let S_spat := fun k => (OAI.RVM.bulkSpatialBoundary P 1 1 w 1).indicator
    (fun k => OAI.RVM.representativeSpatialCost s_sol F zX w k a b) k
  let S_tr := fun k => ({k | k ∈ OAI.RVM.representativeSmallSector P ∧
    OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
    (fun k => ENNReal.ofReal D * OAI.RVM.representativeTimeWeightCost s_sol F zX w I k a b +
      OAI.RVM.representativeReceiverCost s_sol F zX w k a b
        (fun t => ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s_sol F.flow T zX t‖)) k

  have hsrc_le : (∑' k, (OAI.RVM.bulkSourceBoundary P 1 1 w 1).indicator
      (fun k => OAI.RVM.representativeGoodCost s_sol F zX w k a b +
        OAI.RVM.representativeMagneticCost s_sol F zX w k a b) k) ≤
      ∑' k, (S_mag k + S_good k) := by
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hk : k ∈ OAI.RVM.bulkSourceBoundary P 1 1 w 1
    · rw [Set.indicator_of_mem hk, add_comm]
      have hcent : k ∈ OAI.RVM.centralIndexSector P :=
        OAI.RVM.representativeSmallSector_subset_centralIndexSector P hk.1
      have hk10 : k 1 ≤ k 0 + 6 := (nat_le_add_six_iff _ _).mpr hk.1.2.1
      have hgm : k ∈ {k | k ∈ OAI.RVM.centralIndexSector P ∧
          (k 1 ≤ k 2 + 14 ∨ k ∉ sel ∧ k 1 ≤ k 0 + 6)} := by
        refine ⟨hcent, ?_⟩
        rcases hk.2 with h14 | htr
        · exact Or.inl ((nat_le_add_fourteen_iff _ _).mpr h14)
        · exact Or.inr ⟨htr.1, hk10⟩
      dsimp only [S_mag, S_good]
      rw [Set.indicator_of_mem hcent, Set.indicator_of_mem hgm]
    · rw [Set.indicator_of_notMem hk]; exact bot_le

  have hcomb_le :
      ENNReal.ofReal 52 * (∑' k, ({k | k ∈ OAI.RVM.representativeSmallSector P ∧
        OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
        (fun k => ENNReal.ofReal D * OAI.RVM.representativeTimeWeightCost s_sol F zX w I k a b) k) +
      ENNReal.ofReal (99840000 * Cd) * (∑' k, (OAI.RVM.bulkSourceBoundary P 1 1 w 1).indicator
        (fun k => OAI.RVM.representativeGoodCost s_sol F zX w k a b +
          OAI.RVM.representativeMagneticCost s_sol F zX w k a b) k) +
      ENNReal.ofReal (650000 * Cd) * (∑' k, S_spat k) +
      ENNReal.ofReal (2080000 * Cd) * (∑' k, ({k | k ∈ OAI.RVM.representativeSmallSector P ∧
        OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
        (fun k => OAI.RVM.representativeReceiverCost s_sol F zX w k a b
          (fun t => ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s_sol F.flow T zX t‖)) k) +
      (ENNReal.ofReal 147 * (∑' k, S_cent k) +
       ENNReal.ofReal 15424 * (∑' k, ({k | k ∈ OAI.RVM.representativeSmallSector P ∧
        OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
        (fun k => OAI.RVM.representativeReceiverCost s_sol F zX w k a b
          (fun t => ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s_sol F.flow T zX t‖)) k)) ≤
      ENNReal.ofReal C * ∑' k, (S_mag k + S_good k + S_cent k + S_spat k + S_tr k) := by
    let T_tw := ∑' k, ({k | k ∈ OAI.RVM.representativeSmallSector P ∧
      OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
      (fun k => ENNReal.ofReal D * OAI.RVM.representativeTimeWeightCost s_sol F zX w I k a b) k
    let T_rc := ∑' k, ({k | k ∈ OAI.RVM.representativeSmallSector P ∧
      OAI.RVM.representativeSelected P 1 1 w 1 k}).indicator
      (fun k => OAI.RVM.representativeReceiverCost s_sol F zX w k a b
        (fun t => ENNReal.ofReal ‖OAI.RVM.prefixMomentumForce s_sol F.flow T zX t‖)) k
    have htr_eq : T_tw + T_rc = ∑' k, S_tr k := by
      rw [← ENNReal.tsum_add]
      refine tsum_congr fun k => ?_
      by_cases hk : k ∈ {k | k ∈ OAI.RVM.representativeSmallSector P ∧
          OAI.RVM.representativeSelected P 1 1 w 1 k}
      · simp only [S_tr, Set.indicator_of_mem hk]
      · simp only [S_tr, Set.indicator_of_notMem hk, add_zero]
    calc
      _ ≤ ENNReal.ofReal C * T_tw +
          ENNReal.ofReal C * (∑' k, (S_mag k + S_good k)) +
          ENNReal.ofReal C * (∑' k, S_spat k) +
          ENNReal.ofReal (2080000 * Cd) * T_rc +
          (ENNReal.ofReal C * (∑' k, S_cent k) + ENNReal.ofReal 15424 * T_rc) := by
        refine add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul' hC0 le_rfl) (mul_le_mul' hC1 hsrc_le)) (mul_le_mul' hC2 le_rfl)) le_rfl)
          (add_le_add (mul_le_mul' hC4 le_rfl) le_rfl)
      _ = ENNReal.ofReal C * (∑' k, (S_mag k + S_good k)) +
          ENNReal.ofReal C * (∑' k, S_cent k) +
          ENNReal.ofReal C * (∑' k, S_spat k) +
          (ENNReal.ofReal C * T_tw + (ENNReal.ofReal (2080000 * Cd) + ENNReal.ofReal 15424) * T_rc) := by
        rw [add_mul]; ac_rfl
      _ ≤ ENNReal.ofReal C * (∑' k, (S_mag k + S_good k)) +
          ENNReal.ofReal C * (∑' k, S_cent k) +
          ENNReal.ofReal C * (∑' k, S_spat k) +
          (ENNReal.ofReal C * T_tw + ENNReal.ofReal C * T_rc) := by
        exact add_le_add le_rfl (add_le_add le_rfl (mul_le_mul' hC34 le_rfl))
      _ = ENNReal.ofReal C * ∑' k, (S_mag k + S_good k + S_cent k + S_spat k + S_tr k) := by
        rw [← mul_add (ENNReal.ofReal C) T_tw T_rc, htr_eq,
          ← mul_add, ← mul_add, ← mul_add,
          ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]

  refine hcomb_le.trans (le_of_eq ?_)
  dsimp only [e]
  congr 1
  refine tsum_congr fun k => ?_
  rw [h5_expand]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ]
  have hX : Measurable (fun t => (OAI.RVM.prefixCurve T zX t).1) :=
    (zX.continuous_prefixCurve hTpos.le).fst.measurable
  have hm_r : Measurable (fun z : OAI.RVM.ConeCoordinate => ENNReal.ofReal (z.1 - z.2.1)) :=
    (measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal
  have hm_mag : Measurable (fun z : OAI.RVM.ConeCoordinate =>
      ENNReal.ofReal (z.1 - z.2.1) *
        ENNReal.ofReal (OAI.RVM.prefixConeMagnetic s_sol T (fun t => (OAI.RVM.prefixCurve T zX t).1) z)) :=
    hm_r.mul (hep.measurable_prefixConeMagnetic hTpos.le hX).ennreal_ofReal
  have hm_good : Measurable (fun z : OAI.RVM.ConeCoordinate =>
      ENNReal.ofReal (z.1 - z.2.1) *
        ENNReal.ofReal (OAI.RVM.prefixConeGood s_sol T (fun t => (OAI.RVM.prefixCurve T zX t).1) z)) :=
    hm_r.mul (hep.measurable_prefixConeGood hTpos.le hX).ennreal_ofReal
  have hP_c : (k ∈ OAI.RVM.centralIndexSector P) ↔
      ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) := by
    simp only [OAI.RVM.centralIndexSector, Set.mem_setOf_eq]
    rw [← nat_le_add_six_iff, ← nat_add_four_le_iff]; rfl

  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_
  · refine (repBin_weighted_cost_eq htp hTpos.le Z K hK_c (fun t ht => (hnog t ht).1)
      ha0 hbT hZ_bd k hP_c
      ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0))
      (fun z => ENNReal.ofReal (z.1 - z.2.1) *
        ENNReal.ofReal (OAI.RVM.prefixConeMagnetic s_sol T (fun t => (OAI.RVM.prefixCurve T zX t).1) z))
      hm_mag
      (fun t u n => ENNReal.ofReal ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0) * (t - u) *
        ‖B (u, (Z t).1 - (t - u) • n.1)‖))
      (fun t ht u hu n => by
        have htT : t ∈ Icc 0 T := ⟨ha0.trans ht.1, ht.2.trans hbT⟩
        have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans htT.2⟩
        dsimp only [OAI.RVM.prefixConeMagnetic, OAI.RVM.coneFoot, OAI.RVM.prefixField,
          OAI.RVM.prefixCurve, zX, mk_receiverCurve, s_sol]
        rw [OAI.RVM.prefixClamp_eq huT, OAI.RVM.prefixClamp_eq htT,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hu.2),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring)).trans ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ =>
      setLIntegral_congr_fun measurableSet_Icc fun u _ => lintegral_congr fun n => ?_
    have hc_a : (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) ↔
      ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) := by tauto
    exact chi_bin_congr hc_a rfl
  · have hP_g : (k ∈ {k | k ∈ OAI.RVM.centralIndexSector P ∧ (k 1 ≤ k 2 + 14 ∨ k ∉ sel ∧ k 1 ≤ k 0 + 6)}) ↔
        (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
          (k 1 ≤ k 2 + 14 ∨ k ∉ sel ∧ k 1 ≤ k 0 + 6)) := Iff.and hP_c Iff.rfl
    refine (repBin_weighted_cost_eq htp hTpos.le Z K hK_c (fun t ht => (hnog t ht).1)
      ha0 hbT hZ_bd k hP_g
      ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0 * ((2⁻¹ : ℝ) ^ k 1) ^ 2))
      (fun z => ENNReal.ofReal (z.1 - z.2.1) *
        ENNReal.ofReal (OAI.RVM.prefixConeGood s_sol T (fun t => (OAI.RVM.prefixCurve T zX t).1) z))
      hm_good
      (fun t u n => ENNReal.ofReal ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0 * ((2⁻¹ : ℝ) ^ k 1) ^ 2) *
        (t - u) * Γ (u, (Z t).1 - (t - u) • n.1) n.1))
      (fun t ht u hu n => by
        have htT : t ∈ Icc 0 T := ⟨ha0.trans ht.1, ht.2.trans hbT⟩
        have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans htT.2⟩
        dsimp only [OAI.RVM.prefixConeGood, OAI.RVM.goodField, OAI.RVM.prefixField,
          OAI.RVM.prefixCurve, zX, mk_receiverCurve, s_sol, Γ]
        rw [OAI.RVM.prefixClamp_eq huT, OAI.RVM.prefixClamp_eq htT, OAI.RVM.dot_eq_inner, rvm_cross_eq,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hu.2),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring)).trans ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    refine lintegral_congr fun n => ?_
    have ha_eq : (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) ↔
      ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) := by tauto
    exact chi_nested_congr ha_eq rfl rfl
  · have hcent_one : S_cent k = (OAI.RVM.centralIndexSector P).indicator
        (fun k => ENNReal.ofReal 1 * ∫⁻ z : OAI.RVM.ConeCoordinate,
          (1 : ℝ≥0∞) * OAI.RVM.physicalBinDensity s_sol
            (fun t => (OAI.RVM.prefixCurve T zX t).1) (fun t => (OAI.RVM.prefixCurve T zX t).2)
            (OAI.RVM.representativeClosedBin T w k) z.1 z.2.1 z.2.2
          ∂OAI.RVM.physicalBinMeasure (fun t => (OAI.RVM.prefixCurve T zX t).2)
            (OAI.RVM.representativeClosedBin T w k) (Icc a b)) k := by
      dsimp only [S_cent, OAI.RVM.representativeCentralCost]
      simp only [ENNReal.ofReal_one, one_mul]
    rw [hcent_one]
    refine (repBin_weighted_cost_eq htp hTpos.le Z K hK_c (fun t ht => (hnog t ht).1)
      ha0 hbT hZ_bd k hP_c 1 (fun _ => 1) measurable_const (fun _ _ _ => 1)
      (fun _ _ _ _ _ => by simp)).trans ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ =>
      setLIntegral_congr_fun measurableSet_Icc fun u _ => lintegral_congr fun n => ?_
    have hc_a : (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) ↔
      ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) := by tauto
    exact chi_bin_congr hc_a rfl
  · have hP_s : (k ∈ OAI.RVM.bulkSpatialBoundary P 1 1 w 1) ↔
        (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
          (k 1 ≤ k 2 + 14 ∨ k ∉ sel ∧ ∃ j ∈ sel, ∀ i, j i ≤ k i + 2 ∧ k i ≤ j i + 2)) := by
      simp only [OAI.RVM.bulkSpatialBoundary, OAI.RVM.representativeSpatialTransition,
        OAI.RVM.representativeSelected, Set.mem_setOf_eq]
      rw [hP_c, ← nat_le_add_fourteen_iff]; rfl
    have hspat_one : S_spat k = (OAI.RVM.bulkSpatialBoundary P 1 1 w 1).indicator
        (fun k => ENNReal.ofReal ((2⁻¹ : ℝ) ^ k 2 / (2⁻¹ : ℝ) ^ k 1) *
          ∫⁻ z : OAI.RVM.ConeCoordinate, (1 : ℝ≥0∞) * OAI.RVM.physicalBinDensity s_sol
            (fun t => (OAI.RVM.prefixCurve T zX t).1) (fun t => (OAI.RVM.prefixCurve T zX t).2)
            (OAI.RVM.representativeClosedBin T w k) z.1 z.2.1 z.2.2
          ∂OAI.RVM.physicalBinMeasure (fun t => (OAI.RVM.prefixCurve T zX t).2)
            (OAI.RVM.representativeClosedBin T w k) (Icc a b)) k := by
      dsimp only [S_spat, OAI.RVM.representativeSpatialCost,
        OAI.RVM.representativeCentralCost, OAI.RVM.cappedRepresentative]
      simp only [one_mul]
    rw [hspat_one]
    refine (repBin_weighted_cost_eq htp hTpos.le Z K hK_c (fun t ht => (hnog t ht).1)
      ha0 hbT hZ_bd k hP_s ((2⁻¹ : ℝ) ^ k 2 / (2⁻¹ : ℝ) ^ k 1)
      (fun _ => 1) measurable_const
      (fun _ _ _ => ENNReal.ofReal ((2⁻¹ : ℝ) ^ k 2 / (2⁻¹ : ℝ) ^ k 1))
      (fun _ _ _ _ _ => by simp)).trans ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    refine lintegral_congr fun n => ?_
    have ha_eq : (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) ↔
      ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) := by tauto
    exact chi_nested_congr ha_eq rfl rfl
  · have hP_tr : (k ∈ {k | k ∈ OAI.RVM.representativeSmallSector P ∧
        OAI.RVM.representativeSelected P 1 1 w 1 k}) ↔
        ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧ (k 1 ≤ k 0 + 6 ∧ k ∈ sel) := by
      simp only [Set.mem_setOf_eq, OAI.RVM.representativeSelected]
      rw [smallSector_iff_central_and_le, hP_c]; tauto
    refine (repBin_tw_add_rc_eq F hep hTpos.le Z K hK_c (fun t ht => (hnog t ht).1)
      ha0 hbT hI0 (zero_lt_one.trans_le hw1) hD hZ_bd k hP_tr).trans ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    refine setLIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    refine lintegral_congr fun n => ?_
    have ha_eq : (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) ↔
      ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧
        (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
        1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
          Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) := by tauto
    exact chi_bin_congr ha_eq rfl

end
end OMA.Leaf_H4_H2

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := OMA.Leaf_H4_H2.leaf_main
