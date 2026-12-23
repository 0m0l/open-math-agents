import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
lemma PhaseFlowOn.branchDirection_norm {E B : Field} {T s : ℝ} (F : PhaseFlowOn E B T)
    (zX : ReceiverCurve T) (zY : Phase) (hs : s ∈ branchDomain F.flow zX zY T)
    (hne : (zX s).1 ≠ (F.flow zY s).1) :
    ‖branchDirection F.flow zX zY T s‖ = 1 := by
  have ht := (F.branch_time_mem zX zY hs hne).1
  have hr := (F.branch_spec zX zY hs).2
  dsimp only [branchDirection]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (sub_pos.mpr ht)),← hr]
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht))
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
lemma PhaseFlowOn.measurable_arrival_zero {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T)
    (zX : ReceiverCurve T):Measurable ((arrivalDomain F.flow zX T).indicator (arrivalTime F.flow zX T)):=by
  classical
  exact (show ContinuousOn _ (arrivalDomain F.flow zX T) from
    fun _ hp=>(F.arrivalTime_continuousAt zX hp).continuousWithinAt).measurable_piecewise
      continuousOn_const (F.isOpen_arrivalDomain zX).measurableSet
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
def momentumDirection (v:Vec):Vec:=‖v‖⁻¹ • v
lemma momentumDirection_norm {v:Vec} (hv:v ≠ 0) : ‖momentumDirection v‖=1:=by
  simp [momentumDirection,norm_smul,norm_ne_zero_iff.mpr hv]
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
lemma angularMultiplier_derivative_bound (w:ℝ) (v K h:Vec) (hv:v ≠ 0) :
    ‖(-w/‖v‖^2) •
        (dot (momentumDirection v) K • transverseProjection v h +
         dot (momentumDirection v) h • transverseProjection v K +
         dot (transverseProjection v K) h • momentumDirection v)‖ ≤
      3*|w|/‖v‖^2*‖K‖*‖h‖:=by
  have hξ:=momentumDirection_norm hv
  have ha : |dot (momentumDirection v) K| ≤ ‖K‖:=by simpa only [hξ,one_mul] using abs_dot_le (momentumDirection v) K
  have hb : |dot (momentumDirection v) h| ≤ ‖h‖:=by simpa only [hξ,one_mul] using abs_dot_le (momentumDirection v) h
  have hc : |dot (transverseProjection v K) h| ≤ ‖K‖*‖h‖ :=
    (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right (transverseProjection_norm _ _) (norm_nonneg _))
  have hsum : ‖dot (momentumDirection v) K • transverseProjection v h +
         dot (momentumDirection v) h • transverseProjection v K +
         dot (transverseProjection v K) h • momentumDirection v‖ ≤ 3*‖K‖*‖h‖:=by
    calc
      _ ≤ ‖dot (momentumDirection v) K • transverseProjection v h‖ +
          ‖dot (momentumDirection v) h • transverseProjection v K‖ +
          ‖dot (transverseProjection v K) h • momentumDirection v‖:=norm_add₃_le
      _ ≤ ‖K‖*‖h‖+‖h‖*‖K‖+‖K‖*‖h‖:=by
        simp only [norm_smul,Real.norm_eq_abs,hξ,mul_one]
        exact add_le_add (add_le_add (mul_le_mul ha (transverseProjection_norm _ _) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hb (transverseProjection_norm _ _) (norm_nonneg _) (norm_nonneg _))) hc
      _ = _:=by ring
  rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_sq]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)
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
lemma angularDerivativeCLM_norm_le (w:ℝ) (v K:Vec) (hv:v≠0) :
    ‖angularDerivativeCLM w v K‖≤3*|w|/‖v‖^2*‖K‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro h
  rw [angularDerivativeCLM_apply]
  exact angularMultiplier_derivative_bound w v K h hv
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
def actualLabelPrimitive (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Phase→Vec :=
  (labelBranchDomain α zX T).indicator (fun p=>s.f (0,p.2) •
    retardedPrimitive (branchTime α zX p.2 T p.1-p.1)
      (velocity (zX (branchTime α zX p.2 T p.1)).2) (velocity (α p.2 p.1).2)
      (branchDirection α zX p.2 T p.1))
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
def clippedRamp (a ℓ t:ℝ):ℝ:=min 1 (max 0 ((t-a)/ℓ))
def directionWeight (a b ℓ t:ℝ):ℝ:=clippedRamp a ℓ t-clippedRamp (b-ℓ) ℓ t
lemma clippedRamp_lipschitz (a ℓ : ℝ):LipschitzWith ‖ℓ⁻¹‖₊ (clippedRamp a ℓ):=by
  have h:LipschitzWith ‖ℓ⁻¹‖₊ (fun t:ℝ=>(t-a)/ℓ):=by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simp only [Real.dist_eq,coe_nnnorm,Real.norm_eq_abs]
    rw [←sub_div,sub_sub_sub_cancel_right,abs_div]
    simp only [div_eq_mul_inv,abs_inv]
    exact le_of_eq (mul_comm _ _)
  exact (h.const_max 0).const_min 1
lemma clippedRamp_of_le {a ℓ t:ℝ} (hℓ : 0<ℓ) (ht:t≤ a):clippedRamp a ℓ t=0:=by
  rw [clippedRamp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hℓ.le)]
  norm_num
lemma clippedRamp_of_ge {a ℓ t:ℝ} (hℓ : 0<ℓ) (ht:a+ℓ≤ t):clippedRamp a ℓ t=1:=by
  have h:1≤(t-a)/ℓ:=(le_div_iff₀ hℓ).mpr (by linarith)
  rw [clippedRamp,min_eq_left (le_trans h (le_max_right _ _))]
lemma clippedRamp_of_between {a ℓ t:ℝ} (hℓ : 0<ℓ) (ht:t∈Icc a (a+ℓ)):clippedRamp a ℓ t=(t-a)/ℓ:=by
  have h0:0≤(t-a)/ℓ:=div_nonneg (sub_nonneg.mpr ht.1) hℓ.le
  have h1:(t-a)/ℓ≤1:=(div_le_iff₀ hℓ).mpr (by linarith [ht.2])
  rw [clippedRamp,max_eq_right h0,min_eq_right h1]
lemma directionWeight_lipschitz (a b ℓ : ℝ):LipschitzWith (‖ℓ⁻¹‖₊+‖ℓ⁻¹‖₊) (directionWeight a b ℓ) :=
  (clippedRamp_lipschitz a ℓ).sub (clippedRamp_lipschitz (b-ℓ) ℓ)
lemma directionWeight_left {a b ℓ t:ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a)
    (ht:t∈Icc a (a+ℓ)):directionWeight a b ℓ t=(t-a)/ℓ:=by
  rw [directionWeight,clippedRamp_of_between hℓ ht,clippedRamp_of_le hℓ (by linarith [ht.2]),sub_zero]
lemma directionWeight_middle {a b ℓ t:ℝ} (hℓ : 0<ℓ) (_hab:2*ℓ≤ b-a)
    (ht:t∈Icc (a+ℓ) (b-ℓ)):directionWeight a b ℓ t=1:=by
  rw [directionWeight,clippedRamp_of_ge hℓ ht.1,clippedRamp_of_le hℓ ht.2,sub_zero]
lemma directionWeight_right {a b ℓ t:ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a)
    (ht:t∈Icc (b-ℓ) b):directionWeight a b ℓ t=(b-t)/ℓ:=by
  rw [directionWeight,clippedRamp_of_ge hℓ (by linarith [ht.1]),
    clippedRamp_of_between hℓ (by simpa only [sub_add_cancel] using ht)]
  field_simp
  ring
lemma directionWeight_endpoints {a b ℓ : ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a):directionWeight a b ℓ a=0 ∧ directionWeight a b ℓ b=0:=by
  constructor
  · rw [directionWeight_left hℓ hab ⟨le_rfl,by linarith⟩,sub_self,zero_div]
  · rw [directionWeight_right hℓ hab ⟨by linarith,le_rfl⟩,sub_self,zero_div]
lemma directionWeight_bounds {a b ℓ t:ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a):0≤ directionWeight a b ℓ t ∧ directionWeight a b ℓ t≤1:=by
  have hmon:clippedRamp (b-ℓ) ℓ t≤ clippedRamp a ℓ t:=by
    apply min_le_min le_rfl
    apply max_le_max le_rfl
    exact div_le_div_of_nonneg_right (by linarith) hℓ.le
  have h0 (c:ℝ):0≤ clippedRamp c ℓ t:=le_min (by norm_num) (le_max_left _ _)
  have h1 (c:ℝ):clippedRamp c ℓ t≤1:=min_le_left _ _
  unfold directionWeight
  constructor
  · exact sub_nonneg.mpr hmon
  · linarith [h0 (b-ℓ),h1 a]
lemma directionWeight_deriv_left {a b ℓ t:ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a)
    (ht:t∈Ioo a (a+ℓ)):deriv (directionWeight a b ℓ) t=ℓ⁻¹:=by
  have he:directionWeight a b ℓ =ᶠ[𝓝 t] (fun u=>(u-a)/ℓ):=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact directionWeight_left hℓ hab (Ioo_subset_Icc_self hu)
  have hd:=(((hasDerivAt_id t).sub_const a).div_const ℓ).congr_of_eventuallyEq he
  simpa only [one_div] using hd.deriv
lemma directionWeight_deriv_middle {a b ℓ t:ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a)
    (ht:t∈Ioo (a+ℓ) (b-ℓ)):deriv (directionWeight a b ℓ) t=0:=by
  have he:directionWeight a b ℓ =ᶠ[𝓝 t] (fun _=>1):=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact directionWeight_middle hℓ hab (Ioo_subset_Icc_self hu)
  exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq he).deriv
lemma directionWeight_deriv_right {a b ℓ t:ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a)
    (ht:t∈Ioo (b-ℓ) b):deriv (directionWeight a b ℓ) t= -ℓ⁻¹:=by
  have he:directionWeight a b ℓ =ᶠ[𝓝 t] (fun u=>(b-u)/ℓ):=by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact directionWeight_right hℓ hab (Ioo_subset_Icc_self hu)
  have hd:=(((hasDerivAt_id t).const_sub b).div_const ℓ).congr_of_eventuallyEq he
  simpa only [neg_div,one_div] using hd.deriv
lemma directionWeight_total_variation {a b ℓ : ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a):(∫t in a..b,|deriv (directionWeight a b ℓ) t|)=2:=by
  have hab' : a≤ b:=by linarith
  have hL:a≤ a+ℓ:=by linarith
  have hC:a+ℓ≤ b-ℓ:=by linarith
  have hR:b-ℓ≤ b:=by linarith
  have hψ:=(directionWeight_lipschitz a b ℓ).lipschitzOnWith (s:=uIcc a b) |>.absolutelyContinuousOnInterval
  have hi:IntervalIntegrable (fun t=>|deriv (directionWeight a b ℓ) t|) volume a b :=
    hψ.intervalIntegrable_deriv.norm
  have hiL:=hi.mono_set (show uIcc a (a+ℓ)⊆uIcc a b by
    rw [uIcc_of_le hL,uIcc_of_le hab']; exact Icc_subset_Icc le_rfl (hC.trans hR))
  have hiC:=hi.mono_set (show uIcc (a+ℓ) (b-ℓ)⊆uIcc a b by
    rw [uIcc_of_le hC,uIcc_of_le hab']; exact Icc_subset_Icc hL hR)
  have hiR:=hi.mono_set (show uIcc (b-ℓ) b⊆uIcc a b by
    rw [uIcc_of_le hR,uIcc_of_le hab']; exact Icc_subset_Icc (hL.trans hC) le_rfl)
  have eL:(∫t in a..a+ℓ,|deriv (directionWeight a b ℓ) t|)=1:=by
    calc
      _ = ∫t in a..a+ℓ,ℓ⁻¹:=by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        dsimp only
        rw [directionWeight_deriv_left hℓ hab (by simpa only [uIoo_of_le hL] using ht),
          abs_of_pos (inv_pos.mpr hℓ)]
      _ = 1:=by rw [intervalIntegral.integral_const]; simp [hℓ.ne']
  have eR:(∫t in b-ℓ..b,|deriv (directionWeight a b ℓ) t|)=1:=by
    calc
      _ = ∫t in b-ℓ..b,ℓ⁻¹:=by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        dsimp only
        rw [directionWeight_deriv_right hℓ hab (by simpa only [uIoo_of_le hR] using ht),
          abs_neg,abs_of_pos (inv_pos.mpr hℓ)]
      _ = 1:=by rw [intervalIntegral.integral_const]; simp [hℓ.ne']
  have eC:(∫t in a+ℓ..b-ℓ,|deriv (directionWeight a b ℓ) t|)=0:=by
    rw [←intervalIntegral.integral_zero (a:=a+ℓ) (b:=b-ℓ)]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [directionWeight_deriv_middle hℓ hab (by simpa only [uIoo_of_le hC] using ht),abs_zero]
  rw [←intervalIntegral.integral_add_adjacent_intervals hiL (hiC.trans hiR),
    ←intervalIntegral.integral_add_adjacent_intervals hiC hiR,eL,eC,eR]
  norm_num
abbrev CutoffState:=ℝ × Vec × Vec × Vec
def stateCutoff (T:ℝ) (Q:Set (Fin 4→ℕ)) (z:CutoffState):ℝ :=
  selectedDyadicCutoff Q (physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2)
def labelReceiverTime (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ):ℝ×Phase→ℝ :=
  (labelBranchDomain α zX T).indicator (fun p=>branchTime α zX p.2 T p.1)
lemma PhaseFlowOn.labelReceiverTime_measurable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):Measurable (labelReceiverTime F.flow zX T):=by
  classical
  apply ContinuousOn.measurable_piecewise _ continuousOn_const (F.isOpen_jointBranchDomain zX).measurableSet
  intro p hp
  exact (F.joint_branch_continuousAt zX hp).continuousWithinAt
def labelSelectedCutoff (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)):ℝ×Phase→ℝ :=
  (jointBranchDomain α zX T).indicator
    (fun p=>selectedDyadicCutoff Q (actualCutoffCoordinates α T zX p.2 p.1))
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
def labelWeight (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (ψ : ℝ→ℝ) (p:ℝ×Phase):ℝ :=
  ψ (labelReceiverTime α zX T p)*labelSelectedCutoff α zX T Q p
def arrivalReceiverTime (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ) (p:ℝ×Phase):ℝ :=
  (arrivalDomain α zX T).indicator (arrivalTime α zX T) (p.1,p.2.1)
lemma PhaseFlowOn.arrivalReceiverTime_measurable {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):Measurable (arrivalReceiverTime F.flow zX T) :=
  (F.measurable_arrival_zero zX).comp (measurable_fst.prodMk measurable_snd.fst)
lemma PhaseFlowOn.arrivalReceiverTime_polar {E B:Field} {T σ r:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (hσ : σ∈Ioo 0 T)
    (hr:r∈Ioo 0 (T-σ)) (n:Sphere) (v:Vec):arrivalReceiverTime F.flow zX T (σ,((zX (σ+r)).1-r • n.1,v))=σ+r:=by
  classical
  rw [arrivalReceiverTime,indicator_of_mem (F.arrival_polar_mem zX hσ hr n:(σ,((zX (σ+r)).1-r • n.1,v))∈arrivalPhaseDomain F.flow zX T),
    F.arrival_polar_time zX hσ hr n]
lemma PhaseFlowOn.lintegral_weighted_labelConeKernel {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T))
    {b:ℝ→ℝ} (hb:Measurable b):(∫⁻p:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T p))*ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻σ in Ioo (0:ℝ) T,∫⁻z:Phase,
        ENNReal.ofReal (b (arrivalReceiverTime F.flow zX T (σ,z)))*ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖:=by
  classical
  let g:ℝ×Phase→ENNReal:=fun p=>ENNReal.ofReal (b (arrivalReceiverTime F.flow zX T p))*ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A p‖
  have hg:Measurable g:=(hb.comp (F.arrivalReceiverTime_measurable zX)).ennreal_ofReal.mul
    (F.measurable_arrivalConeKernel hs zX hA).norm.ennreal_ofReal
  have he:(fun p=>ENNReal.ofReal (b (labelReceiverTime F.flow zX T p))*ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      phaseTimePullback F.flow T g:=by
    funext p
    by_cases hp:p∈labelBranchDomain F.flow zX T
    · have ha:=(labelBranchDomain_iff _ _ _ _).mp hp
      have ht:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase):=⟨hp.1.1,mem_univ _⟩
      have ha' : (p.1,(F.flow p.2 p.1).1)∈arrivalDomain F.flow zX T:=ha
      rw [F.labelConeKernel_eq_pullback hs zX]
      simp only [phaseTimePullback,indicator_of_mem ht,g,labelReceiverTime,indicator_of_mem hp,
        arrivalReceiverTime,indicator_of_mem ha',F.arrivalTime_flow_eq_branchTime zX p.2 hp]
    · have ha:=mt (labelBranchDomain_iff _ _ _ _).mpr hp
      rw [labelConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero,mul_zero]
      by_cases ht:p∈Ioo (0:ℝ) T ×ˢ (univ:Set Phase)
      · simp only [phaseTimePullback,indicator_of_mem ht,g,arrivalConeKernel,indicator_of_notMem ha,
          norm_zero,ENNReal.ofReal_zero,mul_zero]
      · simp only [phaseTimePullback,indicator_of_notMem ht]
  rw [he,F.lintegral_phaseTimePullback hg]
  change (∫⁻p,g p ∂((volume:Measure ℝ).prod (volume:Measure Phase)).restrict (Ioo 0 T ×ˢ univ))=_
  rw [←Measure.restrict_prod_eq_prod_univ]
  exact lintegral_prod _ hg.aemeasurable
lemma PhaseFlowOn.arrivalConeKernel_polar_weighted_norm {s:Solution} {T σ : ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T))
    (hσ : σ∈Ioo 0 T) {b:ℝ→ℝ} (hb:Measurable b):(∫⁻z:Phase,ENNReal.ofReal (b (arrivalReceiverTime F.flow zX T (σ,z)))*ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖)=
      ∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),
        ENNReal.ofReal (b (σ+r))*ENNReal.ofReal (1-dot n.1 (velocity (zX (σ+r)).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX (σ+r)).1-r • n.1,v)) •
          A ((σ+r,σ),(n.1,((zX (σ+r)).1-r • n.1,v)))‖ ∂volume ∂volume ∂sphereMeasure:=by
  classical
  let g:Vec→ENNReal:=fun y=>∫⁻v:Vec,ENNReal.ofReal (b (arrivalReceiverTime F.flow zX T (σ,(y,v))))*ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,(y,v))‖
  have hm:Measurable (fun z:Phase=>ENNReal.ofReal (b (arrivalReceiverTime F.flow zX T (σ,z)))*ENNReal.ofReal ‖arrivalConeKernel s F.flow zX T A (σ,z)‖) :=
    (hb.comp ((F.arrivalReceiverTime_measurable zX).comp (measurable_const.prodMk measurable_id))).ennreal_ofReal.mul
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
        simp only [arrivalConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero,Pi.zero_apply,mul_zero]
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
        ←lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      apply lintegral_congr
      intro v
      have hp:(σ,((zX (σ+r)).1-r • n.1,v))∈arrivalPhaseDomain F.flow zX T :=
        F.arrival_polar_mem zX hσ hr n
      rw [F.arrivalReceiverTime_polar zX hσ hr n v,arrivalConeKernel,indicator_of_mem hp,F.arrival_polar_radius zX hσ hr n]
      simp only [arrivalKernelState,F.arrival_polar_time zX hσ hr n,F.arrival_polar_direction zX hσ hr n,
        norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (r⁻¹))]
      rw [ENNReal.ofReal_mul (sq_nonneg (r⁻¹))]
      calc
        _ = ENNReal.ofReal (b (σ+r))*((ENNReal.ofReal (r^2*(1-dot n.1 (velocity (zX (σ+r)).2)))*ENNReal.ofReal (r⁻¹^2))*
            ENNReal.ofReal ‖s.f (σ,((zX (σ+r)).1-r • n.1,v)) •
              A ((σ+r,σ),(n.1,((zX (σ+r)).1-r • n.1,v)))‖):=by simp only [norm_smul,Real.norm_eq_abs]; ac_rfl
        _ = _:=by
          rw [←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg r) hd),he]
          simp only [norm_smul,Real.norm_eq_abs]
          ac_rfl
lemma PhaseFlowOn.labelConeKernel_polar_weighted_norm {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T))
    {b:ℝ→ℝ} (hb:Measurable b):(∫⁻p:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T p))*ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻σ in Ioo (0:ℝ) T,∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),
        ENNReal.ofReal (b (σ+r))*ENNReal.ofReal (1-dot n.1 (velocity (zX (σ+r)).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX (σ+r)).1-r • n.1,v)) •
          A ((σ+r,σ),(n.1,((zX (σ+r)).1-r • n.1,v)))‖ ∂volume ∂volume ∂sphereMeasure:=by
  rw [F.lintegral_weighted_labelConeKernel hs zX hA hb]
  exact setLIntegral_congr_fun measurableSet_Ioo (fun σ hσ=>F.arrivalConeKernel_polar_weighted_norm hs zX hA hσ hb)
lemma PhaseFlowOn.labelConeKernel_triangle_weighted_norm {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelDomain T))
    {b:ℝ→ℝ} (hb:Measurable b):(∫⁻p:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T p))*ENNReal.ofReal ‖labelConeKernel s F.flow zX T A p‖)=
      ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (b t)*ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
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
    ENNReal.ofReal (b p.1)*ENNReal.ofReal (1-dot p.2.2.1 (velocity (X p.1).2))*
      ∫⁻v:Vec,ENNReal.ofReal ‖s.f ((S (p,v)).1.2,(S (p,v)).2.2) • A (S (p,v))‖
  have hD:Continuous (fun p:ℝ×ℝ×Sphere=>1-dot p.2.2.1 (velocity (X p.1).2)):=by
    simp only [dot_eq_inner]
    exact continuous_const.sub ((continuous_subtype_val.comp continuous_snd.snd).inner
      ((contDiff_velocity (k:=1)).continuous.comp (hX.comp continuous_fst).snd))
  have hf:Measurable f:=((hb.comp measurable_fst).ennreal_ofReal.mul hD.measurable.ennreal_ofReal).mul
    ((hSf.smul hSA).norm.measurable.ennreal_ofReal.lintegral_prod_right')
  have he:∀t∈Icc 0 T,∀σ∈Icc 0 T,∀n:Sphere,
      f (t,σ,n)=ENNReal.ofReal (b t)*ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
        ∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
          A ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖:=by
    intro t ht σ hσ n
    simp only [f,S,X,prefixCurve,prefixClamp_eq ht,prefixClamp_eq hσ]
  rw [F.labelConeKernel_polar_weighted_norm hs zX hA hb]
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
lemma moving_projector_small_kernel {w f r θ φ : ℝ} {v u n K:Vec}
    (hf:0≤ f) (hr:0<r) (hv:v≠0) (hn : ‖n‖=1)
    (hθ : 0≤θ) (hφ : 0<φ) (hφ1 : φ≤1)
    (hD : φ^2/2≤1-dot n (velocity v)) (hun : ‖u-n‖≤4*θ)
    (he : |(1-dot (velocity v) u)-(1-dot n (velocity v))|≤24*φ*θ) :
    ‖(f/r) • angularDerivativeCLM w v K (signedPrimitive (velocity v) u n)‖ ≤
      156*f*|w| *θ*‖K‖/(r*‖v‖^2*φ):=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hf hr.le)]
  calc
    _ ≤ (f/r)*(‖angularDerivativeCLM w v K‖*‖signedPrimitive (velocity v) u n‖):=by
      gcongr
      exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ (f/r)*((3*|w|/‖v‖^2*‖K‖)*(52*θ/φ)):=by
      gcongr
      · exact angularDerivativeCLM_norm_le w v K hv
      · exact small_primitive_norm hn hθ hφ hφ1 hD hun he
    _ = _:=by ring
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
lemma moving_projector_highband_kernel {w f r θ φ : ℝ} {v u n K:Vec}
    (hw:0<w) (hv:w/16≤‖v‖) (hf:0≤ f) (hr:0<r) (hn : ‖n‖=1)
    (hθ : 0≤θ) (hφ : 0<φ) (hφ1 : φ≤1) (hD : φ^2/2≤1-dot n (velocity v))
    (hun : ‖u-n‖≤4*θ)
    (he : |(1-dot (velocity v) u)-(1-dot n (velocity v))|≤24*φ*θ) :
    ‖(f/r) • angularDerivativeCLM w v K (signedPrimitive (velocity v) u n)‖≤
      (39936*θ/(w*φ))*‖K‖*(f/r):=by
  have hvp:0<‖v‖:=(div_pos hw (by norm_num:(0:ℝ)<16)).trans_le hv
  have hrho:w/‖v‖^2≤256/w:=by
    apply (div_le_div_iff₀ (sq_pos_of_pos hvp) hw).mpr
    nlinarith [sq_nonneg (‖v‖-w/16)]
  calc
    _ ≤ 156*f*|w| *θ*‖K‖/(r*‖v‖^2*φ):=moving_projector_small_kernel hf hr
      (norm_pos_iff.mp hvp) hn hθ hφ hφ1 hD hun he
    _ = (156*θ/φ*‖K‖*(f/r))*(w/‖v‖^2):=by rw [abs_of_pos hw]; ring
    _ ≤ (156*θ/φ*‖K‖*(f/r))*(256/w):=by gcongr
    _ = _:=by ring
def physicalProjectedPrimitiveDensity (s:Solution) (X V:ℝ→Vec)
    (B:ClosedConeBin) (w:ℝ) (z:ConeCoordinate):ℝ≥0∞ :=
  ENNReal.ofReal ((z.1-z.2.1)^2) *
    ∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
      ENNReal.ofReal ‖(s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))/(z.1-z.2.1)) •
        angularMultiplierCLM w (V z.1) (signedPrimitive (velocity (V z.1)) (velocity v) z.2.2.1)‖
lemma physicalProjectedPrimitiveDensity_bound {s:Solution} {X V:ℝ→Vec}
    {B:ClosedConeBin} {w θ φ : ℝ} {z:ConeCoordinate}
    (hw:0<w) (hv:w/16≤‖V z.1‖) (hr:0<z.1-z.2.1)
    (hθ : 0≤θ) (hφ : 0<φ) (hsmall : θ≤φ)
    (hd:B.dmax≤8*θ^2) (hDlo : φ^2/2≤1-dot z.2.2.1 (velocity (V z.1)))
    (hDhi:1-dot z.2.2.1 (velocity (V z.1))≤8*φ^2)
    (hf:∀v,0 ≤ s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):physicalProjectedPrimitiveDensity s X V B w z≤
      ENNReal.ofReal (3136*θ)*ENNReal.ofReal (z.1-z.2.1)*
        physicalBinDensity s X V B z.1 z.2.1 z.2.2:=by
  have hhan : ‖velocity (V z.1)-z.2.2.1‖≤4*φ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one _).le (sphere_norm _).le (by positivity)
    rw [dot_comm]
    nlinarith
  have hpoint:∀v∈coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
      ENNReal.ofReal ‖(s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))/(z.1-z.2.1)) •
        angularMultiplierCLM w (V z.1) (signedPrimitive (velocity (V z.1)) (velocity v) z.2.2.1)‖≤
      ENNReal.ofReal (3136*θ/(z.1-z.2.1))*ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):=by
    intro v hvbin
    have hdv:1-dot z.2.2.1 (velocity v)≤8*θ^2:=hvbin.2.1.2.trans hd
    have hun : ‖velocity v-z.2.2.1‖≤4*θ:=by
      apply norm_sub_le_of_deficit (norm_velocity_lt_one v).le (sphere_norm _).le (by positivity)
      rw [dot_comm]
      nlinarith
    have he:=small_deficit_difference (sphere_norm z.2.2) hθ hφ.le hsmall
      (cone_denom_pos v z.2.2.1 (sphere_norm z.2.2)).le hdv hun hhan
    rw [←ENNReal.ofReal_mul (by positivity:0≤3136*θ/(z.1-z.2.1))]
    exact ENNReal.ofReal_le_ofReal (projected_primitive_highband_kernel hw hv (hf v) hr hθ hφ hDlo hun hhan he)
  unfold physicalProjectedPrimitiveDensity
  calc
    _ ≤ ENNReal.ofReal ((z.1-z.2.1)^2)*
        ∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
          ENNReal.ofReal (3136*θ/(z.1-z.2.1))*ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):=by
      apply mul_le_mul' le_rfl
      exact setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _) hpoint
    _ = _:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,
        ←ENNReal.ofReal_mul (sq_nonneg _)]
      have he:(z.1-z.2.1)^2*(3136*θ/(z.1-z.2.1))=(3136*θ)*(z.1-z.2.1):=by
        field_simp [hr.ne']
      rw [he,ENNReal.ofReal_mul (by positivity:0≤3136*θ)]
      rfl
lemma directionWeight_tsupport {a b ℓ : ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a):tsupport (directionWeight a b ℓ)⊆Icc a b:=by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  have he:directionWeight a b ℓ t=0:=by
    rcases not_and_or.mp hn with ht|ht
    all_goals rw [not_le] at ht
    · rw [directionWeight,clippedRamp_of_le hℓ ht.le,clippedRamp_of_le hℓ (by linarith),sub_self]
    · rw [directionWeight,clippedRamp_of_ge hℓ (by linarith),clippedRamp_of_ge hℓ (by linarith),sub_self]
  exact ht he
def physicalMovingProjectorDensity (s:Solution) (X V:ℝ→Vec)
    (B:ClosedConeBin) (w:ℝ) (K:ℝ→Vec) (z:ConeCoordinate):ℝ≥0∞ :=
  ENNReal.ofReal ((z.1-z.2.1)^2) *
    ∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
      ENNReal.ofReal ‖(s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))/(z.1-z.2.1)) •
        angularDerivativeCLM w (V z.1) (K z.1) (signedPrimitive (velocity (V z.1)) (velocity v) z.2.2.1)‖
lemma physicalMovingProjectorDensity_bound {s:Solution} {X V K:ℝ→Vec}
    {B:ClosedConeBin} {w θ φ : ℝ} {z:ConeCoordinate}
    (hw:0<w) (hv:w/16≤‖V z.1‖) (hr:0<z.1-z.2.1)
    (hθ : 0≤θ) (hφ : 0<φ) (hφ1 : φ≤1) (hsmall : θ≤φ)
    (hd:B.dmax≤8*θ^2) (hDlo : φ^2/2≤1-dot z.2.2.1 (velocity (V z.1)))
    (hDhi:1-dot z.2.2.1 (velocity (V z.1))≤8*φ^2)
    (hf:∀v,0 ≤ s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):physicalMovingProjectorDensity s X V B w K z≤
      ENNReal.ofReal (39936*θ/(w*φ)*‖K z.1‖)*ENNReal.ofReal (z.1-z.2.1)*
        physicalBinDensity s X V B z.1 z.2.1 z.2.2:=by
  have hhan : ‖velocity (V z.1)-z.2.2.1‖≤4*φ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one _).le (sphere_norm _).le (by positivity)
    rw [dot_comm]
    nlinarith
  have hpoint:∀v∈coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
      ENNReal.ofReal ‖(s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))/(z.1-z.2.1)) •
        angularDerivativeCLM w (V z.1) (K z.1) (signedPrimitive (velocity (V z.1)) (velocity v) z.2.2.1)‖≤
      ENNReal.ofReal (39936*θ/(w*φ)*‖K z.1‖/(z.1-z.2.1))*ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):=by
    intro v hvbin
    have hdv:1-dot z.2.2.1 (velocity v)≤8*θ^2:=hvbin.2.1.2.trans hd
    have hun : ‖velocity v-z.2.2.1‖≤4*θ:=by
      apply norm_sub_le_of_deficit (norm_velocity_lt_one v).le (sphere_norm _).le (by positivity)
      rw [dot_comm]
      nlinarith
    have he:=small_deficit_difference (sphere_norm z.2.2) hθ hφ.le hsmall
      (cone_denom_pos v z.2.2.1 (sphere_norm z.2.2)).le hdv hun hhan
    rw [←ENNReal.ofReal_mul (by positivity:0≤39936*θ/(w*φ)*‖K z.1‖/(z.1-z.2.1))]
    apply ENNReal.ofReal_le_ofReal
    convert moving_projector_highband_kernel hw hv (hf v) hr (sphere_norm z.2.2) hθ hφ hφ1 hDlo hun he using 1; ring
  unfold physicalMovingProjectorDensity
  calc
    _ ≤ ENNReal.ofReal ((z.1-z.2.1)^2)*
        ∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
          ENNReal.ofReal (39936*θ/(w*φ)*‖K z.1‖/(z.1-z.2.1))*ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):=by
      apply mul_le_mul' le_rfl
      exact setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _) hpoint
    _ = _:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,
        ←ENNReal.ofReal_mul (sq_nonneg _)]
      have he:(z.1-z.2.1)^2*(39936*θ/(w*φ)*‖K z.1‖/(z.1-z.2.1))=(39936*θ/(w*φ)*‖K z.1‖)*(z.1-z.2.1):=by
        field_simp [hr.ne']
      rw [he,ENNReal.ofReal_mul (by positivity:0≤39936*θ/(w*φ)*‖K z.1‖)]
      rfl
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
lemma selected_projected_coefficient {C p θ φ h r R:ℝ}
    (hC:0≤ C) (hp:0≤ p) (hθ : 0≤θ) (hh:0≤ h)
    (hsel:p*θ*Real.sqrt h≤1) (hR:0≤ R) (hwidth:r≤ R)
    (hhi:R≤2*h) (hw:R-r≤2*h):C*(p*θ)^3*φ^2*R*(R-r)≤4*C*Real.sqrt h*φ^2:=by
  have h:=mul_le_mul_of_nonneg_left (selected_radial_width (mul_nonneg hp hθ) hh hsel hR hwidth hhi hw)
    (mul_nonneg hC (sq_nonneg φ))
  convert h using 1 <;> first | rfl | ring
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
lemma dyadicMultiFactor_le_one {ι : Type*} [Fintype ι] (k : ι→ℕ) (x : ι→ℝ):dyadicMultiFactor k x≤1 :=
  Finset.prod_le_one (fun i _=>dyadicFactor_nonneg (k i) (x i))
    (fun i _=>dyadicFactor_le_one (k i) (x i))
def coneDyadicFactor (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ) (k:Fin 4→ℕ)
    (p:ConeKernelState):ℝ :=
  dyadicMultiFactor k (physicalCutoffCoordinates T (p.1.1-p.1.2) p.2.1 p.2.2.2 (zX p.1.1).2)
lemma PhaseFlowOn.coneDyadicFactor_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (k:Fin 4→ℕ):ContinuousOn (coneDyadicFactor F.flow zX T k) (coneKernelDomain T):=by
  have hV:ContinuousOn (fun p:ConeKernelState=>(zX p.1.1).2) (coneKernelDomain T) :=
    ((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd
  have hv:Continuous (fun p:ConeKernelState=>p.2.2.2):=continuous_snd.snd.snd
  have hn:Continuous (fun p:ConeKernelState=>p.2.1):=continuous_snd.fst
  have hu:=(contDiff_velocity (k:=1)).continuous.comp hv
  have ha:=(contDiff_velocity (k:=1)).continuous.comp_continuousOn hV
  have hq:=(contDiff_q (k:=1)).continuous.comp hv
  have hc:∀i,ContinuousOn (fun p:ConeKernelState=>physicalCutoffCoordinates T (p.1.1-p.1.2)
      p.2.1 p.2.2.2 (zX p.1.1).2 i) (coneKernelDomain T):=by
    intro i
    fin_cases i
    · exact continuousOn_const.div hq.continuousOn (fun p _=>(q_pos p.2.2.2).ne')
    · exact ((continuousOn_const.sub (continuous_dot.comp_continuousOn
        (hn.continuousOn.prodMk hu.continuousOn))).div_const 2).sqrt
    · exact ((continuousOn_const.sub (continuous_dot.comp_continuousOn
        (hn.continuousOn.prodMk ha))).div_const 2).sqrt
    · exact (continuous_fst.fst.sub continuous_fst.snd).continuousOn.div_const _
  exact continuousOn_finsetProd Finset.univ (fun i _=>
    (contDiff_dyadicFactor (k i)).continuous.comp_continuousOn (hc i))
def projectedDyadicRateKernel (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (k:Fin 4→ℕ) (G:ℝ→Vec→L[ℝ]Vec) (p:ConeKernelState):Vec :=
  coneDyadicFactor α zX T k p • G p.1.1 (normalisedRatePrimitive α zX p)
lemma PhaseFlowOn.projectedDyadicRateKernel_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T) (k:Fin 4→ℕ)
    {G:ℝ→Vec→L[ℝ]Vec} (hG:Continuous G):ContinuousOn (projectedDyadicRateKernel F.flow zX T k G) (coneKernelDomain T) :=
  (F.coneDyadicFactor_continuousOn zX k).smul
    ((hG.comp continuous_fst.fst).continuousOn.clm_apply (F.normalisedRatePrimitive_continuousOn zX))
lemma normalisedRatePrimitive_flux_norm (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    {t σ c:ℝ} {n:Sphere} {v:Vec} (hσ : σ<t) (G:Vec→L[ℝ]Vec):(1-dot n.1 (velocity (zX t).2))*
      ‖c • G (normalisedRatePrimitive α zX ((t,σ),(n.1,((0:Vec),v))))‖ =
      (t-σ)*‖c • G (signedPrimitive (velocity (zX t).2) (velocity v) n.1)‖:=by
  have hd:=cone_denom_pos v n.1 (sphere_norm n)
  have hD:=cone_denom_pos (zX t).2 n.1 (sphere_norm n)
  have he:(1-dot n.1 (velocity v))/(1-dot n.1 (velocity (zX t).2))*
      ((t-σ)/(1-dot n.1 (velocity v)))=(t-σ)/(1-dot n.1 (velocity (zX t).2)):=by
    field_simp
  dsimp only [normalisedRatePrimitive,normalisedPrimitive]
  rw [smul_smul,he,map_smul,smul_comm c,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (sub_nonneg.mpr hσ.le) hD.le)]
  field_simp
lemma projectedDyadicRateKernel_flux_norm (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (T:ℝ)
    (k:Fin 4→ℕ) (G:ℝ→Vec→L[ℝ]Vec) {t σ c:ℝ} {n:Sphere} {y v:Vec} (hσ : σ<t):(1-dot n.1 (velocity (zX t).2))*
      ‖c • projectedDyadicRateKernel α zX T k G ((t,σ),(n.1,(y,v)))‖ =
      coneDyadicFactor α zX T k ((t,σ),(n.1,(y,v)))*(t-σ)*
        ‖c • G t (signedPrimitive (velocity (zX t).2) (velocity v) n.1)‖:=by
  have hχ : 0≤ coneDyadicFactor α zX T k ((t,σ),(n.1,(y,v))):=dyadicMultiFactor_nonneg _ _
  dsimp only [projectedDyadicRateKernel]
  rw [smul_comm c,norm_smul,Real.norm_eq_abs,abs_of_nonneg hχ]
  have he:=normalisedRatePrimitive_flux_norm α zX (c:=c) (n:=n) (v:=v) hσ (G t)
  change _ * (_ * ‖c • G t (normalisedRatePrimitive α zX ((t,σ),(n.1,((0:Vec),v))))‖) = _
  calc
    _ = coneDyadicFactor α zX T k ((t,σ),(n.1,(y,v))) *
        ((1-dot n.1 (velocity (zX t).2))*
          ‖c • G t (normalisedRatePrimitive α zX ((t,σ),(n.1,((0:Vec),v))))‖):=by ring
    _ = _:=by rw [he]; ring
def physicalDyadicPrimitiveDensity (s:Solution) (X V:ℝ→Vec) (T w:ℝ)
    (k:Fin 4→ℕ) (z:ConeCoordinate):ℝ≥0∞ :=
  ∫⁻v:Vec,ENNReal.ofReal (dyadicMultiFactor k
    (physicalCutoffCoordinates T (z.1-z.2.1) z.2.2.1 v (V z.1))*(z.1-z.2.1)*
      ‖s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v)) •
        angularMultiplierCLM w (V z.1) (signedPrimitive (velocity (V z.1)) (velocity v) z.2.2.1)‖)
lemma physicalPrimitive_radius_norm {c r:ℝ} (hr:0<r) (v:Vec):r*‖c • v‖=r^2*‖(c/r) • v‖:=by
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_of_pos hr]
  field_simp
lemma physicalDyadicPrimitiveDensity_le {s:Solution} {X V:ℝ→Vec} {T w t σ : ℝ}
    {k:Fin 4→ℕ} {J:Set ℝ} (ht:t∈J) (hσ : σ∈Icc 0 t) (hσt : σ<t)
    (hband:q (V t)∈Icc (w/8) (8*w)) (n:Sphere):physicalDyadicPrimitiveDensity s X V T w k (t,σ,n) ≤
      (physicalBinBase V (representativeClosedBin T w k) J).indicator
        (physicalProjectedPrimitiveDensity s X V (representativeClosedBin T w k) w) (t,σ,n):=by
  classical
  let B:=representativeClosedBin T w k
  let χ : Vec→ℝ:=fun v=>dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))
  let H:Vec→ℝ:=fun v=>‖s.f (σ,(X t-(t-σ) • n.1,v)) •
    angularMultiplierCLM w (V t) (signedPrimitive (velocity (V t)) (velocity v) n.1)‖
  have hp:∀v,ENNReal.ofReal (χ v*(t-σ)*H v) ≤
      (coneBinMomentumSet B n.1 (velocity (V t))).indicator
        (fun v=>ENNReal.ofReal ((t-σ)*H v)) v:=by
    intro v
    by_cases hχ : 0<χ v
    · have hv:=(physicalCutoff_positive_closedBin ht hσ hband hχ).2
      rw [indicator_of_mem hv]
      apply ENNReal.ofReal_le_ofReal
      have hm:=dyadicMultiFactor_le_one k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))
      have hrH:0≤(t-σ)*H v:=mul_nonneg (sub_nonneg.mpr hσt.le) (norm_nonneg _)
      have hm':=mul_le_mul_of_nonneg_right hm hrH
      dsimp [χ] at *
      nlinarith
    · have hz : χ v=0:=le_antisymm (le_of_not_gt hχ) (dyadicMultiFactor_nonneg _ _)
      simp only [hz,zero_mul,ENNReal.ofReal_zero]
      exact bot_le
  by_cases hbase:(t,σ,n)∈physicalBinBase V B J
  · rw [indicator_of_mem hbase]
    calc
      _ ≤ ∫⁻v,(coneBinMomentumSet B n.1 (velocity (V t))).indicator
          (fun v=>ENNReal.ofReal ((t-σ)*H v)) v:=lintegral_mono hp
      _ = ∫⁻v in coneBinMomentumSet B n.1 (velocity (V t)),ENNReal.ofReal ((t-σ)*H v) :=
        lintegral_indicator (measurableSet_coneBinMomentumSet _ _ _) _
      _ = _:=by
        simp only [H,physicalPrimitive_radius_norm (sub_pos.mpr hσt)]
        simp_rw [ENNReal.ofReal_mul (sq_nonneg (t-σ))]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem hbase]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro v
    have hχ : χ v=0:=by
      apply le_antisymm _ (dyadicMultiFactor_nonneg _ _)
      exact le_of_not_gt (fun h=>hbase (physicalCutoff_positive_closedBin ht hσ hband h).1)
    change ENNReal.ofReal (χ v*(t-σ)*H v)=0
    simp only [hχ,zero_mul,ENNReal.ofReal_zero]
lemma projectedDyadicRateKernel_polar_density (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (s:Solution) (T w:ℝ) (k:Fin 4→ℕ) {G:ℝ→Vec→L[ℝ]Vec} {t σ : ℝ}
    (hσt : σ<t) (hG:G t=angularMultiplierCLM w (zX t).2) (n:Sphere):ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
      (∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
        projectedDyadicRateKernel α zX T k G ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖)=
      physicalDyadicPrimitiveDensity s (fun t=>(zX t).1) (fun t=>(zX t).2) T w k (t,σ,n):=by
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [←ENNReal.ofReal_mul (cone_denom_pos _ _ (sphere_norm n)).le,
    projectedDyadicRateKernel_flux_norm α zX T k G hσt,hG]
  rfl
lemma physicalDyadicPrimitiveDensity_near_pointwise {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) {X V:ℝ→Vec} {J:Set ℝ} (hJT:J⊆Icc 0 T)
    {w C p θ φ t σ : ℝ} {k:Fin 4→ℕ}
    (hw:0<w) (_hC:0≤ C) (_hp:0≤ p) (hθ : 0≤θ) (hφ : 0<φ) (hsmall : θ≤φ)
    (hDlo : φ^2/2≤(representativeClosedBin T w k).Dmin)
    (hDhi:(representativeClosedBin T w k).Dmax≤8*φ^2)
    (hd:(representativeClosedBin T w k).dmax≤8*θ^2)
    (ht:t∈J) (hσ : σ∈Icc 0 t) (hσt : σ<t)
    (hband:q (V t)∈Icc (w/8) (8*w)) (hv:w/16≤‖V t‖)
    (hdensity:∀z∈physicalBinBase V (representativeClosedBin T w k) J,
      physicalBinDensity s X V (representativeClosedBin T w k) z.1 z.2.1 z.2.2≤
        ENNReal.ofReal (128*C*p^3*θ^2)) (n:Sphere):physicalDyadicPrimitiveDensity s X V T w k (t,σ,n)≤
      (physicalBinBase V (representativeClosedBin T w k) J).indicator
        (fun _=>ENNReal.ofReal (401408*C*(p*θ)^3*(representativeClosedBin T w k).rmax)) (t,σ,n):=by
  classical
  let B:=representativeClosedBin T w k
  have h:=physicalDyadicPrimitiveDensity_le ht hσ hσt hband n (s:=s) (X:=X) (k:=k) (T:=T)
  by_cases hz:(t,σ,n)∈physicalBinBase V B J
  · rw [indicator_of_mem hz] at h ⊢
    have hk:=physicalProjectedPrimitiveDensity_bound (s:=s) (X:=X) (z:=(t,σ,n))
      hw hv (sub_pos.mpr hσt) hθ hφ hsmall hd (hDlo.trans hz.2.2.2.2.1)
      (hz.2.2.2.2.2.trans hDhi)
      (fun v=>hs.nonnegative σ ⟨hσ.1,hσ.2.trans (hJT ht).2⟩ _)
    have hn:0≤ B.rmax:=(representativeClosedBin_radius_pos T w k).le.trans
      (hz.2.2.1.1.trans hz.2.2.1.2)
    have hden:=hdensity (t,σ,n) hz
    have hrad:ENNReal.ofReal (t-σ)≤ ENNReal.ofReal B.rmax :=
      ENNReal.ofReal_le_ofReal hz.2.2.1.2
    have hmul:ENNReal.ofReal (3136*θ)*ENNReal.ofReal (t-σ)≤
        ENNReal.ofReal (3136*θ)*ENNReal.ofReal B.rmax:=mul_le_mul' (a:=ENNReal.ofReal (3136*θ)) (b:=ENNReal.ofReal (3136*θ)) le_rfl hrad
    calc
      _ ≤ ENNReal.ofReal (3136*θ)*ENNReal.ofReal (t-σ)*
          physicalBinDensity s X V B t σ n:=h.trans hk
      _ ≤ ENNReal.ofReal (3136*θ)*ENNReal.ofReal B.rmax*ENNReal.ofReal (128*C*p^3*θ^2) :=
        mul_le_mul' hmul hden
      _ = _:=by
        rw [←ENNReal.ofReal_mul (by positivity:0≤3136*θ),
          ←ENNReal.ofReal_mul (mul_nonneg (by positivity) hn)]
        congr 1
        dsimp [B]
        ring
  · exact (h.trans (by rw [indicator_of_notMem hz,indicator_of_notMem hz]))
lemma physicalBin_triangle_weight_le {V:ℝ→Vec} (hV:Measurable V)
    (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) (T:ℝ)
    {g:ℝ→ℝ≥0∞} (hg:Measurable g):(∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
      (physicalBinBase V B J).indicator (fun z:ConeCoordinate=>g z.1) (t,σ,n)
        ∂sphereMeasure)≤∫⁻z:ConeCoordinate,g z.1 ∂physicalBinMeasure V B J:=by
  let H:ConeCoordinate→ℝ≥0∞:=(physicalBinBase V B J).indicator (fun z=>g z.1)
  have hm:Measurable H:=(hg.comp measurable_fst).indicator (measurableSet_physicalBinBase hV B hJ)
  calc
    _ ≤ ∫⁻t:ℝ,∫⁻σ : ℝ,∫⁻n:Sphere,H (t,σ,n) ∂sphereMeasure:=by
      calc
        _ ≤ ∫⁻t in Ioo (0:ℝ) T,∫⁻σ : ℝ,∫⁻n:Sphere,H (t,σ,n) ∂sphereMeasure:=by
          apply lintegral_mono
          intro t
          exact lintegral_mono' (Measure.restrict_le_self (μ:=volume) (s:=Ioo (0:ℝ) t)) (fun _=>le_rfl)
        _ ≤ _:=lintegral_mono' (Measure.restrict_le_self (μ:=volume) (s:=Ioo (0:ℝ) T)) (fun _=>le_rfl)
    _ = ∫⁻z:ConeCoordinate,H z ∂volume.prod (volume.prod sphereMeasure):=by
      rw [lintegral_prod _ hm.aemeasurable]
      apply lintegral_congr
      intro t
      exact (lintegral_prod _ (hm.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
    _ = _:=lintegral_indicator (measurableSet_physicalBinBase hV B hJ) _
lemma physicalDyadicPrimitive_triangle_near {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) {X V:ℝ→Vec} (hV:Measurable V)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T)
    {w C p θ φ : ℝ} {k:Fin 4→ℕ}
    (hw:0<w) (hC:0≤ C) (hp:0≤ p) (hθ : 0≤θ) (hφ : 0<φ) (hsmall : θ≤φ)
    (hDlo : φ^2/2≤(representativeClosedBin T w k).Dmin)
    (hDhi:(representativeClosedBin T w k).Dmax≤8*φ^2)
    (hd:(representativeClosedBin T w k).dmax≤8*θ^2)
    (hband:∀t∈J,q (V t)∈Icc (w/8) (8*w)) (hv:∀t∈J,w/16≤‖V t‖)
    (hdensity:∀z∈physicalBinBase V (representativeClosedBin T w k) J,
      physicalBinDensity s X V (representativeClosedBin T w k) z.1 z.2.1 z.2.2≤
        ENNReal.ofReal (128*C*p^3*θ^2))
    {g:ℝ→ℝ≥0∞} (hg:Measurable g) (hgJ:∀t∉J,g t=0):(∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
      g t*physicalDyadicPrimitiveDensity s X V T w k (t,σ,n) ∂sphereMeasure)≤
    (∫⁻t in J,g t)*ENNReal.ofReal (154140672*C*(p*θ)^3*φ^2*
      (representativeClosedBin T w k).rmax*((representativeClosedBin T w k).rmax-
        (representativeClosedBin T w k).rmin)):=by
  classical
  let B:=representativeClosedBin T w k
  let c:=401408*C*(p*θ)^3*B.rmax
  have hc:0≤ c:=by
    have hr:0≤ B.rmax:=by
      dsimp [B,representativeClosedBin]
      have hh:0<cappedRepresentative (k 3):=by dsimp [cappedRepresentative]; positivity
      positivity
    dsimp [c]
    positivity
  have hm:Measurable (fun t=>g t*ENNReal.ofReal c):=hg.mul measurable_const
  calc
    _ ≤ ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        (physicalBinBase V B J).indicator (fun z:ConeCoordinate=>g z.1*ENNReal.ofReal c) (t,σ,n)
          ∂sphereMeasure:=by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t _
      apply setLIntegral_mono' measurableSet_Ioo
      intro σ hσ
      apply lintegral_mono
      intro n
      by_cases ht:t∈J
      · have hpw:=mul_le_mul' (a:=g t) (b:=g t) le_rfl
          (physicalDyadicPrimitiveDensity_near_pointwise hs hJT hw hC hp hθ hφ hsmall
            hDlo hDhi hd ht (Ioo_subset_Icc_self hσ) hσ.2 (hband t ht) (hv t ht) hdensity n)
        by_cases hz:(t,σ,n)∈physicalBinBase V B J
        · dsimp [B] at hz
          simpa only [B,c,indicator_of_mem hz] using hpw
        · dsimp [B] at hz
          simpa only [B,c,indicator_of_notMem hz,mul_zero] using hpw
      · simp only [hgJ t ht,zero_mul]
        exact bot_le
    _ ≤ ∫⁻z:ConeCoordinate,g z.1*ENNReal.ofReal c ∂physicalBinMeasure V B J :=
      physicalBin_triangle_weight_le hV B hJ T hm
    _ = (∫⁻z:ConeCoordinate,g z.1 ∂physicalBinMeasure V B J)*ENNReal.ofReal c :=
      lintegral_mul_const _ (hg.comp measurable_fst)
    _ ≤ ((∫⁻t in J,g t)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2))*ENNReal.ofReal c :=
      mul_le_mul' (physicalBinMeasure_receiver_weight hV B hJ hφ.le hDhi hg) le_rfl
    _ = _:=by
      have hr:B.rmin≤ B.rmax:=by
        dsimp [B,representativeClosedBin]
        have hh:0<cappedRepresentative (k 3):=by dsimp [cappedRepresentative]; positivity
        have hT:0 < max (1:ℝ) T:=zero_lt_one.trans_le (le_max_left _ _)
        nlinarith [mul_pos hT hh]
      rw [mul_assoc,mul_assoc,←ENNReal.ofReal_mul (by positivity:0≤384*φ^2),
        ←ENNReal.ofReal_mul (sub_nonneg.mpr hr)]
      congr 2
      dsimp [c,B]
      ring
lemma weighted_labelProjected_congr (s:Solution) (α : Phase→ℝ→Phase)
    (zX : ℝ → Phase) (T:ℝ) (k:Fin 4→ℕ) {J:Set ℝ}
    {G H:ℝ→Vec→L[ℝ]Vec} (hGH:EqOn G H J)
    {b:ℝ→ℝ} (hbJ:∀t∉J,b t=0) (p:ℝ×Phase):ENNReal.ofReal (b (labelReceiverTime α zX T p))*
      ENNReal.ofReal ‖labelConeKernel s α zX T (projectedDyadicRateKernel α zX T k G) p‖=
    ENNReal.ofReal (b (labelReceiverTime α zX T p))*
      ENNReal.ofReal ‖labelConeKernel s α zX T (projectedDyadicRateKernel α zX T k H) p‖:=by
  classical
  by_cases hp:p∈labelBranchDomain α zX T
  · simp only [labelReceiverTime,labelConeKernel,indicator_of_mem hp]
    by_cases ht:branchTime α zX p.2 T p.1∈J
    · simp only [projectedDyadicRateKernel,labelKernelState,hGH ht]
    · simp only [hbJ _ ht,ENNReal.ofReal_zero,zero_mul]
  · simp only [labelConeKernel,indicator_of_notMem hp,norm_zero,ENNReal.ofReal_zero,mul_zero]
lemma PhaseFlowOn.label_projected_primitive_near {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T)
    {w C p θ φ : ℝ} {k:Fin 4→ℕ}
    (hw:0<w) (hC:0≤ C) (hp:0≤ p) (hθ : 0≤θ) (hφ : 0<φ) (hsmall : θ≤φ)
    (hDlo : φ^2/2≤(representativeClosedBin T w k).Dmin)
    (hDhi:(representativeClosedBin T w k).Dmax≤8*φ^2)
    (hd:(representativeClosedBin T w k).dmax≤8*θ^2)
    (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (hv:∀t∈J,w/16≤‖(zX t).2‖)
    (hdensity:∀z∈physicalBinBase (fun t=>(prefixCurve T zX t).2)
        (representativeClosedBin T w k) J,
      physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
        (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2≤
          ENNReal.ofReal (128*C*p^3*θ^2))
    {b:ℝ→ℝ} (hb:Measurable b) (hbJ:∀t∉J,b t=0):(∫⁻z:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T z))*
      ENNReal.ofReal ‖labelConeKernel s F.flow zX T
        (projectedDyadicRateKernel F.flow zX T k (fun t=>angularMultiplierCLM w (zX t).2)) z‖)≤
    (∫⁻t in J,ENNReal.ofReal (b t))*ENNReal.ofReal (154140672*C*(p*θ)^3*φ^2*
      (representativeClosedBin T w k).rmax*((representativeClosedBin T w k).rmax-
        (representativeClosedBin T w k).rmin)):=by
  let X:ℝ→Vec:=fun t=>(prefixCurve T zX t).1
  let V:ℝ→Vec:=fun t=>(prefixCurve T zX t).2
  let G:=prefixAngularMultiplier s F.flow T w hw zX
  have hV:Measurable V :=
    (((zX.continuous_prefixCurve hT)).snd).measurable
  have hG:∀t∈J,G t=angularMultiplierCLM w (zX t).2 :=
    fun t ht=>(prefixAngular_highband (s:=s) hw zX (hJT ht) (hv t ht)).1
  have he:∀t∈Icc 0 T,X t=(zX t).1 ∧ V t=(zX t).2:=by
    intro t ht
    simp only [X,V,prefixCurve,prefixClamp_eq ht,and_self]
  calc
    _ = ∫⁻z:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T z))*
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) z‖:=by
      apply lintegral_congr
      intro z
      exact weighted_labelProjected_congr s F.flow zX T k (fun t ht=>(hG t ht).symm) hbJ z
    _ = ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (b t)*physicalDyadicPrimitiveDensity s X V T w k (t,σ,n) ∂sphereMeasure:=by
      rw [F.labelConeKernel_triangle_weighted_norm hs hT zX
        (F.projectedDyadicRateKernel_continuousOn zX k (F.prefixAngular_regular hs hT hw zX).1) hb]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro σ hσ
      apply lintegral_congr
      intro n
      by_cases htJ:t∈J
      · rw [mul_assoc,projectedDyadicRateKernel_polar_density F.flow zX s T w k hσ.2 (hG t htJ) n]
        unfold physicalDyadicPrimitiveDensity
        rw [(he t (Ioo_subset_Icc_self ht)).1,(he t (Ioo_subset_Icc_self ht)).2]
      · simp only [hbJ t htJ,ENNReal.ofReal_zero,zero_mul]
    _ ≤ _:=physicalDyadicPrimitive_triangle_near hs hV hJ hJT hw hC hp hθ hφ hsmall
      hDlo hDhi hd (fun t ht=>by rw [(he t (hJT ht)).2]; exact hband t ht)
      (fun t ht=>by rw [(he t (hJT ht)).2]; exact hv t ht) hdensity hb.ennreal_ofReal
      (fun t ht=>by rw [hbJ t ht,ENNReal.ofReal_zero])
lemma Admissible.label_projected_primitive_near_constant {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w p θ φ : ℝ) (k:Fin 4→ℕ),
      MeasurableSet J → J⊆Icc 0 T → 0<w → 0≤ p → 0≤θ → 0<φ → θ≤φ →
      φ^2/2≤(representativeClosedBin T w k).Dmin →
      (representativeClosedBin T w k).Dmax≤8*φ^2 →
      (representativeClosedBin T w k).dmax≤8*θ^2 →
      (representativeClosedBin T w k).qmax≤ p →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀b:ℝ→ℝ,Measurable b → (∀t∉J,b t=0) →
      (∫⁻z:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T z))*
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T
          (projectedDyadicRateKernel F.flow zX T k (fun t=>angularMultiplierCLM w (zX t).2)) z‖)≤
      (∫⁻t in J,ENNReal.ofReal (b t))*ENNReal.ofReal (C*(p*θ)^3*φ^2*
        (representativeClosedBin T w k).rmax*((representativeClosedBin T w k).rmax-
          (representativeClosedBin T w k).rmin)):=by
  obtain ⟨C,hC,hb⟩:=hd₀.uniform_particle_density_constant
  refine ⟨154140672*C,by positivity,?_⟩
  intro s T F hs hT h0 zX J w p θ φ k hJ hJT hw hp hθ hφ hsmall hDlo hDhi hd hq hband hv b hbm hbJ
  apply F.label_projected_primitive_near hs hT zX hJ hJT hw hC hp hθ hφ hsmall hDlo hDhi hd hband hv _ hbm hbJ
  intro z hz
  exact coneBin_density_small_bound (sphere_norm z.2.2).le hp hθ hC hq hd
    (fun v=>(hb s T F hs h0 z.2.1 ⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩ _).2)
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
lemma selected_representative_weight_bound {T C:ℝ} {k:Fin 4→ℕ} {N:ℕ}
    (hC:0≤ C) (h0:k 0<N) (h1:k 1<N)
    (hsel:sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) (w:ℝ):C*(sourceRepresentative (k 0)*cappedRepresentative (k 1))^3*
      cappedRepresentative (k 2)^2*(representativeClosedBin T w k).rmax*
      ((representativeClosedBin T w k).rmax-(representativeClosedBin T w k).rmin)≤
      (4*C*Real.sqrt (max 1 T))*directionWeightMajorant N k:=by
  have hT:0 < max (1:ℝ) T:=zero_lt_one.trans_le (le_max_left _ _)
  have hp:0<sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
  have hc (i:Fin 4):0<cappedRepresentative (k i):=by dsimp [cappedRepresentative]; positivity
  have hb:=selected_projected_coefficient hC hp.le (hc 1).le
    (mul_nonneg hT.le (hc 3).le) hsel
    (R:=(representativeClosedBin T w k).rmax) (r:=(representativeClosedBin T w k).rmin)
    (φ:=cappedRepresentative (k 2)) (by
      exact mul_nonneg (mul_nonneg (by norm_num) hT.le) (hc 3).le)
    (by dsimp [representativeClosedBin]; nlinarith [mul_pos hT (hc 3)])
    (by dsimp [representativeClosedBin]; ring_nf; exact le_rfl)
    (by dsimp [representativeClosedBin]; nlinarith [mul_pos hT (hc 3)])
  have ha:cappedRepresentative (k 2)≤1:=by
    dsimp [cappedRepresentative]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hsq:cappedRepresentative (k 2)^2≤ cappedRepresentative (k 2):=by nlinarith [hc 2]
  calc
    _ ≤ 4*C*Real.sqrt (max 1 T*cappedRepresentative (k 3))*cappedRepresentative (k 2)^2:=hb
    _ ≤ 4*C*Real.sqrt (max 1 T*cappedRepresentative (k 3))*cappedRepresentative (k 2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _:=by
      rw [Real.sqrt_mul hT.le]
      simp only [directionWeightMajorant,ite_eq_left h0,ite_eq_left h1,one_mul,cappedRepresentative]
      norm_num
      ring
lemma selectedDyadicCutoff_ofReal {ι : Type*} [Fintype ι] {x : ι→ℝ}
    (hx:∀i,0<x i) (Q:Set (ι→ℕ)):ENNReal.ofReal (selectedDyadicCutoff Q x)=
      ∑'k : ι→ℕ,Q.indicator (fun k=>ENNReal.ofReal (dyadicMultiFactor k x)) k:=by
  classical
  obtain ⟨N,_hN,he⟩:=dyadicMultiFactor_curve_locally_finite
    (t:=(0:ℝ)) (g:=fun i (_:ℝ)=>x i) (fun _=>continuousAt_const) hx
  have hz:∀k,k∉dyadicBox ι N→dyadicMultiFactor k x=0:=he.self_of_nhds
  have hs:Summable (Q.indicator (fun k=>dyadicMultiFactor k x)):=by
    apply summable_of_hasFiniteSupport
    apply (Finset.finite_toSet (dyadicBox ι N)).subset
    intro k hk
    by_contra hkn
    apply hk
    by_cases hQ:k∈Q
    · rw [indicator_of_mem hQ,hz k hkn]
    · exact indicator_of_notMem hQ _
  rw [selectedDyadicCutoff,ENNReal.ofReal_tsum_of_nonneg (fun k=>by
    by_cases hk:k∈Q
    · rw [indicator_of_mem hk]; exact dyadicMultiFactor_nonneg k x
    · rw [indicator_of_notMem hk]) hs]
  apply tsum_congr
  intro k
  by_cases hk:k∈Q
  · simp only [indicator_of_mem hk]
  · simp only [indicator_of_notMem hk,ENNReal.ofReal_zero]
lemma PhaseFlowOn.label_projected_dyadic_eq {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (s:Solution) (zX : ReceiverCurve T)
    (k:Fin 4→ℕ) (G:ℝ→Vec→L[ℝ]Vec) (p:ℝ×Phase):labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p=
      dyadicMultiFactor k (actualCutoffCoordinates F.flow T zX p.2 p.1) •
        G (labelReceiverTime F.flow zX T p) (actualLabelRatePrimitive s F.flow zX T p):=by
  classical
  rw [F.actualLabelRatePrimitive_eq s zX]
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · simp only [labelConeKernel,indicator_of_mem hp,projectedDyadicRateKernel,
      coneDyadicFactor,labelKernelState,actualCutoffCoordinates,labelReceiverTime,
      map_smul,smul_smul]
    congr 1
    ring
  · simp only [labelConeKernel,indicator_of_notMem hp,map_zero,smul_zero]
lemma PhaseFlowOn.selected_receiver_rate_norm_sum {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (s:Solution) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    (b:ℝ→ℝ) (G:ℝ→Vec→L[ℝ]Vec) (p:ℝ×Phase):ENNReal.ofReal ‖G (labelReceiverTime F.flow zX T p)
      (labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)‖=
    ∑'k:Fin 4→ℕ,Q.indicator (fun k=>
      ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖) k:=by
  classical
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have hj:p∈jointBranchDomain F.flow zX T:=hp
    have hx:∀i,0<actualCutoffCoordinates F.flow T zX p.2 p.1 i :=
      physicalCutoffCoordinates_pos (F.branchDirection_norm zX p.2 hp.1 hp.2)
        (sub_pos.mpr (F.branch_time_mem zX p.2 hp.1 hp.2).1)
    have hle:∀i,actualCutoffCoordinates F.flow T zX p.2 p.1 i≤1:=by
      apply physicalCutoffCoordinates_le_one (F.branchDirection_norm zX p.2 hp.1 hp.2)
      linarith [(F.branch_time_mem zX p.2 hp.1 hp.2).2,hp.1.1.1,le_max_right (1:ℝ) T]
    have hχ:=(selectedDyadicCutoff_mem_unit hx hle Q).1
    rw [map_smul,norm_smul,Real.norm_eq_abs,labelWeight,abs_mul,labelSelectedCutoff,
      indicator_of_mem hj,abs_of_nonneg hχ,ENNReal.ofReal_mul (by positivity:0≤|b (labelReceiverTime F.flow zX T p)| *selectedDyadicCutoff Q
          (actualCutoffCoordinates F.flow T zX p.2 p.1)),
      ENNReal.ofReal_mul (abs_nonneg _),selectedDyadicCutoff_ofReal hx Q]
    rw [mul_assoc,←ENNReal.tsum_mul_right,←ENNReal.tsum_mul_left]
    apply tsum_congr
    intro k
    by_cases hk:k∈Q
    · simp only [indicator_of_mem hk]
      rw [F.label_projected_dyadic_eq s zX k G p]
      simp only [norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (dyadicMultiFactor_nonneg _ _),
        ENNReal.ofReal_mul (dyadicMultiFactor_nonneg _ _)]
    · simp only [indicator_of_notMem hk,zero_mul,mul_zero]
  · rw [F.actualLabelRatePrimitive_eq s zX]
    simp only [labelConeKernel,indicator_of_notMem hp,smul_zero,map_zero,norm_zero,ENNReal.ofReal_zero,mul_zero,
      indicator_zero,tsum_zero]
lemma Admissible.selected_receiver_weight_bound_finite_sources {d:Datum} (hd:Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w:ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)),
      (∀k∈Q,k 0<N ∧ k 1<N ∧ cappedRepresentative (k 1)≤ cappedRepresentative (k 2) ∧
        sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) →
      MeasurableSet J → J⊆Icc 0 T → 0<w →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀b:ℝ→ℝ,Measurable b → (∀t∉J,b t=0) →
      (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖angularMultiplierCLM w (zX (labelReceiverTime F.flow zX T p)).2
        (labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)‖)≤
      (∫⁻t in J,ENNReal.ofReal |b t|)*ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2):=by
  classical
  obtain ⟨C,hC,hnear⟩:=hd.label_projected_primitive_near_constant
  refine ⟨32*C,by positivity,?_⟩
  intro s T F hs hT h0 zX J w N Q hQ hJ hJT hw hband hv b hb hbJ
  let G:=prefixAngularMultiplier s F.flow T w hw zX
  let W:=∫⁻t in J,ENNReal.ofReal |b t|
  have hG:=(F.prefixAngular_regular hs hT hw zX).1
  have hGe:∀t∈J,G t=angularMultiplierCLM w (zX t).2 :=
    fun t ht=>(prefixAngular_highband (s:=s) hw zX (hJT ht) (hv t ht)).1
  have h0abs:∀t∉J,|b t|=0:=fun t ht=>by rw [hbJ t ht,abs_zero]
  have hbnorm (k:Fin 4→ℕ):Measurable (fun p:ℝ×Phase=>
      ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖) :=
    ((hb.comp (F.labelReceiverTime_measurable zX)).norm.ennreal_ofReal).mul
      ((F.measurable_labelConeKernel hs zX (F.projectedDyadicRateKernel_continuousOn zX k hG)).norm.ennreal_ofReal)
  have hbound (k:Fin 4→ℕ) (hk:k∈Q):(∫⁻p:ℝ×Phase,ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖)≤
      W*(ENNReal.ofReal (4*C*Real.sqrt (max 1 T))*ENNReal.ofReal (directionWeightMajorant N k)):=by
    have hc (i:Fin 4):0<cappedRepresentative (k i):=by dsimp [cappedRepresentative]; positivity
    have hp:0<sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
    have he:(∫⁻p:ℝ×Phase,ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖)=
      ∫⁻p:ℝ×Phase,ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T
          (projectedDyadicRateKernel F.flow zX T k (fun t=>angularMultiplierCLM w (zX t).2)) p‖:=by
      apply lintegral_congr
      intro p
      exact weighted_labelProjected_congr s F.flow zX T k (fun t ht=>hGe t ht) h0abs p
    rw [he]
    have hn:=hnear s T F hs hT h0 zX J w (sourceRepresentative (k 0))
      (cappedRepresentative (k 1)) (cappedRepresentative (k 2)) k hJ hJT hw hp.le (hc 1).le (hc 2)
      (hQ k hk).2.2.1 le_rfl le_rfl le_rfl (by
        change sourceRepresentative (k 0)/32 ≤ sourceRepresentative (k 0)
        linarith) hband hv (fun t=>|b t|) hb.norm h0abs
    refine hn.trans (mul_le_mul' (a:=W) (b:=W) le_rfl ?_)
    rw [←ENNReal.ofReal_mul (by positivity:0≤4*C*Real.sqrt (max 1 T))]
    exact ENNReal.ofReal_le_ofReal
      (selected_representative_weight_bound hC (hQ k hk).1 (hQ k hk).2.1 (hQ k hk).2.2.2 w)
  calc
    _ = ∫⁻p:ℝ×Phase,ENNReal.ofReal ‖G (labelReceiverTime F.flow zX T p)
        (labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)‖:=by
      apply lintegral_congr
      intro p
      by_cases ht:labelReceiverTime F.flow zX T p∈J
      · rw [hGe _ ht]
      · simp only [labelWeight,hbJ _ ht,zero_mul,zero_smul,map_zero]
    _ = ∫⁻p:ℝ×Phase,∑'k:Fin 4→ℕ,Q.indicator (fun k=>
        ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
          ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖) k:=by
      apply lintegral_congr
      intro p
      exact F.selected_receiver_rate_norm_sum s zX Q b G p
    _ = ∑'k:Fin 4→ℕ,∫⁻p:ℝ×Phase,Q.indicator (fun k=>
        ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
          ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖) k:=by
      apply lintegral_tsum
      intro k
      by_cases hk:k∈Q
      · simpa only [indicator_of_mem hk] using (hbnorm k).aemeasurable
      · simp only [indicator_of_notMem hk]
        exact aemeasurable_const
    _ ≤ ∑'k:Fin 4→ℕ,W*(ENNReal.ofReal (4*C*Real.sqrt (max 1 T))*
        ENNReal.ofReal (directionWeightMajorant N k)):=by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk:k∈Q
      · simpa only [indicator_of_mem hk] using hbound k hk
      · simp only [indicator_of_notMem hk,lintegral_zero]
        exact bot_le
    _ = W*(ENNReal.ofReal (4*C*Real.sqrt (max 1 T))*
        ∑'k:Fin 4→ℕ,ENNReal.ofReal (directionWeightMajorant N k)):=by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    _ ≤ W*(ENNReal.ofReal (4*C*Real.sqrt (max 1 T))*ENNReal.ofReal (8*(N:ℝ)^2)) :=
      mul_le_mul' (a:=W) (b:=W) le_rfl (mul_le_mul' (a:=ENNReal.ofReal (4*C*Real.sqrt (max 1 T)))
        (b:=ENNReal.ofReal (4*C*Real.sqrt (max 1 T))) le_rfl (tsum_directionWeightMajorant N))
    _ = _:=by
      rw [←ENNReal.ofReal_mul (by positivity:0≤4*C*Real.sqrt (max 1 T))]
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
lemma selectedDyadicCutoff_restrict {ι : Type*} [Fintype ι] (Q R:Set (ι→ℕ))
    (x : ι→ℝ) (hR:∀k,dyadicMultiFactor k x≠0→k∈R):selectedDyadicCutoff Q x=selectedDyadicCutoff (Q∩R) x:=by
  classical
  apply tsum_congr
  intro k
  by_cases hk:k∈R
  · by_cases hQ:k∈Q
    · simp only [indicator_of_mem hQ,indicator_of_mem (show k∈Q∩R from ⟨hQ,hk⟩)]
    · simp only [indicator_of_notMem hQ,indicator_of_notMem (show k∉Q∩R from fun h=>hQ h.1)]
  · have hz:dyadicMultiFactor k x=0:=by by_contra hc; exact hk (hR k hc)
    by_cases hQ:k∈Q
    · simp only [indicator_of_mem hQ,indicator_of_notMem (show k∉Q∩R from fun h=>hk h.2),hz]
    · simp only [indicator_of_notMem hQ,indicator_of_notMem (show k∉Q∩R from fun h=>hQ h.1)]
lemma PhaseFlowOn.labelWeight_rate_source_truncate {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (s:Solution) (zX : ReceiverCurve T) (N:ℕ)
    (hP:∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,1024*q (F.flow z σ).2≤(2:ℝ)^N)
    (Q:Set (Fin 4→ℕ)) (b:ℝ→ℝ) (p:ℝ×Phase):labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p=
      labelWeight F.flow zX T (Q∩{k | k 0<N ∧ k 1<N}) b p • actualLabelRatePrimitive s F.flow zX T p:=by
  classical
  by_cases hf:s.f (0,p.2)=0
  · rw [F.actualLabelRatePrimitive_eq s zX]
    by_cases hp:p∈labelBranchDomain F.flow zX T
    · simp only [labelConeKernel,indicator_of_mem hp,hf,zero_smul,smul_zero]
    · simp only [labelConeKernel,indicator_of_notMem hp,smul_zero]
  by_cases hp:p∈labelBranchDomain F.flow zX T
  · have he:selectedDyadicCutoff Q (actualCutoffCoordinates F.flow T zX p.2 p.1)=
        selectedDyadicCutoff (Q∩{k | k 0<N ∧ k 1<N}) (actualCutoffCoordinates F.flow T zX p.2 p.1):=by
      apply selectedDyadicCutoff_restrict
      intro k hk
      exact physicalCutoff_positive_source_indices (F.branchDirection_norm zX p.2 hp.1 hp.2)
        (hP p.2 hf p.1 (Ioo_subset_Icc_self hp.1.1))
        (lt_of_le_of_ne (dyadicMultiFactor_nonneg _ _) (Ne.symm hk))
    have hj:p∈jointBranchDomain F.flow zX T:=hp
    simp only [labelWeight,labelSelectedCutoff,indicator_of_mem hj,he]
  · rw [F.actualLabelRatePrimitive_eq s zX]
    simp only [labelConeKernel,indicator_of_notMem hp,smul_zero]
lemma Admissible.selected_receiver_weight_bound {d:Datum} (hd:Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w:ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)),
      (∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,1024*q (F.flow z σ).2≤(2:ℝ)^N) →
      (∀k∈Q,cappedRepresentative (k 1)≤ cappedRepresentative (k 2) ∧
        sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) →
      MeasurableSet J → J⊆Icc 0 T → 0<w →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀b:ℝ→ℝ,Measurable b → (∀t∉J,b t=0) →
      (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖angularMultiplierCLM w (zX (labelReceiverTime F.flow zX T p)).2
        (labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)‖)≤
      (∫⁻t in J,ENNReal.ofReal |b t|)*ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2):=by
  obtain ⟨C,hC,hb⟩:=hd.selected_receiver_weight_bound_finite_sources
  refine ⟨C,hC,?_⟩
  intro s T F hs hT h0 zX J w N Q hP hQ hJ hJT hw hband hv b hbm hbJ
  have he:(fun p:ℝ×Phase=>labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)=
      fun p:ℝ×Phase=>labelWeight F.flow zX T (Q∩{k | k 0<N ∧ k 1<N}) b p • actualLabelRatePrimitive s F.flow zX T p :=
    funext (F.labelWeight_rate_source_truncate s zX N hP Q b)
  simp_rw [congr_fun he]
  exact hb s T F hs hT h0 zX J w N _ (fun k hk=>⟨hk.2.1,hk.2.2,hQ k hk.1⟩)
    hJ hJT hw hband hv b hbm hbJ
def physicalDyadicMovingDensity (s:Solution) (X V K:ℝ→Vec) (T w:ℝ)
    (k:Fin 4→ℕ) (z:ConeCoordinate):ℝ≥0∞ :=
  ∫⁻v:Vec,ENNReal.ofReal (dyadicMultiFactor k
    (physicalCutoffCoordinates T (z.1-z.2.1) z.2.2.1 v (V z.1))*(z.1-z.2.1)*
      ‖s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v)) •
        angularDerivativeCLM w (V z.1) (K z.1) (signedPrimitive (velocity (V z.1)) (velocity v) z.2.2.1)‖)
lemma physicalDyadicMovingDensity_le {s:Solution} {X V K:ℝ→Vec} {T w t σ : ℝ}
    {k:Fin 4→ℕ} {J:Set ℝ} (ht:t∈J) (hσ : σ∈Icc 0 t) (hσt : σ<t)
    (hband:q (V t)∈Icc (w/8) (8*w)) (n:Sphere):physicalDyadicMovingDensity s X V K T w k (t,σ,n) ≤
      (physicalBinBase V (representativeClosedBin T w k) J).indicator
        (physicalMovingProjectorDensity s X V (representativeClosedBin T w k) w K) (t,σ,n):=by
  classical
  let B:=representativeClosedBin T w k
  let χ : Vec→ℝ:=fun v=>dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))
  let H:Vec→ℝ:=fun v=>‖s.f (σ,(X t-(t-σ) • n.1,v)) •
    angularDerivativeCLM w (V t) (K t) (signedPrimitive (velocity (V t)) (velocity v) n.1)‖
  have hp:∀v,ENNReal.ofReal (χ v*(t-σ)*H v) ≤
      (coneBinMomentumSet B n.1 (velocity (V t))).indicator
        (fun v=>ENNReal.ofReal ((t-σ)*H v)) v:=by
    intro v
    by_cases hχ : 0<χ v
    · have hv:=(physicalCutoff_positive_closedBin ht hσ hband hχ).2
      rw [indicator_of_mem hv]
      apply ENNReal.ofReal_le_ofReal
      have hm:=dyadicMultiFactor_le_one k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))
      have hrH:0≤(t-σ)*H v:=mul_nonneg (sub_nonneg.mpr hσt.le) (norm_nonneg _)
      have hm':=mul_le_mul_of_nonneg_right hm hrH
      dsimp [χ] at *
      nlinarith
    · have hz : χ v=0:=le_antisymm (le_of_not_gt hχ) (dyadicMultiFactor_nonneg _ _)
      simp only [hz,zero_mul,ENNReal.ofReal_zero]
      exact bot_le
  by_cases hbase:(t,σ,n)∈physicalBinBase V B J
  · rw [indicator_of_mem hbase]
    calc
      _ ≤ ∫⁻v,(coneBinMomentumSet B n.1 (velocity (V t))).indicator
          (fun v=>ENNReal.ofReal ((t-σ)*H v)) v:=lintegral_mono hp
      _ = ∫⁻v in coneBinMomentumSet B n.1 (velocity (V t)),ENNReal.ofReal ((t-σ)*H v) :=
        lintegral_indicator (measurableSet_coneBinMomentumSet _ _ _) _
      _ = _:=by
        simp only [H,physicalPrimitive_radius_norm (sub_pos.mpr hσt)]
        simp_rw [ENNReal.ofReal_mul (sq_nonneg (t-σ))]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  · rw [indicator_of_notMem hbase]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro v
    have hχ : χ v=0:=by
      apply le_antisymm _ (dyadicMultiFactor_nonneg _ _)
      exact le_of_not_gt (fun h=>hbase (physicalCutoff_positive_closedBin ht hσ hband h).1)
    change ENNReal.ofReal (χ v*(t-σ)*H v)=0
    simp only [hχ,zero_mul,ENNReal.ofReal_zero]
lemma physicalDyadicMovingDensity_near_pointwise {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) {X V K:ℝ→Vec} {J:Set ℝ} (hJT:J⊆Icc 0 T)
    {w C p θ φ t σ : ℝ} {k:Fin 4→ℕ}
    (hw:0<w) (_hC:0≤ C) (_hp:0≤ p) (hθ : 0≤θ) (hφ : 0<φ) (hφ1 : φ≤1) (hsmall : θ≤φ)
    (hDlo : φ^2/2≤(representativeClosedBin T w k).Dmin)
    (hDhi:(representativeClosedBin T w k).Dmax≤8*φ^2)
    (hd:(representativeClosedBin T w k).dmax≤8*θ^2)
    (ht:t∈J) (hσ : σ∈Icc 0 t) (hσt : σ<t)
    (hband:q (V t)∈Icc (w/8) (8*w)) (hv:w/16≤‖V t‖)
    (hdensity:∀z∈physicalBinBase V (representativeClosedBin T w k) J,
      physicalBinDensity s X V (representativeClosedBin T w k) z.1 z.2.1 z.2.2≤
        ENNReal.ofReal (128*C*p^3*θ^2)) (n:Sphere):physicalDyadicMovingDensity s X V K T w k (t,σ,n)≤
      (physicalBinBase V (representativeClosedBin T w k) J).indicator
        (fun z=>ENNReal.ofReal ‖K z.1‖*ENNReal.ofReal (5111808*C*(p*θ)^3*
          (representativeClosedBin T w k).rmax/(w*φ))) (t,σ,n):=by
  classical
  let B:=representativeClosedBin T w k
  have h:=physicalDyadicMovingDensity_le ht hσ hσt hband n (s:=s) (X:=X) (K:=K) (k:=k) (T:=T)
  by_cases hz:(t,σ,n)∈physicalBinBase V B J
  · rw [indicator_of_mem hz] at h ⊢
    have hk:=physicalMovingProjectorDensity_bound (s:=s) (X:=X) (z:=(t,σ,n)) (K:=K)
      hw hv (sub_pos.mpr hσt) hθ hφ hφ1 hsmall hd (hDlo.trans hz.2.2.2.2.1)
      (hz.2.2.2.2.2.trans hDhi)
      (fun v=>hs.nonnegative σ ⟨hσ.1,hσ.2.trans (hJT ht).2⟩ _)
    have hn:0≤ B.rmax:=(representativeClosedBin_radius_pos T w k).le.trans
      (hz.2.2.1.1.trans hz.2.2.1.2)
    have hden:=hdensity (t,σ,n) hz
    have hrad:ENNReal.ofReal (t-σ)≤ ENNReal.ofReal B.rmax :=
      ENNReal.ofReal_le_ofReal hz.2.2.1.2
    calc
      _ ≤ ENNReal.ofReal (39936*θ/(w*φ)*‖K t‖)*ENNReal.ofReal (t-σ)*
          physicalBinDensity s X V B t σ n:=h.trans hk
      _ ≤ ENNReal.ofReal (39936*θ/(w*φ)*‖K t‖)*ENNReal.ofReal B.rmax*ENNReal.ofReal (128*C*p^3*θ^2) :=
        mul_le_mul' (mul_le_mul' le_rfl hrad) hden
      _ = _:=by
        rw [←ENNReal.ofReal_mul (by positivity:0≤39936*θ/(w*φ)*‖K t‖),
          ←ENNReal.ofReal_mul (mul_nonneg (by positivity) hn),
          ←ENNReal.ofReal_mul (norm_nonneg _)]
        congr 1
        dsimp [B]
        ring
  · exact (h.trans (by rw [indicator_of_notMem hz,indicator_of_notMem hz]))
lemma physicalDyadicMoving_triangle_near {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) {X V K:ℝ→Vec} (hV:Measurable V) (hK:Measurable K)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T)
    {w C p θ φ : ℝ} {k:Fin 4→ℕ}
    (hw:0<w) (hC:0≤ C) (hp:0≤ p) (hθ : 0≤θ) (hφ : 0<φ) (hφ1 : φ≤1) (hsmall : θ≤φ)
    (hDlo : φ^2/2≤(representativeClosedBin T w k).Dmin)
    (hDhi:(representativeClosedBin T w k).Dmax≤8*φ^2)
    (hd:(representativeClosedBin T w k).dmax≤8*θ^2)
    (hband:∀t∈J,q (V t)∈Icc (w/8) (8*w)) (hv:∀t∈J,w/16≤‖V t‖)
    (hdensity:∀z∈physicalBinBase V (representativeClosedBin T w k) J,
      physicalBinDensity s X V (representativeClosedBin T w k) z.1 z.2.1 z.2.2≤
        ENNReal.ofReal (128*C*p^3*θ^2))
    {g:ℝ→ℝ≥0∞} (hg:Measurable g) (hgJ:∀t∉J,g t=0):(∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
      g t*physicalDyadicMovingDensity s X V K T w k (t,σ,n) ∂sphereMeasure)≤
    (∫⁻t in J,g t*ENNReal.ofReal ‖K t‖)*ENNReal.ofReal (1962934272*C*(p*θ)^3*φ/w*
      (representativeClosedBin T w k).rmax*((representativeClosedBin T w k).rmax-
        (representativeClosedBin T w k).rmin)):=by
  classical
  let B:=representativeClosedBin T w k
  let c:=5111808*C*(p*θ)^3*B.rmax/(w*φ)
  have hc:0≤ c:=by
    have hr:0≤ B.rmax:=by
      dsimp [B,representativeClosedBin]
      have hh:0<cappedRepresentative (k 3):=by dsimp [cappedRepresentative]; positivity
      positivity
    dsimp [c]
    positivity
  have hgK:Measurable (fun t=>g t*ENNReal.ofReal ‖K t‖):=hg.mul hK.norm.ennreal_ofReal
  have hm:Measurable (fun t=>(g t*ENNReal.ofReal ‖K t‖)*ENNReal.ofReal c):=hgK.mul measurable_const
  calc
    _ ≤ ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        (physicalBinBase V B J).indicator (fun z:ConeCoordinate=>(g z.1*ENNReal.ofReal ‖K z.1‖)*ENNReal.ofReal c) (t,σ,n)
          ∂sphereMeasure:=by
      apply setLIntegral_mono' measurableSet_Ioo
      intro t _
      apply setLIntegral_mono' measurableSet_Ioo
      intro σ hσ
      apply lintegral_mono
      intro n
      by_cases ht:t∈J
      · have hpw:=mul_le_mul' (a:=g t) (b:=g t) le_rfl
          (physicalDyadicMovingDensity_near_pointwise hs hJT hw hC hp hθ hφ hφ1 hsmall
            hDlo hDhi hd ht (Ioo_subset_Icc_self hσ) hσ.2 (hband t ht) (hv t ht) hdensity n (K:=K))
        by_cases hz:(t,σ,n)∈physicalBinBase V B J
        · dsimp [B] at hz
          simpa only [B,c,indicator_of_mem hz,mul_assoc] using hpw
        · dsimp [B] at hz
          simpa only [B,c,indicator_of_notMem hz,mul_zero] using hpw
      · simp only [hgJ t ht,zero_mul]
        exact bot_le
    _ ≤ ∫⁻z:ConeCoordinate,(g z.1*ENNReal.ofReal ‖K z.1‖)*ENNReal.ofReal c ∂physicalBinMeasure V B J :=
      physicalBin_triangle_weight_le hV B hJ T hm
    _ = (∫⁻z:ConeCoordinate,g z.1*ENNReal.ofReal ‖K z.1‖ ∂physicalBinMeasure V B J)*ENNReal.ofReal c :=
      lintegral_mul_const _ (hgK.comp measurable_fst)
    _ ≤ ((∫⁻t in J,g t*ENNReal.ofReal ‖K t‖)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2))*ENNReal.ofReal c :=
      mul_le_mul' (physicalBinMeasure_receiver_weight hV B hJ hφ.le hDhi hgK) le_rfl
    _ = _:=by
      have hr:B.rmin≤ B.rmax:=by
        dsimp [B,representativeClosedBin]
        have hh:0<cappedRepresentative (k 3):=by dsimp [cappedRepresentative]; positivity
        have hT:0 < max (1:ℝ) T:=zero_lt_one.trans_le (le_max_left _ _)
        nlinarith [mul_pos hT hh]
      rw [mul_assoc,mul_assoc,←ENNReal.ofReal_mul (by positivity:0≤384*φ^2),
        ←ENNReal.ofReal_mul (sub_nonneg.mpr hr)]
      congr 2
      dsimp [c,B]
      field_simp
      ring
lemma projectedDyadicRateKernel_polar_moving_density (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (s:Solution) (T w:ℝ) (k:Fin 4→ℕ) (K:ℝ→Vec) {G:ℝ→Vec→L[ℝ]Vec} {t σ : ℝ}
    (hσt : σ<t) (hG:G t=angularDerivativeCLM w (zX t).2 (K t)) (n:Sphere):ENNReal.ofReal (1-dot n.1 (velocity (zX t).2))*
      (∫⁻v:Vec,ENNReal.ofReal ‖s.f (σ,((zX t).1-(t-σ) • n.1,v)) •
        projectedDyadicRateKernel α zX T k G ((t,σ),(n.1,((zX t).1-(t-σ) • n.1,v)))‖)=
      physicalDyadicMovingDensity s (fun t=>(zX t).1) (fun t=>(zX t).2) K T w k (t,σ,n):=by
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro v
  rw [←ENNReal.ofReal_mul (cone_denom_pos _ _ (sphere_norm n)).le,
    projectedDyadicRateKernel_flux_norm α zX T k G hσt,hG]
  rfl
lemma PhaseFlowOn.label_moving_primitive_near {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T)
    {w C p θ φ : ℝ} {k:Fin 4→ℕ}
    (hw:0<w) (hC:0≤ C) (hp:0≤ p) (hθ : 0≤θ) (hφ : 0<φ) (hφ1 : φ≤1) (hsmall : θ≤φ)
    (hDlo : φ^2/2≤(representativeClosedBin T w k).Dmin)
    (hDhi:(representativeClosedBin T w k).Dmax≤8*φ^2)
    (hd:(representativeClosedBin T w k).dmax≤8*θ^2)
    (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (hv:∀t∈J,w/16≤‖(zX t).2‖)
    (hdensity:∀z∈physicalBinBase (fun t=>(prefixCurve T zX t).2)
        (representativeClosedBin T w k) J,
      physicalBinDensity s (fun t=>(prefixCurve T zX t).1)
        (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) z.1 z.2.1 z.2.2≤
          ENNReal.ofReal (128*C*p^3*θ^2))
    {b:ℝ→ℝ} (hb:Measurable b) (hbJ:∀t∉J,b t=0):(∫⁻z:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T z))*
      ENNReal.ofReal ‖labelConeKernel s F.flow zX T
        (projectedDyadicRateKernel F.flow zX T k
          (fun t=>angularDerivativeCLM w (zX t).2 (zX.force t))) z‖)≤
    (∫⁻t in J,ENNReal.ofReal (b t)*ENNReal.ofReal ‖(zX.force t)‖)*
      ENNReal.ofReal (1962934272*C*(p*θ)^3*φ/w*
        (representativeClosedBin T w k).rmax*((representativeClosedBin T w k).rmax-
          (representativeClosedBin T w k).rmin)):=by
  let X:ℝ→Vec:=fun t=>(prefixCurve T zX t).1
  let V:ℝ→Vec:=fun t=>(prefixCurve T zX t).2
  let K:=prefixMomentumForce s F.flow T zX
  let G:=prefixAngularRate s F.flow T w hw zX
  have hV:Measurable V :=
    (((zX.continuous_prefixCurve hT)).snd).measurable
  have hK:Measurable K:=(F.continuous_prefixMomentumForce hs hT zX).measurable
  have hKe:∀t∈Icc 0 T,K t=(zX.force t):=by
    intro t ht
    simp only [K,prefixMomentumForce,prefixCurve,prefixClamp_eq ht]
  have hG:∀t∈J,G t=angularDerivativeCLM w (zX t).2 (K t):=by
    intro t ht
    rw [hKe t (hJT ht)]
    exact (prefixAngular_highband (s:=s) hw zX (hJT ht) (hv t ht)).2
  have he:∀t∈Icc 0 T,X t=(zX t).1 ∧ V t=(zX t).2:=by
    intro t ht
    simp only [X,V,prefixCurve,prefixClamp_eq ht,and_self]
  calc
    _ = ∫⁻z:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T z))*
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) z‖:=by
      apply lintegral_congr
      intro z
      apply weighted_labelProjected_congr s F.flow zX T k _ hbJ z
      intro t ht
      rw [hG t ht,hKe t (hJT ht)]
    _ = ∫⁻t in Ioo (0:ℝ) T,∫⁻σ in Ioo (0:ℝ) t,∫⁻n:Sphere,
        ENNReal.ofReal (b t)*physicalDyadicMovingDensity s X V K T w k (t,σ,n) ∂sphereMeasure:=by
      rw [F.labelConeKernel_triangle_weighted_norm hs hT zX
        (F.projectedDyadicRateKernel_continuousOn zX k (F.prefixAngular_regular hs hT hw zX).2.1) hb]
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro t ht
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro σ hσ
      apply lintegral_congr
      intro n
      by_cases htJ:t∈J
      · rw [mul_assoc,projectedDyadicRateKernel_polar_moving_density F.flow zX s T w k K hσ.2 (hG t htJ) n]
        unfold physicalDyadicMovingDensity
        rw [(he t (Ioo_subset_Icc_self ht)).1,(he t (Ioo_subset_Icc_self ht)).2]
      · simp only [hbJ t htJ,ENNReal.ofReal_zero,zero_mul]
    _ ≤ (∫⁻t in J,ENNReal.ofReal (b t)*ENNReal.ofReal ‖K t‖)*
        ENNReal.ofReal (1962934272*C*(p*θ)^3*φ/w*
          (representativeClosedBin T w k).rmax*((representativeClosedBin T w k).rmax-
            (representativeClosedBin T w k).rmin)) :=
      physicalDyadicMoving_triangle_near hs hV hK hJ hJT hw hC hp hθ hφ hφ1 hsmall
        hDlo hDhi hd (fun t ht=>by rw [(he t (hJT ht)).2]; exact hband t ht)
        (fun t ht=>by rw [(he t (hJT ht)).2]; exact hv t ht) hdensity hb.ennreal_ofReal
        (fun t ht=>by rw [hbJ t ht,ENNReal.ofReal_zero])
    _ = _:=by
      congr 1
      apply setLIntegral_congr_fun hJ
      intro t ht
      dsimp only
      rw [hKe t (hJT ht)]
lemma Admissible.label_moving_primitive_near_constant {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w p θ φ : ℝ) (k:Fin 4→ℕ),
      MeasurableSet J → J⊆Icc 0 T → 0<w → 0≤ p → 0≤θ → 0<φ → φ≤1 → θ≤φ →
      φ^2/2≤(representativeClosedBin T w k).Dmin →
      (representativeClosedBin T w k).Dmax≤8*φ^2 →
      (representativeClosedBin T w k).dmax≤8*θ^2 →
      (representativeClosedBin T w k).qmax≤ p →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀b:ℝ→ℝ,Measurable b → (∀t∉J,b t=0) →
      (∫⁻z:ℝ×Phase,ENNReal.ofReal (b (labelReceiverTime F.flow zX T z))*
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T
          (projectedDyadicRateKernel F.flow zX T k
          (fun t=>angularDerivativeCLM w (zX t).2 (zX.force t))) z‖)≤
      (∫⁻t in J,ENNReal.ofReal (b t)*ENNReal.ofReal ‖(zX.force t)‖)*
        ENNReal.ofReal (C*(p*θ)^3*φ/w*
          (representativeClosedBin T w k).rmax*((representativeClosedBin T w k).rmax-
            (representativeClosedBin T w k).rmin)):=by
  obtain ⟨C,hC,hb⟩:=hd₀.uniform_particle_density_constant
  refine ⟨1962934272*C,by positivity,?_⟩
  intro s T F hs hT h0 zX J w p θ φ k hJ hJT hw hp hθ hφ hφ1 hsmall hDlo hDhi hd hq hband hv b hbm hbJ
  apply F.label_moving_primitive_near hs hT zX hJ hJT hw hC hp hθ hφ hφ1 hsmall hDlo hDhi hd hband hv _ hbm hbJ
  intro z hz
  exact coneBin_density_small_bound (sphere_norm z.2.2).le hp hθ hC hq hd
    (fun v=>(hb s T F hs h0 z.2.1 ⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩ _).2)
lemma selected_representative_moving_bound {T C w:ℝ} {k:Fin 4→ℕ} {N:ℕ}
    (hC:0≤ C) (hw:0≤ w) (h0:k 0<N) (h1:k 1<N)
    (hsel:sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1):C*(sourceRepresentative (k 0)*cappedRepresentative (k 1))^3*
      cappedRepresentative (k 2)/w*(representativeClosedBin T w k).rmax*
      ((representativeClosedBin T w k).rmax-(representativeClosedBin T w k).rmin)≤
      (4*C*Real.sqrt (max 1 T)/w)*directionWeightMajorant N k:=by
  have hT:0 < max (1:ℝ) T:=zero_lt_one.trans_le (le_max_left _ _)
  have hp:0<sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
  have hc (i:Fin 4):0<cappedRepresentative (k i):=by dsimp [cappedRepresentative]; positivity
  have hb:=selected_moving_coefficient hC hp.le (hc 1).le (hc 2).le hw
    (mul_nonneg hT.le (hc 3).le) hsel
    (R:=(representativeClosedBin T w k).rmax) (r:=(representativeClosedBin T w k).rmin)
    (by exact mul_nonneg (mul_nonneg (by norm_num) hT.le) (hc 3).le)
    (by dsimp [representativeClosedBin]; nlinarith [mul_pos hT (hc 3)])
    (by dsimp [representativeClosedBin]; ring_nf; exact le_rfl)
    (by dsimp [representativeClosedBin]; nlinarith [mul_pos hT (hc 3)])
  calc
    _ ≤ 4*C*Real.sqrt (max 1 T*cappedRepresentative (k 3))*cappedRepresentative (k 2)/w:=hb
    _ = _:=by
      rw [Real.sqrt_mul hT.le]
      simp only [directionWeightMajorant,ite_eq_left h0,ite_eq_left h1,one_mul,cappedRepresentative]
      norm_num
      ring
lemma Admissible.selected_moving_bound_finite_sources {d:Datum} (hd:Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w:ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)),
      (∀k∈Q,k 0<N ∧ k 1<N ∧ cappedRepresentative (k 1)≤ cappedRepresentative (k 2) ∧
        sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) →
      MeasurableSet J → J⊆Icc 0 T → 0<w →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀b:ℝ→ℝ,Measurable b → (∀t∉J,b t=0) →
      (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖angularDerivativeCLM w (zX (labelReceiverTime F.flow zX T p)).2
        (zX.force (labelReceiverTime F.flow zX T p))
        (labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)‖)≤
      (∫⁻t in J,ENNReal.ofReal |b t| * ENNReal.ofReal ‖(zX.force t)‖)*ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2/w):=by
  classical
  obtain ⟨C,hC,hnear⟩:=hd.label_moving_primitive_near_constant
  refine ⟨32*C,by positivity,?_⟩
  intro s T F hs hT h0 zX J w N Q hQ hJ hJT hw hband hv b hb hbJ
  let G:=prefixAngularRate s F.flow T w hw zX
  let W:=∫⁻t in J,ENNReal.ofReal |b t| * ENNReal.ofReal ‖(zX.force t)‖
  have hG:=(F.prefixAngular_regular hs hT hw zX).2.1
  have hGe:∀t∈J,G t=angularDerivativeCLM w (zX t).2 (zX.force t) :=
    fun t ht=>(prefixAngular_highband (s:=s) hw zX (hJT ht) (hv t ht)).2
  have h0abs:∀t∉J,|b t|=0:=fun t ht=>by rw [hbJ t ht,abs_zero]
  have hbnorm (k:Fin 4→ℕ):Measurable (fun p:ℝ×Phase=>
      ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖) :=
    ((hb.comp (F.labelReceiverTime_measurable zX)).norm.ennreal_ofReal).mul
      ((F.measurable_labelConeKernel hs zX (F.projectedDyadicRateKernel_continuousOn zX k hG)).norm.ennreal_ofReal)
  have hbound (k:Fin 4→ℕ) (hk:k∈Q):(∫⁻p:ℝ×Phase,ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖)≤
      W*(ENNReal.ofReal (4*C*Real.sqrt (max 1 T)/w)*ENNReal.ofReal (directionWeightMajorant N k)):=by
    have hc (i:Fin 4):0<cappedRepresentative (k i):=by dsimp [cappedRepresentative]; positivity
    have hp:0<sourceRepresentative (k 0):=by dsimp [sourceRepresentative]; positivity
    have he:(∫⁻p:ℝ×Phase,ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖)=
      ∫⁻p:ℝ×Phase,ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
        ENNReal.ofReal ‖labelConeKernel s F.flow zX T
          (projectedDyadicRateKernel F.flow zX T k (fun t=>angularDerivativeCLM w (zX t).2 (zX.force t))) p‖:=by
      apply lintegral_congr
      intro p
      exact weighted_labelProjected_congr s F.flow zX T k (fun t ht=>hGe t ht) h0abs p
    rw [he]
    have hn:=hnear s T F hs hT h0 zX J w (sourceRepresentative (k 0))
      (cappedRepresentative (k 1)) (cappedRepresentative (k 2)) k hJ hJT hw hp.le (hc 1).le (hc 2)
      (by dsimp [cappedRepresentative]; exact pow_le_one₀ (by norm_num) (by norm_num))
      (hQ k hk).2.2.1 le_rfl le_rfl le_rfl (by
        change sourceRepresentative (k 0)/32 ≤ sourceRepresentative (k 0)
        linarith) hband hv (fun t=>|b t|) hb.norm h0abs
    refine hn.trans (mul_le_mul' (a:=W) (b:=W) le_rfl ?_)
    rw [←ENNReal.ofReal_mul (by positivity:0≤4*C*Real.sqrt (max 1 T)/w)]
    exact ENNReal.ofReal_le_ofReal
      (selected_representative_moving_bound hC hw.le (hQ k hk).1 (hQ k hk).2.1 (hQ k hk).2.2.2)
  calc
    _ = ∫⁻p:ℝ×Phase,ENNReal.ofReal ‖G (labelReceiverTime F.flow zX T p)
        (labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)‖:=by
      apply lintegral_congr
      intro p
      by_cases ht:labelReceiverTime F.flow zX T p∈J
      · rw [hGe _ ht]
      · simp only [labelWeight,hbJ _ ht,zero_mul,zero_smul,map_zero]
    _ = ∫⁻p:ℝ×Phase,∑'k:Fin 4→ℕ,Q.indicator (fun k=>
        ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
          ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖) k:=by
      apply lintegral_congr
      intro p
      exact F.selected_receiver_rate_norm_sum s zX Q b G p
    _ = ∑'k:Fin 4→ℕ,∫⁻p:ℝ×Phase,Q.indicator (fun k=>
        ENNReal.ofReal |b (labelReceiverTime F.flow zX T p)| *
          ENNReal.ofReal ‖labelConeKernel s F.flow zX T (projectedDyadicRateKernel F.flow zX T k G) p‖) k:=by
      apply lintegral_tsum
      intro k
      by_cases hk:k∈Q
      · simpa only [indicator_of_mem hk] using (hbnorm k).aemeasurable
      · simp only [indicator_of_notMem hk]
        exact aemeasurable_const
    _ ≤ ∑'k:Fin 4→ℕ,W*(ENNReal.ofReal (4*C*Real.sqrt (max 1 T)/w)*
        ENNReal.ofReal (directionWeightMajorant N k)):=by
      apply ENNReal.tsum_le_tsum
      intro k
      by_cases hk:k∈Q
      · simpa only [indicator_of_mem hk] using hbound k hk
      · simp only [indicator_of_notMem hk,lintegral_zero]
        exact bot_le
    _ = W*(ENNReal.ofReal (4*C*Real.sqrt (max 1 T)/w)*
        ∑'k:Fin 4→ℕ,ENNReal.ofReal (directionWeightMajorant N k)):=by
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left]
    _ ≤ W*(ENNReal.ofReal (4*C*Real.sqrt (max 1 T)/w)*ENNReal.ofReal (8*(N:ℝ)^2)) :=
      mul_le_mul' (a:=W) (b:=W) le_rfl (mul_le_mul' (a:=ENNReal.ofReal (4*C*Real.sqrt (max 1 T)/w))
        (b:=ENNReal.ofReal (4*C*Real.sqrt (max 1 T)/w)) le_rfl (tsum_directionWeightMajorant N))
    _ = _:=by
      rw [←ENNReal.ofReal_mul (by positivity:0≤4*C*Real.sqrt (max 1 T)/w)]
      congr 2
      ring
lemma Admissible.selected_moving_bound {d:Datum} (hd:Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w:ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)),
      (∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,1024*q (F.flow z σ).2≤(2:ℝ)^N) →
      (∀k∈Q,cappedRepresentative (k 1)≤ cappedRepresentative (k 2) ∧
        sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) →
      MeasurableSet J → J⊆Icc 0 T → 0<w →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀b:ℝ→ℝ,Measurable b → (∀t∉J,b t=0) →
      (∫⁻p:ℝ×Phase,ENNReal.ofReal ‖angularDerivativeCLM w (zX (labelReceiverTime F.flow zX T p)).2
        (zX.force (labelReceiverTime F.flow zX T p))
        (labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)‖)≤
      (∫⁻t in J,ENNReal.ofReal |b t| * ENNReal.ofReal ‖(zX.force t)‖)*ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2/w):=by
  obtain ⟨C,hC,hb⟩:=hd.selected_moving_bound_finite_sources
  refine ⟨C,hC,?_⟩
  intro s T F hs hT h0 zX J w N Q hP hQ hJ hJT hw hband hv b hbm hbJ
  have he:(fun p:ℝ×Phase=>labelWeight F.flow zX T Q b p • actualLabelRatePrimitive s F.flow zX T p)=
      fun p:ℝ×Phase=>labelWeight F.flow zX T (Q∩{k | k 0<N ∧ k 1<N}) b p • actualLabelRatePrimitive s F.flow zX T p :=
    funext (F.labelWeight_rate_source_truncate s zX N hP Q b)
  simp_rw [congr_fun he]
  exact hb s T F hs hT h0 zX J w N _ (fun k hk=>⟨hk.2.1,hk.2.2,hQ k hk.1⟩)
    hJ hJT hw hband hv b hbm hbJ
lemma directionWeight_deriv_outside {a b ℓ t:ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a)
    (ht:t∉Icc a b):deriv (directionWeight a b ℓ) t=0 :=
  deriv_of_notMem_tsupport (fun h=>ht (directionWeight_tsupport hℓ hab h))
lemma directionWeight_lvariation {a b ℓ : ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a)
    {J:Set ℝ} (hJ:Icc a b⊆J):(∫⁻t in J,ENNReal.ofReal |deriv (directionWeight a b ℓ) t|)=2:=by
  have hs:Function.support (fun t=>ENNReal.ofReal |deriv (directionWeight a b ℓ) t|)⊆Icc a b:=by
    intro t ht
    by_contra hn
    exact ht (by dsimp only; rw [directionWeight_deriv_outside hℓ hab hn,abs_zero,ENNReal.ofReal_zero])
  rw [setLIntegral_eq_of_support_subset (hs.trans hJ),←setLIntegral_eq_of_support_subset hs]
  have hi:IntervalIntegrable (fun t=>|deriv (directionWeight a b ℓ) t|) volume a b :=
    ((directionWeight_lipschitz a b ℓ).lipschitzOnWith (s:=uIcc a b)).absolutelyContinuousOnInterval.intervalIntegrable_deriv.norm
  rw [←ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Icc_of_le (show a≤ b by linarith)).mp hi)
    (ae_of_all _ (fun t=>abs_nonneg _)),integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (show a≤ b by linarith),directionWeight_total_variation hℓ hab]
  norm_num
lemma directionWeight_ne_zero_interior {a b ℓ t:ℝ} (hℓ : 0<ℓ) (hab:2*ℓ≤ b-a)
    (ht:directionWeight a b ℓ t≠0):t∈Ioo a b:=by
  have hc:t∈Icc a b:=directionWeight_tsupport hℓ hab (subset_closure ht)
  refine ⟨lt_of_le_of_ne hc.1 ?_,lt_of_le_of_ne hc.2 ?_⟩
  · intro he
    subst t
    exact ht (directionWeight_endpoints hℓ hab).1
  · intro he
    subst t
    exact ht (directionWeight_endpoints hℓ hab).2
lemma directionWeight_sum_le_one {ι : Type*} (S:Finset ι) (a b ℓ : ι→ℝ)
    (hℓ : ∀i∈S,0<ℓ i) (hlen:∀i∈S,2*ℓ i≤ b i-a i)
    (hdis:(S:Set ι).Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))) (t:ℝ):∑i∈S,directionWeight (a i) (b i) (ℓ i) t≤1:=by
  classical
  by_cases hz:∀i∈S,directionWeight (a i) (b i) (ℓ i) t=0
  · simp only [Finset.sum_eq_zero hz,zero_le_one]
  · push Not at hz
    obtain ⟨i,hi,hit⟩:=hz
    rw [Finset.sum_eq_single i]
    · exact (directionWeight_bounds (hℓ i hi) (hlen i hi)).2
    · intro j hj hji
      by_contra hn
      exact Set.disjoint_left.mp (hdis hi hj (Ne.symm hji))
        (directionWeight_ne_zero_interior (hℓ i hi) (hlen i hi) hit)
        (directionWeight_ne_zero_interior (hℓ j hj) (hlen j hj) hn)
    · exact fun hn=>(hn hi).elim
lemma directionWeight_sum_ofReal_le_one {ι : Type*} (S:Finset ι) (a b ℓ : ι→ℝ)
    (hℓ : ∀i∈S,0<ℓ i) (hlen:∀i∈S,2*ℓ i≤ b i-a i)
    (hdis:(S:Set ι).Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))) (t:ℝ):∑i∈S,ENNReal.ofReal |directionWeight (a i) (b i) (ℓ i) t|≤1:=by
  have hn:∀i∈S,0≤ directionWeight (a i) (b i) (ℓ i) t :=
    fun i hi=>(directionWeight_bounds (hℓ i hi) (hlen i hi)).1
  simp_rw [Finset.sum_congr rfl (fun i hi=>congrArg ENNReal.ofReal (abs_of_nonneg (hn i hi)))]
  rw [←ENNReal.ofReal_sum_of_nonneg hn]
  exact (ENNReal.ofReal_le_ofReal (directionWeight_sum_le_one S a b ℓ hℓ hlen hdis t)).trans_eq (by norm_num)
lemma directionWeight_sum_kernel {ι : Type*} (S:Finset ι) (a b ℓ : ι→ℝ)
    (hℓ : ∀i∈S,0<ℓ i) (hlen:∀i∈S,2*ℓ i≤ b i-a i)
    (hdis:(S:Set ι).Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    {J:Set ℝ} {g:ℝ→ℝ≥0∞} (hg:AEMeasurable g (volume.restrict J)):(∑i∈S,∫⁻t in J,ENNReal.ofReal |directionWeight (a i) (b i) (ℓ i) t| * g t)≤∫⁻t in J,g t:=by
  have hm (i : ι):AEMeasurable (fun t=>ENNReal.ofReal |directionWeight (a i) (b i) (ℓ i) t| * g t) (volume.restrict J):=by
    apply AEMeasurable.mul
    · have hc:Continuous (fun t=>ENNReal.ofReal |directionWeight (a i) (b i) (ℓ i) t|) :=
        ENNReal.continuous_ofReal.comp ((directionWeight_lipschitz (a i) (b i) (ℓ i)).continuous.abs)
      exact hc.measurable.aemeasurable
    · exact hg
  rw [←lintegral_finsetSum' S (fun i _=>hm i)]
  apply lintegral_mono
  intro t
  dsimp only
  rw [←Finset.sum_mul]
  exact (mul_le_mul' (directionWeight_sum_ofReal_le_one S a b ℓ hℓ hlen hdis t) le_rfl).trans_eq (one_mul _)
def selectedAngularMovingCost (s:Solution) (α : Phase→ℝ→Phase) {T₀ : ℝ} (zX : ReceiverCurve T₀)
    (T w:ℝ) (Q:Set (Fin 4→ℕ)) (b:ℝ→ℝ):ℝ≥0∞ :=
  ∫⁻p:ℝ×Phase,ENNReal.ofReal ‖angularDerivativeCLM w (zX (labelReceiverTime α zX T p)).2
    (zX.force (labelReceiverTime α zX T p))
    (labelWeight α zX T Q b p • actualLabelRatePrimitive s α zX T p)‖
def selectedAngularWeightCost (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (T w:ℝ) (Q:Set (Fin 4→ℕ)) (b:ℝ→ℝ):ℝ≥0∞ :=
  ∫⁻p:ℝ×Phase,ENNReal.ofReal ‖angularMultiplierCLM w (zX (labelReceiverTime α zX T p)).2
    (labelWeight α zX T Q (deriv b) p • actualLabelRatePrimitive s α zX T p)‖
lemma PhaseFlowOn.aemeasurable_receiver_force {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T):AEMeasurable (fun t=>ENNReal.ofReal ‖(zX.force t)‖) (volume.restrict J):=by
  have hc:Continuous (fun t=>ENNReal.ofReal ‖prefixMomentumForce s F.flow T zX t‖) :=
    ENNReal.continuous_ofReal.comp ((F.continuous_prefixMomentumForce hs hT zX).norm)
  apply hc.measurable.aemeasurable.congr
  filter_upwards [ae_restrict_mem hJ] with t ht
  simp only [prefixMomentumForce,prefixFlow,prefixClamp_eq (hJT ht)]
lemma Admissible.direction_family_moving_bound {d:Datum} (hd:Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w:ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)),
      (∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,1024*q (F.flow z σ).2≤(2:ℝ)^N) →
      (∀k∈Q,cappedRepresentative (k 1)≤ cappedRepresentative (k 2) ∧
        sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) →
      MeasurableSet J → J⊆Icc 0 T → 0<w →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀(ι : Type) (S:Finset ι) (a b ℓ : ι→ℝ),
      (∀i∈S,0<ℓ i) → (∀i∈S,2*ℓ i≤ b i-a i) → (∀i∈S,Icc (a i) (b i)⊆J) →
      (S:Set ι).Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) →
      (∑i∈S,selectedAngularMovingCost s F.flow zX T w Q (directionWeight (a i) (b i) (ℓ i)))≤
      (∫⁻t in J,ENNReal.ofReal ‖(zX.force t)‖)*
        ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2/w):=by
  obtain ⟨C,hC,hb⟩:=hd.selected_moving_bound
  refine ⟨C,hC,?_⟩
  intro s T F hs hT h0 zX J w N Q hP hQ hJ hJT hw hband hv ι S a b ℓ hℓ hlen hcell hdis
  have hi (i : ι) (hi:i∈S):=hb s T F hs hT h0 zX J w N Q hP hQ hJ hJT hw hband hv
    (directionWeight (a i) (b i) (ℓ i)) (directionWeight_lipschitz _ _ _).continuous.measurable
    (fun t ht=>image_eq_zero_of_notMem_tsupport (f:=directionWeight _ _ _)
      (fun hn=>ht (hcell i hi (directionWeight_tsupport (hℓ i hi) (hlen i hi) hn))))
  calc
    _ ≤ ∑i∈S,(∫⁻t in J,ENNReal.ofReal |directionWeight (a i) (b i) (ℓ i) t| *
        ENNReal.ofReal ‖(zX.force t)‖)*
        ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2/w):=Finset.sum_le_sum hi
    _ = (∑i∈S,∫⁻t in J,ENNReal.ofReal |directionWeight (a i) (b i) (ℓ i) t| *
        ENNReal.ofReal ‖(zX.force t)‖)*
        ENNReal.ofReal (C*Real.sqrt (max 1 T)*(N:ℝ)^2/w):=(Finset.sum_mul ..).symm
    _ ≤ _:=mul_le_mul' (directionWeight_sum_kernel S a b ℓ hℓ hlen hdis
      (F.aemeasurable_receiver_force hs hT zX hJ hJT)) le_rfl
lemma Admissible.direction_family_weight_bound {d:Datum} (hd:Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w:ℝ) (N:ℕ) (Q:Set (Fin 4→ℕ)),
      (∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,1024*q (F.flow z σ).2≤(2:ℝ)^N) →
      (∀k∈Q,cappedRepresentative (k 1)≤ cappedRepresentative (k 2) ∧
        sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) →
      MeasurableSet J → J⊆Icc 0 T → 0<w →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀(ι : Type) (S:Finset ι) (a b ℓ : ι→ℝ),
      (∀i∈S,0<ℓ i) → (∀i∈S,2*ℓ i≤ b i-a i) → (∀i∈S,Icc (a i) (b i)⊆J) →
      (∑i∈S,selectedAngularWeightCost s F.flow zX T w Q (directionWeight (a i) (b i) (ℓ i)))≤
        (S.card:ℝ≥0∞)*ENNReal.ofReal (2*C*Real.sqrt (max 1 T)*(N:ℝ)^2):=by
  obtain ⟨C,hC,hb⟩:=hd.selected_receiver_weight_bound
  refine ⟨C,hC,?_⟩
  intro s T F hs hT h0 zX J w N Q hP hQ hJ hJT hw hband hv ι S a b ℓ hℓ hlen hcell
  have hi (i : ι) (hi:i∈S):selectedAngularWeightCost s F.flow zX T w Q (directionWeight (a i) (b i) (ℓ i))≤
      ENNReal.ofReal (2*C*Real.sqrt (max 1 T)*(N:ℝ)^2):=by
    have hk:=hb s T F hs hT h0 zX J w N Q hP hQ hJ hJT hw hband hv
      (deriv (directionWeight (a i) (b i) (ℓ i))) (measurable_deriv _)
      (fun t ht=>directionWeight_deriv_outside (hℓ i hi) (hlen i hi) (fun hn=>ht (hcell i hi hn)))
    rw [directionWeight_lvariation (hℓ i hi) (hlen i hi) (hcell i hi)] at hk
    apply hk.trans_eq
    rw [show (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) by norm_num,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2)]
    congr 1
    ring
  simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hi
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
lemma exists_source_dyadic_count:∃C:ℝ,0≤ C ∧ ∀P:ℝ,
    0<P → 1≤ Real.log (2+P) → ∃N:ℕ,1024*P≤(2:ℝ)^N ∧ (N:ℝ)≤ C*Real.log (2+P):=by
  obtain ⟨C,hC,hcount⟩:=exists_far_dyadic_count 0
  refine ⟨C,hC,?_⟩
  intro P hP hL
  obtain ⟨N,_hN0,hN1,_hN3,hNc⟩:=hcount P hP hL
  refine ⟨N,?_,hNc⟩
  norm_num at hN1
  linarith only [hN1,hP]
lemma Admissible.direction_family_moving_log_bound {d:Datum} (hd:Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w P:ℝ) (Q:Set (Fin 4→ℕ)),
      0<P → 1≤ Real.log (2+P) →
      (∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,q (F.flow z σ).2≤ P) →
      (∀k∈Q,cappedRepresentative (k 1)≤ cappedRepresentative (k 2) ∧
        sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) →
      MeasurableSet J → J⊆Icc 0 T → 0<w →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀(ι : Type) (S:Finset ι) (a b ℓ : ι→ℝ),
      (∀i∈S,0<ℓ i) → (∀i∈S,2*ℓ i≤ b i-a i) → (∀i∈S,Icc (a i) (b i)⊆J) →
      (S:Set ι).Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))) →
      (∑i∈S,selectedAngularMovingCost s F.flow zX T w Q (directionWeight (a i) (b i) (ℓ i)))≤
      (∫⁻t in J,ENNReal.ofReal ‖(zX.force t)‖)*
        ENNReal.ofReal (C*Real.sqrt (max 1 T)*(Real.log (2+P))^2/w):=by
  obtain ⟨Cb,hCb,hb⟩:=hd.direction_family_moving_bound
  obtain ⟨Cn,hCn,hcount⟩:=exists_source_dyadic_count
  refine ⟨Cb*Cn^2,by positivity,?_⟩
  intro s T F hs hT h0 zX J w P Q hP hL hsource hQ hJ hJT hw hband hv ι S a b ℓ hℓ hlen hcell hdis
  obtain ⟨N,hN,hNc⟩:=hcount P hP hL
  have hsourceN:∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,1024*q (F.flow z σ).2≤(2:ℝ)^N:=by
    intro z hz σ hσ
    exact (mul_le_mul_of_nonneg_left (hsource z hz σ hσ) (by norm_num)).trans hN
  have hh:=hb s T F hs hT h0 zX J w N Q hsourceN hQ hJ hJT hw hband hv ι S a b ℓ hℓ hlen hcell hdis
  apply hh.trans
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Cb*Real.sqrt (max 1 T)*(Cn*Real.log (2+P))^2/w:=by gcongr
    _ = _:=by ring
lemma Admissible.direction_family_weight_log_bound {d:Datum} (hd:Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX : ReceiverCurve T) (J:Set ℝ) (w P:ℝ) (Q:Set (Fin 4→ℕ)),
      0<P → 1≤ Real.log (2+P) →
      (∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,q (F.flow z σ).2≤ P) →
      (∀k∈Q,cappedRepresentative (k 1)≤ cappedRepresentative (k 2) ∧
        sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1) →
      MeasurableSet J → J⊆Icc 0 T → 0<w →
      (∀t∈J,q (zX t).2∈Icc (w/8) (8*w)) →
      (∀t∈J,w/16≤‖(zX t).2‖) →
      ∀(ι : Type) (S:Finset ι) (a b ℓ : ι→ℝ),
      (∀i∈S,0<ℓ i) → (∀i∈S,2*ℓ i≤ b i-a i) → (∀i∈S,Icc (a i) (b i)⊆J) →
      (∑i∈S,selectedAngularWeightCost s F.flow zX T w Q (directionWeight (a i) (b i) (ℓ i)))≤
        (S.card:ℝ≥0∞)*ENNReal.ofReal (2*C*Real.sqrt (max 1 T)*(Real.log (2+P))^2):=by
  obtain ⟨Cb,hCb,hb⟩:=hd.direction_family_weight_bound
  obtain ⟨Cn,hCn,hcount⟩:=exists_source_dyadic_count
  refine ⟨Cb*Cn^2,by positivity,?_⟩
  intro s T F hs hT h0 zX J w P Q hP hL hsource hQ hJ hJT hw hband hv ι S a b ℓ hℓ hlen hcell
  obtain ⟨N,hN,hNc⟩:=hcount P hP hL
  have hsourceN:∀z,s.f (0,z)≠0→∀σ∈Icc 0 T,1024*q (F.flow z σ).2≤(2:ℝ)^N:=by
    intro z hz σ hσ
    exact (mul_le_mul_of_nonneg_left (hsource z hz σ hσ) (by norm_num)).trans hN
  have hh:=hb s T F hs hT h0 zX J w N Q hsourceN hQ hJ hJT hw hband hv ι S a b ℓ hℓ hlen hcell
  apply hh.trans
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2*Cb*Real.sqrt (max 1 T)*(Cn*Real.log (2+P))^2:=by gcongr
    _ = _:=by ring
def directionSelection (T:ℝ):Set (Fin 4→ℕ) :=
  {k | cappedRepresentative (k 1)≤(1/1024)*cappedRepresentative (k 2) ∧
    sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1}
end
end OAI.RVM

namespace OMA.Leaf_H1_R1_H2_R1_H2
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

lemma cancel_rate_prim (χ k D g0 r : ℝ) (hk : k ≠ 0) :
    χ * (k / D) * g0 * (r * k)⁻¹ = χ * (g0 / r) / D := by
  field_simp [hk]

set_option maxHeartbeats 1200000 in
theorem leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  intro g H hg_sm hg_cp hg_nn s q v d e dc cr
  let dat : OAI.RVM.Datum := ⟨g, 0⟩
  have hd : OAI.RVM.Admissible dat := ⟨hg_sm, hg_cp, hg_nn, le_rfl⟩
  obtain ⟨Cm, hCm, hmove⟩ := hd.direction_family_moving_log_bound
  obtain ⟨Cw, hCw, hweight⟩ := hd.direction_family_weight_log_bound
  let C : ℝ := (2 * Cw + Cm) * Real.sqrt (max 1 H)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro P hP L f E B T G Z K hTH J LF dr hG hfEB hsur_Z hKc
    a b w ha0 hbT hw0 hZbw W sc E0 dm bt wr N x y l dw hcell hdis
  rcases eq_or_lt_of_le hTH.1 with rfl | hTpos
  · have hdm : dm = ∅ := by
      ext p
      simp only [dm, E0, Set.mem_setOf_eq, E0_eq_empty_of_zero, ne_eq, not_true_eq_false,
        Set.mem_empty_iff_false]
    simp [hdm]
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
        (fun t ht => (hsur_Z t ht).1)
    have hs : OAI.RVM.EnergyPrefix sol T := ⟨htp, le_rfl⟩
    let zX : OAI.RVM.ReceiverCurve T :=
      { atTime := Z
        ode := fun t ht => ((hsur_Z t ht).2.2).fst
        cont := fun t ht => ((hsur_Z t ht).2.2).continuousWithinAt
        force := K
        ode_snd := fun t ht => ((hsur_Z t ht).2.2).snd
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
      have h1024 := (hsur_Z σ hσ).2.1 (F.flow z σ) hfz
      have hq0 := (OAI.RVM.q_pos (F.flow z σ).2).le
      change OAI.RVM.q (F.flow z σ).2 ≤ P
      dsimp only [OAI.RVM.q, q, s] at h1024 hq0 ⊢
      linarith
    let Q : Set (Fin 4 → ℕ) := OAI.RVM.directionSelection T
    have hsc_eq : sc = OAI.RVM.stateCutoff T Q := sc_eq_stateCutoff T
    have hQ : ∀ k ∈ Q,
        OAI.RVM.cappedRepresentative (k 1) ≤ OAI.RVM.cappedRepresentative (k 2) ∧
        OAI.RVM.sourceRepresentative (k 0) * OAI.RVM.cappedRepresentative (k 1) *
          Real.sqrt (max 1 T * OAI.RVM.cappedRepresentative (k 3)) ≤ 1 := by
      intro k hk
      refine ⟨hk.1.trans ?_, hk.2⟩
      have hp : 0 ≤ OAI.RVM.cappedRepresentative (k 2) := by
        dsimp [OAI.RVM.cappedRepresentative]; positivity
      linarith
    have hJ : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha0 hbT
    have hq_band : ∀ t ∈ Icc a b, OAI.RVM.q (zX t).2 ∈ Icc (w / 8) (8 * w) :=
      fun t ht => (hZbw t ht).1
    have hnorm_band : ∀ t ∈ Icc a b, w / 16 ≤ ‖(zX t).2‖ :=
      fun t ht => by have := (hZbw t ht).2; dsimp only [zX]; linarith
    have hcell_sub : ∀ m ∈ (Finset.univ : Finset (Fin N)), Icc (x m) (y m) ⊆ Icc a b :=
      fun m _ t ht => ⟨(hcell m).2.2.1.trans ht.1, ht.2.trans (hcell m).2.2.2⟩
    have hdis_set : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).Pairwise
        (fun i j => Disjoint (Ioo (x i) (y i)) (Ioo (x j) (y j))) := by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      intro t hti htj
      rcases hdis i j hij with h1 | h2 <;> linarith [hti.1, hti.2, htj.1, htj.2]
    have hL1 : 1 ≤ Real.log (2 + P) := hL1_of_hP hP
    have hP0 : 0 < P := zero_lt_one.trans_le hP
    have hdw_eq : ∀ m : Fin N, dw m = OAI.RVM.directionWeight (x m) (y m) (l m) := fun _ => rfl
    have hprim_eq : ∀ p ∈ dm,
        OAI.RVM.labelReceiverTime F.flow zX T p = bt p ∧
        OAI.RVM.labelSelectedCutoff F.flow zX T Q p •
          OAI.RVM.actualLabelRatePrimitive sol F.flow zX T p = wr p := by
      intro p hdm
      have hbr := branch_bridge hTpos F zX G hFG p
      have hp : p ∈ OAI.RVM.labelBranchDomain F.flow zX T := hbr.1.mp hdm
      have hpj : p ∈ OAI.RVM.jointBranchDomain F.flow zX T := hp
      obtain ⟨hbt_eq, hbt_mem, hfg_p⟩ := hbr.2 hp
      have hbt_Z : OAI.RVM.branchTime F.flow Z p.2 T p.1 = bt p := hbt_eq.symm
      have hbt_zX : OAI.RVM.branchTime F.flow zX p.2 T p.1 = bt p := hbt_eq.symm
      have hn : ‖OAI.RVM.branchDirection F.flow zX p.2 T p.1‖ = 1 :=
        F.branchDirection_norm zX p.2 hp.1 hp.2
      have hk0 : 0 < 1 - ⟪OAI.RVM.branchDirection F.flow zX p.2 T p.1,
          OAI.RVM.velocity (F.flow p.2 p.1).2⟫ := by
        simpa only [OAI.RVM.dot_eq_inner] using OAI.RVM.cone_denom_pos (F.flow p.2 p.1).2 _ hn
      have hr0 : bt p - p.1 ≠ 0 := by
        have h1 : p.1 < bt p := by change p.1 < sSup (E0 p); rw [hbt_eq]; exact hbt_mem.1
        exact (sub_pos.mpr h1).ne'
      have hτ : OAI.RVM.labelReceiverTime F.flow zX T p = bt p := by
        dsimp only [OAI.RVM.labelReceiverTime]
        rw [Set.indicator_of_mem hp, hbt_zX]
      have hχ : OAI.RVM.labelSelectedCutoff F.flow zX T Q p =
          sc (bt p - p.1, (bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1), (G p.2 p.1).2, (Z (bt p)).2) := by
        rw [hsc_eq]
        dsimp only [OAI.RVM.labelSelectedCutoff, OAI.RVM.actualCutoffCoordinates,
          OAI.RVM.stateCutoff, OAI.RVM.branchDirection]
        rw [Set.indicator_of_mem hpj]
        dsimp only [zX]
        simp only [hbt_Z, hfg_p]
      refine ⟨hτ, ?_⟩
      rw [hχ]
      dsimp only [OAI.RVM.actualLabelRatePrimitive, OAI.RVM.actualLabelPrimitive,
        OAI.RVM.retardedPrimitive, OAI.RVM.signedPrimitive, OAI.RVM.branchRate,
        OAI.RVM.branchDirection]
      rw [Set.indicator_of_mem hp, hf0 p.2, smul_smul, smul_smul, smul_smul]
      have hk0' : 1 - ⟪(bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1), v (G p.2 p.1).2⟫ ≠ 0 := by
        dsimp only [OAI.RVM.branchDirection, OAI.RVM.velocity, OAI.RVM.q, zX, v, q, s] at hk0 ⊢
        rw [hbt_Z, hfg_p] at hk0
        exact hk0.ne'
      rw [show OAI.RVM.velocity = v from rfl]
      dsimp only [zX, dat, wr, d]
      simp only [OAI.RVM.dot_eq_inner, hbt_Z, hfg_p]
      congr 1
      exact cancel_rate_prim _ _ _ _ _ hk0'
    have hwt_m : ∀ m : Fin N,
        (∫⁻ p, dm.indicator (fun p => e ‖W (bt p) (deriv (dw m) (bt p) • wr p)‖) p) ≤
        OAI.RVM.selectedAngularWeightCost sol F.flow zX T w Q
          (OAI.RVM.directionWeight (x m) (y m) (l m)) := by
      intro m
      refine lintegral_mono fun p => ?_
      by_cases hdm : p ∈ dm
      · obtain ⟨hτ, hpr⟩ := hprim_eq p hdm
        rw [Set.indicator_of_mem hdm]
        dsimp only [OAI.RVM.selectedAngularWeightCost, OAI.RVM.labelWeight, e, zX, W]
        rw [← hdw_eq m, mul_smul, hτ, hpr, am_eq_clm]
      · have hp : p ∉ OAI.RVM.labelBranchDomain F.flow zX T :=
          fun h => hdm ((branch_bridge hTpos F zX G hFG p).1.mpr h)
        rw [Set.indicator_of_notMem hdm]
        dsimp only [OAI.RVM.selectedAngularWeightCost, OAI.RVM.actualLabelRatePrimitive,
          OAI.RVM.actualLabelPrimitive]
        rw [Set.indicator_of_notMem hp, smul_zero, smul_zero, map_zero, norm_zero, ENNReal.ofReal_zero]
    have hmov_m : ∀ m : Fin N,
        (∫⁻ p, dm.indicator (fun p => e ‖deriv (fun r => W r (dw m (bt p) • wr p)) (bt p)‖) p) ≤
        OAI.RVM.selectedAngularMovingCost sol F.flow zX T w Q
          (OAI.RVM.directionWeight (x m) (y m) (l m)) := by
      intro m
      refine lintegral_mono fun p => ?_
      by_cases hdm : p ∈ dm
      · obtain ⟨hτ, hpr⟩ := hprim_eq p hdm
        have hbr := branch_bridge hTpos F zX G hFG p
        have hp : p ∈ OAI.RVM.labelBranchDomain F.flow zX T := hbr.1.mp hdm
        obtain ⟨hbt_eq, hbt_mem, _⟩ := hbr.2 hp
        have hbt_Ioo : bt p ∈ Ioo 0 T := by
          change sSup (E0 p) ∈ Ioo 0 T; rw [hbt_eq]
          exact ⟨hp.1.1.1.trans hbt_mem.1, hbt_mem.2⟩
        rw [Set.indicator_of_mem hdm]
        dsimp only [OAI.RVM.selectedAngularMovingCost, OAI.RVM.labelWeight, e]
        rw [← hdw_eq m, mul_smul, hτ, hpr]
        by_cases hdw0 : dw m (bt p) = 0
        · rw [hdw0, zero_smul, map_zero]
          have hfun0 : (fun r => W r (0 : Vec)) = fun _ => (0 : Vec) := by
            funext r; dsimp only [W]; rw [am_eq_clm, map_zero]
          rw [hfun0, deriv_const]
        · have htc : bt p ∈ Icc a b := hcell_sub m (Finset.mem_univ m)
            (Ioo_subset_Icc_self (OAI.RVM.directionWeight_ne_zero_interior
              (hcell m).1 (hcell m).2.1 (by rwa [← hdw_eq m])))
          have hZd : HasDerivAt (fun r => (Z r).2) (K (bt p)) (bt p) :=
            (((hsur_Z (bt p) (Ioo_subset_Icc_self hbt_Ioo)).2.2).hasDerivAt
              (Icc_mem_nhds hbt_Ioo.1 hbt_Ioo.2)).snd
          have hv_ne : (Z (bt p)).2 ≠ 0 :=
            norm_pos_iff.mp (by have := (hZbw (bt p) htc).2; linarith)
          have hfun_eq : (fun r => W r (dw m (bt p) • wr p)) =
              fun r => OAI.RVM.angularMultiplier w (Z r).2 (dw m (bt p) • wr p) := by
            funext r; dsimp only [W]; rw [am_eq_clm, OAI.RVM.angularMultiplierCLM_apply]
          dsimp only [zX]
          rw [hfun_eq, (OAI.RVM.hasDerivAt_angularMultiplier hZd hv_ne w _).deriv,
            OAI.RVM.angularDerivativeCLM_apply]
      · have hp : p ∉ OAI.RVM.labelBranchDomain F.flow zX T :=
          fun h => hdm ((branch_bridge hTpos F zX G hFG p).1.mpr h)
        rw [Set.indicator_of_notMem hdm]
        dsimp only [OAI.RVM.selectedAngularMovingCost, OAI.RVM.actualLabelRatePrimitive,
          OAI.RVM.actualLabelPrimitive]
        rw [Set.indicator_of_notMem hp, smul_zero, smul_zero, map_zero, norm_zero, ENNReal.ofReal_zero]
    rw [Finset.sum_add_distrib]
    have hw_bnd := (Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hwt_m m).trans
      (hweight sol T F hs hTpos.le hf0 zX (Icc a b) w P Q hP0 hL1 hsource hQ
        measurableSet_Icc hJ hw0 hq_band hnorm_band (Fin N) Finset.univ x y l
        (fun m _ => (hcell m).1) (fun m _ => (hcell m).2.1) hcell_sub)
    have hm_bnd := (Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => hmov_m m).trans
      (hmove sol T F hs hTpos.le hf0 zX (Icc a b) w P Q hP0 hL1 hsource hQ
        measurableSet_Icc hJ hw0 hq_band hnorm_band (Fin N) Finset.univ x y l
        (fun m _ => (hcell m).1) (fun m _ => (hcell m).2.1) hcell_sub hdis_set)
    have hT_le : Real.sqrt (max 1 T) ≤ Real.sqrt (max 1 H) :=
      Real.sqrt_le_sqrt (max_le_max_left 1 hTH.2)
    have hL_nn : 0 ≤ L := sq_nonneg _
    have h1 : ((Finset.univ : Finset (Fin N)).card : ℝ≥0∞) *
        ENNReal.ofReal (2 * Cw * Real.sqrt (max 1 T) * Real.log (2 + P) ^ 2) ≤
        ↑N * e (C * L) := by
      simp only [Finset.card_univ, Fintype.card_fin]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      dsimp only [C, L]
      refine mul_le_mul_of_nonneg_right ?_ hL_nn
      nlinarith [Real.sqrt_nonneg (max 1 T), Real.sqrt_nonneg (max 1 H)]
    have h2 : (∫⁻ t in Icc a b, ENNReal.ofReal ‖zX.force t‖) *
        ENNReal.ofReal (Cm * Real.sqrt (max 1 T) * Real.log (2 + P) ^ 2 / w) ≤
        (∫⁻ t in Icc a b, e ‖K t‖) * e (C * L / w) := by
      dsimp only [zX, e, C, L]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hL_nn) hw0.le
      nlinarith [Real.sqrt_nonneg (max 1 T), Real.sqrt_nonneg (max 1 H)]
    exact add_le_add (hw_bnd.trans h1) (hm_bnd.trans h2)

end
end OMA.Leaf_H1_R1_H2_R1_H2

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := OMA.Leaf_H1_R1_H2_R1_H2.leaf_main
