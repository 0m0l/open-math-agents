import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
lemma dyadicBump_zero_left {x:ℝ} (hx:x≤1/2):dyadicBump x=0:=by
 rw [dyadicBump,dyadicCut_one (by linarith),dyadicCut_one (by linarith),sub_self]
lemma dyadicBump_zero_right {x:ℝ} (hx:2≤x):dyadicBump x=0:=by
 rw [dyadicBump,dyadicCut_zero hx,dyadicCut_zero (by linarith),sub_self]
lemma dyadicBump_nonneg (x:ℝ):0≤dyadicBump x:=by
  by_cases hx:x≤1/2
  · rw [dyadicBump_zero_left hx]
  · exact sub_nonneg.mpr (dyadicCut_antitone (by linarith:x≤2*x))
lemma dyadicFactor_nonneg (n:ℕ) (x:ℝ):0≤dyadicFactor n x:=dyadicBump_nonneg _
lemma dyadicFactor_eq (n:ℕ) (x:ℝ):dyadicFactor n x=dyadicCut ((2:ℝ)^n*x)-dyadicCut ((2:ℝ)^(n+1)*x):=by
 simp only [dyadicFactor,dyadicBump,pow_succ]
 congr 2
 ring
lemma sum_dyadicFactor (N:ℕ) (x:ℝ):∑ n ∈ Finset.range N,dyadicFactor n x=dyadicCut x-dyadicCut ((2:ℝ)^N*x):=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [Finset.sum_range_succ,ih,dyadicFactor_eq]; ring
lemma dyadicFactor_zero_large {x:ℝ} {n:ℕ} (hn:2≤(2:ℝ)^n*x):dyadicFactor n x=0:=dyadicBump_zero_right hn
lemma dyadicFactor_eventually_zero {x:ℝ} (hx:0<x):∃ N:ℕ,∀ n,N≤n → ∀ y,x/2<y → dyadicFactor n y=0:=by
 obtain ⟨N,hN⟩:=pow_unbounded_of_one_lt (4/x) (by norm_num:(1:ℝ)<2)
 refine ⟨N,fun n hn y hy=>dyadicFactor_zero_large ?_⟩
 have hpow:=pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hn
 have hN':4<(2:ℝ)^N*x:=(div_lt_iff₀ hx).mp hN
 have hp:0<(2:ℝ)^n:=by positivity
 nlinarith [mul_le_mul_of_nonneg_right hpow hx.le]
lemma tsum_dyadicFactor {x:ℝ} (hx:0<x) (hx1:x≤1):∑' n:ℕ,dyadicFactor n x=1:=by
 obtain ⟨N,hN⟩:=dyadicFactor_eventually_zero hx
 have hz (n:ℕ) (hn:n ∉ Finset.range N):dyadicFactor n x=0 :=
  hN n (Nat.le_of_not_gt (by simpa only [Finset.mem_range] using hn)) x (by linarith)
 rw [tsum_eq_sum (s:=Finset.range N) hz,sum_dyadicFactor,dyadicCut_one hx1]
 have hN':=hN N le_rfl (x/2+ x/4) (by linarith)
 obtain ⟨M,hM⟩:=pow_unbounded_of_one_lt (2/x) (by norm_num:(1:ℝ)<2)
 have hm:2≤(2:ℝ)^(max N M)*x :=
  ((div_lt_iff₀ hx).mp hM).le.trans
   (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (le_max_right N M)) hx.le)
 have he:=sum_dyadicFactor (max N M) x
 have hs:∑ n ∈ Finset.range (max N M),dyadicFactor n x =
   ∑ n ∈ Finset.range N,dyadicFactor n x:=by
  symm
  apply Finset.sum_subset (Finset.range_mono (le_max_left N M))
  intro n _ hn
  exact hz n hn
 rw [hs,sum_dyadicFactor,dyadicCut_one hx1,dyadicCut_zero hm,sub_zero] at he
 exact he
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
lemma cone_angle_identity (v n:Vec) (hn:‖n‖=1):2*(1 - dot n (velocity v))=‖n - velocity v‖ ^ 2+(q v)⁻¹ ^ 2:=by
 rw [norm_sub_sq_real,← dot_eq_inner,hn,← dot_self (velocity v),velocity_self]
 ring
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
def physicalElectricKernel (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(r^2*(1-dot n u)^3)) • (n-u) +
    (r*(1-dot n u)^3)⁻¹ • ((dot n b) • (n-u)-(1-dot n u) • b)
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
lemma cross_normal_decomposition (u n B:Vec):dot n n • cross u B = dot n u • cross n B +
      dot n (cross u B) • n + dot n B • cross u n:=by
  ext i
  fin_cases i <;> simp [cross,dot,Fin.sum_univ_succ] <;> ring
lemma magnetic_projection_identity (u n B:Vec) (hn : ‖n‖=1):velocityProjection u (cross (u-n) B) =
      -(1-dot n u) • cross n B - dot n (cross (u-n) B) • (u-n) +
        dot n B • cross u n:=by
  have hn' : dot n n=1:=by rw [dot_self,hn]; norm_num
  have hd:=cross_normal_decomposition u n B
  rw [hn',one_smul] at hd
  have hc:dot u (cross (u-n) B) = dot n (cross (u-n) B):=by
    have hh:=dot_cross_self_left (u-n) B
    rw [dot_sub_left] at hh
    linarith
  unfold velocityProjection
  rw [hc,cross_sub_left]
  have he:dot n (cross u B-cross n B) = dot n (cross u B):=by
    rw [dot_sub_right,dot_cross_self_left,sub_zero]
  rw [he]
  ext i
  have hi:=congrArg (fun w:Vec=>w i) hd
  simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hi ⊢
  linear_combination hi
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
lemma magnetic_projection_bound (v n B:Vec) (hn : ‖n‖=1) :
    ‖velocityProjection (velocity v) (cross (velocity v-n) B)‖ ≤
      3*(1-dot n (velocity v))*‖B‖+|dot n B|:=by
  let u:=velocity v
  let d:=1-dot n u
  let θ:=Real.sqrt (2*d)
  have hd:0 ≤ d:=(cone_denom_pos v n hn).le
  have ht:0 ≤ θ:=Real.sqrt_nonneg _
  have ht2 : θ^2=2*d:=Real.sq_sqrt (by positivity)
  have hk : ‖u-n‖ ≤ θ:=velocity_normal_distance_bound v n hn
  have hb : ‖cross n B‖ ≤ ‖B‖:=by simpa only [hn,one_mul] using norm_cross_le n B
  have hcn : ‖cross u n‖ ≤ 1:=by
    have hh:=norm_cross_le u n
    rw [hn,mul_one] at hh
    exact hh.trans (norm_velocity_lt_one v).le
  have hc : |dot n (cross (u-n) B)| ≤ θ*‖B‖:=by
    have hh:=abs_dot_le n (cross (u-n) B)
    rw [hn,one_mul] at hh
    exact hh.trans ((norm_cross_le (u-n) B).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg B)))
  have hmul:=mul_le_mul hc hk (norm_nonneg _) (mul_nonneg ht (norm_nonneg B))
  have hmul' : |dot n (cross (u-n) B)| *‖u-n‖ ≤ 2*d*‖B‖:=by
    calc
      _ ≤ θ*‖B‖*θ:=hmul
      _ = θ^2*‖B‖:=by ring
      _ = 2*d*‖B‖:=by rw [ht2]
  have htri:=norm_add_le (-(1-dot n u) • cross n B -
      dot n (cross (u-n) B) • (u-n)) (dot n B • cross u n)
  rw [magnetic_projection_identity _ _ _ hn]
  have hsub:=norm_sub_le (-(1-dot n u) • cross n B)
    (dot n (cross (u-n) B) • (u-n))
  simp only [norm_smul,Real.norm_eq_abs,abs_neg] at htri hsub
  rw [abs_of_nonneg hd] at hsub
  have hh₁:=mul_le_mul_of_nonneg_left hb hd
  have hh₂:=mul_le_mul_of_nonneg_left hcn (abs_nonneg (dot n B))
  dsimp only [u,d] at *
  linarith
lemma lorentz_source_acceleration_bound (v E B n:Vec) (hn : ‖n‖=1) :
    ‖fderiv ℝ velocity v (E+cross (velocity v) B)‖ ≤
      (q v)⁻¹*(goodField E B n+3*(1-dot n (velocity v))*‖B‖):=by
  rw [fderiv_velocity_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (q_pos v))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (q_pos v).le)
  have he:E+cross (velocity v) B =
      (E+cross n B)+cross (velocity v-n) B:=by
    rw [cross_sub_left]
    module
  change ‖velocityProjection (velocity v) (E+cross (velocity v) B)‖ ≤ _
  rw [he,velocityProjection_add]
  have ht:=norm_add_le (velocityProjection (velocity v) (E+cross n B))
      (velocityProjection (velocity v) (cross (velocity v-n) B))
  have hg:=velocityProjection_norm (velocity v) (E+cross n B) (norm_velocity_lt_one v).le
  have hb:=magnetic_projection_bound v n B hn
  dsimp only [goodField]
  linarith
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
lemma receiverQ_tangent_bound (w n h:Vec) (hn:‖n‖=1) (hh:dot n h=0):‖receiverQ (velocity w) n h‖≤2*Real.sqrt (2*(1-dot n (velocity w)))*‖h‖:=by
  let D:=1-dot n (velocity w)
  have hD:0≤D:=(cone_denom_pos w n hn).le
  have hD2:D≤2:=cone_denom_le_two w n hn
  have hDs:D≤Real.sqrt (2*D):=by
    nlinarith [Real.sq_sqrt (mul_nonneg (by norm_num:(0:ℝ)≤2) hD),Real.sqrt_nonneg (2*D)]
  have ha:|dot (velocity w) h|≤Real.sqrt (2*D)*‖h‖:=by
    rw [show dot (velocity w) h=dot (velocity w-n) h by rw [dot_sub_left,hh,sub_zero]]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (velocity_normal_distance_bound w n hn) (norm_nonneg h))
  calc
    _ ≤ ‖D • h‖+‖dot (velocity w) h • n‖:=norm_add_le _ _
    _ = D*‖h‖+|dot (velocity w) h|:=by rw [norm_smul,norm_smul,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hD,hn,mul_one]
    _ ≤ 2*Real.sqrt (2*D)*‖h‖:=by nlinarith [mul_le_mul_of_nonneg_right hDs (norm_nonneg h)]
def sourceNumerator (n u b:Vec):Vec:=(dot n b) • (n-u)-(1-dot n u) • b
lemma sourceNumerator_tangent (n u b:Vec) (hn : ‖n‖=1):dot n (sourceNumerator n u b)=0:=by
  simp only [sourceNumerator,dot_sub_right,dot_smul_right,dot_self,hn,one_pow]
  ring
lemma sourceNumerator_bound (v E B n:Vec) (hn : ‖n‖=1) :
    ‖sourceNumerator n (velocity v) (fderiv ℝ velocity v (E+cross (velocity v) B))‖ ≤
      5*(1-dot n (velocity v))*(q v)⁻¹*(goodField E B n+(1-dot n (velocity v))*‖B‖):=by
  let d:=1-dot n (velocity v)
  let b:=fderiv ℝ velocity v (E+cross (velocity v) B)
  have hd:0≤ d:=(cone_denom_pos v n hn).le
  have hq:0≤(q v)⁻¹:=(inv_pos.mpr (q_pos v)).le
  have hG:0≤ goodField E B n:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hb:=lorentz_source_acceleration_bound v E B n hn
  have hnb:=lorentz_source_normal_acceleration_bound v E B n hn
  have hnu : ‖n-velocity v‖≤ Real.sqrt (2*d):=by
    rw [norm_sub_rev]
    exact velocity_normal_distance_bound v n hn
  have hprod : |dot n b| *‖n-velocity v‖ ≤
      (q v)⁻¹*(2*d)*(goodField E B n+d*‖B‖):=by
    calc
      _ ≤ ((q v)⁻¹*Real.sqrt (2*d)*(goodField E B n+d*‖B‖))*Real.sqrt (2*d) :=
        mul_le_mul hnb hnu (norm_nonneg _) (by positivity)
      _ = (q v)⁻¹*(Real.sqrt (2*d))^2*(goodField E B n+d*‖B‖):=by ring
      _ = _:=by rw [Real.sq_sqrt (mul_nonneg (by norm_num:(0:ℝ)≤2) hd)]
  have hdb:=mul_le_mul_of_nonneg_left hb hd
  calc
    _ ≤ |dot n b| *‖n-velocity v‖+d*‖b‖:=by
      exact (norm_sub_le _ _).trans (by rw [norm_smul,norm_smul,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hd])
    _ ≤ _:=by nlinarith [mul_nonneg (mul_nonneg hd hq) hG]
lemma receiverQ_source_bound (w v E B n:Vec) (hn : ‖n‖=1) :
    ‖receiverQ (velocity w) n
        (sourceNumerator n (velocity v) (fderiv ℝ velocity v (E+cross (velocity v) B)))‖ ≤
      10*Real.sqrt (2*(1-dot n (velocity w)))*(1-dot n (velocity v))*(q v)⁻¹*
        (goodField E B n+(1-dot n (velocity v))*‖B‖):=by
  exact (receiverQ_tangent_bound _ _ _ hn (sourceNumerator_tangent _ _ _ hn)).trans
    (by convert mul_le_mul_of_nonneg_left (sourceNumerator_bound v E B n hn)
          (show 0≤2*Real.sqrt (2*(1-dot n (velocity w))) by positivity) using 1; ring)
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
lemma contDiff_dot_pair {k:ℕ∞ω}:ContDiff ℝ k (fun z:Vec × Vec=>dot z.1 z.2):=by
  unfold dot
  fun_prop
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
lemma forceSourceKernel_bound (r:ℝ) (n w v E B:Vec) (hr:0<r) (hn : ‖n‖=1) :
    ‖forceSourceKernel r n (velocity w) v (fderiv ℝ velocity v (E+cross (velocity v) B))‖ ≤
      (10*Real.sqrt (2*(1-dot n (velocity w))))/(r*q v*(1-dot n (velocity v)))*
        (goodField E B n+(1-dot n (velocity v))*‖B‖):=by
  have hd:=cone_denom_pos v n hn
  have hq:=q_pos v
  unfold forceSourceKernel
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (receiverQ_source_bound w v E B n hn) (by positivity)).trans_eq
  field_simp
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
lemma continuousOn_receiverQ {H:Type*} [TopologicalSpace H] {S:Set H}
    {a n h:H → Vec} (ha:ContinuousOn a S) (hn:ContinuousOn n S) (hh:ContinuousOn h S):ContinuousOn (fun p=>receiverQ (a p) (n p) (h p)) S:=by
  exact ((continuousOn_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
    (hn.prodMk ha))).smul hh).add
      (((contDiff_dot_pair (k:=1)).continuous.comp_continuousOn (ha.prodMk hh)).smul hn)
abbrev ConeKernelState:=(ℝ×ℝ)×(Vec×Phase)
def coneKernelDomain (T:ℝ):Set ConeKernelState :=
  (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ (sphere (0:Vec) 1 ×ˢ univ)
def normalisedSignedForce (r:ℝ) (a u n b:Vec):Vec :=
  ((1-dot n u)/(1-dot n a)) • receiverQ a n (normalisedElectricKernel r n u b)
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
def coneKernelInterior (T:ℝ):Set ConeKernelState :=
  coneKernelDomain T ∩ {p | p.1.2<p.1.1}
def coneCutoffState (α : Phase→ℝ→Phase) (zX : ℝ → Phase) (p:ConeKernelState):CutoffState :=
  (p.1.1-p.1.2,p.2.1,p.2.2.2,(zX p.1.1).2)
lemma PhaseFlowOn.coneCutoffState_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX : ReceiverCurve T):ContinuousOn (coneCutoffState F.flow zX) (coneKernelInterior T):=by
  exact (continuous_fst.fst.sub continuous_fst.snd).continuousOn.prodMk
    (continuous_snd.fst.continuousOn.prodMk (continuous_snd.snd.snd.continuousOn.prodMk
      (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1.1)).snd)))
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
def sourceForceConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX : ℝ → Phase)
    (p:ConeKernelState):Vec :=
  normalisedSignedForce (p.1.1-p.1.2) (velocity (zX p.1.1).2)
    (velocity p.2.2.2) p.2.1 (sourceAcceleration s (p.1.2,p.2.2))
def relativeAngleCoordinate (v w:Vec):ℝ :=
 Real.sqrt ((1-dot (velocity w) (velocity v))/2)
lemma relative_deficit_pos (v w:Vec):0<1-dot (velocity w) (velocity v):=by
 have hd:=dot_le_norm (velocity w) (velocity v)
 have hm:=mul_le_mul_of_nonneg_right (norm_velocity_lt_one w).le (norm_nonneg (velocity v))
 rw [one_mul] at hm
 linarith [norm_velocity_lt_one v]
lemma relativeAngleCoordinate_pos (v w:Vec):0<relativeAngleCoordinate v w:=by
 exact Real.sqrt_pos.mpr (div_pos (relative_deficit_pos v w) (by norm_num))
lemma relativeAngleCoordinate_le_one (v w:Vec):relativeAngleCoordinate v w≤1:=by
  apply (Real.sqrt_le_iff).mpr
  constructor
  · norm_num
  · linarith [(velocity_deficit_mem_unit2 v w).2]
lemma relativeAngleCoordinate_lower (v w:Vec):1/2≤q v*relativeAngleCoordinate v w:=by
  have hq:=q_pos v
  have hv:=norm_velocity_lt_one v
  have hdot:dot (velocity w) (velocity v)≤‖velocity v‖:=by
    calc
      _ ≤ ‖velocity w‖*‖velocity v‖:=dot_le_norm _ _
      _ ≤ 1*‖velocity v‖:=mul_le_mul_of_nonneg_right (norm_velocity_lt_one w).le (norm_nonneg _)
      _ = _:=one_mul _
  have hs:=velocity_self v
  rw [dot_self] at hs
  have hinv:(q v)^2*((q v)⁻¹)^2=1:=by field_simp
  have hd:((q v)⁻¹)^2≤2*(1-dot (velocity w) (velocity v)):=by
    nlinarith [sq_nonneg (1-‖velocity v‖)]
  have hdq:=mul_le_mul_of_nonneg_left hd (sq_nonneg (q v))
  rw [hinv] at hdq
  have hroot:=Real.sq_sqrt (div_nonneg (relative_deficit_pos v w).le (by norm_num:(0:ℝ)≤2))
  have hp:0≤q v*relativeAngleCoordinate v w:=mul_nonneg hq.le (relativeAngleCoordinate_pos _ _).le
  have hsq:1≤4*(q v*relativeAngleCoordinate v w)^2:=by
    dsimp [relativeAngleCoordinate]
    nlinarith [sq_nonneg (q v)]
  nlinarith
lemma relative_angle_index_lt {j N:ℕ} {v w:Vec} (h:DyadicBand j (relativeAngleCoordinate v w)) (hP:1024*q v≤(2:ℝ)^N):j<N:=by
 by_contra hc
 have hn:N≤j:=Nat.le_of_not_gt hc
 have hpow:(2:ℝ)^N≤(2:ℝ)^j:=pow_le_pow_right₀ (by norm_num) hn
 have hm:=mul_le_mul_of_nonneg_right (hP.trans hpow) (relativeAngleCoordinate_pos v w).le
 have hl:=relativeAngleCoordinate_lower v w
 nlinarith [h.2]
def relativePhysicalFactor (T r:ℝ) (n v w:Vec) (k:Fin 4→ℕ) (j:ℕ):ℝ :=
 dyadicMultiFactor k (physicalCutoffCoordinates T r n v w)*
  dyadicFactor j (relativeAngleCoordinate v w)
def relativeRepresentativeClosedBin (T w:ℝ) (k:Fin 4→ℕ) (j:ℕ):ClosedConeBin :=
 {representativeClosedBin T w k with
  emin:=cappedRepresentative j^2/2
  emax:=8*cappedRepresentative j^2}
lemma relativePhysicalFactor_positive_closedBin {T w t σ:ℝ} {V:ℝ→Vec} {J:Set ℝ} (ht:t∈J) (hσ:σ∈Icc 0 t) (hband:q (V t)∈Icc (w/8) (8*w)) {k:Fin 4→ℕ} {j:ℕ} {n:Sphere} {v:Vec} (hk:0<relativePhysicalFactor T (t-σ) n.1 v (V t) k j):(t,σ,n)∈physicalBinBase V (relativeRepresentativeClosedBin T w k j) J ∧ v∈coneBinMomentumSet (relativeRepresentativeClosedBin T w k j) n.1 (velocity (V t)):=by
 have h1:0<dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t)) :=
  pos_of_mul_pos_left hk (dyadicFactor_nonneg _ _)
 have h2:0<dyadicFactor j (relativeAngleCoordinate v (V t)) :=
  pos_of_mul_pos_right hk (dyadicMultiFactor_nonneg _ _)
 have hmem:=physicalCutoff_positive_closedBin ht hσ hband h1
 have hrelative:=dyadicBand_angular_range (relative_deficit_pos v (V t)).le
  (dyadicFactor_tsupport (subset_tsupport _ (ne_of_gt h2)))
 exact ⟨hmem.1,hmem.2.1,hmem.2.2.1,hrelative⟩
lemma relativePhysicalFactor_positive_indices {T r:ℝ} {v w n:Vec} {k:Fin 4→ℕ} {j N:ℕ} (hn:‖n‖=1) (hP:1024*q v≤(2:ℝ)^N) (hk:0<relativePhysicalFactor T r n v w k j):k 0<N ∧ k 1<N ∧ j<N:=by
 have h1:0<dyadicMultiFactor k (physicalCutoffCoordinates T r n v w) :=
  pos_of_mul_pos_left hk (dyadicFactor_nonneg _ _)
 have h2:0<dyadicFactor j (relativeAngleCoordinate v w) :=
  pos_of_mul_pos_right hk (dyadicMultiFactor_nonneg _ _)
 have hbase:=physicalCutoff_positive_source_indices hn hP h1
 exact ⟨hbase.1,hbase.2,relative_angle_index_lt
  (dyadicFactor_tsupport (subset_tsupport _ (ne_of_gt h2))) hP⟩
lemma exists_relative_dyadic_positive (v w:Vec):∃j:ℕ,0<dyadicFactor j (relativeAngleCoordinate v w):=by
 by_contra hn
 push Not at hn
 have hz (j:ℕ):dyadicFactor j (relativeAngleCoordinate v w)=0 :=
  le_antisymm (hn j) (dyadicFactor_nonneg _ _)
 have hh:=tsum_dyadicFactor (relativeAngleCoordinate_pos v w) (relativeAngleCoordinate_le_one v w)
 simp_rw [hz] at hh
 norm_num at hh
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
lemma direct_source_bin_bound {r p θ φ : ℝ} (n W v E B:Vec)
    (hr:0<r) (hp:0<p) (hθ : 0<θ) (hφ : 0≤φ) (hn : ‖n‖=1)
    (hq:p≤ q v) (hdlo : θ^2/2≤1-dot n (velocity v))
    (hDhi:1-dot n (velocity W)≤8*φ^2) :
    ‖forceSourceKernel r n (velocity W) v
      (fderiv ℝ velocity v (E+cross (velocity v) B))‖≤
      (80*φ/(r*p))*(goodField E B n/θ^2+‖B‖):=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity W)
  have hd:0<d:=cone_denom_pos v n hn
  have hD:0<D:=cone_denom_pos W n hn
  have hG:0≤ goodField E B n:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hsφ : Real.sqrt (2*D)≤4*φ:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by positivity,by nlinarith⟩
  have hc:10*Real.sqrt (2*D)/(r*q v)≤40*φ/(r*p):=by
    calc
      _ ≤ 10*(4*φ)/(r*p):=by gcongr
      _ = _:=by ring
  have hg:goodField E B n/d≤2*(goodField E B n/θ^2):=by
    calc
      goodField E B n/d≤ goodField E B n/(θ^2/2):=by gcongr
      _ = _:=by ring
  have hb:=forceSourceKernel_bound r n W v E B hr hn
  change _ ≤ (10*Real.sqrt (2*D))/(r*q v*d)*(goodField E B n+d*‖B‖) at hb
  calc
    _ ≤ (10*Real.sqrt (2*D))/(r*q v*d)*(goodField E B n+d*‖B‖):=hb
    _ = (10*Real.sqrt (2*D)/(r*q v))*(goodField E B n/d+‖B‖):=by field_simp
    _ ≤ (40*φ/(r*p))*(2*(goodField E B n/θ^2+‖B‖)):=by
      apply mul_le_mul hc _ (by positivity) (by positivity)
      linarith [norm_nonneg B]
    _ = _:=by ring
def physicalDirectSourceDensity (s : Solution) (X V : ℝ→Vec)
    (C : ClosedConeBin) (z : ConeCoordinate) : ℝ≥0∞ :=
  ENNReal.ofReal ((z.1-z.2.1)^2) *
    ∫⁻v in coneBinMomentumSet C z.2.2.1 (velocity (V z.1)),
      let r := z.1-z.2.1
      let n := z.2.2.1
      let W := V z.1
      let y := X z.1-r • n
      let f := s.f (z.2.1,(y,v))
      let K := s.E (z.2.1,y)+cross (velocity v) (s.B (z.2.1,y))
      ENNReal.ofReal ‖f • forceSourceKernel r n (velocity W) v (fderiv ℝ velocity v K)‖
lemma physicalDirectSourceDensity_bound {s : Solution} {X V : ℝ→Vec}
    {C : ClosedConeBin} {p θ φ : ℝ} {z : ConeCoordinate}
    (hr : 0<z.1-z.2.1) (hp : 0<p) (hθ : 0<θ) (hφ : 0≤φ)
    (hq : p≤C.qmin) (hd : θ^2/2≤C.dmin)
    (hD : 1-dot z.2.2.1 (velocity (V z.1))≤8*φ^2)
    (hf : ∀v,0 ≤ s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))) :
    physicalDirectSourceDensity s X V C z ≤
      ENNReal.ofReal ((80*φ/p)*(z.1-z.2.1)*
        (goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
          (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1/θ^2+
          ‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖))*
        physicalBinDensity s X V C z.1 z.2.1 z.2.2 := by
  let G := goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
    (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1
  let b := ‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖
  have hG : 0≤G := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hb : 0≤b := norm_nonneg _
  unfold physicalDirectSourceDensity
  calc
    _ ≤ ENNReal.ofReal ((z.1-z.2.1)^2) *
        ∫⁻v in coneBinMomentumSet C z.2.2.1 (velocity (V z.1)),
          ENNReal.ofReal ((80*φ/((z.1-z.2.1)*p))*(G/θ^2+b))*
            ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))) := by
      apply mul_le_mul' le_rfl
      apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _)
      intro v hv
      rw [←ENNReal.ofReal_mul (by positivity : 0≤(80*φ/((z.1-z.2.1)*p))*(G/θ^2+b))]
      apply ENNReal.ofReal_le_ofReal
      rw [norm_smul,Real.norm_of_nonneg (hf v)]
      calc
        _ ≤ s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))*
            ((80*φ/((z.1-z.2.1)*p))*(G/θ^2+b)) :=
          mul_le_mul_of_nonneg_left
            (direct_source_bin_bound _ _ _ _ _ hr hp hθ hφ (sphere_norm _)
              (hq.trans hv.1.1) (hd.trans hv.2.1.1) hD) (hf v)
        _ = _ := mul_comm _ _
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,
        ←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      congr 1
      field_simp [hr.ne']
      rfl
lemma physicalDirectSource_integral_bound {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0≤T) {X V:ℝ→Vec} (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T) {p θ φ:ℝ} (hp:0<p) (hθ:0<θ) (hφ:0<φ) (hr:0<B.rmin) (hq:p≤B.qmin) (hdlo:θ^2/2≤B.dmin) (hDhi:B.Dmax≤8*φ^2):(∫⁻z:ConeCoordinate,physicalDirectSourceDensity s X V B z ∂physicalBinMeasure V B J)≤ ENNReal.ofReal (80*φ/(p*θ^2))*(∫⁻z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (prefixConeGood s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B J)+ENNReal.ofReal (80/p)*(∫⁻z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*ENNReal.ofReal (prefixConeMagnetic s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B J):=by
  have hN:=physicalBinDensity_aemeasurable hs hT hX hV B hJ hJT;have hG:=hs.measurable_prefixConeGood hT hX
  have hR:Measurable (fun z:ConeCoordinate=>ENNReal.ofReal (z.1-z.2.1)):=(measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal
  have hb:(∫⁻z:ConeCoordinate,physicalDirectSourceDensity s X V B z ∂physicalBinMeasure V B J)≤
      ∫⁻z:ConeCoordinate,ENNReal.ofReal (80*φ/(p*θ^2))*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (prefixConeGood s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2)+ENNReal.ofReal (80/p)*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*ENNReal.ofReal (prefixConeMagnetic s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2)
          ∂physicalBinMeasure V B J:=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV B hJ)] with z hz
    have hzT:z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩;have hrz:0<z.1-z.2.1:=hr.trans_le hz.2.2.1.1
    have hb:=physicalDirectSourceDensity_bound (X:=X)
      hrz hp hθ hφ.le hq hdlo (hz.2.2.2.2.2.trans hDhi)
      (fun v=>hs.nonnegative _ hzT _)
    apply hb.trans_eq
    let G:=prefixConeGood s T X z
    let b:=prefixConeMagnetic s T X z
    have hG0:0≤G:=add_nonneg (norm_nonneg _) (abs_nonneg _);have hb0:0≤b:=norm_nonneg _
    have heG:goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
        (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1=G:=by
      simp [G,prefixConeGood,prefixField,prefixClamp_eq hzT]
    have heb:‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖=b:=by
      simp [b,prefixConeMagnetic,coneFoot,prefixField,prefixClamp_eq hzT]
    rw [heG,heb]
    have he:(80*φ/p)*(z.1-z.2.1)*(G/θ^2+b)=
        (80*φ/(p*θ^2))*((z.1-z.2.1)*G)+
          (80/p)*((z.1-z.2.1)*φ*b):=by ring
    rw [he,ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
    simp only [ENNReal.ofReal_mul (by positivity:0≤80*φ/(p*θ^2)),
      ENNReal.ofReal_mul (by positivity:0≤80/p),
      ENNReal.ofReal_mul (mul_nonneg hrz.le hφ.le),ENNReal.ofReal_mul hrz.le]
    dsimp only [G,b]
    ac_rfl
  refine hb.trans_eq ?_
  have hMG:AEMeasurable (fun z:ConeCoordinate=>
      ENNReal.ofReal (80*φ/(p*θ^2))*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (prefixConeGood s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2))
      (physicalBinMeasure V B J):=by
    simpa only [Pi.mul_apply] using (((hR.mul hG.ennreal_ofReal).aemeasurable.mul hN).const_mul (ENNReal.ofReal (80*φ/(p*θ^2))))
  rw [lintegral_add_left' hMG,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
lemma measurable_forceSourceFamily {α : Type*} [MeasurableSpace α]
    {r : α→ℝ} {n a v b : α→Vec} (hr:Measurable r) (hn:Measurable n)
    (ha:Measurable a) (hv:Measurable v) (hb:Measurable b):Measurable (fun x=>forceSourceKernel (r x) (n x) (a x) (v x) (b x)):=by
  have hu:=(contDiff_velocity (k:=0)).continuous.measurable.comp hv
  have hd:Measurable (fun x=>1-dot (n x) (velocity (v x))) :=
    measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hu))
  have hD:Measurable (fun x=>1-dot (n x) (a x)) :=
    measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk ha))
  have hN:Measurable (fun x=>sourceNumerator (n x) (velocity (v x)) (b x)) :=
    ((continuous_dot.measurable.comp (hn.prodMk hb)).smul (hn.sub hu)).sub (hd.smul hb)
  unfold forceSourceKernel receiverQ
  exact ((hr.mul (hd.pow_const 2)).inv.smul
    ((hD.smul hN).add ((continuous_dot.measurable.comp (ha.prodMk hN)).smul hn)))
lemma measurable_lorentz_acceleration {α : Type*} [MeasurableSpace α]
    {v E B : α→Vec} (hv:Measurable v) (hE:Measurable E) (hB:Measurable B):Measurable (fun x=>fderiv ℝ velocity (v x) (E x+cross (velocity (v x)) (B x))):=by
  have hu:=(contDiff_velocity (k:=0)).continuous.measurable.comp hv
  have hq:=(contDiff_q (k:=0)).continuous.measurable.comp hv
  have hK:=hE.add ((contDiff_cross (k:=0)).continuous.measurable.comp (hu.prodMk hB))
  simp_rw [fderiv_velocity_apply]
  exact hq.inv.smul (hK.sub ((continuous_dot.measurable.comp (hu.prodMk hK)).smul hu))
lemma cappedRepresentative_pos (n:ℕ):0 < cappedRepresentative n:=by
 dsimp [cappedRepresentative]
 positivity
abbrev DirectOuterIndex (N:ℕ):=Fin 4→Fin N
def directOuterBin {N:ℕ} (T w:ℝ) (i:DirectOuterIndex N) (nr:ℕ):ClosedConeBin :=
 relativeRepresentativeClosedBin T w ![(i 0).val,(i 1).val,(i 2).val,nr] (i 3).val
lemma physicalBinFamily_cover_lintegral {ι:Type*} [Countable ι] {V:ℝ→Vec} (hV:Measurable V) {J:Set ℝ} (hJ:MeasurableSet J) (B:ι→ClosedConeBin) (R:Set ι) {g:TrianglePhase→ℝ≥0∞} (hg:Measurable g) (hcover:∀p,g p≠0→∃i∈R,p∈physicalBinPhaseSet V (B i) J):(∫⁻p,g p ∂trianglePhaseMeasure)≤ ∑'i:ι,R.indicator (fun i=> ∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (B i) z.2.2.1 (velocity (V z.1)),g (z,v) ∂volume ∂physicalBinMeasure V (B i) J) i:=by
  classical
  let f:ι→TrianglePhase→ℝ≥0∞:=fun i=>
    if i∈R then (physicalBinPhaseSet V (B i) J).indicator g else 0
  have hm (i:ι):Measurable (f i):=by
    dsimp only [f]
    split_ifs
    · exact hg.indicator (measurableSet_physicalBinPhaseSet hV _ hJ)
    · exact measurable_const
  calc
    _ ≤ ∫⁻p,∑'i:ι,f i p ∂trianglePhaseMeasure:=by
      apply lintegral_mono
      intro p
      by_cases hp:g p=0
      · rw [hp]; exact bot_le
      · obtain ⟨i,hi,hpi⟩:=hcover p hp
        calc
          _ = f i p:=by simp only [f,ite_eq_left hi,indicator_of_mem hpi]
          _ ≤ _:=ENNReal.le_tsum (f:=fun index=>f index p) i
    _ = ∑'i:ι,∫⁻p,f i p ∂trianglePhaseMeasure:=lintegral_tsum (fun i=>(hm i).aemeasurable)
    _ = _:=by
      apply tsum_congr
      intro i
      by_cases hi:i∈R
      · simp only [f,ite_eq_left hi,indicator_of_mem hi]
        rw [lintegral_indicator (measurableSet_physicalBinPhaseSet hV _ hJ),physicalBinPhase_integral hV _ hJ hg]
      · simp only [f,ite_eq_right hi,Pi.zero_apply,lintegral_zero,indicator_of_notMem hi]
def directTriangleDomain (T:ℝ) (J:Set ℝ):Set TrianglePhase :=
 trianglePhaseDomain T ∩ {p | p.1.1∈J}
def directTriangleDensity (s:Solution) (X:ℝ→Vec) (T:ℝ) (J:Set ℝ) (K:TrianglePhase→Vec) (p:TrianglePhase):ℝ≥0∞ :=
 (directTriangleDomain T J).indicator (fun p=>
  ENNReal.ofReal ((p.1.1-p.1.2.1)^2)*
  ENNReal.ofReal ‖prefixParticle s T
   (p.1.2.1,(X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)) • K p‖) p
def directSourceTriangleKernel (s:Solution) (X V:ℝ→Vec) (T:ℝ) (p:TrianglePhase):Vec :=
  let y:=X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1
  forceSourceKernel (p.1.1-p.1.2.1) p.1.2.2.1 (velocity (V p.1.1)) p.2
    (fderiv ℝ velocity p.2 (prefixField s.E T (p.1.2.1,y)+
      cross (velocity p.2) (prefixField s.B T (p.1.2.1,y))))
lemma directSourceTriangle_bin_bound {s:Solution} {X V:ℝ→Vec} {T:ℝ}
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (B:ClosedConeBin) {z:ConeCoordinate}
    (hz:z∈physicalBinBase V B J):(∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
      directTriangleDensity s X T J (directSourceTriangleKernel s X V T) (z,v))≤
      physicalDirectSourceDensity s X V B z:=by
  unfold physicalDirectSourceDensity
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  by_cases hp:(z,v)∈directTriangleDomain T J
  · have hσ : z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩
    simp only [directTriangleDensity,indicator_of_mem hp,directSourceTriangleKernel,
      prefixParticle,prefixField,prefixClamp_eq hσ]
    exact le_rfl
  · simp only [directTriangleDensity,indicator_of_notMem hp]
    exact bot_le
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
def directOuterIndexEquiv (N:ℕ):DirectOuterIndex N ≃ Fin N×Fin N×Fin N×Fin N where
 toFun k:=(k 0,k 2,k 1,k 3)
 invFun k:=![k.1,k.2.2.1,k.2.1,k.2.2.2]
 left_inv k:=by funext i; fin_cases i <;> rfl
 right_inv k:=by rcases k with ⟨a,b,c,d⟩; rfl
lemma directOuter_remaining_sum {N:ℕ} (P:ℝ) (f:ℕ→ℕ→ℕ→ℕ→ℕ→ℝ≥0∞):(∑'i:DirectOuterIndex N×ℕ,({i:DirectOuterIndex N×ℕ | sourceRepresentative (i.1 0).val≤128*P ∧ cappedRepresentative (i.1 2).val≤16384*cappedRepresentative (i.1 1).val}).indicator (fun i=>f (i.1 0).val (i.1 2).val (i.1 1).val (i.1 3).val i.2) i)= ∑np∈(Finset.range N).filter (fun np=>sourceRepresentative np≤128*P),∑nf∈Finset.range N,∑nt∈(Finset.range N).filter (fun nt=>cappedRepresentative nf≤16384*cappedRepresentative nt),∑j∈Finset.range N,∑'nr:ℕ,f np nf nt j nr:=by
  classical
  rw [ENNReal.tsum_prod',←(directOuterIndexEquiv N).symm.tsum_eq]
  simp only [ENNReal.tsum_prod',directOuterIndexEquiv,Equiv.coe_fn_symm_mk]
  simp only [Set.indicator_apply,mem_ofPred_eq]
  change (∑'np:Fin N,∑'nf:Fin N,∑'nt:Fin N,∑'j:Fin N,∑'nr:ℕ,
    if sourceRepresentative np.val≤128*P ∧ cappedRepresentative nf.val≤16384*cappedRepresentative nt.val
      then f np.val nf.val nt.val j.val nr else 0)=_
  simp only [tsum_fintype,Finset.sum_filter]
  simp_rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro np hnp
  by_cases hp:sourceRepresentative np.val≤128*P
  · simp only [hp,true_and,ite_true]
    apply Finset.sum_congr rfl
    intro nf hnf
    apply Finset.sum_congr rfl
    intro nt hnt
    by_cases ht:cappedRepresentative nf.val≤16384*cappedRepresentative nt.val
    · simp only [ht,ite_true]
    · simp only [ht,ite_false,tsum_zero,Finset.sum_const_zero]
  · simp only [hp,false_and,ite_false,tsum_zero,Finset.sum_const_zero]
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
lemma triangleConeKernel_source {s:Solution} {α : Phase→ℝ→Phase} {zX : ℝ → Phase} {T:ℝ}
    {p:TrianglePhase} (hp:p∈trianglePhaseDomain T):triangleConeKernel s α zX T (sourceOnlyConeKernel s α zX) p=
      (p.1.1-p.1.2.1)^2 • (s.f (p.1.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)) •
        forceSourceKernel (p.1.1-p.1.2.1) p.1.2.2.1 (velocity (zX p.1.1).2) p.2
          (sourceAcceleration s (p.1.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))):=by
  simp only [triangleConeKernel,Set.indicator_of_mem hp,sourceOnlyConeKernel,sourceForceConeKernel,
    transportOnlyConeKernel,triangleKernelState]
  rw [smul_comm,normalised_source_flux _ _ _ _ (sub_pos.mpr hp.2.2).ne' (sphere_norm _),smul_comm]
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
def centralIndexSector (P:ℝ):Set (Fin 4→ℕ) :=
 {k | sourceRepresentative (k 0)≤P ∧
  1/sourceRepresentative (k 0)≤cappedRepresentative (k 2) ∧
  cappedRepresentative (k 1)≤cappedRepresentative (k 2)/16}
lemma representativeSmallSector_subset_centralIndexSector (P:ℝ):representativeSmallSector P⊆centralIndexSector P:=by
 intro k hk
 refine ⟨hk.1,hk.2.1.trans (hk.2.2.trans ?_),hk.2.2⟩
 have hφ:=(cappedRepresentative_pos (k 2)).le
 linarith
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
lemma selectedConeTriangle_nonzero_data {s:Solution} {α : Phase→ℝ→Phase}
    {zX : ℝ → Phase} {T:ℝ} {Q:Set (Fin 4→ℕ)} {A:ConeKernelState→Vec}
    {W:ℝ→Vec→L[ℝ]Vec} {J:Set ℝ} {p:TrianglePhase}
    (hp:selectedConeTriangle s α zX T Q A W J p≠0):p.1.1∈J ∧ p∈trianglePhaseDomain T ∧
      s.f ((triangleKernelState α zX p).1.2,(triangleKernelState α zX p).2.2)≠0 ∧
      stateCutoff T Q (coneCutoffState α zX (triangleKernelState α zX p))≠0:=by
  have ht:p.1.1∈J:=by
    by_contra hh
    exact hp (by simp only [selectedConeTriangle,indicator_of_notMem hh,zero_apply])
  have hc:p∈trianglePhaseDomain T:=by
    by_contra hh
    exact hp (by simp only [selectedConeTriangle,triangleConeKernel,indicator_of_notMem hh,map_zero])
  refine ⟨ht,hc,?_,?_⟩
  · intro hh
    apply hp
    simp only [selectedConeTriangle,triangleConeKernel,indicator_of_mem hc,hh,zero_smul,smul_zero,map_zero]
  · intro hh
    apply hp
    simp only [selectedConeTriangle,triangleConeKernel,indicator_of_mem hc,selectedConeKernel,hh,
      zero_smul,smul_zero,map_zero]
lemma PhaseFlowOn.selectedConeTriangle_physical_nonzero {s:Solution} {T P w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    (K:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec)
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (hP:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {p:TrianglePhase} (hp:selectedConeTriangle s F.flow zX T Q K W J p≠0):p.1.1∈J ∧ p.1.2.1∈Icc 0 p.1.1 ∧
      q (prefixCurve T zX p.1.1).2∈Icc (w/8) (8*w) ∧ 1024*q p.2≤ P ∧
      stateCutoff T Q (p.1.1-p.1.2.1,p.1.2.2.1,p.2,(prefixCurve T zX p.1.1).2)≠0:=by
  obtain ⟨ht,hc,hf,hcut⟩:=selectedConeTriangle_nonzero_data hp
  have he:(prefixCurve T zX p.1.1).2=(zX p.1.1).2:=by
    simp only [prefixCurve,prefixClamp_eq (hJT ht)]
  refine ⟨ht,⟨hc.2.1.le,hc.2.2.le⟩,?_,?_,?_⟩
  · rw [he]; exact hband _ ht
  · exact hP p.1.2.1 ⟨hc.2.1.le,hc.2.2.le.trans hc.1.2.le⟩
      ((triangleKernelState F.flow zX p).2.2) hf
  · rw [he]; exact hcut
lemma PhaseFlowOn.direct_source_representative_cost {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T)
    (zX : ReceiverCurve T) (k:Fin 4→ℕ) {a b:ℝ} (ha:0≤ a) (hb:b≤ T):(∫⁻z:ConeCoordinate,physicalDirectSourceDensity s
      (fun t=>(prefixCurve T zX t).1) (fun t=>(prefixCurve T zX t).2)
      (representativeClosedBin T w k) z
        ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) (Icc a b))≤
      ENNReal.ofReal 10240*(representativeGoodCost s F zX w k a b+
        representativeMagneticCost s F zX w k a b):=by
  have hc:=(zX.continuous_prefixCurve hT)
  have hp:0<sourceRepresentative (k 0):=by unfold sourceRepresentative; positivity
  have ht:=cappedRepresentative_pos (k 1)
  have hf:=cappedRepresentative_pos (k 2)
  have hh:=physicalDirectSource_integral_bound hs hT hc.fst.measurable hc.snd.measurable
    (representativeClosedBin T w k) measurableSet_Icc (Icc_subset_Icc ha hb)
    (show 0<sourceRepresentative (k 0)/128 by positivity) ht hf
    (representativeClosedBin_radius_pos T w k) le_rfl le_rfl le_rfl
  apply hh.trans_eq
  unfold representativeGoodCost representativeMagneticCost
  dsimp only
  rw [mul_add,←mul_assoc,←mul_assoc,←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤10240),
    ←ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤10240)]
  congr 1
  · congr 1
    congr 1
    ring
  · rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    have he:10240*(cappedRepresentative (k 2)/sourceRepresentative (k 0))=
        (80/(sourceRepresentative (k 0)/128))*cappedRepresentative (k 2):=by ring
    rw [he,ENNReal.ofReal_mul (by positivity:0≤80/(sourceRepresentative (k 0)/128))]
    try dsimp only [Function.comp_apply,id_eq]
    ac_rfl
lemma PhaseFlowOn.selectedSourceTriangle_direct_le {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (W:ℝ→Vec→L[ℝ]Vec) (hW:∀t∈J,‖W t‖≤1)
    (p:TrianglePhase):ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q (sourceOnlyConeKernel s F.flow zX) W J p‖≤
      directTriangleDensity s (fun t=>(prefixCurve T zX t).1) T J
        (directSourceTriangleKernel s (fun t=>(prefixCurve T zX t).1)
          (fun t=>(prefixCurve T zX t).2) T) p:=by
  apply (ENNReal.ofReal_le_ofReal (selectedConeTriangle_norm_le Q _ _ J p)).trans
  by_cases ht:p.1.1∈J
  · rw [indicator_of_mem ht]
    by_cases hp:p∈trianglePhaseDomain T
    · have htime:=hJT ht
      have hσ : p.1.2.1∈Icc 0 T:=⟨hp.2.1.le,hp.2.2.le.trans htime.2⟩
      have hn:=((W p.1.1).le_opNorm (triangleConeKernel s F.flow zX T
        (sourceOnlyConeKernel s F.flow zX) p)).trans
          (mul_le_mul_of_nonneg_right (hW _ ht) (norm_nonneg _))
      rw [one_mul] at hn
      apply (ENNReal.ofReal_le_ofReal hn).trans_eq
      rw [triangleConeKernel_source hp]
      simp only [directTriangleDensity,indicator_of_mem (show p∈directTriangleDomain T J from ⟨hp,ht⟩),
        prefixParticle,prefixCurve,prefixClamp_eq htime,prefixClamp_eq hσ,directSourceTriangleKernel,
        prefixField,sourceAcceleration,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (p.1.1-p.1.2.1)),ENNReal.ofReal_mul (sq_nonneg _)]
    · simp only [triangleConeKernel,indicator_of_notMem hp,map_zero,norm_zero,ENNReal.ofReal_zero]
      exact bot_le
  · simp only [indicator_of_notMem ht,zero_apply,norm_zero,ENNReal.ofReal_zero]
    exact bot_le
abbrev UnselectedCoverIndex (N:ℕ):=(Fin 4→ℕ) ⊕ (DirectOuterIndex N×ℕ)
def unselectedCoverBin (T w:ℝ) {N:ℕ}:UnselectedCoverIndex N→ClosedConeBin :=
 Sum.elim (representativeClosedBin T w) (fun i=>directOuterBin T w i.1 i.2)
def unselectedCoverSector [SelCarrier] (P M A w I:ℝ) (N:ℕ):Set (UnselectedCoverIndex N) :=
  {i | match i with
    | .inl k=>k∈representativeSmallSector P ∧ ¬representativeSelected P M A w I k
    | .inr i=>sourceRepresentative (i.1 0).val≤128*P ∧
        cappedRepresentative (i.1 2).val≤16384*cappedRepresentative (i.1 1).val}
lemma physical_remaining_active_finite_cover {T P w t σ:ℝ} {V:ℝ→Vec} {J:Set ℝ} {N:ℕ} {k:Fin 4→ℕ} (hP:0≤P) (hwP:w≤P) (hN:8192*P≤(2:ℝ)^N) (ht:t∈J) (hσ:σ∈Icc 0 t) (hb:q (V t)∈Icc (w/8) (8*w)) (n:Sphere) (v:Vec) (hv:1024*q v≤P) (hsource:sourceRepresentative (k 0)≤P) (hpos:0<dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))) (hrem:cappedRepresentative (k 2)≤16384*cappedRepresentative (k 1)):∃i:DirectOuterIndex N×ℕ,(sourceRepresentative (i.1 0).val≤128*P ∧ cappedRepresentative (i.1 2).val≤16384*cappedRepresentative (i.1 1).val) ∧ ((t,σ,n),v)∈physicalBinPhaseSet V (directOuterBin T w i.1 i.2) J:=by
  obtain ⟨j,hj⟩:=exists_relative_dyadic_positive v (V t)
  have hrel:0<relativePhysicalFactor T (t-σ) n.1 v (V t) k j:=mul_pos hpos hj
  have hvN:1024*q v≤(2:ℝ)^N:=by linarith only [hv,hP,hN]
  have hidx:=relativePhysicalFactor_positive_indices (sphere_norm n) hvN hrel
  have hW:1024*q (V t)≤(2:ℝ)^N:=by linarith only [hb.2,hwP,hN]
  have hnf:k 2<N:=source_angle_index_lt (sphere_norm n)
    (show DyadicBand (k 2) (Real.sqrt ((1-dot n.1 (velocity (V t)))/2)) from
      dyadicMultiFactor_positive_bands hpos 2) hW
  let i:DirectOuterIndex N:=![⟨k 0,hidx.1⟩,⟨k 1,hidx.2.1⟩,⟨k 2,hnf⟩,⟨j,hidx.2.2⟩]
  have he:![(i 0).val,(i 1).val,(i 2).val,k 3]=k:=by
    funext l
    fin_cases l <;> rfl
  refine ⟨(i,k 3),⟨?_,hrem⟩,?_⟩
  · change sourceRepresentative (k 0)≤128*P
    linarith only [hsource,hP]
  · have hm:=relativePhysicalFactor_positive_closedBin ht hσ hb hrel
    simpa only [physicalBinPhaseSet,mem_ofPred_eq,directOuterBin,he,show (i 3).val=j from rfl] using hm
lemma physical_unselected_active_cover [SelCarrier] {T P M A w I t σ : ℝ} {V:ℝ→Vec}
    {J:Set ℝ} {N:ℕ} (hP:0≤ P) (hwP:w≤ P) (hN:8192*P≤(2:ℝ)^N)
    (ht:t∈J) (hσ : σ∈Icc 0 t) (hb:q (V t)∈Icc (w/8) (8*w))
    (n:Sphere) (v:Vec) (hv:1024*q v≤ P)
    (hc:selectedDyadicCutoff (bulkSelection P M A w I)ᶜ
      (physicalCutoffCoordinates T (t-σ) n.1 v (V t))≠0):∃i∈unselectedCoverSector P M A w I N,
      ((t,σ,n),v)∈physicalBinPhaseSet V (unselectedCoverBin T w i) J:=by
  obtain ⟨k,hk,hpos⟩:=selectedDyadicCutoff_active hc
  have hsource:sourceRepresentative (k 0)≤ P :=
    (sourceRepresentative_mem_range (dyadicMultiFactor_positive_bands hpos 0) hv).2
  have hfloor:=physicalCutoff_positive_source_floor (sphere_norm n) hpos
  by_cases hrem:cappedRepresentative (k 2)≤16384*cappedRepresentative (k 1)
  · obtain ⟨i,hi,hmem⟩:=physical_remaining_active_finite_cover
      (T:=T) (P:=P) (w:=w) (V:=V)
      (J:=J) (N:=N) (k:=k) hP hwP hN ht hσ hb n v hv hsource hpos hrem
    exact ⟨.inr i,hi,hmem⟩
  · have hφ:=cappedRepresentative_pos (k 2)
    have hn:=lt_of_not_ge hrem
    have hs:k∈representativeSmallSector P:=⟨hsource,hfloor,by linarith⟩
    have hnot : ¬representativeSelected P M A w I k:=by
      intro hsel
      exact hk ⟨by linarith,hsel⟩
    refine ⟨.inl k,⟨hs,hnot⟩,?_⟩
    exact physicalCutoff_positive_closedBin ht hσ hb hpos
lemma PhaseFlowOn.bulkUnselectedCone_support [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (K:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec)
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (hP:0≤ P) (hwP:w≤ P) (N:ℕ) (hN:8192*P≤(2:ℝ)^N)
    (hphysical:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P)
    {p:TrianglePhase} (hp:selectedConeTriangle s F.flow zX T
        (bulkSelection P M A w I)ᶜ K W J p≠0):∃i∈unselectedCoverSector P M A w I N,
      p∈physicalBinPhaseSet (fun t=>(prefixCurve T zX t).2) (unselectedCoverBin T w i) J:=by
  obtain ⟨ht,hσ,hb,hv,hc⟩:=F.selectedConeTriangle_physical_nonzero zX
    (bulkSelection P M A w I)ᶜ K W hJT hband hphysical hp
  exact physical_unselected_active_cover (T:=T) (P:=P) (M:=M) (A:=A) (w:=w) (I:=I)
    (V:=fun t=>(prefixCurve T zX t).2) (J:=J) (N:=N)
    hP hwP hN ht hσ hb p.1.2.2 p.2 hv hc
lemma unselectedCover_tsum [SelCarrier] {N:ℕ} (T P M A w I:ℝ) (f:ClosedConeBin→ℝ≥0∞):(∑'i:UnselectedCoverIndex N,(unselectedCoverSector P M A w I N).indicator
      (fun i=>f (unselectedCoverBin T w i)) i)=
    (∑'k:Fin 4→ℕ,({k | k∈representativeSmallSector P ∧ ¬representativeSelected P M A w I k}).indicator
      (fun k=>f (representativeClosedBin T w k)) k)+
    (∑'i:DirectOuterIndex N×ℕ,({i:DirectOuterIndex N×ℕ |
      sourceRepresentative (i.1 0).val≤128*P ∧
      cappedRepresentative (i.1 2).val≤16384*cappedRepresentative (i.1 1).val}).indicator
      (fun i=>f (directOuterBin T w i.1 i.2)) i):=by
  rw [Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rfl
lemma PhaseFlowOn.selectedSourceTriangle_v_integral_le {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX : ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {W:ℝ→Vec→L[ℝ]Vec} {J:Set ℝ} (hJT:J⊆Icc 0 T)
    (hcontract:∀t∈J,‖W t‖≤1) (B:ClosedConeBin) (z:ConeCoordinate)
    (hz:z∈physicalBinBase (fun t=>(prefixCurve T zX t).2) B J):(∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q (sourceOnlyConeKernel s F.flow zX) W J (z,v)‖)≤
      physicalDirectSourceDensity s (fun t=>(prefixCurve T zX t).1)
        (fun t=>(prefixCurve T zX t).2) B z:=by
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  have hh:(∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
      ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q (sourceOnlyConeKernel s F.flow zX) W J (z,v)‖)≤
      ∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),
        directTriangleDensity s X T J (directSourceTriangleKernel s X V T) (z,v):=by
    exact lintegral_mono (fun v=>F.selectedSourceTriangle_direct_le zX Q hJT W hcontract (z,v))
  exact hh.trans (directSourceTriangle_bin_bound hJT B hz)
lemma PhaseFlowOn.selectedSourceTriangle_bin_integral_le {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    (Q:Set (Fin 4→ℕ)) {W:ℝ→Vec→L[ℝ]Vec} {J:Set ℝ} (hJ:MeasurableSet J)
    (hJT:J⊆Icc 0 T) (hcontract:∀t∈J,‖W t‖≤1) (B:ClosedConeBin):(∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet B z.2.2.1
      (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q (sourceOnlyConeKernel s F.flow zX) W J (z,v)‖ ∂volume
        ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) B J)≤
      ∫⁻z:ConeCoordinate,physicalDirectSourceDensity s (fun t=>(prefixCurve T zX t).1)
        (fun t=>(prefixCurve T zX t).2) B z
          ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) B J:=by
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV B hJ)] with z hz
  exact F.selectedSourceTriangle_v_integral_le zX Q hJT hcontract B z hz
lemma PhaseFlowOn.unselectedSourceTriangle_physical_sum [SelCarrier] {s:Solution} {T P M A w I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T) (zX : ReceiverCurve T)
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J)
    (hJT:J⊆Icc 0 T) (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (hcontract:∀t∈J,‖W t‖≤1) (hP:0≤ P) (hwP:w≤ P)
    (N:ℕ) (hN:8192*P≤(2:ℝ)^N)
    (hphysical:∀σ∈Icc 0 T,∀z:Phase,s.f (σ,z)≠0→1024*q z.2≤ P):let X:=fun t=>(prefixCurve T zX t).1
    let V:=fun t=>(prefixCurve T zX t).2
    (∫⁻p,ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T (bulkSelection P M A w I)ᶜ
      (sourceOnlyConeKernel s F.flow zX) W J p‖ ∂trianglePhaseMeasure)≤
    ∑'i:UnselectedCoverIndex N,(unselectedCoverSector P M A w I N).indicator
      (fun i=>∫⁻z:ConeCoordinate,physicalDirectSourceDensity s X V (unselectedCoverBin T w i) z
        ∂physicalBinMeasure V (unselectedCoverBin T w i) J) i:=by
  dsimp only
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  have hA:ContinuousOn (sourceOnlyConeKernel s F.flow zX) (coneKernelInterior T) :=
    (F.sourceOnlyConeKernel_continuousOn hs zX).mono inter_subset_left
  have hg:=(F.selectedConeTriangle_measurable hs zX (bulkSelection P M A w I)ᶜ hA hW hJ).norm.ennreal_ofReal
  have hcover:=physicalBinFamily_cover_lintegral hV hJ (unselectedCoverBin T w)
    (unselectedCoverSector P M A w I N) hg
  refine (hcover (by
      intro p hp
      apply F.bulkUnselectedCone_support zX _ W hJT hband hP hwP N hN hphysical
      intro he
      exact hp (by rw [he,norm_zero,ENNReal.ofReal_zero]))).trans ?_
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hi:i∈unselectedCoverSector P M A w I N
  · simp only [indicator_of_mem hi]
    exact F.selectedSourceTriangle_bin_integral_le hs hT zX _ hJ hJT hcontract _
  · simp only [indicator_of_notMem hi,le_refl]
end
end OAI.RVM

namespace OMA.Leaf_H4_H3_R1_H2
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

lemma relBin_momentumSet_eq (T w : ℝ) (np nt nf nr j : ℕ) (n W : Vec) :
    {p : Vec | OAI.RVM.q p / 2 ^ np ∈ Icc (2⁻¹ : ℝ) 2 ∧
      1 - ⟪n, OAI.RVM.velocity p⟫ ∈ Icc (((2⁻¹ : ℝ) ^ nt) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ nt) ^ 2) ∧
      1 - ⟪OAI.RVM.velocity W, OAI.RVM.velocity p⟫ ∈ Icc (((2⁻¹ : ℝ) ^ j) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ j) ^ 2)} =
    OAI.RVM.coneBinMomentumSet
      (OAI.RVM.relativeRepresentativeClosedBin T w ![np, nt, nf, nr] j) n (OAI.RVM.velocity W) := by
  ext p
  simp only [Set.mem_setOf_eq, OAI.RVM.coneBinMomentumSet, OAI.RVM.relativeRepresentativeClosedBin,
    OAI.RVM.representativeClosedBin, OAI.RVM.cappedRepresentative, OAI.RVM.dot_eq_inner,
    Matrix.cons_val_zero, Matrix.cons_val_one, qp_div_mem_iff]

lemma filter_np_eq (N : ℕ) (P : ℝ) :
    (Finset.range N).filter ((2 : ℝ) ^ · ≤ 2 * P) =
      (Finset.range N).filter (fun np => OAI.RVM.sourceRepresentative np ≤ 128 * P) :=
  Finset.filter_congr fun np _ => by
    dsimp only [OAI.RVM.sourceRepresentative]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

lemma filter_nt_eq (N nf : ℕ) :
    (Finset.range N).filter (· ≤ nf + 14) =
      (Finset.range N).filter (fun nt =>
        OAI.RVM.cappedRepresentative nf ≤ 16384 * OAI.RVM.cappedRepresentative nt) :=
  Finset.filter_congr fun nt _ => by
    rw [nat_le_add_fourteen_iff, div_le_iff₀ (by norm_num : (0 : ℝ) < 16384)]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

lemma measurable_ind_pdsd {s : OAI.RVM.Solution} {T : ℝ}
    (hs : OAI.RVM.TransportPrefix s T) (hT : 0 ≤ T)
    {X V : ℝ → Vec} (hX : Measurable X) (hV : Measurable V)
    (B : OAI.RVM.ClosedConeBin) {a b : ℝ} (_ha : 0 ≤ a) (hb : b ≤ T) :
    Measurable ((OAI.RVM.physicalBinBase V B (Icc a b)).indicator
      (OAI.RVM.physicalDirectSourceDensity s X V B)) := by
  have hbase := OAI.RVM.measurableSet_physicalBinBase hV B (measurableSet_Icc : MeasurableSet (Icc a b))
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
  have ha_m : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec => OAI.RVM.velocity (V p.1.1)) :=
    (OAI.RVM.contDiff_velocity (k := 0)).continuous.measurable.comp (hV.comp ht)
  have hH : MeasurableSet H :=
    (measurableSet_Icc.preimage ((OAI.RVM.contDiff_q (k := 0)).continuous.measurable.comp measurable_snd)).inter
      ((measurableSet_Icc.preimage (measurable_const.sub (OAI.RVM.continuous_dot.measurable.comp (hn.prodMk hv)))).inter
        (measurableSet_Icc.preimage (measurable_const.sub (OAI.RVM.continuous_dot.measurable.comp (ha_m.prodMk hv)))))
  have hf_cl : Continuous (fun q : ℝ × Phase => s.f (OAI.RVM.prefixClamp T q.1, q.2)) :=
    hs.f_smooth.continuousOn.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      (fun q => ⟨OAI.RVM.prefixClamp_mem hT q.1, trivial⟩)
  have hE_cl : Continuous (fun q : ℝ × Vec => s.E (OAI.RVM.prefixClamp T q.1, q.2)) :=
    hs.E_smooth.continuousOn.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      (fun q => ⟨OAI.RVM.prefixClamp_mem hT q.1, trivial⟩)
  have hB_cl : Continuous (fun q : ℝ × Vec => s.B (OAI.RVM.prefixClamp T q.1, q.2)) :=
    hs.B_smooth.continuousOn.comp_continuous
      ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
      (fun q => ⟨OAI.RVM.prefixClamp_mem hT q.1, trivial⟩)
  have hy : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec =>
      (p.1.2.1, X p.1.1 - (p.1.1 - p.1.2.1) • p.1.2.2.1)) :=
    hu.prodMk ((hX.comp ht).sub ((ht.sub hu).smul hn))
  have hacc := OAI.RVM.measurable_lorentz_acceleration measurable_snd
    (hE_cl.measurable.comp hy) (hB_cl.measurable.comp hy)
  have hK := OAI.RVM.measurable_forceSourceFamily (ht.sub hu) hn ha_m measurable_snd hacc
  have harg : Measurable (fun p : OAI.RVM.ConeCoordinate × Vec =>
      (p.1.2.1, (X p.1.1 - (p.1.1 - p.1.2.1) • p.1.2.2.1, p.2))) :=
    hu.prodMk (((hX.comp ht).sub ((ht.sub hu).smul hn)).prodMk measurable_snd)
  have hm_int := ((((hf_cl.measurable.comp harg).smul hK).norm.ennreal_ofReal).indicator hH).lintegral_prod_right' (ν := (volume : Measure Vec))
  have hm_r2 : Measurable (fun z : OAI.RVM.ConeCoordinate => ENNReal.ofReal ((z.1 - z.2.1) ^ 2)) :=
    ((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2).ennreal_ofReal
  refine measurable_ind_of_eqOn hbase (hm_r2.mul hm_int) ?_
  intro z hz
  have huT : z.2.1 ∈ Icc 0 T := ⟨hz.2.1.1, hz.2.1.2.trans (hz.1.2.trans hb)⟩
  dsimp only [OAI.RVM.physicalDirectSourceDensity]
  congr 1
  rw [← lintegral_indicator (OAI.RVM.measurableSet_coneBinMomentumSet B _ _)]
  refine lintegral_congr fun v => ?_
  by_cases hv_mem : v ∈ OAI.RVM.coneBinMomentumSet B z.2.2.1 (OAI.RVM.velocity (V z.1))
  · have hp_mem : (z, v) ∈ H := hv_mem
    rw [Set.indicator_of_mem hv_mem, Set.indicator_of_mem hp_mem]
    change _ = ENNReal.ofReal ‖s.f (OAI.RVM.prefixClamp T z.2.1, (X z.1 - (z.1 - z.2.1) • z.2.2.1, v)) •
      OAI.RVM.forceSourceKernel (z.1 - z.2.1) z.2.2.1 (OAI.RVM.velocity (V z.1)) v
        (fderiv ℝ OAI.RVM.velocity v
          (s.E (OAI.RVM.prefixClamp T z.2.1, X z.1 - (z.1 - z.2.1) • z.2.2.1) +
            OAI.RVM.cross (OAI.RVM.velocity v) (s.B (OAI.RVM.prefixClamp T z.2.1, X z.1 - (z.1 - z.2.1) • z.2.2.1))))‖
    rw [OAI.RVM.prefixClamp_eq huT]
  · have hp_mem : (z, v) ∉ H := hv_mem
    rw [Set.indicator_of_notMem hv_mem, Set.indicator_of_notMem hp_mem]

lemma relBin_pdsd_eq {s : OAI.RVM.Solution} {T : ℝ}
    (hs : OAI.RVM.TransportPrefix s T) (hT : 0 ≤ T)
    (Z : ℝ → Phase) (K : ℝ → Vec) (hK_c : ContinuousOn K (Icc 0 T))
    (hZ_ode : ∀ t ∈ Icc 0 T, HasDerivWithinAt Z (OAI.RVM.velocity (Z t).2, K t) (Icc 0 T) t)
    {a b w : ℝ} (ha : 0 ≤ a) (hb : b ≤ T)
    (hZ_bd : ∀ t ∈ Icc a b, OAI.RVM.q (Z t).2 ∈ Icc (w / 8) (8 * w))
    (np nf nt j nr : ℕ) :
    let zX := mk_receiverCurve Z K hK_c hZ_ode
    let X := fun t => (OAI.RVM.prefixCurve T zX t).1
    let V := fun t => (OAI.RVM.prefixCurve T zX t).2
    let B := OAI.RVM.relativeRepresentativeClosedBin T w ![np, nt, nf, nr] j
    (∫⁻ z, OAI.RVM.physicalDirectSourceDensity s X V B z
      ∂OAI.RVM.physicalBinMeasure V B (Icc a b)) =
    ∫⁻ t in Icc a b, ∫⁻ u in Icc 0 t, ∫⁻ n : OAI.RVM.Sphere,
      (let r := t - u; let l := OAI.RVM.velocity (Z t).2
       ({ _u : ℕ | r / (max 1 T * (2⁻¹ : ℝ) ^ nr) ∈ Icc (2⁻¹ : ℝ) 2 ∧
          1 - ⟪n.1, l⟫ ∈ Icc (((2⁻¹ : ℝ) ^ nf) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ nf) ^ 2) }).indicator
         (fun _ => ENNReal.ofReal (r ^ 2) *
           ∫⁻ p in {p | OAI.RVM.q p / 2 ^ np ∈ Icc (2⁻¹ : ℝ) 2 ∧
             1 - ⟪n.1, OAI.RVM.velocity p⟫ ∈ Icc (((2⁻¹ : ℝ) ^ nt) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ nt) ^ 2) ∧
             1 - ⟪l, OAI.RVM.velocity p⟫ ∈ Icc (((2⁻¹ : ℝ) ^ j) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ j) ^ 2)},
             let y := (Z t).1 - r • n.1; let m := n.1 - OAI.RVM.velocity p
             let k := 1 - ⟪n.1, OAI.RVM.velocity p⟫
             let β := fderiv ℝ OAI.RVM.velocity p (s.E (u, y) + cross (OAI.RVM.velocity p) (s.B (u, y)))
             let η := ⟪n.1, β⟫ • m - k • β
             ENNReal.ofReal (s.f (u, (y, p)) * ‖(1 - ⟪n.1, l⟫) • η + ⟪l, η⟫ • n.1‖ / (r * k ^ 2))) 0)
      ∂OAI.RVM.sphereMeasure := by
  intro zX X V B
  have hcont := zX.continuous_prefixCurve hT
  have hX : Measurable X := hcont.fst.measurable
  have hV : Measurable V := hcont.snd.measurable
  have hband : ∀ t ∈ Icc a b, OAI.RVM.q (V t) ∈ Icc B.wmin B.wmax := by
    intro t ht
    dsimp only [V, B, OAI.RVM.relativeRepresentativeClosedBin,
      OAI.RVM.representativeClosedBin, OAI.RVM.prefixCurve]
    rw [OAI.RVM.prefixClamp_eq ⟨ha.trans ht.1, ht.2.trans hb⟩]
    exact hZ_bd t ht
  rw [physicalBin_lintegral_eq_iterated hV B hband (measurable_ind_pdsd hs hT hX hV B ha hb)]
  refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
  refine setLIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  refine lintegral_congr fun n => ?_
  have htT : t ∈ Icc 0 T := ⟨ha.trans ht.1, ht.2.trans hb⟩
  have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans htT.2⟩
  have hXt : X t = (Z t).1 := by
    dsimp only [X, zX, mk_receiverCurve, OAI.RVM.prefixCurve]
    rw [OAI.RVM.prefixClamp_eq htT]
  have hVt : V t = (Z t).2 := by
    dsimp only [V, zX, mk_receiverCurve, OAI.RVM.prefixCurve]
    rw [OAI.RVM.prefixClamp_eq htT]
  have hRpos : 0 < max 1 T * (2⁻¹ : ℝ) ^ nr :=
    mul_pos (lt_max_of_lt_left zero_lt_one) (by positivity)
  have hrad_iff : t - u ∈ Icc B.rmin B.rmax ↔
      (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ nr) ∈ Icc (2⁻¹ : ℝ) 2 := by
    rw [rad_div_mem_iff hRpos]
    dsimp only [B, OAI.RVM.relativeRepresentativeClosedBin,
      OAI.RVM.representativeClosedBin, OAI.RVM.cappedRepresentative]
    have h2 : 2 * (max 1 T * (2⁻¹ : ℝ) ^ nr) = 2 * max 1 T * (2⁻¹ : ℝ) ^ nr := by ring
    rw [h2]; rfl
  have hD_iff : 1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax ↔
      1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
        Icc (((2⁻¹ : ℝ) ^ nf) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ nf) ^ 2) := by
    rw [hVt]; rfl
  by_cases hc : (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ nr) ∈ Icc (2⁻¹ : ℝ) 2 ∧
      1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
        Icc (((2⁻¹ : ℝ) ^ nf) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ nf) ^ 2)
  · have hcB : t - u ∈ Icc B.rmin B.rmax ∧
        1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax :=
      ⟨hrad_iff.mpr hc.1, hD_iff.mpr hc.2⟩
    have hr_pos : 0 < t - u := by
      have hlo := (rad_div_mem_iff hRpos).mp hc.1
      linarith [half_pos hRpos, hlo.1]
    rw [chi_of_true hcB, chi_of_true hc]
    dsimp only [OAI.RVM.physicalDirectSourceDensity]
    congr 1
    rw [hXt, hVt, ← relBin_momentumSet_eq T w np nt nf nr j n.1 (Z t).2]
    refine lintegral_congr fun p => ?_
    have hf_nn : 0 ≤ s.f (u, ((Z t).1 - (t - u) • n.1, p)) := hs.nonnegative u huT _
    have hk_pos : 0 < 1 - ⟪n.1, OAI.RVM.velocity p⟫ := by
      rw [← OAI.RVM.dot_eq_inner]
      exact OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)
    dsimp only [OAI.RVM.forceSourceKernel, OAI.RVM.receiverQ, OAI.RVM.sourceNumerator]
    simp only [OAI.RVM.dot_eq_inner, rvm_cross_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hf_nn, abs_of_pos (inv_pos.mpr (mul_pos hr_pos (sq_pos_of_pos hk_pos)))]
    congr 1; ring
  · have hcB : ¬(t - u ∈ Icc B.rmin B.rmax ∧
        1 - ⟪n.1, OAI.RVM.velocity (V t)⟫ ∈ Icc B.Dmin B.Dmax) :=
      fun h => hc ⟨hrad_iff.mp h.1, hD_iff.mp h.2⟩
    rw [chi_of_false hcB, chi_of_false hc]

lemma bulkSelection_compl_eq [OAI.RVM.SelCarrier] (P M A w I : ℝ) :
    (OAI.RVM.bulkSelection P M A w I)ᶜ =
      {j : Fin 4 → ℕ | j ∉ OAI.RVM.SelCarrier.sel ∨ j 1 < j 2 + 10} := by
  ext j
  simp only [OAI.RVM.bulkSelection, OAI.RVM.representativeSelected,
    Set.mem_compl_iff, Set.mem_setOf_eq, ← nat_add_ten_le_iff, not_and_or, not_le]
  tauto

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

set_option maxHeartbeats 1600000 in
lemma leaf_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  unfold OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2
  intro s q v d μ e c o γ χ P hP1 f E B T Z K hTpos J Γ F_lor hfEB hK_c hnog
    a b w ha0 hab hbT hw1 hwP hZ_bd OS sel N hN
  letI : OAI.RVM.SelCarrier := ⟨sel⟩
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
  have hA_cont : ContinuousOn (OAI.RVM.sourceOnlyConeKernel s_sol F.flow zX) (OAI.RVM.coneKernelInterior T) :=
    (F.sourceOnlyConeKernel_continuousOn hep zX).mono inter_subset_left
  let g_tri : OAI.RVM.TrianglePhase → ℝ≥0∞ := fun p =>
    ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle s_sol F.flow zX T
      (OAI.RVM.bulkSelection P 1 1 w 1)ᶜ
      (OAI.RVM.sourceOnlyConeKernel s_sol F.flow zX) Id (Icc a b) p‖
  have hg_m : Measurable g_tri :=
    (F.selectedConeTriangle_measurable hep zX (OAI.RVM.bulkSelection P 1 1 w 1)ᶜ
      hA_cont hId_m measurableSet_Icc).norm.ennreal_ofReal
  have hg_supp : ∀ p, p ∉ OAI.RVM.directTriangleDomain T (Icc a b) → g_tri p = 0 := by
    intro p hp
    dsimp only [g_tri, OAI.RVM.selectedConeTriangle]
    by_cases ht : p.1.1 ∈ Icc a b
    · have hdom : p ∉ OAI.RVM.trianglePhaseDomain T := fun hd => hp ⟨hd, ht⟩
      simp [OAI.RVM.triangleConeKernel, Set.indicator_of_notMem hdom]
    · simp [Set.indicator_of_notMem ht]
  have hlhs : (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p : Vec,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2
      let m := n.1 - v p; let k := d n.1 (v p)
      let β := fderiv ℝ v p (F_lor (u, y, p)); let η := ⟪n.1, β⟫ • m - k • β
      e (f (u, y, p) *
        |∑' j : Fin 4 → ℕ, {j | j ∉ sel ∨ j 1 < j 2 + 10}.indicator (fun j =>
          ∏ i : Fin 4, let τ := fun (m : ℕ) => Real.smoothTransition (
            2 ^ m * ![(q p)⁻¹, s (k / 2), s (d n.1 l / 2), r / max 1 T] i - 1)
          τ (j i + 1) - τ (j i)) j| *
        k⁻¹ ^ 2 * (r * ‖d n.1 l • η + ⟪l, η⟫ • n.1‖))) ∂μ) =
      ∫⁻ p, g_tri p ∂OAI.RVM.trianglePhaseMeasure := by
    dsimp only [c]
    rw [OAI.RVM.restrict_inside_finite_prefix (Icc_subset_Icc ha0 hbT),
      triangle_lintegral_eq_iterated_Ioo measurableSet_Icc hg_m hg_supp]
    refine setLIntegral_congr_fun (measurableSet_Ioo.inter measurableSet_Icc) fun t ht => ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
    refine lintegral_congr fun n => ?_
    refine lintegral_congr fun p => ?_
    have huT : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.1.2.le⟩
    have hp_dom : ((t, u, n), p) ∈ OAI.RVM.trianglePhaseDomain T := ⟨ht.1, hu⟩
    have hr_pos : 0 < t - u := sub_pos.mpr hu.2
    have hf_nn : 0 ≤ f (u, (Z t).1 - (t - u) • n.1, p) := htp.nonnegative u huT _
    have hk_pos : 0 < 1 - ⟪n.1, OAI.RVM.velocity p⟫ := by
      rw [← OAI.RVM.dot_eq_inner]
      exact OAI.RVM.cone_denom_pos p n.1 (OAI.RVM.sphere_norm n)
    have hsc := congrFun (sc_eq_stateCutoff_set T {j : Fin 4 → ℕ | j ∉ sel ∨ j 1 < j 2 + 10})
      (t - u, n.1, p, (Z t).2)
    dsimp only [g_tri, e]
    rw [selectedConeTriangle_eq_sc_smul _ _ ht.2 hp_dom,
      OAI.RVM.triangleConeKernel_source hp_dom,
      bulkSelection_compl_eq P 1 1 w 1]
    change ENNReal.ofReal _ = ENNReal.ofReal ‖OAI.RVM.stateCutoff T
      {j : Fin 4 → ℕ | j ∉ sel ∨ j 1 < j 2 + 10} (t - u, n.1, p, (Z t).2) •
      ((t - u) ^ 2 • (f (u, (Z t).1 - (t - u) • n.1, p) •
        OAI.RVM.forceSourceKernel (t - u) n.1 (OAI.RVM.velocity (Z t).2) p
          (OAI.RVM.sourceAcceleration s_sol (u, ((Z t).1 - (t - u) • n.1, p)))))‖
    rw [← hsc]
    dsimp only [OAI.RVM.forceSourceKernel, OAI.RVM.receiverQ, OAI.RVM.sourceNumerator,
      OAI.RVM.sourceAcceleration, F_lor, s_sol]
    simp only [OAI.RVM.dot_eq_inner, rvm_cross_eq, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (t - u)), abs_of_nonneg hf_nn,
      abs_of_pos (inv_pos.mpr (mul_pos hr_pos (sq_pos_of_pos hk_pos)))]
    congr 1
    have hs_eq : s = Real.sqrt := rfl
    have hq_eq : q = OAI.RVM.q := rfl
    have hv_eq : v = OAI.RVM.velocity := rfl
    rw [hs_eq, hq_eq, hv_eq]
    dsimp only [d]
    field_simp [hr_pos.ne', hk_pos.ne']
  rw [hlhs]
  let X := fun t => (OAI.RVM.prefixCurve T zX t).1
  let V_c := fun t => (OAI.RVM.prefixCurve T zX t).2
  let cost := fun B : OAI.RVM.ClosedConeBin =>
    ∫⁻ z : OAI.RVM.ConeCoordinate, OAI.RVM.physicalDirectSourceDensity s_sol X V_c B z
      ∂OAI.RVM.physicalBinMeasure V_c B (Icc a b)
  have hh := F.unselectedSourceTriangle_physical_sum (P := P) (M := 1) (A := 1) (w := w) (I := 1)
    hep hTpos.le zX hId_m measurableSet_Icc (Icc_subset_Icc ha0 hbT) hZ_bd hId_1
    (zero_le_one.trans hP1) hwP N hN (fun σ hσ z hz => ((hnog σ hσ).2 z).2 hz)
  change (∫⁻ p, g_tri p ∂OAI.RVM.trianglePhaseMeasure) ≤
    ∑' i : OAI.RVM.UnselectedCoverIndex N, (OAI.RVM.unselectedCoverSector P 1 1 w 1 N).indicator
      (fun i => cost (OAI.RVM.unselectedCoverBin T w i)) i at hh
  rw [OAI.RVM.unselectedCover_tsum] at hh
  refine hh.trans ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · change (∑' i : OAI.RVM.DirectOuterIndex N × ℕ, ({i : OAI.RVM.DirectOuterIndex N × ℕ |
      OAI.RVM.sourceRepresentative (i.1 0).val ≤ 128 * P ∧
      OAI.RVM.cappedRepresentative (i.1 2).val ≤ 16384 * OAI.RVM.cappedRepresentative (i.1 1).val}).indicator
        (fun i => cost (OAI.RVM.relativeRepresentativeClosedBin T w
          ![(i.1 0).val, (i.1 1).val, (i.1 2).val, i.2] (i.1 3).val)) i) ≤ OS N
    rw [OAI.RVM.directOuter_remaining_sum P
      (fun np nf nt j nr => cost (OAI.RVM.relativeRepresentativeClosedBin T w ![np, nt, nf, nr] j))]
    dsimp only [OS, F_lor]
    rw [filter_np_eq N P]
    refine le_of_eq ?_
    refine Finset.sum_congr rfl fun np _ => ?_
    refine Finset.sum_congr rfl fun nf _ => ?_
    rw [filter_nt_eq N nf]
    refine Finset.sum_congr rfl fun nt _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    refine tsum_congr fun nr => ?_
    exact relBin_pdsd_eq htp hTpos.le Z K hK_c (fun t ht => (hnog t ht).1) ha0 hbT hZ_bd np nf nt j nr
  · have hX : Measurable X := (zX.continuous_prefixCurve hTpos.le).fst.measurable
    have hm_r : Measurable (fun z : OAI.RVM.ConeCoordinate => ENNReal.ofReal (z.1 - z.2.1)) :=
      (measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal
    have hm_mag : Measurable (fun z : OAI.RVM.ConeCoordinate =>
        ENNReal.ofReal (z.1 - z.2.1) * ENNReal.ofReal (OAI.RVM.prefixConeMagnetic s_sol T X z)) :=
      hm_r.mul (hep.measurable_prefixConeMagnetic hTpos.le hX).ennreal_ofReal
    have hm_good : Measurable (fun z : OAI.RVM.ConeCoordinate =>
        ENNReal.ofReal (z.1 - z.2.1) * ENNReal.ofReal (OAI.RVM.prefixConeGood s_sol T X z)) :=
      hm_r.mul (hep.measurable_prefixConeGood hTpos.le hX).ennreal_ofReal
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hk : k ∈ {k | k ∈ OAI.RVM.representativeSmallSector P ∧
        ¬OAI.RVM.representativeSelected P 1 1 w 1 k}
    · rw [Set.indicator_of_mem hk]
      refine (F.direct_source_representative_cost hep hTpos.le zX k ha0 hbT).trans ?_
      refine mul_le_mul' le_rfl ?_
      rw [add_comm, Fin.sum_univ_two]
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      have hcent : k ∈ OAI.RVM.centralIndexSector P :=
        OAI.RVM.representativeSmallSector_subset_centralIndexSector P hk.1
      have hP_c : (k ∈ OAI.RVM.centralIndexSector P) ↔
          ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) := by
        simp only [OAI.RVM.centralIndexSector, Set.mem_setOf_eq]
        rw [← nat_le_add_six_iff, ← nat_add_four_le_iff]; rfl
      refine add_le_add (le_of_eq ?_) (le_of_eq ?_)
      · rw [← Set.indicator_of_mem hcent (fun k' => OAI.RVM.representativeMagneticCost s_sol F zX w k' a b)]
        refine (repBin_weighted_cost_eq htp hTpos.le Z K hK_c (fun t ht => (hnog t ht).1)
          ha0 hbT hZ_bd k hP_c
          ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0))
          (fun z => ENNReal.ofReal (z.1 - z.2.1) * ENNReal.ofReal (OAI.RVM.prefixConeMagnetic s_sol T X z))
          hm_mag
          (fun t u n => ENNReal.ofReal ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0) * (t - u)) *
            ENNReal.ofReal ‖B (u, (Z t).1 - (t - u) • n.1)‖)
          (fun t ht u hu n => by
            have htT : t ∈ Icc 0 T := ⟨ha0.trans ht.1, ht.2.trans hbT⟩
            have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans htT.2⟩
            have hXt : X t = (Z t).1 := by
              dsimp only [X, zX, mk_receiverCurve, OAI.RVM.prefixCurve]
              rw [OAI.RVM.prefixClamp_eq htT]
            dsimp only [OAI.RVM.prefixConeMagnetic, OAI.RVM.coneFoot, OAI.RVM.prefixField, s_sol]
            rw [OAI.RVM.prefixClamp_eq huT, hXt, ← mul_assoc,
              ← ENNReal.ofReal_mul (by positivity)])).trans ?_
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ =>
      setLIntegral_congr_fun measurableSet_Icc fun u _ => lintegral_congr fun n => ?_
        have hc_assoc : (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
            (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
            1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
              Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) ↔
          ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧
            (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
            1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
              Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) := by tauto
        exact chi_bin_congr hc_assoc rfl
      · have hsub_mem : k ∈ {k | k ∈ OAI.RVM.centralIndexSector P ∧ (k ∉ sel ∧ k 1 ≤ k 0 + 6)} :=
          ⟨hcent, hk.2, (nat_le_add_six_iff _ _).mpr hk.1.2.1⟩
        have hP_g : (k ∈ {k | k ∈ OAI.RVM.centralIndexSector P ∧ (k ∉ sel ∧ k 1 ≤ k 0 + 6)}) ↔
            (((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧ (k ∉ sel ∧ k 1 ≤ k 0 + 6)) :=
          Iff.and hP_c Iff.rfl
        rw [← Set.indicator_of_mem hsub_mem (fun k' => OAI.RVM.representativeGoodCost s_sol F zX w k' a b)]
        refine (repBin_weighted_cost_eq htp hTpos.le Z K hK_c (fun t ht => (hnog t ht).1)
          ha0 hbT hZ_bd k hP_g
          ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0 * ((2⁻¹ : ℝ) ^ k 1) ^ 2))
          (fun z => ENNReal.ofReal (z.1 - z.2.1) * ENNReal.ofReal (OAI.RVM.prefixConeGood s_sol T X z))
          hm_good
          (fun t u n => ENNReal.ofReal ((2⁻¹ : ℝ) ^ k 2 / ((64 : ℝ) * 2 ^ k 0) * (t - u)) *
            ENNReal.ofReal (Γ (u, (Z t).1 - (t - u) • n.1) n.1 / ((2⁻¹ : ℝ) ^ k 1) ^ 2))
          (fun t ht u hu n => by
            have htT : t ∈ Icc 0 T := ⟨ha0.trans ht.1, ht.2.trans hbT⟩
            have huT : u ∈ Icc 0 T := ⟨hu.1, hu.2.trans htT.2⟩
            have hXt : X t = (Z t).1 := by
              dsimp only [X, zX, mk_receiverCurve, OAI.RVM.prefixCurve]
              rw [OAI.RVM.prefixClamp_eq htT]
            have hΓ0 : 0 ≤ Γ (u, (Z t).1 - (t - u) • n.1) n.1 :=
              add_nonneg (norm_nonneg _) (abs_nonneg _)
            dsimp only [OAI.RVM.prefixConeGood, OAI.RVM.goodField, OAI.RVM.prefixField, s_sol, Γ]
            rw [OAI.RVM.prefixClamp_eq huT, OAI.RVM.dot_eq_inner, rvm_cross_eq, hXt,
              ← ENNReal.ofReal_mul (sub_nonneg.mpr hu.2),
              ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (sub_nonneg.mpr hu.2))]
            congr 1; ring)).trans ?_
        refine setLIntegral_congr_fun measurableSet_Icc fun t _ => ?_
        refine setLIntegral_congr_fun measurableSet_Icc fun u _ => ?_
        refine lintegral_congr fun n => ?_
        dsimp only [χ, e]
        rw [chi_of_true hsub_mem.2]
        have hc_eq : ((((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1) ∧
              (k ∉ sel ∧ k 1 ≤ k 0 + 6)) ∧
            (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc (2⁻¹ : ℝ) 2 ∧
            1 - ⟪n.1, OAI.RVM.velocity (Z t).2⟫ ∈
              Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2)) ↔
          ((64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧
            (t - u) / (max 1 T * o (k 3)) ∈ c 2⁻¹ 2 ∧
            d n.1 (v (Z t).2) ∈ γ (k 2)) := by
          dsimp only [o, c, γ, d, v]
          exact ⟨fun h => ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.2⟩,
            fun h => ⟨⟨⟨h.1, h.2.1, h.2.2.1⟩, hsub_mem.2⟩, h.2.2.2⟩⟩
        exact chi_bin_congr hc_eq rfl
    · rw [Set.indicator_of_notMem hk]; exact bot_le

end
end OMA.Leaf_H4_H3_R1_H2

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := OMA.Leaf_H4_H3_R1_H2.leaf_main
