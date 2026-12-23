import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
lemma dot_smul_left (r:ℝ) (a b:Vec):dot (r • a) b=r*dot a b:=by
 simp [dot,mul_assoc,Finset.mul_sum]
lemma dot_eq_inner (a b:Vec):dot a b=inner ℝ a b:=by
 simp [dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
lemma dot_self (a:Vec):dot a a=‖a‖ ^ 2:=by
 rw [dot_eq_inner,real_inner_self_eq_norm_sq]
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
lemma intervalIntegral_vec_apply {g : ℝ → Vec} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (i : Fin 3) :
    (∫ t in a..b, g t) i = ∫ t in a..b, g t i := by
  exact ((PiLp.proj 2 (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).intervalIntegral_comp_comm hg).symm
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
def IncrementBootstrap (V:ℝ → Vec) (T M A P L:ℝ):Prop :=
 ∀ (n:ℕ) (a b:ℝ),0 ≤ a → a ≤ b → b ≤ T →
  (∀ t ∈ Icc a b,(2:ℝ)^n/8 ≤ q (V t) ∧ q (V t) ≤ 8*(2:ℝ)^n) →
  ‖V b-V a‖ ≤ M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/(2:ℝ)^n)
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
def velocityProjection (u b:Vec):Vec:=b - dot u b • u
lemma velocityProjection_norm (u b:Vec) (hu:‖u‖ ≤ 1):‖velocityProjection u b‖ ≤ ‖b‖:=by
 have hsq:‖u‖^2 ≤ 1:=by nlinarith [norm_nonneg u]
 have he:‖velocityProjection u b‖^2 =
   ‖b‖^2 - 2*(dot u b)^2+(dot u b)^2*‖u‖^2:=by
  rw [velocityProjection,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
   mul_pow,sq_abs,inner_smul_right,← dot_eq_inner,dot_comm b u]
  ring
 have hh:=mul_le_mul_of_nonneg_left hsq (sq_nonneg (dot u b))
 nlinarith [norm_nonneg (velocityProjection u b),norm_nonneg b]
def transverseProjection (w h : Vec) : Vec := velocityProjection (‖w‖⁻¹ • w) h
lemma transverseProjection_norm (w h : Vec) : ‖transverseProjection w h‖≤‖h‖ := by
  apply velocityProjection_norm
  by_cases hw : w=0
  · simp [hw]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
lemma hasDerivAt_norm_nonzero {Y : ℝ → Vec} {u : Vec} {s : ℝ}
    (hY : HasDerivAt Y u s) (h0 : Y s≠0) :
    HasDerivAt (fun t => ‖Y t‖) (dot (Y s) u / ‖Y s‖) s := by
  have hn := (hY.differentiableAt.norm ℝ h0).hasDerivAt
  have he := (hn.pow 2).unique hY.norm_sq
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,← dot_eq_inner] at he
  have hr : ‖Y s‖≠0 := norm_ne_zero_iff.mpr h0
  have he' : deriv (fun t => ‖Y t‖) s = dot (Y s) u / ‖Y s‖ := by
    apply (eq_div_iff hr).mpr
    linarith
  rwa [he'] at hn
def prefixClamp (T t:ℝ):ℝ:=max 0 (min T t)
lemma prefixClamp_mem {T:ℝ} (hT:0≤T) (t:ℝ):prefixClamp T t∈Icc 0 T :=
 ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
lemma prefixClamp_eq {T t:ℝ} (ht:t∈Icc 0 T):prefixClamp T t=t:=by
 simp [prefixClamp,min_eq_right ht.2,max_eq_right ht.1]
def momentumDirection (v : Vec) : Vec := ‖v‖⁻¹ • v
lemma momentumDirection_norm {v : Vec} (hv : v ≠ 0) : ‖momentumDirection v‖=1 := by
  simp [momentumDirection,norm_smul,norm_ne_zero_iff.mpr hv]
lemma hasDerivAt_momentumDirection {V : ℝ → Vec} {K : Vec} {t : ℝ}
    (hV : HasDerivAt V K t) (hv : V t ≠ 0) :
    HasDerivAt (momentumDirection ∘ V)
      (‖V t‖⁻¹ • transverseProjection (V t) K) t := by
  have hn := hasDerivAt_norm_nonzero hV hv
  have hh := (hn.inv (norm_ne_zero_iff.mpr hv)).smul hV
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,transverseProjection,velocityProjection,dot_smul_left,
      PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring
def angularMultiplier (w : ℝ) (v h : Vec) : Vec :=
  (w/‖v‖) • transverseProjection v h
def transverseCLM (v : Vec) : Vec→L[ℝ]Vec :=
  ContinuousLinearMap.id ℝ Vec -
    ((InnerProductSpace.toDual ℝ Vec) (momentumDirection v)).smulRight (momentumDirection v)
lemma transverseCLM_apply (v h : Vec) : transverseCLM v h=transverseProjection v h := by
  simp only [transverseCLM,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,InnerProductSpace.toDual_apply_apply,← dot_eq_inner]
  rfl
def angularMultiplierCLM (w : ℝ) (v : Vec) : Vec→L[ℝ]Vec := (w/‖v‖) • transverseCLM v
lemma angularMultiplierCLM_apply (w : ℝ) (v h : Vec) :
    angularMultiplierCLM w v h=angularMultiplier w v h := by
  simp only [angularMultiplierCLM,smul_apply,transverseCLM_apply,angularMultiplier]
lemma contDiffAt_transverseCLM {v : Vec} (hv : v≠0) {k : ℕ∞ω}
    (hk : k≤((⊤ : ℕ∞) : ℕ∞ω)) : ContDiffAt ℝ k transverseCLM v := by
  have hξ : ContDiffAt ℝ k momentumDirection v :=
    ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id
  exact contDiffAt_const.sub (((InnerProductSpace.toDual ℝ Vec).contDiff.of_le hk).contDiffAt.comp v hξ |>.smulRight hξ)
lemma contDiffAt_angularMultiplierCLM (w : ℝ) {v : Vec} (hv : v≠0) {k : ℕ∞ω}
    (hk : k≤((⊤ : ℕ∞) : ℕ∞ω)) : ContDiffAt ℝ k (angularMultiplierCLM w) v := by
  exact (contDiffAt_const.div (contDiffAt_id.norm ℝ hv) (norm_ne_zero_iff.mpr hv)).smul
    (contDiffAt_transverseCLM hv hk)
lemma continuousOn_momentumDirection {S : Set ℝ} {V : ℝ→Vec}
    (hV : ContinuousOn V S) (hne : ∀ t∈S,V t≠0) :
    ContinuousOn (fun t=>momentumDirection (V t)) S :=
  (hV.norm.inv₀ (fun t ht=>norm_ne_zero_iff.mpr (hne t ht))).smul hV
lemma exists_direction_step {g : ℝ→Vec} {a b δ : ℝ} (hab : a≤b)
    (hg : ContinuousOn g (Icc a b)) (hδ : 0<δ) :
    ∃c∈Icc a b, (∀t∈Icc a c,‖g t-g a‖≤δ) ∧
      (c=b ∨ ‖g c-g a‖=δ) ∧ (a<b→a<c) := by
  classical
  let f := fun t=>‖g t-g a‖
  have hf : ContinuousOn f (Icc a b) := (hg.sub continuousOn_const).norm
  have hfa : f a=0 := by simp [f]
  by_cases hex : ∃t∈Icc a b,f t=δ
  · let S : Set ℝ := Icc a b ∩ f ⁻¹' {δ}
    have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
      (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨c,hc,hmin⟩ := hS.exists_isMinOn (by simpa only [S,Set.Nonempty,mem_inter_iff,
      mem_preimage,mem_singleton_iff] using hex) continuousOn_id
    have hfc : f c=δ := hc.2
    refine ⟨c,hc.1,?_,Or.inr hfc,?_⟩
    · intro t ht
      by_contra h
      have hft : δ<f t := lt_of_not_ge h
      obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1
        (hf.mono (Icc_subset_Icc_right (ht.2.trans hc.1.2))) ⟨by simpa only [hfa] using hδ.le,hft.le⟩
      have huS : u∈S := ⟨⟨hu.1,hu.2.trans (ht.2.trans hc.1.2)⟩,he⟩
      have hct : c≤t := (hmin huS).trans hu.2
      have htc : t=c := le_antisymm ht.2 hct
      rw [htc,hfc] at hft
      exact (lt_irrefl δ hft)
    · intro _
      apply lt_of_le_of_ne hc.1.1
      intro he
      rw [←he,hfa] at hfc
      linarith
  · refine ⟨b,right_mem_Icc.mpr hab,?_,Or.inl rfl,fun h=>h⟩
    intro t ht
    by_contra h
    have hft : δ<f t := lt_of_not_ge h
    obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.1
      (hf.mono (Icc_subset_Icc_right ht.2)) ⟨by simpa only [hfa] using hδ.le,hft.le⟩
    exact hex ⟨u,⟨hu.1,hu.2.trans ht.2⟩,he⟩
lemma exists_finite_direction_stops {g : ℝ→Vec} {a b δ ℓ : ℝ}
    (hab : a≤b) (hg : ContinuousOn g (Icc a b)) (hδ : 0<δ) (hℓ : 0<ℓ)
    (hmod : ∀s∈Icc a b,∀t∈Icc a b,|t-s|<ℓ→‖g t-g s‖<δ) :
    ∃n : ℕ,∃t : ℕ→ℝ,t 0=a ∧ t n=b ∧
      (∀i≤n,t i∈Icc a b) ∧
      (∀i<n,t i<t (i+1) ∧
        (∀x∈Icc (t i) (t (i+1)),‖g x-g (t i)‖≤δ) ∧
        (i+1<n→‖g (t (i+1))-g (t i)‖=δ ∧ ℓ≤t (i+1)-t i)) := by
  classical
  let S := Icc a b
  have hs : ∀x : S,∃c∈Icc x.1 b,(∀u∈Icc x.1 c,‖g u-g x.1‖≤δ) ∧
      (c=b ∨ ‖g c-g x.1‖=δ) ∧ (x.1<b→x.1<c) := fun x=>
    exists_direction_step x.2.2 (hg.mono (Icc_subset_Icc_left x.2.1)) hδ
  let next : S→S := fun x=>⟨(hs x).choose,⟨x.2.1.trans (hs x).choose_spec.1.1,
    (hs x).choose_spec.1.2⟩⟩
  let seq : ℕ→S := fun n=>(next^[n]) ⟨a,left_mem_Icc.mpr hab⟩
  let t : ℕ→ℝ := fun n=>(seq n).1
  have ht0 : t 0=a := rfl
  have hnext (i : ℕ) : seq (i+1)=next (seq i) := by
    exact Function.iterate_succ_apply' next i _
  have htmem (i : ℕ) : t i∈Icc a b := (seq i).2
  have hstep (i : ℕ) : t i≤t (i+1) ∧
      (∀u∈Icc (t i) (t (i+1)),‖g u-g (t i)‖≤δ) ∧
      (t (i+1)=b ∨ ‖g (t (i+1))-g (t i)‖=δ) ∧
      (t i<b→t i<t (i+1)) := by
    have hh := (hs (seq i)).choose_spec
    dsimp only [t]
    rw [hnext]
    exact ⟨hh.1.1,hh.2⟩
  have hm : Monotone t := monotone_nat_of_le_succ (fun i=>(hstep i).1)
  have hsep (i : ℕ) (hi : t (i+1)≠b) : ℓ≤t (i+1)-t i := by
    have he : ‖g (t (i+1))-g (t i)‖=δ := (hstep i).2.2.1.resolve_left hi
    by_contra hh
    have hl : |t (i+1)-t i|<ℓ := by
      rw [abs_of_nonneg (sub_nonneg.mpr (hstep i).1)]
      exact lt_of_not_ge hh
    have hb := hmod (t i) (htmem i) (t (i+1)) (htmem (i+1)) hl
    rw [he] at hb
    exact lt_irrefl δ hb
  have hex : ∃n,t n=b := by
    by_contra hn
    have hne : ∀n,t n≠b := by simpa only [not_exists] using hn
    have hlower : ∀n : ℕ,a+(n:ℝ)*ℓ≤t n := by
      intro n
      induction n with
      | zero => simp only [Nat.cast_zero,zero_mul,add_zero,ht0,le_refl]
      | succ n ih =>
        have hh := hsep n (hne (n+1))
        rw [Nat.cast_add,Nat.cast_one]
        nlinarith
    obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/ℓ)
    have hh := (div_lt_iff₀ hℓ).mp hN
    have hNlo := hlower N
    have hNhi := (htmem N).2
    nlinarith
  let n := Nat.find hex
  have hnb : t n=b := Nat.find_spec hex
  have hnot : ∀i<n,t i≠b := fun i hi=>Nat.find_min hex hi
  refine ⟨n,t,ht0,hnb,fun i _=>htmem i,?_⟩
  intro i hi
  have hib : t i<b := lt_of_le_of_ne (htmem i).2 (hnot i hi)
  refine ⟨(hstep i).2.2.2 hib,(hstep i).2.1,?_⟩
  intro his
  exact ⟨(hstep i).2.2.1.resolve_left (hnot (i+1) his),hsep i (hnot (i+1) his)⟩
lemma momentumDirection_increment {v w : Vec} (hv : v≠0) (hw : w≠0) :
    ‖momentumDirection v-momentumDirection w‖≤2*‖v-w‖/‖v‖ := by
  have hvn : 0<‖v‖ := norm_pos_iff.mpr hv
  have hwn : ‖w‖≠0 := norm_ne_zero_iff.mpr hw
  have he : ‖v‖ • (momentumDirection v-momentumDirection w)=
      (v-w)+(‖w‖-‖v‖) • momentumDirection w := by
    simp only [momentumDirection,smul_sub,smul_smul,sub_mul,mul_inv_cancel₀ hvn.ne',
      mul_inv_cancel₀ hwn,one_smul]
    module
  have hh := norm_add_le (v-w) ((‖w‖-‖v‖) • momentumDirection w)
  rw [←he,norm_smul,Real.norm_eq_abs,abs_of_pos hvn,norm_smul,Real.norm_eq_abs,
    momentumDirection_norm hw,mul_one] at hh
  have hn : |‖w‖-‖v‖|≤‖v-w‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le w v
  exact (le_div_iff₀ hvn).mpr (by nlinarith)
lemma norm_momentum_of_high_band {v : Vec} {w : ℝ} (hw : 16≤w) (hq : w/8≤q v) :
    w/16≤‖v‖ := by
  have hqn := q_pos v
  have hn := norm_nonneg v
  have hqs := q_sq v
  nlinarith [sq_nonneg (q v-w/8),sq_nonneg (‖v‖-w/16)]
lemma IncrementBootstrap.direction_increment {V : ℝ→Vec} {T M A P L a b : ℝ}
    (H : IncrementBootstrap V T M A P L) (k : ℕ) (hk : 16≤(2:ℝ)^k)
    (hJ : Icc a b⊆Icc 0 T)
    (hband : ∀t∈Icc a b,(2:ℝ)^k/8≤q (V t) ∧ q (V t)≤8*(2:ℝ)^k)
    {s t : ℝ} (hs : s∈Icc a b) (ht : t∈Icc a b) :
    ‖momentumDirection (V t)-momentumDirection (V s)‖≤
      (32/(2:ℝ)^k)*(M*P*Real.sqrt |t-s|+A*|t-s| *(P^2*L/(2:ℝ)^k)) := by
  have hw : 0<(2:ℝ)^k := by positivity
  have hn (r : ℝ) (hr : r∈Icc a b) : (2:ℝ)^k/16≤‖V r‖ :=
    norm_momentum_of_high_band hk (hband r hr).1
  have hn0 (r : ℝ) (hr : r∈Icc a b) : V r≠0 := by
    apply norm_pos_iff.mp
    exact (div_pos hw (by norm_num : (0:ℝ)<16)).trans_le (hn r hr)
  have hnorm : ‖V t-V s‖≤M*P*Real.sqrt |t-s|+A*|t-s| *(P^2*L/(2:ℝ)^k) := by
    rcases le_total s t with hst|hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact H k s t (hJ hs).1 hst (hJ ht).2 (fun r hr=>hband r ⟨hs.1.trans hr.1,hr.2.trans ht.2⟩)
    · rw [norm_sub_rev,abs_of_nonpos (sub_nonpos.mpr hts),neg_sub]
      exact H k t s (hJ ht).1 hts (hJ hs).2 (fun r hr=>hband r ⟨ht.1.trans hr.1,hr.2.trans hs.2⟩)
  calc
    _ ≤ 2*‖V t-V s‖/‖V t‖ := momentumDirection_increment (hn0 t ht) (hn0 s hs)
    _ ≤ 2*‖V t-V s‖/((2:ℝ)^k/16) := div_le_div_of_nonneg_left (by positivity)
      (div_pos hw (by norm_num)) (hn t ht)
    _ = (32/(2:ℝ)^k)*‖V t-V s‖ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hnorm (by positivity)
lemma sqrt_linear_small {B C δ u : ℝ} (hB : 0<B) (hC : 0<C) (hδ : 0<δ)
    (_hu : 0≤u) (hsmall : u < min ((δ/(4*B))^2) (δ/(4*C))) :
    B*Real.sqrt u+C*u<δ := by
  have hs : Real.sqrt u<δ/(4*B) := (Real.sqrt_lt' (by positivity)).mpr (lt_of_lt_of_le hsmall (min_le_left _ _))
  have hc : u<δ/(4*C) := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hs' := (lt_div_iff₀ (show 0<4*B by positivity)).mp hs
  have hc' := (lt_div_iff₀ (show 0<4*C by positivity)).mp hc
  linarith
lemma IncrementBootstrap.finite_direction_stops {V : ℝ→Vec} {T M A P L a b δ : ℝ}
    (H : IncrementBootstrap V T M A P L) (k : ℕ) (hk : 16≤(2:ℝ)^k)
    (hab : a≤b) (hV : ContinuousOn V (Icc a b)) (hJ : Icc a b⊆Icc 0 T)
    (hband : ∀t∈Icc a b,(2:ℝ)^k/8≤q (V t) ∧ q (V t)≤8*(2:ℝ)^k)
    (hM : 0<M) (hA : 0<A) (hP : 0<P) (hL : 0<L) (hδ : 0<δ) :
    let B := (32/(2:ℝ)^k)*M*P
    let C := (32/(2:ℝ)^k)*A*(P^2*L/(2:ℝ)^k)
    let ℓ := min ((δ/(4*B))^2) (δ/(4*C))
    ∃n : ℕ,∃t : ℕ→ℝ,t 0=a ∧ t n=b ∧
      (∀i≤n,t i∈Icc a b) ∧
      (∀i<n,t i<t (i+1) ∧
        (∀x∈Icc (t i) (t (i+1)),‖momentumDirection (V x)-momentumDirection (V (t i))‖≤δ) ∧
        (i+1<n→‖momentumDirection (V (t (i+1)))-momentumDirection (V (t i))‖=δ ∧ ℓ≤t (i+1)-t i)) := by
  dsimp only
  have hB : 0<(32/(2:ℝ)^k)*M*P := by positivity
  have hC : 0<(32/(2:ℝ)^k)*A*(P^2*L/(2:ℝ)^k) := by positivity
  apply exists_finite_direction_stops hab
    (continuousOn_momentumDirection hV (fun t ht=>by
      apply norm_pos_iff.mp
      exact (div_pos (pow_pos (by norm_num : (0:ℝ)<2) k) (by norm_num : (0:ℝ)<16)).trans_le
        (norm_momentum_of_high_band hk (hband t ht).1))) hδ (by positivity)
  intro s hs t ht hst
  apply (H.direction_increment k hk hJ hband hs ht).trans_lt
  convert sqrt_linear_small hB hC hδ (abs_nonneg (t-s)) hst using 1 <;> first | rfl | ring
def angularZeroBump (w : ℝ) (hw : 0<w) : ContDiffBump (0:Vec) :=
  ⟨w/64,w/32,by positivity,by linarith⟩
def extendedAngularCLM (w : ℝ) (hw : 0<w) (v : Vec) : Vec→L[ℝ]Vec :=
  (1-angularZeroBump w hw v) • angularMultiplierCLM w v
lemma extendedAngularCLM_contDiff (w : ℝ) (hw : 0<w) :
    ContDiff ℝ ∞ (extendedAngularCLM w hw) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v=0
  · subst v
    apply (contDiffAt_const (c:=(0:Vec→L[ℝ]Vec))).congr_of_eventuallyEq
    have he := (angularZeroBump w hw).eventuallyEq_one_of_mem_ball
      (show (0:Vec)∈ball 0 (angularZeroBump w hw).rIn by simpa only [mem_ball,dist_self,angularZeroBump] using div_pos hw (by norm_num : (0:ℝ)<64))
    filter_upwards [he] with v hv
    change (1-angularZeroBump w hw v) • angularMultiplierCLM w v=0
    simp only [hv,Pi.one_apply,sub_self]
    exact zero_smul ℝ (angularMultiplierCLM w v)
  · exact ((contDiffAt_const.sub (angularZeroBump w hw).contDiff.contDiffAt).smul
      (contDiffAt_angularMultiplierCLM w hv le_rfl))
lemma extendedAngularCLM_eq (w : ℝ) (hw : 0<w) {v : Vec} (hv : w/32≤‖v‖) :
    extendedAngularCLM w hw v=angularMultiplierCLM w v := by
  have hz := (angularZeroBump w hw).zero_of_le_dist (by simpa only [dist_zero_right,angularZeroBump] using hv)
  simp only [extendedAngularCLM,hz,sub_zero,one_smul]
lemma absolutelyContinuousOnInterval_of_continuous_derivative
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g g' : ℝ → V} {a b : ℝ} (hab : a<b)
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀ t∈Ioo a b,HasDerivAt g (g' t) t) :
    AbsolutelyContinuousOnInterval g a b := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg'
  let M : ℝ≥0 := ⟨max C 0,le_max_right _ _⟩
  have hLip : LipschitzOnWith M g (Ioo a b) := by
    apply Convex.lipschitzOnWith_of_nnnorm_deriv_le
      (fun t ht=>(hd t ht).differentiableAt) _ (convex_Ioo a b)
    intro t ht
    rw [(hd t ht).deriv]
    exact_mod_cast (hC t (Ioo_subset_Icc_self ht)).trans (le_max_left C 0)
  have hc : ContinuousOn g (closure (Ioo a b)) := by simpa only [closure_Ioo hab.ne] using hg
  have hLc := LipschitzOnWith.closure hc hLip
  rw [closure_Ioo hab.ne,← uIcc_of_le hab.le] at hLc
  exact hLc.absolutelyContinuousOnInterval
lemma ac_weighted_vector_ibp_closed {ψ : ℝ → ℝ} {g g' : ℝ → Vec} {a b : ℝ}
    (hab : a≤b) (hψ : AbsolutelyContinuousOnInterval ψ a b)
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀ t∈Ioo a b,HasDerivAt g (g' t) t) :
    ∫ t in a..b, ψ t • g' t =
      ψ b • g b - ψ a • g a - ∫ t in a..b, deriv ψ t • g t := by
  rcases hab.eq_or_lt with rfl|hab
  · simp
  have hgu : ContinuousOn g (uIcc a b) := by simpa only [uIcc_of_le hab.le] using hg
  have hg'u : ContinuousOn g' (uIcc a b) := by simpa only [uIcc_of_le hab.le] using hg'
  have h₁ : IntervalIntegrable (fun t=>ψ t • g' t) volume a b :=
    (hψ.continuousOn.smul hg'u).intervalIntegrable
  have h₂ : IntervalIntegrable (fun t=>deriv ψ t • g t) volume a b :=
    hψ.intervalIntegrable_deriv.smul_continuousOn hgu
  ext i
  rw [intervalIntegral_vec_apply h₁,PiLp.sub_apply,PiLp.sub_apply,
    PiLp.smul_apply,PiLp.smul_apply,intervalIntegral_vec_apply h₂]
  simp only [PiLp.smul_apply,smul_eq_mul]
  have hdi : ∀ t∈Ioo a b,HasDerivAt (fun r=>g r i) (g' t i) t := fun t ht=>
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp_hasDerivAt t (hd t ht)
  have hgi : AbsolutelyContinuousOnInterval (fun t=>g t i) a b :=
    absolutelyContinuousOnInterval_of_continuous_derivative hab
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn hg)
      ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).continuous.comp_continuousOn hg') hdi
  have he : (∫ t in a..b,ψ t*g' t i)=∫ t in a..b,ψ t*deriv (fun r=>g r i) t := by
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    have hti : t∈Ioo a b := by simpa only [uIoo_of_le hab.le] using ht
    exact congrArg (fun x=>ψ t*x) (hdi t hti).deriv.symm
  rw [he]
  exact hψ.integral_mul_deriv_eq_deriv_mul hgi
def clippedRamp (a ℓ t : ℝ) : ℝ := min 1 (max 0 ((t-a)/ℓ))
def directionWeight (a b ℓ t : ℝ) : ℝ := clippedRamp a ℓ t-clippedRamp (b-ℓ) ℓ t
lemma clippedRamp_lipschitz (a ℓ : ℝ) : LipschitzWith ‖ℓ⁻¹‖₊ (clippedRamp a ℓ) := by
  have h : LipschitzWith ‖ℓ⁻¹‖₊ (fun t : ℝ=>(t-a)/ℓ) := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    simp only [Real.dist_eq,coe_nnnorm,Real.norm_eq_abs]
    rw [←sub_div,sub_sub_sub_cancel_right,abs_div]
    simp only [div_eq_mul_inv,abs_inv]
    exact le_of_eq (mul_comm _ _)
  exact (h.const_max 0).const_min 1
lemma clippedRamp_of_le {a ℓ t : ℝ} (hℓ : 0<ℓ) (ht : t≤a) : clippedRamp a ℓ t=0 := by
  rw [clippedRamp,max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hℓ.le)]
  norm_num
lemma clippedRamp_of_ge {a ℓ t : ℝ} (hℓ : 0<ℓ) (ht : a+ℓ≤t) : clippedRamp a ℓ t=1 := by
  have h : 1≤(t-a)/ℓ := (le_div_iff₀ hℓ).mpr (by linarith)
  rw [clippedRamp,min_eq_left (le_trans h (le_max_right _ _))]
lemma clippedRamp_of_between {a ℓ t : ℝ} (hℓ : 0<ℓ) (ht : t∈Icc a (a+ℓ)) :
    clippedRamp a ℓ t=(t-a)/ℓ := by
  have h0 : 0≤(t-a)/ℓ := div_nonneg (sub_nonneg.mpr ht.1) hℓ.le
  have h1 : (t-a)/ℓ≤1 := (div_le_iff₀ hℓ).mpr (by linarith [ht.2])
  rw [clippedRamp,max_eq_right h0,min_eq_right h1]
lemma directionWeight_lipschitz (a b ℓ : ℝ) :
    LipschitzWith (‖ℓ⁻¹‖₊+‖ℓ⁻¹‖₊) (directionWeight a b ℓ) :=
  (clippedRamp_lipschitz a ℓ).sub (clippedRamp_lipschitz (b-ℓ) ℓ)
lemma directionWeight_left {a b ℓ t : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (ht : t∈Icc a (a+ℓ)) : directionWeight a b ℓ t=(t-a)/ℓ := by
  rw [directionWeight,clippedRamp_of_between hℓ ht,clippedRamp_of_le hℓ (by linarith [ht.2]),sub_zero]
lemma directionWeight_middle {a b ℓ t : ℝ} (hℓ : 0<ℓ) (_hab : 2*ℓ≤b-a)
    (ht : t∈Icc (a+ℓ) (b-ℓ)) : directionWeight a b ℓ t=1 := by
  rw [directionWeight,clippedRamp_of_ge hℓ ht.1,clippedRamp_of_le hℓ ht.2,sub_zero]
lemma directionWeight_right {a b ℓ t : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (ht : t∈Icc (b-ℓ) b) : directionWeight a b ℓ t=(b-t)/ℓ := by
  rw [directionWeight,clippedRamp_of_ge hℓ (by linarith [ht.1]),
    clippedRamp_of_between hℓ (by simpa only [sub_add_cancel] using ht)]
  field_simp
  ring
lemma directionWeight_endpoints {a b ℓ : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a) :
    directionWeight a b ℓ a=0 ∧ directionWeight a b ℓ b=0 := by
  constructor
  · rw [directionWeight_left hℓ hab ⟨le_rfl,by linarith⟩,sub_self,zero_div]
  · rw [directionWeight_right hℓ hab ⟨by linarith,le_rfl⟩,sub_self,zero_div]
lemma directionWeight_bounds {a b ℓ t : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a) :
    0≤directionWeight a b ℓ t ∧ directionWeight a b ℓ t≤1 := by
  have hmon : clippedRamp (b-ℓ) ℓ t≤clippedRamp a ℓ t := by
    apply min_le_min le_rfl
    apply max_le_max le_rfl
    exact div_le_div_of_nonneg_right (by linarith) hℓ.le
  have h0 (c : ℝ) : 0≤clippedRamp c ℓ t := le_min (by norm_num) (le_max_left _ _)
  have h1 (c : ℝ) : clippedRamp c ℓ t≤1 := min_le_left _ _
  unfold directionWeight
  constructor
  · exact sub_nonneg.mpr hmon
  · linarith [h0 (b-ℓ),h1 a]
lemma directionWeight_deriv_left {a b ℓ t : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (ht : t∈Ioo a (a+ℓ)) : deriv (directionWeight a b ℓ) t=ℓ⁻¹ := by
  have he : directionWeight a b ℓ =ᶠ[𝓝 t] (fun u=>(u-a)/ℓ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact directionWeight_left hℓ hab (Ioo_subset_Icc_self hu)
  have hd := (((hasDerivAt_id t).sub_const a).div_const ℓ).congr_of_eventuallyEq he
  simpa only [one_div] using hd.deriv
lemma directionWeight_deriv_middle {a b ℓ t : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (ht : t∈Ioo (a+ℓ) (b-ℓ)) : deriv (directionWeight a b ℓ) t=0 := by
  have he : directionWeight a b ℓ =ᶠ[𝓝 t] (fun _=>1) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact directionWeight_middle hℓ hab (Ioo_subset_Icc_self hu)
  exact ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq he).deriv
lemma directionWeight_deriv_right {a b ℓ t : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (ht : t∈Ioo (b-ℓ) b) : deriv (directionWeight a b ℓ) t= -ℓ⁻¹ := by
  have he : directionWeight a b ℓ =ᶠ[𝓝 t] (fun u=>(b-u)/ℓ) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
    exact directionWeight_right hℓ hab (Ioo_subset_Icc_self hu)
  have hd := (((hasDerivAt_id t).const_sub b).div_const ℓ).congr_of_eventuallyEq he
  simpa only [neg_div,one_div] using hd.deriv
lemma directionWeight_signed_average {a b ℓ : ℝ} {g g' : ℝ→Vec}
    (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀t∈Ioo a b,HasDerivAt g (g' t) t) :
    (∫t in a..b,directionWeight a b ℓ t • g' t)=
      ℓ⁻¹ • ((∫t in b-ℓ..b,g t)-(∫t in a..a+ℓ,g t)) := by
  have hab' : a≤b := by linarith
  have hL : a≤a+ℓ := by linarith
  have hC : a+ℓ≤b-ℓ := by linarith
  have hR : b-ℓ≤b := by linarith
  have hψ := (directionWeight_lipschitz a b ℓ).lipschitzOnWith (s:=uIcc a b) |>.absolutelyContinuousOnInterval
  have hu : ContinuousOn g (uIcc a b) := by simpa only [uIcc_of_le hab'] using hg
  have hi := hψ.intervalIntegrable_deriv.smul_continuousOn hu
  have hiL : IntervalIntegrable (fun t=>deriv (directionWeight a b ℓ) t • g t) volume a (a+ℓ) :=
    hi.mono_set (by rw [uIcc_of_le hL,uIcc_of_le hab']; exact Icc_subset_Icc le_rfl (hC.trans hR))
  have hiR : IntervalIntegrable (fun t=>deriv (directionWeight a b ℓ) t • g t) volume (b-ℓ) b :=
    hi.mono_set (by rw [uIcc_of_le hR,uIcc_of_le hab']; exact Icc_subset_Icc (hL.trans hC) le_rfl)
  have hiC : IntervalIntegrable (fun t=>deriv (directionWeight a b ℓ) t • g t) volume (a+ℓ) (b-ℓ) :=
    hi.mono_set (by rw [uIcc_of_le hC,uIcc_of_le hab']; exact Icc_subset_Icc hL hR)
  have eL : (∫t in a..a+ℓ,deriv (directionWeight a b ℓ) t • g t)=ℓ⁻¹ • ∫t in a..a+ℓ,g t := by
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [directionWeight_deriv_left hℓ hab (by simpa only [uIoo_of_le hL] using ht)]
  have eR : (∫t in b-ℓ..b,deriv (directionWeight a b ℓ) t • g t)= -ℓ⁻¹ • ∫t in b-ℓ..b,g t := by
    rw [←intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [directionWeight_deriv_right hℓ hab (by simpa only [uIoo_of_le hR] using ht)]
  have eC : (∫t in a+ℓ..b-ℓ,deriv (directionWeight a b ℓ) t • g t)=0 := by
    rw [←intervalIntegral.integral_zero (a:=a+ℓ) (b:=b-ℓ)]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [directionWeight_deriv_middle hℓ hab (by simpa only [uIoo_of_le hC] using ht),zero_smul]
  rw [ac_weighted_vector_ibp_closed hab' hψ hg hg' hd,
    (directionWeight_endpoints hℓ hab).1,(directionWeight_endpoints hℓ hab).2]
  simp only [zero_smul,sub_self]
  rw [←intervalIntegral.integral_add_adjacent_intervals hiL (hiC.trans hiR),
    ←intervalIntegral.integral_add_adjacent_intervals hiC hiR,eL,eC,eR,zero_add,zero_sub]
  rw [neg_smul,smul_sub]
  abel
lemma interval_average_error {a b ε : ℝ} {g : ℝ→Vec} {v : Vec}
    (hab : a<b) (hg : ContinuousOn g (Icc a b))
    (hb : ∀t∈Icc a b,‖g t-v‖≤ε) :
    ‖(b-a)⁻¹ • (∫t in a..b,g t)-v‖≤ε := by
  have hpos : 0<b-a := sub_pos.mpr hab
  have hi : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab.le
  have he : (b-a)⁻¹ • (∫t in a..b,g t)-v =
      (b-a)⁻¹ • (∫t in a..b,g t-v) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const,smul_sub,smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hpos)]
  have hb' : ‖∫t in a..b,g t-v‖≤ε*(b-a) := by
    convert intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht=>hb t ?_) using 1
    · rw [abs_of_pos hpos]
    · rw [uIoc_of_le hab.le] at ht
      exact Ioc_subset_Icc_self ht
  calc
    _ ≤ (b-a)⁻¹*(ε*(b-a)) := mul_le_mul_of_nonneg_left hb' (inv_pos.mpr hpos).le
    _ = ε := by field_simp
lemma directionWeight_signed_error {a b ℓ ε : ℝ} {g g' : ℝ→Vec}
    (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀t∈Ioo a b,HasDerivAt g (g' t) t)
    (hleft : ∀t∈Icc a (a+ℓ),‖g t-g a‖≤ε)
    (hright : ∀t∈Icc (b-ℓ) b,‖g t-g b‖≤ε) :
    ‖(∫t in a..b,directionWeight a b ℓ t • g' t)-(g b-g a)‖≤2*ε := by
  have hL : ‖ℓ⁻¹ • (∫t in a..a+ℓ,g t)-g a‖≤ε := by
    simpa only [add_sub_cancel_left] using interval_average_error (by linarith : a<a+ℓ)
      (hg.mono (Icc_subset_Icc le_rfl (by linarith))) hleft
  have hR : ‖ℓ⁻¹ • (∫t in b-ℓ..b,g t)-g b‖≤ε := by
    simpa only [sub_sub_cancel] using interval_average_error (by linarith : b-ℓ<b)
      (hg.mono (Icc_subset_Icc (by linarith) le_rfl)) hright
  rw [directionWeight_signed_average hℓ hab hg hg' hd,smul_sub]
  have he : ℓ⁻¹ • (∫t in b-ℓ..b,g t)-ℓ⁻¹ • (∫t in a..a+ℓ,g t)-(g b-g a)=
      (ℓ⁻¹ • (∫t in b-ℓ..b,g t)-g b)-(ℓ⁻¹ • (∫t in a..a+ℓ,g t)-g a) := by abel
  rw [he]
  exact (norm_sub_le _ _).trans (by linarith)
lemma directionWeight_signed_exit {a b ℓ δ : ℝ} {g g' : ℝ→Vec}
    (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀t∈Ioo a b,HasDerivAt g (g' t) t)
    (hleft : ∀t∈Icc a (a+ℓ),‖g t-g a‖≤δ/4)
    (hright : ∀t∈Icc (b-ℓ) b,‖g t-g b‖≤δ/4)
    (hexit : δ≤‖g b-g a‖) :
    δ/2≤‖∫t in a..b,directionWeight a b ℓ t • g' t‖ := by
  have he := directionWeight_signed_error hℓ hab hg hg' hd hleft hright
  have hn := norm_sub_norm_le (g b-g a) (∫t in a..b,directionWeight a b ℓ t • g' t)
  rw [norm_sub_rev (g b-g a) (∫t in a..b,directionWeight a b ℓ t • g' t)] at hn
  linarith
lemma directionWeight_total_variation {a b ℓ : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a) :
    (∫t in a..b,|deriv (directionWeight a b ℓ) t|)=2 := by
  have hab' : a≤b := by linarith
  have hL : a≤a+ℓ := by linarith
  have hC : a+ℓ≤b-ℓ := by linarith
  have hR : b-ℓ≤b := by linarith
  have hψ := (directionWeight_lipschitz a b ℓ).lipschitzOnWith (s:=uIcc a b) |>.absolutelyContinuousOnInterval
  have hi : IntervalIntegrable (fun t=>|deriv (directionWeight a b ℓ) t|) volume a b :=
    hψ.intervalIntegrable_deriv.norm
  have hiL := hi.mono_set (show uIcc a (a+ℓ)⊆uIcc a b by
    rw [uIcc_of_le hL,uIcc_of_le hab']; exact Icc_subset_Icc le_rfl (hC.trans hR))
  have hiC := hi.mono_set (show uIcc (a+ℓ) (b-ℓ)⊆uIcc a b by
    rw [uIcc_of_le hC,uIcc_of_le hab']; exact Icc_subset_Icc hL hR)
  have hiR := hi.mono_set (show uIcc (b-ℓ) b⊆uIcc a b by
    rw [uIcc_of_le hR,uIcc_of_le hab']; exact Icc_subset_Icc (hL.trans hC) le_rfl)
  have eL : (∫t in a..a+ℓ,|deriv (directionWeight a b ℓ) t|)=1 := by
    calc
      _ = ∫t in a..a+ℓ,ℓ⁻¹ := by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        dsimp only
        rw [directionWeight_deriv_left hℓ hab (by simpa only [uIoo_of_le hL] using ht),
          abs_of_pos (inv_pos.mpr hℓ)]
      _ = 1 := by rw [intervalIntegral.integral_const]; simp [hℓ.ne']
  have eR : (∫t in b-ℓ..b,|deriv (directionWeight a b ℓ) t|)=1 := by
    calc
      _ = ∫t in b-ℓ..b,ℓ⁻¹ := by
        apply intervalIntegral.integral_congr_uIoo
        intro t ht
        dsimp only
        rw [directionWeight_deriv_right hℓ hab (by simpa only [uIoo_of_le hR] using ht),
          abs_neg,abs_of_pos (inv_pos.mpr hℓ)]
      _ = 1 := by rw [intervalIntegral.integral_const]; simp [hℓ.ne']
  have eC : (∫t in a+ℓ..b-ℓ,|deriv (directionWeight a b ℓ) t|)=0 := by
    rw [←intervalIntegral.integral_zero (a:=a+ℓ) (b:=b-ℓ)]
    apply intervalIntegral.integral_congr_uIoo
    intro t ht
    dsimp only
    rw [directionWeight_deriv_middle hℓ hab (by simpa only [uIoo_of_le hC] using ht),abs_zero]
  rw [←intervalIntegral.integral_add_adjacent_intervals hiL (hiC.trans hiR),
    ←intervalIntegral.integral_add_adjacent_intervals hiC hiR,eL,eC,eR]
  norm_num
lemma directionWeight_tsupport {a b ℓ : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a) :
    tsupport (directionWeight a b ℓ)⊆Icc a b := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  have he : directionWeight a b ℓ t=0 := by
    rcases not_and_or.mp hn with ht|ht
    all_goals rw [not_le] at ht
    · rw [directionWeight,clippedRamp_of_le hℓ ht.le,clippedRamp_of_le hℓ (by linarith),sub_self]
    · rw [directionWeight,clippedRamp_of_ge hℓ (by linarith),clippedRamp_of_ge hℓ (by linarith),sub_self]
  exact ht he
lemma continuousOn_angular_force {S : Set ℝ} {V K : ℝ→Vec}
    (hV : ContinuousOn V S) (hK : ContinuousOn K S) (hv : ∀t∈S,V t≠0) (w : ℝ) :
    ContinuousOn (fun t=>angularMultiplier w (V t) (K t)) S := by
  have hG : ContinuousOn (fun t=>angularMultiplierCLM w (V t)) S := by
    intro t ht
    exact (contDiffAt_angularMultiplierCLM w (hv t ht) (k:=1) (by simp)).continuousAt.comp_continuousWithinAt (hV t ht)
  simpa only [angularMultiplierCLM_apply] using hG.clm_apply hK
lemma exists_weighted_exit_of_modulus {g g' : ℝ→Vec} {a b δ ε : ℝ}
    (hab : a≤b) (hδ : 0<δ) (hε : 0<ε)
    (hg : ContinuousOn g (Icc a b)) (hg' : ContinuousOn g' (Icc a b))
    (hd : ∀t∈Ioo a b,HasDerivAt g (g' t) t)
    (hsmall : ∀s∈Icc a b,∀t∈Icc a b,|t-s|<ε→‖g t-g s‖<δ/4)
    (hex : δ≤‖g b-g a‖) :
    ∃ℓ : ℝ,0<ℓ ∧ 2*ℓ≤b-a ∧
      (δ/2≤‖∫t in a..b,directionWeight a b ℓ t • g' t‖) ∧
      (∫t in a..b,|deriv (directionWeight a b ℓ) t|)=2 ∧
      tsupport (directionWeight a b ℓ)⊆Icc a b := by
  have hlen : ε≤b-a := by
    by_contra hn
    have hh := hsmall a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab)
      (show |b-a|<ε by rw [abs_of_nonneg (sub_nonneg.mpr hab)]; exact lt_of_not_ge hn)
    linarith
  let ℓ := ε/2
  have hℓ : 0<ℓ := by dsimp [ℓ]; positivity
  have hsep : 2*ℓ≤b-a := by dsimp [ℓ]; linarith
  have hleft : ∀t∈Icc a (a+ℓ),‖g t-g a‖≤δ/4 := by
    intro t ht
    exact (hsmall a (left_mem_Icc.mpr hab) t
      ⟨ht.1,by dsimp [ℓ] at ht; linarith [ht.2]⟩
      (by rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]; dsimp [ℓ] at ht; linarith [ht.2])).le
  have hright : ∀t∈Icc (b-ℓ) b,‖g t-g b‖≤δ/4 := by
    intro t ht
    exact (hsmall b (right_mem_Icc.mpr hab) t
      ⟨by dsimp [ℓ] at ht; linarith [ht.1],ht.2⟩
      (by rw [abs_of_nonpos (sub_nonpos.mpr ht.2)]; dsimp [ℓ] at ht; linarith [ht.1])).le
  exact ⟨ℓ,hℓ,hsep,directionWeight_signed_exit hℓ hsep hg hg' hd hleft hright hex,
    directionWeight_total_variation hℓ hsep,directionWeight_tsupport hℓ hsep⟩
lemma IncrementBootstrap.direction_modulus {V : ℝ→Vec} {T M A P L a b δ : ℝ}
    (H : IncrementBootstrap V T M A P L) (k : ℕ) (hk : 16≤(2:ℝ)^k)
    (hJ : Icc a b⊆Icc 0 T)
    (hband : ∀t∈Icc a b,(2:ℝ)^k/8≤q (V t) ∧ q (V t)≤8*(2:ℝ)^k)
    (hM : 0<M) (hA : 0<A) (hP : 0<P) (hL : 0<L) (hδ : 0<δ) :
    ∃ε : ℝ,0<ε ∧ ∀s∈Icc a b,∀t∈Icc a b,|t-s|<ε→
      ‖momentumDirection (V t)-momentumDirection (V s)‖<δ := by
  have hB : 0<(32/(2:ℝ)^k)*M*P := by positivity
  have hC : 0<(32/(2:ℝ)^k)*A*(P^2*L/(2:ℝ)^k) := by positivity
  refine ⟨min ((δ/(4*((32/(2:ℝ)^k)*M*P)))^2)
    (δ/(4*((32/(2:ℝ)^k)*A*(P^2*L/(2:ℝ)^k)))),by positivity,?_⟩
  intro s hs t ht hst
  apply (H.direction_increment k hk hJ hband hs ht).trans_lt
  convert sqrt_linear_small hB hC hδ (abs_nonneg (t-s)) hst using 1 <;> first | rfl | ring
lemma IncrementBootstrap.exists_weighted_angular_exit {V K : ℝ→Vec}
    {T M A P L a b δ : ℝ} (H : IncrementBootstrap V T M A P L)
    (k : ℕ) (hk : 16≤(2:ℝ)^k) (hJ : Icc a b⊆Icc 0 T) (hab : a≤b)
    (hV : ContinuousOn V (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hd : ∀t∈Ioo a b,HasDerivAt V (K t) t)
    (hband : ∀t∈Icc a b,(2:ℝ)^k/8≤q (V t) ∧ q (V t)≤8*(2:ℝ)^k)
    (hM : 0<M) (hA : 0<A) (hP : 0<P) (hL : 0<L) (hδ : 0<δ)
    (hexit : δ≤‖momentumDirection (V b)-momentumDirection (V a)‖) :
    ∃ℓ : ℝ,0<ℓ ∧ 2*ℓ≤b-a ∧
      ((2:ℝ)^k*δ/2≤‖∫t in a..b,directionWeight a b ℓ t • angularMultiplier ((2:ℝ)^k) (V t) (K t)‖) ∧
      (∫t in a..b,|deriv (directionWeight a b ℓ) t|)=2 ∧
      tsupport (directionWeight a b ℓ)⊆Icc a b := by
  have hw : 0<(2:ℝ)^k := by positivity
  have hv (t : ℝ) (ht : t∈Icc a b) : V t≠0 := by
    apply norm_pos_iff.mp
    exact (div_pos hw (by norm_num : (0:ℝ)<16)).trans_le
      (norm_momentum_of_high_band hk (hband t ht).1)
  obtain ⟨ε,hε,hsmall⟩ := H.direction_modulus k hk hJ hband hM hA hP hL
    (show 0<δ/4 by positivity)
  apply exists_weighted_exit_of_modulus (g:=fun t=>((2:ℝ)^k) • momentumDirection (V t)) hab
    (mul_pos hw hδ) hε ((continuousOn_momentumDirection hV hv).const_smul ((2:ℝ)^k))
    (continuousOn_angular_force hV hK hv _)
  · intro t ht
    convert (hasDerivAt_momentumDirection (hd t ht) (hv t (Ioo_subset_Icc_self ht))).const_smul ((2:ℝ)^k) using 1 <;>
      first | rfl | simp only [angularMultiplier,smul_smul,div_eq_mul_inv]
  · intro s hs t ht hst
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    convert mul_lt_mul_of_pos_left (hsmall s hs t ht hst) hw using 1 <;> first | rfl | ring
  · rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left hexit hw.le
section
universe u
def SpatialJetRegular {U W:Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup W] [NormedSpace ℝ W] (n:ℕ∞) (J:Set ℝ) (F:ℝ × U → W):Prop :=
 (∀ t∈J,ContDiff ℝ ∞ (fun x=>F (t,x))) ∧
  ∀ j:ℕ,ContDiffOn ℝ n (fun p:ℝ × U=>iteratedFDeriv ℝ j (fun x=>F (p.1,x)) p.2) {p | p.1∈J}
end
section
universe u
variable {U V W Z : Type u} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z] {n : ℕ∞} {J : Set ℝ}
lemma SpatialJetRegular.deriv {F : ℝ × U → W} (hF : SpatialJetRegular n J F) :
    SpatialJetRegular n J (fun p : ℝ × U => fderiv ℝ (fun x => F (p.1,x)) p.2) := by
  refine ⟨fun t ht => (hF.1 t ht).fderiv_right (m:=∞) (by simp),fun j => ?_⟩
  let A : (U [×(j+1)]→L[ℝ] W) →L[ℝ] (U [×j]→L[ℝ] U →L[ℝ] W) :=
    (continuousMultilinearCurryRightEquiv' ℝ j U W).toContinuousLinearEquiv.toContinuousLinearMap
  have he := ContinuousLinearMap.contDiff (𝕜:=ℝ) (E:=U [×(j+1)]→L[ℝ] W)
    (F:=U [×j]→L[ℝ] U →L[ℝ] W) (n:=(n:ℕ∞ω)) A
  have h := he.comp_contDiffOn (hF.2 (j+1))
  simpa [A,iteratedFDeriv_succ_eq_comp_right,Function.comp_def] using h
end
lemma directionWeight_ne_zero_interior {a b ℓ t : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ≤b-a)
    (ht : directionWeight a b ℓ t≠0) : t∈Ioo a b := by
  have hc : t∈Icc a b := directionWeight_tsupport hℓ hab (subset_closure ht)
  refine ⟨lt_of_le_of_ne hc.1 ?_,lt_of_le_of_ne hc.2 ?_⟩
  · intro he
    subst t
    exact ht (directionWeight_endpoints hℓ hab).1
  · intro he
    subst t
    exact ht (directionWeight_endpoints hℓ hab).2
lemma directionWeight_sum_le_one {ι : Type*} (S : Finset ι) (a b ℓ : ι→ℝ)
    (hℓ : ∀i∈S,0<ℓ i) (hlen : ∀i∈S,2*ℓ i≤b i-a i)
    (hdis : (S:Set ι).Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j)))) (t : ℝ) :
    ∑i∈S,directionWeight (a i) (b i) (ℓ i) t≤1 := by
  classical
  by_cases hz : ∀i∈S,directionWeight (a i) (b i) (ℓ i) t=0
  · simp only [Finset.sum_eq_zero hz,zero_le_one]
  · push Not at hz
    obtain ⟨i,hi,hit⟩ := hz
    rw [Finset.sum_eq_single i]
    · exact (directionWeight_bounds (hℓ i hi) (hlen i hi)).2
    · intro j hj hji
      by_contra hn
      exact Set.disjoint_left.mp (hdis hi hj (Ne.symm hji))
        (directionWeight_ne_zero_interior (hℓ i hi) (hlen i hi) hit)
        (directionWeight_ne_zero_interior (hℓ j hj) (hlen j hj) hn)
    · exact fun hn=>(hn hi).elim
lemma angularMultiplierCLM_norm_le {w : ℝ} (hw : 0<w) {v : Vec}
    (hv : w/64 ≤ ‖v‖) : ‖angularMultiplierCLM w v‖ ≤ 64 := by
  have hρ : 0<‖v‖ := (div_pos hw (by norm_num)).trans_le hv
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro h
  rw [angularMultiplierCLM_apply,angularMultiplier,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hw hρ)]
  apply mul_le_mul _ (transverseProjection_norm v h) (norm_nonneg _) (by norm_num)
  apply (div_le_iff₀ hρ).mpr
  linarith only [hv]
lemma directionWeight_integrable {a b ℓ : ℝ} (hℓ : 0<ℓ) (hab : 2*ℓ ≤ b-a) :
    Integrable (directionWeight a b ℓ) := by
  have hc : HasCompactSupport (directionWeight a b ℓ) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (directionWeight_tsupport hℓ hab)
  exact (directionWeight_lipschitz a b ℓ).continuous.integrable_of_hasCompactSupport hc
lemma directionWeight_family_mass {ι : Type*} (S : Finset ι) (a b ℓ : ι→ℝ)
    (hℓ : ∀i∈S,0<ℓ i) (hlen : ∀i∈S,2*ℓ i ≤ b i-a i)
    (hdis : (S:Set ι).Pairwise (fun i j=>Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    {c d T : ℝ} (hcd : c ≤ d) (hcell : ∀i∈S,Icc (a i) (b i)⊆Icc c d) :
    (∑i∈S,∫t in Ioo (0:ℝ) T,|directionWeight (a i) (b i) (ℓ i) t|) ≤ d-c := by
  have hi (i : ι) (hi : i∈S) : Integrable (directionWeight (a i) (b i) (ℓ i)) :=
    directionWeight_integrable (hℓ i hi) (hlen i hi)
  have hn (i : ι) (hi : i∈S) (t : ℝ) : 0 ≤ directionWeight (a i) (b i) (ℓ i) t :=
    (directionWeight_bounds (hℓ i hi) (hlen i hi)).1
  have hsumint : Integrable (fun t=>∑i∈S,directionWeight (a i) (b i) (ℓ i) t) :=
    integrable_finsetSum S hi
  calc
    _ = ∫t in Ioo (0:ℝ) T,∑i∈S,directionWeight (a i) (b i) (ℓ i) t := by
      rw [integral_finsetSum S (fun i hiS=>(hi i hiS).integrableOn)]
      apply Finset.sum_congr rfl
      intro i hiS
      simp_rw [abs_of_nonneg (hn i hiS _)]
    _ ≤ ∫t,∑i∈S,directionWeight (a i) (b i) (ℓ i) t :=
      integral_mono_measure Measure.restrict_le_self
        (ae_of_all _ (fun t=>Finset.sum_nonneg (fun i hiS=>hn i hiS t))) hsumint
    _ = ∫t in Icc c d,∑i∈S,directionWeight (a i) (b i) (ℓ i) t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      apply Finset.sum_eq_zero
      intro i hiS
      exact image_eq_zero_of_notMem_tsupport
        (fun hit=>ht (hcell i hiS (directionWeight_tsupport (hℓ i hiS) (hlen i hiS) hit)))
    _ ≤ ∫_t in Icc c d,(1:ℝ) := by
      apply integral_mono_ae hsumint.integrableOn (integrableOn_const measure_Icc_lt_top.ne)
      exact ae_of_all _ (fun t=>directionWeight_sum_le_one S a b ℓ hℓ hlen hdis t)
    _ = d-c := by
      simp only [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hcd),smul_eq_mul,mul_one]
structure WeightedDirectionPartition (V K : ℝ → Vec) (a b w δ : ℝ) where
  count : ℕ
  time : ℕ → ℝ
  ramp : ℕ → ℝ
  initial : time 0 = a
  terminal : time count = b
  time_mem : ∀ i ≤ count, time i ∈ Icc a b
  strict : StrictMonoOn time (Iic count)
  direction_control : ∀ i < count, ∀ t ∈ Icc (time i) (time (i+1)),
    ‖momentumDirection (V t) - momentumDirection (V (time i))‖ ≤ δ
  exit : ∀ i < count-1,
    ‖momentumDirection (V (time (i+1))) - momentumDirection (V (time i))‖ = δ
  ramp_pos : ∀ i < count-1, 0 < ramp i
  ramp_separation : ∀ i < count-1, 2*ramp i ≤ time (i+1)-time i
  signed_exit : ∀ i < count-1,
    w*δ/2 ≤ ‖∫ t in time i..time (i+1),
      directionWeight (time i) (time (i+1)) (ramp i) t • angularMultiplier w (V t) (K t)‖
  variation : ∀ i < count-1,
    (∫ t in time i..time (i+1), |deriv (directionWeight (time i) (time (i+1)) (ramp i)) t|) = 2
lemma IncrementBootstrap.weighted_direction_partition {V K : ℝ → Vec}
    {T M A P L a b δ : ℝ} (H : IncrementBootstrap V T M A P L)
    (k : ℕ) (hk : 16 ≤ (2:ℝ)^k) (hab : a ≤ b)
    (hJ : Icc a b ⊆ Icc 0 T) (hV : ContinuousOn V (Icc a b))
    (hK : ContinuousOn K (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt V (K t) t)
    (hband : ∀ t ∈ Icc a b, (2:ℝ)^k/8 ≤ q (V t) ∧ q (V t) ≤ 8*(2:ℝ)^k)
    (hM : 0 < M) (hA : 0 < A) (hP : 0 < P) (hL : 0 < L) (hδ : 0 < δ) :
    Nonempty (WeightedDirectionPartition V K a b ((2:ℝ)^k) δ) := by
  classical
  obtain ⟨n,t,ht0,htn,htmem,hstep⟩ :=
    H.finite_direction_stops k hk hab hV hJ hband hM hA hP hL hδ
  have hcell (i : ℕ) (hi : i < n) : Icc (t i) (t (i+1)) ⊆ Icc a b :=
    Icc_subset_Icc (htmem i (by omega)).1 (htmem (i+1) (by omega)).2
  have hwit (i : ℕ) (hi : i < n-1) :
      ∃ ℓ : ℝ, 0 < ℓ ∧ 2*ℓ ≤ t (i+1)-t i ∧
        ((2:ℝ)^k*δ/2 ≤ ‖∫ u in t i..t (i+1),
          directionWeight (t i) (t (i+1)) ℓ u • angularMultiplier ((2:ℝ)^k) (V u) (K u)‖) ∧
        (∫ u in t i..t (i+1), |deriv (directionWeight (t i) (t (i+1)) ℓ) u|)=2 ∧
        tsupport (directionWeight (t i) (t (i+1)) ℓ) ⊆ Icc (t i) (t (i+1)) := by
    have hin : i < n := by omega
    apply H.exists_weighted_angular_exit k hk ((hcell i hin).trans hJ) (hstep i hin).1.le
      (hV.mono (hcell i hin)) (hK.mono (hcell i hin))
    · intro u hu
      exact hd u ⟨(htmem i (by omega)).1.trans_lt hu.1,
        hu.2.trans_le (htmem (i+1) (by omega)).2⟩
    · exact fun u hu => hband u (hcell i hin hu)
    · exact hM
    · exact hA
    · exact hP
    · exact hL
    · exact hδ
    · exact ((hstep i hin).2.2 (by omega)).1.ge
  let ℓ : ℕ → ℝ := fun i => if hi : i < n-1 then (hwit i hi).choose else 1
  have hℓ (i : ℕ) (hi : i < n-1) : ℓ i = (hwit i hi).choose := dite_eq_left hi
  refine ⟨{
    count := n, time := t, ramp := ℓ, initial := ht0, terminal := htn,
    time_mem := htmem,
    strict := strictMonoOn_Iic_of_lt_succ (fun i hi => (hstep i hi).1),
    direction_control := fun i hi => (hstep i hi).2.1,
    exit := fun i hi => ((hstep i (by omega)).2.2 (by omega)).1,
    ramp_pos := ?_, ramp_separation := ?_, signed_exit := ?_, variation := ?_ }⟩
  · intro i hi
    rw [hℓ i hi]
    exact (hwit i hi).choose_spec.1
  · intro i hi
    rw [hℓ i hi]
    exact (hwit i hi).choose_spec.2.1
  · intro i hi
    rw [hℓ i hi]
    exact (hwit i hi).choose_spec.2.2.1
  · intro i hi
    rw [hℓ i hi]
    exact (hwit i hi).choose_spec.2.2.2.1
section
variable {V K : ℝ → Vec} {a b w δ : ℝ}
namespace WeightedDirectionPartition
lemma cell_subset (D : WeightedDirectionPartition V K a b w δ)
    {i : ℕ} (hi : i < D.count) : Icc (D.time i) (D.time (i+1)) ⊆ Icc a b :=
  Icc_subset_Icc (D.time_mem i (by omega)).1 (D.time_mem (i+1) (by omega)).2
lemma interiors_disjoint (D : WeightedDirectionPartition V K a b w δ) :
    (Finset.range (D.count-1) : Set ℕ).Pairwise
      (fun i j => Disjoint (Ioo (D.time i) (D.time (i+1)))
        (Ioo (D.time j) (D.time (j+1)))) := by
  intro i hi j hj hne
  have hi' : i < D.count-1 := Finset.mem_range.mp hi
  have hj' : j < D.count-1 := Finset.mem_range.mp hj
  apply Ioo_disjoint_Ioo.mpr
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact (min_le_left _ _).trans ((D.strict.monotoneOn (by simp only [mem_Iic]; omega)
      (by simp only [mem_Iic]; omega) (by omega)).trans (le_max_right _ _))
  · exact (min_le_right _ _).trans ((D.strict.monotoneOn (by simp only [mem_Iic]; omega)
      (by simp only [mem_Iic]; omega) (by omega)).trans (le_max_left _ _))
lemma complete_force_lower (D : WeightedDirectionPartition V K a b w δ) :
    (D.count-1 : ℕ)*w*δ/2 ≤ ∑ i ∈ Finset.range (D.count-1),
      ‖∫ t in D.time i..D.time (i+1),
        directionWeight (D.time i) (D.time (i+1)) (D.ramp i) t •
          angularMultiplier w (V t) (K t)‖ := by
  calc
    _ = ∑ i ∈ Finset.range (D.count-1), w*δ/2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum (fun i hi => D.signed_exit i (Finset.mem_range.mp hi))
end WeightedDirectionPartition
end
lemma directionWeight_interval_eq_global {a b ℓ T : ℝ} (hℓ : 0<ℓ)
    (hlen : 2*ℓ≤b-a) (hcell : Icc a b⊆Icc 0 T) (H : ℝ→Vec) :
    (∫t in a..b,directionWeight a b ℓ t • H t)=
      ∫t in Ioo (0:ℝ) T,directionWeight a b ℓ t • H t := by
  have hab : a≤b := by linarith
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  symm
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo
  · intro t ht
    exact ⟨(hcell ⟨le_rfl,hab⟩).1.trans_lt ht.1,ht.2.trans_le (hcell ⟨hab,le_rfl⟩).2⟩
  · intro t ht
    have hz : directionWeight a b ℓ t=0 := by
      by_contra hn
      exact ht.2 (directionWeight_ne_zero_interior hℓ hlen hn)
    rw [hz,zero_smul]
lemma direction_receiver_charge_scalar_bound {F C H w L : ℝ}
    (hF : 0≤F) (hC : 0≤C) (hH : 0≤H) (hw : 0<w) (hL : 0≤L)
    (hLs : L≤Real.sqrt w) :
    ENNReal.ofReal (F*w*Real.sqrt w*L^5)*ENNReal.ofReal (C*Real.sqrt H*L^2/w)≤
      ENNReal.ofReal (F*C*Real.sqrt H*w*L^6) := by
  rw [←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hs : Real.sqrt w*L≤w := by nlinarith [Real.sq_sqrt hw.le,Real.sqrt_nonneg w]
  calc
    _ = F*C*Real.sqrt H*(Real.sqrt w*L)*L^6 := by field_simp
    _ ≤ F*C*Real.sqrt H*w*L^6 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
        (mul_nonneg (mul_nonneg hF hC)
          (Real.sqrt_zero.symm.le.trans (Real.sqrt_le_sqrt hH))))
        (pow_nonneg hL 6)
lemma eventually_direction_absorption (C : ℝ) :
    ∀ᶠ P : ℝ in atTop, 1≤P ∧ 1≤Real.log (2+P) ∧
      ∀ w δ : ℝ, P^(3/5:ℝ)≤w → w^(-3/5:ℝ)≤δ →
        1≤w ∧ 16≤w ∧ P≤w^2 ∧ Real.log (2+P)≤Real.sqrt w ∧
          4*C*(Real.log (2+P))^2≤w*δ := by
  have ht (k : ℕ) (ε : ℝ) (hε : 0<ε) (D : ℝ) :
      ∀ᶠ P : ℝ in atTop, D*(Real.log (2+P))^k≤P^ε := by
    have ho := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hε).const_mul_left (D*2^k)
    filter_upwards [ho.bound (by norm_num : (0:ℝ)<1),eventually_ge_atTop (2:ℝ)] with P hp hP
    have hp0 : 0<P := by linarith
    have hlog : 0≤Real.log P := Real.log_nonneg (by linarith)
    have hlog2nonneg : 0≤Real.log (2+P) := Real.log_nonneg (by linarith)
    have hlog2 : Real.log (2+P)≤2*Real.log P := by
      calc
        _≤Real.log (P^2) := Real.log_le_log (by positivity) (by nlinarith)
        _=_ := by rw [Real.log_pow]; norm_num
    have hbo : |D*2^k| * (Real.log P)^k≤P^ε := by
      simpa only [Real.norm_eq_abs,Real.rpow_natCast,abs_mul,abs_of_nonneg (pow_nonneg hlog _),
        one_mul,abs_of_pos (Real.rpow_pos_of_pos hp0 _)] using hp
    calc
      D*(Real.log (2+P))^k≤|D| * (Real.log (2+P))^k := mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _≤|D| * (2*Real.log P)^k := by gcongr
      _=|D*2^k| * (Real.log P)^k := by rw [mul_pow,abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤2^k)]; ring
      _≤_ := hbo
  filter_upwards [ht 1 (3/10) (by norm_num) 1,ht 2 (6/25) (by norm_num) (4*C),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/5)).eventually_ge_atTop 16,
    (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℝ)] with P hroot hcharge h16 hL hP
  refine ⟨hP,hL,?_⟩
  intro w δ hw hδ
  have hp0 := zero_lt_one.trans_le hP
  have hw16 := h16.trans hw
  have hw1 : 1≤w := by linarith
  have hw0 := zero_lt_one.trans_le hw1
  have hsq : P≤w^2 := by
    calc
      P = P^(1:ℝ) := (Real.rpow_one P).symm
      _≤P^(6/5:ℝ) := Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
      _=(P^(3/5:ℝ))^2 := by rw [←Real.rpow_natCast,←Real.rpow_mul hp0.le]; norm_num
      _≤w^2 := pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hw _
  have hs : Real.log (2+P)≤Real.sqrt w := by
    simp only [pow_one,one_mul] at hroot
    apply hroot.trans
    rw [Real.sqrt_eq_rpow]
    calc
      P^(3/10:ℝ) = (P^(3/5:ℝ))^(1/2:ℝ) := by rw [←Real.rpow_mul hp0.le]; norm_num
      _≤w^(1/2:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hw (by norm_num)
  refine ⟨hw1,hw16,hsq,hs,?_⟩
  calc
    4*C*(Real.log (2+P))^2≤P^(6/25:ℝ) := hcharge
    _=(P^(3/5:ℝ))^(2/5:ℝ) := by rw [←Real.rpow_mul hp0.le]; norm_num
    _≤w^(2/5:ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg hp0.le _) hw (by norm_num)
    _=w^(1+(-3/5:ℝ)) := by norm_num
    _=w*w^(-3/5:ℝ) := by rw [Real.rpow_add hw0,Real.rpow_one]
    _≤w*δ := mul_le_mul_of_nonneg_left hδ hw0.le
lemma direction_count_absorb {N : ℕ} {w δ L B C : ℝ}
    (hw : 0<w) (hδ : 0<δ) (hL : 1≤L) (hB : 0≤B)
    (hcost : (N:ℝ)*w*δ/2≤B*w*L^6+(N:ℝ)*C*L^2)
    (habs : 4*C*L^2≤w*δ) (hδ1 : δ≤1) :
    (N:ℝ)+1≤(4*B+1)*L^6/δ := by
  have hn := (Nat.cast_nonneg N : (0:ℝ)≤N)
  have hnc : (N:ℝ)*C*L^2≤(N:ℝ)*w*δ/4 := by nlinarith [mul_le_mul_of_nonneg_left habs hn]
  have hN : (N:ℝ)*δ≤4*B*L^6 := by
    apply (mul_le_mul_iff_right₀ hw).mp
    nlinarith
  apply (le_div_iff₀ hδ).mpr
  have hLp : 1≤L^6 := one_le_pow₀ hL
  rcases hB.eq_or_lt with hB | hB <;> nlinarith
end
end OAI.RVM
namespace OMA.P_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2
open MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations

private lemma am_eq_clm (w : ℝ) (p h : Vec) :
    (w / ‖p‖) • (h - ⟪‖p‖⁻¹ • p, h⟫ • (‖p‖⁻¹ • p)) =
      OAI.RVM.angularMultiplierCLM w p h := by
  rw [OAI.RVM.angularMultiplierCLM_apply, OAI.RVM.angularMultiplier,
    OAI.RVM.transverseProjection, OAI.RVM.velocityProjection, OAI.RVM.dot_eq_inner]

set_option maxHeartbeats 1600000 in
theorem h2_main : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  classical
  refine ⟨?_, ?_⟩
  · intro f₀ f E B T P G hf₀_sm hf₀_cp hf₀_nn hT hP1 _J hf_sm hEB_sm hcp hflow hsur_cap z hz t ht
    have hcG : Continuous (fun y : Phase => G y t) := by
      rcases eq_or_lt_of_le hT with rfl | hTpos
      · have ht0 : t = 0 := le_antisymm ht.2 ht.1
        subst ht0
        simpa only [(fun y => (hflow y).1)] using continuous_id'
      · have hE2 : ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ : Set OAI.RVM.Vec)) :=
          (contDiff_fst.comp_contDiffOn hEB_sm).of_le (by decide)
        have hB2 : ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ : Set OAI.RVM.Vec)) :=
          (contDiff_snd.comp_contDiffOn hEB_sm).of_le (by decide)
        obtain ⟨F⟩ := OAI.RVM.exists_phaseFlowOn hTpos hE2 hB2
        have hFG : ∀ y : OAI.RVM.Phase, EqOn (F.flow y) (G y) (Icc 0 T) := fun y =>
          OAI.RVM.eqOn_of_within_ode
            (OAI.RVM.contDiffOn_lorentzField_slab (hE2.of_le (by decide)) (hB2.of_le (by decide)))
            (F.ode y) (fun r hr => ((hflow y).2 r hr).2) ⟨le_rfl, hT⟩ (F.initial y |>.trans (hflow y).1.symm)
        have heq : (fun y : Phase => G y t) = fun y => F.flow y t := funext fun y => (hFG y ht).symm
        rw [heq]
        exact continuous_iff_continuousAt.mpr fun y => (F.label y t ht).continuousAt
    have hc : Continuous (fun y : Phase => Real.sqrt (1 + ‖(G y t).2‖ ^ 2)) :=
      (OAI.RVM.contDiff_q (k := 1)).continuous.comp hcG.snd
    have hsub : Function.support f₀ ⊆ {y : Phase | Real.sqrt (1 + ‖(G y t).2‖ ^ 2) ≤ P} := by
      intro y hy
      have hfy : f (t, G y t) ≠ 0 := by
        rw [((hflow y).2 t ht).1]
        exact Function.mem_support.mp hy
      have h1024 : 1024 * Real.sqrt (1 + ‖(G y t).2‖ ^ 2) ≤ P := (hsur_cap t ht).2 (G y t) hfy
      have hq0 : 0 ≤ Real.sqrt (1 + ‖(G y t).2‖ ^ 2) := Real.sqrt_nonneg _
      change Real.sqrt (1 + ‖(G y t).2‖ ^ 2) ≤ P
      linarith
    exact closure_minimal hsub (isClosed_le hc continuous_const) hz
  · intro H C₁ M A hC₁ hM hA
    let Cw : ℝ := (C₁ + 1) / 2
    have hCw : 0 ≤ Cw := by dsimp [Cw]; positivity
    let B_tot : ℝ := C₁ + C₁ ^ 2 + 64 * C₁
    have hB_tot : 0 ≤ B_tot := by dsimp [B_tot]; positivity
    refine ⟨4 * B_tot + 1, by positivity, ?_⟩
    filter_upwards [OAI.RVM.eventually_direction_absorption (2 * Cw)] with P hP_abs
    intro T Z Kz hTH _J L hZ_cont hKz_cont hZ_ode hib n c d δ x hcd_J hcd hdc hPx hxP hδ1 hδ2 hband hex
    obtain ⟨hP1, hL1, habs_fn⟩ := hP_abs
    obtain ⟨hx1, hx16, hPx2, hLs, habs⟩ := habs_fn x δ hPx hδ1
    have hx0 : 0 < x := zero_lt_one.trans_le hx1
    have hδ0 : 0 < δ := (Real.rpow_pos_of_pos hx0 (-3 / 5)).trans_le hδ1
    have hIB : OAI.RVM.IncrementBootstrap (fun t => (Z t).2) T M A P L := by
      intro m a' b' ha' hab' hb' hbd
      exact hib m a' b' (Icc_subset_Icc ha' hb') hab' (fun t ht => ⟨(hbd t ht).1, (hbd t ht).2⟩)
    have hV_cont : ContinuousOn (fun t => (Z t).2) (Icc c d) := hZ_cont.snd.mono hcd_J
    have hK_cont : ContinuousOn Kz (Icc c d) := hKz_cont.mono hcd_J
    have hder : ∀ t ∈ Ioo c d, HasDerivAt (fun t => (Z t).2) (Kz t) t := by
      intro t ht
      have htJ : t ∈ Ioo 0 T := ⟨(hcd_J ⟨le_rfl, hcd⟩).1.trans_lt ht.1, ht.2.trans_le (hcd_J ⟨hcd, le_rfl⟩).2⟩
      exact ((hZ_ode t (Ioo_subset_Icc_self htJ)).hasDerivAt (Icc_mem_nhds htJ.1 htJ.2)).snd
    obtain ⟨D⟩ := hIB.weighted_direction_partition n hx16 hcd hcd_J hV_cont hK_cont hder
      (fun t ht => ⟨(hband t ht).1, (hband t ht).2⟩)
      (zero_lt_one.trans_le hM) (zero_lt_one.trans_le hA) (zero_lt_one.trans_le hP1) (zero_lt_one.trans_le hL1) hδ0
    obtain ⟨Kb, hKb, hfam⟩ := hex
    let N₀ : ℕ := D.count - 1
    have hcell : ∀ m < N₀, 0 < D.ramp m ∧ 2 * D.ramp m ≤ D.time (m + 1) - D.time m ∧
        Icc (D.time m) (D.time (m + 1)) ⊆ Icc c d :=
      fun m hm => ⟨D.ramp_pos m hm, D.ramp_separation m hm, D.cell_subset (by omega)⟩
    obtain ⟨hint_diff, hsum_diff⟩ := hfam N₀ D.time (fun m => D.time (m + 1)) D.ramp hcell D.interiors_disjoint
    have hband_norm : ∀ t ∈ Icc c d, x / 16 ≤ ‖(Z t).2‖ :=
      fun t ht => OAI.RVM.norm_momentum_of_high_band hx16 (hband t ht).1
    have hint_Kz : ∀ m < N₀, IntegrableOn (fun t => OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
        OAI.RVM.angularMultiplierCLM x (Z t).2 (Kz t)) (Ioo 0 T) := by
      intro m hm
      let W := fun t => OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
        OAI.RVM.extendedAngularCLM x hx0 (Z (OAI.RVM.prefixClamp T t)).2
      have hZc : Continuous (fun t => (Z (OAI.RVM.prefixClamp T t)).2) :=
        (hZ_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (OAI.RVM.prefixClamp_mem hTH.1)).snd
      have hKc : Continuous (fun t => Kz (OAI.RVM.prefixClamp T t)) :=
        hKz_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (OAI.RVM.prefixClamp_mem hTH.1)
      have hWc : Continuous W := (OAI.RVM.directionWeight_lipschitz _ _ _).continuous.smul
        ((OAI.RVM.extendedAngularCLM_contDiff x hx0).continuous.comp hZc)
      have hi : IntegrableOn (fun t => W t (Kz (OAI.RVM.prefixClamp T t))) (Ioo 0 T) :=
        ((hWc.clm_apply hKc).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
      refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have htJ := Ioo_subset_Icc_self ht
      by_cases hsupp : t ∈ tsupport (OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m))
      · have htc := (hcell m hm).2.2 (OAI.RVM.directionWeight_tsupport (hcell m hm).1 (hcell m hm).2.1 hsupp)
        have hnorm : x / 32 < ‖(Z t).2‖ := by have := hband_norm t htc; linarith
        simp only [W, ContinuousLinearMap.smul_apply, OAI.RVM.prefixClamp_eq htJ,
          OAI.RVM.extendedAngularCLM_eq x hx0 hnorm.le]
      · simp only [W, ContinuousLinearMap.smul_apply, image_eq_zero_of_notMem_tsupport hsupp, zero_smul]
    have hsum_Kb : (∑ m ∈ Finset.range N₀, ENNReal.ofReal ‖∫ t in Ioo 0 T,
        OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
          OAI.RVM.angularMultiplierCLM x (Z t).2 (Kb t)‖) ≤ ENNReal.ofReal (64 * C₁ * (d - c)) := by
      have hbnd : ∀ m ∈ Finset.range N₀,
          ‖∫ t in Ioo 0 T, OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
            OAI.RVM.angularMultiplierCLM x (Z t).2 (Kb t)‖ ≤
          64 * C₁ * ∫ t in Ioo 0 T, |OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t| := by
        intro m hm
        have hm' := Finset.mem_range.mp hm
        rw [← integral_const_mul]
        refine norm_integral_le_of_norm_le
          (((OAI.RVM.directionWeight_integrable (hcell m hm').1 (hcell m hm').2.1).norm.const_mul _).integrableOn) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        by_cases hψ : OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t = 0
        · simp [hψ]
        · have htc := Ioo_subset_Icc_self (OAI.RVM.directionWeight_ne_zero_interior (hcell m hm').1 (hcell m hm').2.1 hψ)
          have hG := OAI.RVM.angularMultiplierCLM_norm_le hx0
            (show x / 64 ≤ ‖(Z t).2‖ by have := hband_norm t ((hcell m hm').2.2 htc); linarith)
          rw [norm_smul, Real.norm_eq_abs]
          calc |OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t| *
                ‖OAI.RVM.angularMultiplierCLM x (Z t).2 (Kb t)‖
            _ ≤ |OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t| * (64 * C₁) :=
                mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul hG (hKb t ht) (norm_nonneg _) (by norm_num))) (abs_nonneg _)
            _ = _ := by ring
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc (∑ m ∈ Finset.range N₀, ‖∫ t in Ioo 0 T, OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
              OAI.RVM.angularMultiplierCLM x (Z t).2 (Kb t)‖)
        _ ≤ ∑ m ∈ Finset.range N₀, 64 * C₁ * ∫ t in Ioo 0 T, |OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t| :=
            Finset.sum_le_sum hbnd
        _ = 64 * C₁ * ∑ m ∈ Finset.range N₀, ∫ t in Ioo 0 T, |OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t| :=
            (Finset.mul_sum ..).symm
        _ ≤ 64 * C₁ * (d - c) := mul_le_mul_of_nonneg_left
            (OAI.RVM.directionWeight_family_mass (Finset.range N₀) D.time (fun m => D.time (m + 1)) D.ramp
              (fun m hm => (hcell m (Finset.mem_range.mp hm)).1)
              (fun m hm => (hcell m (Finset.mem_range.mp hm)).2.1)
              D.interiors_disjoint hcd
              (fun m hm => (hcell m (Finset.mem_range.mp hm)).2.2)) (by positivity)
    have hlo : ENNReal.ofReal ((N₀ : ℝ) * x * δ / 2) ≤
        ∑ m ∈ Finset.range N₀, ENNReal.ofReal ‖∫ t in Ioo 0 T,
          OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
            OAI.RVM.angularMultiplierCLM x (Z t).2 (Kz t)‖ := by
      have h1 := ENNReal.ofReal_le_ofReal D.complete_force_lower
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)] at h1
      refine h1.trans_eq (Finset.sum_congr rfl fun m hm => ?_)
      have hm' := Finset.mem_range.mp hm
      rw [OAI.RVM.directionWeight_interval_eq_global (hcell m hm').1 (hcell m hm').2.1
        ((hcell m hm').2.2.trans hcd_J)]
      simp only [OAI.RVM.angularMultiplierCLM_apply]; rfl
    have htri : (∑ m ∈ Finset.range N₀, ENNReal.ofReal ‖∫ t in Ioo 0 T,
          OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
            OAI.RVM.angularMultiplierCLM x (Z t).2 (Kz t)‖) ≤
        (∑ m ∈ Finset.range N₀, ENNReal.ofReal ‖∫ t in Ioo 0 T,
          OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
            OAI.RVM.angularMultiplierCLM x (Z t).2 (Kz t - Kb t)‖) +
        (∑ m ∈ Finset.range N₀, ENNReal.ofReal ‖∫ t in Ioo 0 T,
          OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
            OAI.RVM.angularMultiplierCLM x (Z t).2 (Kb t)‖) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      have hi1 := hint_Kz m hm'
      have hi2 : IntegrableOn (fun t => OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
          OAI.RVM.angularMultiplierCLM x (Z t).2 (Kz t - Kb t)) (Ioo 0 T) := by
        simpa only [OAI.RVM.directionWeight, OAI.RVM.clippedRamp, am_eq_clm] using hint_diff m hm'
      have hi3 : IntegrableOn (fun t => OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
          OAI.RVM.angularMultiplierCLM x (Z t).2 (Kb t)) (Ioo 0 T) := by
        refine (hi1.sub hi2).congr (ae_of_all _ fun t => ?_)
        simp only [Pi.sub_apply, map_sub, smul_sub, sub_sub_cancel]
      simp only [map_sub, smul_sub]
      rw [integral_sub hi1 hi3, ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_le_norm_sub_add _ _)
    have hsum_diff' : (∑ m ∈ Finset.range N₀, ENNReal.ofReal ‖∫ t in Ioo 0 T,
          OAI.RVM.directionWeight (D.time m) (D.time (m + 1)) (D.ramp m) t •
            OAI.RVM.angularMultiplierCLM x (Z t).2 (Kz t - Kb t)‖) ≤
        ENNReal.ofReal (C₁ * x * L ^ 5) + (N₀ : ℝ≥0∞) * ENNReal.ofReal (C₁ * L ^ 2) +
          ENNReal.ofReal (C₁ * x * Real.sqrt x * L) * ENNReal.ofReal (C₁ * L ^ 2 / x) := by
      simpa only [OAI.RVM.directionWeight, OAI.RVM.clippedRamp, am_eq_clm] using hsum_diff
    have hdc_le1 : d - c ≤ 1 := by
      refine hdc.trans ?_
      rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg hx0.le (zero_le_one.trans hP1))]
      exact (div_le_one (zero_lt_one.trans_le hP1)).mpr hxP
    have hcost_enn : ENNReal.ofReal ((N₀ : ℝ) * x * δ / 2) ≤
        ENNReal.ofReal (B_tot * x * L ^ 6 + (N₀ : ℝ) * (2 * Cw) * L ^ 2) := by
      refine hlo.trans ((htri.trans (add_le_add hsum_diff' hsum_Kb)).trans ?_)
      have h_rc : ENNReal.ofReal (C₁ * x * Real.sqrt x * L) * ENNReal.ofReal (C₁ * L ^ 2 / x) ≤
          ENNReal.ofReal (C₁ ^ 2 * x * L ^ 6) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have hsx : Real.sqrt x * L ≤ x := by nlinarith [Real.sq_sqrt hx0.le, Real.sqrt_nonneg x]
        have hL4 : L ^ 2 ≤ L ^ 6 := pow_le_pow_right₀ hL1 (by omega)
        calc (C₁ * x * Real.sqrt x * L) * (C₁ * L ^ 2 / x)
          _ = C₁ ^ 2 * (Real.sqrt x * L) * L ^ 2 := by field_simp [hx0.ne']
          _ ≤ C₁ ^ 2 * x * L ^ 6 := mul_le_mul (mul_le_mul_of_nonneg_left hsx (sq_nonneg C₁)) hL4
              (by positivity) (by positivity)
      have h_u1 : C₁ * x * L ^ 5 ≤ C₁ * x * L ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) (by positivity)
      have h_kb : 64 * C₁ * (d - c) ≤ 64 * C₁ * x * L ^ 6 := by
        have h1 : 1 ≤ x * L ^ 6 := one_le_mul_of_one_le_of_one_le hx1 (one_le_pow₀ hL1)
        calc 64 * C₁ * (d - c) ≤ 64 * C₁ * 1 := mul_le_mul_of_nonneg_left hdc_le1 (by positivity)
          _ ≤ 64 * C₁ * (x * L ^ 6) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      have h_cw : C₁ * L ^ 2 ≤ 2 * Cw * L ^ 2 := by dsimp [Cw]; nlinarith [sq_nonneg L]
      refine (add_le_add (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h_u1)
        (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal h_cw))) h_rc) (ENNReal.ofReal_le_ofReal h_kb)).trans_eq ?_
      rw [← ENNReal.ofReal_natCast N₀, ← ENNReal.ofReal_mul (Nat.cast_nonneg N₀),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; dsimp [B_tot]; ring
    have hcost_real : (N₀ : ℝ) * x * δ / 2 ≤ B_tot * x * L ^ 6 + (N₀ : ℝ) * (2 * Cw) * L ^ 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcost_enn
    have hn_abs := OAI.RVM.direction_count_absorb hx0 hδ0 hL1 hB_tot hcost_real habs hδ2
    have hD_le : (D.count : ℝ) ≤ (4 * B_tot + 1) * L ^ 6 / δ := by
      refine le_trans ?_ hn_abs
      exact_mod_cast (show D.count ≤ N₀ + 1 by dsimp [N₀]; omega)
    exact ⟨D.count, D.time, hD_le, D.initial, D.terminal, D.strict, fun m hm u hu => D.direction_control m hm u hu⟩
end OMA.P_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := OMA.P_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2.h2_main
