import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
lemma ite_eq_left {α:Sort*} {P:Prop} [Decidable P] (h:P) {a b:α}:(if P then a else b)=a:=if_pos h
lemma ite_eq_right {α:Sort*} {P:Prop} [Decidable P] (h:¬P) {a b:α}:(if P then a else b)=b:=if_neg h
lemma dite_eq_left {α:Sort*} {P:Prop} [Decidable P] (h:P) {a:P → α} {b:¬P → α}:(if hp:P then a hp else b hp)=a h:=dif_pos h
lemma dite_eq_right {α:Sort*} {P:Prop} [Decidable P] (h:¬P) {a:P → α} {b:¬P → α}:(if hp:P then a hp else b hp)=b h:=dif_neg h
end OAI.RVM
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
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
def curl (F:Vec → Vec) (x:Vec):Vec:=WithLp.toLp 2
 ![spatialPartial (fun y=>F y 2) x 1 - spatialPartial (fun y=>F y 1) x 2,
  spatialPartial (fun y=>F y 0) x 2 - spatialPartial (fun y=>F y 2) x 0,
  spatialPartial (fun y=>F y 1) x 0 - spatialPartial (fun y=>F y 0) x 1]
def current (g:Phase → ℝ) (x:Vec):Vec :=
 ∫ v:Vec,g (x,v) • velocity v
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
lemma poynting_norm_le_energy (E B:Vec):‖cross E B‖ ≤ (‖E‖^2+‖B‖^2)/2:=by
 have h:=norm_cross_le E B
 nlinarith [sq_nonneg (‖E‖-‖B‖)]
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
lemma divergence_cross {F G:Vec → Vec} {x:Vec} (hF:DifferentiableAt ℝ F x) (hG:DifferentiableAt ℝ G x):divergence (fun y=>cross (F y) (G y)) x=dot (G x) (curl F x) - dot (F x) (curl G x):=by
 have hf (i:Fin 3):DifferentiableAt ℝ (fun y=>F y i) x :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp x hF
 have hg (i:Fin 3):DifferentiableAt ℝ (fun y=>G y i) x :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp x hG
 simp only [divergence,Fin.sum_univ_succ]
 change spatialPartial (fun y=>F y 1*G y 2 - F y 2*G y 1) x 0 +
  (spatialPartial (fun y=>F y 2*G y 0 - F y 0*G y 2) x 1 +
  (spatialPartial (fun y=>F y 0*G y 1 - F y 1*G y 0) x 2+0))=_
 have hm (i j k:Fin 3) :
   spatialPartial ((fun y=>F y i)*(fun y=>G y j)) x k =
    F x i*spatialPartial (fun y=>G y j) x k +
    G x j*spatialPartial (fun y=>F y i) x k :=
  spatialPartial_mul (hf i) (hg j) k
 have hs (i j k l r:Fin 3):=spatialPartial_sub ((hf i).mul (hg j)) ((hf k).mul (hg l)) r
 simp only [Pi.mul_apply] at hs
 simp only [hs,hm]
 simp [dot,curl,Fin.sum_univ_succ]
 ring
lemma hasDerivAt_field_energy {E B:ℝ → Vec} {e b:Vec} {t:ℝ} (he:HasDerivAt E e t) (hb:HasDerivAt B b t):HasDerivAt (fun s=>(‖E s‖^2+‖B s‖^2)/2) (dot (E t) e+dot (B t) b) t:=by
 have h:=(he.norm_sq.add hb.norm_sq).div_const 2
 have h2:(2*inner ℝ (E t) e+2*inner ℝ (B t) b)/2=dot (E t) e+dot (B t) b:=by
  rw [← dot_eq_inner,← dot_eq_inner]; ring
 rwa [h2] at h
lemma maxwell_energy_balance {E B:Field} {j:Vec} {t:ℝ} {x:Vec} (hE:DifferentiableAt ℝ E (t,x)) (hB:DifferentiableAt ℝ B (t,x)) (he:deriv (fun s=>E (s,x)) t - curl (fun y=>B (t,y)) x=-j) (hb:deriv (fun s=>B (s,x)) t+curl (fun y=>E (t,y)) x=0):deriv (fun s=>(‖E (s,x)‖^2+‖B (s,x)‖^2)/2) t+divergence (fun y=>cross (E (t,y)) (B (t,y))) x=-dot (E (t,x)) j:=by
 have heT:DifferentiableAt ℝ (fun s=>E (s,x)) t :=
  hE.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
 have hbT:DifferentiableAt ℝ (fun s=>B (s,x)) t :=
  hB.comp t (differentiableAt_id.prodMk (differentiableAt_const x))
 have heX:DifferentiableAt ℝ (fun y=>E (t,y)) x :=
  hE.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
 have hbX:DifferentiableAt ℝ (fun y=>B (t,y)) x :=
  hB.comp x ((differentiableAt_const t).prodMk differentiableAt_id)
 rw [(hasDerivAt_field_energy heT.hasDerivAt hbT.hasDerivAt).deriv,
  divergence_cross heX hbX]
 have he':deriv (fun s=>E (s,x)) t=curl (fun y=>B (t,y)) x-j:=by
  apply sub_eq_iff_eq_add.mp at he
  simpa only [sub_eq_add_neg,add_comm] using he
 have hb':deriv (fun s=>B (s,x)) t=-curl (fun y=>E (t,y)) x :=
  eq_neg_of_add_eq_zero_left hb
 rw [he',hb']
 simp only [dot,PiLp.sub_apply,PiLp.neg_apply,mul_sub,mul_neg,
  Finset.sum_sub_distrib,Finset.sum_neg_distrib]
 ring
lemma integral_mul_spatialPartial {F g:Vec → ℝ} (hF:ContDiff ℝ 1 F) (hg:ContDiff ℝ 1 g) (hc:HasCompactSupport g) (i:Fin 3):(∫ v,F v*spatialPartial g v i)=-(∫ v,spatialPartial F v i*g v):=by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact (((hF.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact (hF.continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  · exact (hF.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  · exact fun x _=>hF.differentiable (by simp) x
  · exact fun x _=>hg.differentiable (by simp) x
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
lemma spatialPartial_q (v:Vec) (i:Fin 3):spatialPartial q v i=velocity v i:=by
 simp [spatialPartial,fderiv_q_apply,dot,basis]
lemma contDiff_lorentz (E B:Vec) {k:ℕ∞ω}:ContDiff ℝ k (fun v=>E+cross (velocity v) B):=by
 exact contDiff_const.add (contDiff_cross.comp (contDiff_velocity.prodMk contDiff_const))
lemma divergence_lorentz (v E B:Vec):divergence (fun w=>E+cross (velocity w) B) v=0:=by
 have hh (i:Fin 3):spatialPartial (fun w=>(E+cross (velocity w) B) i) v i =
   spatialPartial (fun w=>cross (velocity w) B i) v i:=by
  simp only [PiLp.add_apply,spatialPartial]
  rw [fderiv_const_add]
 simpa only [divergence,hh] using divergence_magnetic_force v B
lemma divergence_energy_lorentz (v E B:Vec):divergence (fun w=>q w • (E+cross (velocity w) B)) v=dot (velocity v) E:=by
 let F:Vec → Vec:=fun w=>E+cross (velocity w) B
 have hd (i:Fin 3):DifferentiableAt ℝ (fun w=>F w i) v :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp v
   ((contDiff_lorentz E B).differentiable (by simp:(1:ℕ∞ω) ≠ 0) v)
 have hh (i:Fin 3):spatialPartial (fun w=>(q w • F w) i) v i =
   q v*spatialPartial (fun w=>F w i) v i+ F v i*velocity v i:=by
  simp only [PiLp.smul_apply,smul_eq_mul]
  rw [spatialPartial_mul (contDiff_q.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v)
   (hd i),spatialPartial_q]
 change (∑ i:Fin 3,spatialPartial (fun w=>(q w • F w) i) v i)=_
 simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum]
 rw [show (∑ i:Fin 3,spatialPartial (fun w=>F w i) v i)=0 from
  divergence_lorentz v E B,mul_zero,zero_add]
 change dot (F v) (velocity v)=_
 rw [dot_comm,show F v=E+cross (velocity v) B from rfl,
  dot_add_right,dot_cross_self_left,add_zero]
lemma integral_momentum_work {g:Vec → ℝ} (hg:ContDiff ℝ 1 g) (hc:HasCompactSupport g) (E B:Vec):(∫ v,q v*∑ i:Fin 3,(E+cross (velocity v) B) i*spatialPartial g v i)=-dot E (∫ v,g v • velocity v):=by
  let F:Vec → Vec:=fun v=>q v • (E+cross (velocity v) B)
  have hF:ContDiff ℝ 1 F:=contDiff_q.smul (contDiff_lorentz E B)
  have hfi (i:Fin 3):ContDiff ℝ 1 (fun v=>F v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
  have hi (i:Fin 3):Integrable (fun v=>F v i*spatialPartial g v i) :=
    ((hfi i).continuous.mul
      ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ (basis i)).mul_left
  have hi' (i:Fin 3):Integrable (fun v=>spatialPartial (fun w=>F w i) v i*g v) :=
    ((((hfi i).continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hv:Integrable (fun v=>g v • velocity v) :=
    (hg.continuous.smul (contDiff_velocity (k:=1)).continuous).integrable_of_hasCompactSupport hc.smul_right
  calc
    _ = ∫ v,∑ i:Fin 3,F v i*spatialPartial g v i:=by
      congr 1; funext v; simp only [F,PiLp.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]
    _ = ∑ i:Fin 3,∫ v,F v i*spatialPartial g v i:=integral_finsetSum _ (fun i _=>hi i)
    _ = ∑ i:Fin 3,-(∫ v,spatialPartial (fun w=>F w i) v i*g v):=by
      congr 1; funext i; exact integral_mul_spatialPartial (hfi i) hg hc i
    _ = -(∫ v,divergence F v*g v):=by
      rw [Finset.sum_neg_distrib,← integral_finsetSum _ (fun i _=>hi' i)]
      congr 2; funext v; simp only [divergence,Finset.sum_mul]
    _ = -(∫ v,dot E (g v • velocity v)):=by
      congr 1; apply integral_congr_ae; filter_upwards [] with v
      rw [show divergence F v=dot (velocity v) E from divergence_energy_lorentz v E B,
        dot_smul_right,dot_comm]; ring
    _ = _:=by simp only [dot_eq_inner]; rw [integral_inner hv E]
lemma hasFDerivAt_integral_uniform_support {H W:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {U:Set H} {K:Set Vec} {F:H × Vec → W} {p:H} (hU:IsOpen U) (hK:IsCompact K) (hp:p ∈ U) (hF:ContDiffOn ℝ 1 F (U ×ˢ univ)) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0):HasFDerivAt (fun x=>∫ v:Vec,F (x,v)) ((∫ v:Vec,fderiv ℝ F (p,v)).comp (ContinuousLinearMap.inl ℝ H Vec)) p:=by
 have h:=hasFDerivAt_convolution_right_with_param
  (μ:=(volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
  (g:=fun x v=>F (x,v)) hU hK (fun x v hx hv=>hzero x hx v hv)
  (locallyIntegrable_const (1:ℝ)) hF (p,0) hp
 have hi:HasFDerivAt (fun x:H=>(x,(0:Vec)))
   (ContinuousLinearMap.inl ℝ H Vec) p:=by
  convert (hasFDerivAt_id p).prodMk (hasFDerivAt_const (0:Vec) p) using 1 <;> rfl
 have hc:=h.comp p hi
 have hls:(ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W) 1 =
   ContinuousLinearMap.id ℝ W:=by ext w; simp
 change HasFDerivAt (fun x=>convolution (fun _=>(1:ℝ)) (fun v=>F (x,v))
  (ContinuousLinearMap.lsmul ℝ ℝ) volume 0)
  ((convolution (fun _=>(1:ℝ)) (fun v=>fderiv ℝ F (p,v))
   (ContinuousLinearMap.precompR (H × Vec) (ContinuousLinearMap.lsmul ℝ ℝ)) volume 0).comp
   (ContinuousLinearMap.inl ℝ H Vec)) p at hc
 simp only [convolution_def,zero_sub,ContinuousLinearMap.id_apply,
  ContinuousLinearMap.precompR_apply,ContinuousLinearMap.compL_apply,hls,
  ContinuousLinearMap.id_comp] at hc
 have hn (x:H):(∫ v:Vec,F (x,-v))=∫ v:Vec,F (x,v) :=
  integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
 have hn':(∫ v:Vec,fderiv ℝ F (p,-v))=∫ v:Vec,fderiv ℝ F (p,v) :=
  integral_neg_eq_self (fun v:Vec=>fderiv ℝ F (p,v)) volume
 simpa only [hn,hn'] using hc
lemma compactSupport_of_zero_off {W:Type*} [Zero W] {K:Set Vec} {g:Vec → W} (hK:IsCompact K) (hz:∀ v ∉ K,g v=0):HasCompactSupport g:=by
 apply hK.of_isClosed_subset (isClosed_tsupport _)
 apply closure_minimal _ hK.isClosed
 intro v hv
 by_contra hn
 exact hv (hz v hn)
lemma compactSupport_param_fderiv {H W:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] {U:Set H} {K:Set Vec} {F:H × Vec → W} {p:H} (hU:IsOpen U) (hK:IsCompact K) (hp:p ∈ U) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0):HasCompactSupport (fun v:Vec=>fderiv ℝ F (p,v)):=by
 apply compactSupport_of_zero_off hK
 intro v hv
 have hn:U ×ˢ Kᶜ ∈ 𝓝 (p,v) :=
  (hU.prod hK.isClosed.isOpen_compl).mem_nhds ⟨hp,hv⟩
 have hz:F =ᶠ[𝓝 (p,v)] (fun _=>0):=by
  filter_upwards [hn] with y hy
  exact hzero y.1 hy.1 y.2 hy.2
 simpa only [fderiv_const_apply] using hz.fderiv_eq (𝕜:=ℝ)
lemma integrable_param_fderiv {H W:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] {U:Set H} {K:Set Vec} {F:H × Vec → W} {p:H} (hU:IsOpen U) (hK:IsCompact K) (hp:p ∈ U) (hF:ContDiffOn ℝ 1 F (U ×ˢ univ)) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0):Integrable (fun v:Vec=>fderiv ℝ F (p,v)):=by
 have hc:Continuous (fun v:Vec=>fderiv ℝ F (p,v)) :=
  (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
   (continuous_const.prodMk continuous_id) (fun _=>⟨hp,mem_univ _⟩)
 exact hc.integrable_of_hasCompactSupport (compactSupport_param_fderiv hU hK hp hzero)
lemma fderiv_integral_uniform_support_apply {H W:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {U:Set H} {K:Set Vec} {F:H × Vec → W} {p:H} (hU:IsOpen U) (hK:IsCompact K) (hp:p ∈ U) (hF:ContDiffOn ℝ 1 F (U ×ˢ univ)) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0) (b:H):fderiv ℝ (fun x=>∫ v:Vec,F (x,v)) p b=∫ v:Vec,fderiv ℝ F (p,v) (b,0):=by
 rw [(hasFDerivAt_integral_uniform_support hU hK hp hF hzero).fderiv]
 simpa only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.inl_apply] using
  (ContinuousLinearMap.integral_apply (integrable_param_fderiv hU hK hp hF hzero) (b,0))
lemma fderiv_weighted_param {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {F:H × Vec → ℝ} {w:Vec → ℝ} {p:H} {v:Vec} (hF:DifferentiableAt ℝ F (p,v)) (hw:DifferentiableAt ℝ w v) (b:H):fderiv ℝ (fun z:H × Vec=>w z.2*F z) (p,v) (b,0)=w v*fderiv ℝ F (p,v) (b,0):=by
 have hdw:=hw.hasFDerivAt.comp (p,v) (hasFDerivAt_snd (𝕜:=ℝ) (p:=(p,v)))
 have he:=congrArg (fun L:(H × Vec) →L[ℝ] ℝ=>L (b,0)) (hdw.mul hF.hasFDerivAt).fderiv
 change fderiv ℝ (fun z:H × Vec=>w z.2*F z) (p,v) (b,0) =
  w v*fderiv ℝ F (p,v) (b,0)+F (p,v)*fderiv ℝ w v 0 at he
 simpa only [map_zero,mul_zero,add_zero] using he
lemma fderiv_weighted_integral_uniform_support_apply {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {U:Set H} {K:Set Vec} {F:H × Vec → ℝ} {p:H} {w:Vec → ℝ} (hU:IsOpen U) (hK:IsCompact K) (hp:p ∈ U) (hF:ContDiffOn ℝ 1 F (U ×ˢ univ)) (hw:ContDiff ℝ 1 w) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0) (b:H):fderiv ℝ (fun x=>∫ v:Vec,w v*F (x,v)) p b=∫ v:Vec,w v*fderiv ℝ F (p,v) (b,0):=by
 have hG:ContDiffOn ℝ 1 (fun z:H × Vec=>w z.2*F z) (U ×ˢ univ) :=
  (hw.comp contDiff_snd).contDiffOn.mul hF
 rw [fderiv_integral_uniform_support_apply hU hK hp hG
  (fun x hx v hv=>by simp only [hzero x hx v hv,mul_zero])]
 apply integral_congr_ae
 filter_upwards [] with v
 exact fderiv_weighted_param
  (((hF (p,v) ⟨hp,mem_univ _⟩).contDiffAt
   ((hU.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by simp))
  (hw.differentiable (by simp) v) b
lemma clm_spacetime_velocity_split (L:((ℝ × Vec) × Vec) →L[ℝ] ℝ) (u K:Vec):L ((1,u),K)=L ((1,0),0)+∑ i:Fin 3,u i*L ((0,basis i),0)+∑ i:Fin 3,K i*L ((0,0),basis i):=by
 let A:Vec →L[ℝ] ((ℝ × Vec) × Vec) :=
  ((0:Vec →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ Vec)).prod 0
 let B:Vec →L[ℝ] ((ℝ × Vec) × Vec) :=
  (0:Vec →L[ℝ] (ℝ × Vec)).prod (ContinuousLinearMap.id ℝ Vec)
 have hu:=clm_sum_basis (L.comp A) u
 have hK:=clm_sum_basis (L.comp B) K
 change L ((0,u),0)=∑ i:Fin 3,u i*L ((0,basis i),0) at hu
 change L ((0,0),K)=∑ i:Fin 3,K i*L ((0,0),basis i) at hK
 rw [← hu,← hK,← map_add,← map_add]
 congr 1
 ext <;> simp
lemma fderiv_velocity_slice {F:(ℝ × Vec) × Vec → ℝ} {p:ℝ × Vec} {v:Vec} (hF:DifferentiableAt ℝ F (p,v)) (b:Vec):fderiv ℝ (fun w=>F (p,w)) v b=fderiv ℝ F (p,v) ((0,0),b):=by
 have he:=hF.hasFDerivAt.comp v
  ((hasFDerivAt_const p v).prodMk (hasFDerivAt_id v))
 exact congrArg (fun L:Vec →L[ℝ] ℝ=>L b) he.fderiv
lemma integrable_param_fderiv_apply_weight {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {U:Set H} {K:Set Vec} {F:H × Vec → ℝ} {p:H} {w:Vec → ℝ} (hU:IsOpen U) (hK:IsCompact K) (hp:p ∈ U) (hF:ContDiffOn ℝ 1 F (U ×ˢ univ)) (hw:Continuous w) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0) (b:H × Vec):Integrable (fun v=>w v*fderiv ℝ F (p,v) b):=by
 have hc:Continuous (fun v:Vec=>fderiv ℝ F (p,v)) :=
  (hF.continuousOn_fderiv_of_isOpen (hU.prod isOpen_univ) le_rfl).comp_continuous
   (continuous_const.prodMk continuous_id) (fun _=>⟨hp,mem_univ _⟩)
 apply (hw.mul (hc.clm_apply continuous_const)).integrable_of_hasCompactSupport
 apply (compactSupport_param_fderiv hU hK hp hzero).comp_left
  (g:=fun L:(H × Vec) →L[ℝ] ℝ=>L b) (by simp) |>.mul_left
lemma q_mul_velocity (v:Vec) (i:Fin 3):q v*velocity v i=v i:=by
 simp only [velocity,PiLp.smul_apply,smul_eq_mul]
 rw [← mul_assoc,mul_inv_cancel₀ (ne_of_gt (q_pos v)),one_mul]
lemma particle_energy_balance_param {U:Set (ℝ × Vec)} {K:Set Vec} {F:(ℝ × Vec) × Vec → ℝ} {p:ℝ × Vec} (E B:Vec) (hU:IsOpen U) (hK:IsCompact K) (hp:p ∈ U) (hF:ContDiffOn ℝ 1 F (U ×ˢ univ)) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0) (hV:∀ v,fderiv ℝ F (p,v) ((1,velocity v),E+cross (velocity v) B)=0):fderiv ℝ (fun y=>∫ v:Vec,q v*F (y,v)) p (1,0)+∑ i:Fin 3,fderiv ℝ (fun y=>∫ v:Vec,v i*F (y,v)) p (0,basis i)=dot E (∫ v:Vec,F (p,v) • velocity v):=by
  have hdiff (v:Vec):DifferentiableAt ℝ F (p,v) :=
    (hF.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩)).differentiableAt (by simp)
  have hs:ContDiff ℝ 1 (fun v:Vec=>F (p,v)):=by
    apply contDiffOn_univ.mp
    exact hF.comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
      (fun v _=>⟨hp,mem_univ v⟩)
  have hc:HasCompactSupport (fun v:Vec=>F (p,v)) :=
    compactSupport_of_zero_off hK (hzero p hp)
  have hv (v:Vec) :
      q v*fderiv ℝ F (p,v) ((1,0),0) +
        ∑ i:Fin 3,v i*fderiv ℝ F (p,v) ((0,basis i),0) =
      -(q v*∑ i:Fin 3,(E+cross (velocity v) B) i *
        spatialPartial (fun w=>F (p,w)) v i):=by
    have he:=congrArg (fun r:ℝ=>q v*r) (hV v)
    rw [clm_spacetime_velocity_split] at he
    simp only [mul_add,Finset.mul_sum,← mul_assoc,q_mul_velocity,mul_zero] at he
    simpa only [spatialPartial,fderiv_velocity_slice (hdiff v),Finset.mul_sum,← mul_assoc] using
      (eq_neg_of_add_eq_zero_left he)
  have hproj (i:Fin 3):ContDiff ℝ 1 (fun v:Vec=>v i) :=
    (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff
  have hint:=integrable_param_fderiv_apply_weight hU hK hp hF
    (contDiff_q (k:=1)).continuous hzero (((1:ℝ),(0:Vec)),(0:Vec))
  have hint' (i:Fin 3):=integrable_param_fderiv_apply_weight hU hK hp hF
    (hproj i).continuous hzero (((0:ℝ),basis i),(0:Vec))
  rw [fderiv_weighted_integral_uniform_support_apply hU hK hp hF contDiff_q hzero]
  simp_rw [fderiv_weighted_integral_uniform_support_apply hU hK hp hF (hproj _) hzero]
  rw [← integral_finsetSum _ (fun i _=>hint' i),← integral_add hint
    (integrable_finsetSum _ (fun i _=>hint' i))]
  calc
    _ = ∫ v:Vec,-(q v*∑ i:Fin 3,(E+cross (velocity v) B) i *
        spatialPartial (fun w=>F (p,w)) v i):=by
      apply integral_congr_ae
      filter_upwards [] with v
      exact hv v
    _ = _:=by rw [integral_neg,integral_momentum_work hs hc]; ring
def particleBySpacetime (f:Particle):(ℝ × Vec) × Vec → ℝ :=
 fun z=>f (z.1.1,z.1.2,z.2)
lemma contDiff_reassociate {k:ℕ∞ω}:ContDiff ℝ k (fun z:(ℝ × Vec) × Vec=>(z.1.1,z.1.2,z.2)) :=
 contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
lemma fderiv_particleBySpacetime {f:Particle} {t:ℝ} {x v u K:Vec} (hf:DifferentiableAt ℝ f (t,x,v)):fderiv ℝ (particleBySpacetime f) ((t,x),v) ((1,u),K)=fderiv ℝ f (t,x,v) (1,u,K):=by
 let A:((ℝ × Vec) × Vec) →L[ℝ] (ℝ × Phase) :=
  ((ContinuousLinearMap.fst ℝ ℝ Vec).comp
   (ContinuousLinearMap.fst ℝ (ℝ × Vec) Vec)).prod
   (((ContinuousLinearMap.snd ℝ ℝ Vec).comp
    (ContinuousLinearMap.fst ℝ (ℝ × Vec) Vec)).prod
     (ContinuousLinearMap.snd ℝ (ℝ × Vec) Vec))
 have hA:HasFDerivAt (fun z:(ℝ × Vec) × Vec=>(z.1.1,z.1.2,z.2)) A
   ((t,x),v) :=
  hasFDerivAt_fst.fst.prodMk (hasFDerivAt_fst.snd.prodMk hasFDerivAt_snd)
 have he:=congrArg (fun L:((ℝ × Vec) × Vec) →L[ℝ] ℝ=>L ((1,u),K))
  (hf.hasFDerivAt.comp ((t,x),v) hA).fderiv
 exact he
lemma contDiffOn_integral_uniform_support {H W:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {n:ℕ∞} {U:Set H} {K:Set Vec} {F:H × Vec → W} (hU:IsOpen U) (hK:IsCompact K) (hF:ContDiffOn ℝ n F (U ×ˢ univ)) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0):ContDiffOn ℝ n (fun x=>∫ v:Vec,F (x,v)) U:=by
 have h:=contDiffOn_convolution_right_with_param_comp
  (μ:=(volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
  (v:=fun _:H=>(0:Vec)) contDiffOn_const (g:=fun x v=>F (x,v))
  hU hK (fun x v hx hv=>hzero x hx v hv) (locallyIntegrable_const (1:ℝ)) hF
 have hn (x:H):convolution (fun _:Vec=>(1:ℝ)) (fun v=>F (x,v))
   (ContinuousLinearMap.lsmul ℝ ℝ) volume 0=∫ v:Vec,F (x,v):=by
  simp only [convolution_def,zero_sub,ContinuousLinearMap.lsmul_apply,one_smul]
  exact integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
 simpa only [hn] using h
lemma integral_vec_apply {g:Vec → Vec} (hg:Integrable g) (i:Fin 3):(∫ v:Vec,g v) i=∫ v:Vec,g v i:=by
 exact ((PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).integral_comp_comm hg).symm
lemma param_moment_component {U:Set (ℝ × Vec)} {K:Set Vec} {F:(ℝ × Vec) × Vec → ℝ} {p:ℝ × Vec} (hK:IsCompact K) (hp:p ∈ U) (hF:ContinuousOn F (U ×ˢ univ)) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0) (i:Fin 3):(∫ v:Vec,F (p,v) • v) i=∫ v:Vec,v i*F (p,v):=by
 have hc:=hF.comp_continuous (continuous_const.prodMk continuous_id)
  (fun v:Vec=>show (p,v) ∈ U ×ˢ univ from ⟨hp,mem_univ _⟩)
 have hi:Integrable (fun v:Vec=>F (p,v) • v) :=
  (hc.smul continuous_id).integrable_of_hasCompactSupport
   (compactSupport_of_zero_off hK (hzero p hp)).smul_right
 rw [integral_vec_apply hi]
 simp only [PiLp.smul_apply,smul_eq_mul,mul_comm]
def particleEnergy (s:Solution) (p:ℝ × Vec):ℝ :=
 ∫ v:Vec,q v*s.f (p.1,p.2,v)
def particleFlux (s:Solution) (p:ℝ × Vec):Vec :=
 ∫ v:Vec,s.f (p.1,p.2,v) • v
lemma deriv_time_slice {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G:ℝ × Vec → W} {t:ℝ} {x:Vec} (hG:DifferentiableAt ℝ G (t,x)):deriv (fun r=>G (r,x)) t=fderiv ℝ G (t,x) (1,0) :=
 (hG.hasFDerivAt.comp_hasDerivAt t
  ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv
lemma spatialPartial_time_slice {G:ℝ × Vec → ℝ} {t:ℝ} {x:Vec} (hG:DifferentiableAt ℝ G (t,x)) (i:Fin 3):spatialPartial (fun y=>G (t,y)) x i=fderiv ℝ G (t,x) (0,basis i):=by
 exact congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i))
  (hG.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))).fderiv
lemma divergence_add {F G:Vec → Vec} {x:Vec} (hF:DifferentiableAt ℝ F x) (hG:DifferentiableAt ℝ G x):divergence (fun y=>F y+G y) x=divergence F x+divergence G x:=by
 have hf (i:Fin 3):DifferentiableAt ℝ (fun y=>F y i) x :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp x hF
 have hg (i:Fin 3):DifferentiableAt ℝ (fun y=>G y i) x :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).differentiableAt.comp x hG
 have ha (i:Fin 3):=congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i))
  (fderiv_add (hf i) (hg i))
 change ∀ i:Fin 3,fderiv ℝ (fun y=>F y i+G y i) x (basis i) =
  fderiv ℝ (fun y=>F y i) x (basis i)+fderiv ℝ (fun y=>G y i) x (basis i) at ha
 simp only [divergence,PiLp.add_apply,spatialPartial,ha,Finset.sum_add_distrib]
lemma continuousOn_integral_uniform_support {H W:Type*} [TopologicalSpace H] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {U:Set H} {K:Set Vec} {F:H × Vec → W} (hK:IsCompact K) (hF:ContinuousOn F (U ×ˢ univ)) (hzero:∀ x ∈ U,∀ v ∉ K,F (x,v)=0):ContinuousOn (fun x=>∫ v:Vec,F (x,v)) U:=by
 have h:=continuousOn_convolution_right_with_param_comp
  (μ:=(volume:Measure Vec)) (ContinuousLinearMap.lsmul ℝ ℝ:ℝ →L[ℝ] W →L[ℝ] W)
  (v:=fun _:H=>(0:Vec)) continuousOn_const (g:=fun x v=>F (x,v))
  hK (fun x v hx hv=>hzero x hx v hv) (locallyIntegrable_const (1:ℝ)) hF
 have hn (x:H):convolution (fun _:Vec=>(1:ℝ)) (fun v=>F (x,v))
   (ContinuousLinearMap.lsmul ℝ ℝ) volume 0=∫ v:Vec,F (x,v):=by
  simp only [convolution_def,zero_sub,ContinuousLinearMap.lsmul_apply,one_smul]
  exact integral_neg_eq_self (fun v:Vec=>F (x,v)) volume
 simpa only [hn] using h
lemma integral_mul_divergence {F:Vec → Vec} {g:Vec → ℝ} (hF:ContDiff ℝ 1 F) (hg:ContDiff ℝ 1 g) (hc:HasCompactSupport g):(∫ x,g x*divergence F x)=-(∫ x,fderiv ℝ g x (F x)):=by
 have hFi (i:Fin 3):ContDiff ℝ 1 (fun x=>F x i) :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).contDiff.comp hF
 have hI (i:Fin 3):Integrable (fun x=>g x*spatialPartial (fun y=>F y i) x i) :=
  (hg.continuous.mul (((hFi i).continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
 have hJ (i:Fin 3):Integrable (fun x=>F x i*spatialPartial g x i) :=
  ((hFi i).continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
   (hc.fderiv_apply ℝ (basis i)).mul_left
 simp only [divergence,Finset.mul_sum]
 conv_rhs=>enter [1,2,x]; rw [clm_sum_basis]
 change (∫ x,∑ i:Fin 3,g x*spatialPartial (fun y=>F y i) x i) =
  -(∫ x,∑ i:Fin 3,F x i*spatialPartial g x i)
 rw [integral_finsetSum _ (fun i _=>hI i),integral_finsetSum _ (fun i _=>hJ i)]
 simp_rw [mul_comm (g _) (spatialPartial _ _ _)]
 have he (i:Fin 3):(∫ x,spatialPartial (fun y=>F y i) x i*g x) =
   -(∫ x,F x i*spatialPartial g x i):=by
  have hh:=integral_mul_spatialPartial (hFi i) hg hc i
  linarith
 simp only [he,Finset.sum_neg_distrib]
def energyBump:ContDiffBump (0:Vec):=⟨1,2,by norm_num,by norm_num⟩
def energyCutoff (n:ℕ) (x:Vec):ℝ:=energyBump (((n:ℝ)+1)⁻¹ • x)
lemma energyCutoff_smooth (n:ℕ):ContDiff ℝ 1 (energyCutoff n) :=
 energyBump.contDiff.comp ((contDiff_const:ContDiff ℝ 1 (fun _:Vec=>((n:ℝ)+1)⁻¹)).smul
  (contDiff_id:ContDiff ℝ 1 (fun x:Vec=>x)))
lemma energyCutoff_compact (n:ℕ):HasCompactSupport (energyCutoff n):=by
 apply compactSupport_of_zero_off (isCompact_closedBall (0:Vec) (2*((n:ℝ)+1)))
 intro x hx
 have hn:0 < (n:ℝ)+1:=by positivity
 have hnX:2*((n:ℝ)+1) < ‖x‖:=by simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx
 have hnx:(((n:ℝ)+1)⁻¹ • x) ∉ Function.support energyBump:=by
  rw [energyBump.support_eq]
  simp only [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,
   abs_of_pos (inv_pos.mpr hn),energyBump]
  have hh:2 < ((n:ℝ)+1)⁻¹*‖x‖:=by
   rw [← div_eq_inv_mul,lt_div_iff₀ hn]
   exact hnX
  exact not_lt.mpr hh.le
 exact Function.notMem_support.mp hnx
lemma energyCutoff_bounds (n:ℕ) (x:Vec):0 ≤ energyCutoff n x ∧ energyCutoff n x ≤ 1 :=
 ⟨energyBump.nonneg,energyBump.le_one⟩
lemma energyCutoff_deriv_bound:∃ C:ℝ,0 ≤ C ∧ ∀ n:ℕ,∀ x:Vec,‖fderiv ℝ (energyCutoff n) x‖ ≤ C/((n:ℝ)+1):=by
  have hd:ContDiff ℝ 1 (energyBump:Vec → ℝ):=energyBump.contDiff
  obtain ⟨C,hC⟩:=(hd.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (energyBump.hasCompactSupport.fderiv ℝ)
  have hCp:0 ≤ C:=(norm_nonneg _).trans (hC 0)
  refine ⟨C,hCp,?_⟩
  intro n x
  have hn:0 < (n:ℝ)+1:=by positivity
  have hh:=(hd.differentiable (by simp) (((n:ℝ)+1)⁻¹ • x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜:=ℝ) x).const_smul (((n:ℝ)+1)⁻¹))
  have heq:=hh.fderiv
  change fderiv ℝ (energyCutoff n) x=_ at heq
  rw [heq]
  calc
    _ ≤ ‖fderiv ℝ (energyBump:Vec → ℝ) (((n:ℝ)+1)⁻¹ • x)‖ *
        ‖((n:ℝ)+1)⁻¹ • ContinuousLinearMap.id ℝ Vec‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _ = ‖fderiv ℝ (energyBump:Vec → ℝ) (((n:ℝ)+1)⁻¹ • x)‖*((n:ℝ)+1)⁻¹:=by
      simp [norm_smul,abs_of_pos hn]
    _ ≤ C*((n:ℝ)+1)⁻¹:=mul_le_mul_of_nonneg_right (hC _) (inv_pos.mpr hn).le
    _ = _:=div_eq_mul_inv _ _ |>.symm
lemma energyCutoff_tendsto (x:Vec):Filter.Tendsto (fun n=>energyCutoff n x) Filter.atTop (𝓝 1):=by
 have hi:Filter.Tendsto (fun n:ℕ=>((n:ℝ)+1)⁻¹) Filter.atTop (𝓝 0):=by
  exact tendsto_inv_atTop_zero.comp (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
 have hzero:energyBump (0:Vec)=1:=energyBump.one_of_mem_closedBall (by simp [energyBump])
 simpa only [energyCutoff,zero_smul,hzero,Function.comp_def] using! energyBump.continuous.continuousAt.tendsto.comp (hi.smul_const x)
lemma energyCutoff_integral_tendsto {F:Vec → ℝ} (hF:Integrable F):Filter.Tendsto (fun n=>∫ x:Vec,energyCutoff n x*F x) Filter.atTop (𝓝 (∫ x:Vec,F x)):=by
  apply tendsto_integral_of_dominated_convergence (fun x=>‖F x‖)
  · intro n
    exact (energyCutoff_smooth n).continuous.aestronglyMeasurable.mul hF.aestronglyMeasurable
  · exact hF.norm
  · intro n
    filter_upwards [] with x
    rw [norm_mul,Real.norm_of_nonneg (energyCutoff_bounds n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (energyCutoff_bounds n x).2
  · filter_upwards [] with x
    simpa only [one_mul] using (energyCutoff_tendsto x).mul_const (F x)
abbrev Sphere:=sphere (0:Vec) 1
abbrev sphereMeasure:Measure Sphere:=(volume:Measure Vec).toSphere
lemma sphere_norm (n:Sphere):‖n.1‖=1:=by
 simpa only [mem_sphere,dist_zero_right] using n.2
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
def receiverQ (a n h:Vec):Vec:=(1-dot n a) • h+dot a h • n
lemma receiverQ_add (a n h k:Vec):receiverQ a n (h+k)=receiverQ a n h+receiverQ a n k:=by
 simp only [receiverQ,dot_add_right,smul_add,add_smul]
 module
lemma receiverQ_smul (a n h:Vec) (c:ℝ):receiverQ a n (c • h)=c • receiverQ a n h:=by
 simp only [receiverQ,dot_smul_right,smul_add,smul_smul]
 module
lemma receiverQ_normal (a n:Vec):receiverQ a n n=n:=by
 rw [receiverQ,dot_comm a n,← add_smul]
 simp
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
end
end OAI.RVM
namespace OMA.UrSplitBridge
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal Topology RealInnerProductSpace

section RelativisticSourceBound
open OAI.RVM

def forceTransportKernelLoc (r : ℝ) (n a v : Vec) : Vec :=
  (r ^ 2 * (q v) ^ 2 * (1 - dot n (velocity v)) ^ 2)⁻¹ • receiverQ a n (n - velocity v)

lemma restrict_inside_finite_prefix_loc {T : ℝ} {J : Set ℝ} (hJT : J ⊆ Icc 0 T) :
    (volume : Measure ℝ).restrict J = volume.restrict (Ioo 0 T ∩ J) := by
  apply Measure.restrict_congr_set
  filter_upwards [Ioo_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := T)] with t ht
  exact propext ⟨fun hj => ⟨ht.mpr (hJT hj), hj⟩, fun h => h.2⟩

lemma cross_sub_left_loc (a b c : Vec) : OAI.RVM.cross (a - b) c = OAI.RVM.cross a c - OAI.RVM.cross b c := by
  ext i; fin_cases i <;> simp [OAI.RVM.cross] <;> ring

lemma velocityProjection_add_loc (u b c : Vec) :
    velocityProjection u (b + c) = velocityProjection u b + velocityProjection u c := by
  simp only [velocityProjection, dot_add_right, add_smul]; module

lemma velocityProjection_dot_symm_loc (u b n : Vec) :
    dot n (velocityProjection u b) = dot (velocityProjection u n) b := by
  simp only [velocityProjection, dot_sub_right, dot_sub_left, dot_smul_left, dot_smul_right]
  rw [dot_comm n u]; ring

lemma norm_velocityProjection_normal_loc (u n : Vec) (hu : ‖u‖ ≤ 1) (hn : ‖n‖ = 1) :
    ‖velocityProjection u n‖ ≤ Real.sqrt (2 * (1 - dot n u)) := by
  have hs : ‖u‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg u]
  have hdot : dot n u ≤ 1 := by
    have h1 := (le_abs_self _).trans (abs_dot_le n u)
    rw [hn, one_mul] at h1
    exact h1.trans hu
  have hd : 0 ≤ 2 * (1 - dot n u) := by linarith
  have he : ‖velocityProjection u n‖ ^ 2 = 1 - 2 * (dot n u) ^ 2 + (dot n u) ^ 2 * ‖u‖ ^ 2 := by
    rw [velocityProjection, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, inner_smul_right, ← dot_eq_inner, dot_comm u n, hn]
    ring
  have hh := mul_le_mul_of_nonneg_left hs (sq_nonneg (dot n u))
  have hsq := Real.sq_sqrt hd
  nlinarith [Real.sqrt_nonneg (2 * (1 - dot n u)), sq_nonneg (1 - dot n u)]

lemma cross_normal_decomp_loc (u n B : Vec) :
    dot n n • OAI.RVM.cross u B = dot n u • OAI.RVM.cross n B +
      dot n (OAI.RVM.cross u B) • n + dot n B • OAI.RVM.cross u n := by
  ext i; fin_cases i <;> simp [OAI.RVM.cross, dot, Fin.sum_univ_succ] <;> ring

lemma magnetic_projection_id_loc (u n B : Vec) (hn : ‖n‖ = 1) :
    velocityProjection u (OAI.RVM.cross (u - n) B) =
      -(1 - dot n u) • OAI.RVM.cross n B - dot n (OAI.RVM.cross (u - n) B) • (u - n) +
        dot n B • OAI.RVM.cross u n := by
  have hn' : dot n n = 1 := by rw [dot_self, hn]; norm_num
  have hd := cross_normal_decomp_loc u n B
  rw [hn', one_smul] at hd
  have hc : dot u (OAI.RVM.cross (u - n) B) = dot n (OAI.RVM.cross (u - n) B) := by
    have hh := dot_cross_self_left (u - n) B
    rw [dot_sub_left] at hh; linarith
  unfold velocityProjection
  rw [hc, cross_sub_left_loc]
  have he : dot n (OAI.RVM.cross u B - OAI.RVM.cross n B) = dot n (OAI.RVM.cross u B) := by
    rw [dot_sub_right, dot_cross_self_left, sub_zero]
  rw [he]; ext i
  have hi := congrArg (fun w : Vec => w i) hd
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi ⊢
  linear_combination hi

lemma magnetic_projection_normal_id_loc (u n B : Vec) :
    dot n (velocityProjection u (OAI.RVM.cross (u - n) B)) =
      (1 - dot n u) * dot n (OAI.RVM.cross (u - n) B) := by
  have hc : dot u (OAI.RVM.cross (u - n) B) = dot n (OAI.RVM.cross (u - n) B) := by
    have hh := dot_cross_self_left (u - n) B
    rw [dot_sub_left] at hh; linarith
  simp only [velocityProjection, dot_sub_right, dot_smul_right, hc]; ring

lemma magnetic_projection_bound_loc (v n B : Vec) (hn : ‖n‖ = 1) :
    ‖velocityProjection (velocity v) (OAI.RVM.cross (velocity v - n) B)‖ ≤
      3 * (1 - dot n (velocity v)) * ‖B‖ + |dot n B| := by
  let u := velocity v; let d := 1 - dot n u; let θ := Real.sqrt (2 * d)
  have hd : 0 ≤ d := (cone_denom_pos v n hn).le
  have ht : 0 ≤ θ := Real.sqrt_nonneg _
  have ht2 : θ ^ 2 = 2 * d := Real.sq_sqrt (by positivity)
  have hk : ‖u - n‖ ≤ θ := velocity_normal_distance_bound v n hn
  have hb : ‖OAI.RVM.cross n B‖ ≤ ‖B‖ := by simpa only [hn, one_mul] using norm_cross_le n B
  have hcn : ‖OAI.RVM.cross u n‖ ≤ 1 := by
    have hh := norm_cross_le u n; rw [hn, mul_one] at hh
    exact hh.trans (norm_velocity_lt_one v).le
  have hc : |dot n (OAI.RVM.cross (u - n) B)| ≤ θ * ‖B‖ := by
    have hh := abs_dot_le n (OAI.RVM.cross (u - n) B); rw [hn, one_mul] at hh
    exact hh.trans ((norm_cross_le (u - n) B).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg B)))
  have hmul' : |dot n (OAI.RVM.cross (u - n) B)| * ‖u - n‖ ≤ 2 * d * ‖B‖ := by
    calc _ ≤ θ * ‖B‖ * θ := mul_le_mul hc hk (norm_nonneg _) (mul_nonneg ht (norm_nonneg B))
      _ = θ ^ 2 * ‖B‖ := by ring
      _ = 2 * d * ‖B‖ := by rw [ht2]
  have htri := norm_add_le (-(1 - dot n u) • OAI.RVM.cross n B -
      dot n (OAI.RVM.cross (u - n) B) • (u - n)) (dot n B • OAI.RVM.cross u n)
  rw [magnetic_projection_id_loc _ _ _ hn]
  have hsub := norm_sub_le (-(1 - dot n u) • OAI.RVM.cross n B) (dot n (OAI.RVM.cross (u - n) B) • (u - n))
  simp only [norm_smul, Real.norm_eq_abs, abs_neg] at htri hsub
  rw [abs_of_nonneg hd] at hsub
  have hh₁ := mul_le_mul_of_nonneg_left hb hd
  have hh₂ := mul_le_mul_of_nonneg_left hcn (abs_nonneg (dot n B))
  dsimp only [u, d] at *; linarith

lemma lorentz_acc_bound_loc (v E B n : Vec) (hn : ‖n‖ = 1) :
    ‖fderiv ℝ velocity v (E + OAI.RVM.cross (velocity v) B)‖ ≤
      (q v)⁻¹ * ((‖E + OAI.RVM.cross n B‖ + |dot n B|) + 3 * (1 - dot n (velocity v)) * ‖B‖) := by
  rw [fderiv_velocity_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (q_pos v))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (q_pos v).le)
  have he : E + OAI.RVM.cross (velocity v) B = (E + OAI.RVM.cross n B) + OAI.RVM.cross (velocity v - n) B := by
    rw [cross_sub_left_loc]; module
  change ‖velocityProjection (velocity v) (E + OAI.RVM.cross (velocity v) B)‖ ≤ _
  rw [he, velocityProjection_add_loc]
  have ht := norm_add_le (velocityProjection (velocity v) (E + OAI.RVM.cross n B))
      (velocityProjection (velocity v) (OAI.RVM.cross (velocity v - n) B))
  have hg := velocityProjection_norm (velocity v) (E + OAI.RVM.cross n B) (norm_velocity_lt_one v).le
  have hb := magnetic_projection_bound_loc v n B hn
  linarith

lemma lorentz_normal_acc_bound_loc (v E B n : Vec) (hn : ‖n‖ = 1) :
    |dot n (fderiv ℝ velocity v (E + OAI.RVM.cross (velocity v) B))| ≤
      (q v)⁻¹ * Real.sqrt (2 * (1 - dot n (velocity v))) *
        ((‖E + OAI.RVM.cross n B‖ + |dot n B|) + (1 - dot n (velocity v)) * ‖B‖) := by
  let u := velocity v; let d := 1 - dot n u; let θ := Real.sqrt (2 * d)
  have hd : 0 ≤ d := (cone_denom_pos v n hn).le
  have ht : 0 ≤ θ := Real.sqrt_nonneg _
  have he : E + OAI.RVM.cross u B = (E + OAI.RVM.cross n B) + OAI.RVM.cross (u - n) B := by
    rw [cross_sub_left_loc]; module
  have hg : |dot n (velocityProjection u (E + OAI.RVM.cross n B))| ≤ θ * ‖E + OAI.RVM.cross n B‖ := by
    rw [velocityProjection_dot_symm_loc]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_velocityProjection_normal_loc u n (norm_velocity_lt_one v).le hn) (norm_nonneg _))
  have hb : |dot n (velocityProjection u (OAI.RVM.cross (u - n) B))| ≤ d * θ * ‖B‖ := by
    rw [magnetic_projection_normal_id_loc, abs_mul, abs_of_nonneg hd]
    have hc : |dot n (OAI.RVM.cross (u - n) B)| ≤ θ * ‖B‖ := by
      have hh := abs_dot_le n (OAI.RVM.cross (u - n) B); rw [hn, one_mul] at hh
      exact hh.trans ((norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right
        (velocity_normal_distance_bound v n hn) (norm_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_left hc hd]
  have hsum : |dot n (velocityProjection u (E + OAI.RVM.cross u B))| ≤
      θ * ((‖E + OAI.RVM.cross n B‖ + |dot n B|) + d * ‖B‖) := by
    rw [he, velocityProjection_add_loc, dot_add_right]
    have hh := abs_add_le (dot n (velocityProjection u (E + OAI.RVM.cross n B)))
      (dot n (velocityProjection u (OAI.RVM.cross (u - n) B)))
    nlinarith [mul_nonneg ht (abs_nonneg (dot n B))]
  rw [fderiv_velocity_apply, dot_smul_right, abs_mul, abs_of_pos (inv_pos.mpr (q_pos v))]
  have h := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (q_pos v).le)
  convert! h using 1; ring

def sourceNumLoc (n u b : Vec) : Vec := (dot n b) • (n - u) - (1 - dot n u) • b

lemma sourceNumLoc_tangent (n u b : Vec) (hn : ‖n‖ = 1) : dot n (sourceNumLoc n u b) = 0 := by
  simp only [sourceNumLoc, dot_sub_right, dot_smul_right, dot_self, hn, one_pow]; ring

lemma sourceNumLoc_bound (v E B n : Vec) (hn : ‖n‖ = 1) :
    ‖sourceNumLoc n (velocity v) (fderiv ℝ velocity v (E + OAI.RVM.cross (velocity v) B))‖ ≤
      5 * (1 - dot n (velocity v)) * (q v)⁻¹ *
        ((‖E + OAI.RVM.cross n B‖ + |dot n B|) + (1 - dot n (velocity v)) * ‖B‖) := by
  let d := 1 - dot n (velocity v)
  let b := fderiv ℝ velocity v (E + OAI.RVM.cross (velocity v) B)
  let G := ‖E + OAI.RVM.cross n B‖ + |dot n B|
  have hd : 0 ≤ d := (cone_denom_pos v n hn).le
  have hq : 0 ≤ (q v)⁻¹ := (inv_pos.mpr (q_pos v)).le
  have hG : 0 ≤ G := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hb := lorentz_acc_bound_loc v E B n hn
  have hnb := lorentz_normal_acc_bound_loc v E B n hn
  have hnu : ‖n - velocity v‖ ≤ Real.sqrt (2 * d) := by
    rw [norm_sub_rev]; exact velocity_normal_distance_bound v n hn
  have hprod : |dot n b| * ‖n - velocity v‖ ≤ (q v)⁻¹ * (2 * d) * (G + d * ‖B‖) := by
    calc _ ≤ ((q v)⁻¹ * Real.sqrt (2 * d) * (G + d * ‖B‖)) * Real.sqrt (2 * d) :=
          mul_le_mul hnb hnu (norm_nonneg _) (by positivity)
      _ = (q v)⁻¹ * (Real.sqrt (2 * d)) ^ 2 * (G + d * ‖B‖) := by ring
      _ = _ := by rw [Real.sq_sqrt (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hd)]
  have hdb := mul_le_mul_of_nonneg_left hb hd
  calc _ ≤ |dot n b| * ‖n - velocity v‖ + d * ‖b‖ :=
        (norm_sub_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hd])
    _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hd hq) hG]

def forceSourceKernelLoc (r : ℝ) (n a v b : Vec) : Vec :=
  (r * (1 - dot n (velocity v)) ^ 2)⁻¹ • receiverQ a n (sourceNumLoc n (velocity v) b)

lemma forceSourceKernelLoc_bound (r : ℝ) (n w v E B : Vec) (hr : 0 < r) (hn : ‖n‖ = 1) :
    ‖forceSourceKernelLoc r n (velocity w) v (fderiv ℝ velocity v (E + OAI.RVM.cross (velocity v) B))‖ ≤
      (10 * Real.sqrt (2 * (1 - dot n (velocity w)))) / (r * q v * (1 - dot n (velocity v))) *
        ((‖E + OAI.RVM.cross n B‖ + |dot n B|) + (1 - dot n (velocity v)) * ‖B‖) := by
  have hd := cone_denom_pos v n hn
  have hq := q_pos v
  have hsrc : ‖receiverQ (velocity w) n (sourceNumLoc n (velocity v)
        (fderiv ℝ velocity v (E + OAI.RVM.cross (velocity v) B)))‖ ≤
      10 * Real.sqrt (2 * (1 - dot n (velocity w))) * (1 - dot n (velocity v)) * (q v)⁻¹ *
        ((‖E + OAI.RVM.cross n B‖ + |dot n B|) + (1 - dot n (velocity v)) * ‖B‖) :=
    (receiverQ_tangent_bound _ _ _ hn (sourceNumLoc_tangent _ _ _ hn)).trans
      (by convert mul_le_mul_of_nonneg_left (sourceNumLoc_bound v E B n hn)
            (show 0 ≤ 2 * Real.sqrt (2 * (1 - dot n (velocity w))) by positivity) using 1; ring)
  unfold forceSourceKernelLoc
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left hsrc (by positivity)).trans_eq
  field_simp
end RelativisticSourceBound

open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations

lemma norm_integral_ENN_loc {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (g : Ω → Vec) :
    ENNReal.ofReal ‖∫ p, g p ∂μ‖ ≤ ∫⁻ p, ENNReal.ofReal ‖g p‖ ∂μ := by
  simpa only [ofReal_norm] using enorm_integral_le_lintegral_enorm g

lemma measurable_cone_lintegral_loc {M : ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec → ℝ≥0∞}
    (hM : Measurable M) :
    (∀ t : ℝ,
      (∫⁻ n : OAI.RVM.Sphere, ∫⁻ u in Ioo 0 t, ∫⁻ p : Vec, M (((t, u), n), p) ∂volume ∂volume ∂OAI.RVM.sphereMeasure) =
        ∫⁻ u in Ioo 0 t, ∫⁻ n : OAI.RVM.Sphere, ∫⁻ p : Vec, M (((t, u), n), p) ∂volume ∂OAI.RVM.sphereMeasure ∂volume) ∧
    Measurable (fun t : ℝ =>
      ∫⁻ u in Ioo 0 t, ∫⁻ n : OAI.RVM.Sphere, ∫⁻ p : Vec, M (((t, u), n), p) ∂volume ∂OAI.RVM.sphereMeasure ∂volume) := by
  let M₁ : (ℝ × ℝ) × OAI.RVM.Sphere → ℝ≥0∞ := fun q => ∫⁻ p : Vec, M (q, p)
  have hM₁ : Measurable M₁ := hM.lintegral_prod_right'
  constructor
  · intro t
    have hm_in : Measurable (fun q : OAI.RVM.Sphere × ℝ => M₁ ((t, q.2), q.1)) :=
      hM₁.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
    exact lintegral_lintegral_swap hm_in.aemeasurable
  · let M₂ : ℝ × ℝ → ℝ≥0∞ := fun q => ∫⁻ n : OAI.RVM.Sphere, M₁ (q, n) ∂OAI.RVM.sphereMeasure
    have hM₂ : Measurable M₂ := hM₁.lintegral_prod_right'
    let D_tri : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1}
    have hD_meas : MeasurableSet D_tri :=
      ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst)).measurableSet
    have hM₂_ind : Measurable (D_tri.indicator M₂) := hM₂.indicator hD_meas
    have houter : Measurable (fun t : ℝ => ∫⁻ u : ℝ, D_tri.indicator M₂ (t, u)) :=
      hM₂_ind.lintegral_prod_right'
    have heq : (fun t : ℝ => ∫⁻ u in Ioo 0 t, M₂ (t, u)) =
        (fun t : ℝ => ∫⁻ u : ℝ, D_tri.indicator M₂ (t, u)) := by
      funext t
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr; intro u
      by_cases hu : u ∈ Ioo 0 t
      · have hmem : (t, u) ∈ D_tri := hu
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hu]
      · have hmem : (t, u) ∉ D_tri := hu
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hu]
    change Measurable (fun t : ℝ => ∫⁻ u in Ioo 0 t, M₂ (t, u))
    rw [heq]; exact houter

lemma Ur_integrand_pointwise_bound (f_val r : ℝ) (hr : 0 < r)
    (n : OAI.RVM.Sphere) (w_rec p E_val B_val : Vec) :
    let q_p := Real.sqrt (1 + ‖p‖ ^ 2)
    let u' := q_p⁻¹ • p
    let l := (Real.sqrt (1 + ‖w_rec‖ ^ 2))⁻¹ • w_rec
    let m := n.1 - u'
    let d := 1 - ⟪n.1, u'⟫
    let b := fderiv ℝ (fun x : Vec => (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x) p (E_val + cross u' B_val)
    let h := (q_p * d)⁻¹ ^ 2 • m + (r / d ^ 2) • (⟪n.1, b⟫ • m - d • b)
    let gf_val := ‖E_val + OAI.RVM.cross n.1 B_val‖ + |OAI.RVM.dot n.1 B_val|
    ENNReal.ofReal ‖f_val • ((1 - ⟪n.1, l⟫) • h + ⟪l, h⟫ • n.1)‖ ≤
    ENNReal.ofReal (|f_val| * ‖(1 - OAI.RVM.dot n.1 l) • (n.1 - u') +
      OAI.RVM.dot l (n.1 - u') • n.1‖ /
        ((OAI.RVM.q p) ^ 2 * (1 - OAI.RVM.dot n.1 u') ^ 2)) +
    ENNReal.ofReal 16 * ENNReal.ofReal (|f_val| * (r * Real.sqrt (1 - OAI.RVM.dot n.1 l) / OAI.RVM.q p) *
      (gf_val / (1 - OAI.RVM.dot n.1 u') + ‖B_val‖)) := by
  intro q_p u' l m d b h gf_val
  have hn := OAI.RVM.sphere_norm n
  have hq := OAI.RVM.q_pos p
  have hd := OAI.RVM.cone_denom_pos p n.1 hn
  have hD := (OAI.RVM.cone_denom_pos w_rec n.1 hn).le
  have hr0 := hr.ne'; have hq0 := hq.ne'; have hd0 := hd.ne'
  have hq_eq : OAI.RVM.q p = q_p := rfl
  have hv_eq : OAI.RVM.velocity p = u' := rfl
  have hl_eq : OAI.RVM.velocity w_rec = l := rfl
  have hd_eq : 1 - OAI.RVM.dot n.1 (OAI.RVM.velocity p) = d := by
    dsimp [d]; rw [OAI.RVM.dot_eq_inner, hv_eq]
  have hd0' : d ≠ 0 := hd_eq ▸ hd0
  have hq0' : q_p ≠ 0 := hq_eq ▸ hq0
  have hker_eq : f_val • ((1 - ⟪n.1, l⟫) • h + ⟪l, h⟫ • n.1) =
      r ^ 2 • (f_val • (forceTransportKernelLoc r n.1 l p +
        forceSourceKernelLoc r n.1 l p b)) := by
    have hc1 : r ^ 2 * (r ^ 2 * q_p ^ 2 * (1 - ⟪n.1, u'⟫) ^ 2)⁻¹ = (q_p * d)⁻¹ ^ 2 := by
      dsimp [d] at hd0' ⊢; field_simp
    have hc2 : r ^ 2 * (r * (1 - ⟪n.1, u'⟫) ^ 2)⁻¹ = r / d ^ 2 := by
      dsimp [d] at hd0' ⊢; field_simp
    rw [smul_comm (r ^ 2) f_val]
    congr 1
    symm
    unfold forceTransportKernelLoc forceSourceKernelLoc sourceNumLoc
    rw [smul_add, smul_smul, smul_smul]
    simp only [OAI.RVM.dot_eq_inner, hq_eq, hv_eq]
    rw [hc1, hc2, ← OAI.RVM.receiverQ_smul, ← OAI.RVM.receiverQ_smul, ← OAI.RVM.receiverQ_add]
    unfold OAI.RVM.receiverQ
    simp only [OAI.RVM.dot_eq_inner]; rfl
  rw [hker_eq]
  have hd0u : 1 - OAI.RVM.dot n.1 u' ≠ 0 := hv_eq ▸ hd0
  have hZ_eq : r ^ 2 * (|f_val| * ‖forceTransportKernelLoc r n.1 l p‖) =
      |f_val| * ‖(1 - OAI.RVM.dot n.1 l) • (n.1 - u') + OAI.RVM.dot l (n.1 - u') • n.1‖ /
        ((OAI.RVM.q p) ^ 2 * (1 - OAI.RVM.dot n.1 u') ^ 2) := by
    unfold forceTransportKernelLoc OAI.RVM.receiverQ
    rw [hv_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hsrc : ‖forceSourceKernelLoc r n.1 l p b‖ ≤
      (10 * Real.sqrt (2 * (1 - OAI.RVM.dot n.1 l))) /
        (r * OAI.RVM.q p * (1 - OAI.RVM.dot n.1 u')) *
          (gf_val + (1 - OAI.RVM.dot n.1 u') * ‖B_val‖) :=
    forceSourceKernelLoc_bound r n.1 w_rec p E_val B_val hr hn
  have hsqrt2 : 10 * Real.sqrt 2 ≤ 16 := by
    have h1 : Real.sqrt 2 ≤ 8 / 5 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hQ_le : r ^ 2 * (|f_val| * ‖forceSourceKernelLoc r n.1 l p b‖) ≤
      16 * (|f_val| * (r * Real.sqrt (1 - OAI.RVM.dot n.1 l) / OAI.RVM.q p) *
        (gf_val / (1 - OAI.RVM.dot n.1 u') + ‖B_val‖)) := by
    calc r ^ 2 * (|f_val| * ‖forceSourceKernelLoc r n.1 l p b‖)
      _ ≤ r ^ 2 * (|f_val| * ((10 * Real.sqrt (2 * (1 - OAI.RVM.dot n.1 l))) /
          (r * OAI.RVM.q p * (1 - OAI.RVM.dot n.1 u')) *
            (gf_val + (1 - OAI.RVM.dot n.1 u') * ‖B_val‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsrc (abs_nonneg _)) (sq_nonneg _)
      _ = (10 * Real.sqrt 2) * (|f_val| * (r * Real.sqrt (1 - OAI.RVM.dot n.1 l) / OAI.RVM.q p) *
          (gf_val / (1 - OAI.RVM.dot n.1 u') + ‖B_val‖)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        have hdiv : gf_val / (1 - OAI.RVM.dot n.1 u') + ‖B_val‖ =
            (gf_val + (1 - OAI.RVM.dot n.1 u') * ‖B_val‖) / (1 - OAI.RVM.dot n.1 u') := by
          symm; rw [add_div, mul_div_cancel_left₀ _ hd0u]
        rw [hdiv]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hsqrt2 (by dsimp [gf_val]; positivity)
  have htri : ‖r ^ 2 • (f_val • (forceTransportKernelLoc r n.1 l p + forceSourceKernelLoc r n.1 l p b))‖ ≤
      (|f_val| * ‖(1 - OAI.RVM.dot n.1 l) • (n.1 - u') + OAI.RVM.dot l (n.1 - u') • n.1‖ /
        ((OAI.RVM.q p) ^ 2 * (1 - OAI.RVM.dot n.1 u') ^ 2)) +
      16 * (|f_val| * (r * Real.sqrt (1 - OAI.RVM.dot n.1 l) / OAI.RVM.q p) *
        (gf_val / (1 - OAI.RVM.dot n.1 u') + ‖B_val‖)) := by
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg r), norm_smul, Real.norm_eq_abs]
    calc r ^ 2 * (|f_val| * ‖forceTransportKernelLoc r n.1 l p + forceSourceKernelLoc r n.1 l p b‖)
      _ ≤ r ^ 2 * (|f_val| * (‖forceTransportKernelLoc r n.1 l p‖ + ‖forceSourceKernelLoc r n.1 l p b‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) (abs_nonneg _)) (sq_nonneg _)
      _ = r ^ 2 * (|f_val| * ‖forceTransportKernelLoc r n.1 l p‖) +
          r ^ 2 * (|f_val| * ‖forceSourceKernelLoc r n.1 l p b‖) := by ring
      _ ≤ _ := by rw [hZ_eq]; exact add_le_add le_rfl hQ_le
  refine (ENNReal.ofReal_le_ofReal htri).trans_eq ?_
  rw [ENNReal.ofReal_add (by positivity) (by dsimp [gf_val]; positivity),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16)]

lemma continuous_dot_loc : Continuous (fun z : Vec × Vec => OAI.RVM.dot z.1 z.2) := by
  simp_rw [OAI.RVM.dot_eq_inner]; exact continuous_inner

theorem main_h1 : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  classical
  intro f E B T Z hT _sq q v dot μ e Ur hf_sm hf_cp hE_sm hB_sm hZ_cont I4 IZ IQ
  let clamp : ℝ → ℝ := fun r => max 0 (min T r)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ r : ℝ, clamp r ∈ Icc 0 T :=
    fun r => ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_eq : ∀ {r : ℝ}, r ∈ Icc 0 T → clamp r = r :=
    fun hr => (congrArg (max 0) (min_eq_right hr.2)).trans (max_eq_right hr.1)
  let Z_cl : ℝ → Phase := fun r => Z (clamp r)
  have hZ_cl_cont : Continuous Z_cl := hZ_cont.comp_continuous hclamp_cont hclamp_mem
  let f_cl : ℝ × Phase → ℝ := fun q_p => f (clamp q_p.1, q_p.2)
  have hf_cl_cont : Continuous f_cl :=
    hf_sm.continuousOn.comp_continuous
      ((hclamp_cont.comp continuous_fst).prodMk continuous_snd) (fun q_p => hclamp_mem q_p.1)
  let E_cl : ℝ × Vec → Vec := fun q_p => E (clamp q_p.1, q_p.2)
  have hE_cl_cont : Continuous E_cl :=
    hE_sm.continuousOn.comp_continuous
      ((hclamp_cont.comp continuous_fst).prodMk continuous_snd) (fun q_p => hclamp_mem q_p.1)
  let B_cl : ℝ × Vec → Vec := fun q_p => B (clamp q_p.1, q_p.2)
  have hB_cl_cont : Continuous B_cl :=
    hB_sm.continuousOn.comp_continuous
      ((hclamp_cont.comp continuous_fst).prodMk continuous_snd) (fun q_p => hclamp_mem q_p.1)
  refine ⟨?_, ?_⟩
  · rcases eq_or_lt_of_le hT with rfl | hTpos
    · simp
    · let W0 := ((ℝ × OAI.RVM.Sphere) × ℝ) × Vec
      let Φ : W0 → Vec := fun w_p =>
        let t := w_p.1.1.1; let n := w_p.1.1.2; let u := w_p.1.2; let p := w_p.2
        let y := (Z_cl t).1 - (t - u) • n.1
        let l := v (Z_cl t).2; let u' := v p; let m := n.1 - u'; let d₀ := 1 - ⟪n.1, u'⟫
        let b := fderiv ℝ v p (E_cl (u, y) + cross u' (B_cl (u, y)))
        let h := (q p * d₀)⁻¹ ^ 2 • m + ((t - u) / d₀ ^ 2) • (⟪n.1, b⟫ • m - d₀ • b)
        f_cl (u, y, p) • ((1 - ⟪n.1, l⟫) • h + ⟪l, h⟫ • n.1)
      have hΦ_cont : Continuous Φ := by
        have ht : Continuous (fun w_p : W0 => w_p.1.1.1) := continuous_fst.fst.fst
        have hn : Continuous (fun w_p : W0 => w_p.1.1.2.1) := continuous_subtype_val.comp continuous_fst.fst.snd
        have hu : Continuous (fun w_p : W0 => w_p.1.2) := continuous_fst.snd
        have hp : Continuous (fun w_p : W0 => w_p.2) := continuous_snd
        have hl : Continuous (fun w_p : W0 => OAI.RVM.velocity (Z_cl w_p.1.1.1).2) :=
          (OAI.RVM.contDiff_velocity (k := 1)).continuous.comp ((hZ_cl_cont.comp ht).snd)
        have hvp : Continuous (fun w_p : W0 => OAI.RVM.velocity w_p.2) :=
          (OAI.RVM.contDiff_velocity (k := 1)).continuous.comp hp
        have hqp : Continuous (fun w_p : W0 => OAI.RVM.q w_p.2) :=
          (OAI.RVM.contDiff_q (k := 1)).continuous.comp hp
        have hy : Continuous (fun w_p : W0 => (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1) :=
          (hZ_cl_cont.comp ht).fst.sub ((ht.sub hu).smul hn)
        have hfw : Continuous (fun w_p : W0 => f_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1, w_p.2)) :=
          hf_cl_cont.comp (hu.prodMk (hy.prodMk hp))
        have hd0_c : Continuous (fun w_p : W0 => 1 - ⟪w_p.1.1.2.1, OAI.RVM.velocity w_p.2⟫) :=
          continuous_const.sub (Continuous.inner (𝕜 := ℝ) hn hvp)
        have hd0_ne : ∀ w_p : W0, 1 - ⟪w_p.1.1.2.1, OAI.RVM.velocity w_p.2⟫ ≠ 0 := fun w_p => by
          rw [← OAI.RVM.dot_eq_inner]
          exact (OAI.RVM.cone_denom_pos w_p.2 w_p.1.1.2.1 (OAI.RVM.sphere_norm w_p.1.1.2)).ne'
        have hqd_inv2 : Continuous (fun w_p : W0 => ((OAI.RVM.q w_p.2 * (1 - ⟪w_p.1.1.2.1, OAI.RVM.velocity w_p.2⟫))⁻¹) ^ 2) :=
          ((hqp.mul hd0_c).inv₀ (fun w_p => mul_ne_zero (OAI.RVM.q_pos w_p.2).ne' (hd0_ne w_p))).pow 2
        have hrd_div : Continuous (fun w_p : W0 => (w_p.1.1.1 - w_p.1.2) / (1 - ⟪w_p.1.1.2.1, OAI.RVM.velocity w_p.2⟫) ^ 2) :=
          (ht.sub hu).div (hd0_c.pow 2) (fun w_p => pow_ne_zero 2 (hd0_ne w_p))
        have hlor : Continuous (fun w_p : W0 =>
            E_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1) +
              OAI.RVM.cross (OAI.RVM.velocity w_p.2)
                (B_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1))) :=
          (hE_cl_cont.comp (hu.prodMk hy)).add
            ((OAI.RVM.contDiff_cross (k := 1)).continuous.comp (hvp.prodMk (hB_cl_cont.comp (hu.prodMk hy))))
        have hbw : Continuous (fun w_p : W0 =>
            fderiv ℝ OAI.RVM.velocity w_p.2
              (E_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1) +
                OAI.RVM.cross (OAI.RVM.velocity w_p.2)
                  (B_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1)))) :=
          (((OAI.RVM.contDiff_velocity (k := 2)).continuous_fderiv (by decide)).comp hp).clm_apply hlor
        have hmw : Continuous (fun w_p : W0 => w_p.1.1.2.1 - OAI.RVM.velocity w_p.2) := hn.sub hvp
        have hhw : Continuous (fun w_p : W0 =>
            ((OAI.RVM.q w_p.2 * (1 - ⟪w_p.1.1.2.1, OAI.RVM.velocity w_p.2⟫))⁻¹) ^ 2 •
              (w_p.1.1.2.1 - OAI.RVM.velocity w_p.2) +
            ((w_p.1.1.1 - w_p.1.2) / (1 - ⟪w_p.1.1.2.1, OAI.RVM.velocity w_p.2⟫) ^ 2) •
              (⟪w_p.1.1.2.1, fderiv ℝ OAI.RVM.velocity w_p.2
                (E_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1) +
                  OAI.RVM.cross (OAI.RVM.velocity w_p.2)
                    (B_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1)))⟫ •
                (w_p.1.1.2.1 - OAI.RVM.velocity w_p.2) -
              (1 - ⟪w_p.1.1.2.1, OAI.RVM.velocity w_p.2⟫) •
                fderiv ℝ OAI.RVM.velocity w_p.2
                  (E_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1) +
                    OAI.RVM.cross (OAI.RVM.velocity w_p.2)
                      (B_cl (w_p.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.2) • w_p.1.1.2.1))))) :=
          (hqd_inv2.smul hmw).add (hrd_div.smul (((Continuous.inner (𝕜 := ℝ) hn hbw).smul hmw).sub (hd0_c.smul hbw)))
        exact hfw.smul (((continuous_const.sub (Continuous.inner (𝕜 := ℝ) hn hl)).smul hhw).add
          ((Continuous.inner (𝕜 := ℝ) hl hhw).smul hn))
      obtain ⟨K, hK, hK_sub⟩ := hf_cp
      let K₂ : Set Vec := Prod.snd '' K
      have hK₂ : IsCompact K₂ := hK.image continuous_snd
      let Φ₁ : (ℝ × OAI.RVM.Sphere) × ℝ → Vec := fun w_s => ∫ p : Vec, Φ (w_s, p)
      have hΦ₁_cont : Continuous Φ₁ := by
        apply continuousOn_univ.mp
        refine continuousOn_integral_of_compact_support hK₂ hΦ_cont.continuousOn ?_
        intro w_s p _ hp
        have hnotK : ((Z_cl w_s.1.1).1 - (w_s.1.1 - w_s.2) • w_s.1.2.1, p) ∉ K :=
          fun hm => hp ⟨_, hm, rfl⟩
        have hnotT : ((Z_cl w_s.1.1).1 - (w_s.1.1 - w_s.2) • w_s.1.2.1, p) ∉
            tsupport (fun z => f (clamp w_s.2, z)) :=
          fun hm => hnotK (hK_sub (clamp w_s.2) (hclamp_mem w_s.2) hm)
        have hf0 : f (clamp w_s.2, (Z_cl w_s.1.1).1 - (w_s.1.1 - w_s.2) • w_s.1.2.1, p) = 0 :=
          image_eq_zero_of_notMem_tsupport (f := fun z => f (clamp w_s.2, z)) hnotT
        dsimp only [Φ, f_cl]; rw [hf0, zero_smul]
      let S_box : Set ((ℝ × OAI.RVM.Sphere) × ℝ) := (Icc 0 T ×ˢ univ) ×ˢ Icc 0 T
      have hS_compact : IsCompact S_box := (isCompact_Icc.prod isCompact_univ).prod isCompact_Icc
      obtain ⟨M₀, hM₀⟩ := hS_compact.bddAbove_image hΦ₁_cont.norm.continuousOn
      let M₁ : ℝ := max 0 M₀
      have hM₁_nn : 0 ≤ M₁ := le_max_left 0 M₀
      have hΦ₁_le : ∀ w_s ∈ S_box, ‖Φ₁ w_s‖ ≤ M₁ :=
        fun w_s hw_s => (hM₀ ⟨w_s, hw_s, rfl⟩).trans (le_max_right 0 M₀)
      let D_tri : Set ((ℝ × OAI.RVM.Sphere) × ℝ) := {w_s | 0 < w_s.2 ∧ w_s.2 < w_s.1.1}
      have hD_meas : MeasurableSet D_tri :=
        ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_fst.fst)).measurableSet
      let Φ₁_ind : (ℝ × OAI.RVM.Sphere) × ℝ → Vec := D_tri.indicator Φ₁
      have hΦ₁_ind_meas : AEStronglyMeasurable Φ₁_ind ((volume.prod μ).prod volume) :=
        (hΦ₁_cont.stronglyMeasurable.indicator hD_meas).aestronglyMeasurable
      let Φ₂ : ℝ × OAI.RVM.Sphere → Vec := fun q_n => ∫ u : ℝ, Φ₁_ind (q_n, u)
      have hΦ₂_meas : AEStronglyMeasurable Φ₂ (volume.prod μ) := hΦ₁_ind_meas.integral_prod_right'
      let Φ₃ : ℝ → Vec := fun t => ∫ n : OAI.RVM.Sphere, Φ₂ (t, n) ∂μ
      have hΦ₃_meas : AEStronglyMeasurable Φ₃ volume := hΦ₂_meas.integral_prod_right'
      have hΦ₂_eq : ∀ t : ℝ, ∀ n : OAI.RVM.Sphere, Φ₂ (t, n) = ∫ u in Ioo 0 t, Φ₁ ((t, n), u) := by
        intro t n; dsimp only [Φ₂, Φ₁_ind]
        rw [← integral_indicator measurableSet_Ioo]
        congr 1
      have hΦ₃_eq : ∀ t ∈ Ioo 0 T, Φ₃ t = Ur f E B Z t := by
        intro t ht
        have htJ : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
        dsimp only [Φ₃, Ur]
        apply integral_congr_ae; refine ae_of_all _ fun n => ?_
        dsimp only
        rw [hΦ₂_eq t n]
        apply setIntegral_congr_fun measurableSet_Ioo; intro u hu
        dsimp only
        have huJ : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans ht.2.le⟩
        dsimp only [Φ₁, Φ, Z_cl, f_cl, E_cl, B_cl]
        simp only [hclamp_eq htJ, hclamp_eq huJ]
      have hΦ₃_bnd : ∀ t ∈ Ioo 0 T, ‖Φ₃ t‖ ≤ μ.real univ * (T * M₁) := by
        intro t ht
        have htJ : t ∈ Icc 0 T := ⟨ht.1.le, ht.2.le⟩
        have hn_bnd : ∀ n : OAI.RVM.Sphere, ‖Φ₂ (t, n)‖ ≤ T * M₁ := by
          intro n; rw [hΦ₂_eq t n]
          have hdom_u : IntegrableOn (fun _ : ℝ => M₁) (Ioo 0 t) :=
            integrableOn_const (hs := measure_Ioo_lt_top.ne)
          refine (norm_integral_le_of_norm_le hdom_u ?_).trans ?_
          · refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
            exact hΦ₁_le ((t, n), u) ⟨⟨htJ, mem_univ n⟩, ⟨hu.1.le, hu.2.le.trans ht.2.le⟩⟩
          · rw [setIntegral_const, Real.volume_real_Ioo, sub_zero, max_eq_left ht.1.le, smul_eq_mul]
            exact mul_le_mul_of_nonneg_right ht.2.le hM₁_nn
        refine (norm_integral_le_of_norm_le (integrable_const (T * M₁)) (ae_of_all _ hn_bnd)).trans ?_
        rw [integral_const, smul_eq_mul]
      have hΦ₃_int : IntegrableOn Φ₃ (Ioo 0 T) :=
        (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := μ.real univ * (T * M₁))).mono'
          hΦ₃_meas.restrict (ae_restrict_of_forall_mem measurableSet_Ioo hΦ₃_bnd)
      exact hΦ₃_int.congr_fun hΦ₃_eq measurableSet_Ioo
  · intro a b ha hab hb
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · have hvol : (volume : Measure ℝ).restrict (Icc a a) = 0 := by
        rw [Measure.restrict_eq_zero, Icc_self, Real.volume_singleton]
      rw [hvol, lintegral_zero_measure]; exact bot_le
    · let MZ : ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec → ℝ≥0∞ := fun w_p =>
        let t := w_p.1.1.1; let u := w_p.1.1.2; let n := w_p.1.2.1; let p := w_p.2
        let l := v (Z_cl t).2; let y := (Z_cl t).1 - (t - u) • n
        e (|f_cl (u, y, p)| * ‖(1 - dot n l) • (n - v p) + dot l (n - v p) • n‖ /
          ((q p) ^ 2 * (1 - dot n (v p)) ^ 2))
      let MQ : ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec → ℝ≥0∞ := fun w_p =>
        let t := w_p.1.1.1; let u := w_p.1.1.2; let n := w_p.1.2.1; let p := w_p.2
        let l := v (Z_cl t).2; let y := (Z_cl t).1 - (t - u) • n; let r := t - u
        let gf_cl := ‖E_cl (u, y) + cross n (B_cl (u, y))‖ + |dot n (B_cl (u, y))|
        e (|f_cl (u, y, p)| * (r * Real.sqrt (1 - dot n l) / q p) *
          (gf_cl / (1 - dot n (v p)) + ‖B_cl (u, y)‖))
      have hMZ_meas : Measurable MZ := by
        let W := ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec
        have ht : Continuous (fun w_p : W => w_p.1.1.1) := continuous_fst.fst.fst
        have hu : Continuous (fun w_p : W => w_p.1.1.2) := continuous_fst.fst.snd
        have hn : Continuous (fun w_p : W => w_p.1.2.1) := continuous_subtype_val.comp continuous_fst.snd
        have hp : Continuous (fun w_p : W => w_p.2) := continuous_snd
        have hl : Continuous (fun w_p : W => OAI.RVM.velocity (Z_cl w_p.1.1.1).2) :=
          (OAI.RVM.contDiff_velocity (k := 1)).continuous.comp ((hZ_cl_cont.comp ht).snd)
        have hvp : Continuous (fun w_p : W => OAI.RVM.velocity w_p.2) :=
          (OAI.RVM.contDiff_velocity (k := 1)).continuous.comp hp
        have hy : Continuous (fun w_p : W => (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1) :=
          (hZ_cl_cont.comp ht).fst.sub ((ht.sub hu).smul hn)
        have hf_w : Continuous (fun w_p : W => |f_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1, w_p.2)|) :=
          (hf_cl_cont.comp (hu.prodMk (hy.prodMk hp))).abs
        have hdot_nl : Continuous (fun w_p : W => OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity (Z_cl w_p.1.1.1).2)) :=
          continuous_dot_loc.comp (hn.prodMk hl)
        have hdot_lnv : Continuous (fun w_p : W => OAI.RVM.dot (OAI.RVM.velocity (Z_cl w_p.1.1.1).2) (w_p.1.2.1 - OAI.RVM.velocity w_p.2)) :=
          continuous_dot_loc.comp (hl.prodMk (hn.sub hvp))
        have hnum : Continuous (fun w_p : W =>
            ‖(1 - OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity (Z_cl w_p.1.1.1).2)) • (w_p.1.2.1 - OAI.RVM.velocity w_p.2) +
              OAI.RVM.dot (OAI.RVM.velocity (Z_cl w_p.1.1.1).2) (w_p.1.2.1 - OAI.RVM.velocity w_p.2) • w_p.1.2.1‖) :=
          (((continuous_const.sub hdot_nl).smul (hn.sub hvp)).add (hdot_lnv.smul hn)).norm
        have hden : Continuous (fun w_p : W =>
            (OAI.RVM.q w_p.2) ^ 2 * (1 - OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity w_p.2)) ^ 2) :=
          (((OAI.RVM.contDiff_q (k := 1)).continuous.comp hp).pow 2).mul
            ((continuous_const.sub (continuous_dot_loc.comp (hn.prodMk hvp))).pow 2)
        exact ENNReal.measurable_ofReal.comp ((hf_w.mul hnum).measurable.div hden.measurable)
      have hMQ_meas : Measurable MQ := by
        let W := ((ℝ × ℝ) × OAI.RVM.Sphere) × Vec
        have ht : Continuous (fun w_p : W => w_p.1.1.1) := continuous_fst.fst.fst
        have hu : Continuous (fun w_p : W => w_p.1.1.2) := continuous_fst.fst.snd
        have hn : Continuous (fun w_p : W => w_p.1.2.1) := continuous_subtype_val.comp continuous_fst.snd
        have hp : Continuous (fun w_p : W => w_p.2) := continuous_snd
        have hl : Continuous (fun w_p : W => OAI.RVM.velocity (Z_cl w_p.1.1.1).2) :=
          (OAI.RVM.contDiff_velocity (k := 1)).continuous.comp ((hZ_cl_cont.comp ht).snd)
        have hvp : Continuous (fun w_p : W => OAI.RVM.velocity w_p.2) :=
          (OAI.RVM.contDiff_velocity (k := 1)).continuous.comp hp
        have hy : Continuous (fun w_p : W => (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1) :=
          (hZ_cl_cont.comp ht).fst.sub ((ht.sub hu).smul hn)
        have hf_w : Continuous (fun w_p : W => |f_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1, w_p.2)|) :=
          (hf_cl_cont.comp (hu.prodMk (hy.prodMk hp))).abs
        have hE_w : Continuous (fun w_p : W => E_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1)) :=
          hE_cl_cont.comp (hu.prodMk hy)
        have hB_w : Continuous (fun w_p : W => B_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1)) :=
          hB_cl_cont.comp (hu.prodMk hy)
        have hgf_w : Continuous (fun w_p : W =>
            ‖E_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1) +
              OAI.RVM.cross w_p.1.2.1 (B_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1))‖ +
            |OAI.RVM.dot w_p.1.2.1 (B_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1))|) :=
          ((hE_w.add ((OAI.RVM.contDiff_cross (k := 1)).continuous.comp (hn.prodMk hB_w))).norm).add
            ((continuous_dot_loc.comp (hn.prodMk hB_w)).abs)
        have hfac1 : Measurable (fun w_p : W =>
            (w_p.1.1.1 - w_p.1.1.2) * Real.sqrt (1 - OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity (Z_cl w_p.1.1.1).2)) /
              OAI.RVM.q w_p.2) :=
          (((ht.sub hu).mul (Real.continuous_sqrt.comp (continuous_const.sub
            (continuous_dot_loc.comp (hn.prodMk hl))))).measurable).div
            ((OAI.RVM.contDiff_q (k := 1)).continuous.comp hp).measurable
        have hfac2 : Measurable (fun w_p : W =>
            (‖E_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1) +
              OAI.RVM.cross w_p.1.2.1 (B_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1))‖ +
            |OAI.RVM.dot w_p.1.2.1 (B_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1))|) /
              (1 - OAI.RVM.dot w_p.1.2.1 (OAI.RVM.velocity w_p.2)) +
            ‖B_cl (w_p.1.1.2, (Z_cl w_p.1.1.1).1 - (w_p.1.1.1 - w_p.1.1.2) • w_p.1.2.1)‖) :=
          (hgf_w.measurable.div (continuous_const.sub
            (continuous_dot_loc.comp (hn.prodMk hvp))).measurable).add hB_w.norm.measurable
        exact ENNReal.measurable_ofReal.comp ((hf_w.measurable.mul hfac1).mul hfac2)
      let IZ_t : ℝ → ℝ≥0∞ := fun t =>
        ∫⁻ u in Ioo 0 t, ∫⁻ n : OAI.RVM.Sphere, ∫⁻ p : Vec, MZ (((t, u), n), p) ∂volume ∂μ
      let IQ_t : ℝ → ℝ≥0∞ := fun t =>
        ∫⁻ u in Ioo 0 t, ∫⁻ n : OAI.RVM.Sphere, ∫⁻ p : Vec, MQ (((t, u), n), p) ∂volume ∂μ
      have hMZ_cone := measurable_cone_lintegral_loc hMZ_meas
      have hMQ_cone := measurable_cone_lintegral_loc hMQ_meas
      have hJ_sub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hb
      have hpt : ∀ t ∈ Ioo 0 T ∩ Icc a b, e ‖Ur f E B Z t‖ ≤ IZ_t t + e 16 * IQ_t t := by
        intro t ht
        have htIcc : t ∈ Icc 0 T := ⟨ht.1.1.le, ht.1.2.le⟩
        have hstep1 : e ‖Ur f E B Z t‖ ≤
            ∫⁻ n : OAI.RVM.Sphere, ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec,
              (MZ (((t, u), n), p) + e 16 * MQ (((t, u), n), p)) ∂volume ∂volume ∂μ := by
          dsimp only [e, Ur]
          refine (norm_integral_ENN_loc _).trans (lintegral_mono fun n => ?_)
          refine (norm_integral_ENN_loc _).trans (lintegral_mono_ae ?_)
          refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_
          refine (norm_integral_ENN_loc _).trans (lintegral_mono fun p => ?_)
          have hr : 0 < t - u := sub_pos.mpr hu.2
          have huIcc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans htIcc.2⟩
          have hbound := Ur_integrand_pointwise_bound (f (u, (Z t).1 - (t - u) • n.1, p)) (t - u) hr
            n (Z t).2 p (E (u, (Z t).1 - (t - u) • n.1)) (B (u, (Z t).1 - (t - u) • n.1))
          dsimp only [MZ, MQ, Z_cl, f_cl, E_cl, B_cl]
          simp only [hclamp_eq htIcc, hclamp_eq huIcc]
          exact hbound
        refine hstep1.trans_eq ?_
        have hmZ_p : ∀ n u, Measurable (fun p : Vec => MZ (((t, u), n), p)) := fun n u =>
          hMZ_meas.comp (measurable_const.prodMk measurable_id)
        have hmQ_p : ∀ n u, Measurable (fun p : Vec => MQ (((t, u), n), p)) := fun n u =>
          hMQ_meas.comp (measurable_const.prodMk measurable_id)
        have hadd_p : ∀ n : OAI.RVM.Sphere, ∀ u : ℝ,
            (∫⁻ p : Vec, (MZ (((t, u), n), p) + e 16 * MQ (((t, u), n), p))) =
              (∫⁻ p : Vec, MZ (((t, u), n), p)) + e 16 * ∫⁻ p : Vec, MQ (((t, u), n), p) :=
          fun n u => by rw [lintegral_add_left (hmZ_p n u), lintegral_const_mul _ (hmQ_p n u)]
        simp_rw [hadd_p]
        have hmZ_u : ∀ n, Measurable (fun u : ℝ => ∫⁻ p : Vec, MZ (((t, u), n), p)) := fun n =>
          hMZ_meas.lintegral_prod_right'.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
        have hmQ_u : ∀ n, Measurable (fun u : ℝ => ∫⁻ p : Vec, MQ (((t, u), n), p)) := fun n =>
          hMQ_meas.lintegral_prod_right'.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
        have hadd_u : ∀ n : OAI.RVM.Sphere,
            (∫⁻ u in Ioo (0 : ℝ) t, ((∫⁻ p : Vec, MZ (((t, u), n), p)) + e 16 * ∫⁻ p : Vec, MQ (((t, u), n), p))) =
              (∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MZ (((t, u), n), p)) +
                e 16 * ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MQ (((t, u), n), p) :=
          fun n => by rw [lintegral_add_left (hmZ_u n), lintegral_const_mul _ (hmQ_u n)]
        simp_rw [hadd_u]
        have hmZ_n : Measurable (fun n : OAI.RVM.Sphere => ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MZ (((t, u), n), p)) := by
          have hind : Measurable (fun p_un : OAI.RVM.Sphere × ℝ =>
              (Ioo (0 : ℝ) t).indicator (fun u => ∫⁻ p : Vec, MZ (((t, u), p_un.1), p)) p_un.2) :=
            Measurable.indicator
              (hMZ_meas.lintegral_prod_right'.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
              (measurableSet_Ioo.preimage measurable_snd)
          have heq : (fun n : OAI.RVM.Sphere => ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MZ (((t, u), n), p)) =
              (fun n : OAI.RVM.Sphere => ∫⁻ u : ℝ, (Ioo (0 : ℝ) t).indicator (fun u => ∫⁻ p : Vec, MZ (((t, u), n), p)) u) :=
            funext fun n => (lintegral_indicator measurableSet_Ioo _).symm
          rw [heq]; exact hind.lintegral_prod_right'
        have hmQ_n : Measurable (fun n : OAI.RVM.Sphere => ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MQ (((t, u), n), p)) := by
          have hind : Measurable (fun p_un : OAI.RVM.Sphere × ℝ =>
              (Ioo (0 : ℝ) t).indicator (fun u => ∫⁻ p : Vec, MQ (((t, u), p_un.1), p)) p_un.2) :=
            Measurable.indicator
              (hMQ_meas.lintegral_prod_right'.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
              (measurableSet_Ioo.preimage measurable_snd)
          have heq : (fun n : OAI.RVM.Sphere => ∫⁻ u in Ioo (0 : ℝ) t, ∫⁻ p : Vec, MQ (((t, u), n), p)) =
              (fun n : OAI.RVM.Sphere => ∫⁻ u : ℝ, (Ioo (0 : ℝ) t).indicator (fun u => ∫⁻ p : Vec, MQ (((t, u), n), p)) u) :=
            funext fun n => (lintegral_indicator measurableSet_Ioo _).symm
          rw [heq]; exact hind.lintegral_prod_right'
        rw [lintegral_add_left hmZ_n, lintegral_const_mul _ hmQ_n, hMZ_cone.1 t, hMQ_cone.1 t]
      have hMZ_eq : (∫⁻ t in Icc a b, IZ_t t) = IZ a b := by
        apply setLIntegral_congr_fun measurableSet_Icc; intro t ht
        have htIcc : t ∈ Icc 0 T := hJ_sub ht
        apply setLIntegral_congr_fun measurableSet_Ioo; intro u hu
        have huIcc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans htIcc.2⟩
        apply lintegral_congr; intro n; apply lintegral_congr; intro p
        dsimp only [MZ, Z_cl, f_cl]
        rw [hclamp_eq htIcc, hclamp_eq huIcc]
      have hMQ_eq : (∫⁻ t in Icc a b, IQ_t t) = IQ a b := by
        apply setLIntegral_congr_fun measurableSet_Icc; intro t ht
        have htIcc : t ∈ Icc 0 T := hJ_sub ht
        apply setLIntegral_congr_fun measurableSet_Ioo; intro u hu
        have huIcc : u ∈ Icc 0 T := ⟨hu.1.le, hu.2.le.trans htIcc.2⟩
        apply lintegral_congr; intro n; apply lintegral_congr; intro p
        dsimp only [MQ, Z_cl, f_cl, E_cl, B_cl]
        rw [hclamp_eq htIcc, hclamp_eq huIcc]
      calc (∫⁻ t in Icc a b, e ‖Ur f E B Z t‖)
        _ = ∫⁻ t in Ioo 0 T ∩ Icc a b, e ‖Ur f E B Z t‖ := by
          rw [← restrict_inside_finite_prefix_loc hJ_sub]
        _ ≤ ∫⁻ t in Ioo 0 T ∩ Icc a b, (IZ_t t + e 16 * IQ_t t) :=
          setLIntegral_mono' (measurableSet_Ioo.inter measurableSet_Icc) hpt
        _ = ∫⁻ t in Icc a b, (IZ_t t + e 16 * IQ_t t) := by
          rw [← restrict_inside_finite_prefix_loc hJ_sub]
        _ = (∫⁻ t in Icc a b, IZ_t t) + e 16 * ∫⁻ t in Icc a b, IQ_t t := by
          rw [lintegral_add_left hMZ_cone.2, lintegral_const_mul _ hMQ_cone.2]
        _ = IZ a b + e 16 * IQ a b := by rw [hMZ_eq, hMQ_eq]
end
end OMA.UrSplitBridge
theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := OMA.UrSplitBridge.main_h1
