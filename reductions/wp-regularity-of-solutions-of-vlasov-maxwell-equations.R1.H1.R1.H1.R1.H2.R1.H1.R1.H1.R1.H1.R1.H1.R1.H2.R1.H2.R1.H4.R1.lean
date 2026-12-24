import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
def H1 : Prop := ∀(f:Density)(E B:Field)(T:ℝ)(Z:ℝ→Phase),0≤T→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let dot:=fun(g h:Vec)=>∑ m,g m*h m;let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
let Ur:=fun(f:Density)(E B:Field)(Z:ℝ→Phase) t=>∫ n,(∫ u in Ioo 0 t,∫ p,let y:=(Z t).1-(t-u) • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let d:=1-⟪n.1,u'⟫;let b:=fderiv ℝ v p (E (u,y)+cross u' (B (u,y)));let h:=(q p*d)⁻¹^2 • m+((t-u)/d^2) • (⟪n.1,b⟫ • m-d • b);f (u,y,p) • ((1-⟪n.1,l⟫) • h+⟪l,h⟫ • n.1)) ∂μ
ContDiffOn ℝ ∞ f (densitySlab T)→(∃ K:Set Phase,IsCompact K∧∀ t∈Icc 0 T,tsupport (fun z=>f (t,z))⊆K)→
ContDiffOn ℝ ∞ E (fieldSlab T)→ ContDiffOn ℝ ∞ B (fieldSlab T)→ ContinuousOn Z (Icc 0 T)→
let I4:=fun g a b=>∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,e (g (t-u) n.1 p (v (Z t).2) ((Z t).1-(t-u) • n.1) u) ∂volume ∂μ
let IZ:=I4 (fun _ n p l y u=>|f (u,y,p)| *‖(1-dot n l) • (n-v p)+dot l (n-v p) • n‖/((q p)^2*(1-dot n (v p))^2))
let IQ:=I4 (fun r n p l y u=>|f (u,y,p)| *(r*s (1-dot n l)/q p)*((‖E (u,y)+cross n (B (u,y))‖+|dot n (B (u,y))|)/(1-dot n (v p))+‖B (u,y)‖))
IntegrableOn (Ur f E B Z) (Ioo 0 T)∧∀ a b,0≤a→a≤b→b≤T→(∫⁻t in Icc a b,e ‖Ur f E B Z t‖)≤IZ a b+e 16*IQ a b
def H2 : Prop := ∀(f₀:Phase→ℝ)(E₀ H:ℝ),ContDiff ℝ ∞ f₀→ HasCompactSupport f₀→(∀ z,0≤f₀ z)→0≤E₀→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let dot:=fun(g h:Vec)=>∑ m,g m*h m;let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
∃ C≥(0:ℝ),∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→
∀(f:Density)(E B:Field)(T:ℝ)(G:Phase→ℝ→Phase)(Z:ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T;let L:=Real.log (2+P)
let ib:=fun u:ℝ→Vec=>∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (u t)∈Icc (2^n/8) (8*2^n))→‖u b-u a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n)
(∀ y,G y 0=y)→(∀ y,∀ t∈J,HasDerivWithinAt (G y) (v (G y t).2,E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))) J t)→
(∀ t∈J,Function.Surjective (G · t))→(∀ y,∀ t∈J,f (t,G y t)=f₀ y)→
ContDiffOn ℝ ∞ f (densitySlab T)→(∃ K:Set Phase,IsCompact K∧∀ t∈J,tsupport (fun z=>f (t,z))⊆K)→
ContDiffOn ℝ ∞ E (fieldSlab T)→ ContDiffOn ℝ ∞ B (fieldSlab T)→
(∀ t∈J,(∫⁻z:Phase,e (q z.2*f (t,z)))≤e E₀)→
ContinuousOn Z J→(∀ t∈J,HasDerivWithinAt (fun r=>(Z r).1) (v (Z t).2) J t)→
∀ a b I w:ℝ,0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
(∀ t∈J,∀ y:Phase,f (t,y)≠0→1024*q y.2≤P)→(∀ t∈Icc a b,q (Z t).2∈Icc (w/8) (8*w))→
ib (fun t=>(Z t).2)→(∀ y∈tsupport f₀,ib (fun t=>(G y t).2))→
(∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,(let l:=v (Z t).2;let y:=(Z t).1-(t-u) • n.1;e (|f (u,y,p)| *‖(1-dot n.1 l) • (n.1-v p)+dot l (n.1-v p) • n.1‖/((q p)^2*(1-dot n.1 (v p))^2))) ∂volume ∂μ)≤e (C*(P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w))

theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 f₀ E₀ H hf₀_sm hf₀_cp hf₀_nn hE₀ _sq q v dot μ e Ur
  obtain ⟨C, hC, h2⟩ := h2 f₀ E₀ H hf₀_sm hf₀_cp hf₀_nn hE₀
  refine ⟨C, hC, ?_⟩
  intro f E B T G Z hT hTH J hG0 hGode hGsur hGtr hf_sm hf_cp hE_sm hB_sm he1 hZ_cont hZ_ode I4 IZ IQ
  obtain ⟨hint, hsplit⟩ := h1 f E B T Z hT hf_sm hf_cp hE_sm hB_sm hZ_cont
  refine ⟨hint, hsplit, ?_⟩
  intro M A P hM hA hP hL a b I w ha hb hab hI hI1 hlen hw hwp hip L ib hcap hband hZ_ib hG_ib
  exact h2 M A P hM hA hP hL f E B T G Z hT hTH hG0 hGode hGsur hGtr hf_sm hf_cp hE_sm hB_sm he1 hZ_cont hZ_ode
    a b I w ha hb hab hI hI1 hlen hw hwp hip hcap hband hZ_ib hG_ib
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1
