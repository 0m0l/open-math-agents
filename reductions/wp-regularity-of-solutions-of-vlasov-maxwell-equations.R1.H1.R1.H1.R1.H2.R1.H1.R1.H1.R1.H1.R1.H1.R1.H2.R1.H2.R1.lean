import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter Function
open scoped ContDiff ENNReal RealInnerProductSpace
noncomputable section
def H1 : Prop := ∀(f₀:Phase→ℝ)(E₀ H:ℝ),ContDiff ℝ ∞ f₀→ HasCompactSupport f₀→(∀ z,0≤f₀ z)→0≤E₀→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let dot:=fun (g h:Vec)=>∑ m,g m*h m;let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
∃ C≥(0:ℝ),∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→
∀(f:Density)(E B:Field)(T:ℝ)(G:Phase→ℝ→Phase)(Z:ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T;let L:=Real.log (2+P)
let ib:=(fun (u:ℝ→Vec)=>∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (u t)∈Icc (2^n/8) (8*2^n))→‖u b-u a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))
(∀ y,G y 0=y)→(∀ y,∀ t∈J,HasDerivWithinAt (G y) (v (G y t).2,E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))) J t)→
(∀ t∈J,Function.Surjective (G · t))→(∀ y,∀ t∈J,f (t,G y t)=f₀ y)→
ContDiffOn ℝ ∞ f (densitySlab T)→(∃ K:Set Phase,IsCompact K∧∀ t∈J,tsupport (fun z=>f (t,z))⊆K)→
ContDiffOn ℝ ∞ E (fieldSlab T)→ ContDiffOn ℝ ∞ B (fieldSlab T)→
(∀ t∈J,(∫⁻z:Phase,e (q z.2*f (t,z)))≤e E₀)→
(∀ t∈J,∀ x:Vec,(∫⁻r in Icc 0 t,∫⁻n,e ((t-r)^2*(‖E (r,x-(t-r) • n.1)+cross n.1 (B (r,x-(t-r) • n.1))‖+|dot n.1 (B (r,x-(t-r) • n.1))|)^2) ∂μ)≤e (4*E₀))→
(∀ t∈J,(∫⁻x:Vec,e (‖B (t,x)‖^2))≤e (2*E₀))→
ContinuousOn Z J→(∀ t∈J,HasDerivWithinAt (fun r=>(Z r).1) (v (Z t).2) J t)→
∀ a b I w:ℝ,0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
(∀ t∈J,∀ y:Phase,f (t,y)≠0→1024*q y.2≤P)→(∀ t∈Icc a b,q (Z t).2∈Icc (w/8) (8*w))→
ib (fun t=>(Z t).2)→(∀ y∈tsupport f₀,ib (fun t=>(G y t).2))→
let W:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
(∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,(let l:=v (Z t).2;let y:=(Z t).1-(t-u) • n.1;let d:=1-dot n.1 (v p);let D:=1-dot n.1 l;if 4096*d≤D then e (|f (u,y,p)| *((t-u)*Real.sqrt D/q p)*((‖E (u,y)+cross n.1 (B (u,y))‖+|dot n.1 (B (u,y))|)/d)) else 0) ∂volume ∂μ)≤e (C*Real.sqrt w*W)
def H2 : Prop := ∀(f₀:Phase→ℝ)(E₀ H:ℝ),ContDiff ℝ ∞ f₀→ HasCompactSupport f₀→(∀ z,0≤f₀ z)→0≤E₀→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let dot:=fun (g h:Vec)=>∑ m,g m*h m;let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
∃ C≥(0:ℝ),∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→
∀(f:Density)(E B:Field)(T:ℝ)(G:Phase→ℝ→Phase)(Z:ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T;let L:=Real.log (2+P)
let ib:=(fun (u:ℝ→Vec)=>∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (u t)∈Icc (2^n/8) (8*2^n))→‖u b-u a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))
(∀ y,G y 0=y)→(∀ y,∀ t∈J,HasDerivWithinAt (G y) (v (G y t).2,E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))) J t)→
(∀ t∈J,Function.Surjective (G · t))→(∀ y,∀ t∈J,f (t,G y t)=f₀ y)→
ContDiffOn ℝ ∞ f (densitySlab T)→(∃ K:Set Phase,IsCompact K∧∀ t∈J,tsupport (fun z=>f (t,z))⊆K)→
ContDiffOn ℝ ∞ E (fieldSlab T)→ ContDiffOn ℝ ∞ B (fieldSlab T)→
(∀ t∈J,(∫⁻z:Phase,e (q z.2*f (t,z)))≤e E₀)→
(∀ t∈J,∀ x:Vec,(∫⁻r in Icc 0 t,∫⁻n,e ((t-r)^2*(‖E (r,x-(t-r) • n.1)+cross n.1 (B (r,x-(t-r) • n.1))‖+|dot n.1 (B (r,x-(t-r) • n.1))|)^2) ∂μ)≤e (4*E₀))→
(∀ t∈J,(∫⁻x:Vec,e (‖B (t,x)‖^2))≤e (2*E₀))→
ContinuousOn Z J→(∀ t∈J,HasDerivWithinAt (fun r=>(Z r).1) (v (Z t).2) J t)→
∀ a b I w:ℝ,0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
(∀ t∈J,∀ y:Phase,f (t,y)≠0→1024*q y.2≤P)→(∀ t∈Icc a b,q (Z t).2∈Icc (w/8) (8*w))→
ib (fun t=>(Z t).2)→(∀ y∈tsupport f₀,ib (fun t=>(G y t).2))→
let W:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
(∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,(let l:=v (Z t).2;let y:=(Z t).1-(t-u) • n.1;let d:=1-dot n.1 (v p);let D:=1-dot n.1 l;if 4096*d≤D then e (|f (u,y,p)| *((t-u)*Real.sqrt D/q p)*‖B (u,y)‖) else 0) ∂volume ∂μ)≤e (C*W)
def H3 : Prop := ∀(f₀:Phase→ℝ)(E₀ H:ℝ),ContDiff ℝ ∞ f₀→ HasCompactSupport f₀→(∀ z,0≤f₀ z)→0≤E₀→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let dot:=fun (g h:Vec)=>∑ m,g m*h m;let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
∃ C≥(0:ℝ),∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→
∀(f:Density)(E B:Field)(T:ℝ)(G:Phase→ℝ→Phase)(Z:ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T;let L:=Real.log (2+P)
let ib:=(fun (u:ℝ→Vec)=>∀(n:ℕ) a b,0≤a→a≤b→b≤T→(∀ t∈Icc a b,q (u t)∈Icc (2^n/8) (8*2^n))→‖u b-u a‖≤M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/2^n))
(∀ y,G y 0=y)→(∀ y,∀ t∈J,HasDerivWithinAt (G y) (v (G y t).2,E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))) J t)→
(∀ t∈J,Function.Surjective (G · t))→(∀ y,∀ t∈J,f (t,G y t)=f₀ y)→
ContDiffOn ℝ ∞ f (densitySlab T)→(∃ K:Set Phase,IsCompact K∧∀ t∈J,tsupport (fun z=>f (t,z))⊆K)→
ContDiffOn ℝ ∞ E (fieldSlab T)→ ContDiffOn ℝ ∞ B (fieldSlab T)→
(∀ t∈J,(∫⁻z:Phase,e (q z.2*f (t,z)))≤e E₀)→
(∀ t∈J,∀ x:Vec,(∫⁻r in Icc 0 t,∫⁻n,e ((t-r)^2*(‖E (r,x-(t-r) • n.1)+cross n.1 (B (r,x-(t-r) • n.1))‖+|dot n.1 (B (r,x-(t-r) • n.1))|)^2) ∂μ)≤e (4*E₀))→
(∀ t∈J,(∫⁻x:Vec,e (‖B (t,x)‖^2))≤e (2*E₀))→
ContinuousOn Z J→(∀ t∈J,HasDerivWithinAt (fun r=>(Z r).1) (v (Z t).2) J t)→
∀ a b I w:ℝ,0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
(∀ t∈J,∀ y:Phase,f (t,y)≠0→1024*q y.2≤P)→(∀ t∈Icc a b,q (Z t).2∈Icc (w/8) (8*w))→
ib (fun t=>(Z t).2)→(∀ y∈tsupport f₀,ib (fun t=>(G y t).2))→
let W:=P*Real.sqrt I+(M+Real.sqrt A)*I*P^2*L/w
let I0:=fun m:ℕ=>∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,(let l:=v (Z t).2;let y:=(Z t).1-(t-u) • n.1;let g:=‖E (u,y)+cross n.1 (B (u,y))‖+|dot n.1 (B (u,y))|;let d:=1-dot n.1 (v p);let D:=1-dot n.1 l;let w₀:=|f (u,y,p)| *((t-u)*Real.sqrt D/q p);if m=0 then e (w₀*(g/d+‖B (u,y)‖)) else if 4096*d≤D then (if m=1 then e (w₀*(g/d)) else e (w₀*‖B (u,y)‖)) else 0) ∂volume ∂μ
I0 0≤I0 1+I0 2+e (C*W)
def H4 : Prop := ∀(f₀:Phase→ℝ)(E₀ H:ℝ),ContDiff ℝ ∞ f₀→ HasCompactSupport f₀→0≤f₀→0≤E₀→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let dot:=fun(g h:Vec)=>∑ m,g m*h m;let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
let Ur:=fun(f:Density)(E B:Field)(Z:ℝ→Phase) t=>∫ n,(∫ u in Ioo 0 t,∫ p,let y:=(Z t).1-(t-u) • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let d:=1-⟪n.1,u'⟫;let b:=fderiv ℝ v p (E (u,y)+cross u' (B (u,y)));let h:=(q p*d)⁻¹^2 • m+((t-u)/d^2) • (⟪n.1,b⟫ • m-d • b);f (u,y,p) • ((1-⟪n.1,l⟫) • h+⟪l,h⟫ • n.1)) ∂μ
∃ C≥(0:ℝ),∀(f:Density)(E B:Field) T (G:Phase→ℝ→Phase)(Z:ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T
(∀ y,G y 0=y)→(∀ y,∀ t∈J,HasDerivWithinAt (G y) (v (G y t).2,E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))) J t)→
(∀ t∈J,Surjective (G · t))→(∀ y,∀ t∈J,f (t,G y t)=f₀ y)→
ContDiffOn ℝ ∞ f (densitySlab T)→(∃ K,IsCompact K∧∀ t∈J,tsupport (f∘Prod.mk t)⊆K)→
ContDiffOn ℝ ∞ E (fieldSlab T)→ ContDiffOn ℝ ∞ B (fieldSlab T)→
(∀ t∈J,(∫⁻z,e (q z.2*f (t,z)))≤e E₀)→
ContinuousOn Z J→(∀ t∈J,HasDerivWithinAt (fun r=>(Z r).1) (v (Z t).2) J t)→
let I4:=fun g a b=>∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,e (g (t-u) n.1 p (v (Z t).2) ((Z t).1-(t-u) • n.1) u) ∂volume ∂μ
let IZ:=I4 (fun _ n p l y u=>|f (u,y,p)| *‖(1-dot n l) • (n-v p)+dot l (n-v p) • n‖/((q p)^2*(1-dot n (v p))^2))
let IQ:=I4 (fun r n p l y u=>|f (u,y,p)| *(r*s (1-dot n l)/q p)*((‖E (u,y)+cross n (B (u,y))‖+|dot n (B (u,y))|)/(1-dot n (v p))+‖B (u,y)‖))
IntegrableOn (Ur f E B Z) (Ioo 0 T)∧(∀ a b,0≤a→a≤b→b≤T→(∫⁻t in Icc a b,e ‖Ur f E B Z t‖)≤IZ a b+e 16*IQ a b)∧
∀ M A P:ℝ,1≤M→1≤A→1≤P→1≤Real.log (2+P)→∀ a b I w:ℝ,0≤a→b≤T→a≤b→0<I→I≤1→b-a≤I→1≤w→w≤P→I≤(w/P)^2→
let L:=Real.log (2+P);let ib:=fun u:ℝ→Vec=>∀(n:ℕ) c d,0≤c→c≤d→d≤T→(∀ t∈Icc c d,q (u t)∈Icc (2^n/8) (8*2^n))→‖u d-u c‖≤M*P*s (d-c)+A*(d-c)*(P^2*L/2^n)
(∀ t∈J,∀ y,f (t,y)≠0→1024*q y.2≤P)→(∀ t∈Icc a b,q (Z t).2∈Icc (w/8) (8*w))→
ib (Prod.snd∘Z)→(∀ y∈tsupport f₀,ib (Prod.snd∘G y))→
IZ a b≤e (C*(P*s I+(M+s A)*I*P^2*L/w))

lemma dot_eq_inner_local (a b : Vec) : (∑ m : Fin 3, a m * b m) = ⟪a, b⟫ := by
  simp [PiLp.inner_apply, mul_comm]

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  intro h1 h2 h3 h4 f₀ E₀ H hf₀_sm hf₀_cp hf₀_nn hE₀ _sq q v μ e bd Ur
  obtain ⟨C₁, hC₁, h1⟩ := h1 f₀ E₀ H hf₀_sm hf₀_cp hf₀_nn hE₀
  obtain ⟨C₂, hC₂, h2⟩ := h2 f₀ E₀ H hf₀_sm hf₀_cp hf₀_nn hE₀
  obtain ⟨C₃, hC₃, h3⟩ := h3 f₀ E₀ H hf₀_sm hf₀_cp hf₀_nn hE₀
  obtain ⟨C₄, hC₄, h4⟩ := h4 f₀ E₀ H hf₀_sm hf₀_cp hf₀_nn hE₀
  let C : ℝ := C₄ + 16 * (C₁ + C₂ + C₃)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  intro M A P hM hA hP hL f E B T G Z hT hTH J L ib hflow hf_sm hEB_sm hsur hcp henergy hZ_cont hZ_pos
  have hG0 : ∀ y, G y 0 = y := fun y => (hflow y).1
  have hGtr : ∀ y, ∀ t ∈ J, f (t, G y t) = f₀ y := fun y t ht => ((hflow y).2 t ht).1
  have hGode : ∀ y, ∀ t ∈ J, HasDerivWithinAt (G y) (v (G y t).2, E (t, (G y t).1) + cross (v (G y t).2) (B (t, (G y t).1))) J t :=
    fun y t ht => ((hflow y).2 t ht).2
  have hf_ds : ContDiffOn ℝ ∞ f (densitySlab T) := hf_sm.mono fun p hp => ⟨hp, mem_univ _⟩
  have hEB_fs : ContDiffOn ℝ ∞ (fun x => (E x, B x)) (fieldSlab T) := hEB_sm.mono fun p hp => ⟨hp, mem_univ _⟩
  have hE_fs : ContDiffOn ℝ ∞ E (fieldSlab T) := contDiff_fst.contDiffOn.comp hEB_fs (fun _ _ => mem_univ _)
  have hB_fs : ContDiffOn ℝ ∞ B (fieldSlab T) := contDiff_snd.contDiffOn.comp hEB_fs (fun _ _ => mem_univ _)
  have hcp' : ∃ K : Set Phase, IsCompact K ∧ ∀ t ∈ J, tsupport (fun z => f (t, z)) ⊆ K := hcp
  have he1 : ∀ t ∈ J, (∫⁻ z : Phase, e (q z.2 * f (t, z))) ≤ e E₀ := fun t ht => (henergy t ht).1
  have he2 : ∀ t ∈ J, (∫⁻ x : Vec, e (‖B (t, x)‖ ^ 2)) ≤ e (2 * E₀) := fun t ht => (henergy t ht).2.1
  have he3 : ∀ t ∈ J, ∀ x : Vec, (∫⁻ r in Icc 0 t, ∫⁻ n,
      e ((t - r) ^ 2 * (‖E (r, x - (t - r) • n.1) + cross n.1 (B (r, x - (t - r) • n.1))‖ +
        |∑ m, n.1 m * B (r, x - (t - r) • n.1) m|) ^ 2) ∂μ) ≤ e (4 * E₀) := by
    intro t ht x
    simp_rw [dot_eq_inner_local]
    exact (henergy t ht).2.2 x
  obtain ⟨hUr_int, hUr_split, hIZ_bnd⟩ :=
    h4 f E B T G Z hT hTH hG0 hGode hsur hGtr hf_ds hcp' hE_fs hB_fs he1 hZ_cont hZ_pos
  refine ⟨hUr_int, ?_⟩
  intro a b I w hab_J hab hI_mem hlen hw_mem hcap hband hZ_ib hG_ib
  have ha : 0 ≤ a := (hab_J (left_mem_Icc.mpr hab)).1
  have hb : b ≤ T := (hab_J (right_mem_Icc.mpr hab)).2
  have hI : 0 < I := hI_mem.1
  have hI1 : I ≤ 1 := hI_mem.2.trans (min_le_left _ _)
  have hip : I ≤ (w / P) ^ 2 := hI_mem.2.trans (min_le_right _ _)
  have hw : 1 ≤ w := hw_mem.1
  have hwp : w ≤ P := hw_mem.2
  have hZ_ib' : ∀ (n : ℕ) c d, 0 ≤ c → c ≤ d → d ≤ T →
      (∀ t ∈ Icc c d, q (Z t).2 ∈ Icc (2 ^ n / 8) (8 * 2 ^ n)) →
        ‖(Z d).2 - (Z c).2‖ ≤ M * P * Real.sqrt (d - c) + A * (d - c) * (P ^ 2 * L / 2 ^ n) :=
    fun n c d hc0 hcd hdT hbd => hZ_ib n c d (Icc_subset_Icc hc0 hdT) hcd hbd
  have hG_ib' : ∀ y ∈ tsupport f₀, ∀ (n : ℕ) c d, 0 ≤ c → c ≤ d → d ≤ T →
      (∀ t ∈ Icc c d, q (G y t).2 ∈ Icc (2 ^ n / 8) (8 * 2 ^ n)) →
        ‖(G y d).2 - (G y c).2‖ ≤ M * P * Real.sqrt (d - c) + A * (d - c) * (P ^ 2 * L / 2 ^ n) :=
    fun y hy n c d hc0 hcd hdT hbd => hG_ib y hy n c d (Icc_subset_Icc hc0 hdT) hcd hbd
  let W := P * Real.sqrt I + (M + Real.sqrt A) * I * P ^ 2 * L / w
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hw0 : 0 ≤ w := zero_le_one.trans hw
  have hW_nn : 0 ≤ W := by dsimp [W]; positivity
  have hsw : 1 ≤ Real.sqrt w := Real.one_le_sqrt.mpr hw
  have hbZ := hIZ_bnd M A P hM hA hP hL a b I w ha hb hab hI hI1 hlen hw hwp hip hcap hband hZ_ib' hG_ib'
  have hb1 := h1 M A P hM hA hP hL f E B T G Z hT hTH hG0 hGode hsur hGtr hf_ds hcp' hE_fs hB_fs
    he1 he3 he2 hZ_cont hZ_pos a b I w ha hb hab hI hI1 hlen hw hwp hip hcap hband hZ_ib' hG_ib'
  have hb2 := h2 M A P hM hA hP hL f E B T G Z hT hTH hG0 hGode hsur hGtr hf_ds hcp' hE_fs hB_fs
    he1 he3 he2 hZ_cont hZ_pos a b I w ha hb hab hI hI1 hlen hw hwp hip hcap hband hZ_ib' hG_ib'
  have hb3 := h3 M A P hM hA hP hL f E B T G Z hT hTH hG0 hGode hsur hGtr hf_ds hcp' hE_fs hB_fs
    he1 he3 he2 hZ_cont hZ_pos a b I w ha hb hab hI hI1 hlen hw hwp hip hcap hband hZ_ib' hG_ib'
  have hbZ_w : e (C₄ * W) ≤ e (C₄ * Real.sqrt w * W) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₄ hsw) hW_nn)
  have hb2_w : e (C₂ * W) ≤ e (C₂ * Real.sqrt w * W) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₂ hsw) hW_nn)
  have hb3_w : e (C₃ * W) ≤ e (C₃ * Real.sqrt w * W) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC₃ hsw) hW_nn)
  have hIQ_step := hb3.trans (add_le_add (add_le_add hb1 (hb2.trans hb2_w)) hb3_w)
  have hIQ_eq : e (C₁ * Real.sqrt w * (P * Real.sqrt I + (M + Real.sqrt A) * I * P ^ 2 * Real.log (2 + P) / w)) +
      e (C₂ * Real.sqrt w * W) + e (C₃ * Real.sqrt w * W) = e ((C₁ + C₂ + C₃) * Real.sqrt w * W) := by
    dsimp only [e, W, L]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hIQ_le := hIQ_step.trans_eq hIQ_eq
  refine (hUr_split a b ha hab hb).trans ?_
  refine (add_le_add (hbZ.trans hbZ_w) (mul_le_mul' le_rfl hIQ_le)).trans_eq ?_
  dsimp only [e, C, W, L, _sq]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 16),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
