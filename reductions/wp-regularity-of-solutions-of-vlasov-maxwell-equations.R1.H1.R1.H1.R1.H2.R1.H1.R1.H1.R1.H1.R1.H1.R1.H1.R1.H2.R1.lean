import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter
open scoped ContDiff ENNReal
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
(∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,(let l:=v (Z t).2;let y:=(Z t).1-(t-u) • n.1;let d:=1-dot n.1 (v p);let D:=1-dot n.1 l;if 4096*d≤D then e (|f (u,y,p)| *((t-u)*Real.sqrt D/q p)*‖B (u,y)‖) else 0) ∂volume ∂μ)≤e (C*Real.sqrt w*W)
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
I0 0≤I0 1+I0 2+e (C*Real.sqrt w*W)
def H4 : Prop := ∀(ι:Type)[Fintype ι](S:Plasma ι)(d:Datum ι),Admissible S d→
let q:=fun p:Vec=>Real.sqrt (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p
let k:=fun i=>S.charge i/(S.mass i*S.c^2);let w:=fun j=>S.charge j/S.ε₀
let f:=fun i (z:Phase)=>(S.mass i*S.c)^3*d.f₀ i (z.1,(S.mass i*S.c) • z.2)
let dot:=fun (g h:Vec)=>∑ m,g m*h m;let μ:=(volume:Measure Vec).toSphere;let e:=ENNReal.ofReal
∀ H:ℝ,∃ C≥(0:ℝ),∀(s:Solution ι)(T:ℝ)(G:ι→Phase→ℝ→Phase),0≤T→T≤H→
let J:=Icc 0 T;let F:=fun t (z:Phase)=>s.E (t,z.1)+cross (v z.2) (s.B (t,z.1))
let B':=fun j p=>k j • s.B p
let gf:=fun j u y n=>‖k j • s.E (u,y)+cross n (B' j (u,y))‖+|dot n (B' j (u,y))|
(∀ i z,G i z 0=z)→(∀ i z,∀ t∈J,HasDerivWithinAt (G i z) (v (G i z t).2,k i • F t (G i z t)) J t)→
(∀ i,∀ t∈J,Function.Surjective (G i · t))→(∀ i z,∀ t∈J,s.f i (t,G i z t)=f i z)→
(∀ i,ContDiffOn ℝ ∞ (s.f i) (densitySlab T))→(∃ K:Set Phase,IsCompact K∧∀ i,∀ t∈J,tsupport (fun z=>s.f i (t,z))⊆K)→
(∀ g∈({s.E,s.B}:Set Field),ContDiffOn ℝ ∞ g (fieldSlab T)∧∃ h:ℝ→Lp Vec 2 volume,ContinuousOn h J∧∀ t∈J,(h t:Vec→Vec)=ᵐ[volume] fun x=>g (t,x))→
(∀ x,s.E (0,x)=d.E₀ x∧s.B (0,x)=S.c • d.B₀ x)→
(∀ t∈Ico 0 T,∀ x,derivWithin (fun r=>s.E (r,x)) (Ici 0) t-curl (fun y=>s.B (t,y)) x= -(∑ i,w i • ∫ p:Vec,s.f i (t,x,p) • v p)∧derivWithin (fun r=>s.B (r,x)) (Ici 0) t+curl (fun y=>s.E (t,y)) x=0)→
(∀ j,∀ t∈J,(∫⁻z:Phase,e (q z.2*s.f j (t,z)))≤e C∧(∫⁻x:Vec,e (‖B' j (t,x)‖^2))≤e (2*C)∧∀ x:Vec,(∫⁻r in Icc 0 t,∫⁻n,e ((t-r)^2*(gf j r (x-(t-r) • n.1) n.1)^2) ∂μ)≤e (4*C))∧
∀ i z a b,0≤a→a≤b→b≤T→
let I4:=fun g=>∫⁻t in Icc a b,∫⁻u in Ioo 0 t,∫⁻n,∫⁻p:Vec,e (g u n.1 p (v (G i z t).2) ((G i z t).1-(t-u) • n.1) (t-u)) ∂volume ∂μ
let c:=fun j=>e |k i*w j/(4*Real.pi)|
let Z:=∑ j,c j*I4 (fun u n p l y _=>|s.f j (u,y,p)| *‖(1-dot n l) • (n-v p)+dot l (n-v p) • n‖/((q p)^2*(1-dot n (v p))^2))
let Q:=∑ j,c j*e 16*I4 (fun u n p l y r=>|s.f j (u,y,p)| *(r*Real.sqrt (1-dot n l)/q p)*(gf j u y n/(1-dot n (v p))+‖B' j (u,y)‖))
(∫⁻t in Icc a b,e ‖k i • F t (G i z t)‖)≤Z+Q+e (C*(b-a))
lemma cross_smul_right_local (a b : Vec) (r : ℝ) : cross a (r • b) = r • cross a b := by
  ext m; fin_cases m <;> simp [cross] <;> ring
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro h1 h2 h3 h4 ι _ S d hd q v k f H
  have hf_sm : ∀ j, ContDiff ℝ ∞ (f j) := fun j =>
    contDiff_const.mul ((hd.1 j).1.comp (contDiff_fst.prodMk (contDiff_snd.const_smul (S.mass j*S.c))))
  have hf_cp : ∀ j, HasCompactSupport (f j) := by
    intro j
    let m := S.mass j * S.c
    have hm0 : m ≠ 0 := mul_ne_zero (S.mass_pos j).ne' S.c_pos.ne'
    let K₀ := tsupport (d.f₀ j)
    have hK₀ : IsCompact K₀ := (hd.1 j).2.1
    let Ψ : Phase → Phase := fun z => (z.1, m⁻¹ • z.2)
    refine HasCompactSupport.intro (hK₀.image (continuous_fst.prodMk (continuous_snd.const_smul m⁻¹))) fun z hz => ?_
    have hnot : (z.1, m • z.2) ∉ K₀ := fun hmem => hz ⟨(z.1, m • z.2), hmem, Prod.ext rfl (inv_smul_smul₀ hm0 z.2)⟩
    change (S.mass j * S.c) ^ 3 * d.f₀ j (z.1, m • z.2) = 0
    rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  have hf_nn : ∀ j z, 0 ≤ f j z := fun j z =>
    mul_nonneg (pow_nonneg (mul_nonneg (S.mass_pos j).le S.c_pos.le) 3) ((hd.1 j).2.2 _)
  obtain ⟨C₄, hC₄, h4⟩ := h4 ι S d hd H
  choose C₁ hC₁ h1 using fun j : ι => h1 (f j) C₄ H (hf_sm j) (hf_cp j) (hf_nn j) hC₄
  choose C₂ hC₂ h2 using fun j : ι => h2 (f j) C₄ H (hf_sm j) (hf_cp j) (hf_nn j) hC₄
  choose C₃ hC₃ h3 using fun j : ι => h3 (f j) C₄ H (hf_sm j) (hf_cp j) (hf_nn j) hC₄
  let C : ℝ := C₄ + ∑ i' : ι, ∑ j : ι, |k i' * (S.charge j / S.ε₀) / (4 * Real.pi)| * 16 * (C₁ j + C₂ j + C₃ j)
  have hC_nn : 0 ≤ C := add_nonneg hC₄ (Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (abs_nonneg _) (by norm_num)) (add_nonneg (add_nonneg (hC₁ j) (hC₂ j)) (hC₃ j)))
  refine ⟨C, hC_nn, ?_⟩
  intro M A P hM hA hP hL s T G hT hTH J F h₀ hode sur tr hf hc he hi hm
    i z a b I w hz ha hb hab hI hI1 hlen hw hwp hip V L cap band boot B e Z U N
  obtain ⟨henergy, hsplit⟩ := h4 s T G hT hTH h₀ hode sur tr hf hc he hi hm
  have hkr := hsplit i z a b ha hab hb
  obtain ⟨hE_inf, _⟩ := he s.E (by simp)
  obtain ⟨hB_inf, _⟩ := he s.B (by simp)
  obtain ⟨K_c, hK_c, hK_sub⟩ := hc
  have hB_nn : 0 ≤ B := by dsimp [B, L]; positivity
  have hsw : 1 ≤ Real.sqrt w := by simpa using Real.sqrt_le_sqrt hw
  have hIs : I ≤ Real.sqrt I := by nlinarith [Real.sq_sqrt hI.le, Real.sqrt_nonneg I]
  have hIB : I ≤ B := hIs.trans ((le_mul_of_one_le_left (Real.sqrt_nonneg I) hP).trans
    (show P * Real.sqrt I ≤ B from le_add_of_nonneg_right (by positivity)))
  have hba_bound : b - a ≤ Real.sqrt w * B := hlen.trans (hIB.trans (by nlinarith))
  have hZ_cont : ContinuousOn (G i z) J := fun t ht => (hode i z t ht).continuousWithinAt
  have hZ_ode : ∀ t ∈ J, HasDerivWithinAt (fun r => (G i z r).1) (v (G i z t).2) J t :=
    fun t ht => (hode i z t ht).fst
  have hsrc_j : ∀ j : ι,
      (∫⁻ t in Icc a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, ∫⁻ p : Vec,
        e (|s.f j (u, (G i z t).1 - (t - u) • n.1, p)| *
          ((t - u) * Real.sqrt (1 - (∑ m, n.1 m * v (G i z t).2 m)) / q p) *
          ((‖k j • s.E (u, (G i z t).1 - (t - u) • n.1) + cross n.1 (k j • s.B (u, (G i z t).1 - (t - u) • n.1))‖ +
            |∑ m, n.1 m * (k j • s.B (u, (G i z t).1 - (t - u) • n.1)) m|) /
            (1 - (∑ m, n.1 m * v p m)) + ‖k j • s.B (u, (G i z t).1 - (t - u) • n.1)‖))
        ∂volume ∂(volume : Measure Vec).toSphere) ≤
      e ((C₁ j + C₂ j + C₃ j) * Real.sqrt w * B) := by
    intro j
    have hode_j : ∀ y, ∀ t ∈ J, HasDerivWithinAt (G j y)
        (v (G j y t).2, k j • s.E (t, (G j y t).1) + cross (v (G j y t).2) (k j • s.B (t, (G j y t).1))) J t := by
      intro y t ht
      have ho := hode j y t ht
      rwa [show k j • F t (G j y t) = k j • s.E (t, (G j y t).1) + cross (v (G j y t).2) (k j • s.B (t, (G j y t).1))
        by dsimp [F]; rw [smul_add, cross_smul_right_local]] at ho
    have hEj_sm : ContDiffOn ℝ ∞ (fun p => k j • s.E p) (fieldSlab T) := hE_inf.const_smul (k j)
    have hBj_sm : ContDiffOn ℝ ∞ (fun p => k j • s.B p) (fieldSlab T) := hB_inf.const_smul (k j)
    have he1 : ∀ t ∈ J, (∫⁻ z : Phase, e (q z.2 * s.f j (t, z))) ≤ e C₄ := fun t ht => (henergy j t ht).1
    have he2 : ∀ t ∈ J, (∫⁻ x : Vec, e (‖k j • s.B (t, x)‖ ^ 2)) ≤ e (2 * C₄) := fun t ht => (henergy j t ht).2.1
    have he3 : ∀ t ∈ J, ∀ x : Vec, (∫⁻ r in Icc 0 t, ∫⁻ n,
        e ((t - r) ^ 2 * (‖k j • s.E (r, x - (t - r) • n.1) + cross n.1 (k j • s.B (r, x - (t - r) • n.1))‖ +
          |∑ m, n.1 m * (k j • s.B (r, x - (t - r) • n.1)) m|) ^ 2)
        ∂(volume : Measure Vec).toSphere) ≤ e (4 * C₄) := fun t ht => (henergy j t ht).2.2
    have hb1 := h1 j M A P hM hA hP hL (s.f j) (fun p => k j • s.E p) (fun p => k j • s.B p) T (G j) (G i z)
      hT hTH (h₀ j) hode_j (sur j) (tr j) (hf j) ⟨K_c, hK_c, hK_sub j⟩ hEj_sm hBj_sm he1 he3 he2 hZ_cont hZ_ode
      a b I w ha hb hab hI hI1 hlen hw hwp hip (cap j) band (boot i z hz) (boot j)
    have hb2 := h2 j M A P hM hA hP hL (s.f j) (fun p => k j • s.E p) (fun p => k j • s.B p) T (G j) (G i z)
      hT hTH (h₀ j) hode_j (sur j) (tr j) (hf j) ⟨K_c, hK_c, hK_sub j⟩ hEj_sm hBj_sm he1 he3 he2 hZ_cont hZ_ode
      a b I w ha hb hab hI hI1 hlen hw hwp hip (cap j) band (boot i z hz) (boot j)
    have hb3 := h3 j M A P hM hA hP hL (s.f j) (fun p => k j • s.E p) (fun p => k j • s.B p) T (G j) (G i z)
      hT hTH (h₀ j) hode_j (sur j) (tr j) (hf j) ⟨K_c, hK_c, hK_sub j⟩ hEj_sm hBj_sm he1 he3 he2 hZ_cont hZ_ode
      a b I w ha hb hab hI hI1 hlen hw hwp hip (cap j) band (boot i z hz) (boot j)
    apply (hb3.trans (add_le_add (add_le_add hb1 hb2) le_rfl)).trans_eq
    dsimp only [e]
    rw [← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (hC₁ j) (Real.sqrt_nonneg w)) hB_nn)
          (mul_nonneg (mul_nonneg (hC₂ j) (Real.sqrt_nonneg w)) hB_nn),
        ← ENNReal.ofReal_add (by have := hC₁ j; have := hC₂ j; positivity)
          (mul_nonneg (mul_nonneg (hC₃ j) (Real.sqrt_nonneg w)) hB_nn)]
    congr 1; ring
  apply hkr.trans
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have hQ_le : (∑ j : ι, e |k i * (S.charge j / S.ε₀) / (4 * Real.pi)| * e 16 *
      ∫⁻ t in Icc a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, ∫⁻ p : Vec,
        e (|s.f j (u, (G i z t).1 - (t - u) • n.1, p)| *
          ((t - u) * Real.sqrt (1 - (∑ m, n.1 m * v (G i z t).2 m)) / q p) *
          ((‖k j • s.E (u, (G i z t).1 - (t - u) • n.1) + cross n.1 (k j • s.B (u, (G i z t).1 - (t - u) • n.1))‖ +
            |∑ m, n.1 m * (k j • s.B (u, (G i z t).1 - (t - u) • n.1)) m|) /
            (1 - (∑ m, n.1 m * v p m)) + ‖k j • s.B (u, (G i z t).1 - (t - u) • n.1)‖))
        ∂volume ∂(volume : Measure Vec).toSphere) ≤
      e ((∑ j : ι, |k i * (S.charge j / S.ε₀) / (4 * Real.pi)| * 16 * (C₁ j + C₂ j + C₃ j)) * Real.sqrt w * B) := by
    calc _ ≤ ∑ j : ι, e |k i * (S.charge j / S.ε₀) / (4 * Real.pi)| * e 16 *
          e ((C₁ j + C₂ j + C₃ j) * Real.sqrt w * B) :=
        Finset.sum_le_sum fun j _ => mul_le_mul' le_rfl (hsrc_j j)
      _ = ∑ j : ι, ENNReal.ofReal (|k i * (S.charge j / S.ε₀) / (4 * Real.pi)| * 16 * (C₁ j + C₂ j + C₃ j) * Real.sqrt w * B) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [e]
        rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      _ = e ((∑ j : ι, |k i * (S.charge j / S.ε₀) / (4 * Real.pi)| * 16 * (C₁ j + C₂ j + C₃ j)) * Real.sqrt w * B) := by
        dsimp only [e]
        rw [Finset.sum_mul, Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (by norm_num))
            (add_nonneg (add_nonneg (hC₁ j) (hC₂ j)) (hC₃ j))) (Real.sqrt_nonneg w)) hB_nn]
  have hdat_le : e (C₄ * (b - a)) ≤ e (C₄ * Real.sqrt w * B) := by
    dsimp only [e]
    apply ENNReal.ofReal_le_ofReal
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hba_bound hC₄
  apply (add_le_add hQ_le hdat_le).trans
  dsimp only [e, C]
  have hsum_nn : 0 ≤ (∑ j : ι, |k i * (S.charge j / S.ε₀) / (4 * Real.pi)| * 16 * (C₁ j + C₂ j + C₃ j)) * Real.sqrt w * B :=
    mul_nonneg (mul_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (abs_nonneg _) (by norm_num))
      (add_nonneg (add_nonneg (hC₁ j) (hC₂ j)) (hC₃ j))) (Real.sqrt_nonneg w)) hB_nn
  rw [← ENNReal.ofReal_add hsum_nn (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hi_le : (∑ j : ι, |k i * (S.charge j / S.ε₀) / (4 * Real.pi)| * 16 * (C₁ j + C₂ j + C₃ j)) ≤
      ∑ i' : ι, ∑ j : ι, |k i' * (S.charge j / S.ε₀) / (4 * Real.pi)| * 16 * (C₁ j + C₂ j + C₃ j) :=
    Finset.single_le_sum
      (f := fun i' => ∑ j : ι, |k i' * (S.charge j / S.ε₀) / (4 * Real.pi)| * 16 * (C₁ j + C₂ j + C₃ j))
      (fun i' _ => Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (abs_nonneg _) (by norm_num))
        (add_nonneg (add_nonneg (hC₁ j) (hC₂ j)) (hC₃ j)))
      (Finset.mem_univ i)
  nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi_le (Real.sqrt_nonneg w)) hB_nn]
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
