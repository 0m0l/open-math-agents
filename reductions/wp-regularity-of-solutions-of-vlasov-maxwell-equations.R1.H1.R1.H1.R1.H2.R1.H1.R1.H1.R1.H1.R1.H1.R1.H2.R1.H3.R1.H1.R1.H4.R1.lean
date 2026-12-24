import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
open MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
noncomputable section
private lemma combine_r5_loc {ic bi1 bi2 ic_geom k1 w2 dp1 dp2 w3 w4 w_tot k_tot : ℝ≥0∞}
    (h1 : ic ≤ bi1 + bi2 + ic_geom + k1)
    (h2 : ic_geom ≤ w2)
    (hd1 : bi1 ≤ dp1) (hd2 : bi2 ≤ dp2)
    (h3 : dp1 ≤ w3) (h4 : dp2 ≤ w4)
    (hw : w3 + w4 + w2 ≤ w_tot) (hk : k1 ≤ k_tot) :
    ic ≤ w_tot + k_tot := by
  calc ic ≤ bi1 + bi2 + ic_geom + k1 := h1
    _ ≤ dp1 + dp2 + w2 + k1 := add_le_add (add_le_add (add_le_add hd1 hd2) h2) le_rfl
    _ ≤ (w3 + w4 + w2) + k1 := add_le_add (add_le_add (add_le_add h3 h4) le_rfl) le_rfl
    _ ≤ w_tot + k_tot := add_le_add hw hk

def H1 : Prop := ∀(g:_→_) H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal;let c:=Icc
let o:ℕ→ℝ:=(2⁻¹^·);let A:=fun n=>c (o n^2/2) (8*o n^2);let h:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1)
∃ C≥0,∀ P≥1,let L:=Real.log (2+P);∀(f:_→_)(E B:_→_) T (G:_→_→_)(Z K:_→_),T∈c 0 H→
let J:=c 0 T;let M:=max 1 T;let F:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let R:=fun(U:_→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧R (G y) (F (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧R Z (K t) t)→ ContinuousOn K J→
∀ a b w,0≤a→a≤b→b≤T→0<w→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w)∧w≤16*‖(Z t).2‖)→
let W:=fun t h=>let p:=(Z t).2;(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p);let m:=fun l u n=>u-(d l u/d n l) • n
let χ:=fun(r,n,p,u)=>∑'k:Fin 4→ℕ,if k 2+10≤k 1∧M*4^(k 0+6)≤4^k 1*2^k 3 then ∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/M] i;h (k i+1) x-h (k i) x else 0
let S:=fun p:ℝ×_=>{t∈Ioo p.1 T|0<p.1∧t-p.1=‖(Z t).1-(G p.2 p.1).1‖};let τ:=sSup∘S;let δ:=fderiv ℝ χ
let I:=fun z:Bool=>∫⁻p,{p|S p≠∅∧τ p∈c a b}.indicator (fun p=>let t:=τ p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let k:=d n u;let ρ:=k/d n l;e ‖W t ((δ (r,n,y.2,(Z t).2) (ρ-1,r⁻¹ • (ρ • (l-n)+n-u),if z then F (p.1,y) else 0,if z then ρ • K t else 0)*(g p.2/r)/k) • m l u n)‖) p
let N:=fun U=>∑'k:Fin 4→ℕ,U.indicator (fun k=>∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let l:=v (Z t).2;if r∈c (M*o (k 3)/2) (2*M*o (k 3))∧d n.1 l∈A (k 2) then e (r^2)*∫⁻p in {p|q p∈c (2^k 0/2) (2*2^k 0)∧d n.1 (v p)∈A (k 1)},let y:=(Z t).1-r • n.1;e (|f (u,y,p)| *‖(d n.1 l/(r*d n.1 (v p))*δ (r,n.1,p,(Z t).2) (0,0,F (u,y,p),0)) • W t (m l (v p) n.1)‖) else 0) ∂volume.toSphere) k
I true≤N {k|k 2+4≤k 1∧k 1≤k 2+14}+N {k|k 2+4≤k 1∧4^k 1*2^k 3≤ M*4^(k 0+11)}+I false+(∫⁻t in c a b,e ‖K t‖)*e (C*L^2/w)
def H2 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal
let dc:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1);let c:=Icc;let bd:=fun w:ℝ=>c (w/8) (8*w)
∃ C≥0,∀ M≥1,∀ A≥1,∀ P≥1,let L:=Real.log (2+P);∀(f:_→_)(E B:_→_) T (G:_→_→_)(Z K:_→_),T∈c 0 H→
let J:=c 0 T;let F:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let R:=fun U x t=>HasDerivWithinAt U (v (U t).2,x) J t
let ib:=fun U:_→_=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈bd (2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A*(y-x)*(P^2*L/2^n)
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧R (G y) (F (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧R Z (K t) t∧∀ x,e V≥(∫⁻z,e (f (t,z)*q z.2))+(∫⁻y,e (‖B (t,y)‖^2))+∫⁻u in c 0 t,∫⁻n,(let y:=x-(t-u) • n.1;e ((t-u)^2*(‖E (u,y)+cross n.1 (B (u,y))‖+|⟪n.1,B (u,y)⟫|)^2)) ∂volume.toSphere)→
ContinuousOn K J→ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b w,0≤a→a≤b→b≤T→b-a≤(w/P)^2→1≤w→w≤P→P≤w^2→(∀ t∈c a b,q (Z t).2∈bd w∧w≤16*‖(Z t).2‖)→
let W:=fun t h=>let p:=(Z t).2;(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p)
let sc:=fun(r,n,p,u)=>∑'k:Fin 4→ℕ,if k 2+10≤k 1∧max 1 T*4^(k 0+6)≤4^k 1*2^k 3 then ∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/max 1 T] i;dc (k i+1) x-dc (k i) x else 0
let E0:=fun p:ℝ×Phase=>{t∈Ioo p.1 T|0<p.1∧t-p.1=‖(Z t).1-(G p.2 p.1).1‖};let bt:=sSup∘E0;let S0:={p|E0 p≠∅∧bt p∈c a b}
(∫⁻p,S0.indicator (fun p=>let t:=bt p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let k:=d n u;let D:=d n l;let ρ:=k/D;e ‖W t ((fderiv ℝ sc (r,n,y.2,(Z t).2) (ρ-1,r⁻¹ • (ρ • (l-n)+n-u),0,0)*(g p.2/r)/k) • (u-(d l u/D) • n))‖) p)≤e (C*(1+M+s A)*w*L^5)
def H3 : Prop := ∀(g:Phase→ℝ) V H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal;let μ:=volume.toSphere;let c:=Icc
let cr:ℕ→ℝ:=(2⁻¹^·);let ca:=fun n=>c (cr n^2/2) (8*cr n^2);let dc:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1)
∃ C≥0,∀ M≥1,∀ A≥1,∀ P≥1,let L:=Real.log (2+P);∀(f:Density)(E B:Field)(T:ℝ)(G:_→ℝ→_)(Z:_→_)(K:_→_),T∈c 0 H→
let J:=c 0 T;let mT:=max 1 T;let LF:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let dr:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t
let ib:=fun U:ℝ→Phase=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈c (2^n/8) (8*2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A*(y-x)*(P^2*L/2^n)
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧dr (G y) (LF (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧dr Z (K t) t∧∀ x,e V≥(∫⁻z,e (f (t,z)*q z.2))+(∫⁻y,e (‖B (t,y)‖^2))+∫⁻u in c 0 t,∫⁻n,(let y:=x-(t-u) • n.1;e ((t-u)^2*(‖E (u,y)+cross n.1 (B (u,y))‖+|⟪n.1,B (u,y)⟫|)^2)) ∂μ)→
ContinuousOn K J→ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b w,0≤a→a≤b→b≤T→b-a≤(w/P)^2→1≤w→w≤P→P≤w^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w)∧w≤16*‖(Z t).2‖)→
let W:=fun t h=>let p:=(Z t).2;(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p)
let sc:=fun(r,n,p,u)=>∑'k:Fin 4→ℕ,if k 2+10≤k 1∧mT*4^(k 0+6)≤4^k 1*2^k 3 then ∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/mT] i;dc (k i+1) x-dc (k i) x else 0
(∑'k:Fin 4→ℕ,∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let l:=v (Z t).2;let D:=d n.1 l;if k 2+4≤k 1∧k 1≤k 2+14∧r∈c (mT*cr (k 3)/2) (2*mT*cr (k 3))∧D∈ca (k 2) then e (r^2)*∫⁻p in {p|q p∈c (2^k 0/2) (2*2^k 0)∧d n.1 (v p)∈ca (k 1)},let w0:=(u,(Z t).1-r • n.1,p);let u':=v p;let k0:=d n.1 u';let b:=fderiv ℝ v p (LF w0);let h:=(r*k0^2)⁻¹ • (⟪n.1,b⟫ • (n.1-u')-k0 • b);e (|f w0| *(‖W t (D • h+⟪l,h⟫ • n.1)‖+‖(D/(r*k0)*fderiv ℝ sc (r,n.1,p,(Z t).2) (0,0,LF w0,0)) • W t (u'-(d l u'/D) • n.1)‖)) else 0) ∂μ)≤e (C*(1+M+s A)*w*L^5)
def H4 : Prop := ∀(g:Phase→ℝ) V H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal;let μ:=volume.toSphere;let c:=Icc
let cr:ℕ→ℝ:=(2⁻¹^·);let ca:=fun n=>c (cr n^2/2) (8*cr n^2);let dc:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1)
∃ C≥0,∀ M≥1,∀ A≥1,∀ P≥1,let L:=Real.log (2+P);∀(f:Density)(E B:Field)(T:ℝ)(G:_→ℝ→_)(Z:_→_)(K:_→_),T∈c 0 H→
let J:=c 0 T;let mT:=max 1 T;let LF:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let dr:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t
let ib:=fun U:ℝ→Phase=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈c (2^n/8) (8*2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A*(y-x)*(P^2*L/2^n)
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧dr (G y) (LF (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧dr Z (K t) t∧∀ x,e V≥(∫⁻z,e (f (t,z)*q z.2))+(∫⁻y,e (‖B (t,y)‖^2))+∫⁻u in c 0 t,∫⁻n,(let y:=x-(t-u) • n.1;e ((t-u)^2*(‖E (u,y)+cross n.1 (B (u,y))‖+|⟪n.1,B (u,y)⟫|)^2)) ∂μ)→
ContinuousOn K J→ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b w,0≤a→a≤b→b≤T→b-a≤(w/P)^2→1≤w→w≤P→P≤w^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w)∧w≤16*‖(Z t).2‖)→
let W:=fun t h=>let p:=(Z t).2;(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p)
let sc:=fun(r,n,p,u)=>∑'k:Fin 4→ℕ,if k 2+10≤k 1∧mT*4^(k 0+6)≤4^k 1*2^k 3 then ∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/mT] i;dc (k i+1) x-dc (k i) x else 0
(∑'k:Fin 4→ℕ,∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let l:=v (Z t).2;let D:=d n.1 l;if k 2+4≤k 1∧4^k 1*2^k 3≤ mT*4^(k 0+11)∧r∈c (mT*cr (k 3)/2) (2*mT*cr (k 3))∧D∈ca (k 2) then e (r^2)*∫⁻p in {p|q p∈c (2^k 0/2) (2*2^k 0)∧d n.1 (v p)∈ca (k 1)},let w0:=(u,(Z t).1-r • n.1,p);let u':=v p;let k0:=d n.1 u';let b:=fderiv ℝ v p (LF w0);let h:=(r*k0^2)⁻¹ • (⟪n.1,b⟫ • (n.1-u')-k0 • b);e (|f w0| *(‖W t (D • h+⟪l,h⟫ • n.1)‖+‖(D/(r*k0)*fderiv ℝ sc (r,n.1,p,(Z t).2) (0,0,LF w0,0)) • W t (u'-(d l u'/D) • n.1)‖)) else 0) ∂μ)≤e (C*(1+M+s A)*w*L^5)
section
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
  classical
  intro h1 h2 h3 h4 g V H hg_sm hg_cp hg_nn hV s q v d e dc c_fn bd
  obtain ⟨C₁, hC₁, h1⟩ := h1 g H hg_sm hg_cp hg_nn
  obtain ⟨C₂, hC₂, h2⟩ := h2 g V H hg_sm hg_cp hg_nn hV
  obtain ⟨C₃, hC₃, h3⟩ := h3 g V H hg_sm hg_cp hg_nn hV
  obtain ⟨C₄, hC₄, h4⟩ := h4 g V H hg_sm hg_cp hg_nn hV
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, ?_⟩
  intro M hM A hA P hP L f E B T G Z K hTH J LF dr ib hG hfEB hen hKc hibZ hibG
    a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw W_fn sc E0 bt S0
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have h1' := h1 P hP f E B T G Z K hTH hG hfEB
    (fun t ht => ⟨(hen t ht).1, (hen t ht).2.1, (hen t ht).2.2.1⟩) hKc a b w ha0 hab hbT hw0 hZbw
  have h2' := h2 M hM A hA P hP f E B T G Z K hTH hG hfEB hen hKc hibZ hibG a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw
  have h3' := h3 M hM A hA P hP f E B T G Z K hTH hG hfEB hen hKc hibZ hibG a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw
  have h4' := h4 M hM A hA P hP f E B T G Z K hTH hG hfEB hen hKc hibZ hibG a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw
  dsimp only at h1' h2' h3' h4'
  simp only [Bool.false_eq_true, ↓reduceIte] at h1'
  let cr := fun n : ℕ => (2⁻¹ : ℝ) ^ n
  let ca := fun n : ℕ => Icc (cr n ^ 2 / 2) (8 * cr n ^ 2)
  let mT := max 1 T
  have hle_dp : ∀ (P1 P2 : (Fin 4 → ℕ) → Prop) [DecidablePred P1] [DecidablePred P2],
      (∑' k, {k | P1 k ∧ P2 k}.indicator (fun k => ∫⁻ t in Icc a b, ∫⁻ u in Icc 0 t, ∫⁻ n,
        (let r := t - u; let l := v (Z t).2;
        if r ∈ Icc (mT * cr (k 3) / 2) (2 * mT * cr (k 3)) ∧ d n.1 l ∈ ca (k 2) then
          e (r ^ 2) * ∫⁻ p in {p | q p ∈ Icc (2 ^ k 0 / 2) (2 * 2 ^ k 0) ∧ d n.1 (v p) ∈ ca (k 1)},
            let y := (Z t).1 - r • n.1; let u' := v p; let D0 := d n.1 l;
            e (|f (u, y, p)| * ‖(D0 / (r * d n.1 u') * fderiv ℝ sc (r, n.1, p, (Z t).2) (0, 0, LF (u, y, p), 0)) •
              W_fn t (u' - (d l u' / D0) • n.1)‖) else 0) ∂volume.toSphere) k) ≤
      (∑' k : Fin 4 → ℕ, ∫⁻ t in Icc a b, ∫⁻ u in Icc 0 t, ∫⁻ n,
        (let r := t - u; let l := v (Z t).2;
        if P1 k ∧ P2 k ∧ r ∈ Icc (mT * cr (k 3) / 2) (2 * mT * cr (k 3)) ∧ d n.1 l ∈ ca (k 2) then
          e (r ^ 2) * ∫⁻ p in {p | q p ∈ Icc (2 ^ k 0 / 2) (2 * 2 ^ k 0) ∧ d n.1 (v p) ∈ ca (k 1)},
            let w0 := (u, (Z t).1 - r • n.1, p); let u' := v p; let k0 := d n.1 u'; let D0 := d n.1 l;
            let K0 := LF w0; let b := fderiv ℝ v p K0;
            let h := (r * k0 ^ 2)⁻¹ • (⟪n.1, b⟫ • (n.1 - u') - k0 • b);
            e (|f w0| * (‖W_fn t (D0 • h + ⟪l, h⟫ • n.1)‖ +
              ‖(D0 / (r * k0) * fderiv ℝ sc (r, n.1, p, (Z t).2) (0, 0, K0, 0)) •
                W_fn t (u' - (d l u' / D0) • n.1)‖)) else 0) ∂volume.toSphere) := by
    intro P1 P2 _ _
    refine ENNReal.tsum_le_tsum fun k => ?_
    by_cases hk : P1 k ∧ P2 k
    · have hkm : k ∈ {k | P1 k ∧ P2 k} := hk
      simp only [Set.indicator_of_mem hkm, hk.1, hk.2, true_and]
      refine setLIntegral_mono' measurableSet_Icc fun t _ => setLIntegral_mono' measurableSet_Icc fun u _ => lintegral_mono fun n => ?_
      dsimp only
      split_ifs
      · refine mul_le_mul' le_rfl (lintegral_mono fun p => ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (abs_nonneg _)
      · exact le_rfl
    · have hkm : k ∉ {k | P1 k ∧ P2 k} := hk
      simp only [Set.indicator_of_notMem hkm, zero_le]
  have hw_tot : e (C₃ * (1 + M + s A) * w * L ^ 5) + e (C₄ * (1 + M + s A) * w * L ^ 5) +
      e (C₂ * (1 + M + s A) * w * L ^ 5) ≤
      e ((C₁ + C₂ + C₃ + C₄) * (1 + M + s A) * w * L ^ 5) := by
    dsimp only [e, s]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hMA : 0 ≤ (1 + M + Real.sqrt A) * w * L ^ 5 := by positivity
    linarith [mul_nonneg hC₁ hMA]
  have hk_tot : (∫⁻ t in Icc a b, e ‖K t‖) * e (C₁ * L ^ 2 / w) ≤
      (∫⁻ t in Icc a b, e ‖K t‖) * e ((C₁ + C₂ + C₃ + C₄) * L ^ 2 / w) :=
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)) hw0.le))
  exact combine_r5_loc h1' h2' (hle_dp _ _) (hle_dp _ _) h3' h4' hw_tot hk_tot
end
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1
