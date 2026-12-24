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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
open MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
noncomputable section
private lemma w_smul_loc (w : ℝ) (p : Vec) (a : ℝ) (h : Vec) :
    (w / ‖p‖) • (a • h - (⟪p, a • h⟫ / ‖p‖ ^ 2) • p) =
      a • ((w / ‖p‖) • (h - (⟪p, h⟫ / ‖p‖ ^ 2) • p)) := by
  rw [inner_smul_right, mul_div_assoc, mul_smul, ← smul_sub, smul_comm]

private lemma combine_r3_loc {u0 r2 ie m1 w1 w2 w3 w4 k4 w_tot : ℝ≥0∞}
    (h1 : u0 ≤ w1 + ie) (h3 : ie ≤ m1 + w3) (h2 : m1 ≤ w2) (h4 : r2 ≤ w4 + k4)
    (hw : w1 + w2 + w3 + w4 ≤ w_tot) :
    u0 + r2 ≤ w_tot + k4 := by
  calc u0 + r2 ≤ (w1 + ie) + (w4 + k4) := add_le_add h1 h4
    _ ≤ (w1 + (m1 + w3)) + (w4 + k4) := add_le_add (add_le_add le_rfl h3) le_rfl
    _ ≤ (w1 + (w2 + w3)) + (w4 + k4) := add_le_add (add_le_add le_rfl (add_le_add h2 le_rfl)) le_rfl
    _ = (w1 + w2 + w3 + w4) + k4 := by ac_rfl
    _ ≤ w_tot + k4 := add_le_add hw le_rfl

def H1 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal;let μ:=volume.toSphere;let c:=Icc
let dc:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1)
∃ C≥0,∀ M≥1,∀ A≥1,∀ P≥1,let L:=Real.log (2+P);∀(f:_→_)(E B:_→_) T (G:_→_→_)(Z K:_→_),T∈c 0 H→
let J:=c 0 T;let mT:=max 1 T;let F:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let R:=fun U x t=>HasDerivWithinAt U (v (U t).2,x) J t
let ib:=fun U:_→_=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈c (2^n/8) (8*2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A*(y-x)*(P^2*L/2^n)
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧R (G y) (F (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧R Z (K t) t∧(∫⁻z,e (f (t,z)*q z.2))≤e V)→
ContinuousOn K J→ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b w,0≤a→a≤b→b≤T→b-a≤(w/P)^2→1≤w→w≤P→P≤w^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w)∧w≤16*‖(Z t).2‖)→
let W:=fun t h=>let p:=(Z t).2;(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p);let Q:={k:Fin 4→ℕ|k 2+10≤k 1∧mT*4^(k 0+6)≤4^k 1*2^k 3}
let sc:=fun(S:Set _)(r,n,p,u)=>∑'k,S.indicator (fun k=>∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/mT] i;dc (k i+1) x-dc (k i) x) k
let S:=fun p:ℝ×Phase=>{t∈Ioo p.1 T|0<p.1∧t-p.1=‖(Z t).1-(G p.2 p.1).1‖};let τ:=sSup∘S
let U:=fun t r n(x:_×Phase) w0 c0 χ=>let p:=x.2.2;let l:=v (Z t).2;let u:=v p;let k:=d n u;let D:=d n l;let b:=fderiv ℝ v p (F x);let h:=k⁻¹^2 • (c0 • (n-u)+(if c0=0 then r⁻¹ else r) • (⟪n,b⟫ • (n-u)-k • b));e ‖(χ*w0) • W t (D • h+⟪l,h⟫ • n)‖
(∫⁻p,{p|S p≠∅∧τ p∈c a b}.indicator (fun p=>let t:=τ p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);U t r n (p.1,y) (g p.2/(r^2*d n (v (Z t).2))) ((q y.2)⁻¹^2) (1-sc Q (r,n,y.2,(Z t).2))) p)≤e (C*(1+M+s A)*w*L^5)+∫⁻t in Ioo 0 T∩c a b,∫⁻u in Ioo 0 t,∫⁻n,(e ((t-u)^2)*∫⁻p,let r:=t-u;let x:=(u,(Z t).1-r • n.1,p);U t r n.1 x (f x) 0 (sc Qᶜ (r,n.1,p,(Z t).2))) ∂μ
def H2 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal;let μ:=volume.toSphere;let c:=Icc
let A:=fun n:ℕ=>c (4⁻¹^n/2) (8*4⁻¹^n);let h:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1)
∃ C≥0,∀ M≥1,∀ A₀≥1,∀ P≥1,let L:=Real.log (2+P);∀(f:_→_)(E B:_→_) T (G:_→_→_)(Z K:_→_),T∈c 0 H→
let J:=c 0 T;let o:=max 1 T;let F:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let R:=fun U x t=>HasDerivWithinAt U (v (U t).2,x) J t
let ib:=fun U:_→_=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈c (2^n/8) (8*2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A₀*(y-x)*(P^2*L/2^n)
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧R (G y) (F (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧R Z (K t) t∧∀ x,e V≥(∫⁻z,e (f (t,z)*q z.2))+(∫⁻y,e (‖B (t,y)‖^2))+∫⁻u in c 0 t,∫⁻n,(let y:=x-(t-u) • n.1;e ((t-u)^2*(‖E (u,y)+cross n.1 (B (u,y))‖+|⟪n.1,B (u,y)⟫|)^2)) ∂μ)→
ContinuousOn K J→ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b w,0≤a→a≤b→b≤T→b-a≤(w/P)^2→1≤w→w≤P→P≤w^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w)∧w≤16*‖(Z t).2‖)→
let W:=fun t h0=>let p:=(Z t).2;(w/‖p‖) • (h0-(⟪p,h0⟫/‖p‖^2) • p)
let Q:={k:Fin 4→ℕ|k 2+10≤k 1∧o*4^(k 0+6)≤4^k 1*2^k 3}
let χ:=fun(S:Set _)(r,n,p,u)=>∑'k,S.indicator (fun k=>∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/o] i;h (k i+1) x-h (k i) x) k
(∑'k,{k∈Qᶜ|k 1≤k 2+14}.indicator (fun k=>∫⁻t in Ioo 0 T∩c a b,∫⁻u in Ioo 0 t,∫⁻n,(let r:=t-u;let l:=v (Z t).2;if r∈c (o/2^(k 3+1)) (2*o/2^k 3)∧d n.1 l∈A (k 2) then e (r^2)*∫⁻p in {p|q p∈c (2^k 0/2) (2*2^k 0)∧d n.1 (v p)∈A (k 1)},let y:=(Z t).1-r • n.1;let u':=v p;let k0:=d n.1 u';let b:=fderiv ℝ v p (F (u,y,p));let h0:=(r*k0^2)⁻¹ • (⟪n.1,b⟫ • (n.1-u')-k0 • b);e ‖(χ Qᶜ (r,n.1,p,(Z t).2)*f (u,y,p)) • W t (d n.1 l • h0+⟪l,h0⟫ • n.1)‖ else 0) ∂μ) k)≤e (C*(1+M+s A₀)*w*L^5)
def H3 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal;let μ:=volume.toSphere;let c:=Icc
let A:=fun n:ℕ=>c (4⁻¹^n/2) (8*4⁻¹^n);let h:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1)
∃ C≥0,∀ M≥1,∀ A₀≥1,∀ P≥1,let L:=Real.log (2+P);∀(f:_→_)(E B:_→_) T (G:_→_→_)(Z K:_→_),T∈c 0 H→
let J:=c 0 T;let o:=max 1 T;let F:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let R:=fun U x t=>HasDerivWithinAt U (v (U t).2,x) J t
let ib:=fun U:_→_=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈c (2^n/8) (8*2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A₀*(y-x)*(P^2*L/2^n)
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧R (G y) (F (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧R Z (K t) t∧∀ x,e V≥(∫⁻z,e (f (t,z)*q z.2))+(∫⁻y,e (‖B (t,y)‖^2))+∫⁻u in c 0 t,∫⁻n,(let y:=x-(t-u) • n.1;e ((t-u)^2*(‖E (u,y)+cross n.1 (B (u,y))‖+|⟪n.1,B (u,y)⟫|)^2)) ∂μ)→
ContinuousOn K J→ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b w,0≤a→a≤b→b≤T→b-a≤(w/P)^2→1≤w→w≤P→P≤w^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w)∧w≤16*‖(Z t).2‖)→
let W:=fun t h0=>let p:=(Z t).2;(w/‖p‖) • (h0-(⟪p,h0⟫/‖p‖^2) • p)
let Q:={k:Fin 4→ℕ|k 2+10≤k 1∧o*4^(k 0+6)≤4^k 1*2^k 3}
let χ:=fun(S:Set _)(r,n,p,u)=>∑'k,S.indicator (fun k=>∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/o] i;h (k i+1) x-h (k i) x) k
let U:=fun t u n p=>let r:=t-u;let l:=v (Z t).2;let y:=(Z t).1-r • n;let z:=v p;let k:=d n z;let b:=fderiv ℝ v p (F (u,y,p));let m:=(r*k^2)⁻¹ • (⟪n,b⟫ • (n-z)-k • b);e ‖(χ Qᶜ (r,n,p,(Z t).2)*f (u,y,p)) • W t (d n l • m+⟪l,m⟫ • n)‖
let I:=fun P=>∫⁻t in Ioo 0 T∩c a b,∫⁻u in Ioo 0 t,∫⁻n,P t u n.1 ∂μ
I (fun t u n=>e ((t-u)^2)*∫⁻p,U t u n p)≤(∑'k,{k∈Qᶜ|k 1≤k 2+14}.indicator (fun k=>I fun t u n=>let r:=t-u;if r∈c (o/2^(k 3+1)) (2*o/2^k 3)∧d n (v (Z t).2)∈A (k 2) then e (r^2)*∫⁻p in {p|q p∈c (2^k 0/2) (2*2^k 0)∧d n (v p)∈A (k 1)},U t u n p else 0) k)+e (C*(1+M+s A₀)*w*L^5)
def H4 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤V→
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
(∫⁻p,S0.indicator (fun p=>let t:=bt p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let D:=d n l;let m:=u-(d l u/D) • n;e ‖W t ((sc (r,n,y.2,(Z t).2)*(g p.2/r)/D^2) • ((d l u/r) • ((d l l/D) • n-l)+⟪fderiv ℝ v (Z t).2 (K t),m⟫ • n))‖) p)≤e (C*(1+M+s A)*w*L^5)+(∫⁻t in c a b,e ‖K t‖)*e (C*L^2/w)
section
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
  intro h1 h2 h3 h4 g V H hg_sm hg_cp hg_nn hV s q v d e dc c_fn bd
  obtain ⟨C₁, hC₁, h1⟩ := h1 g V H hg_sm hg_cp hg_nn hV
  obtain ⟨C₂, hC₂, h2⟩ := h2 g V H hg_sm hg_cp hg_nn hV
  obtain ⟨C₃, hC₃, h3⟩ := h3 g V H hg_sm hg_cp hg_nn hV
  obtain ⟨C₄, hC₄, h4⟩ := h4 g V H hg_sm hg_cp hg_nn hV
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, ?_⟩
  intro M hM A hA P hP L f E B T G Z K hTH J LF dr ib hG hfEB hen hKc hibZ hibG
    a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw W_fn sc E0 bt S0
  have hw0 : 0 < w := zero_lt_one.trans_le hw1
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hen1 : ∀ t ∈ J, Surjective (G · t) ∧ (∀ y, f (t, y) ≠ 0 → 1024 * q y.2 ≤ P) ∧
      dr Z (K t) t ∧ (∫⁻ z, e (f (t, z) * q z.2)) ≤ e V := fun t ht =>
    ⟨(hen t ht).1, (hen t ht).2.1, (hen t ht).2.2.1,
      le_self_add.trans (le_self_add.trans ((hen t ht).2.2.2 0))⟩
  have h1' := h1 M hM A hA P hP f E B T G Z K hTH hG hfEB hen1 hKc hibZ hibG a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw
  have h2' := h2 M hM A hA P hP f E B T G Z K hTH hG hfEB hen hKc hibZ hibG a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw
  have h3' := h3 M hM A hA P hP f E B T G Z K hTH hG hfEB hen hKc hibZ hibG a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw
  have h4' := h4 M hM A hA P hP f E B T G Z K hTH hG hfEB hen hKc hibZ hibG a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw
  dsimp only at h1' h2' h3' h4'
  simp only [↓reduceIte, zero_smul, zero_add] at h1'
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hdiv_sq : ∀ a0 r0 D0 : ℝ, (a0 / r0) / (r0 * D0) = a0 / (r0 ^ 2 * D0) :=
    fun a0 r0 D0 => by rw [div_div, ← mul_assoc, ← sq]
  have hw_tot : e (C₁ * (1 + M + s A) * w * L ^ 5) + e (C₂ * (1 + M + s A) * w * L ^ 5) +
      e (C₃ * (1 + M + s A) * w * L ^ 5) + e (C₄ * (1 + M + s A) * w * L ^ 5) ≤
      e ((C₁ + C₂ + C₃ + C₄) * (1 + M + s A) * w * L ^ 5) := by
    dsimp only [e, s]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    ring_nf; exact le_rfl
  have hk_le : (∫⁻ t in Icc a b, e ‖K t‖) * e (C₄ * L ^ 2 / w) ≤
      (∫⁻ t in Icc a b, e ‖K t‖) * e ((C₁ + C₂ + C₃ + C₄) * L ^ 2 / w) :=
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg L)) hw0.le))
  refine combine_r3_loc ((lintegral_mono fun p => ?_).trans h1')
    ((lintegral_mono fun t => lintegral_mono fun u => lintegral_mono fun n =>
      mul_le_mul' le_rfl (lintegral_mono fun p => le_of_eq ?_)).trans h3')
    h2' (h4'.trans (add_le_add le_rfl hk_le)) hw_tot
  · by_cases hp : p ∈ S0
    · have hp_rhs : p ∈ {p : ℝ × Phase | {t ∈ Ioo p.1 T | 0 < p.1 ∧ t - p.1 = ‖(Z t).1 - (G p.2 p.1).1‖} ≠ ∅ ∧
          (sSup ∘ fun p : ℝ × Phase => {t ∈ Ioo p.1 T | 0 < p.1 ∧ t - p.1 = ‖(Z t).1 - (G p.2 p.1).1‖}) p ∈ Icc a b} := hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp_rhs]
      apply le_of_eq
      congr 2
      have hq_pos : 0 < q (G p.2 p.1).2 := by
        dsimp only [q, s]; exact Real.sqrt_pos.mpr (by positivity)
      have hq_ne : (q (G p.2 p.1).2)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hq_pos.ne')
      have hχ_eq : sc (bt p - p.1, (bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1), (G p.2 p.1).2, (Z (bt p)).2) =
          ∑' k0 : Fin 4 → ℕ, {k0 : Fin 4 → ℕ | k0 2 + 10 ≤ k0 1 ∧ max 1 T * 4 ^ (k0 0 + 6) ≤ 4 ^ k0 1 * 2 ^ k0 3}.indicator
            (fun k0 => ∏ i,
              let x0 := ![(q (G p.2 p.1).2)⁻¹, (s (d ((bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1)) (v (G p.2 p.1).2) / 2)), (s (d ((bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1)) (v (Z (bt p)).2) / 2)), (bt p - p.1) / max 1 T] i
              dc (k0 i + 1) x0 - dc (k0 i) x0) k0 := by
        dsimp only [sc]; congr 1; ext k0
        by_cases hk0 : k0 2 + 10 ≤ k0 1 ∧ max 1 T * 4 ^ (k0 0 + 6) ≤ 4 ^ k0 1 * 2 ^ k0 3
        · have hm : k0 ∈ {k0 : Fin 4 → ℕ | k0 2 + 10 ≤ k0 1 ∧ max 1 T * 4 ^ (k0 0 + 6) ≤ 4 ^ k0 1 * 2 ^ k0 3} := hk0
          simp only [Set.indicator_of_mem hm, hk0.1, hk0.2, and_self, ↓reduceIte]
        · have hm : k0 ∉ {k0 : Fin 4 → ℕ | k0 2 + 10 ≤ k0 1 ∧ max 1 T * 4 ^ (k0 0 + 6) ≤ 4 ^ k0 1 * 2 ^ k0 3} := hk0
          simp only [Set.indicator_of_notMem hm, hk0, ↓reduceIte]
      have h_eq : ∀ (k r : ℝ) (v1 v2 : Vec),
          (q (G p.2 p.1).2 * k)⁻¹ ^ 2 • v1 + (r / k ^ 2) • v2 =
            k⁻¹ ^ 2 • ((q (G p.2 p.1).2)⁻¹ ^ 2 • v1 + r • v2) := by
        intro k r v1 v2
        simp only [smul_add, smul_smul, mul_inv, mul_pow, div_eq_inv_mul, inv_pow, mul_comm]
      have hW_smul : ∀ (a0 : ℝ) (h0 : Vec), W_fn (bt p) (a0 • h0) = a0 • W_fn (bt p) h0 :=
        fun a0 h0 => w_smul_loc w (Z (bt p)).2 a0 h0
      rw [hχ_eq, hW_smul, hW_smul, smul_smul, hdiv_sq, h_eq]
      dsimp only [W_fn, q, v, d, s, dc, bt, E0, LF, e] at hq_ne ⊢
      simp only [hq_ne, ↓reduceIte]
    · have hp_rhs : p ∉ {p : ℝ × Phase | {t ∈ Ioo p.1 T | 0 < p.1 ∧ t - p.1 = ‖(Z t).1 - (G p.2 p.1).1‖} ≠ ∅ ∧
          (sSup ∘ fun p : ℝ × Phase => {t ∈ Ioo p.1 T | 0 < p.1 ∧ t - p.1 = ‖(Z t).1 - (G p.2 p.1).1‖}) p ∈ Icc a b} := hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp_rhs]
  · have h_inv : ∀ (r k : ℝ) (v2 : Vec), k⁻¹ ^ 2 • (r⁻¹ • v2) = (r * k ^ 2)⁻¹ • v2 := by
      intro r k v2; rw [smul_smul, mul_inv, inv_pow, mul_comm]
    dsimp only [W_fn, q, v, d, s, e]
    simp only [h_inv]
end
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
