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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
open MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
noncomputable section
private lemma am_eq_loc (w : ℝ) (p h : Vec) :
    (w / ‖p‖) • (h - ⟪‖p‖⁻¹ • p, h⟫ • (‖p‖⁻¹ • p)) =
      (w / ‖p‖) • (h - (⟪p, h⟫ / ‖p‖ ^ 2) • p) := by
  rw [inner_smul_left, RCLike.conj_to_real, smul_smul]
  congr 3
  ring

private lemma disj_to_le {ι : Type*} {x y : ι → ℝ} (hxy : ∀ m, x m < y m)
    (hdis : Pairwise (Disjoint on fun i => Ioo (x i) (y i))) (i j : ι) (hij : i ≠ j) :
    y i ≤ x j ∨ y j ≤ x i := by
  by_contra hc
  push Not at hc
  let t := (max (x i) (x j) + min (y i) (y j)) / 2
  have h1 : max (x i) (x j) < min (y i) (y j) := max_lt_iff.mpr ⟨lt_min (hxy i) hc.2, lt_min hc.1 (hxy j)⟩
  have ht1 : t ∈ Ioo (x i) (y i) := ⟨by dsimp [t]; linarith [le_max_left (x i) (x j)], by dsimp [t]; linarith [min_le_left (y i) (y j)]⟩
  have ht2 : t ∈ Ioo (x j) (y j) := ⟨by dsimp [t]; linarith [le_max_right (x i) (x j)], by dsimp [t]; linarith [min_le_right (y i) (y j)]⟩
  exact Set.disjoint_left.mp (hdis hij) ht1 ht2

private lemma combine_r1_loc {s0 a0 k0 r0 r1 r2 b3 b4 : ℝ≥0∞}
    (hsum : s0 ≤ a0 + k0 + (r0 + r1 + r2))
    (h02 : r0 + r2 ≤ b3) (h1 : r1 ≤ b4) :
    s0 ≤ a0 + k0 + b3 + b4 := by
  calc s0 ≤ a0 + k0 + (r0 + r1 + r2) := hsum
    _ = a0 + k0 + (r0 + r2) + r1 := by ac_rfl
    _ ≤ a0 + k0 + b3 + b4 := add_le_add (add_le_add le_rfl h02) h1

def H1 : Prop := ∀(g:Phase→ℝ),ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫
let Ur:=fun(f:Density)(E B:Field)(Z:ℝ→Phase) t=>∫ n,(∫ u in Ioo 0 t,∫ p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let k:=d n.1 u';let b:=fderiv ℝ v p (E (u,y)+cross u' (B (u,y)));let h:=(q p*k)⁻¹^2 • m+(r/k^2) • (⟪n.1,b⟫ • m-k • b);f (u,y,p) • (d n.1 l • h+⟪l,h⟫ • n.1)) ∂volume.toSphere
let cr:=fun a l t:ℝ=>min 1 (max 0 ((t-a)/l));let am:=fun(w:ℝ)(p h:Vec)=>(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p)
∀(f:Density)(E B:Field)(T:ℝ)(G:_→ℝ→_)(Z:_→_)(K:_→_),0≤T→let J:=Icc 0 T;let LF:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let dr:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧dr (G y) (LF (t,G y t)) t)→(∀ t∈J,Surjective (G · t)∧dr Z (K t) t)→
ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→(∃ S,IsCompact S∧∀ t∈J,tsupport (f∘(t,·))⊆S)→
ContinuousOn K J→∀ a b w,Icc a b⊆J→0<w→(∀ t∈Icc a b,w≤16*‖(Z t).2‖)→
let E0:=fun p:ℝ×Phase=>{t∈Ioo p.1 T|0<p.1∧t-p.1=‖(Z t).1-(G p.2 p.1).1‖};let dm:={p|E0 p≠∅};let bt:=sSup∘E0
let sf:=fun p=>let t:=bt p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let k:=d n u;let D:=d n l;let b:=fderiv ℝ v y.2 (LF (p.1,y));let h:=(q y.2*k)⁻¹^2 • (n-u)+(r/k^2) • (⟪n,b⟫ • (n-u)-k • b);(g p.2/(r^2*D)) • (D • h+⟪l,h⟫ • n)
∀ c e l,0<l→2*l≤e-c→Icc c e⊆Icc a b→IntegrableOn (fun t=>(cr c l-cr (e-l) l) t • am w (Z t).2 (Ur f E B Z t)) (Ioo 0 T)∧(∫t in Ioo 0 T,(cr c l-cr (e-l) l) t • am w (Z t).2 (Ur f E B Z t))=∫p,dm.indicator (fun p=>(cr c l-cr (e-l) l) (bt p) • am w (Z (bt p)).2 (sf p)) p
def H2 : Prop := ∀(g:_→_) H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal;let c:=Icc
let dc:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1);let cr:=fun a l t:ℝ=>min 1 (max 0 ((t-a)/l))
∃ C≥0,∀ P≥1,let L:=Real.log (2+P)^2;∀(f:_→_)(E B:_→_) T (G:_→ℝ→_)(Z:_→_)(K:_→_),T∈c 0 H→
let J:=c 0 T;let LF:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let dr:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧dr (G y) (LF (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧dr Z (K t) t)→ ContinuousOn K J→
∀ a b w,0≤a→b≤T→0<w→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w)∧w≤16*‖(Z t).2‖)→
let W:=fun t h=>let p:=(Z t).2;(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p)
let sc:=fun(r,n,p,u)=>∑'k:Fin 4→ℕ,if k 2+10≤k 1∧max 1 T*4^(k 0+6)≤4^k 1*2^k 3 then ∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/max 1 T] i;dc (k i+1) x-dc (k i) x else 0
let E0:=fun p:ℝ×Phase=>{t∈Ioo p.1 T|0<p.1∧t-p.1=‖(Z t).1-(G p.2 p.1).1‖};let dm:={p|E0 p≠∅};let bt:=sSup∘E0
let K4:=fun p=>let t:=bt p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let k:=d n u;let D:=d n l;let ρ:=k/D;let b:=fderiv ℝ v y.2 (LF (p.1,y));let h:=(q y.2*k)⁻¹^2 • (n-u)+(r/k^2) • (⟪n,b⟫ • (n-u)-k • b);let sp:=u-(d l u/D) • n;let w0:=g p.2/r;let sf:=(w0/(r*D)) • (D • h+⟪l,h⟫ • n);let z:=(r,n,y.2,(Z t).2);let χ:=sc z;(sf,![(1-χ) • sf,(fderiv ℝ sc z (ρ-1,r⁻¹ • (ρ • (l-n)+n-u),LF (p.1,y),ρ • K t)*w0/k) • sp,(χ*w0/D^2) • ((d l u/r) • ((d l l/D) • n-l)+⟪fderiv ℝ v (Z t).2 (K t),sp⟫ • n)])
∀ N(x y l:Fin N→ℝ),(∀ m,0<l m∧2*l m≤y m-x m∧a≤x m∧y m≤b)→(∀ i j,i≠j→y i≤x j∨y j≤x i)→
(∑ m,e ‖∫p,dm.indicator (fun p=>(cr (x m) (l m)-cr (y m-l m) (l m)) (bt p) • W (bt p) (K4 p).1) p‖)≤e (C*(T*(b-a)+N*L))+(∫⁻t in c a b,e ‖K t‖)*e (C*L/w)+∑ j,∫⁻p,{p|E0 p≠∅∧bt p∈c a b}.indicator (fun p=>e ‖W (bt p) ((K4 p).2 j)‖) p
def H3 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤V→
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
(∑ j,∫⁻p,S0.indicator (fun p=>let t:=bt p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let k:=d n u;let D:=d n l;let b:=fderiv ℝ v y.2 (F (p.1,y));let h:=(q y.2*k)⁻¹^2 • (n-u)+(r/k^2) • (⟪n,b⟫ • (n-u)-k • b);let x:=g p.2/r;let χ:=sc (r,n,y.2,(Z t).2);e ‖W t (![(1-χ) • ((x/(r*D)) • (D • h+⟪l,h⟫ • n)),(χ*x/D^2) • ((d l u/r) • ((d l l/D) • n-l)+⟪fderiv ℝ v (Z t).2 (K t),u-(d l u/D) • n⟫ • n)] j)‖) p)≤e (C*(1+M+s A)*w*L^5)+(∫⁻t in c a b,e ‖K t‖)*e (C*L^2/w)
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
(∫⁻p,S0.indicator (fun p=>let t:=bt p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let k:=d n u;let D:=d n l;let ρ:=k/D;e ‖W t ((fderiv ℝ sc (r,n,y.2,(Z t).2) (ρ-1,r⁻¹ • (ρ • (l-n)+n-u),F (p.1,y),ρ • K t)*(g p.2/r)/k) • (u-(d l u/D) • n))‖) p)≤e (C*(1+M+s A)*w*L^5)+(∫⁻t in c a b,e ‖K t‖)*e (C*L^2/w)
section
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro h1 h2 h3 h4 g D H hg_sm hg_cp hg_nn hD s q v d μ e bd Ur dw am
  obtain ⟨C₂, hC₂, h2⟩ := h2 g H hg_sm hg_cp hg_nn
  obtain ⟨C₃, hC₃, h3⟩ := h3 g (7 * D) H hg_sm hg_cp hg_nn (by positivity)
  obtain ⟨C₄, hC₄, h4⟩ := h4 g (7 * D) H hg_sm hg_cp hg_nn (by positivity)
  refine ⟨C₂ * max 1 H + C₂ + C₃ + C₄, by positivity, ?_⟩
  intro M A P L hM hA hP hL f E B T G Z K hTH J dr ib hG hf_sm hEB_sm hcp hsur_en hK_c hZ_dr hibZ hibG
    a b w habJ hab hba hwP hPw2 hZbw N x y l U hcell hdis
  have hT0 : 0 ≤ T := hTH.1
  have ha0 : 0 ≤ a := (habJ ⟨le_rfl, hab⟩).1
  have hbT : b ≤ T := (habJ ⟨hab, le_rfl⟩).2
  have hw0 : 0 < w := zero_lt_one.trans_le hwP.1
  have hfEB : ContDiffOn ℝ ∞ (fun x : ℝ × Phase => (f x, E (x.1, x.2.1), B (x.1, x.2.1))) (J ×ˢ univ) := by
    have hπ : ContDiff ℝ ∞ (fun x : ℝ × Phase => (x.1, x.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact hf_sm.prodMk (hEB_sm.comp hπ.contDiffOn fun x hx => ⟨hx.1, trivial⟩)
  have hG' : ∀ y, G y 0 = y ∧ ∀ t ∈ J, f (t, G y t) = g y ∧
      HasDerivWithinAt (G y) (v (G y t).2, E (t, (G y t).1) + cross (v (G y t).2) (B (t, (G y t).1))) J t :=
    fun y => ⟨(hG y).1, fun t ht => ⟨(hG y).2.1 t ht, (hG y).2.2 t ht⟩⟩
  have hZbw' : ∀ t ∈ Icc a b, q (Z t).2 ∈ Icc (w / 8) (8 * w) ∧ w ≤ 16 * ‖(Z t).2‖ := by
    intro t ht
    obtain ⟨hqb, hnb⟩ := hZbw t ht
    exact ⟨hqb, by linarith⟩
  have h1_all := fun m : Fin N =>
    h1 g hg_sm hg_cp hg_nn f E B T G Z K hTH.1 hG' (fun t ht => ⟨(hsur_en t ht).1, hZ_dr t ht⟩)
      hfEB hcp hK_c a b w habJ hw0 (fun t ht => (hZbw' t ht).2)
      (x m) (y m) (l m) (hcell m).1 (hcell m).2.1 (hcell m).2.2
  have hint : ∀ m : Fin N, IntegrableOn (U m) (Ioo 0 T) := by
    intro m
    refine (h1_all m).1.congr_fun (fun t _ => ?_) measurableSet_Ioo
    dsimp only [U, dw, am]
    rw [am_eq_loc]; rfl
  refine ⟨hint, ?_⟩
  have hcell' : ∀ m : Fin N, 0 < l m ∧ 2 * l m ≤ y m - x m ∧ a ≤ x m ∧ y m ≤ b := fun m =>
    ⟨(hcell m).1, (hcell m).2.1, ((hcell m).2.2 ⟨le_rfl, by linarith [(hcell m).1, (hcell m).2.1]⟩).1,
      ((hcell m).2.2 ⟨by linarith [(hcell m).1, (hcell m).2.1], le_rfl⟩).2⟩
  have hxy : ∀ m : Fin N, x m < y m := fun m => by linarith [(hcell m).1, (hcell m).2.1]
  have hb2 := h2 P hP f E B T G Z K hTH hG' hfEB
    (fun t ht => ⟨(hsur_en t ht).1, (hsur_en t ht).2.1, hZ_dr t ht⟩) hK_c
    a b w ha0 hbT hw0 hZbw' N x y l hcell' (disj_to_le hxy hdis)
  dsimp only at hb2
  have hibZ' : ∀ (n : ℕ) c b', 0 ≤ c → c ≤ b' → b' ≤ T →
      (∀ t ∈ Icc c b', q (Z t).2 ∈ Icc (2 ^ n / 8) (8 * 2 ^ n)) →
      ‖(Z b').2 - (Z c).2‖ ≤ M * P * s (b' - c) + A * (b' - c) * (P ^ 2 * L / 2 ^ n) :=
    fun n c b' hc0 hcb hb'T hbd => hibZ n c b' (Icc_subset_Icc hc0 hb'T) hcb hbd
  have hibG' : ∀ y ∈ tsupport g, ∀ (n : ℕ) c b', 0 ≤ c → c ≤ b' → b' ≤ T →
      (∀ t ∈ Icc c b', q (G y t).2 ∈ Icc (2 ^ n / 8) (8 * 2 ^ n)) →
      ‖(G y b').2 - (G y c).2‖ ≤ M * P * s (b' - c) + A * (b' - c) * (P ^ 2 * L / 2 ^ n) :=
    fun y hy n c b' hc0 hcb hb'T hbd => hibG y hy n c b' (Icc_subset_Icc hc0 hb'T) hcb hbd
  have hen' : ∀ t ∈ J, Surjective (G · t) ∧ (∀ y, f (t, y) ≠ 0 → 1024 * q y.2 ≤ P) ∧
      HasDerivWithinAt Z (v (Z t).2, K t) J t ∧
      ∀ x, e (7 * D) ≥ (∫⁻ z, e (f (t, z) * q z.2)) + (∫⁻ y, e (‖B (t, y)‖ ^ 2)) +
        ∫⁻ u in Icc 0 t, ∫⁻ n,
          (let y := x - (t - u) • n.1;
            e ((t - u) ^ 2 * (‖E (u, y) + cross n.1 (B (u, y))‖ + |⟪n.1, B (u, y)⟫|) ^ 2)) ∂volume.toSphere := by
    intro t ht
    refine ⟨(hsur_en t ht).1, (hsur_en t ht).2.1, hZ_dr t ht, fun x => ?_⟩
    have he1 : (∫⁻ z, e (f (t, z) * q z.2)) ≤ e D := by
      simpa only [mul_comm (f (t, _))] using (hsur_en t ht).2.2.1
    have he2 : (∫⁻ y, e (‖B (t, y)‖ ^ 2)) ≤ e (2 * D) := (hsur_en t ht).2.2.2.1
    have he3 : (∫⁻ u in Icc 0 t, ∫⁻ n,
        (let y := x - (t - u) • n.1;
          e ((t - u) ^ 2 * (‖E (u, y) + cross n.1 (B (u, y))‖ + |⟪n.1, B (u, y)⟫|) ^ 2)) ∂volume.toSphere) ≤ e (4 * D) :=
      le_trans (setLIntegral_mono' measurableSet_Icc fun u _ => lintegral_mono fun n => le_self_add) ((hsur_en t ht).2.2.2.2 x)
    refine (add_le_add (add_le_add he1 he2) he3).trans_eq ?_
    dsimp only [e]
    rw [← ENNReal.ofReal_add hD (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  have hb3 := h3 M hM A hA P hP f E B T G Z K hTH hG' hfEB hen' hK_c hibZ' hibG'
    a b w ha0 hab hbT hba hwP.1 hwP.2 hPw2 hZbw'
  have hb4 := h4 M hM A hA P hP f E B T G Z K hTH hG' hfEB hen' hK_c hibZ' hibG'
    a b w ha0 hab hbT hba hwP.1 hwP.2 hPw2 hZbw'
  dsimp only at hb3 hb4
  rw [Fin.sum_univ_three] at hb2
  rw [Fin.sum_univ_two] at hb3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hb2 hb3
  have hdiv_sq : ∀ a0 r0 D0 : ℝ, (a0 / r0) / (r0 * D0) = a0 / (r0 ^ 2 * D0) :=
    fun a0 r0 D0 => by rw [div_div, ← mul_assoc, ← sq]
  have hlhs_eq : (∑ m : Fin N, e ‖∫ t in Ioo 0 T, U m t‖) ≤ _ :=
    (Finset.sum_le_sum fun m _ => le_of_eq (by
      congr 2
      refine Eq.trans ?_ (Eq.trans (h1_all m).2 ?_)
      · refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
        dsimp only [U, dw, am]; rw [am_eq_loc]; rfl
      · congr 1; ext p
        by_cases hp : p ∈ {p : ℝ × Phase | {t ∈ Ioo p.1 T | 0 < p.1 ∧ t - p.1 = ‖(Z t).1 - (G p.2 p.1).1‖} ≠ ∅}
        · simp only [Set.indicator_of_mem hp, hdiv_sq]
        · simp only [Set.indicator_of_notMem hp])).trans hb2
  have hstep := combine_r1_loc hlhs_eq hb3 hb4
  refine hstep.trans ?_
  have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
  have hba1 : b - a ≤ 1 := by
    refine hba.trans ?_
    rw [sq_le_one_iff_abs_le_one, abs_of_nonneg (div_nonneg hw0.le (zero_le_one.trans hP))]
    exact (div_le_one (zero_lt_one.trans_le hP)).mpr hwP.2
  have hT_le : T ≤ max 1 H := hTH.2.trans (le_max_right 1 H)
  have h1M : 1 ≤ (1 + M + s A) * w * L ^ 5 := by
    have h1 : 1 ≤ 1 + M + s A := by dsimp [s]; linarith [Real.sqrt_nonneg A]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hwP.1) (one_le_pow₀ hL)
  have hsplit_C2 : e (C₂ * (T * (b - a) + ↑N * L ^ 2)) = e (C₂ * T * (b - a)) + ↑N * e (C₂ * L ^ 2) := by
    dsimp only [e]
    rw [show C₂ * (T * (b - a) + ↑N * L ^ 2) = C₂ * T * (b - a) + ↑N * (C₂ * L ^ 2) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  rw [show ENNReal.ofReal (C₂ * (T * (b - a) + ↑N * Real.log (2 + P) ^ 2)) =
        e (C₂ * T * (b - a)) + ↑N * e (C₂ * L ^ 2) from hsplit_C2]
  have h_init_le : C₂ * T * (b - a) ≤ (C₂ * max 1 H) * (1 + M + s A) * w * L ^ 5 := by
    have hTb : T * (b - a) ≤ max 1 H * 1 :=
      mul_le_mul hT_le hba1 hba0 (zero_le_one.trans (le_max_left 1 H))
    calc C₂ * T * (b - a) = C₂ * (T * (b - a)) := by ring
      _ ≤ C₂ * max 1 H := by simpa using mul_le_mul_of_nonneg_left hTb hC₂
      _ = (C₂ * max 1 H) * 1 := by ring
      _ ≤ (C₂ * max 1 H) * ((1 + M + s A) * w * L ^ 5) :=
          mul_le_mul_of_nonneg_left h1M (mul_nonneg hC₂ (zero_le_one.trans (le_max_left 1 H)))
      _ = _ := by ring
  let C_tot := C₂ * max 1 H + C₂ + C₃ + C₄
  have h_w_tot : e (C₂ * T * (b - a)) + e (C₃ * (1 + M + s A) * w * L ^ 5) + e (C₄ * (1 + M + s A) * w * L ^ 5) ≤
      e (C_tot * (1 + M + s A) * w * L ^ 5) := by
    refine (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal h_init_le) le_rfl) le_rfl).trans ?_
    dsimp only [e]
    have hMA0 : 0 ≤ (1 + M + s A) * w * L ^ 5 := zero_le_one.trans h1M
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp only [C_tot]; nlinarith
  have h_N_tot : (N : ℝ≥0∞) * e (C₂ * L ^ 2) ≤ ↑N * e (C_tot * L ^ 2) :=
    mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith [mul_nonneg hC₂ (zero_le_one.trans (le_max_left (1 : ℝ) H))]) (sq_nonneg L)))
  have h_K_tot : (∫⁻ t in Icc a b, e ‖K t‖) * e (C₂ * L ^ 2 / w) +
      (∫⁻ t in Icc a b, e ‖K t‖) * e (C₃ * L ^ 2 / w) +
      (∫⁻ t in Icc a b, e ‖K t‖) * e (C₄ * L ^ 2 / w) ≤
      (∫⁻ t in Icc a b, e ‖K t‖) * e (C_tot * L ^ 2 / w) := by
    rw [← mul_add, ← mul_add]
    refine mul_le_mul' le_rfl ?_
    dsimp only [e]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hw0.le
    rw [← add_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by dsimp only [C_tot]; linarith [mul_nonneg hC₂ (zero_le_one.trans (le_max_left (1 : ℝ) H))]) (sq_nonneg L)
  calc e (C₂ * T * (b - a)) + ↑N * e (C₂ * L ^ 2) + (∫⁻ t in Icc a b, e ‖K t‖) * e (C₂ * L ^ 2 / w) +
        (e (C₃ * (1 + M + s A) * w * L ^ 5) + (∫⁻ t in Icc a b, e ‖K t‖) * e (C₃ * L ^ 2 / w)) +
        (e (C₄ * (1 + M + s A) * w * L ^ 5) + (∫⁻ t in Icc a b, e ‖K t‖) * e (C₄ * L ^ 2 / w))
    _ = (e (C₂ * T * (b - a)) + e (C₃ * (1 + M + s A) * w * L ^ 5) + e (C₄ * (1 + M + s A) * w * L ^ 5)) +
        ↑N * e (C₂ * L ^ 2) +
        ((∫⁻ t in Icc a b, e ‖K t‖) * e (C₂ * L ^ 2 / w) +
         (∫⁻ t in Icc a b, e ‖K t‖) * e (C₃ * L ^ 2 / w) +
         (∫⁻ t in Icc a b, e ‖K t‖) * e (C₄ * L ^ 2 / w)) := by ac_rfl
    _ ≤ e (C_tot * (1 + M + s A) * w * L ^ 5) + ↑N * e (C_tot * L ^ 2) +
        (∫⁻ t in Icc a b, e ‖K t‖) * e (C_tot * L ^ 2 / w) :=
        add_le_add (add_le_add h_w_tot h_N_tot) h_K_tot
end
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
