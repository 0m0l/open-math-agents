import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
open MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology NNReal
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
noncomputable section
def H1 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→ HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u=>1-⟪n,u⟫;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let c:=Icc
∃ C≥0,∀ M≥1,∀ A≥1,∀ P≥3,
∀(f:Density)(E B:Field) T (G:_→_→_)(Z K:_→_),0<T→ T≤H→ let J:=c 0 T;let L:=Real.log (2+P)
let R:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t;(∀ y,G y 0=y)→ ContDiffOn ℝ ∞ (fun(t,x,p)=>(f (t,x,p),E (t,x),B (t,x))) (J×ˢuniv)→ ContinuousOn K J→(∀ t∈J,(∀ y,(f (t,y)≠0→1024*q y.2≤P)∧let z:=G y t;f (t,z)=g y∧R (G y) (E (t,z.1)+cross (v z.2) (B (t,z.1))) t)∧Surjective (G · t)∧R Z (K t) t∧(∫⁻z,e (q z.2*f (t,z)))≤e V)→
let ib:=fun U=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈c (2^n/8) (8*2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A*(y-x)*P^2*L/2^n
ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b I w,0≤a→a≤b→b≤T→0<I→b-a≤I→1≤w→w≤P→I≤(w/P)^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w))→
∀(sel:Set (Fin 4→ℕ)),(∫⁻t in c a b,∫⁻u in Ioo 0 t,∫⁻n,(∫⁻p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let m:=n.1-v p;let k:=d n.1 (v p);e (f (u,y,p)*|∑'j:Fin 4→ℕ,{j|j∉sel∨j 1<j 2+10}.indicator (fun j=>∏ i,let τ:=fun m=>Real.smoothTransition (2^m*![(q p)⁻¹,s (k/2),s (d n.1 l/2),r/max 1 T] i-1);τ (j i+1)-τ (j i)) j| *k⁻¹^2*((q p)⁻¹^2*‖d n.1 l • m+⟪l,m⟫ • n.1‖))) ∂μ)≤e (C*(P*s I+(M+s A)*I*P^2*L/w))
def H2 : Prop := let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u=>1-⟪n,u⟫;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let c:=Icc
let o:ℕ→ℝ:=(2⁻¹^·);let γ:=fun n=>c (o n^2/2) (8*o n^2);let χ:=fun p(x:ℝ≥0∞)=>{_u:ℕ|p}.indicator (fun _=>x) 0
∀ P≥1,∀(f:Density)(E B:Field) T (Z:ℝ→Phase)(K:_→_),0<T→ let J:=c 0 T;let Γ:=fun x n=>‖E x+cross n (B x)‖+|⟪n,B x⟫|;
let F:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x))
ContDiffOn ℝ ∞ (fun(t,x,p)=>(f (t,x,p),E (t,x),B (t,x))) (J×ˢuniv)→ ContinuousOn K J→(∀ t∈J,HasDerivWithinAt Z (v (Z t).2,K t) J t∧∀ y,0≤f (t,y)∧(f (t,y)≠0→1024*q y.2≤P))→
∀ a b w,0≤a→a≤b→b≤T→1≤w→w≤P→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w))→
let OS:=fun N=>let rg:=Finset.range N;∑np∈rg.filter ((2:ℝ)^·≤2*P),∑nf∈rg,∑nt∈rg.filter (·≤nf+14),∑j∈rg,∑'nr:ℕ,∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let l:=v (Z t).2;χ (r/(max 1 T*o nr)∈c 2⁻¹ 2∧d n.1 l∈γ nf) (e (r^2)*∫⁻p in {p|q p/2^np∈c 2⁻¹ 2∧d n.1 (v p)∈γ nt∧d l (v p)∈γ j},let y:=(Z t).1-r • n.1;let m:=n.1-v p;let k:=d n.1 (v p);let β:=fderiv ℝ v p (F (u,y,p));let η:=⟪n.1,β⟫ • m-k • β;e (f (u,y,p)*‖d n.1 l • η+⟪l,η⟫ • n.1‖/(r*k^2)))) ∂μ
∀(sel:Set (Fin 4→ℕ))(N:ℕ),8192*P≤2^N→
(∫⁻t in c a b,∫⁻u in Ioo 0 t,∫⁻n,(∫⁻p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let m:=n.1-v p;let k:=d n.1 (v p);let β:=fderiv ℝ v p (F (u,y,p));let η:=⟪n.1,β⟫ • m-k • β;e (f (u,y,p)*|∑'j:Fin 4→ℕ,{j|j∉sel∨j 1<j 2+10}.indicator (fun j=>∏ i,let τ:=fun m=>Real.smoothTransition (2^m*![(q p)⁻¹,s (k/2),s (d n.1 l/2),r/max 1 T] i-1);τ (j i+1)-τ (j i)) j| *k⁻¹^2*(r*‖d n.1 l • η+⟪l,η⟫ • n.1‖))) ∂μ)≤OS N+e 10240*∑'k:Fin 4→ℕ,let p:=64*2^k 0;∑ m,∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let y:=(Z t).1-r • n.1;χ (p≤P∧k 2≤k 0+6∧k 2+4≤k 1∧r/(max 1 T*o (k 3))∈c 2⁻¹ 2∧d n.1 (v (Z t).2)∈γ (k 2)) (e (o (k 2)/p*r)*![e ‖B (u,y)‖,χ (k∉sel∧k 1≤k 0+6) (e (Γ (u,y) n.1/o (k 1)^2))] m*∫⁻p in {p|q p/2^k 0∈c 2⁻¹ 2∧d n.1 (v p)∈γ (k 1)},e (f (u,y,p)))) ∂μ
def H3 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→ HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u=>1-⟪n,u⟫;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let c:=Icc
let o:ℕ→ℝ:=(2⁻¹^·);let γ:=fun n=>c (o n^2/2) (8*o n^2);let χ:=fun p(x:ℝ≥0∞)=>{_u:ℕ|p}.indicator (fun _=>x) 0
∃ C≥0,∀ M≥1,∀ A≥1,∀ P≥3,
∀(f:Density)(E B:Field) T (G:_→_→_)(Z K:_→_),0<T→ T≤H→ let J:=c 0 T;let L:=Real.log (2+P)
let Γ:=fun x n=>‖E x+cross n (B x)‖+|⟪n,B x⟫|;let R:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t;(∀ y,G y 0=y)→ ContDiffOn ℝ ∞ (fun(t,x,p)=>(f (t,x,p),E (t,x),B (t,x))) (J×ˢuniv)→ ContinuousOn K J→(∀ t∈J,(∀ y,(f (t,y)≠0→1024*q y.2≤P)∧let z:=G y t;f (t,z)=g y∧R (G y) (E (t,z.1)+cross (v z.2) (B (t,z.1))) t)∧Surjective (G · t)∧R Z (K t) t∧∀ x,e V≥(∫⁻z,e (q z.2*f (t,z)))+(∫⁻y,e (‖B (t,y)‖^2))+∫⁻u in c 0 t,∫⁻n,e ((t-u)^2*Γ (u,x-(t-u) • n.1) n.1^2) ∂μ)→
let ib:=fun U=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈c (2^n/8) (8*2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A*(y-x)*P^2*L/2^n
ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b I w,0≤a→a≤b→b≤T→0<I→b-a≤I→1≤w→w≤P→I≤(w/P)^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w))→
let OS:=fun N=>let rg:=Finset.range N;∑np∈rg.filter ((2:ℝ)^·≤2*P),∑nf∈rg,∑nt∈rg.filter (·≤nf+14),∑j∈rg,∑'nr:ℕ,∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let l:=v (Z t).2;χ (r/(max 1 T*o nr)∈c 2⁻¹ 2∧d n.1 l∈γ nf) (e (r^2)*∫⁻p in {p|q p/2^np∈c 2⁻¹ 2∧d n.1 (v p)∈γ nt∧d l (v p)∈γ j},let y:=(Z t).1-r • n.1;let m:=n.1-v p;let k:=d n.1 (v p);let β:=fderiv ℝ v p (E (u,y)+cross (v p) (B (u,y)));let η:=⟪n.1,β⟫ • m-k • β;e (f (u,y,p)*‖d n.1 l • η+⟪l,η⟫ • n.1‖/(r*k^2)))) ∂μ
∃ N:ℕ,8192*P≤2^N∧OS N≤e (C*(P*s I+(M+s A)*I*P^2*L/w))
section
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 :=
by
  intro h1 h2 h3 g V H hg_sm hg_cp hg_nn hV s q v d μ e c o b₀ χ
  dsimp only [H1] at h1; dsimp only [H2] at h2; dsimp only [H3] at h3
  obtain ⟨C₁, hC₁, h1⟩ := h1 g V H hg_sm hg_cp hg_nn hV
  obtain ⟨C₃, hC₃, h3⟩ := h3 g V H hg_sm hg_cp hg_nn hV
  let C : ℝ := C₁ + C₃
  have hC_nn : 0 ≤ C := add_nonneg hC₁ hC₃
  refine ⟨C, hC_nn, ?_⟩
  intro M hM A hA P hP3 f E B T G Z K hTpos hTH J L G₀ R hG0 hfEB hK_c hen ib hibZ hibG
    a b I w ha0 hab hbT hI0 hba hw1 hwP hIP hZ_bd sel
  have hP1 : (1 : ℝ) ≤ P := by linarith
  have hen_ph : ∀ t ∈ J,
      (∀ y, (f (t, y) ≠ 0 → 1024 * q y.2 ≤ P) ∧
        let z := G y t; f (t, z) = g y ∧ R (G y) (E (t, z.1) + cross (v z.2) (B (t, z.1))) t) ∧
      Surjective (G · t) ∧ R Z (K t) t ∧ (∫⁻ z, e (q z.2 * f (t, z))) ≤ e V :=
    fun t ht => ⟨(hen t ht).1, (hen t ht).2.1, (hen t ht).2.2.1,
      le_self_add.trans (le_self_add.trans ((hen t ht).2.2.2 0))⟩
  have hf_nn : ∀ t ∈ J, ∀ y, 0 ≤ f (t, y) := by
    intro t ht y
    obtain ⟨z, rfl⟩ := (hen t ht).2.1 y
    rw [((hen t ht).1 z).2.1]
    exact hg_nn z
  have hnog : ∀ t ∈ J, HasDerivWithinAt Z (v (Z t).2, K t) J t ∧
      ∀ y, 0 ≤ f (t, y) ∧ (f (t, y) ≠ 0 → 1024 * q y.2 ≤ P) :=
    fun t ht => ⟨(hen t ht).2.2.1, fun y => ⟨hf_nn t ht y, ((hen t ht).1 y).1⟩⟩
  have hb1 := h1 M hM A hA P hP3 f E B T G Z K hTpos hTH hG0 hfEB hK_c hen_ph hibZ hibG
    a b I w ha0 hab hbT hI0 hba hw1 hwP hIP hZ_bd sel
  obtain ⟨N, hN, hb3⟩ := h3 M hM A hA P hP3 f E B T G Z K hTpos hTH hG0 hfEB hK_c hen hibZ hibG
    a b I w ha0 hab hbT hI0 hba hw1 hwP hIP hZ_bd
  have hb2 := h2 P hP1 f E B T Z K hTpos hfEB hK_c hnog
    a b w ha0 hab hbT hw1 hwP hZ_bd sel N hN
  try dsimp only at hb1
  try dsimp only at hb2
  try dsimp only at hb3
  rw [Fin.sum_univ_two]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (add_le_add hb1 (hb2.trans (add_le_add hb3 le_rfl))).trans ?_
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  have hL0 : 0 ≤ L := by dsimp [L]; exact Real.log_nonneg (by linarith)
  let W := P * s I + (M + s A) * I * P ^ 2 * L / w
  have hW_nn : 0 ≤ W := by dsimp [W, s]; positivity
  dsimp only [e, C]
  rw [← ENNReal.ofReal_add (mul_nonneg hC₁ hW_nn) (mul_nonneg hC₃ hW_nn)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))
end
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
