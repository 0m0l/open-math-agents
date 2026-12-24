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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
open MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
noncomputable section

private lemma cross_smul_right_loc (a b : Vec) (r : ℝ) : cross a (r • b) = r • cross a b := by
  ext m; fin_cases m <;> simp [cross] <;> ring

private lemma continuousCross_loc : Continuous (fun z : Vec × Vec => cross z.1 z.2) := by
  apply (show ContDiff ℝ 1 _ from ?_).continuous
  apply contDiff_euclidean.mpr
  intro i; fin_cases i
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 1 * z.2 2 - z.1 2 * z.2 1); fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 2 * z.2 0 - z.1 0 * z.2 2); fun_prop
  · change ContDiff ℝ 1 (fun z : Vec × Vec => z.1 0 * z.2 1 - z.1 1 * z.2 0); fun_prop

private lemma continuousV_loc : Continuous (fun p : Vec => (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p) :=
  ((Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2))).inv₀
    (fun p => (Real.sqrt_pos.2 (show 0 < 1 + ‖p‖ ^ 2 by positivity)).ne')).smul continuous_id

private lemma am_add_loc (w : ℝ) (p h₁ h₂ : Vec) :
    (w / ‖p‖) • ((h₁ + h₂) - ⟪‖p‖⁻¹ • p, h₁ + h₂⟫ • (‖p‖⁻¹ • p)) =
      (w / ‖p‖) • (h₁ - ⟪‖p‖⁻¹ • p, h₁⟫ • (‖p‖⁻¹ • p)) +
      (w / ‖p‖) • (h₂ - ⟪‖p‖⁻¹ • p, h₂⟫ • (‖p‖⁻¹ • p)) := by
  rw [inner_add_right]; module

private lemma am_smul_loc (w r : ℝ) (p h : Vec) :
    (w / ‖p‖) • ((r • h) - ⟪‖p‖⁻¹ • p, r • h⟫ • (‖p‖⁻¹ • p)) =
      r • ((w / ‖p‖) • (h - ⟪‖p‖⁻¹ • p, h⟫ • (‖p‖⁻¹ • p))) := by
  rw [inner_smul_right, mul_smul, ← smul_sub, smul_comm]

private lemma am_sum_loc {ι : Type*} (s : Finset ι) (w : ℝ) (p : Vec) (g : ι → Vec) :
    (w / ‖p‖) • ((∑ j ∈ s, g j) - ⟪‖p‖⁻¹ • p, ∑ j ∈ s, g j⟫ • (‖p‖⁻¹ • p)) =
      ∑ j ∈ s, (w / ‖p‖) • (g j - ⟪‖p‖⁻¹ • p, g j⟫ • (‖p‖⁻¹ • p)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, am_add_loc, ih]

private lemma norm_high_band_loc {p : Vec} {w : ℝ} (hw16 : 16 ≤ w)
    (hq : w / 8 ≤ Real.sqrt (1 + ‖p‖ ^ 2)) : w / 16 ≤ ‖p‖ := by
  have hsq : (w / 8) ^ 2 ≤ 1 + ‖p‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hq 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have h2 : (w / 16) ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith
  have h3 := Real.sqrt_le_sqrt h2
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (norm_nonneg p)] at h3

def H1 : Prop := ∀(g:Phase→ℝ) D H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→0≤D→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let bd:=fun w:ℝ=>Icc (w/8) (8*w)
let Ur:=fun(f:Density)(E B:Field) Z t=>∫ n,(∫ u in Ioo 0 t,∫ p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let k:=d n.1 u';let b:=fderiv ℝ v p (E (u,y)+cross u' (B (u,y)));let h:=(q p*k)⁻¹^2 • m+(r/k^2) • (⟪n.1,b⟫ • m-k • b);f (u,y,p) • (d n.1 l • h+⟪l,h⟫ • n.1)) ∂μ
let dw:=fun a b l t:ℝ=>min 1 (max 0 ((t-a)/l))-min 1 (max 0 ((t-(b-l))/l));let am:=fun(w:ℝ) p h=>(w/‖p‖) • (h-⟪‖p‖⁻¹ • p,h⟫ • (‖p‖⁻¹ • p))
∃ C≥0,∀ M A P,let L:=Real.log (2+P);1≤M→1≤A→1≤P→1≤L→∀(f:Density)(E B:Field) T (G:Phase→ℝ→Phase) Z K,T∈Icc 0 H→
let J:=Icc 0 T;let dr:=fun(U:ℝ→Phase) K=>∀ t∈J,HasDerivWithinAt U (v (U t).2,K t) J t
let ib:=fun U:ℝ→Phase=>∀(n:ℕ) a b,Icc a b⊆J→a≤b→(∀ t∈Icc a b,q (U t).2∈bd (2^n))→‖(U b).2-(U a).2‖≤M*P*s (b-a)+A*(b-a)*(P^2*L/2^n)
(∀ y,G y 0=y∧(∀ t∈J,f (t,G y t)=g y)∧dr (G y) (fun t=>E (t,(G y t).1)+cross (v (G y t).2) (B (t,(G y t).1))))→
ContDiffOn ℝ ∞ f (J×ˢuniv)→ ContDiffOn ℝ ∞ (fun x=>(E x,B x)) (J×ˢuniv)→(∃ S,IsCompact S∧∀ t∈J,tsupport (f∘(t,·))⊆S)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧(∫⁻z,e (q z.2*f (t,z)))≤e D∧(∫⁻x,e (‖B (t,x)‖^2))≤e (2*D)∧∀ x,(∫⁻u in Icc 0 t,∫⁻n,(let r:=t-u;let y:=x-r • n.1;let b:=B (u,y);e (r^2*(‖E (u,y)+cross n.1 b‖+|⟪n.1,b⟫|)^2)+e (r^2)*∫⁻p,e (q p*d n.1 (v p)*f (u,y,p))) ∂μ)≤e (4*D))→
ContinuousOn K J→dr Z K→ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b w,Icc a b⊆J→a≤b→b-a≤(w/P)^2→w∈Icc 1 P→P≤w^2→(∀ t∈Icc a b,q (Z t).2∈bd w∧w/16≤‖(Z t).2‖)→
∀(N:ℕ)(x y l:Fin N→ℝ),let U:=fun m t=>dw (x m) (y m) (l m) t • am w (Z t).2 (Ur f E B Z t)
(∀ m,0<l m∧2*l m≤y m-x m∧Icc (x m) (y m)⊆Icc a b)→Pairwise (Disjoint on fun i=>Ioo (x i) (y i))→
(∀ m,IntegrableOn (U m) (Ioo 0 T))∧(∑ m,e ‖∫t in Ioo 0 T,U m t‖)≤e (C*(1+M+s A)*w*L^5)+↑N*e (C*L^2)+(∫⁻t in Icc a b,e ‖K t‖)*e (C*L^2/w)

def H2 : Prop :=
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let e:=ENNReal.ofReal;let o:=fun p:Vec=>‖p‖⁻¹ • p;let bd:=fun w:ℝ=>Icc (w/8) (8*w)
let cr:=fun a l t:ℝ=>min 1 (max 0 ((t-a)/l));let dw:=fun a b l t:ℝ=>cr a l t-cr (b-l) l t
let am:=fun w:ℝ=>fun p h:Vec=>(w/‖p‖) • (h-⟪‖p‖⁻¹ • p,h⟫ • (‖p‖⁻¹ • p))
(∀(f₀:Phase→ℝ)(f:Density)(E B:Field) T P (G:Phase→ℝ→Phase),ContDiff ℝ ∞ f₀→HasCompactSupport f₀→0≤f₀→0≤T→1≤P→
  let J:=Icc 0 T;ContDiffOn ℝ ∞ f (J×ˢuniv)→ ContDiffOn ℝ ∞ (fun x=>(E x,B x)) (J×ˢuniv)→(∃ K,IsCompact K∧∀ t∈J,tsupport (f∘(t,·))⊆K)→
  (∀ z,G z 0=z∧∀ t∈J,f (t,G z t)=f₀ z∧HasDerivWithinAt (G z) (v (G z t).2,E (t,(G z t).1)+cross (v (G z t).2) (B (t,(G z t).1))) J t)→
  (∀ t∈J,Surjective (G · t)∧∀ y,f (t,y)≠0→1024*q y.2≤P)→∀ z∈tsupport f₀,∀ t∈J,q (G z t).2≤P)∧
∀ H C₁ M A:ℝ,0≤C₁→1≤M→1≤A→∃ C>0,∀ᶠ P in atTop,∀ T (Z:ℝ→Phase)(Kz:ℝ→Vec),T∈Icc 0 H→
let J:=Icc 0 T;let L:=Real.log (2+P)
ContinuousOn Z J→ ContinuousOn Kz J→(∀ t∈J,HasDerivWithinAt Z (v (Z t).2,Kz t) J t)→
(∀(n:ℕ) c d,Icc c d⊆J→c≤d→(∀ t∈Icc c d,q (Z t).2∈bd (2^n))→‖(Z d).2-(Z c).2‖≤M*P*s (d-c)+A*(d-c)*(P^2*L/2^n))→
∀(n:ℕ) c d δ,let x:=(2:ℝ)^n;Icc c d⊆J→c≤d→d-c≤(x/P)^2→P^(3/5:ℝ)≤x→x≤P→x^(-3/5:ℝ)≤δ→δ≤1→(∀ t∈Icc c d,q (Z t).2∈bd x)→
(∃ Kb:ℝ→Vec,(∀ t∈Ioo 0 T,‖Kb t‖≤C₁)∧∀(N:ℕ)(a b l:ℕ→ℝ),(∀ m<N,0<l m∧2*l m≤b m-a m∧Icc (a m) (b m)⊆Icc c d)→
  (↑(Finset.range N):Set ℕ).Pairwise (fun m₁ m₂=>Disjoint (Ioo (a m₁) (b m₁)) (Ioo (a m₂) (b m₂)))→
  (∀ m<N,IntegrableOn (fun t=>dw (a m) (b m) (l m) t • am x (Z t).2 (Kz t-Kb t)) (Ioo 0 T))∧
  (∑ m∈Finset.range N,e ‖∫t in Ioo 0 T,dw (a m) (b m) (l m) t • am x (Z t).2 (Kz t-Kb t)‖)≤
    e (C₁*x*L^5)+↑N*e (C₁*L^2)+e (C₁*x*s x*L)*e (C₁*L^2/x))→
∃ N:ℕ,∃ τ,↑N≤C*L^6/δ∧τ 0=c∧τ N=d∧StrictMonoOn τ (Iic N)∧∀ m<N,∀ u∈Icc (τ m) (τ (m+1)),‖o (Z u).2-o (Z (τ m)).2‖≤δ

section
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  classical
  intro h1 h2 ι _ f₀ k wc H C₀ M A hf₀ hC₀ hM hA
  let s := Real.sqrt
  let q := fun p : Vec => s (1 + ‖p‖ ^ 2)
  let v := fun p : Vec => (q p)⁻¹ • p
  let μ : Measure (Metric.sphere (0 : Vec) 1) := (volume : Measure Vec).toSphere
  let e := ENNReal.ofReal
  let Ur := fun (g : Density) (E B : Field) (Z : ℝ → Phase) t =>
    ∫ n, (∫ u in Ioo 0 t, ∫ p, let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2
      let u' := v p; let m := n.1 - u'; let d₀ := 1 - ⟪n.1, u'⟫
      let b := fderiv ℝ v p (E (u, y) + cross u' (B (u, y)))
      let h := ((q p * d₀)⁻¹ ^ 2) • m + (r / d₀ ^ 2) • (⟪n.1, b⟫ • m - d₀ • b)
      g (u, y, p) • ((1 - ⟪n.1, l⟫) • h + ⟪l, h⟫ • n.1)) ∂μ
  let cr := fun a l t : ℝ => min 1 (max 0 ((t - a) / l))
  let dw := fun a b l t : ℝ => cr a l t - cr (b - l) l t
  let am := fun w : ℝ => fun p h : Vec => (w / ‖p‖) • (h - ⟪‖p‖⁻¹ • p, h⟫ • (‖p‖⁻¹ • p))
  choose C₁ hC₁ h1_j using fun j : ι =>
    h1 (f₀ j) C₀ H (hf₀ j).1 (hf₀ j).2.1 (hf₀ j).2.2 hC₀
  let S_coef : ℝ := ∑ i' : ι, (|k i'| * C₀ +
    ∑ j : ι, |k i' * wc j / (4 * Real.pi)| * C₁ j)
  have hS_nn : 0 ≤ S_coef :=
    Finset.sum_nonneg fun i' _ => add_nonneg (mul_nonneg (abs_nonneg _) hC₀)
      (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC₁ j))
  let C_fam : ℝ := (1 + C₀) * (1 + M + s A) * (1 + S_coef)
  have hC_fam_nn : 0 ≤ C_fam := by dsimp [C_fam]; positivity
  obtain ⟨hcap_thm, hpart_thm⟩ := h2
  obtain ⟨C, hC_pos, ev2⟩ := hpart_thm H C_fam M A hC_fam_nn hM hA
  refine ⟨C, hC_pos, ?_⟩
  have ev_P1 : ∀ᶠ P : ℝ in atTop, 1 ≤ P := eventually_ge_atTop 1
  have ev_L1 : ∀ᶠ P : ℝ in atTop, 1 ≤ Real.log (2 + P) :=
    (Real.tendsto_log_atTop.comp (tendsto_const_nhds.add_atTop tendsto_id)).eventually_ge_atTop 1
  have ev_16 : ∀ᶠ P : ℝ in atTop, 16 ≤ P ^ (3 / 5 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 5)).eventually_ge_atTop 16
  filter_upwards [ev2, ev_P1, ev_L1, ev_16] with P hp2 hP1 hL1 hP16
  intro f E B T G hTH J L F _o _qb _E' _B' hEB hspec hkirch i z Z hz
  have hE_sm : ContDiffOn ℝ ∞ E (J ×ˢ univ) := contDiff_fst.comp_contDiffOn hEB
  have hB_sm : ContDiffOn ℝ ∞ B (J ×ˢ univ) := contDiff_snd.comp_contDiffOn hEB
  have hEB_j : ∀ j : ι, ContDiffOn ℝ ∞ (fun x => ((k j • E) x, (k j • B) x)) (J ×ˢ univ) :=
    fun j => (hE_sm.const_smul (k j)).prodMk (hB_sm.const_smul (k j))
  have hflow_j : ∀ j : ι, ∀ y : Phase,
      G j y 0 = y ∧ (∀ t ∈ J, f j (t, G j y t) = f₀ j y) ∧
      ∀ t ∈ J, HasDerivWithinAt (G j y) (v (G j y t).2,
        (k j • E) (t, (G j y t).1) + cross (v (G j y t).2) ((k j • B) (t, (G j y t).1))) J t := by
    intro j y
    refine ⟨(hspec j).2.2.1 y |>.1, (fun t ht => ((hspec j).2.2.1 y).2 t ht |>.1), fun t ht => ?_⟩
    have ho := ((hspec j).2.2.1 y).2 t ht |>.2
    rwa [show k j • F t (G j y t) = (k j • E) (t, (G j y t).1) + cross (v (G j y t).2) ((k j • B) (t, (G j y t).1))
      by dsimp [F]; rw [smul_add, cross_smul_right_loc]] at ho
  have hcap_z : ∀ t ∈ J, q (G i z t).2 ≤ P :=
    hcap_thm (f₀ i) (f i) (k i • E) (k i • B) T P (G i)
      (hf₀ i).1 (hf₀ i).2.1 (hf₀ i).2.2 hTH.1 hP1
      (hspec i).1 (hEB_j i) (hspec i).2.1
      (fun y => ⟨(hflow_j i y).1, fun t ht => ⟨(hflow_j i y).2.1 t ht, (hflow_j i y).2.2 t ht⟩⟩)
      (fun t ht => ⟨((hspec i).2.2.2 t ht).1, ((hspec i).2.2.2 t ht).2.1⟩)
      z hz
  refine ⟨hcap_z, ?_⟩
  intro n c d δ x hqb hdc hPx hxP hδ1 hδ2
  let Kz : ℝ → Vec := fun t => k i • F t (Z t)
  have hZ_ode : ∀ t ∈ J, HasDerivWithinAt Z (v (Z t).2, Kz t) J t :=
    fun t ht => ((hspec i).2.2.1 z).2 t ht |>.2
  have hZ_cont : ContinuousOn Z J := fun t ht => (hZ_ode t ht).continuousWithinAt
  have hF_cont : ContinuousOn (fun t => F t (Z t)) J := by
    have h1 : ContinuousOn (fun t => (t, (Z t).1)) J := continuousOn_id.prodMk hZ_cont.fst
    have hEc := hE_sm.continuousOn.comp h1 (fun t ht => ⟨ht, mem_univ _⟩)
    have hBc := hB_sm.continuousOn.comp h1 (fun t ht => ⟨ht, mem_univ _⟩)
    exact hEc.add (continuousCross_loc.comp_continuousOn ((continuousV_loc.comp_continuousOn hZ_cont.snd).prodMk hBc))
  have hKz_cont : ContinuousOn Kz J := hF_cont.const_smul (k i)
  obtain ⟨⟨Ub, hUb⟩, hL1_i, hib_i⟩ := hkirch i z hz
  have hib_all : ∀ j : ι, ∀ y ∈ tsupport (f₀ j), ∀ (m : ℕ) c' d',
      Icc c' d' ⊆ J → c' ≤ d' → (∀ t ∈ Icc c' d', q ((Prod.snd ∘ G j y) t) ∈ Icc (2 ^ m / 8) (8 * 2 ^ m)) →
        ‖(Prod.snd ∘ G j y) d' - (Prod.snd ∘ G j y) c'‖ ≤ M * P * s (d' - c') + A * (d' - c') * (P ^ 2 * L / 2 ^ m) :=
    fun j y hy m c' d' hsub hle hbd => (hkirch j y hy).2.2 m c' d' ⟨hsub, hle, hbd⟩
  have hx16 : 16 ≤ x := hP16.trans hPx
  have hx1 : 1 ≤ x := by linarith
  have hPx2 : P ≤ x ^ 2 := by
    have hp0 : 0 < P := zero_lt_one.trans_le hP1
    calc P = P ^ (1 : ℝ) := (Real.rpow_one P).symm
      _ ≤ P ^ (6 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_le hP1 (by norm_num)
      _ = (P ^ (3 / 5 : ℝ)) ^ 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; norm_num
      _ ≤ x ^ 2 := pow_le_pow_left₀ (Real.rpow_nonneg hp0.le _) hPx 2
  have hband_norm : ∀ t ∈ Icc c d, q (Z t).2 ∈ Icc (x / 8) (8 * x) ∧ x / 16 ≤ ‖(Z t).2‖ :=
    fun t ht => ⟨hqb.2.2 t ht, norm_high_band_loc hx16 (hqb.2.2 t ht).1⟩
  refine hp2 T Z Kz hTH hZ_cont hKz_cont hZ_ode
    (fun m c' d' hsub hle hbd => hib_i m c' d' ⟨hsub, hle, hbd⟩)
    n c d δ hqb.1 hqb.2.1 hdc hPx hxP hδ1 hδ2 hqb.2.2 ?_
  refine ⟨fun t => k i • Ub t, ?_, ?_⟩
  · intro t ht
    rw [norm_smul, Real.norm_eq_abs]
    have hi_le : |k i| * C₀ ≤ S_coef := by
      dsimp [S_coef]
      exact (le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg (k i * wc j / (4 * Real.pi))) (hC₁ j))).trans
        (Finset.single_le_sum
          (f := fun m : ι => |k m| * C₀ + ∑ j : ι, |k m * wc j / (4 * Real.pi)| * C₁ j)
          (fun m _ => add_nonneg (mul_nonneg (abs_nonneg _) hC₀)
            (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC₁ j))) (Finset.mem_univ i))
    calc |k i| * ‖Ub t‖ ≤ |k i| * C₀ := mul_le_mul_of_nonneg_left (hUb t ht).1 (abs_nonneg _)
      _ ≤ S_coef := hi_le
      _ ≤ 1 * 1 * (1 + S_coef) := by linarith
      _ ≤ C_fam := by
        dsimp [C_fam, s]
        gcongr
        · linarith
        · linarith [Real.sqrt_nonneg A]
  · intro N a b l hcell hdis
    have hj_res := fun j : ι =>
      h1_j j M A P hM hA hP1 hL1 (f j) (k j • E) (k j • B) T (G j) Z Kz hTH
        (hflow_j j) (hspec j).1 (hEB_j j) (hspec j).2.1 (hspec j).2.2.2
        hKz_cont hZ_ode (fun m c' d' hsub hle hbd => hib_i m c' d' ⟨hsub, hle, hbd⟩)
        (hib_all j) c d x hqb.1 hqb.2.1 hdc ⟨hx1, hxP⟩ hPx2 hband_norm
        N (fun m => a m) (fun m => b m) (fun m => l m) (fun m => hcell m m.2)
        (fun m₁ m₂ hne => hdis (Finset.mem_range.mpr m₁.2) (Finset.mem_range.mpr m₂.2) (Fin.val_ne_of_ne hne))
    let α : ι → ℝ := fun j => k i * wc j / (4 * Real.pi)
    have hdiff_eq : ∀ t ∈ Ioo 0 T,
        Kz t - k i • Ub t = ∑ j : ι, α j • Ur (f j) (k j • E) (k j • B) Z t := by
      intro t ht
      dsimp [Kz]
      rw [(hUb t ht).2, smul_add, add_sub_cancel_left, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; congr 1; dsimp [α]; ring
    have hterm_eq : ∀ m < N, ∀ t ∈ Ioo 0 T,
        dw (a m) (b m) (l m) t • am x (Z t).2 (Kz t - k i • Ub t) =
          ∑ j : ι, α j • (dw (a m) (b m) (l m) t • am x (Z t).2 (Ur (f j) (k j • E) (k j • B) Z t)) := by
      intro m _ t ht
      rw [hdiff_eq t ht]
      dsimp only [am]
      rw [am_sum_loc, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [am_smul_loc, smul_comm]
    refine ⟨?_, ?_⟩
    · intro m hm
      have hj_int (j : ι) : IntegrableOn (fun t => α j •
          (dw (a m) (b m) (l m) t • am x (Z t).2 (Ur (f j) (k j • E) (k j • B) Z t))) (Ioo 0 T) :=
        Integrable.smul (α j) ((hj_res j).1 ⟨m, hm⟩)
      have hsum_int : IntegrableOn (fun t => ∑ j : ι, α j •
          (dw (a m) (b m) (l m) t • am x (Z t).2 (Ur (f j) (k j • E) (k j • B) Z t))) (Ioo 0 T) :=
        integrable_finsetSum _ fun j _ => hj_int j
      exact hsum_int.congr_fun (fun t ht => (hterm_eq m hm t ht).symm) measurableSet_Ioo
    · have hint_m : ∀ m ∈ Finset.range N,
          e ‖∫ t in Ioo 0 T, dw (a m) (b m) (l m) t • am x (Z t).2 (Kz t - k i • Ub t)‖ ≤
            ∑ j : ι, e |α j| * e ‖∫ t in Ioo 0 T, dw (a m) (b m) (l m) t • am x (Z t).2 (Ur (f j) (k j • E) (k j • B) Z t)‖ := by
        intro m hm
        have hm' := Finset.mem_range.mp hm
        have hj_int (j : ι) : Integrable (fun t => α j •
            (dw (a m) (b m) (l m) t • am x (Z t).2 (Ur (f j) (k j • E) (k j • B) Z t))) (volume.restrict (Ioo 0 T)) :=
          Integrable.smul (α j) ((hj_res j).1 ⟨m, hm'⟩)
        rw [setIntegral_congr_fun measurableSet_Ioo (hterm_eq m hm'),
          integral_finsetSum Finset.univ (fun j _ => hj_int j)]
        have hn : ‖∑ j : ι, ∫ t in Ioo 0 T, α j •
              (dw (a m) (b m) (l m) t • am x (Z t).2 (Ur (f j) (k j • E) (k j • B) Z t))‖ ≤
            ∑ j : ι, |α j| * ‖∫ t in Ioo 0 T, dw (a m) (b m) (l m) t • am x (Z t).2 (Ur (f j) (k j • E) (k j • B) Z t)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [integral_smul, norm_smul, Real.norm_eq_abs]
        refine (ENNReal.ofReal_le_ofReal hn).trans_eq ?_
        dsimp [e]
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg (abs_nonneg _) (norm_nonneg _))]
        refine Finset.sum_congr rfl fun j _ => ENNReal.ofReal_mul (abs_nonneg _)
      have hswap : (∑ m ∈ Finset.range N, e ‖∫ t in Ioo 0 T, dw (a m) (b m) (l m) t • am x (Z t).2 (Kz t - k i • Ub t)‖) ≤
          ∑ j : ι, e |α j| * (e (C₁ j * (1 + M + s A) * x * L ^ 5) +
            ↑N * e (C₁ j * L ^ 2) + (∫⁻ t in Icc c d, e ‖Kz t‖) * e (C₁ j * L ^ 2 / x)) := by
        refine (Finset.sum_le_sum hint_m).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m => e ‖∫ t in Ioo 0 T, dw (a m) (b m) (l m) t • am x (Z t).2 (Ur (f j) (k j • E) (k j • B) Z t)‖) N]
        exact mul_le_mul' le_rfl (hj_res j).2
      have hL1_bound : (∫⁻ t in Icc c d, e ‖Kz t‖) ≤ e (C_fam * x * s x * L) := by
        refine (hL1_i c d x hqb ⟨hx1, hxP⟩ hdc).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : C₀ ≤ (1 + C₀) * (1 + S_coef) := by nlinarith
        calc C₀ * (1 + M + s A) * x * s x * L
          _ = C₀ * ((1 + M + s A) * x * s x * L) := by ring
          _ ≤ ((1 + C₀) * (1 + S_coef)) * ((1 + M + s A) * x * s x * L) :=
            mul_le_mul_of_nonneg_right h1 (by dsimp [s]; positivity)
          _ = C_fam * x * s x * L := by dsimp [C_fam]; ring
      have hsum_coef : ∑ j : ι, |α j| * C₁ j ≤ S_coef := by
        dsimp [S_coef, α]
        exact (le_add_of_nonneg_left (mul_nonneg (abs_nonneg (k i)) hC₀)).trans
          (Finset.single_le_sum
            (f := fun m : ι => |k m| * C₀ + ∑ j : ι, |k m * wc j / (4 * Real.pi)| * C₁ j)
            (fun m _ => add_nonneg (mul_nonneg (abs_nonneg _) hC₀)
              (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hC₁ j))) (Finset.mem_univ i))
      refine hswap.trans ?_
      have h_alg : (∑ j : ι, e |α j| * (e (C₁ j * (1 + M + s A) * x * L ^ 5) +
            ↑N * e (C₁ j * L ^ 2) + (∫⁻ t in Icc c d, e ‖Kz t‖) * e (C₁ j * L ^ 2 / x))) ≤
          (∑ j : ι, e |α j| * e (C₁ j * (1 + M + s A) * x * L ^ 5)) +
          ↑N * (∑ j : ι, e |α j| * e (C₁ j * L ^ 2)) +
          e (C_fam * x * s x * L) * (∑ j : ι, e |α j| * e (C₁ j * L ^ 2 / x)) := by
        calc
          _ ≤ ∑ j : ι, (e |α j| * e (C₁ j * (1 + M + s A) * x * L ^ 5) +
                ↑N * (e |α j| * e (C₁ j * L ^ 2)) +
                e (C_fam * x * s x * L) * (e |α j| * e (C₁ j * L ^ 2 / x))) := by
            refine Finset.sum_le_sum fun j _ => ?_
            simp only [mul_add]
            refine add_le_add (add_le_add le_rfl (le_of_eq (mul_left_comm _ _ _))) ?_
            rw [mul_left_comm (e |α j|)]
            exact mul_le_mul' hL1_bound le_rfl
          _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      refine h_alg.trans ?_
      have hs1 : (∑ j : ι, e |α j| * e (C₁ j * (1 + M + s A) * x * L ^ 5)) ≤ e (C_fam * x * L ^ 5) := by
        dsimp [e]
        simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by have := hC₁ j; positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (∑ j : ι, |α j| * (C₁ j * (1 + M + s A) * x * L ^ 5)) =
            (∑ j : ι, |α j| * C₁ j) * (1 + M + s A) * x * L ^ 5 := by
          rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        have h2 : (∑ j : ι, |α j| * C₁ j) * (1 + M + s A) ≤ C_fam := by
          calc (∑ j : ι, |α j| * C₁ j) * (1 + M + s A)
            _ ≤ (1 + S_coef) * (1 + M + s A) :=
              mul_le_mul_of_nonneg_right (by linarith) (by dsimp [s]; positivity)
            _ = 1 * (1 + M + s A) * (1 + S_coef) := by ring
            _ ≤ (1 + C₀) * (1 + M + s A) * (1 + S_coef) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (by dsimp [s]; positivity)) (by positivity)
            _ = C_fam := rfl
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
      have hcoef_le_fam : ∑ j : ι, |α j| * C₁ j ≤ C_fam := by
        have h1M : 1 ≤ (1 + C₀) * (1 + M + s A) :=
          one_le_mul_of_one_le_of_one_le (by linarith) (by dsimp [s]; linarith [Real.sqrt_nonneg A])
        calc ∑ j : ι, |α j| * C₁ j
          _ ≤ 1 * (1 + S_coef) := by linarith
          _ ≤ ((1 + C₀) * (1 + M + s A)) * (1 + S_coef) :=
            mul_le_mul_of_nonneg_right h1M (by positivity)
          _ = C_fam := rfl
      have hs2 : (∑ j : ι, e |α j| * e (C₁ j * L ^ 2)) ≤ e (C_fam * L ^ 2) := by
        dsimp [e]
        simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by have := hC₁ j; positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (∑ j : ι, |α j| * (C₁ j * L ^ 2)) = (∑ j : ι, |α j| * C₁ j) * L ^ 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_right hcoef_le_fam (sq_nonneg L)
      have hs3 : (∑ j : ι, e |α j| * e (C₁ j * L ^ 2 / x)) ≤ e (C_fam * L ^ 2 / x) := by
        dsimp [e]
        simp_rw [← ENNReal.ofReal_mul (abs_nonneg _)]
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by have := hC₁ j; positivity)]
        apply ENNReal.ofReal_le_ofReal
        have h1 : (∑ j : ι, |α j| * (C₁ j * L ^ 2 / x)) = ((∑ j : ι, |α j| * C₁ j) * L ^ 2) / x := by
          rw [Finset.sum_mul, Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [h1]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef_le_fam (sq_nonneg L)) (by positivity)
      exact add_le_add (add_le_add hs1 (mul_le_mul' le_rfl hs2)) (mul_le_mul' le_rfl hs3)
end
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
