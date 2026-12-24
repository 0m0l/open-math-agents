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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
open MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
noncomputable section
private lemma cr_lip (a l : ℝ) (hl : 0 < l) :
    ∃ K₀ : NNReal, LipschitzWith K₀ (fun t : ℝ => min 1 (max 0 ((t - a) / l))) := by
  let K₀ : NNReal := ⟨l⁻¹, inv_nonneg.mpr hl.le⟩
  have h1 : LipschitzWith K₀ (fun t : ℝ => (t - a) / l) := by
    intro x y
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ← sub_div, sub_sub_sub_cancel_right,
      abs_div, abs_of_pos hl, div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hl.le)]
    exact le_of_eq (by congr 1; exact (ENNReal.coe_nnreal_eq K₀).symm)
  exact ⟨_, (LipschitzWith.id.const_min 1).comp ((LipschitzWith.id.const_max 0).comp h1)⟩

private lemma dw_lip (a b l : ℝ) (hl : 0 < l) :
    ∃ K₀ : NNReal, LipschitzWith K₀ ((fun t => min 1 (max 0 ((t - a) / l))) - fun t => min 1 (max 0 ((t - (b - l)) / l))) := by
  obtain ⟨K₁, h1⟩ := cr_lip a l hl
  obtain ⟨K₂, h2⟩ := cr_lip (b - l) l hl
  exact ⟨K₁ + K₂, h1.sub h2⟩

private lemma dw_bounds {a b l : ℝ} (hl : 0 < l) (hlen : 2 * l ≤ b - a) (t : ℝ) :
    let ψ := ((fun t => min 1 (max 0 ((t - a) / l))) - fun t => min 1 (max 0 ((t - (b - l)) / l)))
    0 ≤ ψ t ∧ ψ t ≤ 1 := by
  dsimp only [Pi.sub_apply]
  have hmono : (t - (b - l)) / l ≤ (t - a) / l := (div_le_div_iff_of_pos_right hl).mpr (by linarith)
  have hle : min 1 (max 0 ((t - (b - l)) / l)) ≤ min 1 (max 0 ((t - a) / l)) :=
    min_le_min_left 1 (max_le_max_left 0 hmono)
  have hge0 : 0 ≤ min 1 (max 0 ((t - (b - l)) / l)) := le_min zero_le_one (le_max_left _ _)
  have hle1 : min 1 (max 0 ((t - a) / l)) ≤ 1 := min_le_left _ _
  exact ⟨sub_nonneg.mpr hle, by linarith⟩

private lemma dw_zero_outside {a b l t : ℝ} (hl : 0 < l) (hlen : 2 * l ≤ b - a) (ht : t ∉ Ioo a b) :
    ((fun t => min 1 (max 0 ((t - a) / l))) - fun t => min 1 (max 0 ((t - (b - l)) / l))) t = 0 := by
  dsimp only [Pi.sub_apply]
  rw [mem_Ioo, not_and_or] at ht
  rcases ht with hta | htb
  · have h1 : (t - a) / l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
    have h2 : (t - (b - l)) / l ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le
    simp [max_eq_left h1, max_eq_left h2]
  · have h1 : 1 ≤ (t - a) / l := (one_le_div hl).mpr (by linarith)
    have h2 : 1 ≤ (t - (b - l)) / l := (one_le_div hl).mpr (by linarith)
    simp [max_eq_right (zero_le_one.trans h1), max_eq_right (zero_le_one.trans h2), min_eq_left h1, min_eq_left h2]

private lemma dw_sum_le_one {N : ℕ} {x y l : Fin N → ℝ}
    (hcell : ∀ m, 0 < l m ∧ 2 * l m ≤ y m - x m)
    (hdis : ∀ i j, i ≠ j → y i ≤ x j ∨ y j ≤ x i) (t : ℝ) :
    (∑ m : Fin N, ((fun r => min 1 (max 0 ((r - x m) / l m))) -
      fun r => min 1 (max 0 ((r - (y m - l m)) / l m))) t) ≤ 1 := by
  classical
  let ψ := fun m : Fin N => ((fun r => min 1 (max 0 ((r - x m) / l m))) -
    fun r => min 1 (max 0 ((r - (y m - l m)) / l m))) t
  by_cases hex : ∃ m : Fin N, t ∈ Ioo (x m) (y m)
  · obtain ⟨m₀, hm₀⟩ := hex
    have hzero : ∀ m : Fin N, m ≠ m₀ → ψ m = 0 := by
      intro m hm
      apply dw_zero_outside (hcell m).1 (hcell m).2
      intro htm
      rcases hdis m m₀ hm with h1 | h2 <;> linarith [hm₀.1, hm₀.2, htm.1, htm.2]
    rw [Finset.sum_eq_single m₀ (fun m _ hm => hzero m hm) (fun h => (h (Finset.mem_univ m₀)).elim)]
    exact (dw_bounds (hcell m₀).1 (hcell m₀).2 t).2
  · push Not at hex
    rw [Finset.sum_eq_zero fun m _ => dw_zero_outside (hcell m).1 (hcell m).2 (hex m)]
    exact zero_le_one

private lemma sum_lintegral_le_loc {Ω : Type*} [MeasureSpace Ω] {N : ℕ} (f : Fin N → Ω → ℝ≥0∞) :
    (∑ m : Fin N, ∫⁻ p, f m p) ≤ ∫⁻ p, ∑ m : Fin N, f m p := by
  classical
  induction' (Finset.univ : Finset (Fin N)) using Finset.induction_on with i S hi ih
  · simp
  · simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

private lemma dw_label_sum_le {Ω : Type*} [MeasureSpace Ω] {N : ℕ} {x y l : Fin N → ℝ} {a b : ℝ}
    (hcell : ∀ m, 0 < l m ∧ 2 * l m ≤ y m - x m ∧ a ≤ x m ∧ y m ≤ b)
    (hdis : ∀ i j, i ≠ j → y i ≤ x j ∨ y j ≤ x i)
    (dm : Set Ω) (bt : Ω → ℝ) (F : Ω → ℝ≥0∞) :
    (∑ m : Fin N, ∫⁻ p, dm.indicator (fun p => ENNReal.ofReal
      (((fun r => min 1 (max 0 ((r - x m) / l m))) -
        fun r => min 1 (max 0 ((r - (y m - l m)) / l m))) (bt p)) * F p) p) ≤
      ∫⁻ p, (dm ∩ bt ⁻¹' Icc a b).indicator F p := by
  refine (sum_lintegral_le_loc _).trans (lintegral_mono fun p => ?_)
  by_cases hdm : p ∈ dm
  · simp only [Set.indicator_of_mem hdm]
    by_cases hbt : bt p ∈ Icc a b
    · rw [Set.indicator_of_mem (show p ∈ dm ∩ bt ⁻¹' Icc a b from ⟨hdm, hbt⟩), ← Finset.sum_mul]
      have hnn : ∀ m : Fin N, 0 ≤ ((fun r => min 1 (max 0 ((r - x m) / l m))) -
          fun r => min 1 (max 0 ((r - (y m - l m)) / l m))) (bt p) :=
        fun m => (dw_bounds (hcell m).1 (hcell m).2.1 (bt p)).1
      rw [← ENNReal.ofReal_sum_of_nonneg fun m _ => hnn m]
      have hle1 := ENNReal.ofReal_le_ofReal (dw_sum_le_one (fun m => ⟨(hcell m).1, (hcell m).2.1⟩) hdis (bt p))
      rw [ENNReal.ofReal_one] at hle1
      exact (mul_le_mul' hle1 le_rfl).trans_eq (one_mul _)
    · rw [Set.indicator_of_notMem (show p ∉ dm ∩ bt ⁻¹' Icc a b from fun h => hbt h.2)]
      refine le_of_eq (Finset.sum_eq_zero fun m _ => ?_)
      have hnot : bt p ∉ Ioo (x m) (y m) := fun hm =>
        hbt ⟨(hcell m).2.2.1.trans hm.1.le, hm.2.le.trans (hcell m).2.2.2⟩
      rw [dw_zero_outside (hcell m).1 (hcell m).2.1 hnot, ENNReal.ofReal_zero, zero_mul]
  · simp only [Set.indicator_of_notMem hdm, Finset.sum_const_zero,
      Set.indicator_of_notMem (show p ∉ dm ∩ bt ⁻¹' Icc a b from fun h => hdm h.1), le_refl]

private lemma dw_mass_sum_le {N : ℕ} {x y l : Fin N → ℝ} {a b T : ℝ}
    (hab : a ≤ b)
    (hcell : ∀ m, 0 < l m ∧ 2 * l m ≤ y m - x m ∧ a ≤ x m ∧ y m ≤ b)
    (hdis : ∀ i j, i ≠ j → y i ≤ x j ∨ y j ≤ x i) :
    (∑ m : Fin N, ∫ t in Ioo 0 T, |((fun r => min 1 (max 0 ((r - x m) / l m))) -
      fun r => min 1 (max 0 ((r - (y m - l m)) / l m))) t|) ≤ b - a := by
  let dw := fun m : Fin N => ((fun r => min 1 (max 0 ((r - x m) / l m))) -
    fun r => min 1 (max 0 ((r - (y m - l m)) / l m)))
  have hcont : ∀ m : Fin N, Continuous (dw m) := fun m => by
    obtain ⟨_, hL⟩ := dw_lip (x m) (y m) (l m) (hcell m).1
    exact hL.continuous
  have hsupp : ∀ m : Fin N, ∀ t ∉ Icc a b, dw m t = 0 := fun m t ht =>
    dw_zero_outside (hcell m).1 (hcell m).2.1 fun hm =>
      ht ⟨(hcell m).2.2.1.trans hm.1.le, hm.2.le.trans (hcell m).2.2.2⟩
  have hint_Icc : ∀ m : Fin N, IntegrableOn (fun t => |dw m t|) (Icc a b) :=
    fun m => (hcont m).abs.continuousOn.integrableOn_Icc
  have hint_all : ∀ m : Fin N, Integrable (fun t => |dw m t|) := by
    intro m
    have heq : (fun t => |dw m t|) = (Icc a b).indicator (fun t => |dw m t|) := by
      ext t
      by_cases ht : t ∈ Icc a b
      · simp [ht]
      · simp [ht, hsupp m t ht]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact hint_Icc m
  calc (∑ m : Fin N, ∫ t in Ioo 0 T, |dw m t|)
    _ ≤ ∑ m : Fin N, ∫ t, |dw m t| := Finset.sum_le_sum fun m _ =>
        setIntegral_le_integral (hint_all m) (ae_of_all _ fun _ => abs_nonneg _)
    _ = ∑ m : Fin N, ∫ t in Icc a b, |dw m t| := Finset.sum_congr rfl fun m _ =>
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by simp [hsupp m t ht]).symm
    _ = ∫ t in Icc a b, ∑ m : Fin N, dw m t := by
        rw [← integral_finsetSum _ fun m _ => hint_Icc m]
        refine setIntegral_congr_fun measurableSet_Icc fun t _ => Finset.sum_congr rfl fun m _ =>
          abs_of_nonneg (dw_bounds (hcell m).1 (hcell m).2.1 t).1
    _ ≤ ∫ _ in Icc a b, (1 : ℝ) := setIntegral_mono_on
        ((continuous_finsetSum _ fun m _ => hcont m).continuousOn.integrableOn_Icc)
        (integrableOn_const measure_Icc_lt_top.ne) measurableSet_Icc
        fun t _ => dw_sum_le_one (fun m => ⟨(hcell m).1, (hcell m).2.1⟩) hdis t
    _ = b - a := by
        simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma assoc6_loc (a b c d e f : ℝ≥0∞) :
    a + b + c + (d + e + f) = a + (b + c) + d + e + f := by ac_rfl

private lemma combine6_loc {a1 a2 a3 b1 b2 c0 c1 c2 : ℝ≥0∞}
    (ha : a1 + a2 ≤ b1) (hb : a3 ≤ b2) :
    a1 + (a2 + a3) + c0 + c1 + c2 ≤ (b1 + b2) + (c0 + c1 + c2) := by
  calc a1 + (a2 + a3) + c0 + c1 + c2 = ((a1 + a2) + a3) + (c0 + c1 + c2) := by ac_rfl
    _ ≤ (b1 + b2) + (c0 + c1 + c2) := add_le_add (add_le_add ha hb) le_rfl

def H1 : Prop := ∀(g:Phase→ℝ),ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal
let dc:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1)
∃ C≥0,∀ P≥1,∀(f:Density)(E B:Field)(T:ℝ)(G:_→ℝ→_)(Z:_→_)(K:_→_),0≤T→
let J:=Icc 0 T;let LF:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let dr:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧dr (G y) (LF (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧dr Z (K t) t)→ ContinuousOn K J→
∀ a b w,0≤a→b≤T→0<w→(∀ t∈Icc a b,w≤16*‖(Z t).2‖)→
let W:=fun t h=>let p:=(Z t).2;(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p)
let sc:=fun(r,n,p,u)=>∑'k:Fin 4→ℕ,if k 2+10≤k 1∧max 1 T*4^(k 0+6)≤4^k 1*2^k 3 then ∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/max 1 T] i;dc (k i+1) x-dc (k i) x else 0
let E0:=fun p:ℝ×Phase=>{t∈Ioo p.1 T|0<p.1∧t-p.1=‖(Z t).1-(G p.2 p.1).1‖};let dm:={p|E0 p≠∅};let bt:=sSup∘E0;let I:=fun F=>∫⁻p,dm.indicator F p
let K5:=fun p=>let t:=bt p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let k:=d n u;let D:=d n l;let ρ:=k/D;let b:=fderiv ℝ v y.2 (LF (p.1,y));let h:=(q y.2*k)⁻¹^2 • (n-u)+(r/k^2) • (⟪n,b⟫ • (n-u)-k • b);let sp:=u-(d l u/D) • n;let w0:=g p.2/r;let sf:=(w0/(r*D)) • (D • h+⟪l,h⟫ • n);let z:=(r,n,y.2,(Z t).2);let χ:=sc z;(sf,(χ*w0/D) • sp,![(1-χ) • sf,(fderiv ℝ sc z (ρ-1,r⁻¹ • (ρ • (l-n)+n-u),LF (p.1,y),ρ • K t)*w0/k) • sp,(χ*w0/D^2) • ((d l u/r) • ((d l l/D) • n-l)+⟪fderiv ℝ v (Z t).2 (K t),sp⟫ • n)])
∀(ψ:ℝ→ℝ) L₀,LipschitzWith L₀ ψ→(∀ t,0≤ψ t∧ψ t≤1)→(∀ t∉Icc a b,ψ t=0)→ψ T=0→
e ‖∫p,dm.indicator (fun p=>ψ (bt p) • W (bt p) (K5 p).1) p‖≤e (C*T*∫t in Ioo 0 T,|ψ t|)+I (fun p=>let t:=bt p;e ‖W t (deriv ψ t • (K5 p).2.1)‖)+I (fun p=>let t:=bt p;e ‖deriv (fun r=>W r (ψ t • (K5 p).2.1)) t‖)+∑ j,I fun p=>e (ψ (bt p))*e ‖W (bt p) ((K5 p).2.2 j)‖
def H2 : Prop := ∀(g:Phase→ℝ) H,ContDiff ℝ ∞ g→HasCompactSupport g→0≤g→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u:Vec=>1-⟪n,u⟫;let e:=ENNReal.ofReal
let dc:=fun(n:ℕ) x=>Real.smoothTransition (2^n*x-1);let cr:=fun a l t:ℝ=>min 1 (max 0 ((t-a)/l))
∃ C≥0,∀ P≥1,let L:=Real.log (2+P)^2;∀(f:Density)(E B:Field)(T:ℝ)(G:_→ℝ→_)(Z:_→_)(K:_→_),T∈Icc 0 H→
let J:=Icc 0 T;let LF:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let dr:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧dr (G y) (LF (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun x=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (J×ˢuniv)→
(∀ t∈J,Surjective (G · t)∧(∀ y,f (t,y)≠0→1024*q y.2≤P)∧dr Z (K t) t)→ ContinuousOn K J→
∀ a b w,0≤a→b≤T→0<w→(∀ t∈Icc a b,q (Z t).2∈Icc (w/8) (8*w)∧w≤16*‖(Z t).2‖)→
let W:=fun t h=>let p:=(Z t).2;(w/‖p‖) • (h-(⟪p,h⟫/‖p‖^2) • p)
let sc:=fun(r,n,p,u)=>∑'k:Fin 4→ℕ,if k 2+10≤k 1∧max 1 T*4^(k 0+6)≤4^k 1*2^k 3 then ∏ i,let x:=![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/max 1 T] i;dc (k i+1) x-dc (k i) x else 0
let E0:=fun p:ℝ×Phase=>{t∈Ioo p.1 T|0<p.1∧t-p.1=‖(Z t).1-(G p.2 p.1).1‖};let dm:={p|E0 p≠∅};let bt:=sSup∘E0
let wr:=fun p=>let t:=bt p;let r:=t-p.1;let y:=G p.2 p.1;let n:=r⁻¹ • ((Z t).1-y.1);let l:=v (Z t).2;let u:=v y.2;let D:=d n l;(sc (r,n,y.2,(Z t).2)*(g p.2/r)/D) • (u-(d l u/D) • n)
∀ N(x y l:Fin N→ℝ),let dw:=fun m=>cr (x m) (l m)-cr (y m-l m) (l m);(∀ m,0<l m∧2*l m≤y m-x m∧a≤x m∧y m≤b)→(∀ i j,i≠j→y i≤x j∨y j≤x i)→
(∑ m,((∫⁻p,dm.indicator (fun p=>e ‖W (bt p) (deriv (dw m) (bt p) • wr p)‖) p)+∫⁻p,dm.indicator (fun p=>e ‖deriv (fun r=>W r (dw m (bt p) • wr p)) (bt p)‖) p))≤↑N*e (C*L)+(∫⁻t in Icc a b,e ‖K t‖)*e (C*L/w)
section
set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 g H hg_sm hg_cp hg_nn s q v d e c_fn dc cr
  obtain ⟨C₁, hC₁, h1⟩ := h1 g hg_sm hg_cp hg_nn
  obtain ⟨C₂, hC₂, h2⟩ := h2 g H hg_sm hg_cp hg_nn
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro P hP L f E B T G Z K hTH J LF dr hG hfEB hsur_cap hKc a b w ha0 hbT hw0 hZbw
    W sc E0 dm bt K4 N x y l hcell hdis
  have hT : 0 ≤ T := hTH.1
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · simp
  · have hab : a ≤ b := by
      let m₀ : Fin N := ⟨0, hNpos⟩
      linarith [(hcell m₀).1, (hcell m₀).2.1, (hcell m₀).2.2.1, (hcell m₀).2.2.2]
    let dw := fun m : Fin N => cr (x m) (l m) - cr (y m - l m) (l m)
    have h1_m : ∀ m : Fin N,
        e ‖∫ p, dm.indicator (fun p => dw m (bt p) • W (bt p) (K4 p).1) p‖ ≤
        e (C₁ * T * ∫ t in Ioo 0 T, |dw m t|) +
        ((∫⁻ p, dm.indicator (fun p => e ‖W (bt p) (deriv (dw m) (bt p) •
            ((sc (bt p - p.1, (bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1), (G p.2 p.1).2, (Z (bt p)).2) * (g p.2 / (bt p - p.1)) /
              d ((bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1)) (v (Z (bt p)).2)) •
              (v (G p.2 p.1).2 - (d (v (Z (bt p)).2) (v (G p.2 p.1).2) /
                d ((bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1)) (v (Z (bt p)).2)) •
                ((bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1)))))‖) p) +
         (∫⁻ p, dm.indicator (fun p => e ‖deriv (fun r => W r (dw m (bt p) •
            ((sc (bt p - p.1, (bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1), (G p.2 p.1).2, (Z (bt p)).2) * (g p.2 / (bt p - p.1)) /
              d ((bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1)) (v (Z (bt p)).2)) •
              (v (G p.2 p.1).2 - (d (v (Z (bt p)).2) (v (G p.2 p.1).2) /
                d ((bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1)) (v (Z (bt p)).2)) •
                ((bt p - p.1)⁻¹ • ((Z (bt p)).1 - (G p.2 p.1).1)))))) (bt p)‖) p)) +
        (∫⁻ p, dm.indicator (fun p => e (dw m (bt p)) * e ‖W (bt p) ((K4 p).2 0)‖) p) +
        (∫⁻ p, dm.indicator (fun p => e (dw m (bt p)) * e ‖W (bt p) ((K4 p).2 1)‖) p) +
        (∫⁻ p, dm.indicator (fun p => e (dw m (bt p)) * e ‖W (bt p) ((K4 p).2 2)‖) p) := by
      intro m
      obtain ⟨L₀, hL₀⟩ := dw_lip (x m) (y m) (l m) (hcell m).1
      have hbnd := fun t => dw_bounds (hcell m).1 (hcell m).2.1 t
      have hout : ∀ t ∉ Icc a b, dw m t = 0 := fun t ht =>
        dw_zero_outside (hcell m).1 (hcell m).2.1 fun hm =>
          ht ⟨(hcell m).2.2.1.trans hm.1.le, hm.2.le.trans (hcell m).2.2.2⟩
      have hT0 : dw m T = 0 := dw_zero_outside (hcell m).1 (hcell m).2.1 fun hm =>
        not_lt_of_ge ((hcell m).2.2.2.trans hbT) hm.2
      have hh := h1 P hP f E B T G Z K hT hG hfEB hsur_cap hKc a b w ha0 hbT hw0
        (fun t ht => (hZbw t ht).2) (dw m) L₀ hL₀ hbnd hout hT0
      dsimp only at hh
      rw [Fin.sum_univ_three] at hh
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at hh
      exact hh.trans_eq (assoc6_loc _ _ _ _ _ _)
    have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) => h1_m m
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have h_init : (∑ m : Fin N, e (C₁ * T * ∫ t in Ioo 0 T, |dw m t|)) ≤ e (C₁ * T * (b - a)) := by
      dsimp only [e]
      rw [← ENNReal.ofReal_sum_of_nonneg fun m _ =>
        mul_nonneg (mul_nonneg hC₁ hT) (integral_nonneg fun _ => abs_nonneg _), ← Finset.mul_sum]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dw_mass_sum_le hab hcell hdis) (mul_nonneg hC₁ hT))
    have h_wm := h2 P hP f E B T G Z K hTH hG hfEB hsur_cap hKc a b w ha0 hbT hw0 hZbw N x y l hcell hdis
    dsimp only at h_wm
    have h_k0 := dw_label_sum_le hcell hdis dm bt (fun p => e ‖W (bt p) ((K4 p).2 0)‖)
    have h_k1 := dw_label_sum_le hcell hdis dm bt (fun p => e ‖W (bt p) ((K4 p).2 1)‖)
    have h_k2 := dw_label_sum_le hcell hdis dm bt (fun p => e ‖W (bt p) ((K4 p).2 2)‖)
    refine (hsum.trans (add_le_add (add_le_add (add_le_add (add_le_add h_init h_wm) h_k0) h_k1) h_k2)).trans ?_
    have hL0 : 0 ≤ L := sq_nonneg _
    have hba0 : 0 ≤ b - a := sub_nonneg.mpr hab
    have h_c12 : e (C₁ * T * (b - a)) + ↑N * e (C₂ * L) ≤ e ((C₁ + C₂) * (T * (b - a) + ↑N * L)) := by
      dsimp only [e]
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      linarith [mul_nonneg hC₂ (mul_nonneg hT hba0), mul_nonneg hC₁ (mul_nonneg (Nat.cast_nonneg (α := ℝ) N) hL0)]
    have h_K12 : (∫⁻ t in Icc a b, e ‖K t‖) * e (C₂ * L / w) ≤
        (∫⁻ t in Icc a b, e ‖K t‖) * e ((C₁ + C₂) * L / w) :=
      mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hL0) hw0.le))
    rw [Fin.sum_univ_three]
    have hset : dm ∩ bt ⁻¹' Icc a b = {p | E0 p ≠ ∅ ∧ bt p ∈ Icc a b} := rfl
    rw [← hset]
    exact combine6_loc h_c12 h_K12
end
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
