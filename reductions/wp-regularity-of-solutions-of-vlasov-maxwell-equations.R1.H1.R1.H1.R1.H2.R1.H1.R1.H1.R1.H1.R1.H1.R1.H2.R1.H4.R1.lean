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
namespace OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
open MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology NNReal
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations
noncomputable section
private lemma deriv_zero_outside_Icc {a b : ℝ} {ψ : ℝ → ℝ}
    (hout : ∀ t ∉ Icc a b, ψ t = 0) : ∀ t ∉ Icc a b, deriv ψ t = 0 := by
  intro t ht
  refine ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with r hr
  exact hout r hr

private lemma merge_contDiff_fEB {f : Density} {E B : Field} {J : Set ℝ}
    (hf : ContDiffOn ℝ ∞ f (J ×ˢ univ))
    (hEB : ContDiffOn ℝ ∞ (fun x => (E x, B x)) (J ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun (t, x, p) => (f (t, x, p), E (t, x), B (t, x))) (J ×ˢ univ) := by
  have hπ : ContDiff ℝ ∞ (fun x : ℝ × Phase => (x.1, x.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  exact hf.prodMk (hEB.comp hπ.contDiffOn fun x hx => ⟨hx.1, trivial⟩)

private lemma sum_fin7_split (f : Fin 7 → ℝ≥0∞) :
    (∑ i : Fin 7, f i) = (f 0 + f 1) + (f 2 + f 3 + f 4 + f 5 + f 6) := by
  calc (∑ i : Fin 7, f i) = ∑ i : Fin 6, f i.castSucc + f 6 := Fin.sum_univ_castSucc f
    _ = ∑ i : Fin 5, f i.castSucc.castSucc + f 5 + f 6 := by rw [Fin.sum_univ_castSucc]; rfl
    _ = (f 0 + f 1 + f 2 + f 3 + f 4) + f 5 + f 6 := by rw [Fin.sum_univ_five]; rfl
    _ = (f 0 + f 1) + (f 2 + f 3 + f 4 + f 5 + f 6) := by ac_rfl

private lemma compl_sel_set_eq (sel : Set (Fin 4 → ℕ)) :
    {k ∈ sel | k 2 + 10 ≤ k 1}ᶜ = {j : Fin 4 → ℕ | j ∉ sel ∨ j 1 < j 2 + 10} := by
  ext j; simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_le]

private lemma chi_of_true {p : Prop} (hp : p) (x : ℝ≥0∞) :
    ({ _u : ℕ | p }).indicator (fun _ => x) 0 = x :=
  Set.indicator_of_mem (s := { _u : ℕ | p }) (a := 0) hp _

private lemma chi_of_false {p : Prop} (hp : ¬p) (x : ℝ≥0∞) :
    ({ _u : ℕ | p }).indicator (fun _ => x) 0 = 0 :=
  Set.indicator_of_notMem (s := { _u : ℕ | p }) (a := 0) hp _

private lemma combine_r0_all {u b1 t01 t01' t26 t26' gm cb C2 C3 C4 W rw K : ℝ≥0∞}
    (hu : u ≤ b1 + (t01 + t26))
    (ht01 : t01 ≤ t01')
    (ht26 : t26 ≤ t26')
    (h2 : t26' ≤ C2 * cb)
    (h3 : t01' ≤ C3 * W + C2 * gm)
    (hgm : gm ≤ cb)
    (h4 : cb ≤ C4 * W + C4 * rw * K) :
    u ≤ b1 + (C3 + 2 * C2 * C4) * W + (2 * C2 * C4) * rw * K := by
  have hu' : u ≤ b1 + (t01' + t26') := hu.trans (add_le_add le_rfl (add_le_add ht01 ht26))
  calc u ≤ b1 + (t01' + t26') := hu'
    _ ≤ b1 + ((C3 * W + C2 * cb) + C2 * cb) :=
        add_le_add le_rfl (add_le_add (h3.trans (add_le_add le_rfl (mul_le_mul' le_rfl hgm))) h2)
    _ = b1 + C3 * W + (2 * C2) * cb := by simp only [two_mul, add_mul]; ac_rfl
    _ ≤ b1 + C3 * W + (2 * C2) * (C4 * W + C4 * rw * K) :=
        add_le_add le_rfl (mul_le_mul' le_rfl h4)
    _ = b1 + (C3 + 2 * C2 * C4) * W + (2 * C2 * C4) * rw * K := by
        simp only [mul_add, add_mul, mul_assoc]; ac_rfl

private lemma gm2_le_comb5 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μa : Measure α) (μb : α → Measure β) (μc : Measure γ)
    (P : α → β → γ → Prop)
    (p_str p_ug : Prop)
    (φ p θ : ℝ) (hp : 0 < p) (hφ : 0 ≤ φ)
    (r : α → β → ℝ) (hr_imp : ∀ a b c, P a b c → 0 ≤ r a b)
    (Bnorm Gval : α → β → γ → ℝ)
    (w2 w3 w4 : α → β → γ → ℝ≥0∞)
    (Pint : α → β → γ → ℝ≥0∞) :
    let e := ENNReal.ofReal
    (∑ m : Fin 2, ∫⁻ a, ∫⁻ b, ∫⁻ c, ({ u : ℕ | P a b c }).indicator (fun _ =>
      e (φ / p * r a b) * ![e (Bnorm a b c),
        ({ u : ℕ | p_ug }).indicator (fun _ => e (Gval a b c / θ ^ 2)) 0] m *
      Pint a b c) 0 ∂μc ∂(μb a) ∂μa) ≤
    (∑ m : Fin 5, ∫⁻ a, ∫⁻ b, ∫⁻ c, ({ u : ℕ | P a b c }).indicator (fun _ =>
      ![e (φ / p * r a b * Bnorm a b c),
        ({ u : ℕ | p_str ∨ p_ug }).indicator (fun _ => e (φ / (p * θ ^ 2) * r a b * Gval a b c)) 0,
        w2 a b c, w3 a b c, w4 a b c] m *
      Pint a b c) 0 ∂μc ∂(μb a) ∂μa) := by
  intro e
  rw [Fin.sum_univ_two, Fin.sum_univ_five]
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_fin_one]
  refine ((add_le_add ?_ ?_).trans (le_add_of_nonneg_right bot_le)).trans
    ((le_add_of_nonneg_right bot_le).trans (le_add_of_nonneg_right bot_le))
  · refine lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => ?_
    by_cases hc : P a b c
    · rw [chi_of_true hc, chi_of_true hc]
      refine mul_le_mul' (le_of_eq ?_) le_rfl
      have hr0 : 0 ≤ r a b := hr_imp a b c hc
      dsimp only [e]
      rw [← ENNReal.ofReal_mul (by positivity)]
    · rw [chi_of_false hc, chi_of_false hc]
  · refine lintegral_mono fun a => lintegral_mono fun b => lintegral_mono fun c => ?_
    by_cases hc : P a b c
    · rw [chi_of_true hc, chi_of_true hc]
      refine mul_le_mul' ?_ le_rfl
      by_cases hug : p_ug
      · have hor : p_str ∨ p_ug := Or.inr hug
        rw [chi_of_true hug, chi_of_true hor]
        have hr0 : 0 ≤ r a b := hr_imp a b c hc
        dsimp only [e]
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact le_of_eq (by congr 1; ring)
      · rw [chi_of_false hug, mul_zero]; exact bot_le
    · rw [chi_of_false hc, chi_of_false hc]

private lemma tsum_gm2_le_comb5 (f : Density) (E B : Field) (T P D I w a b : ℝ)
    (Z : ℝ → Phase) (Kz : ℝ → Vec) (sel : Set (Fin 4 → ℕ)) :
    let s := Real.sqrt; let q := fun p : Vec => s (1 + ‖p‖ ^ 2); let v := fun p => (q p)⁻¹ • p
    let d := fun n u => 1 - ⟪n, u⟫; let μ := volume.toSphere; let e := ENNReal.ofReal; let c := Icc
    let o : ℕ → ℝ := (2⁻¹ ^ ·); let b₀ := fun n => c (o n ^ 2 / 2) (8 * o n ^ 2)
    let χ := fun p (x : ℝ≥0∞) => {u : ℕ | p}.indicator (fun _ => x) 0
    let G₀ := fun x n => ‖E x + cross n (B x)‖ + |⟪n, B x⟫|
    (∑' k : Fin 4 → ℕ, let p := 64 * 2 ^ k 0; ∑ m, ∫⁻ t in c a b, ∫⁻ u in c 0 t, ∫⁻ n,
      (let r := t - u; let y := (Z t).1 - r • n.1
       χ (p ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧ r / (max 1 T * o (k 3)) ∈ c 2⁻¹ 2 ∧ d n.1 (v (Z t).2) ∈ b₀ (k 2))
         (e (o (k 2) / p * r) * ![e ‖B (u, y)‖, χ (k ∉ sel ∧ k 1 ≤ k 0 + 6) (e (G₀ (u, y) n.1 / o (k 1) ^ 2))] m *
          ∫⁻ p in {p | q p / 2 ^ k 0 ∈ c 2⁻¹ 2 ∧ d n.1 (v p) ∈ b₀ (k 1)}, e (f (u, y, p)))) ∂μ) ≤
    (∑' k : Fin 4 → ℕ, let p := 64 * 2 ^ k 0; let θ := o (k 1); let φ := o (k 2); ∑ m, ∫⁻ t in c a b, ∫⁻ u in c 0 t, ∫⁻ n,
      (let r := t - u; let y := (Z t).1 - r • n.1
       χ (p ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧ r / (max 1 T * o (k 3)) ∈ c 2⁻¹ 2 ∧ d n.1 (v (Z t).2) ∈ b₀ (k 2))
         (![e (φ / p * r * ‖B (u, y)‖),
            χ (k 1 ≤ k 2 + 14 ∨ k ∉ sel ∧ k 1 ≤ k 0 + 6) (e (φ / (p * θ ^ 2) * r * G₀ (u, y) n.1)),
            1,
            χ (k 1 ≤ k 2 + 14 ∨ k ∉ sel ∧ ∃ j ∈ sel, ∀ i, j i ≤ k i + 2 ∧ k i ≤ j i + 2) (e (φ / θ)),
            χ (k 1 ≤ k 0 + 6 ∧ k ∈ sel) (e (r * θ / φ * (D / I + ‖Kz t‖ / (w * φ))))] m *
          ∫⁻ p in {p | q p / 2 ^ k 0 ∈ c 2⁻¹ 2 ∧ d n.1 (v p) ∈ b₀ (k 1)}, e (f (u, y, p)))) ∂μ) := by
  intro s q v d μ e c o b₀ χ G₀
  refine ENNReal.tsum_le_tsum fun k => ?_
  exact gm2_le_comb5
    (volume.restrict (Icc a b)) (fun t => volume.restrict (Icc 0 t)) μ
    (fun t u n => (64 : ℝ) * 2 ^ k 0 ≤ P ∧ k 2 ≤ k 0 + 6 ∧ k 2 + 4 ≤ k 1 ∧
      (t - u) / (max 1 T * (2⁻¹ : ℝ) ^ k 3) ∈ Icc 2⁻¹ 2 ∧
      1 - ⟪n.1, v (Z t).2⟫ ∈ Icc (((2⁻¹ : ℝ) ^ k 2) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 2) ^ 2))
    (k 1 ≤ k 2 + 14) (k ∉ sel ∧ k 1 ≤ k 0 + 6)
    ((2⁻¹ : ℝ) ^ k 2) ((64 : ℝ) * 2 ^ k 0) ((2⁻¹ : ℝ) ^ k 1) (by positivity) (by positivity)
    (fun t u => t - u)
    (fun t u _ hc => by
      have hpos : 0 < max 1 T * (2⁻¹ : ℝ) ^ k 3 := mul_pos (lt_max_of_lt_left zero_lt_one) (by positivity)
      exact ((div_nonneg_iff.mp ((by norm_num : (0 : ℝ) ≤ 2⁻¹).trans hc.2.2.2.1.1)).resolve_right
        (fun h => not_lt_of_ge h.2 hpos)).1)
    (fun t u n => ‖B (u, (Z t).1 - (t - u) • n.1)‖)
    (fun t u n => ‖E (u, (Z t).1 - (t - u) • n.1) + cross n.1 (B (u, (Z t).1 - (t - u) • n.1))‖ +
      |⟪n.1, B (u, (Z t).1 - (t - u) • n.1)⟫|)
    (fun _ _ _ => 1)
    (fun _ _ _ => ({ u : ℕ | k 1 ≤ k 2 + 14 ∨ k ∉ sel ∧ ∃ j ∈ sel, ∀ i, j i ≤ k i + 2 ∧ k i ≤ j i + 2 }).indicator
      (fun _ => e (((2⁻¹ : ℝ) ^ k 2) / ((2⁻¹ : ℝ) ^ k 1))) 0)
    (fun t u _ => ({ u : ℕ | k 1 ≤ k 0 + 6 ∧ k ∈ sel }).indicator
      (fun _ => e ((t - u) * ((2⁻¹ : ℝ) ^ k 1) / ((2⁻¹ : ℝ) ^ k 2) * (D / I + ‖Kz t‖ / (w * (2⁻¹ : ℝ) ^ k 2)))) 0)
    (fun t u n => ∫⁻ p in {p | q p / 2 ^ k 0 ∈ Icc 2⁻¹ 2 ∧
      1 - ⟪n.1, v p⟫ ∈ Icc (((2⁻¹ : ℝ) ^ k 1) ^ 2 / 2) (8 * ((2⁻¹ : ℝ) ^ k 1) ^ 2)},
      e (f (u, (Z t).1 - (t - u) • n.1, p)))

private lemma combine_r0_final {C₁ C₂ C₃ C₄ H T I W w : ℝ} {u t01 t01' t26 t26' gm cb K : ℝ≥0∞}
    (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hC₄ : 0 ≤ C₄)
    (hTH : T ≤ H) (hI0 : 0 ≤ I) (hIW : I ≤ W) (_hW : 0 ≤ W) (hw0 : 0 ≤ w)
    (hu : u ≤ ENNReal.ofReal (C₁ * T * I) + (t01 + t26))
    (ht01 : t01 ≤ t01') (ht26 : t26 ≤ t26')
    (h2 : t26' ≤ ENNReal.ofReal C₂ * cb)
    (h3 : t01' ≤ ENNReal.ofReal (C₃ * W) + ENNReal.ofReal 10240 * gm)
    (hgm : gm ≤ cb)
    (h4 : cb ≤ ENNReal.ofReal (C₄ * W) + ENNReal.ofReal (C₄ * w ^ (-1 / 2 : ℝ)) * K) :
    let C := C₁ * max 0 H + C₃ + 2 * (10240 + C₂) * C₄
    u ≤ ENNReal.ofReal (C * W) + ENNReal.ofReal (C * w ^ (-1 / 2 : ℝ)) * K := by
  intro C
  let C2' : ℝ := 10240 + C₂
  have h10240 : ENNReal.ofReal 10240 ≤ ENNReal.ofReal C2' := ENNReal.ofReal_le_ofReal (by dsimp [C2']; linarith)
  have hC2 : ENNReal.ofReal C₂ ≤ ENNReal.ofReal C2' := ENNReal.ofReal_le_ofReal (by dsimp [C2']; linarith)
  have h2' := h2.trans (mul_le_mul' hC2 le_rfl)
  have h3' := h3.trans (add_le_add le_rfl (mul_le_mul' h10240 le_rfl))
  rw [ENNReal.ofReal_mul hC₃] at h3'
  have h4' := h4
  rw [ENNReal.ofReal_mul hC₄, ENNReal.ofReal_mul hC₄] at h4'
  have hcomb := combine_r0_all hu ht01 ht26 h2' h3' hgm h4'
  have hTI : C₁ * T * I ≤ (C₁ * max 0 H) * W := by
    have hT_le : T ≤ max 0 H := hTH.trans (le_max_right 0 H)
    calc C₁ * T * I = C₁ * (T * I) := by ring
      _ ≤ C₁ * (max 0 H * W) := mul_le_mul_of_nonneg_left
          (mul_le_mul hT_le hIW hI0 (le_max_left 0 H)) hC₁
      _ = (C₁ * max 0 H) * W := by ring
  refine (hcomb.trans (add_le_add (add_le_add (ENNReal.ofReal_le_ofReal hTI) le_rfl) le_rfl)).trans ?_
  have h2e : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  apply add_le_add
  · rw [h2e, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add hC₃ (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp [C, C2']; ring_nf; exact le_rfl)
  · refine mul_le_mul' ?_ le_rfl
    rw [h2e, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by dsimp [C, C2']; nlinarith [mul_nonneg hC₁ (le_max_left (0 : ℝ) H)])
      (Real.rpow_nonneg hw0 _))

private lemma tri01_le_unsel (f : Density) (E B : Field) (T a b : ℝ)
    (Z : ℝ → Phase) (sel : Set (Fin 4 → ℕ)) :
    let s := Real.sqrt; let q := fun p : Vec => s (1 + ‖p‖ ^ 2); let v := fun p => (q p)⁻¹ • p
    let d := fun n u => 1 - ⟪n, u⟫; let μ := volume.toSphere; let e := ENNReal.ofReal; let c := Icc
    let F := fun (t, x, p) => E (t, x) + cross (v p) (B (t, x))
    let sc := fun (S : Set (Fin 4 → ℕ)) (r, n, p, u) => ∑' k : Fin 4 → ℕ,
      S.indicator (fun k => ∏ i,
        let c₁ := fun m => Real.smoothTransition (2 ^ m * ![(q p)⁻¹, s (d n (v p) / 2), s (d n (v u) / 2), r / max 1 T] i - 1)
        c₁ (k i + 1) - c₁ (k i)) k
    let Q : Set (Fin 4 → ℕ) := {k ∈ sel | k 2 + 10 ≤ k 1}
    (∫⁻ t in Ioo 0 T ∩ c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
      let m := n.1 - u'; let k := d n.1 u'; let D₀ := d n.1 l; let z := (r, n.1, p, (Z t).2)
      e (f (u, y, p) * (|sc Qᶜ z| * (q p * k)⁻¹ ^ 2 * ‖D₀ • m + ⟪l, m⟫ • n.1‖))) ∂μ) +
    (∫⁻ t in Ioo 0 T ∩ c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let u' := v p
      let m := n.1 - u'; let k := d n.1 u'; let D₀ := d n.1 l; let z := (r, n.1, p, (Z t).2)
      let b₁ := fderiv ℝ v p (F (u, y, p)); let h₁ := ⟪n.1, b₁⟫ • m - k • b₁
      e (f (u, y, p) * (|sc Qᶜ z| * (r / k ^ 2) * ‖D₀ • h₁ + ⟪l, h₁⟫ • n.1‖))) ∂μ) ≤
    (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let m := n.1 - v p; let k := d n.1 (v p)
      e (f (u, y, p) * |∑' j : Fin 4 → ℕ, {j | j ∉ sel ∨ j 1 < j 2 + 10}.indicator (fun j => ∏ i,
        let c₁ := fun m => Real.smoothTransition (2 ^ m * ![(q p)⁻¹, s (k / 2), s (d n.1 l / 2), r / max 1 T] i - 1)
        c₁ (j i + 1) - c₁ (j i)) j| * k⁻¹ ^ 2 * ((q p)⁻¹ ^ 2 * ‖d n.1 l • m + ⟪l, m⟫ • n.1‖))) ∂μ) +
    (∫⁻ t in c a b, ∫⁻ u in Ioo 0 t, ∫⁻ n, (∫⁻ p,
      let r := t - u; let y := (Z t).1 - r • n.1; let l := v (Z t).2; let m := n.1 - v p; let k := d n.1 (v p)
      let b₁ := fderiv ℝ v p (E (u, y) + cross (v p) (B (u, y))); let h₁ := ⟪n.1, b₁⟫ • m - k • b₁
      e (f (u, y, p) * |∑' j : Fin 4 → ℕ, {j | j ∉ sel ∨ j 1 < j 2 + 10}.indicator (fun j => ∏ i,
        let c₁ := fun m => Real.smoothTransition (2 ^ m * ![(q p)⁻¹, s (k / 2), s (d n.1 l / 2), r / max 1 T] i - 1)
        c₁ (j i + 1) - c₁ (j i)) j| * k⁻¹ ^ 2 * (r * ‖d n.1 l • h₁ + ⟪l, h₁⟫ • n.1‖))) ∂μ) := by
  intro s q v d μ e c F sc Q
  refine add_le_add ((lintegral_mono_set inter_subset_right).trans (le_of_eq ?_))
    ((lintegral_mono_set inter_subset_right).trans (le_of_eq ?_))
  · apply lintegral_congr; intro t; apply lintegral_congr; intro u
    apply lintegral_congr; intro n; apply lintegral_congr; intro p
    dsimp only [Q, sc]; rw [compl_sel_set_eq sel]; congr 1; rw [mul_inv, mul_pow]; ring
  · apply lintegral_congr; intro t; apply lintegral_congr; intro u
    apply lintegral_congr; intro n; apply lintegral_congr; intro p
    dsimp only [Q, sc, F]; rw [compl_sel_set_eq sel]; congr 1; ring

private lemma energy_sum_le_7 {E₀ : ℝ} (hE₀ : 0 ≤ E₀) {a b : ℝ≥0∞}
    (ha : a ≤ ENNReal.ofReal E₀) (hb : b ≤ ENNReal.ofReal (2 * E₀))
    {t : ℝ} (g1 : ℝ → (↑(Metric.sphere (0 : Vec) 1)) → ℝ)
    (g2 : ℝ → (↑(Metric.sphere (0 : Vec) 1)) → ℝ≥0∞)
    (hc : (∫⁻ u in Icc 0 t, ∫⁻ n, (ENNReal.ofReal ((t - u) ^ 2 * (g1 u n) ^ 2) +
      ENNReal.ofReal ((t - u) ^ 2) * g2 u n) ∂volume.toSphere) ≤ ENNReal.ofReal (4 * E₀)) :
    a + b + (∫⁻ u in Icc 0 t, ∫⁻ n, ENNReal.ofReal ((t - u) ^ 2) *
      (ENNReal.ofReal ((g1 u n) ^ 2) + g2 u n) ∂volume.toSphere) ≤ ENNReal.ofReal (7 * E₀) := by
  have he7 : ENNReal.ofReal E₀ + ENNReal.ofReal (2 * E₀) + ENNReal.ofReal (4 * E₀) = ENNReal.ofReal (7 * E₀) := by
    rw [← ENNReal.ofReal_add hE₀ (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  rw [← he7]
  refine add_le_add (add_le_add ha hb) ((setLIntegral_mono' measurableSet_Icc fun u _ => lintegral_mono fun n => ?_).trans hc)
  rw [mul_add, ← ENNReal.ofReal_mul (sq_nonneg (t - u))]

def H1 : Prop := ∀(g:_→_) D,ContDiff ℝ ∞ g→ HasCompactSupport g→0≤g→0≤D→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u=>1-⟪n,u⟫;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let c:=Icc
∃ C≥0,∀(f:Density)(E B:Field) T (G:_→_→_)(Z K:_→_),0<T→ let J:=c 0 T
let F:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x));let R:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t
(∀ y,G y 0=y∧∀ t∈J,f (t,G y t)=g y∧R (G y) (F (t,G y t)) t)→ ContDiffOn ℝ ∞ (fun(t,x,p)=>(f (t,x,p),E (t,x),B (t,x))) (J×ˢuniv)→ ContinuousOn K J→
(∀ t∈J,Surjective (G · t)∧R Z (K t) t)→
∀ a b I,c a b⊆J→a≤b→0<I→b-a≤I→
∀(ψ:ℝ→ℝ)(l:NNReal),LipschitzWith l ψ→(∀ t,|ψ t|≤1)→(∀ t∉c a b,ψ t=0)→(∀ t∈c a b,|deriv ψ t|≤D/I)→(∀ t∉c a b,deriv ψ t=0)→ ψ T=0→
let sc:=fun(S:Set _)(r,n,p,u)=>∑'k:Fin 4→ℕ,S.indicator (fun k=>∏ i,let τ:=fun m=>Real.smoothTransition (2^m*![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/max 1 T] i-1);τ (k i+1)-τ (k i)) k
let Tri:=fun(Q:Set _)(i:Fin 7)=>∫⁻t in Ioo 0 T∩c a b,∫⁻u in Ioo 0 t,∫⁻n,(∫⁻p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let k:=d n.1 u';let Δ:=d n.1 l;let ρ:=k/Δ;let z:=(r,n.1,p,(Z t).2);let sp:=u'-(d l u'/Δ) • n.1;let Φ:=F (u,y,p);let β:=fderiv ℝ v p Φ;let η:=⟪n.1,β⟫ • m-k • β;let δ:=fderiv ℝ (sc Q) z;let κ:=Δ*r/k*‖sp‖;e (f (u,y,p)*![|sc Qᶜ z| *(q p*k)⁻¹^2*‖Δ • m+⟪l,m⟫ • n.1‖,|sc Qᶜ z| *(r/k^2)*‖Δ • η+⟪l,η⟫ • n.1‖,D*|sc Q z| *(r/I)*‖sp‖,κ*|δ (0,0,Φ,0)|,κ*|δ (ρ-1,r⁻¹ • (ρ • (l-n.1)+m),0,0)|,κ*|δ (0,0,0,ρ • K t)|,|sc Q z| *‖(d l u'/Δ) • ((d l l/Δ) • n.1-l)+(r*⟪fderiv ℝ v (Z t).2 (K t),sp⟫/Δ) • n.1‖] i)) ∂μ
∀ Q,e ‖∫t in Ioo 0 T,ψ t • ∫ n,(∫ u in Ioo 0 t,∫ p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let k:=d n.1 u';let b:=fderiv ℝ v p (F (u,y,p));let h:=(q p*k)⁻¹^2 • m+(r/k^2) • (⟪n.1,b⟫ • m-k • b);f (u,y,p) • (d n.1 l • h+⟪l,h⟫ • n.1)) ∂μ‖≤e (C*T*I)+∑ i,Tri Q i
def H2 : Prop := ∃ C≥0,∀ D≥0,
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u=>1-⟪n,u⟫;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let c:=Icc
let o:ℕ→ℝ:=(2⁻¹^·);let γ:=fun n=>c (o n^2/2) (8*o n^2);let χ:=fun p(x:ℝ≥0∞)=>{_u:ℕ|p}.indicator (fun _=>x) 0
∀ P≥1,∀(f:Density)(E B:Field) T (Z:_→Phase)(K:_→_),0<T→ let J:=c 0 T;let Γ:=fun x n=>‖E x+cross n (B x)‖+|⟪n,B x⟫|;
let F:=fun(t,x,p)=>E (t,x)+cross (v p) (B (t,x))
ContDiffOn ℝ ∞ (fun(t,x,p)=>(f (t,x,p),E (t,x),B (t,x))) (J×ˢuniv)→ ContinuousOn K J→(∀ t∈J,HasDerivWithinAt Z (v (Z t).2,K t) J t∧∀ y,0≤f (t,y)∧(f (t,y)≠0→1024*q y.2≤P))→
∀ a b I w,0≤a→a≤b→b≤T→0<I→1≤w→w≤P→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w))→
let sc:=fun(S:Set _)(r,n,p,u)=>∑'k:Fin 4→ℕ,S.indicator (fun k=>∏ i,let τ:=fun m=>Real.smoothTransition (2^m*![(q p)⁻¹,s (d n (v p)/2),s (d n (v u)/2),r/max 1 T] i-1);τ (k i+1)-τ (k i)) k
∀(sel:Set (Fin 4→ℕ)),let Q:={k∈sel|k 2+10≤k 1}
(∑ i:Fin 5,∫⁻t in c a b,∫⁻u in Ioo 0 t,∫⁻n,(∫⁻p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let u':=v p;let m:=n.1-u';let k:=d n.1 u';let Δ:=d n.1 l;let ρ:=k/Δ;let z:=(r,n.1,p,(Z t).2);let sp:=u'-(d l u'/Δ) • n.1;let δ:=fderiv ℝ (sc Q) z;let κ:=Δ*r/k*‖sp‖;e (f (u,y,p)*![D*|sc Q z| *(r/I)*‖sp‖,κ*|δ (0,0,F (u,y,p),0)|,κ*|δ (ρ-1,r⁻¹ • (ρ • (l-n.1)+m),0,0)|,κ*|δ (0,0,0,ρ • K t)|,|sc Q z| *‖(d l u'/Δ) • ((d l l/Δ) • n.1-l)+(r*⟪fderiv ℝ v (Z t).2 (K t),sp⟫/Δ) • n.1‖] i)) ∂μ)≤e C*∑'k:Fin 4→ℕ,let p:=64*2^k 0;let θ:=o (k 1);let φ:=o (k 2);∑ m,∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let y:=(Z t).1-r • n.1;χ (p≤P∧k 2≤k 0+6∧k 2+4≤k 1∧r/(max 1 T*o (k 3))∈c 2⁻¹ 2∧d n.1 (v (Z t).2)∈γ (k 2)) (![e (φ/p*r*‖B (u,y)‖),χ (k 1≤k 2+14∨k∉sel∧k 1≤k 0+6) (e (φ/(p*θ^2)*r*Γ (u,y) n.1)),1,χ (k 1≤k 2+14∨k∉sel∧∃j∈sel,∀i,j i≤k i+2∧k i≤j i+2) (e (φ/θ)),χ (k 1≤k 0+6∧k∈sel) (e (r*θ/φ*(D/I+‖K t‖/(w*φ))))] m*∫⁻p in {p|q p/2^k 0∈c 2⁻¹ 2∧d n.1 (v p)∈γ (k 1)},e (f (u,y,p)))) ∂μ
def H3 : Prop := ∀(g:_→_) V H,ContDiff ℝ ∞ g→ HasCompactSupport g→0≤g→0≤V→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u=>1-⟪n,u⟫;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let c:=Icc
let o:ℕ→ℝ:=(2⁻¹^·);let γ:=fun n=>c (o n^2/2) (8*o n^2);let χ:=fun p(x:ℝ≥0∞)=>{_u:ℕ|p}.indicator (fun _=>x) 0
∃ C≥0,∀ M≥1,∀ A≥1,∀ P≥3,
∀(f:Density)(E B:Field) T (G:_→_→_)(Z K:_→_),0<T→ T≤H→ let J:=c 0 T;let L:=Real.log (2+P)
let Γ:=fun x n=>‖E x+cross n (B x)‖+|⟪n,B x⟫|;let R:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t;(∀ y,G y 0=y)→ ContDiffOn ℝ ∞ (fun(t,x,p)=>(f (t,x,p),E (t,x),B (t,x))) (J×ˢuniv)→ ContinuousOn K J→(∀ t∈J,(∀ y,(f (t,y)≠0→1024*q y.2≤P)∧let z:=G y t;f (t,z)=g y∧R (G y) (E (t,z.1)+cross (v z.2) (B (t,z.1))) t)∧Surjective (G · t)∧R Z (K t) t∧∀ x,e V≥(∫⁻z,e (q z.2*f (t,z)))+(∫⁻y,e (‖B (t,y)‖^2))+∫⁻u in c 0 t,∫⁻n,e ((t-u)^2*Γ (u,x-(t-u) • n.1) n.1^2) ∂μ)→
let ib:=fun U=>∀(n:ℕ) x y,0≤x→x≤y→y≤T→(∀ t∈c x y,q (U t).2∈c (2^n/8) (8*2^n))→‖(U y).2-(U x).2‖≤M*P*s (y-x)+A*(y-x)*P^2*L/2^n
ib Z→(∀ y∈tsupport g,ib (G y))→
∀ a b I w,0≤a→a≤b→b≤T→0<I→b-a≤I→1≤w→w≤P→I≤(w/P)^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w))→
∀(sel:Set _),(∑ i:Fin 2,∫⁻t in c a b,∫⁻u in Ioo 0 t,∫⁻n,(∫⁻p,let r:=t-u;let y:=(Z t).1-r • n.1;let l:=v (Z t).2;let m:=n.1-v p;let k:=d n.1 (v p);let β:=fderiv ℝ v p (E (u,y)+cross (v p) (B (u,y)));let η:=⟪n.1,β⟫ • m-k • β;e (f (u,y,p)*|∑'j:Fin 4→ℕ,{j|j∉sel∨j 1<j 2+10}.indicator (fun j=>∏ i,let τ:=fun m=>Real.smoothTransition (2^m*![(q p)⁻¹,s (k/2),s (d n.1 l/2),r/max 1 T] i-1);τ (j i+1)-τ (j i)) j| *k⁻¹^2*![(q p)⁻¹^2*‖d n.1 l • m+⟪l,m⟫ • n.1‖,r*‖d n.1 l • η+⟪l,η⟫ • n.1‖] i)) ∂μ)≤e (C*(P*s I+(M+s A)*I*P^2*L/w))+e 10240*∑'k:Fin 4→ℕ,let p:=64*2^k 0;∑ m,∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let y:=(Z t).1-r • n.1;χ (p≤P∧k 2≤k 0+6∧k 2+4≤k 1∧r/(max 1 T*o (k 3))∈c 2⁻¹ 2∧d n.1 (v (Z t).2)∈γ (k 2)) (e (o (k 2)/p*r)*![e ‖B (u,y)‖,χ (k∉sel∧k 1≤k 0+6) (e (Γ (u,y) n.1/o (k 1)^2))] m*∫⁻p in {p|q p/2^k 0∈c 2⁻¹ 2∧d n.1 (v p)∈γ (k 1)},e (f (u,y,p)))) ∂μ
def H4 : Prop := ∀(g:_→_) V H D,ContDiff ℝ ∞ g→ HasCompactSupport g→0≤g→0≤V→0≤D→
let s:=Real.sqrt;let q:=fun p:Vec=>s (1+‖p‖^2);let v:=fun p=>(q p)⁻¹ • p;let d:=fun n u=>1-⟪n,u⟫;let μ:=volume.toSphere;let e:=ENNReal.ofReal;let c:=Icc
let o:ℕ→ℝ:=(2⁻¹^·);let γ:=fun n=>c (o n^2/2) (8*o n^2);let χ:=fun p(x:ℝ≥0∞)=>{_u:ℕ|p}.indicator (fun _=>x) 0
∃ C≥0,∀ M≥1,∀ A≥1,∀ C₀>0,∀ᶠ P in atTop,
∀(f:Density)(E B:Field) T (G:_→_→_)(Z K:_→_),0<T→ T≤H→ let J:=c 0 T;let L:=Real.log (2+P)
let Γ:=fun x n=>‖E x+cross n (B x)‖+|⟪n,B x⟫|;let R:=fun(U:ℝ→Phase) x t=>HasDerivWithinAt U (v (U t).2,x) J t;(∀ y,G y 0=y)→ ContDiffOn ℝ ∞ (fun(t,x,p)=>(f (t,x,p),E (t,x),B (t,x))) (J×ˢuniv)→ ContinuousOn K J→(∀ t∈J,(∀ y,(f (t,y)≠0→1024*q y.2≤P)∧let z:=G y t;f (t,z)=g y∧R (G y) (E (t,z.1)+cross (v z.2) (B (t,z.1))) t)∧Surjective (G · t)∧R Z (K t) t∧∀ x,e V≥(∫⁻z,e (q z.2*f (t,z)))+(∫⁻y,e (‖B (t,y)‖^2))+∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let y:=x-r • n.1;e (r^2)*(e (Γ (u,y) n.1^2)+∫⁻p,e (q p*d n.1 (v p)*f (u,y,p)))) ∂μ)→
let ok:=fun U=>∀(n:ℕ) x y,let u:=Prod.snd∘U;let w:ℝ:=2^n;0≤x→x≤y→y≤T→(∀ t∈c x y,q (u t)∈c (w/8) (8*w))→‖u y-u x‖≤M*P*s (y-x)+A*(y-x)*P^2*L/w∧∀ δ,y-x≤(w/P)^2→w∈c (P^(3/5:ℝ)) P→δ∈c (w^(-3/5:ℝ)) 1→∃ N:ℕ,∃ τ,↑N≤C₀*L^6/δ∧τ 0=x∧τ N=y∧StrictMonoOn τ (Iic N)∧∀ m<N,∀ t∈c (τ m) (τ (m+1)),‖‖u t‖⁻¹ • u t-‖u (τ m)‖⁻¹ • u (τ m)‖≤δ
(∀ t∈J,q (Z t).2≤P)→ ok Z→(∀ y∈tsupport g,ok (G y))→
∀ a b I w,0≤a→a≤b→b≤T→0<I→b-a≤I→1≤w→w≤P→I≤(w/P)^2→(∀ t∈c a b,q (Z t).2∈c (w/8) (8*w))→
∃(sel:Set _),(∑'k:Fin 4→ℕ,let p:=64*2^k 0;let θ:=o (k 1);let φ:=o (k 2);∑ m,∫⁻t in c a b,∫⁻u in c 0 t,∫⁻n,(let r:=t-u;let y:=(Z t).1-r • n.1;χ (p≤P∧k 2≤k 0+6∧k 2+4≤k 1∧r/(max 1 T*o (k 3))∈c 2⁻¹ 2∧d n.1 (v (Z t).2)∈γ (k 2)) (![e (φ/p*r*‖B (u,y)‖),χ (k 1≤k 2+14∨k∉sel∧k 1≤k 0+6) (e (φ/(p*θ^2)*r*Γ (u,y) n.1)),1,χ (k 1≤k 2+14∨k∉sel∧∃j∈sel,∀i,j i≤k i+2∧k i≤j i+2) (e (φ/θ)),χ (k 1≤k 0+6∧k∈sel) (e (r*θ/φ*(D/I+‖K t‖/(w*φ))))] m*∫⁻p in {p|q p/2^k 0∈c 2⁻¹ 2∧d n.1 (v p)∈γ (k 1)},e (f (u,y,p)))) ∂μ)≤e (C*(P*s I+(M+s A)*I*P^2*L/w))+e (C*w^(-1/2:ℝ))*∫⁻t in c a b,e ‖K t‖
section
set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 :=
  by
  intro h1 h2 h3 h4 f₀ E₀ H D hf₀_sm hf₀_cp hf₀_nn hE₀ hD s q v μ e bd Ur
  dsimp only [H1] at h1; dsimp only [H2] at h2; dsimp only [H3] at h3; dsimp only [H4] at h4
  obtain ⟨C₁, hC₁, h1⟩ := h1 f₀ D hf₀_sm hf₀_cp hf₀_nn hD
  obtain ⟨C₂, hC₂, h2⟩ := h2
  have hV7 : 0 ≤ 7 * E₀ := by positivity
  obtain ⟨C₃, hC₃, h3⟩ := h3 f₀ (7 * E₀) H hf₀_sm hf₀_cp hf₀_nn hV7
  obtain ⟨C₄, hC₄, h4⟩ := h4 f₀ (7 * E₀) H D hf₀_sm hf₀_cp hf₀_nn hV7 hD
  refine ⟨C₁ * max 0 H + C₃ + 2 * (10240 + C₂) * C₄, by positivity, ?_⟩
  intro M A C₀ hM hA hC₀
  filter_upwards [h4 M hM A hA C₀ hC₀, eventually_ge_atTop (3 : ℝ)] with P hp4 hP3
  intro f E B T G Z Kz hTH J L o dr ok hG hf_sm hEB_sm _hcp hen hKz_c hZ_dr hZ_q hokZ hokG
    a b I w hab_J hab hI_mem hba hw_mem hZ_bd ψ l hψ_lip hψ1 hout hψd hψT
  rcases eq_or_lt_of_le hTH.1 with hT0 | hTpos
  · dsimp only [e]; simp [← hT0]
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hIW : I ≤ P * s I + (M + s A) * I * P ^ 2 * L / w := by
    have hIs : I ≤ s I := Real.le_sqrt_of_sq_le (by nlinarith [hI_mem.1.le, hI_mem.2.trans (min_le_left _ _)])
    have hPs : s I ≤ P * s I := le_mul_of_one_le_left (by dsimp [s]; exact Real.sqrt_nonneg I) (by linarith)
    have hrem : 0 ≤ (M + s A) * I * P ^ 2 * L / w := by
      have hw0 : 0 ≤ w := by linarith [hw_mem.1]
      have hI0 : 0 ≤ I := hI_mem.1.le
      dsimp [s]; positivity
    linarith
  have hok_c : ∀ {U : ℝ → Phase}, ok (Prod.snd ∘ U) →
      ∀ (n : ℕ) x y,
        let u := Prod.snd ∘ U; let w : ℝ := 2 ^ n
        0 ≤ x → x ≤ y → y ≤ T →
        (∀ t ∈ Icc x y, q (u t) ∈ Icc (w / 8) (8 * w)) →
        ‖u y - u x‖ ≤ M * P * s (y - x) + A * (y - x) * P ^ 2 * L / w ∧
        ∀ δ, y - x ≤ (w / P) ^ 2 → w ∈ Icc (P ^ (3 / 5 : ℝ)) P → δ ∈ Icc (w ^ (-3 / 5 : ℝ)) 1 →
          ∃ N : ℕ, ∃ τ, ↑N ≤ C₀ * L ^ 6 / δ ∧ τ 0 = x ∧ τ N = y ∧ StrictMonoOn τ (Iic N) ∧
            ∀ m < N, ∀ t ∈ Icc (τ m) (τ (m + 1)), ‖‖u t‖⁻¹ • u t - ‖u (τ m)‖⁻¹ • u (τ m)‖ ≤ δ :=
    fun hU n x y hx0 hxy hyT hbd =>
      let h := hU n x y (Icc_subset_Icc hx0 hyT) hxy hbd
      ⟨le_of_le_of_eq h.1 (by show _ = M * P * s (y - x) + A * (y - x) * P ^ 2 * L / (2 : ℝ) ^ n; ring),
        fun δ hyx hw hδ => h.2 δ hyx hw.1 hw.2 hδ.1 hδ.2⟩
  have hen4 := fun t (ht : t ∈ J) =>
    And.intro (fun y => And.intro ((hen t ht).2.1 y) (And.intro ((hG y).2.1 t ht) ((hG y).2.2 t ht)))
      (And.intro (hen t ht).1 (And.intro (hZ_dr t ht)
        (fun x => energy_sum_le_7 hE₀ (hen t ht).2.2.1 (hen t ht).2.2.2.1
          (fun u n => ‖E (u, x - (t - u) • n.1) + cross n.1 (B (u, x - (t - u) • n.1))‖ + |⟪n.1, B (u, x - (t - u) • n.1)⟫|)
          (fun u n => ∫⁻ p, e (q p * (1 - ⟪n.1, v p⟫) * f (u, x - (t - u) • n.1, p)))
          ((hen t ht).2.2.2.2 x))))
  obtain ⟨sel, hsel_bnd⟩ := hp4 f E B T G Z Kz hTpos hTH.2 (fun y => (hG y).1) (merge_contDiff_fEB hf_sm hEB_sm) hKz_c hen4
    hZ_q (hok_c hokZ) (fun z hz => hok_c (hokG z hz))
    a b I w (hab_J ⟨le_rfl, hab⟩).1 hab (hab_J ⟨hab, le_rfl⟩).2 hI_mem.1 hba hw_mem.1 hw_mem.2 (hI_mem.2.trans (min_le_right _ _)) hZ_bd
  have hb1 := h1 f E B T G Z Kz hTpos (fun y => ⟨(hG y).1, fun t ht => ⟨(hG y).2.1 t ht, (hG y).2.2 t ht⟩⟩)
    (merge_contDiff_fEB hf_sm hEB_sm) hKz_c (fun t ht => ⟨(hen t ht).1, hZ_dr t ht⟩) a b I hab_J hab hI_mem.1 hba
    ψ l hψ_lip hψ1 hout hψd (deriv_zero_outside_Icc hout) hψT {k ∈ sel | k 2 + 10 ≤ k 1}
  have hb2 := h2 D hD P (by linarith) f E B T Z Kz hTpos (merge_contDiff_fEB hf_sm hEB_sm) hKz_c
    (fun t ht => ⟨hZ_dr t ht, fun y => ⟨by obtain ⟨z, rfl⟩ := (hen t ht).1 y; rw [(hG z).2.1 t ht]; exact hf₀_nn z, (hen t ht).2.1 y⟩⟩)
    a b I w (hab_J ⟨le_rfl, hab⟩).1 hab (hab_J ⟨hab, le_rfl⟩).2 hI_mem.1 hw_mem.1 hw_mem.2 hZ_bd sel
  have hb3 := h3 M hM A hA P hP3 f E B T G Z Kz hTpos hTH.2 (fun y => (hG y).1) (merge_contDiff_fEB hf_sm hEB_sm) hKz_c
    (fun t ht => ⟨(hen4 t ht).1, (hen4 t ht).2.1, (hen4 t ht).2.2.1, fun x =>
      (add_le_add le_rfl (setLIntegral_mono' measurableSet_Icc fun u _ => lintegral_mono fun n => by
        dsimp only [e]; rw [ENNReal.ofReal_mul (sq_nonneg (t - u)), mul_add]; exact le_self_add)).trans ((hen4 t ht).2.2.2 x)⟩)
    (fun n x y hx0 hxy hyT hbd => (hok_c hokZ n x y hx0 hxy hyT hbd).1)
    (fun z hz n x y hx0 hxy hyT hbd => (hok_c (hokG z hz) n x y hx0 hxy hyT hbd).1)
    a b I w (hab_J ⟨le_rfl, hab⟩).1 hab (hab_J ⟨hab, le_rfl⟩).2 hI_mem.1 hba hw_mem.1 hw_mem.2 (hI_mem.2.trans (min_le_right _ _)) hZ_bd sel
  clear h1 h2 h3 hp4 hen4 hok_c hen hG hokZ hokG
  dsimp only [Ur, e]
  try dsimp only at hb1
  try dsimp only at hb2
  try dsimp only at hb3
  try dsimp only at hsel_bnd
  rw [sum_fin7_split] at hb1
  rw [Fin.sum_univ_five] at hb2
  rw [Fin.sum_univ_two] at hb3
  try dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_fin_one] at hb1
  try dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.cons_val_succ, Matrix.cons_val_fin_one] at hb2
  try dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hb3
  exact combine_r0_final hC₁ hC₂ hC₃ hC₄ hTH.2 hI_mem.1.le hIW
    (by linarith [hI_mem.1.le, hIW]) (by linarith [hw_mem.1])
    hb1 (tri01_le_unsel f E B T a b Z sel)
    (add_le_add (add_le_add (add_le_add (add_le_add (lintegral_mono_set inter_subset_right) (lintegral_mono_set inter_subset_right)) (lintegral_mono_set inter_subset_right)) (lintegral_mono_set inter_subset_right)) (lintegral_mono_set inter_subset_right))
    hb2 hb3 (tsum_gm2_le_comb5 f E B T P D I w a b Z Kz sel) hsel_bnd
end
end
end OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
