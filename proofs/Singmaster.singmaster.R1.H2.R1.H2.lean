import OMAReductions.R_Singmaster_singmaster_R1_H2_R1
import Mathlib

-- Credit: @famininoo
-- Source: https://github.com/razeghi71/SingmasterBounds/tree/6bbbb9385706b1188192799e5a863deb31f4d0e1 (Mohammad Razeghi, Apache-2.0).
-- Port base: https://github.com/famininoo/singmaster-lean/releases/tag/v1.0.0 (Apache-2.0).
-- The analytic work is MRSTT, Proposition 4.2 and Lemma 4.1, https://arxiv.org/abs/2106.03335.
-- The final specialization was developed with GPT-6.2 Astra.

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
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

      (d) If the Work includes a "NOTICE" text file as part of its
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
      Contributor provides its Contributions) on an "AS IS" BASIS,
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
      boilerplate notice, with the fields enclosed by brackets "{}"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 Mohammad Razeghi

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/


/- ---- Singmaster.MRSTT.VanDerCorput (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Van der Corput exponential-sum bound

The exponential-sum estimate that Matomäki–Radziwiłł–Shao–Tao–Teräväinen use in Proposition 4.2
when `F < X ^ 4` (they cite the Weyl–van der Corput inequality, Iwaniec–Kowalski, Thm 8.4):
if `t ^ r |f⁽ʳ⁾(t)| / r! ≍ F` for `1 ≤ r ≤ 5` and `t ∈ [a, b] ⊆ [X, 2X]`, and `F ≤ X ^ 4`, then
`∑_{a ≤ n ≤ b} e(f n) ≪ X F ^ (-c)` (`norm_sum_eC_le`).

The proof is the classical one.
* `kusmin_landau`: the first derivative test (Kusmin–Landau) for phases with increasing increments.
* `vdc_two`: the second derivative test, from Kusmin–Landau on the level sets of `⌊g'⌋`.
* `weyl_sq`: Weyl differencing, `|∑ a_n|² ≤ (1 + N/H)(N + 2 ∑_{h < H} |∑ a_{n+h} conj a_n|)`.
* `vdc_step`: the `(k+1)`-th derivative test from the `k`-th by one differencing step,
  with exponents `(a, b, d) ↦ (a / (2 (1 + a)), b / 2, d / 2)`; `VdC k a b d` is the statement
  `|∑ e(g n)| ≤ C β (N λ ^ a + N ^ (1 - b) λ ^ (-d))` when `λ ≤ g⁽ᵏ⁾ ≤ β λ` (`Chain`).
* `norm_sum_eC_le_of_vdc`: the derivative tests `k = 2, 3, 4, 5` cover `1 ≤ F ≤ X ^ 4`.
-/

namespace Singmaster

open scoped Real

/-- `e(x) = exp(2πix)`. -/
noncomputable def eC (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem norm_eC (x : ℝ) : ‖eC x‖ = 1 := by
  have : (2 * π * Complex.I * x : ℂ) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eC, this, Complex.norm_exp_ofReal_mul_I]

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  rw [eC, eC, eC, ← Complex.exp_add]; push_cast; ring_nf

theorem eC_neg (x : ℝ) : eC (-x) = (starRingEnd ℂ) (eC x) := by
  rw [eC, eC, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

theorem eC_sub (x y : ℝ) : eC (x - y) = eC x * (starRingEnd ℂ) (eC y) := by
  rw [sub_eq_add_neg, eC_add, eC_neg]

theorem eC_intCast (m : ℤ) : eC m = 1 := by
  rw [eC]
  have : (2 * π * Complex.I * ((m : ℝ) : ℂ) : ℂ) = (m : ℂ) * (2 * π * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

theorem eC_sub_intCast (x : ℝ) (m : ℤ) : eC (x - m) = eC x := by
  rw [sub_eq_add_neg, eC_add, ← Int.cast_neg, eC_intCast, mul_one]

/-- `Chain k g s l β`: `g` has `k` successive derivatives on `s`, the last one lies in
`[l, β l]` on `s`. -/
def Chain : ℕ → (ℝ → ℝ) → Set ℝ → ℝ → ℝ → Prop
  | 0, g, s, l, β => ∀ t ∈ s, l ≤ g t ∧ g t ≤ β * l
  | k + 1, g, s, l, β => ∃ g' : ℝ → ℝ, (∀ t ∈ s, HasDerivAt g (g' t) t) ∧ Chain k g' s l β

theorem Chain.mono : ∀ {k : ℕ} {g : ℝ → ℝ} {s s' : Set ℝ} {l β : ℝ}, s' ⊆ s →
    Chain k g s l β → Chain k g s' l β
  | 0, _, _, _, _, _, hs, h => fun t ht => h t (hs ht)
  | _ + 1, _, _, _, _, _, hs, ⟨g', hd, h⟩ => ⟨g', fun t ht => hd t (hs ht), Chain.mono hs h⟩

theorem chain_of_family (k : ℕ) (u : ℕ → ℝ → ℝ) (s : Set ℝ) (l β : ℝ)
    (hd : ∀ r < k, ∀ t ∈ s, HasDerivAt (u r) (u (r + 1) t) t)
    (ht : ∀ t ∈ s, l ≤ u k t ∧ u k t ≤ β * l) : Chain k (u 0) s l β := by
  induction k generalizing u with
  | zero => exact ht
  | succ k ih =>
    exact ⟨u 1, fun t htt => hd 0 (Nat.succ_pos k) t htt,
      ih (fun r => u (r + 1)) (fun r hr t htt => hd (r + 1) (by omega) t htt) ht⟩

/-- The statement of the `k`-th derivative test with exponents `(a, b, d)`:
`|∑ e(g n)| ≤ C β (N l^a + N^(1-b) l^(-d))`. -/
def VdC (k : ℕ) (a b d : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (N l β : ℝ) (p q : ℤ) (g : ℝ → ℝ), 1 ≤ N → 0 < l → 1 ≤ β →
    ((Finset.Icc p q).card : ℝ) ≤ N → Chain k g (Set.Icc (p : ℝ) q) l β →
    ‖∑ n ∈ Finset.Icc p q, eC (g (n : ℝ))‖ ≤ C * β * (N * l ^ a + N ^ (1 - b) * l ^ (-d))

/-- Auxiliary coefficient `1 / (1 - e(θ)) = 1/2 + (i/2) cot (π θ)`. -/
noncomputable def kl_c (θ : ℝ) : ℂ := ⟨1 / 2, Real.cos (π * θ) / Real.sin (π * θ) / 2⟩

theorem kl_eC_re (θ : ℝ) : (eC θ).re = Real.cos (2 * π * θ) := by
  have : (2 * π * Complex.I * θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eC, this, Complex.exp_ofReal_mul_I_re]

theorem kl_eC_im (θ : ℝ) : (eC θ).im = Real.sin (2 * π * θ) := by
  have : (2 * π * Complex.I * θ : ℂ) = ((2 * π * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [eC, this, Complex.exp_ofReal_mul_I_im]

theorem kl_sin_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : 0 < Real.sin (π * θ) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])

theorem kl_c_mul {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : kl_c θ * (1 - eC θ) = 1 := by
  have hs := kl_sin_pos h0 h1
  have hsc := Real.sin_sq_add_cos_sq (π * θ)
  have e2 : 2 * π * θ = 2 * (π * θ) := by ring
  apply Complex.ext
  · simp only [kl_c, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, kl_eC_re, kl_eC_im, Complex.one_re, e2, Real.cos_two_mul, Real.sin_two_mul]
    field_simp
    ring
  · simp only [kl_c, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, kl_eC_re, kl_eC_im, e2, Real.cos_two_mul, Real.sin_two_mul]
    field_simp
    linear_combination (-2 * Real.cos (π * θ)) * hsc

theorem kl_sin_ge {δ θ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ 1 - δ) :
    2 * δ ≤ Real.sin (π * θ) := by
  have key : ∀ t : ℝ, δ ≤ t → t ≤ 1 / 2 → 2 * δ ≤ Real.sin (π * t) := by
    intro t ht1 ht2
    have hp := Real.pi_pos
    have h := Real.mul_le_sin (x := π * t) (by nlinarith) (by nlinarith)
    have : 2 / π * (π * t) = 2 * t := by field_simp
    linarith
  rcases le_total θ (1 / 2) with h | h
  · exact key θ h1 h
  · have := key (1 - θ) (by linarith) (by linarith)
    have e : π * (1 - θ) = π - π * θ := by ring
    rwa [e, Real.sin_pi_sub] at this

theorem kl_im_abs_le {δ θ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ 1 - δ) :
    |(kl_c θ).im| ≤ 1 / (4 * δ) := by
  have hs := kl_sin_ge hδ h1 h2
  have hs0 : 0 < Real.sin (π * θ) := by linarith
  simp only [kl_c]
  rw [abs_div, abs_div, abs_of_pos hs0, abs_two]
  have hc := Real.abs_cos_le_one (π * θ)
  have : |Real.cos (π * θ)| / Real.sin (π * θ) ≤ 1 / (2 * δ) := by
    calc |Real.cos (π * θ)| / Real.sin (π * θ) ≤ 1 / Real.sin (π * θ) :=
          div_le_div_of_nonneg_right hc hs0.le
      _ ≤ 1 / (2 * δ) := one_div_le_one_div_of_le (by linarith) hs
  calc |Real.cos (π * θ)| / Real.sin (π * θ) / 2 ≤ 1 / (2 * δ) / 2 := by gcongr
    _ = 1 / (4 * δ) := by field_simp; ring

theorem kl_norm_le {δ θ : ℝ} (hδ : 0 < δ) (h1 : δ ≤ θ) (h2 : θ ≤ 1 - δ) :
    ‖kl_c θ‖ ≤ 1 / 2 + 1 / (4 * δ) := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have := kl_im_abs_le hδ h1 h2
  have hre : |(kl_c θ).re| = 1 / 2 := by
    simp only [kl_c]; rw [abs_of_pos (by norm_num)]
  linarith

theorem kl_im_anti {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (kl_c b).im ≤ (kl_c a).im := by
  have hsa := kl_sin_pos ha (by linarith)
  have hsb := kl_sin_pos (by linarith) hb
  have h : Real.sin (π * b - π * a) ≥ 0 := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  rw [Real.sin_sub] at h
  simp only [kl_c]
  have : Real.cos (π * b) / Real.sin (π * b) ≤ Real.cos (π * a) / Real.sin (π * a) := by
    rw [div_le_div_iff₀ hsb hsa]
    nlinarith
  linarith

theorem kl_tele (x : ℤ → ℝ) (u v : ℤ) {δ : ℝ} (hδ : 0 < δ)
    (hΔ : ∀ n : ℤ, u ≤ n → n < v → δ ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ 1 - δ)
    (hmono : ∀ n : ℤ, u ≤ n → n + 1 < v → x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) :
    ∀ m : ℤ, u ≤ m → m < v →
      ‖(∑ n ∈ Finset.Icc u m, eC (x n) + kl_c (x (m + 1) - x m) * eC (x (m + 1))) -
        (eC (x u) + kl_c (x (u + 1) - x u) * eC (x (u + 1)))‖ ≤
      (kl_c (x (u + 1) - x u)).im - (kl_c (x (m + 1) - x m)).im := by
  intro m hum0
  obtain ⟨k, hk⟩ : ∃ k : ℕ, m = u + k := ⟨(m - u).toNat, by omega⟩
  subst hk
  clear hum0
  induction k with
  | zero =>
    intro _
    simp
  | succ k ih =>
    intro hmv
    have e : u + ((k + 1 : ℕ) : ℤ) = (u + k) + 1 := by push_cast; ring
    rw [e] at hmv ⊢
    generalize hmdef : u + (k : ℤ) = m at ih hmv ⊢
    have hum : u ≤ m := by omega
    have ih := ih (by omega)
    have hm := hΔ m hum (by omega)
    have hm1 := hΔ (m + 1) (by omega) hmv
    have hmo := hmono m hum hmv
    have h2 : m + 1 + 1 = m + 2 := by ring
    rw [h2] at hm1 ⊢
    set d0 := x (m + 1) - x m with hd0
    set d1 := x (m + 2) - x (m + 1) with hd1
    have hmul := kl_c_mul (θ := d1) (by linarith) (by linarith)
    have hE : eC (x (m + 2)) = eC (x (m + 1)) * eC d1 := by
      rw [← eC_add]; congr 1; rw [hd1]; ring
    have hsum : ∑ n ∈ Finset.Icc u (m + 1), eC (x n) =
        ∑ n ∈ Finset.Icc u m, eC (x n) + eC (x (m + 1)) := by
      have : Finset.Icc u (m + 1) = insert (m + 1) (Finset.Icc u m) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp), add_comm]
    have hdiff : (∑ n ∈ Finset.Icc u (m + 1), eC (x n) + kl_c d1 * eC (x (m + 2))) -
        (eC (x u) + kl_c (x (u + 1) - x u) * eC (x (u + 1))) =
        ((∑ n ∈ Finset.Icc u m, eC (x n) + kl_c d0 * eC (x (m + 1))) -
          (eC (x u) + kl_c (x (u + 1) - x u) * eC (x (u + 1)))) +
        eC (x (m + 1)) * (kl_c d1 - kl_c d0) := by
      rw [hsum, hE]
      have : kl_c d1 * (eC (x (m + 1)) * eC d1) = kl_c d1 * eC (x (m + 1)) -
          eC (x (m + 1)) := by
        linear_combination (-eC (x (m + 1))) * hmul
      rw [this]; ring
    rw [hdiff]
    have hn : ‖eC (x (m + 1)) * (kl_c d1 - kl_c d0)‖ = (kl_c d0).im - (kl_c d1).im := by
      rw [norm_mul, norm_eC, one_mul]
      have hre : (kl_c d1 - kl_c d0).re = 0 := by simp [kl_c]
      have him : (kl_c d1 - kl_c d0).im = (kl_c d1).im - (kl_c d0).im := rfl
      have hle := kl_im_anti (a := d0) (b := d1) (by linarith) hmo (by linarith)
      have : kl_c d1 - kl_c d0 = ((kl_c d1).im - (kl_c d0).im : ℝ) * Complex.I := by
        apply Complex.ext <;> simp [hre, him]
      rw [this, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      ring
    calc _ ≤ ‖(∑ n ∈ Finset.Icc u m, eC (x n) + kl_c d0 * eC (x (m + 1))) -
          (eC (x u) + kl_c (x (u + 1) - x u) * eC (x (u + 1)))‖ +
          ‖eC (x (m + 1)) * (kl_c d1 - kl_c d0)‖ := norm_add_le _ _
      _ ≤ _ := by rw [hn]; linarith

/-- Kusmin–Landau: phases with increments in `[δ, 1-δ]` increasing in `n`. -/
theorem kusmin_landau (x : ℤ → ℝ) (u v : ℤ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hΔ : ∀ n : ℤ, u ≤ n → n < v → δ ≤ x (n + 1) - x n ∧ x (n + 1) - x n ≤ 1 - δ)
    (hmono : ∀ n : ℤ, u ≤ n → n + 1 < v → x (n + 1) - x n ≤ x (n + 2) - x (n + 1)) :
    ‖∑ n ∈ Finset.Icc u v, eC (x n)‖ ≤ 4 / δ := by
  have hinv : 2 ≤ 1 / δ := by
    rw [le_div_iff₀ hδ]; linarith
  have h4 : 1 / (4 * δ) = (1 / δ) / 4 := by field_simp
  have h4' : 4 / δ = 4 * (1 / δ) := by ring
  rcases lt_or_ge u v with huv | huv
  · have key := kl_tele x u v hδ hΔ hmono (v - 1) (by omega) (by omega)
    have e1 : v - 1 + 1 = v := by ring
    rw [e1] at key
    have hu := hΔ u le_rfl huv
    have hv := hΔ (v - 1) (by omega) (by omega)
    rw [e1] at hv
    set cu := kl_c (x (u + 1) - x u) with hcu
    set cv := kl_c (x v - x (v - 1)) with hcv
    have hnu := kl_norm_le hδ hu.1 hu.2
    have hnv := kl_norm_le hδ hv.1 hv.2
    have hiu := kl_im_abs_le hδ hu.1 hu.2
    have hiv := kl_im_abs_le hδ hv.1 hv.2
    have hsplit : ∑ n ∈ Finset.Icc u v, eC (x n) =
        ((∑ n ∈ Finset.Icc u (v - 1), eC (x n) + cv * eC (x v)) -
          (eC (x u) + cu * eC (x (u + 1)))) + (eC (x u) + cu * eC (x (u + 1))) +
        (eC (x v) - cv * eC (x v)) := by
      have : Finset.Icc u v = insert v (Finset.Icc u (v - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp)]; ring
    have hAu : ‖eC (x u) + cu * eC (x (u + 1))‖ ≤ 1 + (1 / 2 + 1 / (4 * δ)) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_eC, norm_mul, norm_eC, mul_one]; linarith
    have hEv : ‖eC (x v) - cv * eC (x v)‖ ≤ 1 + (1 / 2 + 1 / (4 * δ)) := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_eC, norm_mul, norm_eC, mul_one]; linarith
    have himd : cu.im - cv.im ≤ 2 * (1 / (4 * δ)) := by
      have a1 := (abs_le.mp hiu).2
      have a2 := (abs_le.mp hiv).1
      linarith
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) hEv).trans ?_)
    have := key.trans himd
    rw [h4, h4'] at *
    linarith
  · rcases eq_or_lt_of_le huv with h | h
    · subst h
      simp only [Finset.Icc_self, Finset.sum_singleton, norm_eC]
      linarith
    · have : Finset.Icc u v = ∅ := by
        ext n; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [this]; simp only [Finset.sum_empty, norm_zero]
      linarith

/-- Indicator-truncated exponential `n ↦ e(x n) 1_{[p,q]}(n)`. -/
noncomputable def weyl_b (x : ℤ → ℝ) (p q n : ℤ) : ℂ :=
  if n ∈ Finset.Icc p q then eC (x n) else 0

/-- Window sums `∑_{r<H} b(m + r)`. -/
noncomputable def weyl_B (x : ℤ → ℝ) (p q : ℤ) (H : ℕ) (m : ℤ) : ℂ :=
  ∑ r ∈ Finset.range H, weyl_b x p q (m + r)

/-- The differenced sum with shift `h`. -/
noncomputable def weyl_C (x : ℤ → ℝ) (p q : ℤ) (h : ℕ) : ℂ :=
  ∑ n ∈ Finset.Icc p (q - (h : ℤ)), eC (x (n + (h : ℤ)) - x n)

theorem weyl_shift_sum (F : ℤ → ℂ) (s : Finset ℤ) (a b c : ℤ)
    (hs : s ⊆ Finset.Icc (a + c) (b + c)) (hF : ∀ j, j ∉ s → F j = 0) :
    ∑ m ∈ Finset.Icc a b, F (m + c) = ∑ j ∈ s, F j := by
  have h1 : ∑ m ∈ Finset.Icc a b, F (m + c) = ∑ j ∈ Finset.Icc (a + c) (b + c), F j := by
    rw [← Finset.map_add_right_Icc, Finset.sum_map]
    rfl
  rw [h1]
  exact (Finset.sum_subset hs (fun j _ hj => hF j hj)).symm

theorem weyl_S (x : ℤ → ℝ) (p q : ℤ) (H r : ℕ) (hr : r < H) :
    ∑ m ∈ Finset.Icc (p - H + 1) q, weyl_b x p q (m + r) =
      ∑ n ∈ Finset.Icc p q, eC (x n) := by
  have key := weyl_shift_sum (weyl_b x p q) (Finset.Icc p q) (p - H + 1) q r
    (by intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega)
    (by intro j hj; simp only [weyl_b, hj, ↓reduceIte])
  rw [key]
  exact Finset.sum_congr rfl fun j hj => by simp only [weyl_b, hj, ↓reduceIte]

theorem weyl_D (x : ℤ → ℝ) (p q : ℤ) (H r h : ℕ) (hr : r + h < H) :
    ∑ m ∈ Finset.Icc (p - H + 1) q, weyl_b x p q (m + ((r + h : ℕ) : ℤ)) *
        (starRingEnd ℂ) (weyl_b x p q (m + (r : ℤ))) = weyl_C x p q h := by
  have key := weyl_shift_sum
    (fun j => weyl_b x p q (j + h) * (starRingEnd ℂ) (weyl_b x p q j))
    (Finset.Icc p (q - h)) (p - H + 1) q r
    (by intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega)
    (by
      intro j hj
      unfold weyl_b
      by_cases hjI : j ∈ Finset.Icc p q
      · have : j + h ∉ Finset.Icc p q := by
          simp only [Finset.mem_Icc] at hjI hj ⊢; omega
        simp only [this, ↓reduceIte, zero_mul]
      · simp only [hjI, ↓reduceIte, map_zero, mul_zero])
  beta_reduce at key
  have e1 : ∀ m : ℤ, m + ((r + h : ℕ) : ℤ) = (m + r) + h := by intro m; push_cast; ring
  simp only [e1]
  rw [key, weyl_C]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_Icc] at hj
  have h1 : j ∈ Finset.Icc p q := by simp only [Finset.mem_Icc]; omega
  have h2 : j + h ∈ Finset.Icc p q := by simp only [Finset.mem_Icc]; omega
  simp only [weyl_b, h1, h2, ↓reduceIte, eC_sub]

theorem weyl_Dnorm (x : ℤ → ℝ) (p q : ℤ) (H r r' : ℕ) (hr : r < H) (hr' : r' < H) :
    ‖∑ m ∈ Finset.Icc (p - H + 1) q, weyl_b x p q (m + r) *
        (starRingEnd ℂ) (weyl_b x p q (m + r'))‖ =
      ‖weyl_C x p q (if r' ≤ r then r - r' else r' - r)‖ := by
  by_cases h : r' ≤ r
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simp only [h, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [weyl_D x p q H r' d hr]
  · simp only [h, ↓reduceIte]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    rw [Nat.add_sub_cancel_left]
    have hc : ∑ m ∈ Finset.Icc (p - H + 1) q, weyl_b x p q (m + r) *
        (starRingEnd ℂ) (weyl_b x p q (m + ((r + d : ℕ) : ℤ))) =
        (starRingEnd ℂ) (∑ m ∈ Finset.Icc (p - H + 1) q,
          weyl_b x p q (m + ((r + d : ℕ) : ℤ)) *
            (starRingEnd ℂ) (weyl_b x p q (m + (r : ℤ)))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, Complex.conj_conj, mul_comm]
    rw [hc, weyl_D x p q H r d hr', Complex.norm_conj]

theorem weyl_row (g : ℕ → ℝ) (hg : ∀ h, 0 ≤ g h) (H r : ℕ) (hr : r < H) :
    ∑ r' ∈ Finset.range H, (if r' ≤ r then g (r - r') else g (r' - r)) ≤
      g 0 + 2 * ∑ h ∈ Finset.Ico 1 H, g h := by
  rw [Finset.sum_ite]
  have hrange : ∑ h ∈ Finset.range H, g h = g 0 + ∑ h ∈ Finset.Ico 1 H, g h := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  have h1 : ∑ r' ∈ (Finset.range H).filter (· ≤ r), g (r - r') ≤
      g 0 + ∑ h ∈ Finset.Ico 1 H, g h := by
    have hinj : Set.InjOn (fun r' => r - r') ((Finset.range H).filter (· ≤ r) : Finset ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb hab
      omega
    rw [← hrange, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
    intro i hi
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  have h2 : ∑ r' ∈ (Finset.range H).filter (fun r' => ¬ r' ≤ r), g (r' - r) ≤
      ∑ h ∈ Finset.Ico 1 H, g h := by
    have hinj : Set.InjOn (fun r' => r' - r)
        ((Finset.range H).filter (fun r' => ¬ r' ≤ r) : Finset ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ha hb hab
      omega
    rw [← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hg i)
    intro i hi
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hi ⊢
    omega
  linarith

set_option maxHeartbeats 800000 in
/-- Weyl–van der Corput differencing inequality. -/
theorem weyl_sq (x : ℤ → ℝ) (p q : ℤ) (N : ℝ) (H : ℕ) (hH : 1 ≤ H)
    (hN : ((Finset.Icc p q).card : ℝ) ≤ N) :
    ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2 ≤
      (1 + N / H) * (N + 2 * ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Icc p (q - (h : ℤ)), eC (x (n + (h : ℤ)) - x n)‖) := by
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH
  have hSB : (H : ℂ) * ∑ n ∈ Finset.Icc p q, eC (x n) =
      ∑ m ∈ Finset.Icc (p - H + 1) q, weyl_B x p q H m := by
    unfold weyl_B
    rw [Finset.sum_comm,
      Finset.sum_congr rfl (fun r hr => weyl_S x p q H r (Finset.mem_range.1 hr))]
    simp
  -- Cauchy–Schwarz
  have hCS : (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2 ≤
      ((Finset.Icc (p - H + 1) q).card : ℝ) *
        ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 := by
    have h1 : (H : ℝ) * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ≤
        ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ := by
      have := congrArg norm hSB
      rw [norm_mul, Complex.norm_natCast] at this
      rw [this]
      exact norm_sum_le _ _
    calc (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2
        = ((H : ℝ) * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖) ^ 2 := by ring
      _ ≤ (∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖) ^ 2 := by
        gcongr
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  -- Expansion of the sum of squares
  have hT : (((∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 : ℝ)) : ℂ) =
      ∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H, ∑ m ∈ Finset.Icc (p - H + 1) q,
        weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r')) := by
    push_cast
    have hm : ∀ m : ℤ, ((‖weyl_B x p q H m‖ : ℝ) : ℂ) ^ 2 =
        ∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H,
          weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r')) := by
      intro m
      rw [← Complex.mul_conj']
      simp only [weyl_B, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_congr rfl (fun m _ => hm m), Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
  have hTle : ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 ≤
      H * (‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖) := by
    have hnn : 0 ≤ ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 :=
      Finset.sum_nonneg fun m _ => by positivity
    have h1 : ∑ m ∈ Finset.Icc (p - H + 1) q, ‖weyl_B x p q H m‖ ^ 2 =
        ‖∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H, ∑ m ∈ Finset.Icc (p - H + 1) q,
          weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r'))‖ := by
      rw [← hT, Complex.norm_real, Real.norm_of_nonneg hnn]
    rw [h1]
    calc _ ≤ ∑ r ∈ Finset.range H, ‖∑ r' ∈ Finset.range H, ∑ m ∈ Finset.Icc (p - H + 1) q,
          weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r'))‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H, ‖∑ m ∈ Finset.Icc (p - H + 1) q,
          weyl_b x p q (m + r) * (starRingEnd ℂ) (weyl_b x p q (m + r'))‖ :=
        Finset.sum_le_sum fun r _ => norm_sum_le _ _
      _ = ∑ r ∈ Finset.range H, ∑ r' ∈ Finset.range H,
          (if r' ≤ r then ‖weyl_C x p q (r - r')‖ else ‖weyl_C x p q (r' - r)‖) := by
        refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun r' hr' => ?_
        rw [weyl_Dnorm x p q H r r' (Finset.mem_range.1 hr) (Finset.mem_range.1 hr')]
        split_ifs <;> rfl
      _ ≤ ∑ _r ∈ Finset.range H,
          (‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖) :=
        Finset.sum_le_sum fun r hr =>
          weyl_row (fun h => ‖weyl_C x p q h‖) (fun h => norm_nonneg _) H r
            (Finset.mem_range.1 hr)
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hC0 : ‖weyl_C x p q 0‖ ≤ N := by
    have : ‖weyl_C x p q 0‖ = ((Finset.Icc p q).card : ℝ) := by
      have h0 : weyl_C x p q 0 = ((Finset.Icc p q).card : ℂ) := by
        have : eC 0 = 1 := by simpa using eC_intCast 0
        simp [weyl_C, this]
      rw [h0, Complex.norm_natCast]
    rw [this]; exact hN
  have hK : ((Finset.Icc (p - H + 1) q).card : ℝ) ≤ N + H := by
    have hk : (Finset.Icc (p - H + 1) q).card ≤ (Finset.Icc p q).card + H := by
      simp only [Int.card_Icc]; omega
    have : ((Finset.Icc (p - H + 1) q).card : ℝ) ≤ (Finset.Icc p q).card + H := by
      exact_mod_cast hk
    linarith
  have hSig : 0 ≤ ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖ :=
    Finset.sum_nonneg fun h _ => norm_nonneg _
  have hN0 : 0 ≤ N := le_trans (Nat.cast_nonneg _) hN
  have hA : 0 ≤ ‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖ :=
    add_nonneg (norm_nonneg _) (mul_nonneg (by norm_num) hSig)
  have hmain : (H : ℝ) * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2 ≤
      (N + H) * (N + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖) := by
    have h2 : (H : ℝ) * ((H : ℝ) * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2) ≤
        (H : ℝ) * (((Finset.Icc (p - H + 1) q).card : ℝ) *
          (‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖)) := by
      calc _ = (H : ℝ) ^ 2 * ‖∑ n ∈ Finset.Icc p q, eC (x n)‖ ^ 2 := by ring
        _ ≤ _ := hCS
        _ ≤ ((Finset.Icc (p - H + 1) q).card : ℝ) *
            (H * (‖weyl_C x p q 0‖ + 2 * ∑ h ∈ Finset.Ico 1 H, ‖weyl_C x p q h‖)) := by
          exact mul_le_mul_of_nonneg_left hTle (Nat.cast_nonneg _)
        _ = _ := by ring
    have h3 := le_of_mul_le_mul_left h2 hHpos
    refine h3.trans ?_
    exact mul_le_mul hK (add_le_add hC0 le_rfl) hA (add_nonneg hN0 hHpos.le)
  have hfin : 1 + N / H = (N + H) / H := by field_simp; ring
  rw [hfin, div_mul_eq_mul_div, le_div_iff₀ hHpos]
  unfold weyl_C at hmain
  rw [mul_comm _ (H : ℝ)]
  exact hmain

theorem base_mvt (f f' : ℝ → ℝ) (a b m M : ℝ) (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (h : ∀ t ∈ Set.Icc a b, m ≤ f' t ∧ f' t ≤ M) :
    m * (b - a) ≤ f b - f a ∧ f b - f a ≤ M * (b - a) := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope f f' hlt
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd t (Set.Ioo_subset_Icc_self ht))
    have hpos : 0 < b - a := sub_pos.2 hlt
    have hcm := h c (Set.Ioo_subset_Icc_self hc)
    rw [eq_div_iff hpos.ne'] at hc'
    constructor <;> nlinarith [hcm.1, hcm.2]

theorem base_fiber_bound (S : Finset ℤ) (F : ℤ → ℂ) (key : ℤ → ℤ) (a b : ℤ) (c : ℝ)
    (hmaps : ∀ n ∈ S, key n ∈ Finset.Icc a b)
    (hc : ∀ m : ℤ, ‖∑ n ∈ S with key n = m, F n‖ ≤ c) :
    ‖∑ n ∈ S, F n‖ ≤ ((Finset.Icc a b).card : ℝ) * c := by
  rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _m ∈ Finset.Icc a b, c := Finset.sum_le_sum fun m _ => hc m
    _ = _ := by simp

theorem base_card_Icc (a b : ℤ) (h : a ≤ b) :
    ((Finset.Icc a b).card : ℝ) = (b : ℝ) + 1 - a := by
  rw [Int.card_Icc]
  have h1 : (((b + 1 - a).toNat : ℕ) : ℤ) = b + 1 - a := Int.toNat_of_nonneg (by omega)
  have h2 := congrArg (Int.cast : ℤ → ℝ) h1
  push_cast at h2
  linarith

theorem base_good_fiber (G Y : ℤ → ℝ) (p q : ℤ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hY : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q → Y s ≤ Y t)
    (hG : ∀ n : ℤ, p ≤ n → n + 1 ≤ q → Y n ≤ G (n + 1) - G n ∧ G (n + 1) - G n ≤ Y (n + 1))
    (m : ℤ) :
    ‖∑ n ∈ ((Finset.Icc p q).filter (fun n => ¬ |Y n - round (Y n)| < δ)).filter
      (fun n => ⌊Y n⌋ = m), eC (G n)‖ ≤ 4 / δ := by
  obtain ⟨F, hF⟩ : ∃ F, F = ((Finset.Icc p q).filter
      (fun n => ¬ |Y n - round (Y n)| < δ)).filter (fun n => ⌊Y n⌋ = m) := ⟨_, rfl⟩
  rw [← hF]
  have hmem : ∀ n, n ∈ F →
      (p ≤ n ∧ n ≤ q) ∧ ⌊Y n⌋ = m ∧ δ ≤ Y n - m ∧ Y n - m ≤ 1 - δ := by
    intro n hn
    rw [hF] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc, not_lt] at hn
    obtain ⟨⟨hpq, hδn⟩, hfl⟩ := hn
    have h1 := hδn.trans (round_le (Y n) m)
    have h2 := hδn.trans (round_le (Y n) (m + 1))
    have f1 : (m : ℝ) ≤ Y n := by rw [← hfl]; exact Int.floor_le _
    have f2 : Y n < m + 1 := by rw [← hfl]; exact Int.lt_floor_add_one _
    rw [abs_of_nonneg (by linarith)] at h1
    rw [abs_of_neg (by push_cast; linarith)] at h2
    push_cast at h2
    exact ⟨hpq, hfl, by linarith, by linarith⟩
  by_cases hne : F.Nonempty
  · obtain ⟨u, hu, hule⟩ : ∃ u ∈ F, ∀ n ∈ F, u ≤ n :=
      ⟨F.min' hne, Finset.min'_mem F hne, fun n hn => Finset.min'_le F n hn⟩
    obtain ⟨v, hv, hvle⟩ : ∃ v ∈ F, ∀ n ∈ F, n ≤ v :=
      ⟨F.max' hne, Finset.max'_mem F hne, fun n hn => Finset.le_max' F n hn⟩
    obtain ⟨hup, hfu, hu1, hu2⟩ := hmem _ hu
    obtain ⟨hvp, hfv, hv1, hv2⟩ := hmem _ hv
    have hconv : ∀ n, u ≤ n → n ≤ v → n ∈ F := by
      intro n h1 h2
      have hYu := hY _ _ hup.1 h1 (h2.trans hvp.2)
      have hYv := hY _ _ (hup.1.trans h1) h2 hvp.2
      have hfn : ⌊Y n⌋ = m := by
        have a1 := Int.floor_mono hYu
        have a2 := Int.floor_mono hYv
        omega
      have hall : ∀ k : ℤ, δ ≤ |Y n - k| := by
        intro k
        rcases le_or_gt k m with hk | hk
        · have : (k : ℝ) ≤ m := by exact_mod_cast hk
          rw [abs_of_nonneg (by linarith)]; linarith
        · have h3 : m + 1 ≤ k := hk
          have : (m : ℝ) + 1 ≤ k := by exact_mod_cast h3
          rw [abs_of_nonpos (by linarith)]; linarith
      rw [hF]
      simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
      exact ⟨⟨⟨hup.1.trans h1, h2.trans hvp.2⟩, hall _⟩, hfn⟩
    have hFeq : F = Finset.Icc u v := by
      ext n
      constructor
      · intro hn; exact Finset.mem_Icc.2 ⟨hule n hn, hvle n hn⟩
      · intro hn; exact hconv n (Finset.mem_Icc.1 hn).1 (Finset.mem_Icc.1 hn).2
    rw [hFeq]
    have hKL := kusmin_landau (fun n : ℤ => G n - ((m * n : ℤ) : ℝ)) u v hδ hδ2 ?_ ?_
    · have hs : ∑ n ∈ Finset.Icc u v, eC (G n - ((m * n : ℤ) : ℝ)) =
          ∑ n ∈ Finset.Icc u v, eC (G n) :=
        Finset.sum_congr rfl fun n _ => eC_sub_intCast _ _
      rwa [hs] at hKL
    · intro n h1 h2
      have hn := hconv n h1 h2.le
      have hn1 := hconv (n + 1) (by omega) (by omega)
      obtain ⟨⟨hpn, hnq⟩, _, hn_a, _⟩ := hmem n hn
      obtain ⟨⟨_, hn1q⟩, _, _, hn1_b⟩ := hmem (n + 1) hn1
      have := hG n hpn hn1q
      push_cast
      constructor <;> linarith [this.1, this.2]
    · intro n h1 h2
      have hn := hconv n h1 (by omega)
      have hn1 := hconv (n + 1) (by omega) (by omega)
      have hn2 := hconv (n + 2) (by omega) (by omega)
      obtain ⟨⟨hpn, hnq⟩, _⟩ := hmem n hn
      obtain ⟨⟨hpn1, hn1q⟩, _⟩ := hmem (n + 1) hn1
      obtain ⟨⟨_, hn2q⟩, _⟩ := hmem (n + 2) hn2
      have e1 := hG n hpn hn1q
      have e2 := hG (n + 1) hpn1 (by omega)
      have e : n + 1 + 1 = n + 2 := by ring
      rw [e] at e2
      push_cast
      linarith [e1.1, e1.2, e2.1, e2.2]
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.sum_empty, norm_zero]
    positivity

theorem base_bad_fiber (Y : ℤ → ℝ) (p q : ℤ) (l δ : ℝ) (hl : 0 < l) (hδ : 0 < δ)
    (hY : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q → l * (t - s) ≤ Y t - Y s) (m : ℤ) :
    ((((Finset.Icc p q).filter (fun n => |Y n - round (Y n)| < δ)).filter
      (fun n => round (Y n) = m)).card : ℝ) ≤ 2 * δ / l + 1 := by
  obtain ⟨B, hB⟩ : ∃ B, B = ((Finset.Icc p q).filter
      (fun n => |Y n - round (Y n)| < δ)).filter (fun n => round (Y n) = m) := ⟨_, rfl⟩
  rw [← hB]
  have hmem : ∀ n, n ∈ B → (p ≤ n ∧ n ≤ q) ∧ |Y n - m| < δ := by
    intro n hn
    rw [hB] at hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hpq, hlt⟩, hm⟩ := hn
    rw [hm] at hlt
    exact ⟨hpq, hlt⟩
  by_cases hne : B.Nonempty
  · obtain ⟨u, hu, hule⟩ : ∃ u ∈ B, ∀ n ∈ B, u ≤ n :=
      ⟨B.min' hne, Finset.min'_mem B hne, fun n hn => Finset.min'_le B n hn⟩
    obtain ⟨v, hv, hvle⟩ : ∃ v ∈ B, ∀ n ∈ B, n ≤ v :=
      ⟨B.max' hne, Finset.max'_mem B hne, fun n hn => Finset.le_max' B n hn⟩
    have huv : u ≤ v := hule v hv
    have hsub : B ⊆ Finset.Icc u v := fun n hn =>
      Finset.mem_Icc.2 ⟨hule n hn, hvle n hn⟩
    have hcard : (B.card : ℝ) ≤ (v : ℝ) + 1 - u := by
      rw [← base_card_Icc u v huv]
      exact_mod_cast Finset.card_le_card hsub
    obtain ⟨⟨hpu, huq⟩, hYu⟩ := hmem u hu
    obtain ⟨⟨hpv, hvq⟩, hYv⟩ := hmem v hv
    have h1 := hY u v hpu huv hvq
    rw [abs_lt] at hYu hYv
    have h2 : ((v : ℝ) - u) < 2 * δ / l := by
      rw [lt_div_iff₀ hl]
      linarith [hYu.1, hYu.2, hYv.1, hYv.2]
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem base_core (G Y : ℤ → ℝ) (p q : ℤ) (l β N δ : ℝ) (hl : 0 < l) (hδ : 0 < δ)
    (hδ2 : δ ≤ 1 / 2) (hβ : 1 ≤ β) (hN0 : 0 ≤ N) (hN : (q : ℝ) - p ≤ N)
    (hY : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q →
      l * (t - s) ≤ Y t - Y s ∧ Y t - Y s ≤ β * l * (t - s))
    (hG : ∀ n : ℤ, p ≤ n → n + 1 ≤ q →
      Y n ≤ G (n + 1) - G n ∧ G (n + 1) - G n ≤ Y (n + 1)) :
    ‖∑ n ∈ Finset.Icc p q, eC (G n)‖ ≤ (β * l * N + 2) * (4 / δ + 2 * δ / l + 1) := by
  have hβl : 0 ≤ β * l := mul_nonneg (by linarith) hl.le
  have hT : 0 ≤ β * l * N + 2 := by
    have : 0 ≤ β * l * N := mul_nonneg hβl hN0
    linarith
  have hF : 0 ≤ 4 / δ + 2 * δ / l + 1 := by positivity
  rcases lt_or_ge q p with hpq | hpq
  · rw [Finset.Icc_eq_empty (not_le.2 hpq)]
    simp only [Finset.sum_empty, norm_zero]
    exact mul_nonneg hT hF
  have hmono : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q → Y s ≤ Y t := by
    intro s t h1 h2 h3
    have h4 := (hY s t h1 h2 h3).1
    have h5 : (s : ℝ) ≤ t := by exact_mod_cast h2
    nlinarith [mul_nonneg hl.le (sub_nonneg.2 h5)]
  have hYb : Y q - Y p ≤ β * l * N := by
    have h1 := (hY p q le_rfl hpq le_rfl).2
    nlinarith [mul_le_mul_of_nonneg_left hN hβl]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc p q)
    (fun n => |Y n - round (Y n)| < δ) (fun n => eC (G n))]
  have hgood : ‖∑ n ∈ (Finset.Icc p q).filter (fun n => ¬ |Y n - round (Y n)| < δ),
      eC (G n)‖ ≤ (β * l * N + 2) * (4 / δ) := by
    refine (base_fiber_bound _ _ (fun n => ⌊Y n⌋) ⌊Y p⌋ ⌊Y q⌋ (4 / δ) ?_
      (base_good_fiber G Y p q δ hδ hδ2 hmono hG)).trans ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨Int.floor_mono (hmono _ _ le_rfl hn.1.1 hn.1.2),
        Int.floor_mono (hmono _ _ hn.1.1 hn.1.2 le_rfl)⟩
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hle : ⌊Y p⌋ ≤ ⌊Y q⌋ := Int.floor_mono (hmono _ _ le_rfl hpq le_rfl)
      rw [base_card_Icc _ _ hle]
      have := Int.floor_le (Y q)
      have := Int.sub_one_lt_floor (Y p)
      linarith
  have hbad : ‖∑ n ∈ (Finset.Icc p q).filter (fun n => |Y n - round (Y n)| < δ),
      eC (G n)‖ ≤ (β * l * N + 2) * (2 * δ / l + 1) := by
    have hrmono : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q → round (Y s) ≤ round (Y t) := by
      intro s t h1 h2 h3
      rw [round_eq, round_eq]
      exact Int.floor_mono (by linarith [hmono s t h1 h2 h3])
    refine (base_fiber_bound _ _ (fun n => round (Y n)) (round (Y p)) (round (Y q))
      (2 * δ / l + 1) ?_ (fun m => ?_)).trans ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨hrmono _ _ le_rfl hn.1.1 hn.1.2, hrmono _ _ hn.1.1 hn.1.2 le_rfl⟩
    · refine (norm_sum_le _ _).trans ?_
      simp only [norm_eC, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact base_bad_fiber Y p q l δ hl hδ (fun s t h1 h2 h3 => (hY s t h1 h2 h3).1) m
    · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hle : round (Y p) ≤ round (Y q) := hrmono _ _ le_rfl hpq le_rfl
      rw [base_card_Icc _ _ hle]
      have := round_le_add_half (Y q)
      have := sub_half_lt_round (Y p)
      linarith
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ _ := add_le_add hbad hgood
    _ = _ := by ring

/-- Second-derivative test. -/
theorem vdc_two : VdC 2 (1 / 2) 1 (1 / 2) := by
  refine ⟨14, by norm_num, ?_⟩
  intro N l β p q g hN hl hβ hcard hch
  obtain ⟨g1, hd1, g2, hd2, hg2⟩ := hch
  have hsq : (1 : ℝ) - 1 = 0 := sub_self _
  rw [hsq, Real.rpow_zero, one_mul, Real.rpow_neg hl.le, ← Real.sqrt_eq_rpow]
  obtain ⟨δ, hδdef⟩ : ∃ δ, δ = √l := ⟨_, rfl⟩
  have hδ : 0 < δ := hδdef ▸ Real.sqrt_pos.2 hl
  have hδl : δ ^ 2 = l := by rw [hδdef]; exact Real.sq_sqrt hl.le
  rw [← hδdef]
  have hcardS : ‖∑ n ∈ Finset.Icc p q, eC (g (n : ℝ))‖ ≤ N := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_eC, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact hcard
  have hNδ : 0 ≤ N * δ := mul_nonneg (by linarith) hδ.le
  have hδinv : 0 < 1 / δ := by positivity
  have hδinv' : 0 < δ⁻¹ := by positivity
  rcases le_or_gt (1 / 16) l with hl16 | hl16
  · have hδ4 : 1 / 4 ≤ δ := by nlinarith
    have h1 : N ≤ 4 * (N * δ) := by nlinarith
    have h2 : N * δ + δ⁻¹ ≤ β * (N * δ + δ⁻¹) :=
      le_mul_of_one_le_left (by positivity) hβ
    linarith
  · have hδ4 : δ ≤ 1 / 4 := by nlinarith
    have hq : (q : ℝ) - p + 1 ≤ N := by
      refine le_trans ?_ hcard
      rcases le_or_gt p q with h | h
      · rw [base_card_Icc _ _ h]; linarith
      · have : (q : ℝ) + 1 ≤ p := by exact_mod_cast h
        rw [Finset.Icc_eq_empty (not_le.2 h)]
        simp only [Finset.card_empty, Nat.cast_zero]
        linarith
    have hYr : ∀ s t : ℝ, s ∈ Set.Icc (p : ℝ) q → t ∈ Set.Icc (p : ℝ) q → s ≤ t →
        l * (t - s) ≤ g1 t - g1 s ∧ g1 t - g1 s ≤ β * l * (t - s) := by
      intro s t hs ht hst
      have hsub : Set.Icc s t ⊆ Set.Icc (p : ℝ) q := fun x hx =>
        ⟨hs.1.trans hx.1, hx.2.trans ht.2⟩
      exact base_mvt g1 g2 s t l (β * l) hst (fun x hx => hd2 x (hsub hx))
        (fun x hx => hg2 x (hsub hx))
    have hmonoR : ∀ s t : ℝ, s ∈ Set.Icc (p : ℝ) q → t ∈ Set.Icc (p : ℝ) q → s ≤ t →
        g1 s ≤ g1 t := by
      intro s t hs ht hst
      have := (hYr s t hs ht hst).1
      nlinarith [mul_nonneg hl.le (sub_nonneg.2 hst)]
    have hY : ∀ s t : ℤ, p ≤ s → s ≤ t → t ≤ q →
        l * ((t : ℝ) - s) ≤ g1 t - g1 s ∧ g1 t - g1 s ≤ β * l * ((t : ℝ) - s) := by
      intro s t h1 h2 h3
      exact hYr s t ⟨by exact_mod_cast h1, by exact_mod_cast h2.trans h3⟩
        ⟨by exact_mod_cast h1.trans h2, by exact_mod_cast h3⟩ (by exact_mod_cast h2)
    have hG : ∀ n : ℤ, p ≤ n → n + 1 ≤ q →
        g1 (n : ℝ) ≤ g (((n + 1 : ℤ)) : ℝ) - g n ∧
          g (((n + 1 : ℤ)) : ℝ) - g n ≤ g1 (((n + 1 : ℤ)) : ℝ) := by
      intro n h1 h2
      have hn : (n : ℝ) ∈ Set.Icc (p : ℝ) q :=
        ⟨by exact_mod_cast h1, by exact_mod_cast (by omega : n ≤ q)⟩
      have hn1 : ((n + 1 : ℤ) : ℝ) ∈ Set.Icc (p : ℝ) q :=
        ⟨by exact_mod_cast (by omega : p ≤ n + 1), by exact_mod_cast h2⟩
      have hle : (n : ℝ) ≤ ((n + 1 : ℤ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
      have hsub : Set.Icc (n : ℝ) ((n + 1 : ℤ) : ℝ) ⊆ Set.Icc (p : ℝ) q := fun x hx =>
        ⟨hn.1.trans hx.1, hx.2.trans hn1.2⟩
      have res := base_mvt g g1 n ((n + 1 : ℤ) : ℝ) (g1 n) (g1 ((n + 1 : ℤ) : ℝ)) hle
        (fun x hx => hd1 x (hsub hx))
        (fun x hx => ⟨hmonoR _ _ hn (hsub hx) hx.1, hmonoR _ _ (hsub hx) hn1 hx.2⟩)
      have hc : (((n + 1 : ℤ) : ℝ)) - n = 1 := by push_cast; ring
      rw [hc, mul_one, mul_one] at res
      exact res
    have core := base_core (fun n : ℤ => g (n : ℝ)) (fun n : ℤ => g1 (n : ℝ)) p q l β N δ
      hl hδ (by linarith) hβ (by linarith) (by linarith) hY hG
    refine core.trans ?_
    have hel : 2 * δ / l = 2 / δ := by rw [← hδl]; field_simp
    have hone : 1 ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
    have hF : 4 / δ + 2 * δ / l + 1 ≤ 7 / δ := by
      rw [hel]
      have : 4 / δ + 2 / δ = 6 / δ := by ring
      have h7 : 7 / δ = 6 / δ + 1 / δ := by ring
      linarith
    have hT : 0 ≤ β * l * N + 2 := by
      have : 0 ≤ β * l * N := mul_nonneg (mul_nonneg (by linarith) hl.le) (by linarith)
      linarith
    have h3 : (β * l * N + 2) * (7 / δ) = 7 * (β * N * δ) + 14 * (1 / δ) := by
      rw [← hδl]; field_simp; ring
    have h4 : 0 ≤ β * N * δ := mul_nonneg (mul_nonneg (by linarith) (by linarith)) hδ.le
    have h5 : 1 / δ ≤ β * (1 / δ) := le_mul_of_one_le_left hδinv.le hβ
    calc _ ≤ (β * l * N + 2) * (7 / δ) := mul_le_mul_of_nonneg_left hF hT
      _ = 7 * (β * N * δ) + 14 * (1 / δ) := h3
      _ ≤ _ := by
        rw [one_div]
        rw [one_div] at h5
        nlinarith

/-- Differencing lowers the order of the derivative chain by one. -/
theorem chain_diff : ∀ (k : ℕ) (g : ℝ → ℝ) (p q l β h : ℝ), 0 < h →
    Chain (k + 1) g (Set.Icc p q) l β →
    Chain k (fun t => g (t + h) - g t) (Set.Icc p (q - h)) (h * l) β
  | 0, g, p, q, l, β, h, hh, ⟨g1, hd, hb⟩ => by
    intro t ht
    have hsub : Set.Icc t (t + h) ⊆ Set.Icc p q := fun s hs =>
      ⟨ht.1.trans hs.1, hs.2.trans (by linarith [ht.2])⟩
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope g g1 (by linarith : t < t + h)
      (fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt)
      (fun s hs => hd s (hsub ⟨hs.1.le, hs.2.le⟩))
    have hcm : c ∈ Set.Icc p q := hsub ⟨hc.1.le, hc.2.le⟩
    have heq : g (t + h) - g t = g1 c * h := by
      rw [hc', show t + h - t = h by ring]
      exact (div_mul_cancel₀ _ hh.ne').symm
    obtain ⟨hb1, hb2⟩ := hb c hcm
    simp only [heq]
    constructor <;> nlinarith
  | k + 1, g, p, q, l, β, h, hh, ⟨g1, hd, hc⟩ =>
    ⟨fun t => g1 (t + h) - g1 t, fun t ht =>
      ((hd (t + h) ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_add_const t h).sub
        (hd t ⟨ht.1, by linarith [ht.2]⟩),
      chain_diff k g1 p q l β h hh hc⟩

theorem step_sq_rpow {y : ℝ} (hy : 0 ≤ y) (r : ℝ) : (y ^ r) ^ 2 = y ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy, mul_comm]; norm_num

theorem step_norm_sum_le (p q : ℤ) (N : ℝ) (g : ℝ → ℝ)
    (hcard : ((Finset.Icc p q).card : ℝ) ≤ N) :
    ‖∑ n ∈ Finset.Icc p q, eC (g (n : ℝ))‖ ≤ N :=
  calc _ ≤ ∑ n ∈ Finset.Icc p q, ‖eC (g (n : ℝ))‖ := norm_sum_le _ _
    _ = ((Finset.Icc p q).card : ℝ) := by simp [norm_eC]
    _ ≤ N := hcard

/-- The choice of the shift length in the Weyl step. -/
theorem step_choose {N l a : ℝ} (hN : 1 ≤ N) (hl : 0 < l) (hl1 : l < 1) (ha : 0 < a)
    (ha1 : a ≤ 1) :
    ∃ H : ℕ, 1 ≤ H ∧ (H : ℝ) ≤ 2 * N ∧ N ^ 2 / H ≤ N ^ 2 * l ^ (a / (1 + a)) + N ∧
      ((H : ℝ) * l) ^ a ≤ 2 * l ^ (a / (1 + a)) := by
  have hN0 : 0 < N := by linarith
  have hl0 : 0 ≤ l := hl.le
  set x : ℝ := l ^ (-(a / (1 + a))) with hx
  have hxpos : 0 < x := by positivity
  have hx1 : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1.le
    (by have : 0 < a / (1 + a) := by positivity
        linarith)
  set m : ℝ := min x N with hm
  have hm1 : 1 ≤ m := le_min hx1 hN
  have hmpos : 0 < m := by linarith
  set H : ℕ := ⌈m⌉₊ with hHdef
  have hmH : m ≤ H := Nat.le_ceil m
  have hHm : (H : ℝ) < m + 1 := Nat.ceil_lt_add_one hmpos.le
  have hH1 : 1 ≤ H := by
    have : (1 : ℝ) ≤ H := hm1.trans hmH
    exact_mod_cast this
  have hHx : (H : ℝ) ≤ 2 * x := by linarith [min_le_left x N]
  have hHN : (H : ℝ) ≤ 2 * N := by linarith [min_le_right x N]
  set u : ℝ := l ^ (a / (1 + a)) with hu
  have hu0 : 0 ≤ u := by positivity
  have hxu : x = u⁻¹ := by rw [hx, hu, Real.rpow_neg hl0]
  refine ⟨H, hH1, hHN, ?_, ?_⟩
  · have h1 : N ^ 2 / H ≤ N ^ 2 / m :=
      div_le_div_of_nonneg_left (by positivity) hmpos hmH
    refine h1.trans ?_
    rcases min_choice x N with h | h
    · rw [hm, h, hxu, div_inv_eq_mul]; linarith
    · rw [hm, h, pow_two, mul_div_assoc, div_self hN0.ne', mul_one]
      have : 0 ≤ N * N * u := by positivity
      linarith
  · have hxl : (x * l) ^ a = u := by
      have h1 : x * l = l ^ (1 / (1 + a)) := by
        have : x * l = l ^ (-(a / (1 + a)) + 1) := by
          rw [Real.rpow_add hl, Real.rpow_one]
        rw [this]
        congr 1
        field_simp
        ring
      rw [h1, ← Real.rpow_mul hl0, hu]
      congr 1
      field_simp
    have h1 : (H : ℝ) * l ≤ 2 * (x * l) :=
      calc (H : ℝ) * l ≤ (2 * x) * l := mul_le_mul_of_nonneg_right hHx hl0
        _ = 2 * (x * l) := by ring
    calc ((H : ℝ) * l) ^ a ≤ (2 * (x * l)) ^ a :=
          Real.rpow_le_rpow (by positivity) h1 ha.le
      _ = 2 ^ a * u := by rw [Real.mul_rpow (by norm_num) (by positivity), hxl]
      _ ≤ 2 * u := by
          refine mul_le_mul_of_nonneg_right ?_ hu0
          calc (2 : ℝ) ^ a ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
            _ = 2 := Real.rpow_one 2

/-- The arithmetic of the Weyl step. -/
theorem step_ineq {s N l β C₀ a b d a' b' d' : ℝ} {H : ℕ} (hC₀ : 1 ≤ C₀)
    (hβ : 1 ≤ β) (hN : 1 ≤ N) (hl : 0 < l) (hl1 : l < 1) (ha : 0 < a)
    (hb1 : b ≤ 1) (hd : 0 < d) (ha' : a' = a / (2 * (1 + a))) (hb' : b' = b / 2)
    (hd' : d' = d / 2) (hH1 : 1 ≤ H) (hHN : (H : ℝ) ≤ 2 * N)
    (hNH : N ^ 2 / H ≤ N ^ 2 * l ^ (a / (1 + a)) + N)
    (hHl : ((H : ℝ) * l) ^ a ≤ 2 * l ^ (a / (1 + a)))
    (hS : s ^ 2 ≤ (1 + N / H) * (N + 2 * (H * (C₀ * β *
      (N * ((H : ℝ) * l) ^ a + N ^ (1 - b) * l ^ (-d)))))) :
    s ≤ 13 * C₀ * β * (N * l ^ a' + N ^ (1 - b') * l ^ (-d')) := by
  have hN0 : 0 < N := by linarith
  have hl0 : 0 ≤ l := hl.le
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  have hCB1 : 1 ≤ C₀ * β := by nlinarith
  set u : ℝ := l ^ (a / (1 + a)) with hu
  have hu0 : 0 ≤ u := by positivity
  set Y : ℝ := N * ((H : ℝ) * l) ^ a + N ^ (1 - b) * l ^ (-d) with hY
  have hNN : N * N ^ (1 - b) = N ^ (2 - b) := by
    rw [← Real.rpow_one_add' hN0.le (by linarith)]
    congr 1; ring
  set V : ℝ := N ^ (2 - b) * l ^ (-d) with hVdef
  have hl_d : 1 ≤ l ^ (-d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl1.le (by linarith)
  have hNV : N ≤ V := by
    have h1 : N ≤ N ^ (2 - b) := by
      calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
        _ ≤ N ^ (2 - b) := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
    calc N ≤ N ^ (2 - b) * 1 := by rw [mul_one]; exact h1
      _ ≤ V := mul_le_mul_of_nonneg_left hl_d (by positivity)
  have hV0 : 0 ≤ V := by positivity
  have hYnn : 0 ≤ Y := by positivity
  have hNY : N * Y ≤ 2 * (N ^ 2 * u) + V := by
    have h1 : N * Y = N * (N * ((H : ℝ) * l) ^ a) + N * N ^ (1 - b) * l ^ (-d) := by
      rw [hY]; ring
    rw [h1, hNN, ← hVdef]
    have h2 : N * (N * ((H : ℝ) * l) ^ a) ≤ N * (N * (2 * u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHl hN0.le) hN0.le
    have h3 : N * (N * (2 * u)) = 2 * (N ^ 2 * u) := by ring
    linarith
  have hT0 : 0 ≤ C₀ * β * Y := by positivity
  have hmain : s ^ 2 ≤ 13 * (C₀ * β) * (N ^ 2 * u + V) := by
    have e1 : (1 + N / H) * (N + 2 * (H * (C₀ * β * Y))) =
        N + N ^ 2 / H + 2 * H * (C₀ * β * Y) + 2 * N * (C₀ * β * Y) := by
      field_simp
      ring
    have h2 : 2 * (H : ℝ) * (C₀ * β * Y) + 2 * N * (C₀ * β * Y) ≤ 6 * N * (C₀ * β * Y) := by
      have := mul_nonneg (by linarith : 0 ≤ 4 * N - 2 * (H : ℝ)) hT0
      linarith
    have h3 : N * (C₀ * β * Y) ≤ (C₀ * β) * (2 * (N ^ 2 * u) + V) := by
      have : N * (C₀ * β * Y) = (C₀ * β) * (N * Y) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hNY (by positivity)
    have hW1 : 0 ≤ N ^ 2 * u := by positivity
    have h4 := mul_nonneg (sub_nonneg.2 hCB1) hW1
    have h5 := mul_nonneg (sub_nonneg.2 hCB1) hV0
    linarith
  have ha'0 : 0 < a' := by rw [ha']; positivity
  have hA2 : (N * l ^ a') ^ 2 = N ^ 2 * u := by
    rw [mul_pow, step_sq_rpow hl0, hu]
    congr 2
    rw [ha']; field_simp
  have hB2 : (N ^ (1 - b') * l ^ (-d')) ^ 2 = V := by
    rw [mul_pow, step_sq_rpow hN0.le, step_sq_rpow hl0, hVdef]
    congr 2
    · rw [hb']; ring
    · rw [hd']; ring
  rw [← hA2, ← hB2] at hmain
  have hA : 0 ≤ N * l ^ a' := by positivity
  have hB : 0 ≤ N ^ (1 - b') * l ^ (-d') := by positivity
  set A := N * l ^ a'
  set B := N ^ (1 - b') * l ^ (-d')
  have hK : 1 ≤ 13 * (C₀ * β) := by linarith
  have hfin : s ^ 2 ≤ (13 * (C₀ * β) * (A + B)) ^ 2 := by
    refine hmain.trans ?_
    have h1 : A ^ 2 + B ^ 2 ≤ (A + B) ^ 2 := by nlinarith
    have h2 : 13 * (C₀ * β) * (A + B) ^ 2 ≤ (13 * (C₀ * β)) ^ 2 * (A + B) ^ 2 := by
      have h0 : 0 ≤ (A + B) ^ 2 := by positivity
      have := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 13 * (C₀ * β)) (sub_nonneg.2 hK)) h0
      linarith
    calc 13 * (C₀ * β) * (A ^ 2 + B ^ 2) ≤ 13 * (C₀ * β) * (A + B) ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
      _ ≤ (13 * (C₀ * β)) ^ 2 * (A + B) ^ 2 := h2
      _ = _ := by ring
  have hR : 0 ≤ 13 * (C₀ * β) * (A + B) := by positivity
  have := abs_le_of_sq_le_sq' hfin hR
  calc _ ≤ 13 * (C₀ * β) * (A + B) := this.2
    _ = _ := by ring

/-- One Weyl differencing step: the `(k+1)`-th derivative test from the `k`-th. -/
theorem vdc_step {k : ℕ} {a b d a' b' d' : ℝ} (h : VdC k a b d) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb1 : b ≤ 1) (hd : 0 < d)
    (ha' : a' = a / (2 * (1 + a))) (hb' : b' = b / 2) (hd' : d' = d / 2) :
    VdC (k + 1) a' b' d' := by
  obtain ⟨C₀, hC₀, hV⟩ := h
  refine ⟨13 * C₀, by linarith, ?_⟩
  intro N l β p q g hN hl hβ hcard hchain
  have hN0 : 0 < N := by linarith
  have hS0 := step_norm_sum_le p q N g hcard
  have hl0 : 0 ≤ l := hl.le
  have ha'0 : 0 < a' := by rw [ha']; positivity
  by_cases hl1 : 1 ≤ l
  · have hA : 0 ≤ N * l ^ a' := by positivity
    have hB : 0 ≤ N ^ (1 - b') * l ^ (-d') := by positivity
    have : N ≤ N * l ^ a' := by
      have := Real.one_le_rpow hl1 ha'0.le
      nlinarith
    have h1 : N * l ^ a' ≤ 13 * C₀ * β * (N * l ^ a' + N ^ (1 - b') * l ^ (-d')) := by
      have : 1 ≤ 13 * C₀ * β := by nlinarith
      nlinarith
    linarith
  replace hl1 := not_le.1 hl1
  obtain ⟨H, hH1, hHN, hNH, hHl⟩ := step_choose hN hl hl1 ha ha1
  have hHpos : (0 : ℝ) < H := by exact_mod_cast hH1
  -- Weyl differencing
  have hW := weyl_sq (fun n : ℤ => g (n : ℝ)) p q N H hH1 hcard
  set Y : ℝ := N * ((H : ℝ) * l) ^ a + N ^ (1 - b) * l ^ (-d) with hY
  have hterm : ∀ h ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.Icc p (q - (h : ℤ)),
        eC ((fun n : ℤ => g (n : ℝ)) (n + (h : ℤ)) - (fun n : ℤ => g (n : ℝ)) n)‖ ≤
        C₀ * β * Y := by
    intro h hh
    obtain ⟨hh1, hhH⟩ := Finset.mem_Ico.1 hh
    have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh1
    have hhH' : (h : ℝ) ≤ H := by exact_mod_cast hhH.le
    have hhpos : (0 : ℝ) < h := by linarith
    have hcast : ((q - (h : ℤ) : ℤ) : ℝ) = (q : ℝ) - (h : ℝ) := by push_cast; ring
    have hch := chain_diff k g p q l β h hhpos hchain
    rw [← hcast] at hch
    have hcard' : ((Finset.Icc p (q - (h : ℤ))).card : ℝ) ≤ N := by
      refine le_trans ?_ hcard
      exact_mod_cast Finset.card_le_card (Finset.Icc_subset_Icc_right (by omega))
    have hVh := hV N (h * l) β p (q - (h : ℤ)) (fun t => g (t + h) - g t) hN
      (by positivity) hβ hcard' hch
    have hsum : ∑ n ∈ Finset.Icc p (q - (h : ℤ)),
        eC ((fun n : ℤ => g (n : ℝ)) (n + (h : ℤ)) - (fun n : ℤ => g (n : ℝ)) n) =
        ∑ n ∈ Finset.Icc p (q - (h : ℤ)), eC ((fun t => g (t + h) - g t) (n : ℝ)) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      simp
    rw [hsum]
    refine hVh.trans ?_
    have h1 : (h * l) ^ a ≤ ((H : ℝ) * l) ^ a := by
      rw [Real.mul_rpow hhpos.le hl0, Real.mul_rpow hHpos.le hl0]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hhpos.le hhH' ha.le)
        (by positivity)
    have h2 : (h * l) ^ (-d) ≤ l ^ (-d) := by
      rw [Real.mul_rpow hhpos.le hl0]
      have : (h : ℝ) ^ (-d) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hhr (by linarith)
      have h3 : 0 ≤ l ^ (-d) := by positivity
      nlinarith
    have hCb : 0 ≤ C₀ * β := by positivity
    refine mul_le_mul_of_nonneg_left ?_ hCb
    have hNb : 0 ≤ N ^ (1 - b) := by positivity
    rw [hY]
    exact add_le_add (mul_le_mul_of_nonneg_left h1 hN0.le)
      (mul_le_mul_of_nonneg_left h2 hNb)
  have hsumle : 2 * ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Icc p (q - (h : ℤ)),
          eC ((fun n : ℤ => g (n : ℝ)) (n + (h : ℤ)) - (fun n : ℤ => g (n : ℝ)) n)‖ ≤
      2 * (H * (C₀ * β * Y)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
    rw [Nat.card_Ico, nsmul_eq_mul]
    have : ((H - 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast Nat.sub_le H 1
    exact mul_le_mul_of_nonneg_right this (by positivity)
  have hS2 : ‖∑ n ∈ Finset.Icc p q, eC (g (n : ℝ))‖ ^ 2 ≤
      (1 + N / H) * (N + 2 * (H * (C₀ * β * Y))) :=
    hW.trans (mul_le_mul_of_nonneg_left (add_le_add_right hsumle N) (by positivity))
  exact step_ineq hC₀ hβ hN hl hl1 ha hb1 hd ha' hb' hd' hH1 hHN hNH
    hHl hS2

theorem vdc_three : VdC 3 (1 / 6) (1 / 2) (1 / 4) :=
  vdc_step vdc_two (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem vdc_four : VdC 4 (1 / 14) (1 / 4) (1 / 8) :=
  vdc_step vdc_three (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem vdc_five : VdC 5 (1 / 30) (1 / 8) (1 / 16) :=
  vdc_step vdc_four (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem asm_sign_chain (k : ℕ) (hk : k ≤ 5) (f : ℝ → ℝ) (a b l β : ℝ) (hl : 0 < l)
    (hf : ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)))
    (hlo : ∀ t ∈ Set.Icc a b, l ≤ |iteratedDeriv k f t|)
    (hup : ∀ t ∈ Set.Icc a b, |iteratedDeriv k f t| ≤ β * l) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ Chain k (fun t => s * f t) (Set.Icc a b) l β := by
  have hopen : IsOpen (Set.Ioo (a - 1) (b + 1)) := isOpen_Ioo
  have hsub : Set.Icc a b ⊆ Set.Ioo (a - 1) (b + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hdiff : ∀ r < 5, ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (iteratedDeriv r f) t := by
    intro r hr t ht
    have h1 := hf.differentiableOn_iteratedDerivWithin (m := r) (by exact_mod_cast hr)
      hopen.uniqueDiffOn
    have h2 : DifferentiableOn ℝ (iteratedDeriv r f) (Set.Ioo (a - 1) (b + 1)) :=
      h1.congr (fun x hx => (iteratedDerivWithin_of_isOpen hopen hx).symm)
    exact h2.differentiableAt (hopen.mem_nhds (hsub ht))
  have hcont : ContinuousOn (iteratedDeriv k f) (Set.Icc a b) := by
    have h1 := hf.continuousOn_iteratedDerivWithin (m := k) (by exact_mod_cast hk)
      hopen.uniqueDiffOn
    have h2 : ContinuousOn (iteratedDeriv k f) (Set.Ioo (a - 1) (b + 1)) :=
      h1.congr (fun x hx => (iteratedDerivWithin_of_isOpen hopen hx).symm)
    exact h2.mono hsub
  have hne : ∀ t ∈ Set.Icc a b, iteratedDeriv k f t ≠ 0 := by
    intro t ht h0
    have := hlo t ht
    rw [h0, abs_zero] at this
    linarith
  have hsign : (∀ t ∈ Set.Icc a b, 0 < iteratedDeriv k f t) ∨
      (∀ t ∈ Set.Icc a b, iteratedDeriv k f t < 0) := by
    by_cases hpos : ∀ t ∈ Set.Icc a b, 0 < iteratedDeriv k f t
    · exact Or.inl hpos
    · right
      push Not at hpos
      obtain ⟨t0, ht0, h0⟩ := hpos
      have h0' : iteratedDeriv k f t0 < 0 := lt_of_le_of_ne h0 (hne t0 ht0)
      intro t1 ht1
      by_contra hcon
      push Not at hcon
      have h1' : 0 < iteratedDeriv k f t1 := lt_of_le_of_ne hcon (Ne.symm (hne t1 ht1))
      obtain ⟨x, hx, hx0⟩ := isPreconnected_Icc.intermediate_value ht0 ht1 hcont
        ⟨h0'.le, h1'.le⟩
      exact hne x hx hx0
  have key : ∀ s : ℝ, (∀ t ∈ Set.Icc a b, l ≤ s * iteratedDeriv k f t ∧
      s * iteratedDeriv k f t ≤ β * l) → Chain k (fun t => s * f t) (Set.Icc a b) l β := by
    intro s hs
    have hch := chain_of_family k (fun r t => s * iteratedDeriv r f t) (Set.Icc a b) l β
      (by
        intro r hr t ht
        have h := (hdiff r (by omega) t ht).hasDerivAt.const_mul s
        rw [← iteratedDeriv_succ] at h
        exact h) hs
    have e : (fun t => s * f t) = (fun t => s * iteratedDeriv 0 f t) := by
      funext t; simp [iteratedDeriv_zero]
    rw [e]
    exact hch
  rcases hsign with hp | hn
  · refine ⟨1, Or.inl rfl, key 1 fun t ht => ?_⟩
    have := hlo t ht
    have := hup t ht
    rw [abs_of_pos (hp t ht)] at *
    constructor <;> linarith
  · refine ⟨-1, Or.inr rfl, key (-1) fun t ht => ?_⟩
    have := hlo t ht
    have := hup t ht
    rw [abs_of_neg (hn t ht)] at *
    constructor <;> linarith

theorem asm_real_bound (k : ℕ) (hk5 : k ≤ 5) (a' b' d' c : ℝ)
    (ha0 : 0 < a') (ha1 : a' ≤ 1) (hb0 : 0 ≤ b') (hd0 : 0 < d') (hd1 : d' ≤ 1)
    (X α F C₀ : ℝ) (hX : 2 ≤ X) (hα : 1 ≤ α) (hF : 1 ≤ F) (hC : 1 ≤ C₀)
    (h1 : F ^ (a' + c) ≤ (X ^ k) ^ a')
    (h2 : X ^ ((k : ℝ) * d' - b') ≤ F ^ (d' - c)) :
    C₀ * (2 ^ k * α ^ 2) * (2 * X * ((k.factorial : ℝ) * F / (2 ^ k * α * X ^ k)) ^ a' +
      (2 * X) ^ (1 - b') * ((k.factorial : ℝ) * F / (2 ^ k * α * X ^ k)) ^ (-d')) ≤
      C₀ * 32 * 304 * α ^ 3 * X * F ^ (-c) := by
  have hX0 : 0 < X := by linarith
  have hα0 : 0 < α := by linarith
  have hF0 : 0 < F := by linarith
  have hY : 0 < X ^ k := pow_pos hX0 k
  have hfac1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hfac2 : (k.factorial : ℝ) ≤ 120 := by
    have : k.factorial ≤ 120 := calc k.factorial ≤ Nat.factorial 5 := Nat.factorial_le hk5
      _ = 120 := rfl
    exact_mod_cast this
  have hp1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hp2 : (2 : ℝ) ^ k ≤ 32 := calc (2 : ℝ) ^ k ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hk5
    _ = 32 := by norm_num
  set Y : ℝ := X ^ k with hYdef
  set lam : ℝ := (k.factorial : ℝ) * F / (2 ^ k * α * Y) with hlam
  have hlam0 : 0 < lam := by positivity
  have hlam_le : lam ≤ 120 * (F / Y) := by
    rw [hlam, div_le_iff₀ (by positivity)]
    have : 120 * (F / Y) * (2 ^ k * α * Y) = 120 * F * (2 ^ k * α) := by field_simp
    rw [this]
    have h3 : (1 : ℝ) ≤ 2 ^ k * α := by nlinarith
    nlinarith [mul_pos hF0 hF0, mul_le_mul hfac2 h3 zero_le_one (by norm_num : (0:ℝ) ≤ 120)]
  have hlam_inv : lam⁻¹ ≤ 32 * α * Y / F := by
    rw [hlam, inv_div, div_le_div_iff₀ (by positivity) hF0]
    have h4 : 2 ^ k * α * Y * F ≤ 32 * α * Y * F := by
      have : (0 : ℝ) ≤ α * Y * F := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hfac1 (by positivity : (0 : ℝ) ≤ 32 * α * Y * F)]
  -- term 1
  have hG : F ^ (-c) = (F ^ c)⁻¹ := Real.rpow_neg hF0.le c
  have hFc : 0 < F ^ c := Real.rpow_pos_of_pos hF0 c
  have hYa : 0 < Y ^ a' := Real.rpow_pos_of_pos hY a'
  have hT1a : (F / Y) ^ a' ≤ F ^ (-c) := by
    rw [Real.div_rpow hF0.le hY.le, hG, div_le_iff₀ hYa, ← div_eq_inv_mul, le_div_iff₀ hFc,
      ← Real.rpow_add hF0]
    exact h1
  have hT1 : lam ^ a' ≤ 120 * F ^ (-c) := by
    calc lam ^ a' ≤ (120 * (F / Y)) ^ a' := Real.rpow_le_rpow hlam0.le hlam_le ha0.le
      _ = 120 ^ a' * (F / Y) ^ a' := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ 120 * F ^ (-c) := by
        have : (120 : ℝ) ^ a' ≤ 120 := by
          calc (120 : ℝ) ^ a' ≤ 120 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
            _ = 120 := Real.rpow_one _
        exact mul_le_mul this hT1a (by positivity) (by norm_num)
  -- term 2
  have hT2a : lam ^ (-d') ≤ 32 * α * X ^ ((k : ℝ) * d') / F ^ d' := by
    have e1 : lam ^ (-d') = (lam⁻¹) ^ d' := by
      rw [Real.rpow_neg hlam0.le, Real.inv_rpow hlam0.le]
    have e2 : Y ^ d' = X ^ ((k : ℝ) * d') := by
      rw [hYdef, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]
    calc lam ^ (-d') = (lam⁻¹) ^ d' := e1
      _ ≤ (32 * α * Y / F) ^ d' := Real.rpow_le_rpow (by positivity) hlam_inv hd0.le
      _ = (32 * α) ^ d' * Y ^ d' / F ^ d' := by
        rw [Real.div_rpow (by positivity) hF0.le, Real.mul_rpow (by positivity) hY.le]
      _ = 32 ^ d' * α ^ d' * X ^ ((k : ℝ) * d') / F ^ d' := by
        rw [Real.mul_rpow (by norm_num) hα0.le, e2]
      _ ≤ 32 * α * X ^ ((k : ℝ) * d') / F ^ d' := by
        have a1 : (32 : ℝ) ^ d' ≤ 32 := by
          calc (32 : ℝ) ^ d' ≤ 32 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hd1
            _ = 32 := Real.rpow_one _
        have a2 : α ^ d' ≤ α := by
          calc α ^ d' ≤ α ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hα hd1
            _ = α := Real.rpow_one _
        have hFd : 0 < F ^ d' := Real.rpow_pos_of_pos hF0 d'
        have hXk : 0 < X ^ ((k : ℝ) * d') := Real.rpow_pos_of_pos hX0 _
        apply div_le_div_of_nonneg_right _ hFd.le
        apply mul_le_mul_of_nonneg_right _ hXk.le
        exact mul_le_mul a1 a2 (by positivity) (by norm_num)
  have hT2 : (2 * X) ^ (1 - b') * lam ^ (-d') ≤ 64 * α * X * F ^ (-c) := by
    have hFd : 0 < F ^ d' := Real.rpow_pos_of_pos hF0 d'
    have b1 : (2 * X) ^ (1 - b') ≤ 2 * X ^ (1 - b') := by
      rw [Real.mul_rpow (by norm_num) hX0.le]
      have : (2 : ℝ) ^ (1 - b') ≤ 2 := by
        calc (2 : ℝ) ^ (1 - b') ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 2 := Real.rpow_one _
      exact mul_le_mul_of_nonneg_right this (Real.rpow_pos_of_pos hX0 _).le
    have b2 : X ^ (1 - b') * X ^ ((k : ℝ) * d') ≤ X * F ^ d' * F ^ (-c) := by
      have e : X ^ (1 - b') * X ^ ((k : ℝ) * d') = X * X ^ ((k : ℝ) * d' - b') := by
        calc X ^ (1 - b') * X ^ ((k : ℝ) * d') = X ^ (1 : ℝ) * X ^ ((k : ℝ) * d' - b') := by
              rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; congr 1; ring
          _ = X * X ^ ((k : ℝ) * d' - b') := by rw [Real.rpow_one]
      have e2 : F ^ (d' - c) = F ^ d' * F ^ (-c) := by
        rw [sub_eq_add_neg, Real.rpow_add hF0]
      rw [e, mul_assoc, ← e2]
      exact mul_le_mul_of_nonneg_left h2 hX0.le
    calc (2 * X) ^ (1 - b') * lam ^ (-d')
        ≤ (2 * X ^ (1 - b')) * (32 * α * X ^ ((k : ℝ) * d') / F ^ d') :=
          mul_le_mul b1 hT2a (Real.rpow_nonneg hlam0.le _) (by positivity)
      _ = 64 * α * (X ^ (1 - b') * X ^ ((k : ℝ) * d')) / F ^ d' := by ring
      _ ≤ 64 * α * (X * F ^ d' * F ^ (-c)) / F ^ d' := by gcongr
      _ = 64 * α * X * F ^ (-c) := by field_simp
  have hG0 : 0 < F ^ (-c) := Real.rpow_pos_of_pos hF0 _
  have hsum : 2 * X * lam ^ a' + (2 * X) ^ (1 - b') * lam ^ (-d') ≤ 304 * α * X * F ^ (-c) := by
    have := mul_le_mul_of_nonneg_left hT1 (by positivity : (0 : ℝ) ≤ 2 * X)
    nlinarith [mul_nonneg (sub_nonneg.2 hα) (mul_pos hX0 hG0).le]
  calc C₀ * (2 ^ k * α ^ 2) * (2 * X * lam ^ a' + (2 * X) ^ (1 - b') * lam ^ (-d'))
      ≤ C₀ * (32 * α ^ 2) * (304 * α * X * F ^ (-c)) := by
        apply mul_le_mul _ hsum (by positivity) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact mul_le_mul_of_nonneg_right hp2 (by positivity)
    _ = C₀ * 32 * 304 * α ^ 3 * X * F ^ (-c) := by ring

theorem asm_generic (k : ℕ) (hk5 : k ≤ 5) (a' b' d' c : ℝ)
    (ha0 : 0 < a') (ha1 : a' ≤ 1) (hb0 : 0 ≤ b') (hd0 : 0 < d') (hd1 : d' ≤ 1)
    (hV : VdC k a' b' d') :
    ∃ K > (0 : ℝ), ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
    2 ≤ X → 1 ≤ α → 1 ≤ F → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
    (∀ t ∈ Set.Icc a b, α⁻¹ * F ≤ t ^ k * |iteratedDeriv k f t| / k.factorial ∧
        t ^ k * |iteratedDeriv k f t| / k.factorial ≤ α * F) →
    F ^ (a' + c) ≤ (X ^ k) ^ a' → X ^ ((k : ℝ) * d' - b') ≤ F ^ (d' - c) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ K * α ^ 3 * X * F ^ (-c) := by
  obtain ⟨C₀, hC, hbound⟩ := hV
  refine ⟨C₀ * 32 * 304, by positivity, ?_⟩
  intro X α F a b f hX hα hF haX hab hbX hf hd h1 h2
  have hX0 : 0 < X := by linarith
  have hα0 : 0 < α := by linarith
  have hF0 : 0 < F := by linarith
  have hfac0 : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have hp1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hXk : 0 < X ^ k := pow_pos hX0 k
  have hfac1 : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  set lam : ℝ := (k.factorial : ℝ) * F / (2 ^ k * α * X ^ k) with hlam
  set β : ℝ := 2 ^ k * α ^ 2 with hβ
  have hlam0 : 0 < lam := by positivity
  have hβ1 : 1 ≤ β := by
    rw [hβ]; nlinarith
  have hlo : ∀ t ∈ Set.Icc a b, lam ≤ |iteratedDeriv k f t| := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htk : 0 < t ^ k := pow_pos ht0 k
    have htk2 : t ^ k ≤ 2 ^ k * X ^ k := by
      rw [← mul_pow]; exact pow_le_pow_left₀ ht0.le (by linarith [ht.2]) k
    have h := (le_div_iff₀ hfac0).1 (hd t ht).1
    have e : lam * (2 ^ k * X ^ k) = α⁻¹ * F * k.factorial := by
      rw [hlam]; field_simp
    have : lam * t ^ k ≤ |iteratedDeriv k f t| * t ^ k := by
      calc lam * t ^ k ≤ lam * (2 ^ k * X ^ k) := mul_le_mul_of_nonneg_left htk2 hlam0.le
        _ = α⁻¹ * F * k.factorial := e
        _ ≤ t ^ k * |iteratedDeriv k f t| := h
        _ = _ := mul_comm _ _
    exact le_of_mul_le_mul_right this htk
  have hup : ∀ t ∈ Set.Icc a b, |iteratedDeriv k f t| ≤ β * lam := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have htk2 : X ^ k ≤ t ^ k := pow_le_pow_left₀ hX0.le (by linarith [ht.1]) k
    have h := (div_le_iff₀ hfac0).1 (hd t ht).2
    have e : X ^ k * (β * lam) = α * F * k.factorial := by
      rw [hlam, hβ]; field_simp
    have : X ^ k * |iteratedDeriv k f t| ≤ X ^ k * (β * lam) := by
      calc X ^ k * |iteratedDeriv k f t| ≤ t ^ k * |iteratedDeriv k f t| :=
            mul_le_mul_of_nonneg_right htk2 (abs_nonneg _)
        _ ≤ α * F * k.factorial := h
        _ = _ := e.symm
    exact le_of_mul_le_mul_left this hXk
  obtain ⟨s, hs, hch⟩ := asm_sign_chain k hk5 f a b lam β hlam0 hf hlo hup
  have hcard : (((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℕ) : ℝ) ≤ 2 * X := by
    rw [Int.card_Icc]
    have hz : ((⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ)) ≤ 2 * X := by
      have := Int.floor_le b
      have := Int.le_ceil a
      linarith
    rcases le_total 0 (⌊b⌋ + 1 - ⌈a⌉) with h | h
    · have : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h]
      have h' : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ : ℝ) + 1 - (⌈a⌉ : ℝ)) := by
        rw [← Int.cast_natCast]; push_cast at this ⊢; linarith
      rw [h']; exact hz
    · rw [Int.toNat_of_nonpos h]; simp; linarith
  have hmain := hbound (2 * X) lam β ⌈a⌉ ⌊b⌋ (fun t => s * f t) (by linarith) hlam0 hβ1 hcard
    (hch.mono (by
      intro t ht
      exact ⟨le_trans (Int.le_ceil a) ht.1, le_trans ht.2 (Int.floor_le b)⟩))
  have hreal := asm_real_bound k hk5 a' b' d' c ha0 ha1 hb0 hd0 hd1 X α F C₀ hX hα hF hC h1 h2
  have hnorm : ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ =
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (s * f n)‖ := by
    rcases hs with rfl | rfl
    · simp
    · simp only [neg_mul, one_mul, eC_neg, ← map_sum]
      rw [Complex.norm_conj]
  rw [hnorm]
  exact hmain.trans hreal

theorem asm_conds (X F lo hi a' d' b' c : ℝ) (k : ℕ) (hX : 1 ≤ X) (hF0 : 0 ≤ F)
    (hlo : X ^ lo ≤ F) (hhi : F ≤ X ^ hi) (hp : 0 ≤ a' + c) (hq : 0 ≤ d' - c)
    (e1 : hi * (a' + c) ≤ k * a') (e2 : (k : ℝ) * d' - b' ≤ lo * (d' - c)) :
    F ^ (a' + c) ≤ (X ^ k) ^ a' ∧ X ^ ((k : ℝ) * d' - b') ≤ F ^ (d' - c) := by
  have hX0 : 0 ≤ X := by linarith
  constructor
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hX0]
    calc F ^ (a' + c) ≤ (X ^ hi) ^ (a' + c) := Real.rpow_le_rpow hF0 hhi hp
      _ = X ^ (hi * (a' + c)) := (Real.rpow_mul hX0 _ _).symm
      _ ≤ X ^ ((k : ℝ) * a') := Real.rpow_le_rpow_of_exponent_le hX e1
  · calc X ^ ((k : ℝ) * d' - b') ≤ X ^ (lo * (d' - c)) :=
          Real.rpow_le_rpow_of_exponent_le hX e2
      _ = (X ^ lo) ^ (d' - c) := Real.rpow_mul hX0 _ _
      _ ≤ F ^ (d' - c) := Real.rpow_le_rpow (Real.rpow_nonneg hX0 _) hlo hq

theorem asm_finish (K C α X F c : ℝ) (hK : K ≤ C) (hC : 3 ≤ C) (hα : 1 ≤ α) (hX : 0 ≤ X)
    (hF : 0 ≤ F) : K * α ^ 3 * X * F ^ (-c) ≤ C * α ^ C * X * F ^ (-c) := by
  have h1 : α ^ 3 ≤ α ^ C := by
    have : α ^ (3 : ℝ) ≤ α ^ C := Real.rpow_le_rpow_of_exponent_le hα hC
    rwa [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h0 : 0 ≤ α ^ 3 := by positivity
  have hG : 0 ≤ X * F ^ (-c) := mul_nonneg hX (Real.rpow_nonneg hF _)
  have h2 : K * α ^ 3 ≤ C * α ^ C := mul_le_mul hK h1 h0 (by linarith)
  calc K * α ^ 3 * X * F ^ (-c) = (K * α ^ 3) * (X * F ^ (-c)) := by ring
    _ ≤ (C * α ^ C) * (X * F ^ (-c)) := mul_le_mul_of_nonneg_right h2 hG
    _ = C * α ^ C * X * F ^ (-c) := by ring

theorem norm_sum_eC_le_of_vdc (h2 : VdC 2 (1 / 2) 1 (1 / 2)) (h3 : VdC 3 (1 / 6) (1 / 2) (1 / 4))
    (h4 : VdC 4 (1 / 14) (1 / 4) (1 / 8)) (h5 : VdC 5 (1 / 30) (1 / 8) (1 / 16)) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
    2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C * α ^ C * X * F ^ (-c) := by
  obtain ⟨K2, hK2, H2⟩ := asm_generic 2 (by norm_num) (1 / 2) 1 (1 / 2) (1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h2
  obtain ⟨K3, hK3, H3⟩ := asm_generic 3 (by norm_num) (1 / 6) (1 / 2) (1 / 4) (1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h3
  obtain ⟨K4, hK4, H4⟩ := asm_generic 4 (by norm_num) (1 / 14) (1 / 4) (1 / 8) (1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h4
  obtain ⟨K5, hK5, H5⟩ := asm_generic 5 (by norm_num) (1 / 30) (1 / 8) (1 / 16) (1 / 120)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h5
  refine ⟨1 / 120, by norm_num, K2 + K3 + K4 + K5 + 3, by positivity, ?_⟩
  intro X α F a b f hX hα hF hFX haX hab hbX hf hd
  have hX1 : 1 ≤ X := by linarith
  have hF0 : 0 ≤ F := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hF4 : F ≤ X ^ (4 : ℝ) := by
    rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hd' : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∀ t ∈ Set.Icc a b,
      α⁻¹ * F ≤ t ^ k * |iteratedDeriv k f t| / k.factorial ∧
        t ^ k * |iteratedDeriv k f t| / k.factorial ≤ α * F := fun k h1 h5 t ht =>
    hd k (Finset.mem_Icc.2 ⟨h1, h5⟩) t ht
  by_cases c1 : F ≤ X ^ (3 / 2 : ℝ)
  · obtain ⟨g1, g2⟩ := asm_conds X F 0 (3 / 2) (1 / 2) (1 / 2) 1 (1 / 120) 2 hX1 hF0
      (by simpa using hF) c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (H2 X α F a b f hX hα hF haX hab hbX hf (hd' 2 (by norm_num) (by norm_num))
      g1 g2) ?_
    exact asm_finish _ _ _ _ _ _ (by linarith) (by linarith) hα hX0 hF0
  by_cases c2 : F ≤ X ^ (5 / 2 : ℝ)
  · obtain ⟨g1, g2⟩ := asm_conds X F (3 / 2) (5 / 2) (1 / 6) (1 / 4) (1 / 2) (1 / 120) 3 hX1 hF0
      (le_of_not_ge c1) c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (H3 X α F a b f hX hα hF haX hab hbX hf (hd' 3 (by norm_num) (by norm_num))
      g1 g2) ?_
    exact asm_finish _ _ _ _ _ _ (by linarith) (by linarith) hα hX0 hF0
  by_cases c3 : F ≤ X ^ (7 / 2 : ℝ)
  · obtain ⟨g1, g2⟩ := asm_conds X F (5 / 2) (7 / 2) (1 / 14) (1 / 8) (1 / 4) (1 / 120) 4 hX1 hF0
      (le_of_not_ge c2) c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (H4 X α F a b f hX hα hF haX hab hbX hf (hd' 4 (by norm_num) (by norm_num))
      g1 g2) ?_
    exact asm_finish _ _ _ _ _ _ (by linarith) (by linarith) hα hX0 hF0
  · obtain ⟨g1, g2⟩ := asm_conds X F (7 / 2) 4 (1 / 30) (1 / 16) (1 / 8) (1 / 120) 5 hX1 hF0
      (le_of_not_ge c3) hF4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine le_trans (H5 X α F a b f hX hα hF haX hab hbX hf (hd' 5 (by norm_num) (by norm_num))
      g1 g2) ?_
    exact asm_finish _ _ _ _ _ _ (by linarith) (by linarith) hα hX0 hF0

/-- Exponential sums with phase `f` whose derivatives satisfy `t^r |f^{(r)}(t)| / r! ≍ F` for
`1 ≤ r ≤ 5`, `t ∈ [a, b] ⊆ [X, 2X]`, and `F ≤ X^4`, save a power of `F`. -/
theorem norm_sum_eC_le : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
    2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C * α ^ C * X * F ^ (-c) :=
  norm_sum_eC_le_of_vdc vdc_two vdc_three vdc_four vdc_five

end Singmaster
end


/- ---- Singmaster.MRSTT.Statements (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Interface statements for the MRSTT formalization

Statements that are proved in one module and used in another, fixed here so that both sides can
be developed independently. Each is a `Prop`; the theorem proving it lives in the module named
in its docstring.

* `PrimeEquidistribution`: MRSTT (3.7), the averaged form of Proposition 1.12(i) used in
  Section 3. Its proof (from Vaughan's identity, the PNT and the exponential sums of Section 4)
  belongs to `Singmaster.MRSTT.PrimeSums`; its use, to `Singmaster.MRSTT.Distance`.
* `DistanceBound`: MRSTT Proposition 1.9 in the form proved in Section 3. Proved in
  `Singmaster.MRSTT.Distance` from `PrimeEquidistribution`; used in the deduction of
  Theorem 1.3 (`Singmaster.MRSTT.Interior`).
* `VinogradovEstimate`: Vinogradov's exponential sum estimate, MRSTT Lemma 4.1. Proved in
  `Singmaster.MRSTT.Vinogradov`; used to prove Proposition 4.2 in
  `Singmaster.MRSTT.ExpSumIntegers`.
* `ExpSumIntegersEstimate`: the conclusion of MRSTT Proposition 4.2. Proved in
  `Singmaster.MRSTT.ExpSumIntegers` (from `VinogradovEstimate`); used to prove
  `PrimeEquidistribution` in `Singmaster.MRSTT.PrimeSums`.
-/

namespace Singmaster

open scoped Real

/-- **MRSTT Lemma 4.1** (Vinogradov's exponential sum estimate, Iwaniec–Kowalski Theorem 8.25),
with existential constants, for analytic phases (`⊤ : WithTop ℕ∞` is `ω`), which is all that the
application in Proposition 4.2 needs. -/
def VinogradovEstimate : Prop :=
  ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
    X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ⊤ f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
        α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2)

/-- The primes in `[P, P + P / log^{100} P]`, the sampling set of MRSTT Section 3. -/
noncomputable def primeWindow (P : ℝ) : Finset ℕ :=
  (Finset.Icc ⌈P⌉₊ ⌊P + P / Real.log P ^ (100 : ℝ)⌋₊).filter Nat.Prime

/-- **MRSTT (3.7)**: for `ε > 0` and `P` large, `j ≥ 1` and `|N|, |M| ≤ exp(log^{3/2-ε} P)`, the
average of `e(N/p + M/p^j)` over the primes `p ∈ I = [P, P + P/log^{100} P]` equals the average
of `e(N/t + M/t^j)` over `t ∈ I` up to `log^{-99} P`. -/
def PrimeEquidistribution : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ P₀ : ℝ, ∀ (P N M : ℝ) (j : ℕ), P₀ ≤ P → 1 ≤ j →
    |N| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) → |M| ≤ Real.exp (Real.log P ^ (3 / 2 - ε)) →
    ‖((primeWindow P).card : ℂ)⁻¹ * ∑ p ∈ primeWindow P, eC (N / p + M / (p : ℝ) ^ j) -
        ((P / Real.log P ^ (100 : ℝ) : ℝ) : ℂ)⁻¹ *
          ∫ t in P..(P + P / Real.log P ^ (100 : ℝ)), eC (N / t + M / t ^ j)‖ ≤
      1 / Real.log P ^ (99 : ℝ)

/-- **MRSTT Proposition 1.9** (distance estimate), as proved in Section 3: two left-half solutions
`(n, m)`, `(n', m')` of `C(n, m) = C(n', m')` with `m' < m` satisfy
`m - m' < exp(log^{2/3+ε} n')`, and also `n' - n < exp(log^{2/3+ε} n')` once
`m' ≥ exp(log^{2/3+ε} n')`, provided `n'` is large. -/
def DistanceBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N₀ : ℝ, ∀ n m n' m' : ℕ,
    1 ≤ m' → m' < m → 2 * m ≤ n → 2 * m' ≤ n' → n.choose m = n'.choose m' →
    N₀ ≤ n' →
    (m : ℝ) - m' < Real.exp (Real.log n' ^ (2 / 3 + ε)) ∧
      (Real.exp (Real.log n' ^ (2 / 3 + ε)) ≤ m' →
        (n' : ℝ) - n < Real.exp (Real.log n' ^ (2 / 3 + ε)))

/-- **MRSTT Proposition 4.2** (exponential sums over integers), the conclusion of
`norm_sum_eC_inv_pow_le`. -/
def ExpSumIntegersEstimate : Prop :=
  ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ (X N M a b : ℝ) (j : ℕ), 2 ≤ X → 2 ≤ j →
      (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      X ≤ a → a ≤ b → b ≤ X + X / Real.log X ^ (100 : ℝ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log X ^ (B * A) +
          X / Real.log X ^ A)

end Singmaster
end


/- ---- Singmaster.MRSTT.ExpSumIntegers (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Exponential sums over integers (MRSTT, Proposition 4.2)

Matomäki–Radziwiłł–Shao–Tao–Teräväinen, *Singmaster's conjecture in the interior of Pascal's
triangle*, Proposition 4.2: for `j ≪ log^{1/2} X`, `N, M ≪ exp (log^{3/2-ε} X)` and an interval
`I ⊆ [X, X + X log^{-100} X]`,
`∑_{n ∈ I} e (N / n + M / n ^ j) ≪ X (1 + F) ^ (-c) log^{O(A)} X + X log^{-A} X`,
where `F = |N| / X + |M| / X ^ j` (`norm_sum_eC_inv_pow_le`).

The proof follows the paper. The phase `f t = N / t + M / t ^ j` has
`t ^ r |f⁽ʳ⁾ t| / r! = |N / t + C(r + j - 1, r) M / t ^ j|` (`phase_deriv`). For `r ≤ R` these
quantities are `≍ F` up to `α ^ r³` outside `R` intervals of length `O(X / α)` (`phase_upper`,
`phase_bad_diam`), with `α = log^{8A} X`. The integers near these intervals are removed
(`norm_sum_Icc_le_of_bad`), and on the at most `R + 1` remaining blocks one applies either
the van der Corput bound (`F ≤ X ^ 4`, `norm_sum_eC_le`) or Vinogradov's estimate
(`F ≥ X ^ 4`, hypothesis `VinogradovEstimate`).
-/

namespace Singmaster

open scoped Real
open Filter Finset

/-! ### Removing a few blocks of integers -/

/-- If the integers bad for `i ∈ s` come in blocks `B i` of length at most `D`, and every run of
integers avoiding all the blocks has sum at most `β`, then the sum over `[p, q]` is at most
`|s| (D + 1) + (|s| + 1) β`. -/
theorem norm_sum_Icc_le_of_bad {ι : Type*} (h : ℤ → ℂ) (hh : ∀ n, ‖h n‖ ≤ 1)
    (B : ι → ℤ → Prop) (D : ℕ) (β : ℝ) (hβ : 0 ≤ β)
    (hD : ∀ i x y, B i x → B i y → y ≤ x + D) :
    ∀ (n : ℕ) (s : Finset ι) (p q : ℤ), s.card = n →
      (∀ p' q', p ≤ p' → q' ≤ q → (∀ m ∈ Icc p' q', ∀ i ∈ s, ¬ B i m) →
        ‖∑ m ∈ Icc p' q', h m‖ ≤ β) →
      ‖∑ m ∈ Icc p q, h m‖ ≤ n * (D + 1) + (n + 1) * β := by
  classical
  intro n
  induction n with
  | zero =>
    intro s p q hs hgood
    have hs0 : s = ∅ := Finset.card_eq_zero.1 hs
    subst hs0
    simpa using hgood p q le_rfl le_rfl (by simp)
  | succ n ih =>
    intro s p q hs hgood
    by_cases hbad : ∃ m ∈ Icc p q, ∃ i ∈ s, B i m
    · set T := (Icc p q).filter (fun m => ∃ i ∈ s, B i m) with hT
      have hTne : T.Nonempty := by
        obtain ⟨m, hm, hmi⟩ := hbad
        exact ⟨m, Finset.mem_filter.2 ⟨hm, hmi⟩⟩
      set n0 := T.min' hTne with hn0
      have hn0T : n0 ∈ T := Finset.min'_mem T hTne
      obtain ⟨hn0I, i0, hi0s, hBi0⟩ := Finset.mem_filter.1 hn0T
      have hn0I' := Finset.mem_Icc.1 hn0I
      have hmin : ∀ m ∈ Icc p q, m < n0 → ∀ i ∈ s, ¬ B i m := by
        intro m hm hlt i hi hB
        have : m ∈ T := Finset.mem_filter.2 ⟨hm, i, hi, hB⟩
        exact absurd (Finset.min'_le T m this) (not_le.2 hlt)
      -- split the sum into three pieces
      have hsplit : ∑ m ∈ Icc p q, h m =
          ∑ m ∈ Icc p (n0 - 1), h m +
            ∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m +
              ∑ m ∈ Icc (n0 + D + 1) q, h m := by
        have e1 : (Icc p q).filter (fun m => m < n0) = Icc p (n0 - 1) := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
        have e2 : (Icc p q).filter (fun m => ¬ m < n0) =
            (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D) ∪ Icc (n0 + D + 1) q := by
          ext m; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union]; omega
        have e3 : Disjoint ((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D))
            (Icc (n0 + D + 1) q) := by
          rw [Finset.disjoint_left]
          intro m hm hm'
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm hm'
          omega
        rw [← Finset.sum_filter_add_sum_filter_not (Icc p q) (fun m => m < n0), e1, e2,
          Finset.sum_union e3]
        ring
      have hA : ‖∑ m ∈ Icc p (n0 - 1), h m‖ ≤ β :=
        hgood p (n0 - 1) le_rfl (by omega) (fun m hm i hi => hmin m
          (Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 hm).1, by have := (Finset.mem_Icc.1 hm).2; omega⟩)
          (by have := (Finset.mem_Icc.1 hm).2; omega) i hi)
      have hBm : ‖∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m‖ ≤ D + 1 := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ 1 (fun m _ => hh m)).trans ?_
        have hsub : (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D) ⊆ Icc n0 (n0 + D) := by
          intro m hm
          simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
          exact hm.2
        have := Finset.card_le_card hsub
        rw [Int.card_Icc] at this
        have h2 : ((n0 + D + 1 - n0).toNat : ℝ) = D + 1 := by
          have : (n0 + D + 1 - n0).toNat = D + 1 := by omega
          rw [this]; push_cast; ring
        calc ((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D)).card • (1 : ℝ)
            = (((Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D)).card : ℝ) := by simp
          _ ≤ ((n0 + D + 1 - n0).toNat : ℝ) := by exact_mod_cast this
          _ = D + 1 := h2
      have hC : ‖∑ m ∈ Icc (n0 + D + 1) q, h m‖ ≤ n * (D + 1) + (n + 1) * β := by
        refine ih (s.erase i0) (n0 + D + 1) q (by rw [Finset.card_erase_of_mem hi0s, hs]; rfl) ?_
        intro p' q' hp' hq' hfree
        refine hgood p' q' (by omega) hq' ?_
        intro m hm i hi
        by_cases hii : i = i0
        · subst hii
          intro hB
          have := hD i n0 m hBi0 hB
          have := (Finset.mem_Icc.1 hm).1
          omega
        · exact hfree m hm i (Finset.mem_erase.2 ⟨hii, hi⟩)
      rw [hsplit]
      calc _ ≤ ‖∑ m ∈ Icc p (n0 - 1), h m‖ +
              ‖∑ m ∈ (Icc p q).filter (fun m => n0 ≤ m ∧ m ≤ n0 + D), h m‖ +
                ‖∑ m ∈ Icc (n0 + D + 1) q, h m‖ := norm_add₃_le
        _ ≤ β + (D + 1) + (n * (D + 1) + (n + 1) * β) := by gcongr
        _ = _ := by push_cast; ring
    · push Not at hbad
      have := hgood p q le_rfl le_rfl (fun m hm i hi => hbad m hm i hi)
      refine this.trans ?_
      have : (0 : ℝ) ≤ (n + 1 : ℕ) * (D + 1) := by positivity
      push_cast at this ⊢
      nlinarith

/-! ### The phase and its derivatives -/

/-- The phase `t ↦ N / t + M / t ^ j`. -/
noncomputable def phase (N M : ℝ) (j : ℕ) (t : ℝ) : ℝ := N / t + M / t ^ j

theorem phase_eq_zpow (N M : ℝ) (j : ℕ) :
    phase N M j = fun t : ℝ => N * t ^ (-(1 : ℕ) : ℤ) + M * t ^ (-(j : ℤ)) := by
  funext t
  simp [phase, zpow_neg, div_eq_mul_inv]

theorem iteratedDeriv_zpow_neg (k : ℕ) (hk : 1 ≤ k) (r : ℕ) (t : ℝ) :
    iteratedDeriv r (fun x : ℝ => x ^ (-(k : ℤ))) t =
      (-1) ^ r * (r.factorial * ((k - 1 + r).choose r : ℝ)) * t ^ (-(k : ℤ) - r) := by
  rw [iteratedDeriv_eq_iterate, iter_deriv_zpow]
  have hprod : ∏ i ∈ Finset.range r, (((-(k : ℤ) : ℤ) : ℝ) - i) =
      (-1) ^ r * ((k.ascFactorial r : ℕ) : ℝ) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    have h1 : ∏ i ∈ Finset.range r, (-(k : ℝ) - i) =
        ∏ i ∈ Finset.range r, ((-1) * ((k : ℝ) + i)) :=
      Finset.prod_congr rfl (fun i _ => by ring)
    rw [h1, Finset.prod_mul_distrib]
    simp
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [hprod, Nat.ascFactorial_eq_factorial_mul_choose]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

theorem analyticAt_zpow_neg (k : ℕ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (fun x : ℝ => x ^ (-(k : ℤ))) t :=
  analyticAt_id.zpow ht.ne'

theorem phase_analyticAt (N M : ℝ) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (phase N M j) t := by
  rw [phase_eq_zpow]
  exact (analyticAt_const.mul (analyticAt_zpow_neg 1 ht)).add
    (analyticAt_const.mul (analyticAt_zpow_neg j ht))

theorem phase_contDiffOn (N M : ℝ) (j : ℕ) {u v : ℝ} (hu : 0 < u) :
    ContDiffOn ℝ ⊤ (phase N M j) (Set.Ioo u v) := by
  have : AnalyticOnNhd ℝ (phase N M j) (Set.Ioo u v) := fun t ht =>
    phase_analyticAt N M j (hu.trans ht.1)
  exact this.contDiffOn isOpen_Ioo.uniqueDiffOn

theorem phase_deriv (N M : ℝ) {j : ℕ} (hj : 1 ≤ j) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial =
      |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j| := by
  have hcd1 : ContDiffAt ℝ r (fun x : ℝ => N * x ^ (-(1 : ℕ) : ℤ)) t :=
    (analyticAt_const.mul (analyticAt_zpow_neg 1 ht)).contDiffAt
  have hcd2 : ContDiffAt ℝ r (fun x : ℝ => M * x ^ (-(j : ℤ))) t :=
    (analyticAt_const.mul (analyticAt_zpow_neg j ht)).contDiffAt
  rw [phase_eq_zpow, iteratedDeriv_fun_add hcd1 hcd2, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_zpow_neg 1 le_rfl,
    iteratedDeriv_zpow_neg j hj]
  have hr : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have e1 : t ^ (-((1 : ℕ) : ℤ) - r) = ((t ^ r)⁻¹) * t⁻¹ := by
    rw [show -((1 : ℕ) : ℤ) - r = -((r + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_succ]
    field_simp
  have e2 : t ^ (-(j : ℤ) - r) = ((t ^ r)⁻¹) * (t ^ j)⁻¹ := by
    rw [show -(j : ℤ) - r = -((r + j : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, pow_add]
    field_simp
  have hc : (j - 1 + r) = r + j - 1 := by omega
  rw [e1, e2, hc]
  have hinner : N * ((-1) ^ r * (r.factorial * (((1 - 1 + r).choose r : ℕ) : ℝ)) *
        ((t ^ r)⁻¹ * t⁻¹)) +
      M * ((-1) ^ r * (r.factorial * (((r + j - 1).choose r : ℕ) : ℝ)) *
        ((t ^ r)⁻¹ * (t ^ j)⁻¹)) =
      ((-1) ^ r * r.factorial * (t ^ r)⁻¹) *
        (N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j) := by
    simp only [Nat.sub_self, Nat.zero_add, Nat.choose_self, Nat.cast_one]
    field_simp
  rw [hinner, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos hr, abs_inv, abs_pow, abs_of_pos ht]
  have htr : (0 : ℝ) < t ^ r := pow_pos ht r
  field_simp

/-! ### Pointwise bounds for `t ^ r |f⁽ʳ⁾ t| / r!` -/

theorem pow_succ_sub_pow_succ_ge (p : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (p + 1) * x ^ p * (y - x) ≤ y ^ (p + 1) - x ^ (p + 1) := by
  have hs : -2 ≤ (y - x) / x := by
    have : 0 ≤ (y - x) / x := div_nonneg (by linarith) hx.le
    linarith
  have h := one_add_mul_le_pow hs (p + 1)
  have hy : y = x * (1 + (y - x) / x) := by field_simp; ring
  have h2 : y ^ (p + 1) = x ^ (p + 1) * (1 + (y - x) / x) ^ (p + 1) := by
    conv_lhs => rw [hy]
    rw [mul_pow]
  have hx1 : 0 < x ^ (p + 1) := pow_pos hx _
  have h3 : x ^ (p + 1) * (1 + ((p + 1 : ℕ) : ℝ) * ((y - x) / x)) ≤ y ^ (p + 1) := by
    rw [h2]; exact mul_le_mul_of_nonneg_left h hx1.le
  have h4 : x ^ (p + 1) * (1 + ((p + 1 : ℕ) : ℝ) * ((y - x) / x)) =
      x ^ (p + 1) + (p + 1) * x ^ p * (y - x) := by
    push_cast; field_simp; ring
  linarith

theorem inv_pow_sub_inv_pow_ge (p : ℕ) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    (y - x) / y ^ (p + 2) ≤ 1 / x ^ (p + 1) - 1 / y ^ (p + 1) := by
  have hy : 0 < y := hx.trans_le hxy
  have h1 := pow_succ_sub_pow_succ_ge p hx hxy
  have hxp : 0 < x ^ p := pow_pos hx p
  have hyp : 0 < y ^ (p + 1) := pow_pos hy _
  have e : 1 / x ^ (p + 1) - 1 / y ^ (p + 1) =
      (y ^ (p + 1) - x ^ (p + 1)) / (x ^ (p + 1) * y ^ (p + 1)) := by
    field_simp
  rw [e, div_le_div_iff₀ (pow_pos hy _) (by positivity)]
  have hyx : 0 ≤ y - x := by linarith
  have h2 : x ^ p * (y - x) ≤ (p + 1) * x ^ p * (y - x) := by
    have : (1 : ℝ) ≤ p + 1 := by linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    nlinarith [mul_nonneg hxp.le hyx]
  calc (y - x) * (x ^ (p + 1) * y ^ (p + 1)) = (x ^ p * (y - x)) * (x * y ^ (p + 1)) := by ring
    _ ≤ (x ^ p * (y - x)) * (y * y ^ (p + 1)) := by
        gcongr
    _ = (x ^ p * (y - x)) * y ^ (p + 2) := by ring
    _ ≤ ((p + 1) * x ^ p * (y - x)) * y ^ (p + 2) := by gcongr
    _ ≤ (y ^ (p + 1) - x ^ (p + 1)) * y ^ (p + 2) := by gcongr

/-- Upper bound: `|N / t + c M / t ^ j| ≤ c F`. -/
theorem phase_upper {N M c X t : ℝ} {j : ℕ} (hc : 1 ≤ c) (hX : 0 < X) (hXt : X ≤ t) :
    |N / t + c * M / t ^ j| ≤ c * (|N| / X + |M| / X ^ j) := by
  have ht : 0 < t := hX.trans_le hXt
  have h1 : |N / t| ≤ |N| / X := by
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hX hXt
  have hpow : X ^ j ≤ t ^ j := pow_le_pow_left₀ hX.le hXt j
  have h2 : |c * M / t ^ j| ≤ c * (|M| / X ^ j) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ c), abs_of_pos (pow_pos ht j),
      mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hX j)
      hpow) (by linarith)
  have h3 : |N| / X ≤ c * (|N| / X) :=
    le_mul_of_one_le_left (div_nonneg (abs_nonneg _) hX.le) hc
  calc |N / t + c * M / t ^ j| ≤ |N / t| + |c * M / t ^ j| := abs_add_le _ _
    _ ≤ c * (|N| / X) + c * (|M| / X ^ j) := by linarith
    _ = _ := by ring

/-- Lower bound when the `M`-term is at most a quarter of the `N`-term. -/
theorem phase_lower_caseA {N m X t F : ℝ} {j : ℕ} (hX : 0 < X) (hXt : X ≤ t) (ht2 : t ≤ 2 * X)
    (hA : 4 * (|m| / X ^ j) ≤ |N| / X) (hF : F ≤ |N| / X + |m| / X ^ j) :
    F / 5 ≤ |N / t + m / t ^ j| := by
  have ht : 0 < t := hX.trans_le hXt
  have hpow : X ^ j ≤ t ^ j := pow_le_pow_left₀ hX.le hXt j
  have h1 : |N| / (2 * X) ≤ |N / t| := by
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_left (abs_nonneg _) ht ht2
  have h2 : |m / t ^ j| ≤ |m| / X ^ j := by
    rw [abs_div, abs_of_pos (pow_pos ht j)]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (pow_pos hX j) hpow
  have h3 : |N / t| - |m / t ^ j| ≤ |N / t + m / t ^ j| := by
    have := abs_sub_abs_le_abs_sub (N / t) (-(m / t ^ j))
    rw [abs_neg, sub_neg_eq_add] at this
    exact this
  have e : |N| / (2 * X) = (|N| / X) / 2 := by field_simp
  linarith

/-- Two points where `|N / t + m / t ^ j|` is small (compared with `F / α`) are close. -/
theorem phase_diam_caseB {N m X F γ α : ℝ} {j : ℕ} (hj : 2 ≤ j) (hX : 0 < X) (hα : 0 < α)
    (hγ : γ ≤ F / α) (hB : |N| / X < 4 * (|m| / X ^ j)) (hF : F ≤ |N| / X + |m| / X ^ j)
    {t₁ t₂ : ℝ} (h1 : X ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 2 * X) (htj : t₂ ^ j ≤ 2 * X ^ j)
    (hu₁ : |N / t₁ + m / t₁ ^ j| < γ) (hu₂ : |N / t₂ + m / t₂ ^ j| < γ) :
    t₂ - t₁ ≤ 40 * X / α := by
  obtain ⟨p, rfl⟩ : ∃ p, j = p + 2 := ⟨j - 2, by omega⟩
  have ht₁ : 0 < t₁ := hX.trans_le h1
  have ht₂ : 0 < t₂ := ht₁.trans_le h12
  have hγ0 : 0 < γ := lt_of_le_of_lt (abs_nonneg _) hu₁
  have hFα : 0 < F / α := lt_of_lt_of_le hγ0 hγ
  have hF0 : 0 < F := by
    by_contra h
    exact absurd hFα (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hα.le))
  have hP : F < 5 * (|m| / X ^ (p + 2)) := by linarith
  have hXq : 0 < X ^ (p + 2) := pow_pos hX _
  have key : ∀ t : ℝ, 0 < t → N + m / t ^ (p + 1) = t * (N / t + m / t ^ (p + 2)) := by
    intro t ht
    field_simp
    ring
  have hb₁ : |N + m / t₁ ^ (p + 1)| < 2 * X * γ := by
    rw [key t₁ ht₁, abs_mul, abs_of_pos ht₁]
    calc t₁ * |N / t₁ + m / t₁ ^ (p + 2)| < t₁ * γ := mul_lt_mul_of_pos_left hu₁ ht₁
      _ ≤ 2 * X * γ := mul_le_mul_of_nonneg_right (by linarith) hγ0.le
  have hb₂ : |N + m / t₂ ^ (p + 1)| < 2 * X * γ := by
    rw [key t₂ ht₂, abs_mul, abs_of_pos ht₂]
    calc t₂ * |N / t₂ + m / t₂ ^ (p + 2)| < t₂ * γ := mul_lt_mul_of_pos_left hu₂ ht₂
      _ ≤ 2 * X * γ := mul_le_mul_of_nonneg_right h2 hγ0.le
  have hinv := inv_pow_sub_inv_pow_ge p (hX.trans_le h1) h12
  have hd0 : 0 ≤ t₂ - t₁ := by linarith
  have hnn : 0 ≤ 1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1) :=
    le_trans (div_nonneg hd0 (pow_pos ht₂ _).le) hinv
  have hdiff : |m| * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1)) < 4 * X * γ := by
    have e : m * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1)) =
        (N + m / t₁ ^ (p + 1)) - (N + m / t₂ ^ (p + 1)) := by ring
    have : |m * (1 / t₁ ^ (p + 1) - 1 / t₂ ^ (p + 1))| < 4 * X * γ := by
      rw [e]
      calc _ ≤ |N + m / t₁ ^ (p + 1)| + |N + m / t₂ ^ (p + 1)| := abs_sub _ _
        _ < 2 * X * γ + 2 * X * γ := add_lt_add hb₁ hb₂
        _ = 4 * X * γ := by ring
    rwa [abs_mul, abs_of_nonneg hnn] at this
  have hlow : (t₂ - t₁) / (2 * X ^ (p + 2)) ≤ (t₂ - t₁) / t₂ ^ (p + 2) := by
    rw [div_le_div_iff₀ (by positivity) (pow_pos ht₂ _)]
    exact mul_le_mul_of_nonneg_left htj hd0
  have hm1 : |m| * ((t₂ - t₁) / (2 * X ^ (p + 2))) < 4 * X * γ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hlow.trans hinv) (abs_nonneg m)) hdiff
  have hm2 : |m| * ((t₂ - t₁) / (2 * X ^ (p + 2))) = (|m| / X ^ (p + 2)) * (t₂ - t₁) / 2 := by
    field_simp
  have hm3 : F * (t₂ - t₁) / 10 ≤ (|m| / X ^ (p + 2)) * (t₂ - t₁) / 2 := by
    have := mul_le_mul_of_nonneg_right hP.le hd0
    nlinarith
  have hm4 : F * (t₂ - t₁) / 10 < 4 * X * (F / α) := by
    calc _ < 4 * X * γ := by linarith
      _ ≤ 4 * X * (F / α) := mul_le_mul_of_nonneg_left hγ (by linarith)
  rw [le_div_iff₀ hα]
  have hm5 : F * (t₂ - t₁) / 10 * α < 4 * X * F := by
    have e : 4 * X * (F / α) = 4 * X * F / α := by ring
    rw [e, lt_div_iff₀ hα] at hm4
    exact hm4
  by_contra hcon
  have : F * (40 * X) < F * ((t₂ - t₁) * α) := mul_lt_mul_of_pos_left (not_le.1 hcon) hF0
  nlinarith

/-- The set of `t` where `|N / t + c M / t ^ j|` is below `α ^ (-e) F` has diameter `≤ 40 X / α`. -/
theorem phase_bad_diam {N M c X α : ℝ} {j e : ℕ} (hj : 2 ≤ j) (he : 1 ≤ e) (hc : 1 ≤ c)
    (hX : 0 < X) (hα : 5 ≤ α) {t₁ t₂ : ℝ} (h1 : X ≤ t₁) (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ 2 * X)
    (htj : t₂ ^ j ≤ 2 * X ^ j)
    (hu₁ : |N / t₁ + c * M / t₁ ^ j| < (α ^ e)⁻¹ * (|N| / X + |M| / X ^ j))
    (hu₂ : |N / t₂ + c * M / t₂ ^ j| < (α ^ e)⁻¹ * (|N| / X + |M| / X ^ j)) :
    t₂ - t₁ ≤ 40 * X / α := by
  set F := |N| / X + |M| / X ^ j with hFdef
  have hα0 : 0 < α := by linarith
  have hF0 : 0 ≤ F := by positivity
  have hαe : α ≤ α ^ e := by
    calc α = α ^ 1 := (pow_one α).symm
      _ ≤ α ^ e := pow_le_pow_right₀ (by linarith) he
  have hγ : (α ^ e)⁻¹ * F ≤ F / α := by
    rw [inv_mul_eq_div]
    exact div_le_div_of_nonneg_left hF0 hα0 hαe
  have hMm : |M| ≤ |c * M| := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ c)]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  have hFm : F ≤ |N| / X + |c * M| / X ^ j := by
    have : |M| / X ^ j ≤ |c * M| / X ^ j := by gcongr
    linarith
  by_cases hA : 4 * (|c * M| / X ^ j) ≤ |N| / X
  · exfalso
    have hl := phase_lower_caseA (t := t₁) hX h1 (by linarith) hA hFm
    have : (α ^ e)⁻¹ * F ≤ F / 5 := by
      refine hγ.trans ?_
      exact div_le_div_of_nonneg_left hF0 (by norm_num) hα
    have h' : F / 5 ≤ |N / t₁ + c * M / t₁ ^ j| := hl
    linarith
  · push Not at hA
    exact phase_diam_caseB hj hX hα0 hγ hA hFm h1 h12 h2 htj hu₁ hu₂

/-! ### Assembling the pieces -/

theorem choose_cast_ge_one {j : ℕ} (hj : 1 ≤ j) (r : ℕ) : (1 : ℝ) ≤ ((r + j - 1).choose r : ℝ) :=
  Nat.one_le_cast.2 (Nat.choose_pos (by omega))

/-- Removing the integers within `1` of the exceptional intervals leaves at most `R + 1` runs. -/
theorem sum_phase_le_of_pieces {N M X a b α β : ℝ} {j R : ℕ} (hj : 2 ≤ j) (hX : 0 < X)
    (hα : 5 ≤ α) (hβ : 0 ≤ β) (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hpiece : ∀ p' q' : ℤ, a ≤ p' → (q' : ℝ) ≤ b → p' ≤ q' →
      (∀ t ∈ Set.Icc (p' : ℝ) q', ∀ r ∈ Finset.Icc 1 R,
        (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
          |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j|) →
      ‖∑ n ∈ Finset.Icc p' q', eC (phase N M j n)‖ ≤ β) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      R * (⌈40 * X / α + 2⌉₊ + 1) + (R + 1) * β := by
  classical
  set B : ℕ → ℤ → Prop := fun r m => r ∈ Finset.Icc 1 R ∧ ∃ t ∈ Set.Icc a b, |t - m| < 1 ∧
    |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j| <
      (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) with hB
  have hD : ∀ (r : ℕ) (x y : ℤ), B r x → B r y →
      y ≤ x + (⌈40 * X / α + 2⌉₊ : ℕ) := by
    rintro r x y ⟨hr, t₁, ht₁, hx1, hu₁⟩ ⟨-, t₂, ht₂, hy1, hu₂⟩
    have hr1 : 1 ≤ r := (Finset.mem_Icc.1 hr).1
    have he : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ (by omega)
    have hc := choose_cast_ge_one (by omega : 1 ≤ j) r
    have hα0 : 0 < α := by linarith
    have hd : |t₂ - t₁| ≤ 40 * X / α := by
      rcases le_total t₁ t₂ with h | h
      · rw [abs_of_nonneg (by linarith)]
        obtain ⟨a1, -, -⟩ := htX t₁ ht₁
        obtain ⟨-, b2, c2⟩ := htX t₂ ht₂
        exact phase_bad_diam hj he hc hX hα a1 h b2 c2 hu₁ hu₂
      · rw [abs_of_nonpos (by linarith)]
        obtain ⟨a1, -, -⟩ := htX t₂ ht₂
        obtain ⟨-, b2, c2⟩ := htX t₁ ht₁
        have := phase_bad_diam hj he hc hX hα a1 h b2 c2 hu₂ hu₁
        linarith
    have hceil : 40 * X / α + 2 ≤ ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have h1 := abs_lt.1 hx1
    have h2 := abs_lt.1 hy1
    have h3 := abs_le.1 hd
    have : ((y : ℝ)) < x + ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 := by linarith
    have : y < x + (⌈40 * X / α + 2⌉₊ : ℕ) + 1 := by exact_mod_cast this
    omega
  have hgood : ∀ p' q' : ℤ, ⌈a⌉ ≤ p' → q' ≤ ⌊b⌋ →
      (∀ m ∈ Finset.Icc p' q', ∀ r ∈ Finset.Icc 1 R, ¬ B r m) →
      ‖∑ m ∈ Finset.Icc p' q', eC (phase N M j m)‖ ≤ β := by
    intro p' q' hp hq hfree
    by_cases hpq : p' ≤ q'
    · refine hpiece p' q' ((Int.le_ceil a).trans (by exact_mod_cast hp))
        ((by exact_mod_cast hq : (q' : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)) hpq ?_
      intro t ht r hr
      by_contra hlt
      push Not at hlt
      have hm : ⌊t⌋ ∈ Finset.Icc p' q' := by
        refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ht.1, ?_⟩
        exact (Int.floor_mono ht.2).trans_eq (Int.floor_intCast q')
      refine hfree ⌊t⌋ hm r hr ⟨hr, t, ?_, ?_, hlt⟩
      · refine ⟨ht.1.trans' ?_, ht.2.trans ?_⟩
        · exact (Int.le_ceil a).trans (by exact_mod_cast hp)
        · exact (by exact_mod_cast hq : (q' : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)
      · rw [abs_lt]
        constructor
        · linarith [Int.floor_le t]
        · linarith [Int.lt_floor_add_one t]
    · push Not at hpq
      rw [Finset.Icc_eq_empty_of_lt hpq]
      simpa using hβ
  have key := norm_sum_Icc_le_of_bad (fun n : ℤ => eC (phase N M j n)) (fun n => (norm_eC _).le)
    (fun (r : ℕ) (m : ℤ) => B r m) ⌈40 * X / α + 2⌉₊ β hβ hD
    R (Finset.Icc 1 R) ⌈a⌉ ⌊b⌋ (by simp) hgood
  exact key

theorem choose_cast_le {j r : ℕ} {L α : ℝ} (hL : 1 ≤ L) (hαL : L ≤ α)
    (hrj : ((r + j - 1 : ℕ) : ℝ) ≤ L) :
    ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
  have h1 : ((r + j - 1).choose r : ℝ) ≤ ((r + j - 1 : ℕ) : ℝ) ^ r := by
    exact_mod_cast Nat.choose_le_pow (r + j - 1) r
  have h2 : ((r + j - 1 : ℕ) : ℝ) ^ r ≤ α ^ r :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (hrj.trans hαL) r
  have h3 : α ^ r ≤ α ^ (r ^ 3) :=
    pow_le_pow_right₀ (hL.trans hαL) (Nat.le_self_pow (by norm_num) r)
  exact h1.trans (h2.trans h3)

theorem rpow_cube_eq {α : ℝ} (hα : 0 ≤ α) (r : ℕ) :
    α ^ ((r : ℝ) ^ 3) = α ^ (r ^ 3) ∧ α ^ (-((r : ℝ) ^ 3)) = (α ^ (r ^ 3))⁻¹ := by
  have h : ((r : ℝ) ^ 3) = ((r ^ 3 : ℕ) : ℝ) := by push_cast; ring
  rw [h, Real.rpow_neg hα, Real.rpow_natCast]
  exact ⟨rfl, rfl⟩

theorem phase_cond_nat {N M X α t : ℝ} {j r : ℕ} (hj : 2 ≤ j) (hX : 0 < X)
    (hXt : X ≤ t) (hcr : ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3))
    (hlow : (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
      |N / t + ((r + j - 1).choose r : ℝ) * M / t ^ j|) :
    (α ^ (r ^ 3))⁻¹ * (|N| / X + |M| / X ^ j) ≤
        t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial ∧
      t ^ r * |iteratedDeriv r (phase N M j) t| / r.factorial ≤
        α ^ (r ^ 3) * (|N| / X + |M| / X ^ j) := by
  rw [phase_deriv N M (by omega : 1 ≤ j) r (hX.trans_le hXt)]
  refine ⟨hlow, ?_⟩
  refine (phase_upper (choose_cast_ge_one (by omega : 1 ≤ j) r) hX hXt).trans ?_
  exact mul_le_mul_of_nonneg_right hcr (by positivity)

/-- If `b ≤ X + X / Lp` and `j / Lp ≤ 1 / 2`, then `t ^ j ≤ 2 X ^ j` on `[X, b]`. -/
theorem htX_of {X a b Lp : ℝ} {j : ℕ} (hX : 2 ≤ X) (hLp : 1 ≤ Lp) (haX : X ≤ a)
    (hb : b ≤ X + X / Lp) (hjη : (j : ℝ) / Lp ≤ 1 / 2) :
    ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j := by
  intro t ht
  have hX0 : 0 < X := by linarith
  have hη : X / Lp ≤ X := div_le_self hX0.le hLp
  have hη' : 1 / Lp ≤ 1 := by rw [div_le_one (by linarith)]; exact hLp
  refine ⟨haX.trans ht.1, by linarith [ht.2], ?_⟩
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have h1 : t ≤ X * (1 + 1 / Lp) := by
    have : X * (1 + 1 / Lp) = X + X / Lp := by ring
    linarith [ht.2]
  have h2 : 1 + 1 / Lp ≤ Real.exp (1 / Lp) := by linarith [Real.add_one_le_exp (1 / Lp)]
  have h3 : t ^ j ≤ (X * Real.exp (1 / Lp)) ^ j :=
    pow_le_pow_left₀ ht0 (h1.trans (mul_le_mul_of_nonneg_left h2 hX0.le)) j
  have h4 : (X * Real.exp (1 / Lp)) ^ j = X ^ j * Real.exp (j / Lp) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  have h5 : Real.exp (j / Lp) ≤ 2 := by
    have h6 : Real.exp (j / Lp) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 hjη
    have h7 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    have h8 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  calc t ^ j ≤ X ^ j * Real.exp (j / Lp) := h4 ▸ h3
    _ ≤ X ^ j * 2 := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = 2 * X ^ j := by ring

/-- The case `1 ≤ F ≤ X ^ 4`: runs of integers are bounded by the van der Corput estimate. -/
theorem sum_phase_le_vdc {c₀ C₀ : ℝ} (hC₀ : 0 < C₀)
    (hvdc : ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
      2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C₀ * α ^ C₀ * X * F ^ (-c₀))
    {N M X a b α : ℝ} {j : ℕ} (hj : 2 ≤ j) (hX : 2 ≤ X) (hα : 5 ≤ α) (haX : X ≤ a) (hab : a ≤ b)
    (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hF1 : 1 ≤ |N| / X + |M| / X ^ j) (hF4 : |N| / X + |M| / X ^ j ≤ X ^ 4)
    (hcr : ∀ r ∈ Finset.Icc 1 5, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3)) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      (5 : ℕ) * (⌈40 * X / α + 2⌉₊ + 1) +
        ((5 : ℕ) + 1) * (C₀ * (α ^ 125) ^ C₀ * X * (|N| / X + |M| / X ^ j) ^ (-c₀)) := by
  set F := |N| / X + |M| / X ^ j with hF
  have hX0 : 0 < X := by linarith
  have hα1 : 1 ≤ α := by linarith
  refine sum_phase_le_of_pieces hj hX0 hα ?_ htX ?_
  · have : 0 < F := by linarith
    positivity
  intro p' q' hp hq hpq hlow
  have hXp : X ≤ p' := haX.trans hp
  have hq2 : (q' : ℝ) ≤ 2 * X := hq.trans (htX b ⟨hab, le_rfl⟩).2.1
  have hu : (0 : ℝ) < p' - 1 := by linarith
  have hcd : ContDiffOn ℝ 5 (phase N M j) (Set.Ioo ((p' : ℝ) - 1) (q' + 1)) :=
    (phase_contDiffOn N M j hu).of_le le_top
  have hpq' : (p' : ℝ) ≤ q' := by exact_mod_cast hpq
  have := hvdc X (α ^ 125) F p' q' (phase N M j) hX (one_le_pow₀ hα1) hF1 hF4 hXp hpq' hq2 hcd ?_
  · simpa using this
  intro r hr t ht
  have hr' := Finset.mem_Icc.1 hr
  obtain ⟨h1, h2⟩ := phase_cond_nat hj hX0 (hXp.trans ht.1) (hcr r hr)
    (hlow t ht r hr)
  have hr3 : r ^ 3 ≤ 125 := by
    calc r ^ 3 ≤ 5 ^ 3 := Nat.pow_le_pow_left hr'.2 3
      _ = 125 := by norm_num
  have hle : α ^ (r ^ 3) ≤ α ^ 125 := pow_le_pow_right₀ hα1 hr3
  have hpos : 0 < α ^ (r ^ 3) := by positivity
  refine ⟨le_trans (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) (by linarith)) h1,
    h2.trans (mul_le_mul_of_nonneg_right hle (by linarith))⟩

/-- The case `F ≥ X ^ 4`: runs of integers are bounded by Vinogradov's estimate. -/
theorem sum_phase_le_hV {c δ C : ℝ} (hC : 0 < C)
    (hVin : ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
      X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ ⊤ f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
          α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
            t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
      Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
        C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2))
    {N M X a b α : ℝ} {j R : ℕ} (hj : 2 ≤ j) (hX : 2 ≤ X) (hα : 5 ≤ α) (haX : X ≤ a) (hab : a ≤ b)
    (htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j)
    (hF : X ^ 4 ≤ |N| / X + |M| / X ^ j)
    (hR : R = 10 * ⌈Real.log (|N| / X + |M| / X ^ j) / Real.log X⌉₊ + 1)
    (hcr : ∀ r ∈ Finset.Icc 1 R, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3))
    (hδ : Real.log α * Real.log (|N| / X + |M| / X ^ j) ^ 2 / Real.log X ^ 3 < δ) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (phase N M j n)‖ ≤
      R * (⌈40 * X / α + 2⌉₊ + 1) + (R + 1) *
        (C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log (|N| / X + |M| / X ^ j) ^ 2)) := by
  set F := |N| / X + |M| / X ^ j with hFdef
  have hX0 : 0 < X := by linarith
  have hα1 : 1 ≤ α := by linarith
  refine sum_phase_le_of_pieces hj hX0 hα (by positivity) htX ?_
  intro p' q' hp hq hpq hlow
  have hXp : X ≤ p' := haX.trans hp
  have hq2 : (q' : ℝ) ≤ 2 * X := hq.trans (htX b ⟨hab, le_rfl⟩).2.1
  have hu : (0 : ℝ) < p' - 1 := by linarith
  have hcd : ContDiffOn ℝ ⊤ (phase N M j) (Set.Ioo ((p' : ℝ) - 1) (q' + 1)) :=
    phase_contDiffOn N M j hu
  have hpq' : (p' : ℝ) ≤ q' := by exact_mod_cast hpq
  have hX1 : (1 : ℝ) ≤ X ^ 4 := one_le_pow₀ (by linarith)
  have hlogF : 0 ≤ Real.log F := Real.log_nonneg (hX1.trans hF)
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hx0 : 0 ≤ Real.log F / Real.log X := div_nonneg hlogF hlogX
  have := hVin X F α p' q' (phase N M j) hX hF hα1 hXp hpq' hq2 hcd ?_ hδ
  · simpa [eC] using this
  intro r hr1 hr t ht
  have hrR : r ∈ Finset.Icc 1 R := by
    refine Finset.mem_Icc.2 ⟨hr1, ?_⟩
    have h1 : ((⌈Real.log F / Real.log X⌉₊ : ℕ) : ℝ) = ((⌈Real.log F / Real.log X⌉ : ℤ) : ℝ) :=
      natCast_ceil_eq_intCast_ceil hx0
    have h2 : (r : ℝ) ≤ R := by
      rw [hR]
      push_cast
      linarith
    exact_mod_cast h2
  obtain ⟨h1, h2⟩ := phase_cond_nat hj hX0 (hXp.trans ht.1) (hcr r hrR) (hlow t ht r hrR)
  obtain ⟨e1, e2⟩ := rpow_cube_eq (by linarith : 0 ≤ α) r
  rw [e1, e2]
  exact ⟨h1, h2⟩

/-! ### The final estimate -/

/-- Trivial bound: the sum has at most `b - a + 1` terms of norm `1`. -/
theorem norm_sum_eC_le_length (g : ℤ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (g n)‖ ≤ b - a + 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_eC, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
  have h1 : (⌊b⌋ : ℝ) ≤ b := Int.floor_le b
  have h2 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
  rcases le_or_gt (⌈a⌉) (⌊b⌋ + 1) with h | h
  · have : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℤ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    have h3 : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) := by
      exact_mod_cast this
    rw [h3]
    push_cast
    linarith
  · have : (⌊b⌋ + 1 - ⌈a⌉).toNat = 0 := by omega
    rw [this]
    simp only [Nat.cast_zero]
    linarith

theorem rpow_neg_le_two_mul {F c : ℝ} (hF : 1 ≤ F) (hc : 0 < c) (hc1 : c ≤ 1) :
    F ^ (-c) ≤ 2 * (1 + F) ^ (-c) := by
  have hF0 : 0 < F := by linarith
  have h1 : (1 + F) ^ c ≤ 2 * F ^ c := by
    calc (1 + F) ^ c ≤ (2 * F) ^ c :=
          Real.rpow_le_rpow (by linarith) (by linarith) hc.le
      _ = 2 ^ c * F ^ c := Real.mul_rpow (by norm_num) hF0.le
      _ ≤ 2 * F ^ c := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hF0.le _)
          calc (2 : ℝ) ^ c ≤ 2 ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
            _ = 2 := Real.rpow_one 2
  rw [Real.rpow_neg hF0.le, Real.rpow_neg (by linarith)]
  have hp : 0 < (1 + F) ^ c := Real.rpow_pos_of_pos (by linarith) c
  have hq : 0 < F ^ c := Real.rpow_pos_of_pos hF0 c
  rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hq hp]
  linarith

/-- Proposition 4.2 for `X` large in terms of `ε, A, K`; the largeness conditions are the
hypotheses `hL2`, `hjL`, `hXL`, `hexp`, `hδL`. -/
theorem main_large {c₀ C₀ cV δ CV : ℝ} (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) (hCV : 0 < CV)
    (hcV : 0 < cV)
    (hvdc : ∀ (X α F a b : ℝ) (f : ℝ → ℝ),
      2 ≤ X → 1 ≤ α → 1 ≤ F → F ≤ X ^ 4 → X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ 5 f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r ∈ Finset.Icc 1 5, ∀ t ∈ Set.Icc a b,
        α⁻¹ * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α * F) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (f n)‖ ≤ C₀ * α ^ C₀ * X * F ^ (-c₀))
    (hVin : ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
      X ≤ a → a ≤ b → b ≤ 2 * X →
      ContDiffOn ℝ ⊤ f (Set.Ioo (a - 1) (b + 1)) →
      (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
          α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
            t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
      Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
        CV * α * X * Real.exp (-cV * Real.log X ^ 3 / Real.log F ^ 2))
    {ε A K : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hA : 1 ≤ A) (hK : 1 ≤ K)
    {X N M a b : ℝ} {j : ℕ} (hX : 2 ≤ X) (hj2 : 2 ≤ j)
    (hjK : (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ))
    (hN : |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)))
    (hM : |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)))
    (haX : X ≤ a) (hab : a ≤ b) (hbX : b ≤ X + X / Real.log X ^ (100 : ℝ))
    (hL2 : 2 ≤ Real.log X)
    (hjL : 21 * K * Real.log X ^ (1 / 2 : ℝ) + 11 ≤ Real.log X)
    (hXL : 20 * (Real.log X * Real.log X ^ A) ≤ X)
    (hexp : 2 * CV * (Real.log X * (Real.log X ^ A) ^ 9) ≤
      Real.exp (cV / (4 * K ^ 2) * Real.log X ^ (2 * ε)))
    (hδL : 32 * A * K ^ 2 * Real.log (Real.log X) < δ * Real.log X ^ (2 * ε)) :
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
      (220 + 12 * C₀) * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
        Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A) := by
  set L := Real.log X with hLdef
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hX0 : 0 < X := by linarith
  set s := L ^ (1 / 2 : ℝ) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hL0.le _
  set P := L ^ A with hP
  have hP1 : L ≤ P := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ A := Real.rpow_le_rpow_of_exponent_le hL1 hA
  have hP2 : 2 ≤ P := hL2.trans hP1
  have hP0 : 0 < P := by linarith
  set α := P ^ 8 with hα
  have hα5 : 5 ≤ α := by
    have : (2 : ℝ) ^ 8 ≤ P ^ 8 := pow_le_pow_left₀ (by norm_num) hP2 8
    norm_num at this
    linarith
  have hPα : P ≤ α := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hLα : L ≤ α := hP1.trans hPα
  have hLPα : L * P ≤ α := by
    calc L * P ≤ P * P := by gcongr
      _ = P ^ 2 := (sq P).symm
      _ ≤ P ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hα0 : 0 < α := by linarith
  set c := min c₀ 1 with hc
  have hc0 : 0 < c := lt_min hc₀ one_pos
  have hc1 : c ≤ 1 := min_le_right _ _
  have hcc₀ : c ≤ c₀ := min_le_left _ _
  have hLB : L ^ (1000 * C₀ * A) = P ^ (1000 * C₀) := by
    rw [mul_comm (1000 * C₀) A, Real.rpow_mul hL0.le]
  rw [hLB]
  have hPB : 1 ≤ P ^ (1000 * C₀) := Real.one_le_rpow (by linarith) (by positivity)
  have hjs : (j : ℝ) ≤ K * s := hjK
  have hKs : 0 ≤ K * s := by positivity
  have hjL' : (j : ℝ) ≤ L / 21 := by linarith
  have htX : ∀ t ∈ Set.Icc a b, X ≤ t ∧ t ≤ 2 * X ∧ t ^ j ≤ 2 * X ^ j := by
    have hLp : 1 ≤ L ^ (100 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
    refine htX_of hX hLp haX hbX ?_
    have h1 : L ≤ L ^ (100 : ℝ) := by
      calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
        _ ≤ L ^ (100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h2 : (j : ℝ) / L ^ (100 : ℝ) ≤ (j : ℝ) / L :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg j) hL0 h1
    have h3 : (j : ℝ) / L ≤ 1 / 21 := by
      rw [div_le_iff₀ hL0]; linarith
    linarith
  set F := |N| / X + |M| / X ^ j with hF
  have hF0 : 0 ≤ F := by positivity
  have hXP : 20 * L ≤ X / P := by
    rw [le_div_iff₀ hP0]; linarith
  have hXP' : 20 ≤ X / P := by linarith
  have hD : ∀ x : ℝ, 0 ≤ x → ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 ≤ 40 * X / α + 4 := by
    intro _ _
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 40 * X / α + 2)
    linarith
  have hXα : X / α ≤ X / P := div_le_div_of_nonneg_left hX0.le hP0 hPα
  by_cases hF1 : F < 1
  · -- trivial bound
    have h1 := norm_sum_eC_le_length (fun n : ℤ => N / n + M / (n : ℝ) ^ j) hab
    have h2 : b - a + 1 ≤ 2 * X := by
      have : X / L ^ (100 : ℝ) ≤ X := div_le_self hX0.le (Real.one_le_rpow hL1 (by norm_num))
      linarith
    have h3 : (1 + F) ^ (-c) ≥ 1 / 2 := by
      have h4 : (1 + F) ^ c ≤ 2 := by
        calc (1 + F) ^ c ≤ 2 ^ c := Real.rpow_le_rpow (by linarith) (by linarith) hc0.le
          _ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
          _ = 2 := Real.rpow_one 2
      rw [Real.rpow_neg (by linarith)]
      have hp : 0 < (1 + F) ^ c := Real.rpow_pos_of_pos (by linarith) c
      rw [ge_iff_le, one_div, inv_le_inv₀ (by norm_num) hp]
      exact h4
    have h5 : X / 2 ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by
      calc X / 2 = X * (1 / 2) * 1 := by ring
        _ ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by gcongr
    have h6 : 0 ≤ X / P := by positivity
    have h7 : 0 ≤ C₀ := hC₀.le
    calc _ ≤ b - a + 1 := h1
      _ ≤ 2 * X := h2
      _ ≤ 4 * (X / 2) := by linarith
      _ ≤ (220 + 12 * C₀) * (X / 2) := by gcongr; linarith
      _ ≤ (220 + 12 * C₀) * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by gcongr
      _ ≤ _ := by gcongr; linarith
  push Not at hF1
  have hG0 : 0 ≤ X / P := by positivity
  have hE0 : 0 ≤ X * (1 + F) ^ (-c) * P ^ (1000 * C₀) := by positivity
  have hC0 : 0 ≤ C₀ := hC₀.le
  have hlogα : Real.log α = 8 * A * Real.log L := by
    rw [hα, Real.log_pow, hP, Real.log_rpow hL0]
    push_cast
    ring
  by_cases hF4 : X ^ 4 ≤ F
  swap
  · -- van der Corput
    push Not at hF4
    have hcr : ∀ r ∈ Finset.Icc 1 5, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
      intro r hr
      refine choose_cast_le hL1 hLα ?_
      have hr5 : r ≤ 5 := (Finset.mem_Icc.1 hr).2
      have h1 : ((r + j - 1 : ℕ) : ℝ) ≤ (r : ℝ) + j := by
        have : r + j - 1 ≤ r + j := Nat.sub_le _ _
        exact_mod_cast this
      have h2 : (r : ℝ) ≤ 5 := by exact_mod_cast hr5
      linarith
    have key : ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        ((5 : ℕ) : ℝ) * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) +
          (((5 : ℕ) : ℝ) + 1) * (C₀ * (α ^ 125) ^ C₀ * X * F ^ (-c₀)) :=
      sum_phase_le_vdc hC₀ hvdc hj2 hX hα5 haX hab htX hF1 hF4.le hcr
    have hα125 : (α ^ 125) ^ C₀ = P ^ (1000 * C₀) := by
      have h1 : P ^ (1000 : ℕ) = P ^ ((1000 : ℕ) : ℝ) := (Real.rpow_natCast P 1000).symm
      rw [hα, ← pow_mul, show 8 * 125 = 1000 by norm_num, h1, ← Real.rpow_mul hP0.le]
      norm_num
    have hFc : F ^ (-c₀) ≤ 2 * (1 + F) ^ (-c) :=
      (Real.rpow_le_rpow_of_exponent_le hF1 (neg_le_neg hcc₀)).trans
        (rpow_neg_le_two_mul hF1 hc0 hc1)
    have h1 : ((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1 ≤ 40 * (X / P) + 4 := by
      have := hD 0 le_rfl
      have h2 : 40 * X / α ≤ 40 * (X / P) := by
        have := mul_le_mul_of_nonneg_left hXα (by norm_num : (0 : ℝ) ≤ 40)
        calc 40 * X / α = 40 * (X / α) := by ring
          _ ≤ _ := this
      linarith
    have h3 : C₀ * P ^ (1000 * C₀) * X * F ^ (-c₀) ≤
        2 * C₀ * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by
      calc C₀ * P ^ (1000 * C₀) * X * F ^ (-c₀)
          = (C₀ * P ^ (1000 * C₀) * X) * F ^ (-c₀) := by ring
        _ ≤ (C₀ * P ^ (1000 * C₀) * X) * (2 * (1 + F) ^ (-c)) :=
            mul_le_mul_of_nonneg_left hFc (by positivity)
        _ = 2 * C₀ * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀)) := by ring
    rw [hα125] at key
    push_cast at key
    refine key.trans ?_
    linarith [mul_nonneg hC0 hG0]
  · -- Vinogradov
    set Q := L ^ (3 / 2 - ε) with hQdef
    set y := L ^ (2 * ε) with hydef
    set lf := Real.log F with hlf
    have hQ1 : 1 ≤ Q := Real.one_le_rpow hL1 (by linarith)
    have hQ0 : 0 < Q := by linarith
    have hy0 : 0 < y := Real.rpow_pos_of_pos hL0 _
    have hyQ : y * Q ^ 2 = L ^ 3 := by
      have h1 : Q ^ 2 = L ^ (3 - 2 * ε) := by
        rw [hQdef, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
        congr 1
        push_cast
        ring
      rw [h1, hydef, ← Real.rpow_add hL0]
      rw [show 2 * ε + (3 - 2 * ε) = ((3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hX1 : (1 : ℝ) < X ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX 4
      norm_num at this
      linarith
    have hFpos : 0 < F := by linarith
    have hlf0 : 0 < lf := Real.log_pos (by linarith)
    have hF_le : F ≤ 2 * Real.exp (K * Q) := by
      have h1 : |N| / X ≤ |N| := div_le_self (abs_nonneg _) (by linarith)
      have h2 : |M| / X ^ j ≤ |M| :=
        div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))
      linarith
    have hlf_le : lf ≤ 2 * K * Q := by
      have h1 : lf ≤ Real.log (2 * Real.exp (K * Q)) := Real.log_le_log hFpos hF_le
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have h3 : 1 ≤ K * Q := one_le_mul_of_one_le_of_one_le hK hQ1
      linarith
    have hQs : Q ≤ L * s := by
      have h1 : Q = L ^ (1 / 2 - ε) * L := by
        rw [hQdef, show (3 / 2 - ε) = (1 / 2 - ε) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
      rw [h1, mul_comm]
      gcongr
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
    set R := 10 * ⌈lf / L⌉₊ + 1 with hRdef
    have hRle : (R : ℝ) ≤ 20 * K * s + 11 := by
      have h1 : (⌈lf / L⌉₊ : ℝ) < lf / L + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : lf / L ≤ 2 * K * s := by
        rw [div_le_iff₀ hL0]
        calc lf ≤ 2 * K * Q := hlf_le
          _ ≤ 2 * K * (L * s) := mul_le_mul_of_nonneg_left hQs (by positivity)
          _ = 2 * K * s * L := by ring
      rw [hRdef]
      push_cast
      linarith
    have hRL : (R : ℝ) + j ≤ L := by linarith
    have hcr : ∀ r ∈ Finset.Icc 1 R, ((r + j - 1).choose r : ℝ) ≤ α ^ (r ^ 3) := by
      intro r hr
      refine choose_cast_le hL1 hLα ?_
      have hrR : r ≤ R := (Finset.mem_Icc.1 hr).2
      have h1 : ((r + j - 1 : ℕ) : ℝ) ≤ (r : ℝ) + j := by
        have : r + j - 1 ≤ r + j := Nat.sub_le _ _
        exact_mod_cast this
      have h2 : (r : ℝ) ≤ R := by exact_mod_cast hrR
      linarith
    have hlfsq : y * lf ^ 2 ≤ L ^ 3 * (4 * K ^ 2) := by
      have h1 : lf ^ 2 ≤ (2 * K * Q) ^ 2 := pow_le_pow_left₀ hlf0.le hlf_le 2
      calc y * lf ^ 2 ≤ y * (2 * K * Q) ^ 2 := mul_le_mul_of_nonneg_left h1 hy0.le
        _ = (y * Q ^ 2) * (4 * K ^ 2) := by ring
        _ = L ^ 3 * (4 * K ^ 2) := by rw [hyQ]
    have hδ' : Real.log α * lf ^ 2 / L ^ 3 < δ := by
      have hL3 : 0 < L ^ 3 := by positivity
      have h1 : lf ^ 2 / L ^ 3 ≤ 4 * K ^ 2 / y := by
        rw [div_le_div_iff₀ hL3 hy0]
        linarith [hlfsq]
      have hlogL : 0 ≤ Real.log L := Real.log_nonneg hL1
      have h2 : Real.log α * lf ^ 2 / L ^ 3 ≤ Real.log α * (4 * K ^ 2 / y) := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by rw [hlogα]; positivity)
      refine lt_of_le_of_lt h2 ?_
      rw [hlogα, show 8 * A * Real.log L * (4 * K ^ 2 / y) =
        (32 * A * K ^ 2 * Real.log L) / y by ring, div_lt_iff₀ hy0]
      linarith
    have key : ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        R * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) +
          (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) :=
      sum_phase_le_hV hCV hVin hj2 hX hα5 haX hab htX hF4 hRdef hcr hδ'
    have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    have hRL' : (R : ℝ) ≤ L := by linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    -- the exceptional blocks
    have h1 : R * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1) ≤ 41 * (X / P) := by
      have h2 := hD 0 le_rfl
      have h3 : 40 * X / α ≤ 40 * (X / P) := by
        have := mul_le_mul_of_nonneg_left hXα (by norm_num : (0 : ℝ) ≤ 40)
        calc 40 * X / α = 40 * (X / α) := by ring
          _ ≤ _ := this
      have h4 : (R : ℝ) * (40 * X / α) ≤ 40 * (X / P) := by
        have h5 : L * (40 * X / α) ≤ 40 * (X / P) := by
          rw [mul_div_assoc', div_le_iff₀ hα0]
          have : X / P * α = X * (α / P) := by ring
          have h6 : (L * P) * X ≤ α * X := by gcongr
          have h7 : 40 * (X / P) * α = 40 * X * α / P := by ring
          rw [h7, le_div_iff₀ hP0]
          linarith
        calc (R : ℝ) * (40 * X / α) ≤ L * (40 * X / α) :=
              mul_le_mul_of_nonneg_right hRL' (by positivity)
          _ ≤ _ := h5
      calc (R : ℝ) * (((⌈40 * X / α + 2⌉₊ : ℕ) : ℝ) + 1)
          ≤ R * (40 * X / α + 4) := mul_le_mul_of_nonneg_left h2 hR0
        _ = R * (40 * X / α) + 4 * R := by ring
        _ ≤ 40 * (X / P) + 4 * L := by linarith
        _ ≤ 41 * (X / P) := by linarith
    -- the main terms
    have h2 : (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) ≤ X / P := by
      have hEx : 0 < Real.exp (cV / (4 * K ^ 2) * y) := Real.exp_pos _
      have hq : y / (4 * K ^ 2) ≤ L ^ 3 / lf ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact hlfsq
      have hexpb : Real.exp (-cV * L ^ 3 / lf ^ 2) ≤ (Real.exp (cV / (4 * K ^ 2) * y))⁻¹ := by
        rw [← Real.exp_neg]
        refine Real.exp_le_exp.2 ?_
        have : cV * (y / (4 * K ^ 2)) ≤ cV * (L ^ 3 / lf ^ 2) :=
          mul_le_mul_of_nonneg_left hq hcV.le
        have e1 : cV / (4 * K ^ 2) * y = cV * (y / (4 * K ^ 2)) := by ring
        have e2 : -cV * L ^ 3 / lf ^ 2 = -(cV * (L ^ 3 / lf ^ 2)) := by ring
        rw [e1, e2]
        linarith
      have hR1 : (R : ℝ) + 1 ≤ 2 * L := by linarith
      have h3 : (R + 1) * (CV * α * X * Real.exp (-cV * L ^ 3 / lf ^ 2)) ≤
          (2 * L) * (CV * α * X * (Real.exp (cV / (4 * K ^ 2) * y))⁻¹) := by
        gcongr
      refine h3.trans ?_
      have h4 : (2 * L) * (CV * α * X * (Real.exp (cV / (4 * K ^ 2) * y))⁻¹) =
          (2 * CV * L * P ^ 8 * X) / Real.exp (cV / (4 * K ^ 2) * y) := by
        rw [hα]; field_simp
      rw [h4, div_le_div_iff₀ hEx hP0]
      have h5 : 2 * CV * (L * P ^ 9) ≤ Real.exp (cV / (4 * K ^ 2) * y) := hexp
      have h6 := mul_le_mul_of_nonneg_left h5 hX0.le
      calc 2 * CV * L * P ^ 8 * X * P = X * (2 * CV * (L * P ^ 9)) := by ring
        _ ≤ X * Real.exp (cV / (4 * K ^ 2) * y) := h6
    refine le_trans key ?_
    calc _ ≤ 41 * (X / P) + X / P := add_le_add h1 h2
      _ ≤ (220 + 12 * C₀) * (X / P) := by
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ 12 * C₀ + 178) hG0
          linarith
      _ ≤ (220 + 12 * C₀) * (X * (1 + F) ^ (-c) * P ^ (1000 * C₀) + X / P) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem eventually_large {cV δ CV : ℝ} (hCV : 0 < CV) (hcV : 0 < cV) (hδ0 : 0 < δ)
    {ε A K : ℝ} (hε0 : 0 < ε) (hA : 1 ≤ A) (hK : 1 ≤ K) :
    ∀ᶠ X : ℝ in atTop, 2 ≤ Real.log X ∧
      21 * K * Real.log X ^ (1 / 2 : ℝ) + 11 ≤ Real.log X ∧
      20 * (Real.log X * Real.log X ^ A) ≤ X ∧
      2 * CV * (Real.log X * (Real.log X ^ A) ^ 9) ≤
        Real.exp (cV / (4 * K ^ 2) * Real.log X ^ (2 * ε)) ∧
      32 * A * K ^ 2 * Real.log (Real.log X) < δ * Real.log X ^ (2 * ε) := by
  have hK0 : 0 < K := by linarith
  have h1 : ∀ᶠ L : ℝ in atTop, 2 ≤ L := eventually_ge_atTop 2
  have h2 : ∀ᶠ L : ℝ in atTop, 21 * K * L ^ (1 / 2 : ℝ) + 11 ≤ L := by
    filter_upwards [eventually_ge_atTop ((21 * K + 11) ^ 2)] with L hL
    have hL0 : 0 ≤ L := le_trans (sq_nonneg _) hL
    have hs : L ^ (1 / 2 : ℝ) = Real.sqrt L := (Real.sqrt_eq_rpow L).symm
    rw [hs]
    have h3 : 21 * K + 11 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le hL
    have h4 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL0
    nlinarith
  have h3 : ∀ᶠ L : ℝ in atTop, 20 * (L * L ^ A) ≤ Real.exp L := by
    have := (isLittleO_rpow_exp_atTop (A + 1)).bound (by norm_num : (0 : ℝ) < 1 / 20)
    filter_upwards [this, eventually_gt_atTop 0] with L hL hL0
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _),
      Real.norm_of_nonneg (Real.exp_pos L).le, Real.rpow_add hL0, Real.rpow_one] at hL
    nlinarith
  have h4 : ∀ᶠ L : ℝ in atTop, 2 * CV * (L * (L ^ A) ^ 9) ≤
      Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε)) := by
    have hc1 : 0 < cV / (4 * K ^ 2) := by positivity
    set σ : ℝ := (9 * A + 1) / (2 * ε) with hσ
    have hb := (isLittleO_rpow_exp_pos_mul_atTop σ hc1).bound
      (by positivity : (0 : ℝ) < 1 / (2 * CV))
    have hy : Tendsto (fun L : ℝ => L ^ (2 * ε)) atTop atTop :=
      tendsto_rpow_atTop (by positivity)
    filter_upwards [hy.eventually hb, eventually_gt_atTop 0] with L hL hL0
    have hy0 : 0 < L ^ (2 * ε) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy0.le _),
      Real.norm_of_nonneg (Real.exp_pos _).le] at hL
    have e1 : (L ^ (2 * ε)) ^ σ = L * (L ^ A) ^ 9 := by
      rw [← Real.rpow_mul hL0.le]
      have : 2 * ε * σ = (9 * A + 1) := by rw [hσ]; field_simp
      rw [this, Real.rpow_add hL0, Real.rpow_one, mul_comm]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      norm_num
      ring_nf
    rw [e1] at hL
    calc 2 * CV * (L * (L ^ A) ^ 9) ≤
          2 * CV * (1 / (2 * CV) * Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε))) :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = Real.exp (cV / (4 * K ^ 2) * L ^ (2 * ε)) := by field_simp
  have h5 : ∀ᶠ L : ℝ in atTop, 32 * A * K ^ 2 * Real.log L < δ * L ^ (2 * ε) := by
    have hκ : 0 < δ / (64 * A * K ^ 2) := by positivity
    have := (isLittleO_log_rpow_atTop (by positivity : (0 : ℝ) < 2 * ε)).bound hκ
    filter_upwards [this, eventually_gt_atTop 0] with L hL hL0
    have hy0 : 0 < L ^ (2 * ε) := Real.rpow_pos_of_pos hL0 _
    rw [Real.norm_of_nonneg hy0.le] at hL
    have hl := (le_abs_self _).trans hL
    have : 32 * A * K ^ 2 * Real.log L ≤
        32 * A * K ^ 2 * (δ / (64 * A * K ^ 2) * L ^ (2 * ε)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    have e : 32 * A * K ^ 2 * (δ / (64 * A * K ^ 2) * L ^ (2 * ε)) = δ / 2 * L ^ (2 * ε) := by
      field_simp
      ring
    rw [e] at this
    nlinarith
  have hall := ((h1.and h2).and (h3.and (h4.and h5)))
  filter_upwards [Real.tendsto_log_atTop.eventually hall, eventually_gt_atTop 0] with X hX hX0
  obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := hX
  rw [Real.exp_log hX0] at a3
  exact ⟨a1, a2, a3, a4, a5⟩

/-- **MRSTT Proposition 4.2** (exponential sums over integers). -/
theorem norm_sum_eC_inv_pow_le (hV : VinogradovEstimate) :
    ∃ c > (0 : ℝ), ∃ B > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ A : ℝ, 1 ≤ A →
    ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, ∀ (X N M a b : ℝ) (j : ℕ), 2 ≤ X → 2 ≤ j →
      (j : ℝ) ≤ K * Real.log X ^ (1 / 2 : ℝ) →
      |N| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      |M| ≤ Real.exp (K * Real.log X ^ (3 / 2 - ε)) →
      X ≤ a → a ≤ b → b ≤ X + X / Real.log X ^ (100 : ℝ) →
      ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, eC (N / n + M / (n : ℝ) ^ j)‖ ≤
        C * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-c) * Real.log X ^ (B * A) +
          X / Real.log X ^ A) := by
  obtain ⟨cV, hcV, δ, hδ, CV, hCV, hVin⟩ := hV
  obtain ⟨c₀, hc₀, C₀, hC₀, hvdc⟩ := norm_sum_eC_le
  refine ⟨min c₀ 1, lt_min hc₀ one_pos, 1000 * C₀, by positivity, ?_⟩
  intro ε hε0 hε1 A hA K hK
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (eventually_large hCV hcV hδ hε0 hA hK)
  set Lm := max 1 (Real.log X₀) with hLm
  have hLm1 : 1 ≤ Lm := le_max_left _ _
  refine ⟨(220 + 12 * C₀) + (2 ^ 100 + 1) * Lm ^ A, ?_⟩
  intro X N M a b j hX hj2 hjK hN hM haX hab hbX
  have hX0 : 0 < X := by linarith
  have hL0 : 0 < Real.log X := Real.log_pos (by linarith)
  have hT : 0 ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
      Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A := by positivity
  have hC₁ : 0 ≤ (2 ^ 100 + 1) * Lm ^ A := by positivity
  by_cases hbig : X₀ ≤ X
  · obtain ⟨hL2, hjL, hXL, hexp, hδL⟩ := hX₀ X hbig
    have := main_large hC₀ hc₀ hCV hcV hvdc hVin hε0 hε1 hA hK hX hj2 hjK hN hM haX hab hbX
      hL2 hjL hXL hexp hδL
    refine this.trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith) hT
  · push Not at hbig
    have hlog2 : 1 / 2 ≤ Real.log X := by
      have h1 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
      have := Real.log_two_gt_d9
      linarith
    have hLle : Real.log X ≤ Lm := (Real.log_le_log hX0 hbig.le).trans (le_max_right _ _)
    have h1 := norm_sum_eC_le_length (fun n : ℤ => N / n + M / (n : ℝ) ^ j) hab
    have h2 : X / Real.log X ^ (100 : ℝ) ≤ 2 ^ 100 * X := by
      have h3 : (1 / 2 : ℝ) ^ 100 ≤ Real.log X ^ (100 : ℝ) := by
        rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact pow_le_pow_left₀ (by norm_num) hlog2 100
      rw [div_le_iff₀ (by positivity)]
      calc X = 2 ^ 100 * X * (1 / 2) ^ 100 := by
            rw [show (2 : ℝ) ^ 100 * X * (1 / 2) ^ 100 = X * (2 * (1 / 2)) ^ 100 by ring]
            norm_num
        _ ≤ 2 ^ 100 * X * Real.log X ^ (100 : ℝ) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
    have h4 : b - a + 1 ≤ (2 ^ 100 + 1) * X := by linarith
    have h5 : Real.log X ^ A ≤ Lm ^ A := Real.rpow_le_rpow hL0.le hLle (by linarith)
    have hLA : 0 < Real.log X ^ A := Real.rpow_pos_of_pos hL0 A
    have h6 : X / Real.log X ^ A ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
        Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A := by
      have : 0 ≤ X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
          Real.log X ^ (1000 * C₀ * A) := by positivity
      linarith
    have h7 : (2 ^ 100 + 1) * X ≤ (2 ^ 100 + 1) * Lm ^ A * (X / Real.log X ^ A) := by
      have : X = Real.log X ^ A * (X / Real.log X ^ A) := by field_simp
      calc (2 ^ 100 + 1) * X = (2 ^ 100 + 1) * (Real.log X ^ A * (X / Real.log X ^ A)) := by
            rw [← this]
        _ ≤ (2 ^ 100 + 1) * (Lm ^ A * (X / Real.log X ^ A)) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ b - a + 1 := h1
      _ ≤ (2 ^ 100 + 1) * Lm ^ A * (X / Real.log X ^ A) := h4.trans h7
      _ ≤ (2 ^ 100 + 1) * Lm ^ A * (X * (1 + (|N| / X + |M| / X ^ j)) ^ (-(min c₀ 1)) *
          Real.log X ^ (1000 * C₀ * A) + X / Real.log X ^ A) :=
        mul_le_mul_of_nonneg_left h6 hC₁
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ hT
        linarith
end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov.Defs (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's exponential sum estimate: shared definitions and interfaces

This file fixes the vocabulary of the formalization of Iwaniec–Kowalski, Theorem 8.25
(Lemma 4.1 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen), proved in `Vinogradov*.lean`.

* `vinoE` is `e(x) = exp (2 π i x)`.
* `vinoCount ℓ k P σ` counts the solutions `y, z ∈ [1, P]^ℓ` of the system
  `∑ y_h^j - ∑ z_h^j = σ_j` (`1 ≤ j ≤ k`); `vinoJ ℓ k P = J_{ℓ,k}(P)` is the case `σ = 0`
  (IK (8.73)).
* `vinoD α X` is the sum `∑_{|s| ≤ X} |∑_{1 ≤ t ≤ X} e(α s t)|` of IK Step VI.
* The `Prop`s `VinoPadic`, `VinoMVT`, `VinoHolder`, `VinoDBound` are the four ingredients of
  the proof (IK Corollary 8.23, Theorem 8.21, (8.76), (8.88)), each proved in its own file.
-/

namespace Singmaster

open Finset
open scoped Real

/-- `e(x) = exp (2 π i x)`. -/
noncomputable def vinoE (x : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * x)

theorem norm_vinoE (x : ℝ) : ‖vinoE x‖ = 1 := by
  rw [vinoE, show 2 * (π : ℂ) * Complex.I * x = ((2 * π * x : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_vinoE_sub_le (x y : ℝ) : ‖vinoE x - vinoE y‖ ≤ 2 * π * |x - y| := by
  have h : vinoE x - vinoE y = vinoE y * (Complex.exp (Complex.I * ((2 * π * (x - y) : ℝ) : ℂ))
      - 1) := by
    rw [mul_sub, mul_one, vinoE, vinoE, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [h, norm_mul, norm_vinoE, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

theorem vinoE_add (x y : ℝ) : vinoE (x + y) = vinoE x * vinoE y := by
  rw [vinoE, vinoE, vinoE, ← Complex.exp_add]
  congr 1
  push_cast; ring

theorem vinoE_zero : vinoE 0 = 1 := by simp [vinoE]

theorem vinoE_neg (x : ℝ) : vinoE (-x) = (starRingEnd ℂ) (vinoE x) := by
  rw [vinoE, vinoE, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofReal,
    map_ofNat]
  push_cast
  ring

theorem vinoE_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    vinoE (∑ i ∈ s, f i) = ∏ i ∈ s, vinoE (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vinoE_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, vinoE_add, ih]

/-- The box `[1, P]^ℓ` of `ℓ`-tuples of positive integers. -/
def vinoBox (ℓ P : ℕ) : Finset (Fin ℓ → ℕ) := Fintype.piFinset fun _ => Icc 1 P

/-- The power sum `∑_h y_h ^ j`. -/
def vinoPow (ℓ : ℕ) (y : Fin ℓ → ℕ) (j : ℕ) : ℕ := ∑ h, y h ^ j

open scoped Classical in
/-- The number of `(y, z) ∈ [1, P]^ℓ × [1, P]^ℓ` with `∑ y_h^j - ∑ z_h^j = σ j` for
`1 ≤ j ≤ k`. -/
noncomputable def vinoCount (ℓ k P : ℕ) (σ : ℕ → ℤ) : ℕ :=
  ((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter fun p =>
    ∀ j ∈ Icc 1 k, (vinoPow ℓ p.1 j : ℤ) - vinoPow ℓ p.2 j = σ j).card

/-- `J_{ℓ,k}(P)`: the number of solutions of the system (8.73) of IK, i.e.
`y_1^j + … + y_ℓ^j = z_1^j + … + z_ℓ^j` for `1 ≤ j ≤ k`, in integers `1 ≤ y_h, z_h ≤ P`. -/
noncomputable def vinoJ (ℓ k P : ℕ) : ℕ := vinoCount ℓ k P fun _ => 0

/-- `∑_{|s| ≤ X} |∑_{1 ≤ t ≤ X} e(α s t)|` (IK, Step VI). -/
noncomputable def vinoD (α : ℝ) (X : ℕ) : ℝ :=
  ∑ s ∈ Icc (-(X : ℤ)) X, ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (α * s * t)‖

open scoped Classical in
/-- The set of `x : Fin (k + k) → ℤ` with entries in `(X, X + P]` such that the first `k` entries
are pairwise distinct modulo `p` and `∑_{h<k} (x_h^m - x_{k+h}^m) ≡ 0 (mod p^m)` for
`1 ≤ m ≤ k` (IK (8.82)). -/
noncomputable def vinoPadicSet (k p P : ℕ) (X : ℤ) : Finset (Fin (k + k) → ℤ) :=
  (Fintype.piFinset fun _ : Fin (k + k) => Ioc X (X + P)).filter fun x =>
    (∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ x (Fin.castAdd k h₁) - x (Fin.castAdd k h₂)) ∧
    ∀ m ∈ Icc 1 k, (p : ℤ) ^ m ∣
      ∑ h : Fin k, (x (Fin.castAdd k h) ^ m - x (Fin.natAdd k h) ^ m)

/-- **IK Corollary 8.23** (the `p`-adic count): for a prime `p > k`,
`U_{k,p}(P) ≤ k! (p^k + P)^k P^k p^{-k(k+1)/2}`. -/
def VinoPadic : Prop :=
  ∀ (k p P : ℕ) (X : ℤ), p.Prime → k < p →
    ((vinoPadicSet k p P X).card : ℝ) ≤
      (k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k / (p : ℝ) ^ (k * (k + 1) / 2)

/-- **IK Theorem 8.21** (Vinogradov's mean value theorem, classical form, with absolute
constants `C₁, C₂` in place of IK's `2^4` and `1`): for `k ≥ 2`, `m ≥ 1`, `ℓ ≥ k (k + m)` and
`P ≥ k ^ (C₂ k (1 - 1/k)^(-m))`,
`J_{ℓ,k}(P) ≤ C₁^(ℓ m) P^(2ℓ - k(k+1)/2 + (k(k+1)/2) (1 - 1/k)^m)`. -/
def VinoMVT : Prop :=
  ∃ C₁ C₂ : ℝ, 1 ≤ C₁ ∧ 1 ≤ C₂ ∧ ∀ k m ℓ P : ℕ, 2 ≤ k → 1 ≤ m → k * (k + m) ≤ ℓ →
    (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P →
    (vinoJ ℓ k P : ℝ) ≤ C₁ ^ (ℓ * m) *
      (P : ℝ) ^ ((2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * (1 - 1 / (k : ℝ)) ^ m)

/-- **IK (8.76)** (Vinogradov's Hölder step, with the linear sums left as `vinoD`):
for `S = ∑_{x,y ≤ P} e(F(xy))`, `F(q) = ∑_{j ≤ k} α_j q^j`,
`|S|^(2ℓ²) ≤ P^(4ℓ(ℓ-1)) J_{ℓ,k}(P)² ∏_{h=1}^k vinoD (α_h) (ℓ P^h)`. -/
def VinoHolder : Prop :=
  ∀ (k ℓ P : ℕ) (α : ℕ → ℝ), 1 ≤ ℓ → 1 ≤ P →
    ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
        vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ^ (2 * ℓ ^ 2) ≤
      (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (vinoJ ℓ k P : ℝ) ^ 2 *
        ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h)

/-- **IK Step VI** (the linear sums): `vinoD α X ≤ 3 X²` trivially and
`vinoD α X ≤ C (|α| X² + |α|⁻¹) log (3 X)` (IK (8.88)). -/
def VinoDBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (α : ℝ) (X : ℕ), α ≠ 0 → 1 ≤ X →
    vinoD α X ≤ 3 * (X : ℝ) ^ 2 ∧
      vinoD α X ≤ C * (|α| * (X : ℝ) ^ 2 + |α|⁻¹) * Real.log (3 * X)

/-- The vector `(∑ y_h^1, …, ∑ y_h^k)` of the first `k` power sums. -/
def vinoPhi (ℓ k : ℕ) (y : Fin ℓ → ℕ) : Fin k → ℤ := fun j => (vinoPow ℓ y (j + 1) : ℤ)

open scoped Classical in
/-- The number of `y ∈ [1, P]^ℓ` whose power-sum vector is `μ` (the function `ν` of IK,
Step III). -/
noncomputable def vinoNu (ℓ k P : ℕ) (μ : Fin k → ℤ) : ℕ :=
  ((vinoBox ℓ P).filter fun y => vinoPhi ℓ k y = μ).card

theorem vinoCount_eq_sum (ℓ k P : ℕ) (σ : ℕ → ℤ) :
    vinoCount ℓ k P σ = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k),
      vinoNu ℓ k P μ * vinoNu ℓ k P (μ - fun j : Fin k => σ (j + 1)) := by
  classical
  have hcond : ∀ y z : Fin ℓ → ℕ, (∀ j ∈ Icc 1 k, (vinoPow ℓ y j : ℤ) - vinoPow ℓ z j = σ j) ↔
      vinoPhi ℓ k z = vinoPhi ℓ k y - fun j : Fin k => σ (j + 1) := by
    intro y z
    constructor
    · intro h
      funext i
      have := h (i + 1) (by rw [Finset.mem_Icc]; omega)
      simp only [vinoPhi, Pi.sub_apply]
      omega
    · intro h j hj
      rw [Finset.mem_Icc] at hj
      have := congrFun h ⟨j - 1, by omega⟩
      simp only [vinoPhi, Pi.sub_apply] at this
      have e : j - 1 + 1 = j := by omega
      rw [e] at this
      omega
  unfold vinoCount
  rw [Finset.card_filter, Finset.sum_product]
  have h1 : ∀ y ∈ vinoBox ℓ P, (∑ z ∈ vinoBox ℓ P,
      if (∀ j ∈ Icc 1 k, (vinoPow ℓ (y, z).1 j : ℤ) - vinoPow ℓ (y, z).2 j = σ j) then 1 else 0)
      = vinoNu ℓ k P (vinoPhi ℓ k y - fun j : Fin k => σ (j + 1)) := by
    intro y _
    rw [vinoNu, Finset.card_filter]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hcond]
  rw [Finset.sum_congr rfl h1,
    Finset.sum_comp (s := vinoBox ℓ P) (fun μ => vinoNu ℓ k P (μ - fun j : Fin k => σ (j + 1)))
      (vinoPhi ℓ k)]
  simp only [smul_eq_mul]
  rfl

/-- **IK (8.75)**: the number of solutions of the inhomogeneous system is at most the number of
solutions of the homogeneous one. -/
theorem vinoCount_le_vinoJ (ℓ k P : ℕ) (σ : ℕ → ℤ) : vinoCount ℓ k P σ ≤ vinoJ ℓ k P := by
  classical
  set T := (vinoBox ℓ P).image (vinoPhi ℓ k) with hT
  set τ : Fin k → ℤ := fun j => σ (j + 1) with hτ
  have hJ : vinoJ ℓ k P = ∑ μ ∈ T, vinoNu ℓ k P μ ^ 2 := by
    rw [vinoJ, vinoCount_eq_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : (μ - fun _ : Fin k => (0 : ℤ)) = μ := by funext; simp
    rw [this, sq]
  rw [hJ, vinoCount_eq_sum]
  set M := vinoNu ℓ k P with hM
  have hzero : ∀ ν, ν ∉ T → M ν = 0 := by
    intro ν hν
    rw [hM, vinoNu, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y hy h
    exact hν (Finset.mem_image.2 ⟨y, hy, h⟩)
  have hb : ∑ μ ∈ T, M (μ - τ) ^ 2 ≤ ∑ μ ∈ T, M μ ^ 2 := by
    have : ∑ μ ∈ T, M (μ - τ) ^ 2 = ∑ ν ∈ T.image (fun μ => μ - τ), M ν ^ 2 :=
      (Finset.sum_image (f := fun ν => M ν ^ 2) (s := T) (g := fun μ => μ - τ)
        (fun a _ b _ h => by simpa using h)).symm
    rw [this]
    refine Finset.sum_le_sum_of_ne_zero fun ν _ hne => ?_
    by_contra hν
    exact hne (by rw [hzero ν hν]; rfl)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq T M (fun μ => M (μ - τ))
  have h2 : (∑ μ ∈ T, M μ * M (μ - τ)) ^ 2 ≤ (∑ μ ∈ T, M μ ^ 2) ^ 2 :=
    hcs.trans (by rw [sq (∑ μ ∈ T, M μ ^ 2)]; exact Nat.mul_le_mul_left _ hb)
  exact (Nat.pow_le_pow_iff_left (by norm_num)).1 h2

end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov.Padic (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's estimate: the `p`-adic count (IK Corollary 8.23)

We prove `vino_padic : VinoPadic`.  The argument follows Iwaniec–Kowalski, Lemma 8.22 and
Corollary 8.23, organized by induction on the number of `p`-adic digits:

* `level k p lam h` is the set of residues `x` modulo `p ^ h` (integers in `[0, p ^ h)`), pairwise
  distinct modulo `p`, with `∑ x_r ^ m ≡ lam m (mod p ^ min m h)` for `1 ≤ m ≤ k`;
* `level_one_card_le`: `|level 1| ≤ k!` (Newton's identities over `ZMod p`);
* `level_succ_card_le`: `|level (h + 1)| ≤ p ^ h |level h|` for `1 ≤ h ≤ k` (a Vandermonde system
  modulo `p` determines `k - h` of the new digits);
* `card_padicSet_le`: fibre count over the last `k` coordinates.
-/

namespace Singmaster
namespace VinoPadic

open Finset

section Newton

variable {F : Type*} [Field F] {k : ℕ}

/-- The `n`-th elementary symmetric function of the entries of `x`. -/
noncomputable def esy (x : Fin k → F) (n : ℕ) : F :=
  MvPolynomial.aeval x (MvPolynomial.esymm (Fin k) F n)

lemma esy_eq (x : Fin k → F) (n : ℕ) : esy x n = (univ.val.map x).esymm n :=
  MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin k) F n x

lemma newton_eval (x : Fin k → F) (n : ℕ) :
    (n : F) * esy x n = (-1) ^ (n + 1) *
      ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy x a.1 * ∑ r, x r ^ a.2 := by
  have := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin k) F n)
  simpa [esy, MvPolynomial.psum, map_sum] using this

lemma esy_eq_of_psum {x y : Fin k → F} (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (h : ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = ∑ r, y r ^ m) :
    ∀ n, n ≤ k → esy x n = esy y n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [esy]
    · have hm := hk n (by rw [mem_Icc]; omega)
      have hx := newton_eval x n
      have hy := newton_eval y n
      have hsum : ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy x a.1 * ∑ r, x r ^ a.2 =
          ∑ a ∈ antidiagonal n with a.1 < n, (-1) ^ a.1 * esy y a.1 * ∑ r, y r ^ a.2 := by
        refine sum_congr rfl fun a ha => ?_
        rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
        have h1 : a.2 ∈ Icc 1 k := by rw [mem_Icc]; omega
        rw [ih a.1 ha.2 (by omega), h a.2 h1]
      have : (n : F) * esy x n = (n : F) * esy y n := by rw [hx, hy, hsum]
      exact mul_left_cancel₀ hm this

lemma multiset_eq_of_psum {x y : Fin k → F} (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (h : ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = ∑ r, y r ^ m) :
    univ.val.map x = univ.val.map y := by
  have hpoly : ((univ.val.map x).map fun a => Polynomial.X - Polynomial.C a).prod =
      ((univ.val.map y).map fun a => Polynomial.X - Polynomial.C a).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin]
    refine sum_congr rfl fun j hj => ?_
    rw [← esy_eq, ← esy_eq, esy_eq_of_psum hk h j (by rw [mem_range] at hj; omega)]
  have := congrArg Polynomial.roots hpoly
  rwa [Polynomial.roots_multiset_prod_X_sub_C, Polynomial.roots_multiset_prod_X_sub_C] at this

omit [Field F] in
lemma exists_perm_of_multiset_eq {F : Type*} {x y : Fin k → F}
    (hx : Function.Injective x) (h : univ.val.map x = univ.val.map y) :
    ∃ σ : Equiv.Perm (Fin k), x = y ∘ σ := by
  classical
  have hmem : ∀ i, ∃ j, y j = x i := by
    intro i
    have : x i ∈ univ.val.map y := by rw [← h]; exact Multiset.mem_map_of_mem _ (mem_univ i)
    obtain ⟨j, -, hj⟩ := Multiset.mem_map.1 this
    exact ⟨j, hj⟩
  choose g hg using hmem
  have hginj : Function.Injective g := fun a b hab => hx (by rw [← hg a, ← hg b, hab])
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj),
    funext fun i => (hg i).symm⟩

/-- Distinct tuples over a field of characteristic `> k` with prescribed power sums
`1..k` number at most `k!`. -/
lemma card_injective_psum_le (hk : ∀ m ∈ Icc 1 k, (m : F) ≠ 0)
    (c : ℕ → F) (S : Finset (Fin k → F))
    (hS : ∀ x ∈ S, Function.Injective x ∧ ∀ m ∈ Icc 1 k, ∑ r, x r ^ m = c m) :
    S.card ≤ k.factorial := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  · refine le_trans (card_le_card (t := univ.image fun σ : Equiv.Perm (Fin k) => x₀ ∘ σ) ?_) ?_
    · intro x hx
      obtain ⟨σ, hσ⟩ := exists_perm_of_multiset_eq (hS x hx).1
        (multiset_eq_of_psum (x := x) (y := x₀) hk fun m hm => by
          rw [(hS x hx).2 m hm, (hS x₀ hx₀).2 m hm])
      exact mem_image.2 ⟨σ, mem_univ _, hσ.symm⟩
    · refine (card_image_le).trans ?_
      simp [Fintype.card_perm]

end Newton

section Levels

variable {k : ℕ}

open scoped Classical in
/-- The level-`h` solution set: residues modulo `p ^ h` (as integers in `[0, p ^ h)`), pairwise
distinct modulo `p`, with `∑ x_r ^ m ≡ lam m (mod p ^ min m h)` for `1 ≤ m ≤ k`. -/
noncomputable def level (k p : ℕ) (lam : ℕ → ℤ) (h : ℕ) : Finset (Fin k → ℤ) :=
  (Fintype.piFinset fun _ : Fin k => Ico (0 : ℤ) ((p : ℤ) ^ h)).filter fun x =>
    (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s) ∧
    ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m

lemma mem_level {p : ℕ} {lam : ℕ → ℤ} {h : ℕ} {x : Fin k → ℤ} :
    x ∈ level k p lam h ↔ (∀ r, 0 ≤ x r ∧ x r < (p : ℤ) ^ h) ∧
      (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s) ∧
      ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m := by
  simp [level, Fintype.mem_piFinset]

lemma intCast_eq_of_dvd {p : ℕ} {a b : ℤ} (h : (p : ℤ) ∣ a - b) :
    (a : ZMod p) = (b : ZMod p) := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact h

lemma dvd_of_intCast_eq {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    (p : ℤ) ∣ a - b := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, h, sub_self]

lemma eq_of_intCast_eq {p : ℕ} {a b : ℤ} (ha0 : 0 ≤ a) (ha : a < p) (hb0 : 0 ≤ b) (hb : b < p)
    (h : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have h1 := dvd_of_intCast_eq h
  obtain ⟨c, hc⟩ := h1
  have hp : (0 : ℤ) < p := by omega
  have : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hl | hg
    · nlinarith
    · nlinarith
  rw [this] at hc
  linarith

lemma level_one_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (lam : ℕ → ℤ) :
    (level k p lam 1).card ≤ k.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  let f : (Fin k → ℤ) → (Fin k → ZMod p) := fun x r => (x r : ZMod p)
  have hf : Set.InjOn f (level k p lam 1 : Set (Fin k → ℤ)) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_level] at hx hy
    funext r
    exact eq_of_intCast_eq (hx.1 r).1 (by simpa using (hx.1 r).2) (hy.1 r).1
      (by simpa using (hy.1 r).2) (congrFun hxy r)
  rw [← card_image_of_injOn hf]
  refine card_injective_psum_le (c := fun m => (lam m : ZMod p)) ?_ _ ?_
  · intro m hm hm0
    rw [mem_Icc] at hm
    rw [ZMod.natCast_eq_zero_iff] at hm0
    have := Nat.le_of_dvd (by omega) hm0
    omega
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    rw [mem_level] at hx
    refine ⟨fun r s hrs => ?_, fun m hm => ?_⟩
    · by_contra hne
      exact hx.2.1 r s (fun h => hne (by rw [h]))
        (by simpa using dvd_of_intCast_eq (p := p) hrs)
    · have := hx.2.2 m hm
      have hmin : min m 1 = 1 := by rw [mem_Icc] at hm; omega
      rw [hmin, pow_one] at this
      have := intCast_eq_of_dvd this
      push_cast at this
      exact this

end Levels

section Linear

variable {k : ℕ}

/-- A Vandermonde system with distinct nodes has only the trivial solution. -/
lemma eq_zero_of_vandermonde {F : Type*} [Field F] {ι : Type*} (J : Finset ι)
    (v : ι → F) (hv : Set.InjOn v J) (w : ι → F)
    (hw : ∀ i < J.card, ∑ r ∈ J, w r * v r ^ i = 0) : ∀ r ∈ J, w r = 0 := by
  classical
  intro r hr
  set q := Lagrange.basis J v r with hq
  have hdeg : q.natDegree < J.card := by
    rw [hq, Lagrange.natDegree_basis hv hr]
    have := card_pos.2 ⟨r, hr⟩
    omega
  have h1 : ∑ s ∈ J, w s * q.eval (v s) = 0 := by
    simp_rw [Polynomial.eval_eq_sum_range' hdeg, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun i hi => ?_
    calc ∑ s ∈ J, w s * (q.coeff i * v s ^ i) = q.coeff i * ∑ s ∈ J, w s * v s ^ i := by
          rw [mul_sum]; exact sum_congr rfl fun s _ => by ring
      _ = 0 := by rw [hw i (mem_range.1 hi), mul_zero]
  rw [sum_eq_single r] at h1
  · simpa [hq, Lagrange.eval_basis_self hv hr] using h1
  · intro s hs hsr
    rw [hq, Lagrange.eval_basis_of_ne hsr.symm hs, mul_zero]
  · intro h; exact absurd hr h

lemma sq_dvd_pow_error (p h : ℕ) (m : ℕ) (a u : ℤ) :
    (p : ℤ) ^ (2 * h) ∣ (a + p ^ h * u) ^ m - a ^ (m - 1) * (p ^ h * u) * m - a ^ m := by
  have := sq_dvd_add_pow_sub_sub ((p : ℤ) ^ h * u) a m
  refine dvd_trans ?_ this
  rw [mul_pow, ← pow_mul, mul_comm h 2]
  exact dvd_mul_right _ _

lemma key_dvd {k : ℕ} (p h : ℕ) (hp : 0 < p) (h1 : 1 ≤ h) (m : ℕ) (y t t' : Fin k → ℤ)
    (hdiv : (p : ℤ) ^ (h + 1) ∣
      ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m - ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m) :
    (p : ℤ) ∣ m * ∑ r, y r ^ (m - 1) * (t r - t' r) := by
  set g : ℤ → Fin k → ℤ := fun u r =>
    (y r + (p : ℤ) ^ h * u) ^ m - y r ^ (m - 1) * ((p : ℤ) ^ h * u) * m - y r ^ m with hg
  have hD : (p : ℤ) ^ (h + 1) ∣ ∑ r, (g (t r) r - g (t' r) r) := by
    refine dvd_sum fun r _ => ?_
    refine dvd_sub ?_ ?_ <;>
    exact dvd_trans (pow_dvd_pow _ (by omega)) (sq_dvd_pow_error p h m _ _)
  have heq : ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m - ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m =
      (p : ℤ) ^ h * (m * ∑ r, y r ^ (m - 1) * (t r - t' r)) + ∑ r, (g (t r) r - g (t' r) r) := by
    rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    simp only [hg]
    ring
  rw [heq] at hdiv
  have h2 : (p : ℤ) ^ (h + 1) ∣ (p : ℤ) ^ h * (m * ∑ r, y r ^ (m - 1) * (t r - t' r)) := by
    have := dvd_sub hdiv hD
    simpa using this
  rw [pow_succ] at h2
  exact (mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp.ne'))).1 h2

lemma fiber_inj {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ}
    {y : Fin k → ℤ} (hy : y ∈ level k p lam h) (J : Finset (Fin k))
    (hJ : ∀ r ∈ J, ¬ (p : ℤ) ∣ y r) (hJk : h + J.card ≤ k) {x x' : Fin k → ℤ}
    (hx : x ∈ level k p lam (h + 1)) (hx' : x' ∈ level k p lam (h + 1))
    (hxy : ∀ r, x r % (p : ℤ) ^ h = y r) (hxy' : ∀ r, x' r % (p : ℤ) ^ h = y r)
    (hI : ∀ r, r ∉ J → x r / (p : ℤ) ^ h = x' r / (p : ℤ) ^ h) : x = x' := by
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos hp0 h
  rw [mem_level] at hx hx' hy
  have hxr : ∀ z : Fin k → ℤ, (∀ r, z r % (p : ℤ) ^ h = y r) →
      ∀ r, z r = y r + (p : ℤ) ^ h * (z r / (p : ℤ) ^ h) := by
    intro z hz r
    have := Int.emod_add_mul_ediv (z r) ((p : ℤ) ^ h)
    rw [hz r] at this
    exact this.symm
  have htb : ∀ z : Fin k → ℤ, (∀ r, 0 ≤ z r ∧ z r < (p : ℤ) ^ (h + 1)) →
      ∀ r, 0 ≤ z r / (p : ℤ) ^ h ∧ z r / (p : ℤ) ^ h < p := by
    intro z hz r
    refine ⟨Int.ediv_nonneg (hz r).1 hq.le, Int.ediv_lt_of_lt_mul hq ?_⟩
    have := (hz r).2
    rw [pow_succ] at this
    linarith
  set t : Fin k → ℤ := fun r => x r / (p : ℤ) ^ h with ht
  set t' : Fin k → ℤ := fun r => x' r / (p : ℤ) ^ h with ht'
  set δ : Fin k → ZMod p := fun r => (t r : ZMod p) - (t' r : ZMod p) with hδ
  have hδ0 : ∀ r, r ∉ J → δ r = 0 := fun r hr => by simp [hδ, ht, ht', hI r hr]
  have hmain : ∀ m ∈ Icc (h + 1) k, ∑ r, ((y r : ℤ) : ZMod p) ^ (m - 1) * δ r = 0 := by
    intro m hm
    rw [mem_Icc] at hm
    have hm1 : m ∈ Icc 1 k := by rw [mem_Icc]; omega
    have hdx := hx.2.2 m hm1
    have hdx' := hx'.2.2 m hm1
    rw [min_eq_right (by omega)] at hdx hdx'
    have hdiv : (p : ℤ) ^ (h + 1) ∣ ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m -
        ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m := by
      have e1 : ∑ r, (y r + (p : ℤ) ^ h * t r) ^ m = ∑ r, x r ^ m :=
        sum_congr rfl fun r _ => by rw [← hxr x hxy r]
      have e2 : ∑ r, (y r + (p : ℤ) ^ h * t' r) ^ m = ∑ r, x' r ^ m :=
        sum_congr rfl fun r _ => by rw [← hxr x' hxy' r]
      rw [e1, e2]
      have := dvd_sub hdx hdx'
      simpa using this
    have hk := key_dvd p h hp.pos h1 m y t t' hdiv
    have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).2 hk
    push_cast at hcast
    have hm0 : (m : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    exact (mul_eq_zero.1 hcast).resolve_left hm0
  have hw : ∀ i < J.card,
      ∑ r ∈ J, (((y r : ℤ) : ZMod p) ^ h * δ r) * ((y r : ℤ) : ZMod p) ^ i = 0 := by
    intro i hi
    have := hmain (h + 1 + i) (by rw [mem_Icc]; omega)
    rw [← sum_subset (subset_univ J) (fun r _ hr => by rw [hδ0 r hr, mul_zero])] at this
    rw [← this]
    refine sum_congr rfl fun r _ => ?_
    rw [show h + 1 + i - 1 = h + i by omega, pow_add]
    ring
  have hinj : Set.InjOn (fun r : Fin k => ((y r : ℤ) : ZMod p)) J := by
    intro r hr s hs hrs
    by_contra hne
    exact hy.2.1 r s hne (dvd_of_intCast_eq hrs)
  have hzero := eq_zero_of_vandermonde J _ hinj _ hw
  funext r
  by_cases hr : r ∈ J
  · have hyr : ((y r : ℤ) : ZMod p) ≠ 0 := fun h0 =>
      hJ r hr (by simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0)
    have := hzero r hr
    have hd : δ r = 0 := (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hyr)
    have htr := htb x hx.1 r
    have htr' := htb x' hx'.1 r
    have : t r = t' r := eq_of_intCast_eq htr.1 (by simpa using htr.2) htr'.1
      (by simpa using htr'.2) (sub_eq_zero.1 hd)
    rw [hxr x hxy r, hxr x' hxy' r]
    change y r + (p : ℤ) ^ h * t r = y r + (p : ℤ) ^ h * t' r
    rw [this]
  · rw [hxr x hxy r, hxr x' hxy' r]
    change y r + (p : ℤ) ^ h * t r = y r + (p : ℤ) ^ h * t' r
    rw [show t r = t' r from hI r hr]

end Linear

section Step

variable {k : ℕ}

lemma sum_pow_emod_dvd {d q lam : ℤ} (hd : d ∣ q) (x : Fin k → ℤ) (m : ℕ)
    (h : d ∣ ∑ r, x r ^ m - lam) : d ∣ ∑ r, (x r % q) ^ m - lam := by
  have h1 : d ∣ ∑ r, (x r ^ m - (x r % q) ^ m) := by
    refine dvd_sum fun r _ => dvd_trans hd ?_
    exact ((Int.mod_modEq (x r) q).pow m).dvd
  have hh := dvd_sub h h1
  rw [sum_sub_distrib] at hh
  have heq : ((∑ r, x r ^ m) - lam) - ((∑ r, x r ^ m) - (∑ r, (x r % q) ^ m)) =
      (∑ r, (x r % q) ^ m) - lam := by ring
  rw [heq] at hh
  exact hh

lemma emod_mem_level' {p : ℕ} (hp : 0 < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ} {x : Fin k → ℤ}
    (hd : ∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ x r - x s)
    (hc : ∀ m ∈ Icc 1 k, (p : ℤ) ^ (min m h) ∣ ∑ r, x r ^ m - lam m) :
    (fun r => x r % (p : ℤ) ^ h) ∈ level k p lam h := by
  rw [mem_level]
  have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos (by exact_mod_cast hp) h
  have hpq : (p : ℤ) ∣ (p : ℤ) ^ h := dvd_pow_self _ (by omega)
  refine ⟨fun r => ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩, fun r s hrs hdd => ?_,
    fun m hm => ?_⟩
  · refine hd r s hrs ?_
    have h1 : (p : ℤ) ∣ x r - x r % (p : ℤ) ^ h :=
      hpq.trans ⟨x r / (p : ℤ) ^ h, by have := Int.emod_add_mul_ediv (x r) ((p : ℤ) ^ h); linarith⟩
    have h2 : (p : ℤ) ∣ x s - x s % (p : ℤ) ^ h :=
      hpq.trans ⟨x s / (p : ℤ) ^ h, by have := Int.emod_add_mul_ediv (x s) ((p : ℤ) ^ h); linarith⟩
    have hh := dvd_add (dvd_sub h1 h2) hdd
    have heq : ((x r - x r % (p : ℤ) ^ h) - (x s - x s % (p : ℤ) ^ h)) +
        (x r % (p : ℤ) ^ h - x s % (p : ℤ) ^ h) = x r - x s := by ring
    rw [heq] at hh
    exact hh
  · exact sum_pow_emod_dvd (q := (p : ℤ) ^ h) (pow_dvd_pow _ (min_le_right _ _)) x m (hc m hm)

lemma emod_mem_level {p : ℕ} (hp : 0 < p) {h : ℕ} (h1 : 1 ≤ h) {lam : ℕ → ℤ} {x : Fin k → ℤ}
    (hx : x ∈ level k p lam (h + 1)) : (fun r => x r % (p : ℤ) ^ h) ∈ level k p lam h := by
  rw [mem_level] at hx
  exact emod_mem_level' hp h1 hx.2.1 fun m hm =>
    dvd_trans (pow_dvd_pow _ (min_le_min_left _ (Nat.le_succ h))) (hx.2.2 m hm)

lemma exists_free_set {p : ℕ} {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k) {lam : ℕ → ℤ}
    {y : Fin k → ℤ} (hy : y ∈ level k p lam h) :
    ∃ J : Finset (Fin k), (∀ r ∈ J, ¬ (p : ℤ) ∣ y r) ∧ J.card = k - h := by
  classical
  rw [mem_level] at hy
  set Z := univ.filter fun r : Fin k => (p : ℤ) ∣ y r with hZ
  have hZ1 : Z.card ≤ 1 := by
    refine card_le_one.2 fun r hr s hs => ?_
    rw [hZ, mem_filter] at hr hs
    by_contra hne
    exact hy.2.1 r s hne (dvd_sub hr.2 hs.2)
  have hN : (univ.filter fun r : Fin k => ¬ (p : ℤ) ∣ y r).card + Z.card = k := by
    rw [hZ, add_comm, Finset.card_filter_add_card_filter_not]
    simp
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq (s := univ.filter fun r : Fin k =>
    ¬ (p : ℤ) ∣ y r) (n := k - h) (by omega)
  exact ⟨J, fun r hr => (mem_filter.1 (hJ hr)).2, hJc⟩

open scoped Classical in
lemma fiber_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k)
    {lam : ℕ → ℤ} {y : Fin k → ℤ} (hy : y ∈ level k p lam h) :
    ((level k p lam (h + 1)).filter fun x => (fun r => x r % (p : ℤ) ^ h) = y).card ≤ p ^ h := by
  obtain ⟨J, hJ, hJc⟩ := exists_free_set h1 hhk hy
  let φ : (Fin k → ℤ) → (Fin k → ℤ) := fun x r => if r ∈ J then 0 else x r / (p : ℤ) ^ h
  let T : Finset (Fin k → ℤ) :=
    Fintype.piFinset fun r => if r ∈ J then {0} else Ico (0 : ℤ) p
  have hT : T.card = p ^ h := by
    rw [Fintype.card_piFinset]
    have : ∀ r : Fin k, (if r ∈ J then ({0} : Finset ℤ) else Ico (0 : ℤ) p).card =
        if r ∈ J then 1 else p := by
      intro r
      split_ifs <;> simp
    simp_rw [this]
    rw [Finset.prod_ite]
    simp only [prod_const_one, one_mul, prod_const]
    rw [filter_not, card_sdiff_of_subset (subset_univ _), filter_mem_eq_inter, univ_inter]
    simp [hJc]
    congr 1
    omega
  rw [← hT]
  refine card_le_card_of_injOn φ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, mem_filter] at hx
    have hx1 := hx.1
    rw [mem_level] at hx1
    have hq : (0 : ℤ) < (p : ℤ) ^ h := pow_pos (by exact_mod_cast hp.pos) h
    simp only [T, φ, Finset.mem_coe, Fintype.mem_piFinset]
    intro r
    split_ifs with hr
    · simp
    · have h0 := (hx1.1 r)
      rw [mem_Ico]
      refine ⟨Int.ediv_nonneg h0.1 hq.le, Int.ediv_lt_of_lt_mul hq ?_⟩
      have := h0.2
      rw [pow_succ] at this
      linarith
  · intro x hx x' hx' hφ
    rw [Finset.mem_coe, mem_filter] at hx hx'
    refine fiber_inj hp hkp h1 hy J hJ (by omega) hx.1 hx'.1 (fun r => ?_) (fun r => ?_)
      (fun r hr => ?_)
    · exact congrFun hx.2 r
    · exact congrFun hx'.2 r
    · have := congrFun hφ r
      simpa [φ, hr] using this

lemma level_succ_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) {h : ℕ} (h1 : 1 ≤ h) (hhk : h ≤ k)
    (lam : ℕ → ℤ) :
    (level k p lam (h + 1)).card ≤ p ^ h * (level k p lam h).card := by
  classical
  refine card_le_mul_card_image_of_maps_to (f := fun x r => x r % (p : ℤ) ^ h) ?_ _ ?_
  · intro x hx
    exact emod_mem_level hp.pos h1 hx
  · intro y hy
    convert fiber_card_le hp hkp h1 hhk hy

end Step

section Final

variable {k : ℕ}

lemma level_card_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (lam : ℕ → ℤ) {h : ℕ} (h1 : 1 ≤ h)
    (hhk : h ≤ k) : (level k p lam h).card ≤ k.factorial * p ^ (∑ i ∈ range h, i) := by
  induction h, h1 using Nat.le_induction with
  | base => simpa using level_one_card_le hp hkp lam
  | succ h h1 ih =>
    have := level_succ_card_le hp hkp h1 (by omega) lam
    have ih' := ih (by omega)
    calc (level k p lam (h + 1)).card ≤ p ^ h * (level k p lam h).card := this
      _ ≤ p ^ h * (k.factorial * p ^ (∑ i ∈ range h, i)) := Nat.mul_le_mul_left _ ih'
      _ = k.factorial * p ^ (∑ i ∈ range (h + 1), i) := by
        rw [sum_range_succ, pow_add]; ring

lemma card_le_card_mul_real {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) {n : ℝ}
    (hn : ∀ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ n) :
    (s.card : ℝ) ≤ t.card * n := by
  rw [card_eq_sum_card_fiberwise hf]
  push_cast
  calc ∑ b ∈ t, ((s.filter fun a => f a = b).card : ℝ) ≤ ∑ _b ∈ t, n := sum_le_sum hn
    _ = t.card * n := by simp

lemma card_filter_modEq_le (X : ℤ) (P : ℕ) {q : ℤ} (hq : 0 < q) (v : ℤ) :
    (((Ioc X (X + P)).filter fun u => u ≡ v [ZMOD q]).card : ℝ) ≤ (P : ℝ) / q + 1 := by
  have h := Int.Ioc_filter_modEq_card (a := X) (b := X + P) hq v
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have h1 := Int.floor_le (((X + P : ℤ) - v : ℚ) / q)
  have h2 := Int.lt_floor_add_one (((X : ℤ) - v : ℚ) / q)
  have h3 : ((X + P : ℤ) - v : ℚ) / q = ((X : ℤ) - v : ℚ) / q + (P : ℚ) / q := by
    push_cast; ring
  have h4 : ((max (⌊(((X + P : ℤ) : ℚ) - v) / (q : ℚ)⌋ -
      ⌊(((X : ℤ) : ℚ) - v) / (q : ℚ)⌋) 0 : ℤ) : ℚ) ≤ (P : ℚ) / q + 1 := by
    rcases max_cases (⌊(((X + P : ℤ) : ℚ) - v) / (q : ℚ)⌋ -
      ⌊(((X : ℤ) : ℚ) - v) / (q : ℚ)⌋) 0 with ⟨h5, _⟩ | ⟨h5, _⟩
    · rw [h5]; push_cast; push_cast at h1 h3; linarith
    · rw [h5]; push_cast; positivity
  rw [← h] at h4
  have h6 : (((Ioc X (X + P)).filter fun u => u ≡ v [ZMOD q]).card : ℚ) ≤ (P : ℚ) / q + 1 := by
    exact_mod_cast h4
  have h7 := (Rat.cast_le (K := ℝ)).2 h6
  push_cast at h7
  exact h7

end Final

section Main

variable {k : ℕ}

lemma card_padicSet_le {p : ℕ} (hp : p.Prime) (hkp : k < p) (hk1 : 1 ≤ k) (P : ℕ) (X : ℤ) :
    ((vinoPadicSet k p P X).card : ℝ) ≤ (P : ℝ) ^ k *
      ((k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) := by
  classical
  have hq : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  let B : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => Ioc X (X + P)
  let ψ1 : (Fin (k + k) → ℤ) → (Fin k → ℤ) := fun x r => x (Fin.castAdd k r)
  let ψ2 : (Fin (k + k) → ℤ) → (Fin k → ℤ) := fun x r => x (Fin.natAdd k r)
  have hmemS : ∀ x ∈ vinoPadicSet k p P X, (∀ i, x i ∈ Ioc X (X + P)) ∧
      (∀ r s : Fin k, r ≠ s → ¬ (p : ℤ) ∣ ψ1 x r - ψ1 x s) ∧
      ∀ m ∈ Icc 1 k, (p : ℤ) ^ m ∣ ∑ r, ψ1 x r ^ m - ∑ r, ψ2 x r ^ m := by
    intro x hx
    simp only [vinoPadicSet, mem_filter, Fintype.mem_piFinset] at hx
    refine ⟨hx.1, hx.2.1, fun m hm => ?_⟩
    have := hx.2.2 m hm
    rwa [sum_sub_distrib] at this
  have hB : B.card = P ^ k := by simp [B, Fintype.card_piFinset]
  have hbound : ((k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) *
      ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) ≥ 0 := by positivity
  have h1 : ((vinoPadicSet k p P X).card : ℝ) ≤ B.card * ((k.factorial : ℝ) *
      (p : ℝ) ^ (∑ i ∈ range k, i) * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k) := by
    refine card_le_card_mul_real (f := ψ2) (t := B) ?_ ?_
    · intro x hx
      simp only [B, Fintype.mem_piFinset]
      intro r
      exact (hmemS x hx).1 _
    · intro v hv
      have hlev : ((((vinoPadicSet k p P X).filter fun x => ψ2 x = v).card : ℕ) : ℝ) ≤
          (level k p (fun m => ∑ r, v r ^ m) k).card * ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by
        refine card_le_card_mul_real (f := fun x r => ψ1 x r % (p : ℤ) ^ k)
          (t := level k p (fun m => ∑ r, v r ^ m) k) ?_ ?_
        · intro x hx
          rw [mem_filter] at hx
          have hm := hmemS x hx.1
          refine emod_mem_level' hp.pos (by omega) hm.2.1 fun m hm' => ?_
          have := hm.2.2 m hm'
          have hv' : ψ2 x = v := hx.2
          rw [hv'] at this
          rw [mem_Icc] at hm'
          rwa [min_eq_left hm'.2]
        · intro c hc
          have hinj : ((((vinoPadicSet k p P X).filter fun x => ψ2 x = v).filter
              fun x => (fun r => ψ1 x r % (p : ℤ) ^ k) = c).card : ℕ) ≤
              (Fintype.piFinset fun r : Fin k =>
                (Ioc X (X + P)).filter fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card := by
            refine card_le_card_of_injOn ψ1 ?_ ?_
            · intro x hx
              rw [Finset.mem_coe, mem_filter, mem_filter] at hx
              rw [Finset.mem_coe, Fintype.mem_piFinset]
              intro r
              rw [mem_filter]
              refine ⟨(hmemS x hx.1.1).1 _, ?_⟩
              have := congrFun hx.2 r
              rw [← this]
              exact (Int.mod_modEq _ _).symm
            · intro x hx y hy hxy
              rw [Finset.mem_coe, mem_filter, mem_filter] at hx hy
              have hx2 : ψ2 x = ψ2 y := hx.1.2.trans hy.1.2.symm
              funext i
              induction i using Fin.addCases with
              | left r => exact congrFun hxy r
              | right r => exact congrFun hx2 r
          have hprod : ((Fintype.piFinset fun r : Fin k =>
              (Ioc X (X + P)).filter fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card : ℝ) ≤
              ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by
            rw [Fintype.card_piFinset]
            push_cast
            calc ∏ r : Fin k, (((Ioc X (X + P)).filter
                  fun u => u ≡ c r [ZMOD (p : ℤ) ^ k]).card : ℝ)
                ≤ ∏ _r : Fin k, ((P : ℝ) / (p : ℝ) ^ k + 1) := by
                  refine prod_le_prod (fun _ _ => by positivity) fun r _ => ?_
                  have := card_filter_modEq_le X P hq (c r)
                  push_cast at this
                  exact this
              _ = ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k := by simp
          exact (Nat.cast_le.2 hinj).trans hprod
      have hlc : ((level k p (fun m => ∑ r, v r ^ m) k).card : ℝ) ≤
          (k.factorial : ℝ) * (p : ℝ) ^ (∑ i ∈ range k, i) := by
        exact_mod_cast level_card_le hp hkp _ hk1 le_rfl
      calc _ ≤ _ := hlev
        _ ≤ _ := mul_le_mul_of_nonneg_right hlc (by positivity)
  rw [hB] at h1
  simpa using h1

lemma exponent_identity {k : ℕ} (hk1 : 1 ≤ k) :
    (∑ i ∈ range k, i) + k * (k + 1) / 2 = k * k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := Finset.sum_range_id_mul_two (j + 1)
  have h2 : (j + 1) * (j + 1 + 1) / 2 = ∑ i ∈ range (j + 1), i + (j + 1) := by
    rw [Finset.sum_range_id]
    have : (j + 1) * (j + 1 - 1) = (j + 1) * j := rfl
    rw [this]
    have h3 : (j + 1) * (j + 1 + 1) = (j + 1) * j + 2 * (j + 1) := by ring
    rw [h3, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  rw [h2]
  simp only [Nat.add_sub_cancel] at h1
  nlinarith

end Main
end VinoPadic

/-- **IK Corollary 8.23**: the `p`-adic count `U_{k,p}(P) ≤ k! (p^k + P)^k P^k p^{-k(k+1)/2}`. -/
theorem vino_padic : VinoPadic := by
  intro k p P X hp hkp
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · have : (vinoPadicSet 0 p P X).card ≤ 1 := by
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      simp
    have h' : ((vinoPadicSet 0 p P X).card : ℝ) ≤ 1 := by exact_mod_cast this
    simpa using h'
  · refine (VinoPadic.card_padicSet_le hp hkp hk1 P X).trans (le_of_eq ?_)
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hident := VinoPadic.exponent_identity hk1
    have hpow : (p : ℝ) ^ (k * k) =
        (p : ℝ) ^ (∑ i ∈ Finset.range k, i) * (p : ℝ) ^ (k * (k + 1) / 2) := by
      rw [← hident, pow_add]
    have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos hp0 k
    have h4 : ((P : ℝ) / (p : ℝ) ^ k + 1) ^ k = ((p : ℝ) ^ k + P) ^ k / (p : ℝ) ^ (k * k) := by
      rw [pow_mul, ← div_pow, div_add_one hpk.ne', add_comm]
    rw [h4, hpow]
    field_simp

end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov.MeanValue (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's mean value theorem from the `p`-adic count

IK Lemma 8.24 and Theorem 8.21, derived from `VinoPadic` (IK Corollary 8.23).

All Fourier analysis is done on the finite group `(ℤ/M)^k` with `M` larger than the range of the
power sums, so that orthogonality is exact (`VinoMVT.orth`).
-/

namespace Singmaster
namespace VinoMVT

open Finset

/-- `∑ y_i^j = ∑ z_i^j` for `1 ≤ j ≤ k`. -/
abbrev Sol {n : ℕ} (k : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) : Prop :=
  ∀ j ∈ Icc 1 k, vinoPow n p.1 j = vinoPow n p.2 j

/-- The number of pairs `(y, z) ∈ T × T'` with `∑ y_i^j = ∑ z_i^j` for `1 ≤ j ≤ k`. -/
def cnt {n : ℕ} (k : ℕ) (T T' : Finset (Fin n → ℕ)) : ℕ :=
  ((T ×ˢ T').filter (Sol k)).card

theorem cnt_vinoJ (n k P : ℕ) : vinoJ n k P = cnt k (vinoBox n P) (vinoBox n P) := by
  unfold vinoJ vinoCount cnt
  congr 1
  ext x
  simp only [mem_filter]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  constructor
  · intro h
    omega
  · intro h
    omega

theorem cnt_comm {n : ℕ} (k : ℕ) (T T' : Finset (Fin n → ℕ)) : cnt k T T' = cnt k T' T := by
  unfold cnt
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, fun j hj => (hp.2 j hj).symm⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨(p.2, p.1), by
      simp only [mem_filter, mem_product]
      exact ⟨⟨hp.1.2, hp.1.1⟩, fun j hj => (hp.2 j hj).symm⟩, rfl⟩

theorem cnt_mono {n : ℕ} (k : ℕ) {T₁ T₂ T₁' T₂' : Finset (Fin n → ℕ)} (h : T₁ ⊆ T₂)
    (h' : T₁' ⊆ T₂') : cnt k T₁ T₁' ≤ cnt k T₂ T₂' := by
  unfold cnt
  refine Finset.card_le_card fun p hp => ?_
  simp only [mem_filter, mem_product] at hp ⊢
  exact ⟨⟨h hp.1.1, h' hp.1.2⟩, hp.2⟩

/-- Cover of the first set by a finite union. -/
theorem cnt_biUnion_le {n : ℕ} (k : ℕ) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (X : ι → Finset (Fin n → ℕ)) (Y : κ → Finset (Fin n → ℕ)) (T T' : Finset (Fin n → ℕ))
    (hT : T ⊆ s.biUnion X) (hT' : T' ⊆ t.biUnion Y) :
    cnt k T T' ≤ ∑ a ∈ s, ∑ b ∈ t, cnt k (X a) (Y b) := by
  classical
  unfold cnt
  calc _ ≤ (((s ×ˢ t).biUnion fun ab => (X ab.1 ×ˢ Y ab.2).filter (Sol k))).card := by
        refine Finset.card_le_card fun p hp => ?_
        simp only [mem_filter, mem_product] at hp
        obtain ⟨⟨h1, h2⟩, h3⟩ := hp
        obtain ⟨a, ha, hxa⟩ := mem_biUnion.1 (hT h1)
        obtain ⟨b, hb, hyb⟩ := mem_biUnion.1 (hT' h2)
        exact mem_biUnion.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, by
          simp only [mem_filter, mem_product]
          exact ⟨⟨hxa, hyb⟩, h3⟩⟩
    _ ≤ ∑ ab ∈ s ×ˢ t, ((X ab.1 ×ˢ Y ab.2).filter (Sol k)).card := Finset.card_biUnion_le
    _ = _ := by rw [Finset.sum_product]

/-- Reindexing by a permutation. -/
def permImg {n : ℕ} (τ : Equiv.Perm (Fin n)) (T : Finset (Fin n → ℕ)) : Finset (Fin n → ℕ) :=
  T.image fun y => y ∘ τ

theorem vinoPow_comp {n : ℕ} (τ : Equiv.Perm (Fin n)) (y : Fin n → ℕ) (j : ℕ) :
    vinoPow n (y ∘ τ) j = vinoPow n y j := by
  unfold vinoPow
  exact Equiv.sum_comp τ (fun i => y i ^ j)

theorem permImg_inj {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    Function.Injective fun y : Fin n → ℕ => y ∘ τ := by
  intro y z h
  funext i
  have := congrFun h (τ.symm i)
  simpa using this

theorem cnt_permImg {n : ℕ} (k : ℕ) (τ τ' : Equiv.Perm (Fin n)) (T T' : Finset (Fin n → ℕ)) :
    cnt k (permImg τ T) (permImg τ' T') = cnt k T T' := by
  unfold cnt
  symm
  refine Finset.card_bij (fun p _ => (p.1 ∘ τ, p.2 ∘ τ')) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, permImg, mem_image] at hp ⊢
    refine ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, fun j hj => ?_⟩
    rw [vinoPow_comp, vinoPow_comp]
    exact hp.2 j hj
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (permImg_inj τ h.1) (permImg_inj τ' h.2)
  · intro p hp
    simp only [mem_filter, mem_product, permImg, mem_image] at hp
    obtain ⟨⟨⟨y, hy, hy'⟩, ⟨z, hz, hz'⟩⟩, h⟩ := hp
    refine ⟨(y, z), ?_, Prod.ext hy' hz'⟩
    obtain ⟨p1, p2⟩ := p
    simp only at hy' hz'
    subst hy' hz'
    simp only [mem_filter, mem_product]
    refine ⟨⟨hy, hz⟩, fun j hj => ?_⟩
    have := h j hj
    rwa [vinoPow_comp, vinoPow_comp] at this

/-! ### Concatenation of tuples -/

/-- All concatenations of a tuple of `T₁` with a tuple of `T₂`. -/
def appendSet {a b : ℕ} (T₁ : Finset (Fin a → ℕ)) (T₂ : Finset (Fin b → ℕ)) :
    Finset (Fin (a + b) → ℕ) :=
  (T₁ ×ˢ T₂).image fun p => Fin.append p.1 p.2

theorem append_injective (a b : ℕ) :
    Function.Injective fun p : (Fin a → ℕ) × (Fin b → ℕ) => Fin.append p.1 p.2 :=
  (Fin.appendEquiv a b).injective

theorem sum_appendSet {a b : ℕ} {β : Type*} [AddCommMonoid β] (T₁ : Finset (Fin a → ℕ))
    (T₂ : Finset (Fin b → ℕ)) (f : (Fin (a + b) → ℕ) → β) :
    ∑ y ∈ appendSet T₁ T₂, f y = ∑ x ∈ T₁, ∑ w ∈ T₂, f (Fin.append x w) := by
  unfold appendSet
  rw [Finset.sum_image (fun p _ q _ h => append_injective a b h), Finset.sum_product]

theorem mem_appendSet {a b : ℕ} {T₁ : Finset (Fin a → ℕ)} {T₂ : Finset (Fin b → ℕ)}
    {y : Fin (a + b) → ℕ} :
    y ∈ appendSet T₁ T₂ ↔
      (fun i => y (Fin.castAdd b i)) ∈ T₁ ∧ (fun i => y (Fin.natAdd a i)) ∈ T₂ := by
  unfold appendSet
  rw [mem_image]
  constructor
  · rintro ⟨⟨x, w⟩, hxw, rfl⟩
    rw [mem_product] at hxw
    simpa using hxw
  · rintro ⟨h1, h2⟩
    exact ⟨(fun i => y (Fin.castAdd b i), fun i => y (Fin.natAdd a i)), mem_product.2 ⟨h1, h2⟩,
      by simp [Fin.append_castAdd_natAdd]⟩

theorem vinoPow_append {a b : ℕ} (x : Fin a → ℕ) (w : Fin b → ℕ) (j : ℕ) :
    vinoPow (a + b) (Fin.append x w) j = vinoPow a x j + vinoPow b w j := by
  unfold vinoPow
  rw [Fin.sum_univ_add]
  simp

theorem vinoBox_add (a b P : ℕ) : vinoBox (a + b) P = appendSet (vinoBox a P) (vinoBox b P) := by
  ext y
  rw [mem_appendSet]
  simp only [vinoBox, Fintype.mem_piFinset]
  constructor
  · intro h
    exact ⟨fun i => h _, fun i => h _⟩
  · rintro ⟨h1, h2⟩ i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact h1 i
    · exact h2 i

/-! ### Fourier analysis on `(ℤ/(B+1))^k` -/

/-- `∑_{y ∈ T} e(α · (∑ y^1, …, ∑ y^k))` on the group `(ℤ/(B+1))^k`. -/
noncomputable def ftr {n : ℕ} (B k : ℕ) (T : Finset (Fin n → ℕ)) (α : Fin k → ZMod (B + 1)) : ℂ :=
  ∑ y ∈ T, ZMod.stdAddChar
    (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))

theorem char_sum {ι : Type*} {M : ℕ} [NeZero M] (s : Finset ι) (f : ι → ZMod M) :
    ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha,
      AddChar.map_add_eq_mul, ih]

theorem sum_char_pairs {n : ℕ} (B k : ℕ) (y z : Fin n → ℕ) :
    ∑ α : Fin k → ZMod (B + 1), (ZMod.stdAddChar
      (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1))) *
      ZMod.stdAddChar (-(∑ j : Fin k, α j * ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))))
      = if ∀ j ∈ Icc 1 k, vinoPow n y j % (B + 1) = vinoPow n z j % (B + 1)
        then ((B + 1 : ℕ) : ℂ) ^ k else 0 := by
  classical
  have h1 : ∀ α : Fin k → ZMod (B + 1), (ZMod.stdAddChar
      (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1))) *
      ZMod.stdAddChar (-(∑ j : Fin k, α j * ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))))
      = ∏ j : Fin k, ZMod.stdAddChar (α j * (((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)) -
          ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))) := by
    intro α
    rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
      char_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_sub]
  simp_rw [h1]
  have hpi : (univ : Finset (Fin k → ZMod (B + 1))) =
      Fintype.piFinset fun _ => (univ : Finset (ZMod (B + 1))) := Fintype.piFinset_univ.symm
  rw [hpi, Finset.sum_prod_piFinset (univ : Finset (ZMod (B + 1)))
    (fun (j : Fin k) (a : ZMod (B + 1)) => ZMod.stdAddChar
    (a * (((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)) -
      ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))))]
  have h2 : ∀ j : Fin k, ∑ a : ZMod (B + 1), ZMod.stdAddChar (a * (((vinoPow n y ((j : ℕ) + 1) :
      ℕ) : ZMod (B + 1)) - ((vinoPow n z ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)))) =
      if ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1)) = ((vinoPow n z ((j : ℕ) + 1) : ℕ) :
        ZMod (B + 1)) then ((B + 1 : ℕ) : ℂ) else 0 := by
    intro j
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar (B + 1))]
    simp only [sub_eq_zero, ZMod.card]
    split_ifs <;> simp
  simp_rw [h2]
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine if_congr ?_ rfl rfl
  constructor
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    have := h ⟨j - 1, by omega⟩ (mem_univ _)
    simp only [show j - 1 + 1 = j by omega] at this
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this
  · intro h j _
    have := h ((j : ℕ) + 1) (by rw [Finset.mem_Icc]; omega)
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 this

/-- Exact orthogonality: `M^k · #{(y, z) ∈ T × T' : power sums agree} = ∑_α T̂(α) conj T̂'(α)`
as soon as all power sums are `≤ M - 1`. -/
theorem orth {n : ℕ} (B k : ℕ) (T T' : Finset (Fin n → ℕ))
    (hT : ∀ y ∈ T, ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B)
    (hT' : ∀ y ∈ T', ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B) :
    ((cnt k T T' : ℕ) : ℂ) * ((B + 1 : ℕ) : ℂ) ^ k =
      ∑ α : Fin k → ZMod (B + 1), ftr B k T α * (starRingEnd ℂ) (ftr B k T' α) := by
  classical
  have h1 : ∀ α : Fin k → ZMod (B + 1), ftr B k T α * (starRingEnd ℂ) (ftr B k T' α) =
      ∑ y ∈ T, ∑ z ∈ T', (ZMod.stdAddChar
      (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1))) *
      ZMod.stdAddChar (-(∑ j : Fin k, α j * ((vinoPow n z ((j : ℕ) + 1) : ℕ) :
        ZMod (B + 1))))) := by
    intro α
    unfold ftr
    rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    rw [AddChar.map_neg_eq_conj]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ y ∈ T, ∑ α : Fin k → ZMod (B + 1), ∑ z ∈ T', (ZMod.stdAddChar
      (∑ j : Fin k, α j * ((vinoPow n y ((j : ℕ) + 1) : ℕ) : ZMod (B + 1))) *
      ZMod.stdAddChar (-(∑ j : Fin k, α j * ((vinoPow n z ((j : ℕ) + 1) : ℕ) :
        ZMod (B + 1))))) = ∑ z ∈ T', (if Sol k (y, z) then ((B + 1 : ℕ) : ℂ) ^ k else 0) := by
    intro y hy
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [sum_char_pairs]
    refine if_congr ?_ rfl rfl
    refine forall_congr' fun j => forall_congr' fun hj => ?_
    rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hT y hy j hj)),
      Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hT' z hz j hj))]
  rw [Finset.sum_congr rfl h2, cnt, Finset.card_filter, Finset.sum_product]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> simp

theorem cnt_mul_le {n : ℕ} (B k : ℕ) (T T' : Finset (Fin n → ℕ))
    (hT : ∀ y ∈ T, ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B)
    (hT' : ∀ y ∈ T', ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B) :
    (cnt k T T' : ℝ) * ((B : ℝ) + 1) ^ k ≤
      ∑ α : Fin k → ZMod (B + 1), ‖ftr B k T α‖ * ‖ftr B k T' α‖ := by
  have h := congrArg norm (orth B k T T' hT hT')
  rw [norm_mul, norm_pow] at h
  simp only [Complex.norm_natCast, Complex.norm_natCast] at h
  push_cast at h
  rw [h]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [norm_mul, RCLike.norm_conj]

theorem cnt_diag {n : ℕ} (B k : ℕ) (T : Finset (Fin n → ℕ))
    (hT : ∀ y ∈ T, ∀ j ∈ Icc 1 k, vinoPow n y j ≤ B) :
    (cnt k T T : ℝ) * ((B : ℝ) + 1) ^ k = ∑ α : Fin k → ZMod (B + 1), ‖ftr B k T α‖ ^ 2 := by
  have h := orth B k T T hT hT
  have h2 : ∀ α : Fin k → ZMod (B + 1), ftr B k T α * (starRingEnd ℂ) (ftr B k T α) =
      ((‖ftr B k T α‖ ^ 2 : ℝ) : ℂ) := by
    intro α
    rw [Complex.mul_conj']
    push_cast
    rfl
  simp_rw [h2] at h
  have h3 : (((cnt k T T : ℝ) * ((B : ℝ) + 1) ^ k : ℝ) : ℂ) =
      ((∑ α : Fin k → ZMod (B + 1), ‖ftr B k T α‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    push_cast at h
    exact h
  exact_mod_cast h3

/-- The one-variable exponential sum over a set `C` of integers. -/
noncomputable def S1 (B k : ℕ) (C : Finset ℕ) (α : Fin k → ZMod (B + 1)) : ℂ :=
  ∑ x ∈ C, ZMod.stdAddChar (∑ j : Fin k, α j * ((x : ZMod (B + 1)) ^ ((j : ℕ) + 1)))

theorem ftr_append {a b : ℕ} (B k : ℕ) (T₁ : Finset (Fin a → ℕ)) (T₂ : Finset (Fin b → ℕ))
    (α : Fin k → ZMod (B + 1)) :
    ftr B k (appendSet T₁ T₂) α = ftr B k T₁ α * ftr B k T₂ α := by
  unfold ftr
  rw [sum_appendSet, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun w _ => ?_
  rw [← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vinoPow_append]
  push_cast
  ring

theorem ftr_pi {n : ℕ} (B k : ℕ) (C : Fin n → Finset ℕ) (α : Fin k → ZMod (B + 1)) :
    ftr B k (Fintype.piFinset C) α = ∏ i, S1 B k (C i) α := by
  unfold ftr S1
  rw [Finset.prod_univ_sum C (fun i x => ZMod.stdAddChar
    (∑ j : Fin k, α j * ((x : ZMod (B + 1)) ^ ((j : ℕ) + 1))))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← char_sum]
  congr 1
  unfold vinoPow
  simp only [Nat.cast_sum, Nat.cast_pow, Finset.mul_sum]
  exact Finset.sum_comm

theorem ftr_vinoBox (B k n P : ℕ) (α : Fin k → ZMod (B + 1)) :
    ftr B k (vinoBox n P) α = S1 B k (Icc 1 P) α ^ n := by
  unfold vinoBox
  rw [ftr_pi]
  simp

/-! ### Counting lemmas -/

theorem shift_pow {n : ℕ} (k : ℕ) (y z : Fin n → ℕ) (t : ℤ)
    (h : ∀ j ∈ Icc 1 k, vinoPow n y j = vinoPow n z j) (m : ℕ) (hm : m ∈ Icc 1 k) :
    ∑ i, ((y i : ℤ) - t) ^ m = ∑ i, ((z i : ℤ) - t) ^ m := by
  have key : ∀ w : Fin n → ℕ, ∑ i, ((w i : ℤ) - t) ^ m =
      ∑ r ∈ range (m + 1), (∑ i, (w i : ℤ) ^ r) * ((-t) ^ (m - r) * (m.choose r : ℤ)) := by
    intro w
    simp_rw [sub_eq_add_neg, add_pow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [key, key]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_range] at hr
  rw [Finset.mem_Icc] at hm
  congr 1
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · simp
  · have := h r (by rw [Finset.mem_Icc]; omega)
    unfold vinoPow at this
    exact_mod_cast this

/-- The residue class of `t` modulo `p` inside `[1, P]`. -/
def cls (p P : ℕ) (t : ℤ) : Finset ℕ := (Icc 1 P).filter fun x => (p : ℤ) ∣ (x : ℤ) - t

/-- The "digit" `(x - t) / p`. -/
def dig (p : ℕ) (t : ℤ) (x : ℕ) : ℕ := (((x : ℤ) - t) / p).toNat

/-- The hypotheses on the pair `(p, t)`. -/
def Good (p : ℕ) (t : ℤ) : Prop := 0 < p ∧ -(p : ℤ) ≤ t ∧ t ≤ 0

theorem cls_dig {p P : ℕ} {t : ℤ} (hg : Good p t) {x : ℕ}
    (hx : x ∈ cls p P t) :
    (x : ℤ) = t + p * (dig p t x : ℤ) ∧ 1 ≤ dig p t x ∧ dig p t x ≤ P / p + 1 := by
  obtain ⟨hp, ht, ht0⟩ := hg
  unfold cls at hx
  rw [mem_filter, Finset.mem_Icc] at hx
  obtain ⟨⟨hx1, hx2⟩, hd⟩ := hx
  obtain ⟨c, hc⟩ := hd
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hc1 : 1 ≤ c := by
    by_contra hlt
    have hlt : c < 1 := not_le.1 hlt
    have : (p : ℤ) * c ≤ 0 := by nlinarith
    omega
  have hdig : dig p t x = c.toNat := by
    unfold dig
    rw [hc, Int.mul_ediv_cancel_left _ hp'.ne']
  have hcn : (c.toNat : ℤ) = c := Int.toNat_of_nonneg (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hdig, hcn]
    linarith
  · rw [hdig]
    omega
  · rw [hdig]
    have h1 : (p : ℤ) * c ≤ P + p := by
      have : (x : ℤ) ≤ P := by exact_mod_cast hx2
      linarith
    have h2 : c.toNat * p ≤ P + p := by
      have : ((c.toNat * p : ℕ) : ℤ) ≤ ((P + p : ℕ) : ℤ) := by
        push_cast
        rw [hcn]
        linarith
      exact_mod_cast this
    have h3 : c.toNat ≤ (P + p) / p := (Nat.le_div_iff_mul_le hp).2 h2
    rwa [Nat.add_div_right _ hp] at h3

theorem dig_inj {p P : ℕ} {t : ℤ} (hg : Good p t) {x x' : ℕ} (hx : x ∈ cls p P t)
    (hx' : x' ∈ cls p P t) (h : dig p t x = dig p t x') : x = x' := by
  have h1 := (cls_dig hg hx).1
  have h2 := (cls_dig hg hx').1
  rw [h] at h1
  exact_mod_cast h1.trans h2.symm

theorem digit_sum {n p P : ℕ} {t : ℤ} (hg : Good p t) {y : Fin n → ℕ}
    (hy : ∀ i, y i ∈ cls p P t) (m : ℕ) :
    ∑ i, ((y i : ℤ) - t) ^ m = (p : ℤ) ^ m * ∑ i, ((dig p t (y i) : ℕ) : ℤ) ^ m := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_pow]
  congr 1
  have := (cls_dig hg (hy i)).1
  linarith

theorem digit_sol {n p P : ℕ} {t : ℤ} (hg : Good p t) (k : ℕ) {y z : Fin n → ℕ}
    (hy : ∀ i, y i ∈ cls p P t) (hz : ∀ i, z i ∈ cls p P t) (hs : Sol k (y, z)) :
    Sol k (fun i => dig p t (y i), fun i => dig p t (z i)) := by
  intro j hj
  have h := shift_pow k y z t hs j hj
  rw [digit_sum hg hy, digit_sum hg hz] at h
  have hp : (p : ℤ) ^ j ≠ 0 := pow_ne_zero _ (by exact_mod_cast hg.1.ne')
  have h2 := mul_left_cancel₀ hp h
  unfold vinoPow
  exact_mod_cast h2

theorem cnt_cls_le (k ℓ p P : ℕ) {t : ℤ} (hg : Good p t) :
    cnt k (Fintype.piFinset fun _ : Fin ℓ => cls p P t)
      (Fintype.piFinset fun _ : Fin ℓ => cls p P t) ≤ vinoJ ℓ k (P / p + 1) := by
  rw [cnt_vinoJ]
  unfold cnt
  refine Finset.card_le_card_of_injOn
    (fun pr => ((fun i => dig p t (pr.1 i)), (fun i => dig p t (pr.2 i)))) ?_ ?_
  · intro pr hpr
    simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at hpr ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpr
    refine ⟨⟨?_, ?_⟩, digit_sol hg k h1 h2 h3⟩
    · simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(cls_dig hg (h1 i)).2.1, (cls_dig hg (h1 i)).2.2⟩
    · simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(cls_dig hg (h2 i)).2.1, (cls_dig hg (h2 i)).2.2⟩
  · intro pr hpr pr' hpr' h
    simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset,
      Prod.mk.injEq] at hpr hpr' h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact dig_inj hg (hpr.1.1 i) (hpr'.1.1 i) (congrFun h.1 i)
    · exact dig_inj hg (hpr.1.2 i) (hpr'.1.2 i) (congrFun h.2 i)

/-- The inhomogeneous system satisfied by the tails. -/
abbrev Sol2 {a b : ℕ} (k : ℕ) (x x' : Fin a → ℕ) (q : (Fin b → ℕ) × (Fin b → ℕ)) : Prop :=
  ∀ j ∈ Icc 1 k, vinoPow a x j + vinoPow b q.1 j = vinoPow a x' j + vinoPow b q.2 j

theorem cnt_appendSet {a b : ℕ} (k : ℕ) (A A' : Finset (Fin a → ℕ)) (C C' : Finset (Fin b → ℕ)) :
    cnt k (appendSet A C) (appendSet A' C') = ∑ x ∈ A, ∑ x' ∈ A',
      ((C ×ˢ C').filter (Sol2 k x x')).card := by
  unfold cnt
  rw [Finset.card_filter, Finset.sum_product]
  simp only [sum_appendSet]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  refine if_congr ?_ rfl rfl
  unfold Sol Sol2
  simp only [vinoPow_append]

theorem card_sol2_eq_vinoCount {a : ℕ} (N k q : ℕ) (x x' : Fin a → ℕ) :
    ((vinoBox N q ×ˢ vinoBox N q).filter (Sol2 k x x')).card =
      vinoCount N k q fun j => (vinoPow a x' j : ℤ) - vinoPow a x j := by
  unfold vinoCount
  congr 1
  ext p
  simp only [mem_filter]
  refine and_congr_right fun _ => forall_congr' fun j => forall_congr' fun _ => ?_
  constructor
  · intro h
    omega
  · intro h
    omega

theorem card_sol2_le {a : ℕ} (N k q : ℕ) (x x' : Fin a → ℕ) :
    ((vinoBox N q ×ˢ vinoBox N q).filter (Sol2 k x x')).card ≤ vinoJ N k q := by
  rw [card_sol2_eq_vinoCount]
  exact vinoCount_le_vinoJ _ _ _ _

theorem card_vinoBox (n P : ℕ) : (vinoBox n P).card = P ^ n := by
  simp [vinoBox, Fintype.card_piFinset]

/-- IK, proof of Lemma 8.24: `J_{k+N,k}(q) ≤ q^{2k} J_{N,k}(q)`. -/
theorem vinoJ_add_le (k N q : ℕ) : vinoJ (k + N) k q ≤ q ^ (2 * k) * vinoJ N k q := by
  rw [cnt_vinoJ, vinoBox_add, cnt_appendSet]
  calc _ ≤ ∑ _x ∈ vinoBox k q, ∑ _x' ∈ vinoBox k q, vinoJ N k q :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun x' _ => card_sol2_le N k q x x'
    _ = _ := by
        simp only [Finset.sum_const, card_vinoBox, smul_eq_mul]
        ring

/-- The `k`-tuples in `[1, P]` that are pairwise distinct modulo `p`. -/
def Dset (k p P : ℕ) : Finset (Fin k → ℕ) :=
  (vinoBox k P).filter fun a => ∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ (a h₁ : ℤ) - a h₂

/-- The translated vector `(a - t, b - t)`. -/
def Xvec {k : ℕ} (t : ℤ) (a b : Fin k → ℕ) : Fin (k + k) → ℤ :=
  fun i => ((Fin.append a b i : ℕ) : ℤ) - t

theorem Xvec_injective (k : ℕ) (t : ℤ) :
    Function.Injective fun ab : (Fin k → ℕ) × (Fin k → ℕ) => Xvec t ab.1 ab.2 := by
  intro ab ab' h
  apply append_injective k k
  funext i
  have := congrFun h i
  simp only [Xvec] at this
  have h2 : ((Fin.append ab.1 ab.2 i : ℕ) : ℤ) = ((Fin.append ab'.1 ab'.2 i : ℕ) : ℤ) := by
    linarith
  exact_mod_cast h2

theorem sol2_tails {p P k N : ℕ} {t : ℤ} (hg : Good p t) {a b : Fin k → ℕ} {c d : Fin N → ℕ}
    (hc : ∀ i, c i ∈ cls p P t) (hd : ∀ i, d i ∈ cls p P t) (hs : Sol2 k a b (c, d))
    (m : ℕ) (hm : m ∈ Icc 1 k) :
    ∑ h, ((a h : ℤ) - t) ^ m + (p : ℤ) ^ m * ∑ i, ((dig p t (c i) : ℕ) : ℤ) ^ m =
      ∑ h, ((b h : ℤ) - t) ^ m + (p : ℤ) ^ m * ∑ i, ((dig p t (d i) : ℕ) : ℤ) ^ m := by
  have hs' : Sol k (Fin.append a c, Fin.append b d) := by
    intro j hj
    simp only [vinoPow_append]
    exact hs j hj
  have h := shift_pow k _ _ t hs' m hm
  rw [Fin.sum_univ_add, Fin.sum_univ_add] at h
  simp only [Fin.append_left, Fin.append_right] at h
  rw [digit_sum hg hc, digit_sum hg hd] at h
  exact h

theorem tails_le {p P k N : ℕ} {t : ℤ} (hg : Good p t) (a b : Fin k → ℕ) :
    ((Fintype.piFinset (fun _ : Fin N => cls p P t) ×ˢ
      Fintype.piFinset (fun _ : Fin N => cls p P t)).filter (Sol2 k a b)).card ≤
      vinoJ N k (P / p + 1) := by
  refine le_trans ?_ (vinoCount_le_vinoJ N k (P / p + 1)
    (fun m => (∑ h, ((b h : ℤ) - t) ^ m - ∑ h, ((a h : ℤ) - t) ^ m) / (p : ℤ) ^ m))
  unfold vinoCount
  refine Finset.card_le_card_of_injOn
    (fun pr => ((fun i => dig p t (pr.1 i)), (fun i => dig p t (pr.2 i)))) ?_ ?_
  · intro pr hpr
    simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset] at hpr ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hpr
    refine ⟨⟨?_, ?_⟩, fun m hm => ?_⟩
    · simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(cls_dig hg (h1 i)).2.1, (cls_dig hg (h1 i)).2.2⟩
    · simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc]
      exact fun i => ⟨(cls_dig hg (h2 i)).2.1, (cls_dig hg (h2 i)).2.2⟩
    · have h4 := sol2_tails hg h1 h2 h3 m hm
      have hp : (p : ℤ) ^ m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hg.1.ne')
      have h5 : ∑ h, ((b h : ℤ) - t) ^ m - ∑ h, ((a h : ℤ) - t) ^ m =
          (p : ℤ) ^ m * ((∑ i, ((dig p t (pr.1 i) : ℕ) : ℤ) ^ m) -
            ∑ i, ((dig p t (pr.2 i) : ℕ) : ℤ) ^ m) := by linarith
      rw [h5, Int.mul_ediv_cancel_left _ hp]
      unfold vinoPow
      push_cast
      rfl
  · intro pr hpr pr' hpr' h
    simp only [Finset.mem_coe, mem_filter, mem_product, Fintype.mem_piFinset,
      Prod.mk.injEq] at hpr hpr' h
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · exact dig_inj hg (hpr.1.1 i) (hpr'.1.1 i) (congrFun h.1 i)
    · exact dig_inj hg (hpr.1.2 i) (hpr'.1.2 i) (congrFun h.2 i)

theorem Xvec_mem {p P k N : ℕ} {t : ℤ} (hg : Good p t) {a b : Fin k → ℕ}
    (ha : a ∈ Dset k p P) (hb : b ∈ Dset k p P)
    (hne : ((Fintype.piFinset (fun _ : Fin N => cls p P t) ×ˢ
      Fintype.piFinset (fun _ : Fin N => cls p P t)).filter (Sol2 k a b)).Nonempty) :
    Xvec t a b ∈ vinoPadicSet k p P (-t) := by
  obtain ⟨⟨c, d⟩, hcd⟩ := hne
  simp only [mem_filter, mem_product, Fintype.mem_piFinset] at hcd
  obtain ⟨⟨hc, hd⟩, hs⟩ := hcd
  unfold Dset at ha hb
  rw [mem_filter] at ha hb
  have haB : ∀ i, a i ∈ Icc 1 P := by
    have := ha.1
    simpa [vinoBox, Fintype.mem_piFinset] using this
  have hbB : ∀ i, b i ∈ Icc 1 P := by
    have := hb.1
    simpa [vinoBox, Fintype.mem_piFinset] using this
  unfold vinoPadicSet
  rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, ?_, fun m hm => ?_⟩
  · refine Fin.addCases (fun h => ?_) (fun h => ?_) i
    · have := haB h
      rw [Finset.mem_Icc] at this
      simp only [Xvec, Fin.append_left, Finset.mem_Ioc]
      omega
    · have := hbB h
      rw [Finset.mem_Icc] at this
      simp only [Xvec, Fin.append_right, Finset.mem_Ioc]
      omega
  · intro h₁ h₂ hne
    simp only [Xvec, Fin.append_left]
    have := ha.2 h₁ h₂ hne
    rwa [show ((a h₁ : ℤ) - t) - ((a h₂ : ℤ) - t) = (a h₁ : ℤ) - a h₂ by ring]
  · have h4 := sol2_tails hg hc hd hs m hm
    simp only [Xvec, Fin.append_left, Fin.append_right]
    refine ⟨∑ i, ((dig p t (d i) : ℕ) : ℤ) ^ m - ∑ i, ((dig p t (c i) : ℕ) : ℤ) ^ m, ?_⟩
    rw [Finset.sum_sub_distrib]
    linarith

/-- IK (8.84): the count for the tuples with distinct first `k` residues. -/
theorem cnt_head_le (k N p P : ℕ) {t : ℤ} (hg : Good p t) :
    cnt k (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => cls p P t))
      (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => cls p P t)) ≤
      (vinoPadicSet k p P (-t)).card * vinoJ N k (P / p + 1) := by
  rw [cnt_appendSet]
  have hle : ∀ a ∈ Dset k p P, ∀ b ∈ Dset k p P,
      ((Fintype.piFinset (fun _ : Fin N => cls p P t) ×ˢ
        Fintype.piFinset (fun _ : Fin N => cls p P t)).filter (Sol2 k a b)).card ≤
      if Xvec t a b ∈ vinoPadicSet k p P (-t) then vinoJ N k (P / p + 1) else 0 := by
    intro a ha b hb
    split_ifs with hmem
    · exact tails_le hg a b
    · rw [Nat.le_zero, Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty]
      exact fun hne => hmem (Xvec_mem hg ha hb hne)
  set J := vinoJ N k (P / p + 1) with hJ
  set PS := vinoPadicSet k p P (-t) with hPS
  refine le_trans (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => hle a ha b hb) ?_
  rw [← Finset.sum_product' (f := fun a b => if Xvec t a b ∈ PS then J else 0)]
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  refine Finset.card_le_card_of_injOn (fun ab => Xvec t ab.1 ab.2) ?_ ?_
  · intro ab hab
    simp only [Finset.mem_coe, mem_filter] at hab ⊢
    exact hab.2
  · intro ab _ ab' _ h
    exact Xvec_injective k t h

/-! ### Residue classes modulo `p` -/

/-- The integers of `[1, P]` in the class `u` modulo `p`. -/
def clsZ (p P : ℕ) [NeZero p] (u : ZMod p) : Finset ℕ := cls p P ((u.val : ℤ) - p)

theorem good_clsZ (p : ℕ) [NeZero p] (u : ZMod p) : Good p ((u.val : ℤ) - p) := by
  have h := ZMod.val_lt u
  refine ⟨Nat.pos_of_ne_zero (NeZero.ne p), by omega, by omega⟩

theorem mem_clsZ {p P : ℕ} [NeZero p] {u : ZMod p} {x : ℕ} :
    x ∈ clsZ p P u ↔ x ∈ Icc 1 P ∧ (x : ZMod p) = u := by
  unfold clsZ cls
  rw [mem_filter]
  refine and_congr_right fun _ => ?_
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_self]
  simp [sub_eq_zero]

theorem holder_sum {ι : Type*} [Fintype ι] (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    (Fintype.card ι : ℝ) * (∑ i, x i) ^ n ≤ (Fintype.card ι : ℝ) ^ n * ∑ i, x i ^ n := by
  rcases n with _ | n
  · simp
  · have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := x)
      (fun i _ => hx i) n
    simp only [Finset.card_univ] at h
    calc _ ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) ^ n * ∑ i, x i ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = _ := by ring

theorem prod_pair_le {ι : Type*} [Fintype ι] [Nonempty ι] (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i)
    {ℓ : ℕ} (w w' : Fin ℓ → ι) :
    (∏ i, g (w i)) * ∏ i, g (w' i) ≤ ∑ u, g u ^ (2 * ℓ) := by
  obtain ⟨u0, -, hu0⟩ := Finset.exists_max_image (Finset.univ : Finset ι) g Finset.univ_nonempty
  have h1 : ∏ i, g (w i) ≤ g u0 ^ ℓ := by
    have := Finset.prod_le_prod (s := Finset.univ) (f := fun i => g (w i))
      (g := fun _ => g u0) (fun i _ => hg _) (fun i _ => hu0 _ (mem_univ _))
    simpa using this
  have h2 : ∏ i, g (w' i) ≤ g u0 ^ ℓ := by
    have := Finset.prod_le_prod (s := Finset.univ) (f := fun i => g (w' i))
      (g := fun _ => g u0) (fun i _ => hg _) (fun i _ => hu0 _ (mem_univ _))
    simpa using this
  calc _ ≤ g u0 ^ ℓ * g u0 ^ ℓ :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun i _ => hg _) (pow_nonneg (hg _) _)
    _ = g u0 ^ (2 * ℓ) := by rw [← pow_add]; ring_nf
    _ ≤ _ := Finset.single_le_sum (f := fun u => g u ^ (2 * ℓ)) (fun u _ => pow_nonneg (hg u) _)
          (mem_univ u0)

theorem clsZ_eq (p P : ℕ) [NeZero p] (u : ZMod p) :
    clsZ p P u = (Icc 1 P).filter fun x : ℕ => (x : ZMod p) = u := by
  ext x
  rw [mem_clsZ, mem_filter]

theorem S1_sum_clsZ (B k p P : ℕ) [NeZero p] (α : Fin k → ZMod (B + 1)) :
    S1 B k (Icc 1 P) α = ∑ u : ZMod p, S1 B k (clsZ p P u) α := by
  unfold S1
  rw [← Finset.sum_fiberwise (s := Icc 1 P) (g := fun x : ℕ => (x : ZMod p))]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [clsZ_eq]

theorem vinoPow_le {P n k : ℕ} (hP : 1 ≤ P) {y : Fin n → ℕ} (hy : y ∈ vinoBox n P) {j : ℕ}
    (hj : j ∈ Icc 1 k) : vinoPow n y j ≤ n * P ^ k := by
  rw [Finset.mem_Icc] at hj
  simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  unfold vinoPow
  calc ∑ i, y i ^ j ≤ ∑ _i : Fin n, P ^ k := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc y i ^ j ≤ P ^ j := Nat.pow_le_pow_left (hy i).2 j
          _ ≤ P ^ k := Nat.pow_le_pow_right hP hj.2
    _ = n * P ^ k := by simp

/-- Tuples with distinct first `k` residues. -/
def T0 (k N p P : ℕ) : Finset (Fin (k + N) → ℕ) := appendSet (Dset k p P) (vinoBox N P)

theorem Dset_subset (k p P : ℕ) : Dset k p P ⊆ vinoBox k P := Finset.filter_subset _ _

theorem T0_subset (k N p P : ℕ) : T0 k N p P ⊆ vinoBox (k + N) P := by
  intro y hy
  rw [vinoBox_add]
  unfold T0 at hy
  rw [mem_appendSet] at hy ⊢
  exact ⟨Dset_subset k p P hy.1, hy.2⟩

theorem ftr_T0 (B k N p P : ℕ) (α : Fin k → ZMod (B + 1)) :
    ftr B k (T0 k N p P) α = ftr B k (Dset k p P) α * S1 B k (Icc 1 P) α ^ N := by
  unfold T0
  rw [ftr_append, ftr_vinoBox]

theorem ftr_Tu (B k N p P : ℕ) (C : Finset ℕ) (α : Fin k → ZMod (B + 1)) :
    ftr B k (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => C)) α =
      ftr B k (Dset k p P) α * S1 B k C α ^ N := by
  rw [ftr_append, ftr_pi]
  simp

theorem Tu_subset (k N p P : ℕ) {C : Finset ℕ} (hC : C ⊆ Icc 1 P) :
    appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => C) ⊆ vinoBox (k + N) P := by
  intro y hy
  rw [vinoBox_add]
  rw [mem_appendSet] at hy ⊢
  refine ⟨Dset_subset k p P hy.1, ?_⟩
  have := hy.2
  simp only [vinoBox, Fintype.mem_piFinset] at this ⊢
  exact fun i => hC (this i)

theorem norm_mul_pow_sq (N : ℕ) (z w : ℂ) : ‖z * w ^ N‖ ^ 2 = ‖z‖ ^ 2 * ‖w‖ ^ (2 * N) := by
  rw [norm_mul, norm_pow, mul_pow, ← pow_mul]
  ring_nf

/-- IK Lemma 8.24, class one: the Hölder step and `p`-adic count. -/
theorem cnt_T0_le (hpad : VinoPadic) (k N p P : ℕ) (hpp : p.Prime) (hkp : k < p) (hP : 1 ≤ P) :
    (cnt k (T0 k N p P) (T0 k N p P) : ℝ) ≤ (p : ℝ) ^ (2 * N) *
      ((k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k / (p : ℝ) ^ (k * (k + 1) / 2)) *
        (vinoJ N k (P / p + 1) : ℝ) := by
  have : NeZero p := ⟨hpp.ne_zero⟩
  set B := (k + N) * P ^ k with hB
  have hpos : (0 : ℝ) < ((B : ℝ) + 1) ^ k := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  set Kb : ℝ := (k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k /
    (p : ℝ) ^ (k * (k + 1) / 2) with hKb
  set J : ℝ := (vinoJ N k (P / p + 1) : ℝ) with hJ
  have hbnd0 : ∀ y ∈ T0 k N p P, ∀ j ∈ Icc 1 k, vinoPow (k + N) y j ≤ B :=
    fun y hy j hj => vinoPow_le hP (T0_subset k N p P hy) hj
  have hbndu : ∀ u : ZMod p, ∀ y ∈ appendSet (Dset k p P)
      (Fintype.piFinset fun _ : Fin N => clsZ p P u), ∀ j ∈ Icc 1 k,
      vinoPow (k + N) y j ≤ B := by
    intro u y hy j hj
    refine vinoPow_le hP (Tu_subset k N p P ?_ hy) hj
    intro x hx
    exact (mem_clsZ.1 hx).1
  have hu : ∀ u : ZMod p, (cnt k (appendSet (Dset k p P)
      (Fintype.piFinset fun _ : Fin N => clsZ p P u))
      (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) : ℝ) ≤ Kb * J := by
    intro u
    have h1 : cnt k (appendSet (Dset k p P)
        (Fintype.piFinset fun _ : Fin N => clsZ p P u))
        (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) ≤
        (vinoPadicSet k p P (-((u.val : ℤ) - p))).card * vinoJ N k (P / p + 1) :=
      cnt_head_le k N p P (good_clsZ p u)
    have h2 := hpad k p P (-((u.val : ℤ) - p)) hpp hkp
    generalize (-((u.val : ℤ) - p)) = X at h1 h2
    have h3 : (cnt k (appendSet (Dset k p P)
        (Fintype.piFinset fun _ : Fin N => clsZ p P u))
        (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) : ℝ) ≤
        ((vinoPadicSet k p P X).card : ℝ) * J := by
      rw [hJ]
      exact_mod_cast h1
    exact h3.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
  have key : ∀ α : Fin k → ZMod (B + 1), (p : ℝ) * ‖ftr B k (T0 k N p P) α‖ ^ 2 ≤
      (p : ℝ) ^ (2 * N) * ∑ u : ZMod p, ‖ftr B k (appendSet (Dset k p P)
        (Fintype.piFinset fun _ : Fin N => clsZ p P u)) α‖ ^ 2 := by
    intro α
    rw [ftr_T0]
    simp_rw [ftr_Tu, norm_mul_pow_sq]
    have hS : ‖S1 B k (Icc 1 P) α‖ ≤ ∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖ := by
      rw [S1_sum_clsZ B k p P α]
      exact norm_sum_le _ _
    have hH := holder_sum (fun u : ZMod p => ‖S1 B k (clsZ p P u) α‖) (fun u => norm_nonneg _)
      (2 * N)
    rw [ZMod.card] at hH
    have hF : 0 ≤ ‖ftr B k (Dset k p P) α‖ ^ 2 := sq_nonneg _
    calc (p : ℝ) * (‖ftr B k (Dset k p P) α‖ ^ 2 * ‖S1 B k (Icc 1 P) α‖ ^ (2 * N))
        ≤ (p : ℝ) * (‖ftr B k (Dset k p P) α‖ ^ 2 *
          (∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖) ^ (2 * N)) := by
          gcongr
      _ = ‖ftr B k (Dset k p P) α‖ ^ 2 * ((p : ℝ) *
          (∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖) ^ (2 * N)) := by ring
      _ ≤ ‖ftr B k (Dset k p P) α‖ ^ 2 * ((p : ℝ) ^ (2 * N) *
          ∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖ ^ (2 * N)) := by gcongr
      _ = _ := by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; simp_rw [mul_left_comm]
  have e1 := cnt_diag B k (T0 k N p P) hbnd0
  have e2 : ∀ u : ZMod p, (cnt k (appendSet (Dset k p P)
      (Fintype.piFinset fun _ : Fin N => clsZ p P u))
      (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) : ℝ) *
      ((B : ℝ) + 1) ^ k = ∑ α : Fin k → ZMod (B + 1), ‖ftr B k (appendSet (Dset k p P)
        (Fintype.piFinset fun _ : Fin N => clsZ p P u)) α‖ ^ 2 :=
    fun u => cnt_diag B k _ (hbndu u)
  have hsum : (p : ℝ) * ((cnt k (T0 k N p P) (T0 k N p P) : ℝ) * ((B : ℝ) + 1) ^ k) ≤
      (p : ℝ) ^ (2 * N) * ((p : ℝ) * (Kb * J) * ((B : ℝ) + 1) ^ k) := by
    rw [e1, Finset.mul_sum]
    calc _ ≤ ∑ α : Fin k → ZMod (B + 1), (p : ℝ) ^ (2 * N) * ∑ u : ZMod p,
          ‖ftr B k (appendSet (Dset k p P)
            (Fintype.piFinset fun _ : Fin N => clsZ p P u)) α‖ ^ 2 :=
          Finset.sum_le_sum fun α _ => key α
      _ = (p : ℝ) ^ (2 * N) * ∑ u : ZMod p, ∑ α : Fin k → ZMod (B + 1),
          ‖ftr B k (appendSet (Dset k p P)
            (Fintype.piFinset fun _ : Fin N => clsZ p P u)) α‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = (p : ℝ) ^ (2 * N) * ∑ u : ZMod p, (cnt k (appendSet (Dset k p P)
          (Fintype.piFinset fun _ : Fin N => clsZ p P u))
          (appendSet (Dset k p P) (Fintype.piFinset fun _ : Fin N => clsZ p P u)) : ℝ) *
          ((B : ℝ) + 1) ^ k := by
          simp_rw [e2]
      _ ≤ (p : ℝ) ^ (2 * N) * ∑ _u : ZMod p, (Kb * J) * ((B : ℝ) + 1) ^ k := by
          gcongr with u
          exact hu u
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
          ring
  have h2 : (cnt k (T0 k N p P) (T0 k N p P) : ℝ) * ((B : ℝ) + 1) ^ k ≤
      (p : ℝ) ^ (2 * N) * (Kb * J) * ((B : ℝ) + 1) ^ k := by
    have h3 : (p : ℝ) * ((cnt k (T0 k N p P) (T0 k N p P) : ℝ) * ((B : ℝ) + 1) ^ k) ≤
        (p : ℝ) * ((p : ℝ) ^ (2 * N) * (Kb * J) * ((B : ℝ) + 1) ^ k) := by
      refine hsum.trans (le_of_eq ?_)
      ring
    exact le_of_mul_le_mul_left h3 hp0
  have h4 := le_of_mul_le_mul_right h2 hpos
  calc _ ≤ _ := h4
    _ = _ := by ring

/-! ### Class two: tuples with few residues -/

/-- Residue vectors with fewer than `k` distinct values. -/
def Uset (k ℓ p : ℕ) [NeZero p] : Finset (Fin ℓ → ZMod p) :=
  univ.filter fun w => (univ.image w).card < k

/-- Tuples in `[1, P]^ℓ` with fewer than `k` distinct residues modulo `p`. -/
def TII (k ℓ p P : ℕ) [NeZero p] : Finset (Fin ℓ → ℕ) :=
  (vinoBox ℓ P).filter fun y => (univ.image fun i => (y i : ZMod p)).card < k

theorem TII_eq (k ℓ p P : ℕ) [NeZero p] :
    TII k ℓ p P = (Uset k ℓ p).biUnion fun w => Fintype.piFinset fun i => clsZ p P (w i) := by
  ext y
  simp only [TII, Uset, mem_filter, mem_biUnion, mem_univ, true_and, Fintype.mem_piFinset,
    mem_clsZ]
  constructor
  · rintro ⟨hy, hc⟩
    refine ⟨fun i => (y i : ZMod p), hc, fun i => ⟨?_, rfl⟩⟩
    simp only [vinoBox, Fintype.mem_piFinset] at hy
    exact hy i
  · rintro ⟨w, hw, hy⟩
    refine ⟨?_, ?_⟩
    · simp only [vinoBox, Fintype.mem_piFinset]
      exact fun i => (hy i).1
    · have : (fun i => (y i : ZMod p)) = w := funext fun i => (hy i).2
      rw [this]
      exact hw

theorem ftr_TII (B k ℓ p P : ℕ) [NeZero p] (α : Fin k → ZMod (B + 1)) :
    ftr B k (TII k ℓ p P) α = ∑ w ∈ Uset k ℓ p, ∏ i, S1 B k (clsZ p P (w i)) α := by
  rw [TII_eq]
  unfold ftr
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun w _ => ?_
    exact ftr_pi B k (fun i => clsZ p P (w i)) α
  · intro w _ w' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [Fintype.mem_piFinset, mem_clsZ] at hy hy'
    exact hne (funext fun i => (hy i).2.symm.trans (hy' i).2)

theorem card_Uset_le (k ℓ p : ℕ) [NeZero p] : (Uset k ℓ p).card ≤ k ^ ℓ * p ^ k := by
  classical
  have hsub : Uset k ℓ p ⊆ (univ : Finset ((Fin ℓ → Fin k) × (Fin k → ZMod p))).image
      (fun q => q.2 ∘ q.1) := by
    intro w hw
    simp only [Uset, mem_filter, mem_univ, true_and] at hw
    rw [mem_image]
    set V := univ.image w with hV
    have hrk : V.card ≤ k := hw.le
    let e : V ≃ Fin V.card := V.equivFin
    refine ⟨(fun i => Fin.castLE hrk (e ⟨w i, mem_image_of_mem _ (mem_univ i)⟩),
      fun j => if h : (j : ℕ) < V.card then ((e.symm ⟨j, h⟩ : V) : ZMod p) else 0),
      mem_univ _, ?_⟩
    funext i
    simp only [Function.comp_apply, Fin.val_castLE, Fin.is_lt, dite_true]
    have := e.symm_apply_apply ⟨w i, mem_image_of_mem _ (mem_univ i)⟩
    simp
  calc (Uset k ℓ p).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (univ : Finset ((Fin ℓ → Fin k) × (Fin k → ZMod p))).card := Finset.card_image_le
    _ = k ^ ℓ * p ^ k := by
        simp [Finset.card_univ, Fintype.card_prod, ZMod.card]

theorem TII_subset (k ℓ p P : ℕ) [NeZero p] : TII k ℓ p P ⊆ vinoBox ℓ P :=
  Finset.filter_subset _ _

theorem cnt_TII_le (k ℓ p P : ℕ) [NeZero p] (hP : 1 ≤ P) :
    (cnt k (TII k ℓ p P) (vinoBox ℓ P) : ℝ) ≤ ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ *
      ∑ u : ZMod p, (cnt k (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u)
        (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u) : ℝ) := by
  set B := ℓ * P ^ k with hB
  have hpos : (0 : ℝ) < ((B : ℝ) + 1) ^ k := by positivity
  have hb1 : ∀ y ∈ TII k ℓ p P, ∀ j ∈ Icc 1 k, vinoPow ℓ y j ≤ B :=
    fun y hy j hj => vinoPow_le hP (TII_subset k ℓ p P hy) hj
  have hb2 : ∀ y ∈ vinoBox ℓ P, ∀ j ∈ Icc 1 k, vinoPow ℓ y j ≤ B :=
    fun y hy j hj => vinoPow_le hP hy hj
  have hbu : ∀ u : ZMod p, ∀ y ∈ (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u),
      ∀ j ∈ Icc 1 k, vinoPow ℓ y j ≤ B := by
    intro u y hy j hj
    refine vinoPow_le hP ?_ hj
    simp only [vinoBox, Fintype.mem_piFinset] at hy ⊢
    exact fun i => (mem_clsZ.1 (hy i)).1
  have h1 := cnt_mul_le B k _ _ hb1 hb2
  have hpt : ∀ α : Fin k → ZMod (B + 1), ‖ftr B k (TII k ℓ p P) α‖ *
      ‖ftr B k (vinoBox ℓ P) α‖ ≤ ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ *
        ∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖ ^ (2 * ℓ) := by
    intro α
    set g : ZMod p → ℝ := fun u => ‖S1 B k (clsZ p P u) α‖ with hg
    have hg0 : ∀ u, 0 ≤ g u := fun u => norm_nonneg _
    have hA : ‖ftr B k (TII k ℓ p P) α‖ ≤ ∑ w ∈ Uset k ℓ p, ∏ i, g (w i) := by
      rw [ftr_TII]
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [norm_prod]
    have hB' : ‖ftr B k (vinoBox ℓ P) α‖ ≤ ∑ w' : Fin ℓ → ZMod p, ∏ i, g (w' i) := by
      rw [ftr_vinoBox, norm_pow]
      have hS : ‖S1 B k (Icc 1 P) α‖ ≤ ∑ u : ZMod p, g u := by
        rw [S1_sum_clsZ B k p P α]
        exact norm_sum_le _ _
      refine (pow_le_pow_left₀ (norm_nonneg _) hS ℓ).trans (le_of_eq ?_)
      rw [Finset.sum_pow', Fintype.piFinset_univ]
    calc _ ≤ (∑ w ∈ Uset k ℓ p, ∏ i, g (w i)) * ∑ w' : Fin ℓ → ZMod p, ∏ i, g (w' i) :=
          mul_le_mul hA hB' (norm_nonneg _)
            (Finset.sum_nonneg fun w _ => Finset.prod_nonneg fun i _ => hg0 _)
      _ = ∑ w ∈ Uset k ℓ p, ∑ w' : Fin ℓ → ZMod p, (∏ i, g (w i)) * ∏ i, g (w' i) :=
          Finset.sum_mul_sum _ _ _ _
      _ ≤ ∑ w ∈ Uset k ℓ p, ∑ _w' : Fin ℓ → ZMod p, ∑ u : ZMod p, g u ^ (2 * ℓ) :=
          Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => prod_pair_le g hg0 w w'
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
            ZMod.card, Fintype.card_fin]
          push_cast
          ring
  have h2 : ∀ u : ZMod p, (cnt k (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u)
      (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u) : ℝ) * ((B : ℝ) + 1) ^ k =
      ∑ α : Fin k → ZMod (B + 1), ‖S1 B k (clsZ p P u) α‖ ^ (2 * ℓ) := by
    intro u
    rw [cnt_diag B k _ (hbu u)]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ftr_pi]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_pow]
    rw [← pow_mul, mul_comm]
  have h3 : (cnt k (TII k ℓ p P) (vinoBox ℓ P) : ℝ) * ((B : ℝ) + 1) ^ k ≤
      ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ * (∑ u : ZMod p, (cnt k
        (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u)
        (Fintype.piFinset fun _ : Fin ℓ => clsZ p P u) : ℝ)) * ((B : ℝ) + 1) ^ k := by
    calc _ ≤ ∑ α : Fin k → ZMod (B + 1), ‖ftr B k (TII k ℓ p P) α‖ *
          ‖ftr B k (vinoBox ℓ P) α‖ := h1
      _ ≤ ∑ α : Fin k → ZMod (B + 1), ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ *
          ∑ u : ZMod p, ‖S1 B k (clsZ p P u) α‖ ^ (2 * ℓ) :=
          Finset.sum_le_sum fun α _ => hpt α
      _ = ((Uset k ℓ p).card : ℝ) * (p : ℝ) ^ ℓ * ∑ u : ZMod p,
          ∑ α : Fin k → ZMod (B + 1), ‖S1 B k (clsZ p P u) α‖ ^ (2 * ℓ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = _ := by
          simp_rw [← h2]
          rw [← Finset.sum_mul]
          ring
  exact le_of_mul_le_mul_right h3 hpos

/-! ### Class one: tuples with at least `k` distinct residues -/

/-- Tuples in `[1, P]^ℓ` with at least `k` distinct residues modulo `p`. -/
def TI (k ℓ p P : ℕ) [NeZero p] : Finset (Fin ℓ → ℕ) :=
  (vinoBox ℓ P).filter fun y => ¬ (univ.image fun i => (y i : ZMod p)).card < k

theorem TI_subset (k ℓ p P : ℕ) [NeZero p] : TI k ℓ p P ⊆ vinoBox ℓ P :=
  Finset.filter_subset _ _

theorem cnt_split (k ℓ p P : ℕ) [NeZero p] :
    vinoJ ℓ k P ≤ cnt k (TI k ℓ p P) (TI k ℓ p P) + 2 * cnt k (TII k ℓ p P) (vinoBox ℓ P) := by
  rw [cnt_vinoJ]
  have h3 : cnt k (vinoBox ℓ P) (TII k ℓ p P) = cnt k (TII k ℓ p P) (vinoBox ℓ P) :=
    cnt_comm k _ _
  have : cnt k (vinoBox ℓ P) (vinoBox ℓ P) ≤ cnt k (TI k ℓ p P) (TI k ℓ p P) +
      cnt k (TII k ℓ p P) (vinoBox ℓ P) + cnt k (vinoBox ℓ P) (TII k ℓ p P) := by
    unfold cnt
    have hsub : (vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (Sol k) ⊆
        ((TI k ℓ p P ×ˢ TI k ℓ p P).filter (Sol k) ∪
          (TII k ℓ p P ×ˢ vinoBox ℓ P).filter (Sol k)) ∪
          (vinoBox ℓ P ×ˢ TII k ℓ p P).filter (Sol k) := by
      intro q hq
      simp only [mem_filter, mem_product, mem_union] at hq ⊢
      obtain ⟨⟨h1, h2⟩, h3⟩ := hq
      by_cases hy : q.1 ∈ TII k ℓ p P
      · exact Or.inl (Or.inr ⟨⟨hy, h2⟩, h3⟩)
      · by_cases hz : q.2 ∈ TII k ℓ p P
        · exact Or.inr ⟨⟨h1, hz⟩, h3⟩
        · refine Or.inl (Or.inl ⟨⟨?_, ?_⟩, h3⟩)
          · simp only [TI, TII, mem_filter] at hy ⊢
            exact ⟨h1, fun h => hy ⟨h1, h⟩⟩
          · simp only [TI, TII, mem_filter] at hz ⊢
            exact ⟨h2, fun h => hz ⟨h2, h⟩⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  omega

theorem exists_perm_extend {k N : ℕ} (ι : Fin k → Fin (k + N)) (hι : Function.Injective ι) :
    ∃ σ : Equiv.Perm (Fin (k + N)), ∀ i, σ (Fin.castAdd N i) = ι i := by
  classical
  let f : Fin (k + N) → Fin (k + N) := fun i => if h : i.val < k then ι ⟨i, h⟩ else i
  have hf : ∀ i : Fin k, f (Fin.castAdd N i) = ι i := by
    intro i
    simp [f]
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (α := Fin (k + N)) (β := Fin (k + N))
    (t := Finset.univ) (by simp) (s := (Finset.univ : Finset (Fin k)).image (Fin.castAdd N))
    (f := f) (by intro x _; simp) (by
      intro a ha b hb hab
      simp only [coe_image, coe_univ, Set.image_univ, Set.mem_range] at ha hb
      obtain ⟨a', rfl⟩ := ha
      obtain ⟨b', rfl⟩ := hb
      rw [hf, hf] at hab
      rw [hι hab])
  refine ⟨g.trans (Equiv.subtypeUnivEquiv (fun x => mem_univ x)), fun i => ?_⟩
  have := hg (Fin.castAdd N i) (mem_image_of_mem _ (mem_univ i))
  simp only [Equiv.trans_apply, Equiv.subtypeUnivEquiv_apply]
  rw [this, hf]

theorem exists_iota (k N p P : ℕ) [NeZero p] {y : Fin (k + N) → ℕ} (hy : y ∈ TI k (k + N) p P) :
    ∃ ι : Fin k → Fin (k + N),
      (∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ (y (ι h₁) : ℤ) - y (ι h₂)) ∧
      ∃ σ : Equiv.Perm (Fin (k + N)), ∀ i, σ (Fin.castAdd N i) = ι i := by
  classical
  simp only [TI, mem_filter, not_lt] at hy
  set V := univ.image fun i => (y i : ZMod p) with hV
  have hcard : Fintype.card (Fin k) ≤ Fintype.card V := by
    simpa using hy.2
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard
  have hex : ∀ h : Fin k, ∃ i : Fin (k + N), (y i : ZMod p) = (emb h : ZMod p) := by
    intro h
    obtain ⟨i, _, hi⟩ := mem_image.1 (emb h).2
    exact ⟨i, hi⟩
  choose ι hι using hex
  have hinj : Function.Injective fun h => (y (ι h) : ZMod p) := by
    intro a b hab
    simp only [hι] at hab
    exact emb.injective (Subtype.ext hab)
  have hι_inj : Function.Injective ι := fun a b hab => hinj (by simp [hab])
  refine ⟨ι, fun h₁ h₂ hne hd => hne (hinj ?_), exists_perm_extend ι hι_inj⟩
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hd
  push_cast at this
  exact sub_eq_zero.1 this

theorem comp_mem_T0 {k N p P : ℕ} {y : Fin (k + N) → ℕ} (hy : y ∈ vinoBox (k + N) P)
    {ι : Fin k → Fin (k + N)}
    (hι : ∀ h₁ h₂ : Fin k, h₁ ≠ h₂ → ¬ (p : ℤ) ∣ (y (ι h₁) : ℤ) - y (ι h₂))
    {σ : Equiv.Perm (Fin (k + N))} (hσ : ∀ i, σ (Fin.castAdd N i) = ι i) :
    y ∘ σ ∈ T0 k N p P := by
  unfold T0
  rw [mem_appendSet]
  simp only [vinoBox, Fintype.mem_piFinset] at hy
  refine ⟨?_, ?_⟩
  · unfold Dset
    rw [mem_filter]
    refine ⟨?_, fun h₁ h₂ hne => ?_⟩
    · simp only [vinoBox, Fintype.mem_piFinset]
      exact fun i => hy _
    · simpa [Function.comp_apply, hσ] using hι h₁ h₂ hne
  · simp only [vinoBox, Fintype.mem_piFinset]
    exact fun i => hy _

theorem cnt_TI_le (k N p P : ℕ) [NeZero p] :
    cnt k (TI k (k + N) p P) (TI k (k + N) p P) ≤
      (k + N) ^ (2 * k) * cnt k (T0 k N p P) (T0 k N p P) := by
  classical
  let σs : Finset (Equiv.Perm (Fin (k + N))) :=
    (univ : Finset (Fin k → Fin (k + N))).image fun ι =>
      if h : ∃ σ : Equiv.Perm (Fin (k + N)), ∀ i, σ (Fin.castAdd N i) = ι i then
        (Classical.choose h)⁻¹ else 1
  have hcover : TI k (k + N) p P ⊆ σs.biUnion fun τ => permImg τ (T0 k N p P) := by
    intro y hy
    obtain ⟨ι, hι, hσ⟩ := exists_iota k N p P hy
    rw [mem_biUnion]
    obtain ⟨σ0, hσ0⟩ : ∃ σ0 : Equiv.Perm (Fin (k + N)), σ0 = Classical.choose hσ := ⟨_, rfl⟩
    have hspec : ∀ i, σ0 (Fin.castAdd N i) = ι i := by
      rw [hσ0]
      exact Classical.choose_spec hσ
    refine ⟨σ0⁻¹, ?_, ?_⟩
    · refine mem_image.2 ⟨ι, mem_univ _, ?_⟩
      simp [hσ, hσ0]
    · unfold permImg
      rw [mem_image]
      refine ⟨y ∘ σ0, comp_mem_T0 (TI_subset _ _ _ _ hy) hι hspec, ?_⟩
      funext i
      simp
  have hcard : σs.card ≤ (k + N) ^ k := by
    calc σs.card ≤ (univ : Finset (Fin k → Fin (k + N))).card := Finset.card_image_le
      _ = (k + N) ^ k := by simp [Finset.card_univ]
  calc cnt k (TI k (k + N) p P) (TI k (k + N) p P)
      ≤ ∑ τ ∈ σs, ∑ τ' ∈ σs, cnt k (permImg τ (T0 k N p P)) (permImg τ' (T0 k N p P)) :=
        cnt_biUnion_le k σs σs _ _ _ _ hcover hcover
    _ = ∑ _τ ∈ σs, ∑ _τ' ∈ σs, cnt k (T0 k N p P) (T0 k N p P) := by
        simp only [cnt_permImg]
    _ = σs.card * σs.card * cnt k (T0 k N p P) (T0 k N p P) := by
        simp only [Finset.sum_const, smul_eq_mul]
        ring
    _ ≤ (k + N) ^ k * (k + N) ^ k * cnt k (T0 k N p P) (T0 k N p P) := by gcongr
    _ = _ := by ring

/-- **IK Lemma 8.24, counting form**: for a prime `p > k` and `q = ⌊P/p⌋ + 1`,
`J_{k+N,k}(P) ≤ [ℓ^{2k} p^{2N} K + 2 k^ℓ p^{k+ℓ+1} q^{2k}] J_{N,k}(q)` where
`ℓ = k + N` and `K = k! (p^k + P)^k P^k / p^{k(k+1)/2}`. -/
theorem lemma_8_24 (hpad : VinoPadic) (k N p P : ℕ) (hpp : p.Prime) (hkp : k < p)
    (hP : 1 ≤ P) :
    (vinoJ (k + N) k P : ℝ) ≤
      (((k + N : ℕ) : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * N) *
        ((k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k /
          (p : ℝ) ^ (k * (k + 1) / 2))) +
      2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p *
        ((P / p + 1 : ℕ) : ℝ) ^ (2 * k))) * (vinoJ N k (P / p + 1) : ℝ) := by
  have : NeZero p := ⟨hpp.ne_zero⟩
  have hsplit := cnt_split k (k + N) p P
  have h1 : (cnt k (TI k (k + N) p P) (TI k (k + N) p P) : ℝ) ≤
      ((k + N : ℕ) : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * N) *
        ((k.factorial : ℝ) * ((p : ℝ) ^ k + P) ^ k * (P : ℝ) ^ k /
          (p : ℝ) ^ (k * (k + 1) / 2)) * (vinoJ N k (P / p + 1) : ℝ)) := by
    have h := cnt_TI_le k N p P
    have h' : (cnt k (TI k (k + N) p P) (TI k (k + N) p P) : ℝ) ≤
        ((k + N : ℕ) : ℝ) ^ (2 * k) * (cnt k (T0 k N p P) (T0 k N p P) : ℝ) := by
      exact_mod_cast h
    refine h'.trans ?_
    gcongr
    exact cnt_T0_le hpad k N p P hpp hkp hP
  have h2 : (cnt k (TII k (k + N) p P) (vinoBox (k + N) P) : ℝ) ≤
      (k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p *
        ((P / p + 1 : ℕ) : ℝ) ^ (2 * k) * (vinoJ N k (P / p + 1) : ℝ) := by
    have h := cnt_TII_le k (k + N) p P hP
    have hU : ((Uset k (k + N) p).card : ℝ) ≤ (k : ℝ) ^ (k + N) * (p : ℝ) ^ k := by
      exact_mod_cast card_Uset_le k (k + N) p
    have hu0 : ∀ u : ZMod p, cnt k (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u)
        (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u) ≤
        (P / p + 1) ^ (2 * k) * vinoJ N k (P / p + 1) :=
      fun u => (cnt_cls_le k (k + N) p P (good_clsZ p u)).trans (vinoJ_add_le k N (P / p + 1))
    generalize P / p + 1 = q at hu0 ⊢
    have hu : ∀ u : ZMod p, (cnt k (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u)
        (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u) : ℝ) ≤
        (q : ℝ) ^ (2 * k) * (vinoJ N k q : ℝ) := by
      intro u
      exact_mod_cast hu0 u
    have hsum : ∑ u : ZMod p, (cnt k (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u)
        (Fintype.piFinset fun _ : Fin (k + N) => clsZ p P u) : ℝ) ≤
        (p : ℝ) * ((q : ℝ) ^ (2 * k) * (vinoJ N k q : ℝ)) := by
      calc _ ≤ ∑ _u : ZMod p, (q : ℝ) ^ (2 * k) * (vinoJ N k q : ℝ) :=
            Finset.sum_le_sum fun u _ => hu u
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    refine h.trans ?_
    calc _ ≤ ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k) * (p : ℝ) ^ (k + N) *
          ((p : ℝ) * ((q : ℝ) ^ (2 * k) * (vinoJ N k q : ℝ))) := by
          gcongr
      _ = _ := by ring
  have h3 : (vinoJ (k + N) k P : ℝ) ≤ (cnt k (TI k (k + N) p P) (TI k (k + N) p P) : ℝ) +
      2 * (cnt k (TII k (k + N) p P) (vinoBox (k + N) P) : ℝ) := by
    exact_mod_cast hsplit
  calc _ ≤ _ := h3
    _ ≤ _ := add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
    _ = _ := by ring

/-! ### Elementary estimates -/

theorem exists_prime_between (r : ℝ) (hr : 2 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ r < p ∧ (p : ℝ) ≤ 3 * r := by
  have hn : ⌈r⌉₊ ≠ 0 := by
    rw [Ne, Nat.ceil_eq_zero, not_le]
    linarith
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul ⌈r⌉₊ hn
  refine ⟨p, hp, ?_, ?_⟩
  · have : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
    have h3 : (⌈r⌉₊ : ℝ) < p := by exact_mod_cast h1
    linarith
  · have h3 : (p : ℝ) ≤ 2 * (⌈r⌉₊ : ℝ) := by exact_mod_cast h2
    have h4 : (⌈r⌉₊ : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
    linarith

theorem pow_le_eight_pow {k l : ℕ} (h : k * k ≤ l) : (l : ℝ) ^ k ≤ 8 ^ l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 8) (n := l)
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set a : ℝ := (l : ℝ) / k with ha
  have hl : (l : ℝ) = k * a := by rw [ha]; field_simp
  have hka : (k : ℝ) ≤ a := by
    rw [ha, le_div_iff₀ hk']
    exact_mod_cast h
  have ha0 : 0 ≤ a := le_trans hk'.le hka
  have h1 : (l : ℝ) ≤ a ^ 2 := by rw [hl]; nlinarith
  have h2 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have h3 : (l : ℝ) ≤ Real.exp a ^ 2 := h1.trans (pow_le_pow_left₀ ha0 h2 2)
  have h4 : (l : ℝ) ^ k ≤ Real.exp (2 * (l : ℝ)) := by
    calc (l : ℝ) ^ k ≤ (Real.exp a ^ 2) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) h3 k
      _ = Real.exp (2 * (l : ℝ)) := by
          rw [← pow_mul, ← Real.exp_nat_mul, hl]
          congr 1
          push_cast
          ring
  have h5 : Real.exp (2 * (l : ℝ)) ≤ 8 ^ l := by
    rw [mul_comm, Real.exp_nat_mul]
    refine pow_le_pow_left₀ (Real.exp_nonneg _) ?_ l
    have := Real.exp_one_lt_d9
    have h6 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h6]
    nlinarith [Real.exp_pos 1]
  exact h4.trans h5

theorem vinoJ_mono (ℓ k : ℕ) {q Q : ℕ} (h : q ≤ Q) : vinoJ ℓ k q ≤ vinoJ ℓ k Q := by
  rw [cnt_vinoJ, cnt_vinoJ]
  refine cnt_mono k ?_ ?_ <;>
  · intro y hy
    simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
    exact fun i => ⟨(hy i).1, (hy i).2.trans h⟩

theorem vinoJ_le (ℓ k P : ℕ) : vinoJ ℓ k P ≤ P ^ (2 * ℓ) := by
  rw [cnt_vinoJ]
  unfold cnt
  calc _ ≤ (vinoBox ℓ P ×ˢ vinoBox ℓ P).card := Finset.card_filter_le _ _
    _ = P ^ (2 * ℓ) := by
        rw [Finset.card_product, card_vinoBox, ← pow_add]
        ring_nf

theorem term1_le (k N p c : ℕ) (r : ℝ) (hr0 : 0 < r) (hp1 : r ≤ p) (hp2 : (p : ℝ) ≤ 3 * r)
    (hc : c ≤ k * k + 2 * N) :
    (p : ℝ) ^ (2 * N) * ((k.factorial : ℝ) * ((p : ℝ) ^ k + r ^ k) ^ k * (r ^ k) ^ k /
        (p : ℝ) ^ c) ≤
      (k.factorial : ℝ) * 2 ^ k * 3 ^ (k * k + 2 * N - c) * r ^ (2 * (k * k) + 2 * N - c) := by
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hr0 hp1
  have hpk : r ^ k ≤ (p : ℝ) ^ k := pow_le_pow_left₀ hr0.le hp1 k
  have h1 : ((p : ℝ) ^ k + r ^ k) ^ k ≤ (2 * (p : ℝ) ^ k) ^ k :=
    pow_le_pow_left₀ (by positivity) (by linarith) k
  set e := k * k + 2 * N - c with he
  have hpe : (p : ℝ) ^ (2 * N) * (p : ℝ) ^ (k * k) / (p : ℝ) ^ c = (p : ℝ) ^ e := by
    have : 2 * N + k * k = e + c := by omega
    rw [← pow_add, this, pow_add]
    field_simp
  have h2 : (p : ℝ) ^ e ≤ (3 * r) ^ e := pow_le_pow_left₀ hp0.le hp2 e
  have hfac : (0 : ℝ) ≤ (k.factorial : ℝ) := Nat.cast_nonneg _
  have hexp : 2 * (k * k) + 2 * N - c = k * k + e := by omega
  calc (p : ℝ) ^ (2 * N) * ((k.factorial : ℝ) * ((p : ℝ) ^ k + r ^ k) ^ k * (r ^ k) ^ k /
        (p : ℝ) ^ c)
      ≤ (p : ℝ) ^ (2 * N) * ((k.factorial : ℝ) * (2 * (p : ℝ) ^ k) ^ k * (r ^ k) ^ k /
        (p : ℝ) ^ c) := by gcongr
    _ = (k.factorial : ℝ) * 2 ^ k * (r ^ k) ^ k *
        ((p : ℝ) ^ (2 * N) * (p : ℝ) ^ (k * k) / (p : ℝ) ^ c) := by
        rw [mul_pow, ← pow_mul]
        ring
    _ = (k.factorial : ℝ) * 2 ^ k * (r ^ k) ^ k * (p : ℝ) ^ e := by rw [hpe]
    _ ≤ (k.factorial : ℝ) * 2 ^ k * (r ^ k) ^ k * (3 * r) ^ e := by gcongr
    _ = _ := by
        rw [hexp, mul_pow, pow_add, ← pow_mul]
        ring

theorem kpow_le {k ℓ g c : ℕ} (hk : 2 ≤ k) (r : ℝ) (hr : (k : ℝ) ^ 4 ≤ r)
    (hc : 2 * c = k * (k + 1)) (hg : g + k + 1 + c = ℓ) (hℓ : k * k + k ≤ ℓ) :
    (k : ℝ) ^ ℓ ≤ 3 ^ ℓ * r ^ g := by
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  rcases Nat.lt_or_ge k 4 with hk4 | hk4
  · have h1 : (k : ℝ) ≤ 3 := by exact_mod_cast (by omega : k ≤ 3)
    calc (k : ℝ) ^ ℓ ≤ 3 ^ ℓ := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 ℓ
      _ = 3 ^ ℓ * 1 := by ring
      _ ≤ 3 ^ ℓ * r ^ g := by gcongr; exact one_le_pow₀ hr1
  · have hkk : 4 * k ≤ k * k := Nat.mul_le_mul_right k hk4
    have h4g : ℓ ≤ 4 * g := by nlinarith
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
    calc (k : ℝ) ^ ℓ ≤ (k : ℝ) ^ (4 * g) := pow_le_pow_right₀ hk1 h4g
      _ = ((k : ℝ) ^ 4) ^ g := by rw [← pow_mul]
      _ ≤ r ^ g := pow_le_pow_left₀ (by positivity) hr g
      _ = 1 * r ^ g := by ring
      _ ≤ 3 ^ ℓ * r ^ g := by
          gcongr
          exact one_le_pow₀ (by norm_num)

theorem term2_le (k N p c : ℕ) (r q : ℝ) (hk : 2 ≤ k) (hN : k * k ≤ N) (hr : (k : ℝ) ^ 4 ≤ r)
    (hp1 : r ≤ p) (hp2 : (p : ℝ) ≤ 3 * r) (hq0 : 0 ≤ q) (hq : q * r ≤ 2 * r ^ k)
    (hc : 2 * c = k * (k + 1)) :
    2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p * q ^ (2 * k)) ≤
      (2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N)) * r ^ (2 * (k * k) + 2 * N - c) := by
  have hr1 : 1 ≤ r := by
    have : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  have hr0 : 0 < r := by linarith
  have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hr0 hp1
  have hkk : k * k + k = 2 * c := by rw [hc]; ring
  have hk2 : k + 2 ≤ k * k := by nlinarith
  set g := N - 1 - c with hgdef
  have hg : g + k + 1 + c = k + N := by omega
  have hkp := kpow_le (k := k) (ℓ := k + N) (g := g) (c := c) hk r hr hc hg (by omega)
  have hexp : g + (k + (k + N) + 1 + 2 * (k * k)) = (2 * (k * k) + 2 * N - c) + 2 * k := by
    omega
  have hr2 : (0 : ℝ) < r ^ (2 * k) := by positivity
  refine le_of_mul_le_mul_right ?_ hr2
  have hqr : (q * r) ^ (2 * k) ≤ (2 * r ^ k) ^ (2 * k) :=
    pow_le_pow_left₀ (by positivity) hq _
  have hpp : (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p ≤ (3 * r) ^ (k + (k + N) + 1) := by
    have : (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p = (p : ℝ) ^ (k + (k + N) + 1) := by
      rw [pow_succ, pow_add, pow_add, pow_add]
    rw [this]
    exact pow_le_pow_left₀ hp0.le hp2 _
  calc 2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p * q ^ (2 * k)) *
        r ^ (2 * k)
      = 2 * (k : ℝ) ^ (k + N) * ((p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p) * (q * r) ^ (2 * k) := by
        rw [mul_pow]; ring
    _ ≤ 2 * (k : ℝ) ^ (k + N) * (3 * r) ^ (k + (k + N) + 1) * (2 * r ^ k) ^ (2 * k) := by
        gcongr
    _ = 2 * (k : ℝ) ^ (k + N) * 3 ^ (k + (k + N) + 1) * 4 ^ k *
        r ^ (k + (k + N) + 1 + 2 * (k * k)) := by
        rw [mul_pow, mul_pow, ← pow_mul, pow_add r (k + (k + N) + 1), show (4 : ℝ) ^ k =
          2 ^ (2 * k) by rw [pow_mul]; norm_num]
        ring_nf
    _ ≤ 2 * (3 ^ (k + N) * r ^ g) * 3 ^ (k + (k + N) + 1) * 4 ^ k *
        r ^ (k + (k + N) + 1 + 2 * (k * k)) := by gcongr
    _ = (2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N)) *
        r ^ (g + (k + (k + N) + 1 + 2 * (k * k))) := by
        rw [pow_add r g]; ring
    _ = _ := by rw [hexp, pow_add r (2 * (k * k) + 2 * N - c) (2 * k)]; ring

theorem const_le (k N c : ℕ) (hk : 2 ≤ k) (hN : k * k ≤ N) :
    ((k + N : ℕ) : ℝ) ^ (2 * k) * (k.factorial : ℝ) * 2 ^ k * 3 ^ (k * k + 2 * N - c) +
      2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N) ≤ (2 : ℝ) ^ (16 * (k + N)) := by
  set l := k + N with hl
  have hl1 : 1 ≤ l := by omega
  have hkl : k ≤ l := by omega
  have h8 : (l : ℝ) ^ k ≤ 2 ^ (3 * l) := by
    have := pow_le_eight_pow (k := k) (l := l) (by omega)
    rwa [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul] at this
  have h1 : (l : ℝ) ^ (2 * k) ≤ 2 ^ (6 * l) := by
    calc (l : ℝ) ^ (2 * k) = ((l : ℝ) ^ k) ^ 2 := by rw [← pow_mul]; ring_nf
      _ ≤ (2 ^ (3 * l)) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
      _ = 2 ^ (6 * l) := by rw [← pow_mul]; ring_nf
  have h2 : (k.factorial : ℝ) ≤ 2 ^ (3 * l) := by
    calc (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      _ ≤ (l : ℝ) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hkl) k
      _ ≤ _ := h8
  have h3 : (2 : ℝ) ^ k ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hkl
  have h4 : (3 : ℝ) ^ (k * k + 2 * N - c) ≤ 2 ^ (5 * l) := by
    calc (3 : ℝ) ^ (k * k + 2 * N - c) ≤ 3 ^ (3 * l) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 27 ^ l := by rw [pow_mul]; norm_num
      _ ≤ 32 ^ l := pow_le_pow_left₀ (by norm_num) (by norm_num) l
      _ = 2 ^ (5 * l) := by rw [pow_mul]; norm_num
  have hA : ((l : ℕ) : ℝ) ^ (2 * k) * (k.factorial : ℝ) * 2 ^ k * 3 ^ (k * k + 2 * N - c) ≤
      2 ^ (15 * l) := by
    calc _ ≤ (2 : ℝ) ^ (6 * l) * 2 ^ (3 * l) * 2 ^ l * 2 ^ (5 * l) := by gcongr
      _ = 2 ^ (15 * l) := by rw [← pow_add, ← pow_add, ← pow_add]; ring_nf
  have hB : 2 * (3 : ℝ) ^ (k + l + 1) * 4 ^ k * 3 ^ l ≤ 2 ^ (15 * l) := by
    have e1 : (3 : ℝ) ^ (k + l + 1) ≤ 3 ^ (2 * l + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : (4 : ℝ) ^ k ≤ 4 ^ l := pow_le_pow_right₀ (by norm_num) hkl
    calc 2 * (3 : ℝ) ^ (k + l + 1) * 4 ^ k * 3 ^ l ≤ 2 * 3 ^ (2 * l + 1) * 4 ^ l * 3 ^ l := by
          gcongr
      _ = 6 * (108 : ℝ) ^ l := by
          rw [pow_succ, pow_mul]
          have : (108 : ℝ) ^ l = 9 ^ l * 4 ^ l * 3 ^ l := by
            rw [← mul_pow, ← mul_pow]; norm_num
          rw [this]
          ring
      _ ≤ 2 ^ (3 * l) * (2 ^ 7) ^ l := by
          gcongr
          · calc (6 : ℝ) ≤ 2 ^ 3 := by norm_num
              _ ≤ 2 ^ (3 * l) := pow_le_pow_right₀ (by norm_num) (by omega)
          · norm_num
      _ = 2 ^ (10 * l) := by rw [← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (15 * l) := pow_le_pow_right₀ (by norm_num) (by omega)
  calc _ ≤ (2 : ℝ) ^ (15 * l) + 2 ^ (15 * l) := add_le_add hA hB
    _ = 2 ^ (15 * l + 1) := by ring
    _ ≤ 2 ^ (16 * l) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem two_mul_tri (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd

/-- The recursion step: IK (8.86) with the `Q = ⌈P^{1-1/k}⌉` bookkeeping. -/
theorem step_bound (hpad : VinoPadic) (k N : ℕ) (hk : 2 ≤ k) (hN : k * k ≤ N) (P : ℕ)
    (hP : k ^ (4 * k) ≤ P) :
    (vinoJ (k + N) k P : ℝ) ≤ (2 : ℝ) ^ (16 * (k + N)) *
      (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
      (vinoJ N k ⌈(P : ℝ) ^ (1 - 1 / (k : ℝ))⌉₊ : ℝ) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hPk : (k : ℝ) ^ (4 * k) ≤ (P : ℝ) := by exact_mod_cast hP
  have hPpos : 0 < (P : ℝ) := lt_of_lt_of_le (by positivity) hPk
  have hP1 : 1 ≤ P := by
    have : (1 : ℝ) ≤ (P : ℝ) := le_trans (one_le_pow₀ (by linarith)) hPk
    exact_mod_cast this
  set r : ℝ := (P : ℝ) ^ ((1 : ℝ) / k) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hPpos _
  have hrk : r ^ k = (P : ℝ) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul hPpos.le, one_div_mul_cancel hk0.ne',
      Real.rpow_one]
  have hr4 : (k : ℝ) ^ 4 ≤ r := by
    refine le_of_pow_le_pow_left₀ (by omega : k ≠ 0) hr0.le ?_
    rw [hrk, ← pow_mul]
    exact hPk
  have hk4 : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (k : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hk2 4
  have hr16 : 16 ≤ r := hk4.trans hr4
  obtain ⟨p, hpp, hp1, hp2⟩ := exists_prime_between r (by linarith)
  have hkp : k < p := by
    have : (k : ℝ) < p := by
      calc (k : ℝ) ≤ (k : ℝ) ^ 4 := by
            calc (k : ℝ) = (k : ℝ) ^ 1 := by ring
              _ ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        _ ≤ r := hr4
        _ < p := hp1
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := by linarith
  have hL := lemma_8_24 hpad k N p P hpp hkp hP1
  -- the quantity `q`
  have hqlt : ((P / p : ℕ) : ℝ) < (P : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    have h1 : (P : ℝ) ^ (1 - 1 / (k : ℝ)) = (P : ℝ) / r := by
      rw [Real.rpow_sub hPpos, Real.rpow_one, hr, one_div]
    rw [h1]
    calc ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / p := Nat.cast_div_le
      _ < (P : ℝ) / r := div_lt_div_of_pos_left hPpos hr0 hp1
  have hqQ : P / p + 1 ≤ ⌈(P : ℝ) ^ (1 - 1 / (k : ℝ))⌉₊ := Nat.lt_ceil.2 hqlt
  have hqr : ((P / p + 1 : ℕ) : ℝ) * r ≤ 2 * r ^ k := by
    have h1 : ((P / p : ℕ) : ℝ) * r ≤ (P : ℝ) := by
      have : ((P / p : ℕ) : ℝ) ≤ (P : ℝ) / p := Nat.cast_div_le
      calc ((P / p : ℕ) : ℝ) * r ≤ (P : ℝ) / p * r := by gcongr
        _ ≤ (P : ℝ) := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hp0]
            exact mul_le_mul_of_nonneg_left hp1.le hPpos.le
    have h2 : r ≤ r ^ k := by
      calc r = r ^ 1 := by ring
        _ ≤ r ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    push_cast
    rw [hrk] at h2 ⊢
    nlinarith
  set c := k * (k + 1) / 2 with hcdef
  have hc : 2 * c = k * (k + 1) := two_mul_tri k
  have hcle : c ≤ k * k + 2 * N := by nlinarith
  have hq0 : (0 : ℝ) ≤ ((P / p + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := term1_le k N p c r hr0 hp1.le hp2 hcle
  have h2 := term2_le k N p c r ((P / p + 1 : ℕ) : ℝ) hk hN hr4 hp1.le hp2 hq0 hqr hc
  have h3 := const_le k N c hk hN
  have hrn : 0 ≤ r ^ (2 * (k * k) + 2 * N - c) := by positivity
  rw [← hrk] at hL
  have hbr : ((k + N : ℕ) : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * N) *
        ((k.factorial : ℝ) * ((p : ℝ) ^ k + r ^ k) ^ k * (r ^ k) ^ k / (p : ℝ) ^ c)) +
      2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p *
        ((P / p + 1 : ℕ) : ℝ) ^ (2 * k)) ≤
      (2 : ℝ) ^ (16 * (k + N)) * r ^ (2 * (k * k) + 2 * N - c) := by
    calc _ ≤ ((k + N : ℕ) : ℝ) ^ (2 * k) * ((k.factorial : ℝ) * 2 ^ k *
          3 ^ (k * k + 2 * N - c) * r ^ (2 * (k * k) + 2 * N - c)) +
          (2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N)) *
            r ^ (2 * (k * k) + 2 * N - c) := add_le_add (by gcongr) h2
      _ = (((k + N : ℕ) : ℝ) ^ (2 * k) * (k.factorial : ℝ) * 2 ^ k *
          3 ^ (k * k + 2 * N - c) + 2 * 3 ^ (k + (k + N) + 1) * 4 ^ k * 3 ^ (k + N)) *
            r ^ (2 * (k * k) + 2 * N - c) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 hrn
  have hrX : r ^ (2 * (k * k) + 2 * N - c) =
      (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    have hcR : (2 : ℝ) * c = k * (k + 1) := by exact_mod_cast hc
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    nlinarith
  calc (vinoJ (k + N) k P : ℝ)
      ≤ (((k + N : ℕ) : ℝ) ^ (2 * k) * ((p : ℝ) ^ (2 * N) *
        ((k.factorial : ℝ) * ((p : ℝ) ^ k + r ^ k) ^ k * (r ^ k) ^ k / (p : ℝ) ^ c)) +
      2 * ((k : ℝ) ^ (k + N) * (p : ℝ) ^ k * (p : ℝ) ^ (k + N) * p *
        ((P / p + 1 : ℕ) : ℝ) ^ (2 * k))) * (vinoJ N k (P / p + 1) : ℝ) := hL
    _ ≤ ((2 : ℝ) ^ (16 * (k + N)) * r ^ (2 * (k * k) + 2 * N - c)) *
        (vinoJ N k (P / p + 1) : ℝ) := mul_le_mul_of_nonneg_right hbr (Nat.cast_nonneg _)
    _ ≤ ((2 : ℝ) ^ (16 * (k + N)) * r ^ (2 * (k * k) + 2 * N - c)) *
        (vinoJ N k ⌈(P : ℝ) ^ (1 - 1 / (k : ℝ))⌉₊ : ℝ) := by
        gcongr
        exact vinoJ_mono N k hqQ
    _ = _ := by rw [hrX]

/-! ### The induction on `m` -/

/-- The statement of `VinoMVT` for fixed `k`, `m`, with `C₁ = 2^18` and `C₂ = 4`. -/
def Claim (k m : ℕ) : Prop :=
  ∀ ℓ P : ℕ, k * (k + m) ≤ ℓ →
    (k : ℝ) ^ (4 * (k : ℝ) * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P →
    (vinoJ ℓ k P : ℝ) ≤ ((2 : ℝ) ^ 18) ^ (ℓ * m) *
      (P : ℝ) ^ ((2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * (1 - 1 / (k : ℝ)) ^ m)

theorem claim_zero (k : ℕ) (hk : 2 ≤ k) : Claim k 0 := by
  intro ℓ P hℓ hP
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hP0 : (0 : ℝ) < P := by
    refine lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hP
  simp only [Nat.mul_zero, pow_zero, one_mul, mul_one]
  have h1 : (2 * (ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2) = ((2 * ℓ : ℕ) : ℝ) := by
    push_cast; ring
  rw [h1, Real.rpow_natCast]
  exact_mod_cast vinoJ_le ℓ k P

theorem claim_succ (hpad : VinoPadic) (k : ℕ) (hk : 2 ≤ k) (m : ℕ) (ih : Claim k m) :
    Claim k (m + 1) := by
  intro ℓ P hℓ hP
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkl : k ≤ ℓ := by nlinarith
  obtain ⟨N, rfl⟩ : ∃ N, ℓ = k + N := ⟨ℓ - k, by omega⟩
  have hN : k * (k + m) ≤ N := by nlinarith
  have hNk : k * k ≤ N := by nlinarith
  set θ : ℝ := 1 - 1 / (k : ℝ) with hθ
  have hθ0 : 0 < θ := by
    rw [hθ]
    have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hk2
    linarith
  have hθ1 : θ ≤ 1 := by
    rw [hθ]
    have : 0 < 1 / (k : ℝ) := by positivity
    linarith
  -- the exponent `a = θ^(-(m+1))`
  set a : ℝ := θ ^ (-((m + 1 : ℕ) : ℤ)) with ha
  have ha1 : 1 ≤ a := by
    rw [ha, zpow_neg, zpow_natCast]
    exact one_le_inv₀ (pow_pos hθ0 _) |>.2 (pow_le_one₀ hθ0.le hθ1)
  have haθ : a * θ = θ ^ (-(m : ℤ)) := by
    rw [ha, ← zpow_add_one₀ hθ0.ne']
    congr 1
    push_cast
    ring
  have hP' : (k : ℝ) ^ (4 * (k : ℝ) * a) ≤ P := by simpa [ha] using hP
  have hPnat : k ^ (4 * k) ≤ P := by
    have h1 : (k : ℝ) ^ (4 * k) ≤ (k : ℝ) ^ (4 * (k : ℝ) * a) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
      push_cast
      nlinarith
    have : ((k ^ (4 * k) : ℕ) : ℝ) ≤ P := by
      push_cast
      exact h1.trans hP'
    exact_mod_cast this
  have hPpos : (1 : ℝ) ≤ P := by
    have : 1 ≤ P := le_trans (Nat.one_le_pow _ _ (by omega)) hPnat
    exact_mod_cast this
  have hstep : (vinoJ (k + N) k P : ℝ) ≤ (2 : ℝ) ^ (16 * (k + N)) *
      (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
      (vinoJ N k ⌈(P : ℝ) ^ θ⌉₊ : ℝ) := step_bound hpad k N hk hNk P hPnat
  set Q : ℕ := ⌈(P : ℝ) ^ θ⌉₊ with hQ
  have hPθ : (1 : ℝ) ≤ (P : ℝ) ^ θ := Real.one_le_rpow hPpos hθ0.le
  have hQ2 : (Q : ℝ) ≤ 2 * (P : ℝ) ^ θ := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ (P : ℝ) ^ θ)
    linarith
  have hQ3 : (k : ℝ) ^ (4 * (k : ℝ) * θ ^ (-(m : ℤ))) ≤ Q := by
    calc (k : ℝ) ^ (4 * (k : ℝ) * θ ^ (-(m : ℤ))) = ((k : ℝ) ^ (4 * (k : ℝ) * a)) ^ θ := by
          rw [← Real.rpow_mul hk0.le, ← haθ]
          congr 1
          ring
      _ ≤ (P : ℝ) ^ θ := Real.rpow_le_rpow (by positivity) hP' hθ0.le
      _ ≤ Q := Nat.le_ceil _
  have hIH := ih N Q hN hQ3
  set c : ℝ := (k : ℝ) * (k + 1) / 2 with hc
  set E : ℝ := (2 * (N : ℝ)) - c + c * θ ^ m with hE
  have hθm : θ ^ m ≤ 1 := pow_le_one₀ hθ0.le hθ1
  have hθm0 : 0 ≤ θ ^ m := pow_nonneg hθ0.le m
  have hc0 : 0 ≤ c := by positivity
  have hNk' : (k : ℝ) * k ≤ N := by exact_mod_cast hNk
  have hE0 : 0 ≤ E := by
    rw [hE]
    nlinarith
  have hE1 : E ≤ 2 * (N : ℝ) := by
    rw [hE]
    nlinarith
  have hP0 : (0 : ℝ) < P := by linarith
  have h2E : (2 : ℝ) ^ E ≤ 4 ^ N := by
    calc (2 : ℝ) ^ E ≤ (2 : ℝ) ^ (2 * (N : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hE1
      _ = 4 ^ N := by
          rw [show (2 * (N : ℝ)) = ((2 * N : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
            pow_mul]
          norm_num
  have hexp : (2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2 + θ * E =
      (2 * ((k + N : ℕ) : ℝ)) - k * (k + 1) / 2 + k * (k + 1) / 2 * θ ^ (m + 1) := by
    rw [hE, hc, pow_succ, hθ]
    push_cast
    field_simp
    ring
  have hconst : (2 : ℝ) ^ (16 * (k + N)) * ((2 : ℝ) ^ 18) ^ (N * m) * 4 ^ N ≤
      ((2 : ℝ) ^ 18) ^ ((k + N) * (m + 1)) := by
    have e1 : ((2 : ℝ) ^ 18) ^ (N * m) = 2 ^ (18 * (N * m)) := by rw [← pow_mul]
    have e2 : ((2 : ℝ) ^ 18) ^ ((k + N) * (m + 1)) = 2 ^ (18 * ((k + N) * (m + 1))) := by
      rw [← pow_mul]
    have e3 : (4 : ℝ) ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
    rw [e1, e2, e3, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.zero_le (k * m)])
  calc (vinoJ (k + N) k P : ℝ)
      ≤ (2 : ℝ) ^ (16 * (k + N)) * (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
        (vinoJ N k Q : ℝ) := hstep
    _ ≤ (2 : ℝ) ^ (16 * (k + N)) * (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
        (((2 : ℝ) ^ 18) ^ (N * m) * (Q : ℝ) ^ E) := by gcongr
    _ ≤ (2 : ℝ) ^ (16 * (k + N)) * (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) *
        (((2 : ℝ) ^ 18) ^ (N * m) * (2 * (P : ℝ) ^ θ) ^ E) := by
        gcongr
    _ = (2 : ℝ) ^ (16 * (k + N)) * ((2 : ℝ) ^ 18) ^ (N * m) * (2 : ℝ) ^ E *
        (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2 + θ * E) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hP0.le,
          Real.rpow_add hP0 ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2) (θ * E)]
        ring
    _ ≤ (2 : ℝ) ^ (16 * (k + N)) * ((2 : ℝ) ^ 18) ^ (N * m) * 4 ^ N *
        (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2 + θ * E) := by
        gcongr
    _ ≤ ((2 : ℝ) ^ 18) ^ ((k + N) * (m + 1)) *
        (P : ℝ) ^ ((2 * ((k + N : ℕ) : ℝ)) / k + (3 * k - 5) / 2 + θ * E) := by
        gcongr
    _ = _ := by rw [hexp]

end VinoMVT

/-- **IK Theorem 8.21** (Vinogradov's mean value theorem) from the `p`-adic count, with
`C₁ = 2^18` and `C₂ = 4`. -/
theorem vino_mvt_of_padic (hp : VinoPadic) : VinoMVT := by
  refine ⟨(2 : ℝ) ^ 18, 4, by norm_num, by norm_num, ?_⟩
  intro k m ℓ P hk _ hℓ hP
  have claim : ∀ m, VinoMVT.Claim k m := fun m =>
    Nat.rec (VinoMVT.claim_zero k hk) (fun m ih => VinoMVT.claim_succ hp k hk m ih) m
  exact claim m ℓ P hℓ hP

end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov.Holder (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's Hölder step (IK (8.76))

We prove `vino_holder : VinoHolder`: for `S = ∑_{x,y ≤ P} e(F(xy))` one has
`|S|^(2ℓ²) ≤ P^(4ℓ(ℓ-1)) J_{ℓ,k}(P)² ∏_{h ≤ k} vinoD (α_h) (ℓ P^h)`.

The proof follows IK, Steps III–IV: the `ℓ`-th power of the inner sum is regrouped according to
the power-sum vector `μ` with multiplicity `ν(μ)`; a unimodular twist turns `∑_x |T_x|^ℓ` into
`∑_μ ν(μ) |A(μ)|`; Hölder's inequality and the expansion of `∑_μ |A(μ)|^(2ℓ)` finish the proof.
-/

namespace Singmaster

open Finset
open scoped Real

namespace VinoHolder

/-! ### Elementary real inequalities -/

/-- Hölder in the form `(∑ ν a)^(2ℓ) ≤ (∑ ν)^(2ℓ-2) (∑ ν²) ∑ a^(2ℓ)`, `ℓ = m + 1`. -/
theorem holder_aux {ι : Type*} (s : Finset ι) (ν a : ι → ℝ) (hν : ∀ i ∈ s, 0 ≤ ν i)
    (ha : ∀ i ∈ s, 0 ≤ a i) (m : ℕ) :
    (∑ i ∈ s, ν i * a i) ^ (2 * (m + 1)) ≤
      (∑ i ∈ s, ν i) ^ (2 * m) * (∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1)) := by
  set N := ∑ i ∈ s, ν i with hN
  have hN0 : 0 ≤ N := Finset.sum_nonneg hν
  have h1 : (∑ i ∈ s, ν i * a i) ^ (m + 1) ≤ N ^ m * ∑ i ∈ s, ν i * a i ^ (m + 1) := by
    rcases hN0.eq_or_lt with h0 | hpos
    · have hz : ∀ i ∈ s, ν i = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg hν).1 h0.symm
      have : ∑ i ∈ s, ν i * a i = 0 := Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
      rw [this, zero_pow (Nat.succ_ne_zero m)]
      exact mul_nonneg (pow_nonneg hN0 _) (Finset.sum_nonneg fun i hi =>
        mul_nonneg (hν i hi) (pow_nonneg (ha i hi) _))
    · have hw := Real.pow_arith_mean_le_arith_mean_pow s (fun i => ν i / N) a
        (fun i hi => div_nonneg (hν i hi) hN0)
        (by rw [← Finset.sum_div, div_self hpos.ne']) ha (m + 1)
      have e1 : ∑ i ∈ s, ν i / N * a i = (∑ i ∈ s, ν i * a i) / N := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      have e2 : ∑ i ∈ s, ν i / N * a i ^ (m + 1) = (∑ i ∈ s, ν i * a i ^ (m + 1)) / N := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2, div_pow, div_le_div_iff₀ (by positivity) hpos] at hw
      refine le_of_mul_le_mul_right ?_ hpos
      calc (∑ i ∈ s, ν i * a i) ^ (m + 1) * N
          ≤ (∑ i ∈ s, ν i * a i ^ (m + 1)) * N ^ (m + 1) := hw
        _ = N ^ m * (∑ i ∈ s, ν i * a i ^ (m + 1)) * N := by ring
  have h2 : (∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 ≤
      (∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1)) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq s ν (fun i => a i ^ (m + 1))
    simpa [← pow_mul, mul_comm] using this
  have hnn : 0 ≤ (∑ i ∈ s, ν i * a i) ^ (m + 1) := by
    refine pow_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hν i hi) (ha i hi)) _
  calc (∑ i ∈ s, ν i * a i) ^ (2 * (m + 1))
      = ((∑ i ∈ s, ν i * a i) ^ (m + 1)) ^ 2 := by rw [← pow_mul]; ring_nf
    _ ≤ (N ^ m * ∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 := pow_le_pow_left₀ hnn h1 2
    _ = N ^ (2 * m) * (∑ i ∈ s, ν i * a i ^ (m + 1)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm m 2]
    _ ≤ N ^ (2 * m) * ((∑ i ∈ s, ν i ^ 2) * ∑ i ∈ s, a i ^ (2 * (m + 1))) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hN0 _)
    _ = _ := by ring

/-- A unimodular number rotating `w` to its norm. -/
theorem exists_unit_mul (w : ℂ) : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ζ * w = (‖w‖ : ℂ) := by
  by_cases hw : w = 0
  · exact ⟨1, by simp, by simp [hw]⟩
  · have hn : (‖w‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 hw
    refine ⟨(starRingEnd ℂ) w / (‖w‖ : ℂ), ?_, ?_⟩
    · rw [norm_div, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg (norm_nonneg _),
        div_self hn]
    · rw [div_mul_eq_mul_div, Complex.conj_mul']
      have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hn
      field_simp

/-! ### Reindexing -/

theorem prod_Icc_eq_prod_fin {M : Type*} [CommMonoid M] (k : ℕ) (f : ℕ → M) :
    ∏ h ∈ Icc 1 k, f h = ∏ i : Fin k, f (i + 1) := by
  have : Icc 1 k = Ico 1 (k + 1) := rfl
  rw [this, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel,
    ← Fin.prod_univ_eq_prod_range (fun i => f (1 + i)) k]
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm]

/-! ### The inner sums `T_x` and their `ℓ`-th powers -/

/-- The inner sum `T_x = ∑_{y ≤ P} e(F(xy))`. -/
noncomputable def Tsum (α : ℕ → ℝ) (k P x : ℕ) : ℂ :=
  ∑ y ∈ Icc 1 P, vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)

/-- The phase `e(∑_{h ≤ k} α_h μ_h x^h)`. -/
noncomputable def G (α : ℕ → ℝ) (k : ℕ) (μ : Fin k → ℤ) (x : ℕ) : ℂ :=
  vinoE (∑ i : Fin k, α ((i : ℕ) + 1) * (μ i : ℝ) * (x : ℝ) ^ ((i : ℕ) + 1))

theorem poly_split (α : ℕ → ℝ) (k x y : ℕ) :
    ∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j =
      α 0 + ∑ i : Fin k, α ((i : ℕ) + 1) * (x : ℝ) ^ ((i : ℕ) + 1) * (y : ℝ) ^ ((i : ℕ) + 1) := by
  rw [Finset.sum_range_succ', add_comm]
  have : ∑ i : Fin k, α ((i : ℕ) + 1) * (x : ℝ) ^ ((i : ℕ) + 1) * (y : ℝ) ^ ((i : ℕ) + 1) =
      ∑ i ∈ range k, α (i + 1) * (x : ℝ) ^ (i + 1) * (y : ℝ) ^ (i + 1) :=
    Fin.sum_univ_eq_sum_range (fun i => α (i + 1) * (x : ℝ) ^ (i + 1) * (y : ℝ) ^ (i + 1)) k
  rw [this]
  congr 1
  · simp
  · refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring

theorem term_eq (α : ℕ → ℝ) (k ℓ x : ℕ) (p : Fin ℓ → ℕ) :
    ∏ i : Fin ℓ, vinoE (∑ j ∈ range (k + 1), α j * ((x * p i : ℕ) : ℝ) ^ j) =
      vinoE (ℓ * α 0) * G α k (vinoPhi ℓ k p) x := by
  rw [G, ← vinoE_sum, ← vinoE_add]
  congr 1
  simp only [poly_split, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vinoPhi, vinoPow]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem Tsum_pow (α : ℕ → ℝ) (k P x ℓ : ℕ) :
    Tsum α k P x ^ ℓ = vinoE (ℓ * α 0) *
      ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℂ) * G α k μ x := by
  classical
  rw [Tsum, Finset.sum_pow']
  have h1 : ∑ p ∈ Fintype.piFinset fun _ : Fin ℓ => Icc 1 P,
      ∏ i : Fin ℓ, vinoE (∑ j ∈ range (k + 1), α j * ((x * p i : ℕ) : ℝ) ^ j) =
      ∑ p ∈ vinoBox ℓ P, vinoE (ℓ * α 0) * G α k (vinoPhi ℓ k p) x :=
    Finset.sum_congr rfl fun p _ => term_eq α k ℓ x p
  rw [h1, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comp (s := vinoBox ℓ P) (fun μ => G α k μ x) (vinoPhi ℓ k)]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [nsmul_eq_mul]
  rfl

/-! ### The twisted sums `A(μ)` and the first Hölder step -/

/-- The twisted sum `A(μ) = ∑_{x ≤ P} ζ_x e(∑_h α_h μ_h x^h)`. -/
noncomputable def Aof (α : ℕ → ℝ) (k P : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) : ℂ :=
  ∑ x ∈ Icc 1 P, ζ x * G α k μ x

theorem exists_twist (α : ℕ → ℝ) (k P ℓ : ℕ) :
    ∃ ζ : ℕ → ℂ, (∀ x, ‖ζ x‖ = 1) ∧
      ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ ℓ ≤
        ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k),
          (vinoNu ℓ k P μ : ℝ) * ‖Aof α k P ζ μ‖ := by
  set Timg := (vinoBox ℓ P).image (vinoPhi ℓ k) with hTimg
  set w : ℕ → ℂ := fun x => ∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * G α k μ x with hw
  have hT : ∀ x, ‖Tsum α k P x‖ ^ ℓ = ‖w x‖ := fun x => by
    rw [← norm_pow, Tsum_pow, norm_mul, norm_vinoE, one_mul]
  choose ζ hζ1 hζ2 using fun x => exists_unit_mul (w x)
  refine ⟨ζ, hζ1, ?_⟩
  set R := ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ ℓ with hR
  have hC : (R : ℂ) = ∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ := by
    rw [hR, Complex.ofReal_sum]
    simp only [hT]
    simp only [Aof, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← hζ2 x, hw]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    ring
  calc R = ‖(R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => by positivity)]
    _ = ‖∑ μ ∈ Timg, (vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ‖ := by rw [hC]
    _ ≤ ∑ μ ∈ Timg, ‖(vinoNu ℓ k P μ : ℂ) * Aof α k P ζ μ‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun μ _ => by rw [norm_mul, Complex.norm_natCast]

/-! ### Expansion of `|A(μ)|^(2ℓ)` -/

/-- The phase exponent `∑_h α_h μ_h ∑_i y_i^h`. -/
noncomputable def Phi (α : ℕ → ℝ) (k ℓ : ℕ) (μ : Fin k → ℤ) (y : Fin ℓ → ℕ) : ℝ :=
  ∑ j : Fin k, α ((j : ℕ) + 1) * (μ j : ℝ) * (vinoPow ℓ y ((j : ℕ) + 1) : ℝ)

/-- The difference vector `(∑ y_i^h - ∑ z_i^h)_h`. -/
def sdiff (ℓ k : ℕ) (p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ)) : Fin k → ℤ :=
  fun j => (vinoPow ℓ p.1 ((j : ℕ) + 1) : ℤ) - vinoPow ℓ p.2 ((j : ℕ) + 1)

/-- The phase `e(∑_h α_h σ_h μ_h)`. -/
noncomputable def EE (α : ℕ → ℝ) (k : ℕ) (σ μ : Fin k → ℤ) : ℂ :=
  vinoE (∑ j : Fin k, α ((j : ℕ) + 1) * (σ j : ℝ) * (μ j : ℝ))

theorem Aof_pow (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) :
    Aof α k P ζ μ ^ ℓ =
      ∑ y ∈ vinoBox ℓ P, (∏ i, ζ (y i)) * vinoE (Phi α k ℓ μ y) := by
  rw [Aof, Finset.sum_pow']
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.prod_mul_distrib]
  congr 1
  simp only [G, Phi, ← vinoE_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vinoPow]
  push_cast
  rw [Finset.mul_sum]

theorem phase_diff (α : ℕ → ℝ) (k ℓ : ℕ) (μ : Fin k → ℤ) (y z : Fin ℓ → ℕ) :
    vinoE (Phi α k ℓ μ y - Phi α k ℓ μ z) = EE α k (sdiff ℓ k (y, z)) μ := by
  rw [EE, Phi, Phi, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [sdiff]
  push_cast
  ring

theorem norm_pow_two_mul (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (μ : Fin k → ℤ) :
    ((‖Aof α k P ζ μ‖ ^ (2 * ℓ) : ℝ) : ℂ) =
      ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
        ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
          EE α k (sdiff ℓ k p) μ := by
  have h1 : ((‖Aof α k P ζ μ‖ ^ (2 * ℓ) : ℝ) : ℂ) =
      Aof α k P ζ μ ^ ℓ * (starRingEnd ℂ) (Aof α k P ζ μ ^ ℓ) := by
    rw [map_pow, ← mul_pow, Complex.mul_conj', pow_mul]
    push_cast
    rfl
  rw [h1, Aof_pow, map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [← phase_diff, sub_eq_add_neg, vinoE_add, vinoE_neg, map_mul]
  ring

/-! ### The box of `μ` and the linear sums -/

/-- The box `∏_{h ≤ k} [1, ℓ P^h]` containing all power-sum vectors. -/
noncomputable def Mset (ℓ k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j : Fin k => Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)

/-- The box `∏_{h ≤ k} [-ℓ P^h, ℓ P^h]` containing all difference vectors. -/
noncomputable def Nset (ℓ k P : ℕ) : Finset (Fin k → ℤ) :=
  Fintype.piFinset fun j : Fin k =>
    Icc (-((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)

/-- `∏_h |∑_{t ≤ ℓ P^h} e(α_h σ_h t)|`. -/
noncomputable def Wt (α : ℕ → ℝ) (ℓ k P : ℕ) (σ : Fin k → ℤ) : ℝ :=
  ∏ j : Fin k, ‖∑ t ∈ Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ),
    vinoE (α ((j : ℕ) + 1) * (σ j : ℝ) * (t : ℝ))‖

theorem norm_sum_EE (α : ℕ → ℝ) (ℓ k P : ℕ) (σ : Fin k → ℤ) :
    ‖∑ μ ∈ Mset ℓ k P, EE α k σ μ‖ = Wt α ℓ k P σ := by
  have h := Finset.prod_univ_sum
    (fun j : Fin k => Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ))
    (fun j t => vinoE (α ((j : ℕ) + 1) * (σ j : ℝ) * (t : ℝ)))
  rw [Wt, ← norm_prod, h, Mset]
  simp only [EE, vinoE_sum]

theorem vinoPow_le {ℓ P : ℕ} {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) (j : ℕ) :
    vinoPow ℓ y j ≤ ℓ * P ^ j := by
  simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  calc vinoPow ℓ y j ≤ ∑ _i : Fin ℓ, P ^ j :=
        Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hy i).2 j
    _ = ℓ * P ^ j := by simp

theorem le_vinoPow {ℓ P : ℕ} {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) (j : ℕ) :
    ℓ ≤ vinoPow ℓ y j := by
  simp only [vinoBox, Fintype.mem_piFinset, Finset.mem_Icc] at hy
  calc ℓ = ∑ _i : Fin ℓ, 1 := by simp
    _ ≤ vinoPow ℓ y j := Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ (hy i).1

theorem vinoPhi_mem {ℓ k P : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin ℓ → ℕ} (hy : y ∈ vinoBox ℓ P) :
    vinoPhi ℓ k y ∈ Mset ℓ k P := by
  rw [Mset, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have h1 := le_vinoPow hy ((j : ℕ) + 1)
  have h2 := vinoPow_le hy ((j : ℕ) + 1)
  simp only [vinoPhi]
  constructor
  · exact_mod_cast hℓ.trans h1
  · exact_mod_cast h2

theorem sdiff_mem {ℓ k P : ℕ} {p : (Fin ℓ → ℕ) × (Fin ℓ → ℕ)}
    (hp : p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P) : sdiff ℓ k p ∈ Nset ℓ k P := by
  rw [Finset.mem_product] at hp
  rw [Nset, Fintype.mem_piFinset]
  intro j
  rw [Finset.mem_Icc]
  have h1 := vinoPow_le hp.1 ((j : ℕ) + 1)
  have h2 := vinoPow_le hp.2 ((j : ℕ) + 1)
  simp only [sdiff]
  have h1' : ((vinoPow ℓ p.1 ((j : ℕ) + 1) : ℕ) : ℤ) ≤ ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ) := by
    exact_mod_cast h1
  have h2' : ((vinoPow ℓ p.2 ((j : ℕ) + 1) : ℕ) : ℤ) ≤ ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ) := by
    exact_mod_cast h2
  have h3 : (0 : ℤ) ≤ (vinoPow ℓ p.1 ((j : ℕ) + 1) : ℕ) := Int.natCast_nonneg _
  have h4 : (0 : ℤ) ≤ (vinoPow ℓ p.2 ((j : ℕ) + 1) : ℕ) := Int.natCast_nonneg _
  constructor <;> omega

theorem sum_norm_le (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (hζ : ∀ x, ‖ζ x‖ = 1) (hℓ : 1 ≤ ℓ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), ‖Aof α k P ζ μ‖ ^ (2 * ℓ) ≤
      ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, Wt α ℓ k P (sdiff ℓ k p) := by
  have hsub : (vinoBox ℓ P).image (vinoPhi ℓ k) ⊆ Mset ℓ k P := by
    intro μ hμ
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hμ
    exact vinoPhi_mem hℓ hy
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans ?_
  set R := ∑ μ ∈ Mset ℓ k P, ‖Aof α k P ζ μ‖ ^ (2 * ℓ) with hR
  have hC : (R : ℂ) = ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
      ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
        ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ := by
    rw [hR, Complex.ofReal_sum]
    simp only [norm_pow_two_mul]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  calc R = ‖(R : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    _ = ‖∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P,
          ((∏ i, ζ (p.1 i)) * (starRingEnd ℂ) (∏ i, ζ (p.2 i))) *
            ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ‖ := by rw [hC]
    _ ≤ ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, ‖((∏ i, ζ (p.1 i)) * (starRingEnd ℂ)
          (∏ i, ζ (p.2 i))) * ∑ μ ∈ Mset ℓ k P, EE α k (sdiff ℓ k p) μ‖ := norm_sum_le _ _
    _ = _ := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [norm_mul, norm_mul, norm_prod, Complex.norm_conj, norm_prod]
        simp [hζ, norm_sum_EE]

/-! ### Counting the difference vectors -/

open scoped Classical in
theorem card_fiber_le (ℓ k P : ℕ) (σ' : Fin k → ℤ) :
    ((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter fun p => sdiff ℓ k p = σ').card ≤ vinoJ ℓ k P := by
  set σ : ℕ → ℤ := fun j => if h : j - 1 < k then σ' ⟨j - 1, h⟩ else 0 with hσ
  refine le_trans (le_of_eq ?_) (vinoCount_le_vinoJ ℓ k P σ)
  rw [vinoCount]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    have h1 := congrFun h ⟨j - 1, by omega⟩
    simp only [sdiff] at h1
    have e : j - 1 + 1 = j := by omega
    rw [e] at h1
    rw [h1, hσ]
    simp only
    split_ifs with hh
    · rfl
    · omega
  · intro h
    funext i
    have h1 := h ((i : ℕ) + 1) (by rw [Finset.mem_Icc]; omega)
    simp only [sdiff]
    rw [h1, hσ]
    simp only
    split_ifs with hh
    · rfl
    · omega

theorem sum_Wt_le (α : ℕ → ℝ) (ℓ k P : ℕ) :
    ∑ p ∈ vinoBox ℓ P ×ˢ vinoBox ℓ P, Wt α ℓ k P (sdiff ℓ k p) ≤
      (vinoJ ℓ k P : ℝ) * ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := sdiff ℓ k) (t := Nset ℓ k P)
    (fun p hp => sdiff_mem hp)]
  have hprod : ∑ σ' ∈ Nset ℓ k P, Wt α ℓ k P σ' =
      ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) := by
    have h := Finset.prod_univ_sum
      (fun j : Fin k => Icc (-((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ)) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ))
      (fun j s => ‖∑ t ∈ Icc (1 : ℤ) ((ℓ * P ^ ((j : ℕ) + 1) : ℕ) : ℤ),
        vinoE (α ((j : ℕ) + 1) * (s : ℝ) * (t : ℝ))‖)
    rw [Nset]
    simp only [Wt]
    rw [← h]
    rfl
  rw [← hprod, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ' _ => ?_
  have hnn : 0 ≤ Wt α ℓ k P σ' := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ∑ p ∈ (vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ'),
        Wt α ℓ k P (sdiff ℓ k p)
      = ∑ p ∈ (vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ'),
        Wt α ℓ k P σ' :=
        Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]
    _ = (((vinoBox ℓ P ×ˢ vinoBox ℓ P).filter (fun p => sdiff ℓ k p = σ')).card : ℝ) *
          Wt α ℓ k P σ' := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_fiber_le ℓ k P σ') hnn

theorem sum_norm_le_J (α : ℕ → ℝ) (k P ℓ : ℕ) (ζ : ℕ → ℂ) (hζ : ∀ x, ‖ζ x‖ = 1)
    (hℓ : 1 ≤ ℓ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), ‖Aof α k P ζ μ‖ ^ (2 * ℓ) ≤
      (vinoJ ℓ k P : ℝ) * ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) (ℓ * P ^ ((j : ℕ) + 1)) :=
  (sum_norm_le α k P ℓ ζ hζ hℓ).trans (sum_Wt_le α ℓ k P)

/-! ### The multiplicities `ν` -/

theorem sum_nu (ℓ k P : ℕ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℝ) = (P : ℝ) ^ ℓ := by
  classical
  have h1 : (vinoBox ℓ P).card = P ^ ℓ := by
    simp [vinoBox, Fintype.card_piFinset]
  have h2 := Finset.card_eq_sum_card_image (vinoPhi ℓ k) (vinoBox ℓ P)
  rw [h1] at h2
  have h3 : (P ^ ℓ : ℕ) = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), vinoNu ℓ k P μ := h2
  exact_mod_cast h3.symm

theorem sum_nu_sq (ℓ k P : ℕ) :
    ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), (vinoNu ℓ k P μ : ℝ) ^ 2 = (vinoJ ℓ k P : ℝ) := by
  have h : vinoJ ℓ k P = ∑ μ ∈ (vinoBox ℓ P).image (vinoPhi ℓ k), vinoNu ℓ k P μ ^ 2 := by
    rw [vinoJ, vinoCount_eq_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    have : (μ - fun _ : Fin k => (0 : ℤ)) = μ := by funext; simp
    rw [this, sq]
  rw [h]
  push_cast
  rfl

end VinoHolder

open VinoHolder in
/-- **IK (8.76)**: Vinogradov's Hölder step. -/
theorem vino_holder : VinoHolder := by
  intro k ℓ P α hℓ hP
  obtain ⟨m, rfl⟩ : ∃ m, ℓ = m + 1 := ⟨ℓ - 1, by omega⟩
  obtain ⟨ζ, hζ, hR⟩ := exists_twist α k P (m + 1)
  set Timg := (vinoBox (m + 1) P).image (vinoPhi (m + 1) k) with hTimg
  set ν : (Fin k → ℤ) → ℝ := fun μ => (vinoNu (m + 1) k P μ : ℝ) with hν
  set a : (Fin k → ℤ) → ℝ := fun μ => ‖Aof α k P ζ μ‖ with ha
  set D := ∏ j : Fin k, vinoD (α ((j : ℕ) + 1)) ((m + 1) * P ^ ((j : ℕ) + 1)) with hD
  have hDeq : ∏ h ∈ Icc 1 k, vinoD (α h) ((m + 1) * P ^ h) = D :=
    prod_Icc_eq_prod_fin k (fun h => vinoD (α h) ((m + 1) * P ^ h))
  rw [hDeq]
  have hS : ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
      vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ≤
        ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ := norm_sum_le _ _
  set S := ∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
      vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j) with hSdef
  have hU : (∑ x ∈ Icc 1 P, ‖Tsum α k P x‖) ^ (m + 1) ≤
      (P : ℝ) ^ m * ∑ x ∈ Icc 1 P, ‖Tsum α k P x‖ ^ (m + 1) := by
    have h := pow_sum_div_card_le_sum_pow (s := Icc 1 P) (f := fun x => ‖Tsum α k P x‖)
      (fun _ _ => norm_nonneg _) m
    have hc : ((Icc 1 P).card : ℝ) = P := by simp
    rw [hc, div_le_iff₀ (by positivity)] at h
    linarith
  have hV0 : 0 ≤ ∑ μ ∈ Timg, ν μ * a μ :=
    Finset.sum_nonneg fun μ _ => mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)
  have hS1 : ‖S‖ ^ (m + 1) ≤ (P : ℝ) ^ m * ∑ μ ∈ Timg, ν μ * a μ :=
    (pow_le_pow_left₀ (norm_nonneg _) hS _).trans
      (hU.trans (mul_le_mul_of_nonneg_left hR (by positivity)))
  have hH := holder_aux Timg ν a (fun μ _ => Nat.cast_nonneg _) (fun μ _ => norm_nonneg _) m
  have hZ : ∑ μ ∈ Timg, a μ ^ (2 * (m + 1)) ≤ (vinoJ (m + 1) k P : ℝ) * D :=
    sum_norm_le_J α k P (m + 1) ζ hζ (by omega)
  have hν1 : ∑ μ ∈ Timg, ν μ = (P : ℝ) ^ (m + 1) := sum_nu (m + 1) k P
  have hν2 : ∑ μ ∈ Timg, ν μ ^ 2 = (vinoJ (m + 1) k P : ℝ) := sum_nu_sq (m + 1) k P
  rw [hν1, hν2] at hH
  have hJ0 : (0 : ℝ) ≤ vinoJ (m + 1) k P := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have e : (P : ℝ) ^ (4 * (m + 1) * (m + 1 - 1)) =
      (P : ℝ) ^ (m * (2 * (m + 1))) * ((P : ℝ) ^ (m + 1)) ^ (2 * m) := by
    rw [← pow_mul, ← pow_add, Nat.add_sub_cancel]
    congr 1
    ring
  calc ‖S‖ ^ (2 * (m + 1) ^ 2) = (‖S‖ ^ (m + 1)) ^ (2 * (m + 1)) := by
        rw [← pow_mul]; ring_nf
    _ ≤ ((P : ℝ) ^ m * ∑ μ ∈ Timg, ν μ * a μ) ^ (2 * (m + 1)) :=
        pow_le_pow_left₀ (by positivity) hS1 _
    _ = (P : ℝ) ^ (m * (2 * (m + 1))) * (∑ μ ∈ Timg, ν μ * a μ) ^ (2 * (m + 1)) := by
        rw [mul_pow, ← pow_mul]
    _ ≤ (P : ℝ) ^ (m * (2 * (m + 1))) * (((P : ℝ) ^ (m + 1)) ^ (2 * m) *
          (vinoJ (m + 1) k P : ℝ) * ((vinoJ (m + 1) k P : ℝ) * D)) := by
        refine mul_le_mul_of_nonneg_left (hH.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left hZ (by positivity)
    _ = _ := by rw [e]; ring

end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov.LinearSums (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's estimate: the linear sums (IK Step VI)

We prove `vino_dBound : VinoDBound`, i.e. `vinoD α X ≤ 3 X²` and
`vinoD α X ≤ C (|α| X² + |α|⁻¹) log (3 X)`.

Each inner sum is bounded by `hfun X (θ - round θ)` where `hfun X x = min (X, 1 / (2 |x|))`
(geometric sum).  For `α > 0` the integers `s ∈ [-X, X]` are grouped by `r = round (α s)`; on
the part of such a fibre lying on one side of `r` the distances `|α s - r|` are at least
`α j`, `j = 0, 1, …` (rank argument), which gives the harmonic sum.
-/

namespace Singmaster

open Finset
open scoped Real

namespace VinoD

theorem vinoE_nat_mul (x : ℝ) (n : ℕ) : vinoE (x * n) = vinoE x ^ n := by
  induction n with
  | zero => simp [vinoE_zero]
  | succ n ih => rw [Nat.cast_succ, mul_add, mul_one, vinoE_add, ih, pow_succ]

theorem vinoE_int (n : ℤ) : vinoE n = 1 := by
  rw [vinoE, show 2 * (π : ℂ) * Complex.I * ((n : ℝ) : ℂ) = n * (2 * π * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

theorem sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℤ → M) (X : ℕ) :
    ∑ t ∈ Icc (1 : ℤ) X, f t = ∑ i ∈ range X, f ((i : ℤ) + 1) := by
  refine Finset.sum_nbij' (fun t => (t - 1).toNat) (fun i : ℕ => (i : ℤ) + 1) ?_ ?_ ?_ ?_ ?_
  · intro t ht; simp only [mem_Icc] at ht; simp only [mem_range]; omega
  · intro i hi; simp only [mem_Icc]; simp only [mem_range] at hi; omega
  · intro t ht; simp only [mem_Icc] at ht; omega
  · intro i _; omega
  · intro t ht; simp only [mem_Icc] at ht; congr 1; omega

theorem norm_vinoE_sub_one (x : ℝ) : ‖vinoE x - 1‖ = ‖2 * Real.sin (π * x)‖ := by
  have : vinoE x = Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ)) := by
    rw [vinoE]; congr 1; push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal_sub_one]
  congr 3; ring

theorem four_mul_abs_le (x : ℝ) (h2 : |x| ≤ 1 / 2) : 4 * |x| ≤ ‖vinoE x - 1‖ := by
  have hπ := Real.pi_pos
  have hpx : |π * x| = π * |x| := by rw [abs_mul, abs_of_pos hπ]
  have h1 : |π * x| ≤ π := by rw [hpx]; nlinarith [abs_nonneg x]
  have h3 : 2 / π * (π * |x|) ≤ Real.sin (π * |x|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [abs_nonneg x])
  have h4 : 2 / π * (π * |x|) = 2 * |x| := by field_simp
  rw [norm_vinoE_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    Real.abs_sin_eq_sin_abs_of_abs_le_pi h1, hpx]
  linarith

/-- Geometric sum bound. -/
theorem norm_geom_le (x : ℝ) (hx : x ≠ 0) (h2 : |x| ≤ 1 / 2) (X : ℕ) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (x * t)‖ ≤ 1 / (2 * |x|) := by
  have hx' : 0 < |x| := abs_pos.2 hx
  have h4 := four_mul_abs_le x h2
  have hz1 : vinoE x - 1 ≠ 0 := by
    intro h; rw [h, norm_zero] at h4; linarith
  have hsum : ∑ t ∈ Icc (1 : ℤ) X, vinoE (x * t) =
      vinoE x * ((vinoE x ^ X - 1) / (vinoE x - 1)) := by
    rw [sum_Icc_one]
    have : ∀ i : ℕ, vinoE (x * (((i : ℤ) + 1 : ℤ) : ℝ)) = vinoE x * vinoE x ^ i := by
      intro i
      have := vinoE_nat_mul x (i + 1)
      push_cast at this ⊢
      rw [this, pow_succ, mul_comm]
    simp only [this]
    rw [← mul_sum, geom_sum_eq (sub_ne_zero.1 hz1)]
  rw [hsum, norm_mul, norm_vinoE, one_mul, norm_div]
  have hn : ‖vinoE x ^ X - 1‖ ≤ 2 := by
    calc ‖vinoE x ^ X - 1‖ ≤ ‖vinoE x ^ X‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_vinoE]; norm_num
  have hpos : 0 < ‖vinoE x - 1‖ := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

/-- `min (X, 1 / (2 |x|))`, written so as to be total. -/
noncomputable def hfun (X : ℕ) (x : ℝ) : ℝ := 1 / max (2 * |x|) (1 / (X : ℝ))

theorem hfun_zero {X : ℕ} (hX : 1 ≤ X) : hfun X 0 = X := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  unfold hfun
  rw [abs_zero, mul_zero, max_eq_right (by positivity)]
  field_simp

theorem hfun_neg (X : ℕ) (x : ℝ) : hfun X (-x) = hfun X x := by
  rw [hfun, hfun, abs_neg]

theorem hfun_anti {X : ℕ} (hX : 1 ≤ X) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    hfun X y ≤ hfun X x := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  unfold hfun
  rw [abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  refine one_div_le_one_div_of_le (lt_max_of_lt_right (by positivity)) ?_
  exact max_le_max (by linarith) le_rfl

theorem hfun_le_inv {X : ℕ} (hX : 1 ≤ X) {x : ℝ} (hx : x ≠ 0) :
    hfun X x ≤ 1 / (2 * |x|) := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hx' : 0 < |x| := abs_pos.2 hx
  unfold hfun
  exact one_div_le_one_div_of_le (by positivity) (le_max_left _ _)

theorem norm_sum_le_X (θ : ℝ) (X : ℕ) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ X := by
  calc ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ ∑ t ∈ Icc (1 : ℤ) X, ‖vinoE (θ * t)‖ :=
        norm_sum_le _ _
    _ = X := by simp [norm_vinoE]

theorem norm_sum_le_hfun (θ : ℝ) {X : ℕ} (hX : 1 ≤ X) :
    ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t)‖ ≤ hfun X (θ - round θ) := by
  have h0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hshift : ∑ t ∈ Icc (1 : ℤ) X, vinoE (θ * t) =
      ∑ t ∈ Icc (1 : ℤ) X, vinoE ((θ - round θ) * t) := by
    refine sum_congr rfl fun t _ => ?_
    have : θ * t = (θ - round θ) * t + ((round θ * t : ℤ) : ℝ) := by push_cast; ring
    rw [this, vinoE_add, vinoE_int, mul_one]
  rw [hshift]
  by_cases hc : 2 * |θ - round θ| ≤ 1 / (X : ℝ)
  · have : hfun X (θ - round θ) = X := by
      unfold hfun; rw [max_eq_right hc]; field_simp
    rw [this]
    exact norm_sum_le_X _ X
  · rw [not_le] at hc
    have hne : θ - round θ ≠ 0 := by
      intro h; rw [h, abs_zero, mul_zero] at hc
      exact absurd hc (not_lt.2 (by positivity))
    have hm : hfun X (θ - round θ) = 1 / (2 * |θ - round θ|) := by
      unfold hfun; rw [max_eq_left hc.le]
    rw [hm]
    exact norm_geom_le _ hne (abs_sub_round θ) X

/-- Rank argument: integers `s` with `α s ≥ r` have `α s - r ≥ α j` for their rank `j`. -/
theorem rank_bound {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℝ) (T : Finset ℤ)
    (hT : ∀ s ∈ T, r ≤ α * s) :
    ∑ s ∈ T, hfun X (α * s - r) ≤ ∑ j ∈ range T.card, hfun X (α * j) := by
  induction T using Finset.induction_on_max with
  | empty => simp
  | insert a T hlt ih =>
    have haT : a ∉ T := fun h => lt_irrefl _ (hlt a h)
    rw [sum_insert haT, card_insert_of_notMem haT, sum_range_succ]
    have ih' := ih fun s hs => hT s (mem_insert_of_mem hs)
    have hra := hT a (mem_insert_self _ _)
    set m : ℤ := ⌈r / α⌉ with hm
    have hmr : r ≤ α * m := by
      have := Int.le_ceil (r / α)
      rw [← hm] at this
      rw [div_le_iff₀ hα] at this
      linarith
    have hma : m ≤ a := by
      rw [hm, Int.ceil_le, div_le_iff₀ hα]; linarith
    have hsub : T ⊆ Ico m a := by
      intro x hx
      rw [mem_Ico]
      refine ⟨?_, hlt x hx⟩
      have h1 := hT x (mem_insert_of_mem hx)
      rw [hm, Int.ceil_le, div_le_iff₀ hα]; linarith
    have hcard : (T.card : ℤ) ≤ a - m := by
      have := card_le_card hsub
      rw [Int.card_Ico] at this
      omega
    have hcard' : (T.card : ℝ) ≤ a - m := by exact_mod_cast hcard
    have : hfun X (α * a - r) ≤ hfun X (α * (T.card : ℕ)) := by
      refine hfun_anti hX (by positivity) ?_
      nlinarith
    linarith

theorem range_sum_le {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) {n N : ℕ} (hn : n ≤ N)
    (hN : 1 ≤ N) :
    ∑ j ∈ range n, hfun X (α * j) ≤ X + (1 + Real.log N) / (2 * α) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hpos : 0 ≤ (1 + Real.log N) / (2 * α) := by positivity
  cases n with
  | zero => simp only [range_zero, sum_empty, ge_iff_le]; positivity
  | succ n =>
    rw [sum_range_succ', Nat.cast_zero, mul_zero, hfun_zero hX]
    have h1 : ∀ j ∈ range n,
        hfun X (α * ((j + 1 : ℕ) : ℝ)) ≤ (1 / (2 * α)) * (1 / ((j : ℝ) + 1)) := by
      intro j _
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hne : α * ((j + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; positivity
      refine (hfun_le_inv hX hne).trans (le_of_eq ?_)
      rw [abs_of_pos (by push_cast; positivity)]
      push_cast
      field_simp
    have h2 := sum_le_sum h1
    rw [← mul_sum] at h2
    have h3 : ∑ j ∈ range n, 1 / ((j : ℝ) + 1) = ((harmonic n : ℚ) : ℝ) := by
      simp [harmonic]
    rw [h3] at h2
    have h4 : ((harmonic n : ℚ) : ℝ) ≤ 1 + Real.log N := by
      refine (harmonic_le_one_add_log n).trans ?_
      have : Real.log n ≤ Real.log N := by
        rcases Nat.eq_zero_or_pos n with rfl | hpn
        · simpa using hlog
        · exact Real.log_le_log (by exact_mod_cast hpn) (by exact_mod_cast (by omega : n ≤ N))
      linarith
    have h5 : (1 / (2 * α)) * ((harmonic n : ℚ) : ℝ) ≤ (1 + Real.log N) / (2 * α) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right h4 (by positivity)
    linarith

theorem one_sided {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℝ) (T : Finset ℤ) {N : ℕ}
    (hN : 1 ≤ N) (hc : T.card ≤ N) (hT : ∀ s ∈ T, r ≤ α * s) :
    ∑ s ∈ T, hfun X (α * s - r) ≤ X + (1 + Real.log N) / (2 * α) :=
  (rank_bound hX hα r T hT).trans (range_sum_le hX hα hc hN)

theorem card_Icc_X (X : ℕ) : (Icc (-(X : ℤ)) X).card = 2 * X + 1 := by
  rw [Int.card_Icc]; omega

theorem fiber_bound {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) (r : ℤ) :
    ∑ s ∈ (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r),
        hfun X (α * s - round (α * s)) ≤
      2 * (X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α)) := by
  set T := (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r) with hTdef
  have hN : 1 ≤ 3 * X := by omega
  have hTc : T.card ≤ 3 * X := by
    have : T.card ≤ (Icc (-(X : ℤ)) X).card := card_le_card (filter_subset _ _)
    rw [card_Icc_X] at this
    omega
  have hcongr : ∑ s ∈ T, hfun X (α * s - round (α * s)) = ∑ s ∈ T, hfun X (α * s - r) := by
    refine sum_congr rfl fun s hs => ?_
    rw [hTdef, mem_filter] at hs
    rw [hs.2]
  rw [hcongr, ← sum_filter_add_sum_filter_not T (fun s : ℤ => r ≤ α * s)]
  have hpos : ∑ s ∈ T.filter (fun s : ℤ => r ≤ α * s), hfun X (α * s - r) ≤
      X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α) :=
    one_sided hX hα r _ hN ((card_le_card (filter_subset _ _)).trans hTc)
      fun s hs => (mem_filter.1 hs).2
  have hneg : ∑ s ∈ T.filter (fun s : ℤ => ¬ r ≤ α * s), hfun X (α * s - r) ≤
      X + (1 + Real.log ((3 * X : ℕ) : ℝ)) / (2 * α) := by
    set U := T.filter (fun s : ℤ => ¬ r ≤ α * s) with hU
    have hinj : Function.Injective (fun s : ℤ => -s) := neg_injective
    have hsum : ∑ s ∈ U, hfun X (α * s - r) =
        ∑ y ∈ U.image (fun s : ℤ => -s), hfun X (α * y - ((-r : ℤ) : ℝ)) := by
      rw [sum_image (fun a _ b _ h => hinj h)]
      refine sum_congr rfl fun s _ => ?_
      rw [← hfun_neg]
      congr 1
      push_cast
      ring
    rw [hsum]
    refine one_sided hX hα _ _ hN ?_ ?_
    · refine (card_image_le).trans ?_
      exact (card_le_card (filter_subset _ _)).trans hTc
    · intro y hy
      rw [mem_image] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      have := (mem_filter.1 hs).2
      rw [not_le] at this
      push_cast
      linarith
  linarith

theorem sum_hfun_le {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) :
    ∑ s ∈ Icc (-(X : ℤ)) X, hfun X (α * s - round (α * s)) ≤
      (2 * α * X + 2) * (2 * (X + (1 + Real.log (3 * X)) / (2 * α))) := by
  set R : ℤ := ⌊α * X + 1 / 2⌋ with hR
  have hRle : (R : ℝ) ≤ α * X + 1 / 2 := Int.floor_le _
  have hR0 : 0 ≤ R := Int.floor_nonneg.2 (by positivity)
  have hmaps : ∀ s ∈ Icc (-(X : ℤ)) X, round (α * s) ∈ Icc (-R) R := by
    intro s hs
    rw [mem_Icc] at hs
    have hs1 : |(s : ℝ)| ≤ X := by
      rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
    have h1 : |α * s| ≤ α * X := by
      rw [abs_mul, abs_of_pos hα]; exact mul_le_mul_of_nonneg_left hs1 hα.le
    have h2 := abs_sub_round (α * s)
    have h3 : |((round (α * s) : ℤ) : ℝ)| ≤ α * X + 1 / 2 := by
      calc |((round (α * s) : ℤ) : ℝ)| = |α * s - (α * s - round (α * s))| := by ring_nf
        _ ≤ |α * s| + |α * s - round (α * s)| := abs_sub _ _
        _ ≤ α * X + 1 / 2 := by linarith
    rw [abs_le] at h3
    rw [mem_Icc]
    constructor
    · have : -(round (α * s)) ≤ R := Int.le_floor.2 (by push_cast; linarith [h3.1])
      omega
    · exact Int.le_floor.2 h3.2
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hbound : ∀ r ∈ Icc (-R) R,
      ∑ s ∈ (Icc (-(X : ℤ)) X).filter (fun s : ℤ => round (α * s) = r),
        hfun X (α * s - round (α * s)) ≤ 2 * (X + (1 + Real.log (3 * X)) / (2 * α)) := by
    intro r _
    have := fiber_bound hX hα r
    push_cast at this
    exact this
  refine (sum_le_sum hbound).trans ?_
  rw [sum_const, Int.card_Icc, nsmul_eq_mul]
  have hc : (((R + 1 - -R).toNat : ℕ) : ℝ) ≤ 2 * α * X + 2 := by
    have : (((R + 1 - -R).toNat : ℕ) : ℝ) = 2 * (R : ℝ) + 1 := by
      have : ((R + 1 - -R).toNat : ℤ) = 2 * R + 1 := by omega
      have h2 : (((R + 1 - -R).toNat : ℕ) : ℝ) = (((R + 1 - -R).toNat : ℤ) : ℝ) := by norm_cast
      rw [h2, this]; push_cast; ring
    rw [this]; linarith
  have hnn : 0 ≤ 2 * (X + (1 + Real.log (3 * X)) / (2 * α)) := by
    have : 0 ≤ Real.log (3 * X) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX
      linarith)
    positivity
  exact mul_le_mul_of_nonneg_right hc hnn

theorem alg_bound {α x L : ℝ} (hα : 0 < α) (hx : 1 ≤ x) (hL : 1 ≤ L) :
    (2 * α * x + 2) * (2 * (x + (1 + L) / (2 * α))) ≤ 8 * (α * x ^ 2 + α⁻¹) * L := by
  have hx0 : 0 < x := by linarith
  have hamgm : 2 * x ≤ α * x ^ 2 + α⁻¹ := by
    have : α * x ^ 2 + α⁻¹ - 2 * x = (α * x - 1) ^ 2 / α := by field_simp; ring
    have h2 : 0 ≤ (α * x - 1) ^ 2 / α := by positivity
    linarith
  have hexp : (2 * α * x + 2) * (2 * (x + (1 + L) / (2 * α))) =
      4 * α * x ^ 2 + 2 * x * (1 + L) + 4 * x + 2 * (1 + L) * α⁻¹ := by
    field_simp; ring
  rw [hexp]
  have hi : 0 < α⁻¹ := inv_pos.2 hα
  have h1 : 4 * α * x ^ 2 ≤ 4 * (α * x ^ 2) * L := by nlinarith [mul_pos hα (pow_pos hx0 2)]
  have h2 : 2 * x * (1 + L) + 4 * x ≤ 8 * x * L := by nlinarith
  have h3 : 8 * x * L ≤ 4 * (α * x ^ 2 + α⁻¹) * L := by nlinarith
  have h4 : 2 * (1 + L) * α⁻¹ ≤ 4 * L * α⁻¹ := by nlinarith
  nlinarith [mul_pos hα (pow_pos hx0 2)]

theorem vinoD_neg (α : ℝ) (X : ℕ) : vinoD (-α) X = vinoD α X := by
  unfold vinoD
  refine sum_equiv (Equiv.neg ℤ) (fun i => by simp [mem_Icc]; omega) fun s _ => ?_
  refine congrArg (‖·‖) (sum_congr rfl fun t _ => ?_)
  congr 1
  simp

theorem vinoD_le_sum {X : ℕ} (hX : 1 ≤ X) (α : ℝ) :
    vinoD α X ≤ ∑ s ∈ Icc (-(X : ℤ)) X, hfun X (α * s - round (α * s)) :=
  sum_le_sum fun s _ => norm_sum_le_hfun (α * s) hX

theorem vinoD_le_triv (α : ℝ) (X : ℕ) : vinoD α X ≤ 3 * (X : ℝ) ^ 2 := by
  have h : vinoD α X ≤ ∑ s ∈ Icc (-(X : ℤ)) X, (X : ℝ) :=
    sum_le_sum fun s _ => norm_sum_le_X (α * s) X
  rw [sum_const, card_Icc_X, nsmul_eq_mul] at h
  push_cast at h
  have : (X : ℝ) ≤ X ^ 2 ∨ X = 0 := by
    rcases Nat.eq_zero_or_pos X with h0 | h0
    · right; exact h0
    · left; have : (1 : ℝ) ≤ X := by exact_mod_cast h0
      nlinarith
  rcases this with h1 | h1
  · nlinarith [sq_nonneg (X : ℝ)]
  · subst h1; simp at h ⊢; linarith

theorem vinoD_le_log {X : ℕ} (hX : 1 ≤ X) {α : ℝ} (hα : 0 < α) :
    vinoD α X ≤ 8 * (α * (X : ℝ) ^ 2 + α⁻¹) * Real.log (3 * X) := by
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hL : 1 ≤ Real.log (3 * X) := by
    have h3 : Real.exp 1 ≤ 3 * X := by
      have := Real.exp_one_lt_d9
      linarith
    simpa using Real.log_le_log (Real.exp_pos 1) h3
  exact (vinoD_le_sum hX α).trans ((sum_hfun_le hX hα).trans (alg_bound hα hX1 hL))

end VinoD

theorem vino_dBound : VinoDBound := by
  refine ⟨8, by norm_num, fun α X hα hX => ⟨VinoD.vinoD_le_triv α X, ?_⟩⟩
  rcases hα.lt_or_gt with hneg | hpos
  · rw [← VinoD.vinoD_neg, abs_of_neg hneg]
    exact VinoD.vinoD_le_log hX (neg_pos.2 hneg)
  · have := VinoD.vinoD_le_log hX hpos
    rwa [abs_of_pos hpos]

end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov.Pointwise (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's estimate: the bound for a single polynomial

Combines the Hölder step `VinoHolder` (IK (8.76)), the mean value theorem `VinoMVT` (IK
Theorem 8.21) and the bound `VinoDBound` for the linear sums (IK (8.88)) into a bound for
`S = ∑_{x,y ≤ P} e(F(xy))` in terms of the coefficients `α_h` of `F`, for `h` in a set `I` of
"good" indices (those with `P^(-2h) ≪ |α_h| ≪ 1`); this is the pointwise form of IK (8.87).
-/

namespace Singmaster

open Finset
open scoped Real

theorem sum_Icc_two_mul (k : ℕ) : ∑ h ∈ Icc 1 k, 2 * h = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; ring

theorem prod_Icc_pow_sq (ℓ P k : ℕ) :
    ∏ h ∈ Icc 1 k, (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 =
      (ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1)) := by
  have : ∀ h ∈ Icc 1 k, (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 = (ℓ : ℝ) ^ 2 * (P : ℝ) ^ (2 * h) := by
    intro h _
    push_cast
    ring
  rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
  rw [Finset.prod_pow_eq_pow_sum, sum_Icc_two_mul]
  simp [pow_mul]

/-- The mean value theorem in the form used below (constants `C₁, C₂` as in `VinoMVT`). -/
def MVTWith (C₁ C₂ : ℝ) : Prop :=
  ∀ k m ℓ P : ℕ, 2 ≤ k → 1 ≤ m → k * (k + m) ≤ ℓ →
    (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P →
    (vinoJ ℓ k P : ℝ) ≤ C₁ ^ (ℓ * m) *
      (P : ℝ) ^ ((2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * (1 - 1 / (k : ℝ)) ^ m)

/-- The linear-sum bound in the form used below (constant `C_D` as in `VinoDBound`). -/
def DBoundWith (C_D : ℝ) : Prop :=
  ∀ (α : ℝ) (X : ℕ), α ≠ 0 → 1 ≤ X →
    vinoD α X ≤ 3 * (X : ℝ) ^ 2 ∧
      vinoD α X ≤ C_D * (|α| * (X : ℝ) ^ 2 + |α|⁻¹) * Real.log (3 * X)

theorem vinoD_nonneg (α : ℝ) (X : ℕ) : 0 ≤ vinoD α X :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The trivial bound `vinoD α X ≤ 3 X²`. -/
theorem vinoD_le_three (α : ℝ) {X : ℕ} (hX : 1 ≤ X) : vinoD α X ≤ 3 * (X : ℝ) ^ 2 := by
  have h1 : ∀ s ∈ Icc (-(X : ℤ)) X, ‖∑ t ∈ Icc (1 : ℤ) X, vinoE (α * s * t)‖ ≤ X := by
    intro s _
    refine (norm_sum_le _ _).trans ?_
    simp [norm_vinoE]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [Int.card_Icc, nsmul_eq_mul]
  have : ((X : ℤ) + 1 - -(X : ℤ)).toNat = 2 * X + 1 := by omega
  rw [this]
  have hX' : (1 : ℝ) ≤ X := by exact_mod_cast hX
  push_cast
  nlinarith

/-- **Pointwise Vinogradov bound** (IK (8.87)) for `ℓ = k (k + m)`. -/
theorem vino_pointwise {C₁ C₂ C_D : ℝ} (hH : VinoHolder) (hM : MVTWith C₁ C₂) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hCD : 0 < C_D) (hD : DBoundWith C_D) (k m P : ℕ) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hP : (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) ≤ P) (α : ℕ → ℝ) (I : Finset ℕ)
    (g : ℕ → ℝ)
    (hg : ∀ h ∈ I, α h ≠ 0 ∧ |α h| + |α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹ ≤ g h) :
    ‖∑ x ∈ Icc 1 P, ∑ y ∈ Icc 1 P,
        vinoE (∑ j ∈ range (k + 1), α j * ((x * y : ℕ) : ℝ) ^ j)‖ ^ (2 * (k * (k + m)) ^ 2) ≤
      C₁ ^ (2 * (k * (k + m)) * m) * ((k * (k + m) : ℕ) : ℝ) ^ (2 * k) *
        (P : ℝ) ^ ((4 * ((k * (k + m) : ℕ) : ℝ) ^ 2) +
          k * (k + 1) * (1 - 1 / (k : ℝ)) ^ m) *
        ∏ h ∈ Icc 1 k, (if h ∈ I then C_D * g h * Real.log (3 * ((k * (k + m) * P ^ h : ℕ) : ℝ))
          else 3) := by
  set ℓ : ℕ := k * (k + m) with hℓdef
  have hk0 : 0 < k := by omega
  have hℓ1 : 1 ≤ ℓ := Nat.mul_pos hk0 (by omega)
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hP1 : 1 ≤ P := by
    have h1 : (1 : ℝ) ≤ (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-(m : ℤ))) := by
      refine Real.one_le_rpow (by linarith) ?_
      have : 0 ≤ 1 - 1 / (k : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith
      positivity
    exact_mod_cast h1.trans hP
  have hPpos : (0 : ℝ) < P := by exact_mod_cast hP1
  have hHolder := hH k ℓ P α hℓ1 hP1
  have hJ := hM k m ℓ P hk hm le_rfl hP
  have hprod : ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) ≤
      ∏ h ∈ Icc 1 k, ((((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 *
        (if h ∈ I then C_D * g h * Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) else 3)) := by
    refine Finset.prod_le_prod (fun h _ => vinoD_nonneg _ _) fun h hh => ?_
    have hX1 : 1 ≤ ℓ * P ^ h := Nat.mul_pos hℓ1 (pow_pos hP1 h)
    by_cases hhI : h ∈ I
    · simp only [hhI, ↓reduceIte]
      obtain ⟨hne, hgh⟩ := hg h hhI
      refine (hD (α h) _ hne hX1).2.trans ?_
      have hXR : (P : ℝ) ^ h ≤ ((ℓ * P ^ h : ℕ) : ℝ) := by
        have : P ^ h ≤ ℓ * P ^ h := Nat.le_mul_of_pos_left _ hℓ1
        exact_mod_cast this
      have hXpos : (0 : ℝ) < ((ℓ * P ^ h : ℕ) : ℝ) := by exact_mod_cast hX1
      have hlog : 0 ≤ Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) :=
        Real.log_nonneg (by have : (1 : ℝ) ≤ ((ℓ * P ^ h : ℕ) : ℝ) := by exact_mod_cast hX1
                            linarith)
      have hPh2 : (P : ℝ) ^ (2 * h) ≤ ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 := by
        rw [pow_mul']
        exact pow_le_pow_left₀ (by positivity) hXR 2
      have hPh2pos : (0 : ℝ) < (P : ℝ) ^ (2 * h) := by positivity
      have hinv : |α h|⁻¹ ≤ ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by
        have h0 : 0 ≤ |α h|⁻¹ := by positivity
        calc |α h|⁻¹ = |α h|⁻¹ * ((P : ℝ) ^ (2 * h) * ((P : ℝ) ^ (2 * h))⁻¹) := by
              rw [mul_inv_cancel₀ hPh2pos.ne', mul_one]
          _ ≤ |α h|⁻¹ * (((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * ((P : ℝ) ^ (2 * h))⁻¹) := by gcongr
          _ = _ := by ring
      have hbr : |α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 + |α h|⁻¹ ≤
          ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * g h := by
        calc _ ≤ |α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 +
              ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by gcongr
          _ = ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * (|α h| + |α h|⁻¹ * ((P : ℝ) ^ (2 * h))⁻¹) := by ring
          _ ≤ _ := by gcongr
      calc C_D * (|α h| * ((ℓ * P ^ h : ℕ) : ℝ) ^ 2 + |α h|⁻¹) *
            Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ))
          ≤ C_D * (((ℓ * P ^ h : ℕ) : ℝ) ^ 2 * g h) * Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) := by
            gcongr
        _ = _ := by ring
    · simp only [hhI, ↓reduceIte]
      calc vinoD (α h) (ℓ * P ^ h) ≤ 3 * (((ℓ * P ^ h : ℕ) : ℝ)) ^ 2 := vinoD_le_three _ hX1
        _ = _ := by ring
  set G : ℝ := ∏ h ∈ Icc 1 k, (if h ∈ I then C_D * g h *
    Real.log (3 * ((ℓ * P ^ h : ℕ) : ℝ)) else 3) with hG
  set ϑ : ℝ := (1 - 1 / (k : ℝ)) ^ m with hϑ
  set e : ℝ := (2 * ℓ : ℝ) - k * (k + 1) / 2 + k * (k + 1) / 2 * ϑ with he
  have hprod' : ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) ≤
      ((ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1))) * G := by
    refine hprod.trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, prod_Icc_pow_sq]
  have hJ0 : (0 : ℝ) ≤ vinoJ ℓ k P := Nat.cast_nonneg _
  have hJ2 : (vinoJ ℓ k P : ℝ) ^ 2 ≤ (C₁ ^ (ℓ * m) * (P : ℝ) ^ e) ^ 2 :=
    pow_le_pow_left₀ hJ0 hJ 2
  have hPe : (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * ((P : ℝ) ^ e) ^ 2 * (P : ℝ) ^ (k * (k + 1)) =
      (P : ℝ) ^ ((4 * (ℓ : ℝ) ^ 2) + k * (k + 1) * ϑ) := by
    have hcast : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := Nat.cast_sub hℓ1 |>.trans (by simp)
    rw [← Real.rpow_natCast (P : ℝ) (4 * ℓ * (ℓ - 1)), ← Real.rpow_natCast (P : ℝ) (k * (k + 1)),
      ← Real.rpow_natCast ((P : ℝ) ^ e) 2, ← Real.rpow_mul hPpos.le, ← Real.rpow_add hPpos,
      ← Real.rpow_add hPpos]
    congr 1
    push_cast
    rw [hcast, he]
    ring
  have hC1pos : (0 : ℝ) < C₁ := by linarith
  calc _ ≤ (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (vinoJ ℓ k P : ℝ) ^ 2 *
        ∏ h ∈ Icc 1 k, vinoD (α h) (ℓ * P ^ h) := hHolder
    _ ≤ (P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * (C₁ ^ (ℓ * m) * (P : ℝ) ^ e) ^ 2 *
        (((ℓ : ℝ) ^ (2 * k) * (P : ℝ) ^ (k * (k + 1))) * G) := by
        gcongr
        exact Finset.prod_nonneg fun h _ => vinoD_nonneg _ _
    _ = C₁ ^ (2 * ℓ * m) * (ℓ : ℝ) ^ (2 * k) *
        ((P : ℝ) ^ (4 * ℓ * (ℓ - 1)) * ((P : ℝ) ^ e) ^ 2 * (P : ℝ) ^ (k * (k + 1))) * G := by
        rw [mul_pow, ← pow_mul]
        ring_nf
    _ = _ := by rw [hPe]

end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov.Reduction (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's exponential sum estimate: reduction to polynomial phases

Lemma 4.1 of Matomäki–Radziwiłł–Shao–Tao–Teräväinen is Iwaniec–Kowalski, Theorem 8.25
(Vinogradov's exponential sum estimate). Its proof starts (IK Steps I–II) by a Taylor expansion of
`f` at `n` to degree `R = 10 ⌈log F / log X⌉` and an average over the shifts `q = x y`,
`1 ≤ x, y ≤ V = ⌊X^(1/4)⌋`; this file proves that reduction:

* `taylor_iteratedDeriv`: Taylor's formula with Lagrange remainder for `f` smooth on an open set;
* `norm_expSum_le_avg`: `|∑_n e(f(n))|` is at most the average over `n` of
  `|∑_{x,y ≤ V} e(F_n(x y))|` plus `V² + 2π (b - a + 1) B V^(2(R+1))`, where `F_n` is the Taylor
  polynomial `vinoPoly f R n` and `B` bounds `|f^(R+1)| / (R+1)!`;
* `VinogradovPoly`: the statement that this average has the saving of Lemma 4.1 (the content of
  IK pp. 217–225), and `vinogradov_expSum_of_poly`: Lemma 4.1 follows from `VinogradovPoly`.
-/

namespace Singmaster

open Finset
open scoped Real

/-- **Taylor's formula** with Lagrange remainder, for a function smooth on an open set. -/
theorem taylor_iteratedDeriv {f : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f U) {u v : ℝ} (huv : u < v) (hsub : Set.Icc u v ⊆ U)
    (N : ℕ) : ∃ ξ ∈ Set.Ioo u v, f v - ∑ k ∈ range (N + 1),
      iteratedDeriv k f u / k.factorial * (v - u) ^ k =
        iteratedDeriv (N + 1) f ξ * (v - u) ^ (N + 1) / (N + 1).factorial := by
  have hI : Set.uIcc u v = Set.Icc u v := Set.uIcc_of_le huv.le
  have hudo : UniqueDiffOn ℝ (Set.uIcc u v) := by
    rw [hI]; exact uniqueDiffOn_Icc huv
  have hcd : ∀ m : ℕ, ContDiffOn ℝ m f (Set.uIcc u v) := fun m =>
    (hf.of_le (by exact_mod_cast le_top)).mono (hI ▸ hsub)
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin N f (Set.uIcc u v)) (Set.uIoo u v) :=
    ((hcd (N + 1)).differentiableOn_iteratedDerivWithin (by exact_mod_cast N.lt_succ_self)
      hudo).mono Set.Ioo_subset_Icc_self
  obtain ⟨ξ, hξ, h⟩ := taylor_mean_remainder_lagrange huv.ne (hcd N) hdiff
  have hat : ∀ (m : ℕ), ∀ x ∈ Set.Icc u v,
      iteratedDerivWithin m f (Set.uIcc u v) x = iteratedDeriv m f x :=
    fun m x hx => iteratedDerivWithin_eq_iteratedDeriv hudo
      (((hf.of_le (by exact_mod_cast le_top)).contDiffAt (hU.mem_nhds (hsub hx)))) (hI ▸ hx)
  refine ⟨ξ, by rwa [Set.uIoo_of_le huv.le] at hξ, ?_⟩
  rw [Set.uIoo_of_le huv.le] at hξ
  rw [hat _ ξ (Set.Ioo_subset_Icc_self hξ)] at h
  rw [taylor_within_apply] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hat k u (Set.left_mem_Icc.2 huv.le), smul_eq_mul]
  ring

/-- The Taylor polynomial of degree `R` of `f` at `n`, evaluated at `q`:
`F_n(q) = ∑_{r ≤ R} f⁽ʳ⁾(n) / r! * q ^ r`. -/
noncomputable def vinoPoly (f : ℝ → ℝ) (R : ℕ) (n q : ℝ) : ℝ :=
  ∑ r ∈ range (R + 1), iteratedDeriv r f n / r.factorial * q ^ r

/-- Shifting the summation variable of a sum of unimodular terms by `q ≤ Q` and dropping the
last `Q` terms changes the sum by at most `Q`. -/
theorem norm_sum_shift_le (g : ℤ → ℂ) (hg : ∀ n, ‖g n‖ ≤ 1) (A B : ℤ) (Q q : ℕ) (hq : q ≤ Q) :
    ‖∑ n ∈ Icc A B, g n - ∑ n ∈ Icc A (B - Q), g (n + q)‖ ≤ Q := by
  have hsub : (Icc A (B - Q)).image (· + (q : ℤ)) ⊆ Icc A B := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have himg : ∑ n ∈ Icc A (B - Q), g (n + q) =
      ∑ m ∈ (Icc A (B - Q)).image (· + (q : ℤ)), g m := by
    rw [Finset.sum_image]
    intro x _ y _ h
    simpa using h
  rw [himg, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ)), ‖g m‖
      ≤ ∑ m ∈ Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ)), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => hg m
    _ = ((Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ))).card : ℝ) := by simp
    _ ≤ Q := by
        have h1 := Finset.card_sdiff_of_subset hsub
        rw [Finset.card_image_of_injective _ (add_left_injective _), Int.card_Icc,
          Int.card_Icc] at h1
        have : (Icc A B \ (Icc A (B - Q)).image (· + (q : ℤ))).card ≤ Q := by
          omega
        exact_mod_cast this

/-- The Taylor error of `f(n + q)` against `F_n(q)`. -/
theorem abs_sub_vinoPoly_le {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1))) (R : ℕ) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (R + 1) f t| / (R + 1).factorial ≤ B)
    {n q : ℝ} (hn : a ≤ n) (hq : 0 < q) (hnq : n + q ≤ b) :
    |f (n + q) - vinoPoly f R n q| ≤ B * q ^ (R + 1) := by
  have hsub : Set.Icc n (n + q) ⊆ Set.Ioo (a - 1) (b + 1) := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨ξ, hξ, h⟩ := taylor_iteratedDeriv isOpen_Ioo hf (show n < n + q by linarith) hsub R
  rw [add_sub_cancel_left] at h
  have h' : f (n + q) - vinoPoly f R n q =
      iteratedDeriv (R + 1) f ξ * q ^ (R + 1) / (R + 1).factorial := by
    rw [← h, vinoPoly]
  rw [h', abs_div, abs_mul, abs_pow, abs_of_pos hq, Nat.abs_cast, mul_comm, mul_div_assoc,
    mul_comm]
  have hξ' : ξ ∈ Set.Icc a b := ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have := hB ξ hξ'
  exact mul_le_mul_of_nonneg_right this (by positivity)

/-- **Averaging over `q = x y`.** The sum of `e(f(n))` is bounded by the averaged sum of the
Taylor polynomials `e(F_n(x y))` over `1 ≤ x, y ≤ V`, plus the boundary term `V²` and the Taylor
error. -/
theorem norm_expSum_le_avg {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1))) (R V : ℕ)
    (hV : 1 ≤ V) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (R + 1) f t| / (R + 1).factorial ≤ B) :
    ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤
      ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ +
      (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by
  set S := ∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n) with hS
  set P : Finset (ℕ × ℕ) := Icc 1 V ×ˢ Icc 1 V with hP
  set E : ℝ := (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) with hE
  have hB0 : 0 ≤ B :=
    (div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)).trans (hB a ⟨le_rfl, hab⟩)
  have hVpos : (0 : ℝ) < V := by exact_mod_cast hV
  let T : ℕ × ℕ → ℂ := fun p => ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
    vinoE (vinoPoly f R n ((p.1 * p.2 : ℕ) : ℝ))
  have key : ∀ p ∈ P, ‖S - T p‖ ≤ E := by
    intro p hp
    rw [hP, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ := hp
    set q : ℕ := p.1 * p.2 with hq
    have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega))
    have hqV : q ≤ V ^ 2 := by
      rw [hq, sq]; exact Nat.mul_le_mul hx2 hy2
    have h1 := norm_sum_shift_le (fun n : ℤ => vinoE (f n)) (fun n => (norm_vinoE _).le)
      ⌈a⌉ ⌊b⌋ (V ^ 2) q hqV
    have h2 : ‖∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ)) - T p‖ ≤
        2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by
      rw [show T p = ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
        vinoE (vinoPoly f R n q) from rfl, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
          ‖vinoE (f ((n + q : ℤ) : ℝ)) - vinoE (vinoPoly f R n q)‖ ≤
            2 * π * (B * (V : ℝ) ^ (2 * (R + 1))) := by
        intro n hn
        rw [Finset.mem_Icc] at hn
        have hna : a ≤ n := (Int.le_ceil a).trans (by exact_mod_cast hn.1)
        have hnb : (n : ℝ) + q ≤ b := by
          have h3 : n + (q : ℤ) ≤ ⌊b⌋ := by
            have : (q : ℤ) ≤ ((V ^ 2 : ℕ) : ℤ) := by exact_mod_cast hqV
            omega
          have h4 : ((n + (q : ℤ) : ℤ) : ℝ) ≤ b :=
            (Int.cast_le.2 h3).trans (Int.floor_le b)
          push_cast at h4
          exact h4
        have hqpos : (0 : ℝ) < q := by exact_mod_cast hq1
        have h5 := abs_sub_vinoPoly_le hf R hB hna hqpos hnb
        have h6 : (q : ℝ) ^ (R + 1) ≤ (V : ℝ) ^ (2 * (R + 1)) := by
          rw [pow_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          exact_mod_cast hqV
        refine (norm_vinoE_sub_le _ _).trans ?_
        push_cast
        refine mul_le_mul_of_nonneg_left (h5.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h6 hB0
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ))).card : ℝ) ≤ b - a + 1 := by
        rw [Int.card_Icc]
        have h7 : ((⌊b⌋ - ((V ^ 2 : ℕ) : ℤ) + 1 - ⌈a⌉ : ℤ) : ℝ) ≤ b - a + 1 := by
          have := Int.floor_le b
          have := Int.le_ceil a
          have : (0 : ℝ) ≤ (V : ℝ) ^ 2 := by positivity
          push_cast
          linarith
        rcases le_or_gt 0 (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ) + 1 - ⌈a⌉) with h8 | h8
        · rw [← Int.cast_natCast, Int.toNat_of_nonneg h8]
          exact h7
        · rw [Int.toNat_of_nonpos h8.le]
          simp
          linarith
      calc ((Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ))).card : ℝ) *
            (2 * π * (B * (V : ℝ) ^ (2 * (R + 1))))
          ≤ (b - a + 1) * (2 * π * (B * (V : ℝ) ^ (2 * (R + 1)))) :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (R + 1)) := by ring
    have h1' : ‖S - ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ))‖ ≤
        (V : ℝ) ^ 2 := by
      have := h1
      simpa using this
    calc ‖S - T p‖ = ‖(S - ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
            vinoE (f ((n + q : ℤ) : ℝ))) +
          (∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)), vinoE (f ((n + q : ℤ) : ℝ)) - T p)‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add h1' h2)
  have hPcard : (P.card : ℝ) = (V : ℝ) ^ 2 := by simp [hP, sq]
  have hsum : ‖∑ p ∈ P, (S - T p)‖ ≤ P.card * E := by
    refine (norm_sum_le_of_le _ key).trans ?_
    simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
  have hPpos : (0 : ℝ) < P.card := by rw [hPcard]; positivity
  have hTsum : ‖∑ p ∈ P, T p‖ ≤ ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ := by
    have hc : ∑ p ∈ P, T p = ∑ n ∈ Icc ⌈a⌉ (⌊b⌋ - ((V ^ 2 : ℕ) : ℤ)),
        ∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ)) := by
      rw [Finset.sum_comm, hP]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_product]
    rw [hc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ =>
      norm_nonneg _)
    intro n hn
    rw [Finset.mem_Icc] at hn ⊢
    omega
  have hS' : (P.card : ℝ) * ‖S‖ ≤ (P.card : ℝ) * E + ‖∑ p ∈ P, T p‖ := by
    have : (P.card : ℝ) * ‖S‖ = ‖(P.card : ℂ) * S‖ := by
      rw [norm_mul]; simp
    rw [this]
    calc ‖(P.card : ℂ) * S‖ = ‖((P.card : ℂ) * S - ∑ p ∈ P, T p) + ∑ p ∈ P, T p‖ := by
          congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hsum le_rfl)
  rw [hPcard] at hS' hPpos
  have : ‖S‖ ≤ ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖ + E := by
    have hne : ((V : ℝ) ^ 2) ≠ 0 := hPpos.ne'
    calc ‖S‖ = ((V : ℝ) ^ 2)⁻¹ * ((V : ℝ) ^ 2 * ‖S‖) := by field_simp
      _ ≤ ((V : ℝ) ^ 2)⁻¹ * ((V : ℝ) ^ 2 * E + ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
          ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f R n ((x * y : ℕ) : ℝ))‖) := by
          gcongr
          exact hS'.trans (by linarith [hTsum])
      _ = _ := by field_simp; ring
  linarith [this, hE]

/-- The exponent bookkeeping behind the Taylor error: with `A = log F / log X`,
`10 A + 1 ≤ r ≤ 13 A` and `log α · log F² / log X³ < 1/2197`, one has
`r³ log α + log F - r log X / 2 ≤ - log X / 2`. -/
theorem taylor_exponent_le {L LF lα r : ℝ} (hL : 0 < L) (hLF : 4 * L ≤ LF) (hlα : 0 ≤ lα)
    (hs : lα * LF ^ 2 / L ^ 3 < 1 / 2197) (hr1 : 10 * (LF / L) + 1 ≤ r)
    (hr2 : r ≤ 13 * (LF / L)) : r ^ 3 * lα + LF - r * L / 2 ≤ -L / 2 := by
  obtain ⟨A, hA⟩ : ∃ A, A = LF / L := ⟨_, rfl⟩
  rw [← hA] at hr1 hr2
  have hLFA : LF = A * L := by rw [hA]; field_simp
  have hA4 : 4 ≤ A := by
    rw [hA, le_div_iff₀ hL]; exact hLF
  have hr0 : 0 ≤ r := by linarith
  have h1 : lα * A ^ 2 < L / 2197 := by
    have : lα * LF ^ 2 / L ^ 3 = lα * A ^ 2 / L := by rw [hLFA]; field_simp
    rw [this, div_lt_iff₀ hL] at hs
    linarith
  have h2 : r ^ 3 ≤ (13 * A) ^ 3 := pow_le_pow_left₀ hr0 hr2 3
  have h3 : r ^ 3 * lα ≤ LF := by
    calc r ^ 3 * lα ≤ (13 * A) ^ 3 * lα := mul_le_mul_of_nonneg_right h2 hlα
      _ = 2197 * A * (lα * A ^ 2) := by ring
      _ ≤ 2197 * A * (L / 2197) := by gcongr
      _ = LF := by rw [hLFA]; ring
  have h4 : (10 * A + 1) * L / 2 ≤ r * L / 2 := by gcongr
  rw [hLFA] at h3 ⊢
  nlinarith [h3, h4]

/-- The two-sided derivative hypothesis of Vinogradov's estimate (MRSTT, Lemma 4.1). -/
def VinoDerivBound (X F α a b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
    α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
      t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F

/-- **Vinogradov's estimate for polynomial phases** (Iwaniec–Kowalski, pp. 217–225): after the
Taylor reduction of `norm_expSum_le_avg`, the average over `n` of the sums
`|∑_{x, y ≤ V} e(F_n(x y))|`, with `V = ⌊X^(1/4)⌋` and `F_n` the Taylor polynomial of degree
`10 ⌈log F / log X⌉` of `f` at `n`, has the saving of Lemma 4.1. -/
def VinogradovPoly : Prop := ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α → X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1)) →
    VinoDerivBound X F α a b f →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    (((⌊X ^ ((1 : ℝ) / 4)⌋₊ : ℕ) : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 ⌊X ^ ((1 : ℝ) / 4)⌋₊, ∑ y ∈ Icc 1 ⌊X ^ ((1 : ℝ) / 4)⌋₊,
        vinoE (vinoPoly f (10 * ⌈Real.log F / Real.log X⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2)

/-- **Lemma 4.1 from the polynomial-phase estimate.** -/
theorem vinogradov_expSum_of_poly (h : VinogradovPoly) :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
    X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
        α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2) := by
  obtain ⟨c₀, hc₀, δ₀, hδ₀, C₀, hC₀, hh⟩ := h
  refine ⟨min c₀ 8, lt_min hc₀ (by norm_num), min δ₀ (1 / 2197), lt_min hδ₀ (by norm_num),
    C₀ + 11, by positivity, ?_⟩
  intro X F α a b f hX hF hα ha hab hb hcd hder hsmall
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hLF : 4 * Real.log X ≤ Real.log F := by
    have := Real.log_le_log (by positivity) hF
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hα0 : 0 < α := by linarith
  have hlα : 0 ≤ Real.log α := Real.log_nonneg hα
  have hsmall₀ : Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ₀ :=
    hsmall.trans_le (min_le_left _ _)
  have hsmall₁ : Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < 1 / 2197 :=
    hsmall.trans_le (min_le_right _ _)
  set L := Real.log X with hLdef
  set LF := Real.log F with hLFdef
  set A := LF / L with hAdef
  have hA4 : 4 ≤ A := by rw [hAdef, le_div_iff₀ hL]; exact hLF
  set Rn : ℕ := 10 * ⌈A⌉₊ with hRn
  have hceil1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
  have hceil2 : (⌈A⌉₊ : ℝ) < A + 1 := Nat.ceil_lt_add_one (by linarith)
  have hceilZ : ((⌈A⌉ : ℤ) : ℝ) = (⌈A⌉₊ : ℝ) := by
    rw [← Int.natCast_ceil_eq_ceil (by linarith), Int.cast_natCast]
  set V : ℕ := ⌊X ^ ((1 : ℝ) / 4)⌋₊ with hVdef
  have hXq : 1 ≤ X ^ ((1 : ℝ) / 4) := Real.one_le_rpow (by linarith) (by norm_num)
  have hV : 1 ≤ V := Nat.le_floor (by simpa using hXq)
  have hVle : (V : ℝ) ≤ X ^ ((1 : ℝ) / 4) := Nat.floor_le (by positivity)
  have hexpL : X = Real.exp L := (Real.exp_log hX0).symm
  -- bound on `V ^ 2`
  have hV2 : (V : ℝ) ^ 2 ≤ Real.exp (L / 2) := by
    calc (V : ℝ) ^ 2 ≤ (X ^ ((1 : ℝ) / 4)) ^ 2 := by gcongr
      _ = Real.exp (L / 2) := by
        rw [Real.rpow_def_of_pos hX0, ← Real.exp_nat_mul]
        congr 1; push_cast; ring
  set r : ℕ := Rn + 1 with hr
  set B : ℝ := α ^ ((r : ℝ) ^ 3) * F / X ^ r with hBdef
  have hr1 : 1 ≤ r := by omega
  have hrcast : (r : ℝ) = 10 * (⌈A⌉₊ : ℝ) + 1 := by simp [hr, hRn]
  have hrle : (r : ℝ) ≤ 10 * ((⌈A⌉ : ℤ) : ℝ) + 1 := by rw [hceilZ, hrcast]
  have hB : ∀ t ∈ Set.Icc a b, |iteratedDeriv (Rn + 1) f t| / (Rn + 1).factorial ≤ B := by
    intro t ht
    have htX : X ≤ t := ha.trans ht.1
    have h1 := (hder r hr1 hrle t ht).2
    have hfac : (0 : ℝ) < r.factorial := by positivity
    have hXr : 0 < X ^ r := by positivity
    have h2 : X ^ r * (|iteratedDeriv r f t| / r.factorial) ≤ α ^ ((r : ℝ) ^ 3) * F := by
      calc X ^ r * (|iteratedDeriv r f t| / r.factorial)
          ≤ t ^ r * (|iteratedDeriv r f t| / r.factorial) := by gcongr
        _ = t ^ r * |iteratedDeriv r f t| / r.factorial := by ring
        _ ≤ _ := h1
    rw [hBdef, le_div_iff₀ hXr, mul_comm]
    exact h2
  have h1 : ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤
      ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f Rn n ((x * y : ℕ) : ℝ))‖ +
      (V : ℝ) ^ 2 + 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1)) :=
    norm_expSum_le_avg hab hcd Rn V hV hB
  have havg : ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋,
        ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (vinoPoly f Rn n ((x * y : ℕ) : ℝ))‖ ≤
      C₀ * α * X * Real.exp (-c₀ * L ^ 3 / LF ^ 2) :=
    hh X F α a b f hX hF hα ha hab hb hcd hder hsmall₀
  -- the exponential saving
  have hLF2 : 16 * L ^ 2 ≤ LF ^ 2 := by nlinarith
  have hLFpos : 0 < LF := by linarith
  have hK : L ^ 3 / LF ^ 2 ≤ L / 16 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos hL 2]
  have hK0 : 0 ≤ L ^ 3 / LF ^ 2 := by positivity
  have hmin : min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ L / 2 := by
    calc min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ 8 * (L / 16) := by
          gcongr
          exact min_le_right _ _
      _ = L / 2 := by ring
  set Ec : ℝ := Real.exp (-min c₀ 8 * L ^ 3 / LF ^ 2) with hEc
  have hEcdef : -min c₀ 8 * L ^ 3 / LF ^ 2 = -(min c₀ 8 * (L ^ 3 / LF ^ 2)) := by ring
  have hEc1 : Real.exp (-L / 2) ≤ Ec := by
    rw [hEc, hEcdef]
    exact Real.exp_le_exp.2 (by linarith)
  have hEc2 : Real.exp (-c₀ * L ^ 3 / LF ^ 2) ≤ Ec := by
    rw [hEc, hEcdef, show -c₀ * L ^ 3 / LF ^ 2 = -(c₀ * (L ^ 3 / LF ^ 2)) by ring]
    refine Real.exp_le_exp.2 ?_
    have : min c₀ 8 * (L ^ 3 / LF ^ 2) ≤ c₀ * (L ^ 3 / LF ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hK0
    linarith
  have hXexp : X * Real.exp (-L / 2) = Real.exp (L / 2) := by
    rw [hexpL, ← Real.exp_add]
    congr 1; ring
  have hEc0 : 0 < Ec := Real.exp_pos _
  have hXE : Real.exp (L / 2) ≤ α * X * Ec := by
    calc Real.exp (L / 2) = X * Real.exp (-L / 2) := hXexp.symm
      _ ≤ X * Ec := by gcongr
      _ ≤ α * (X * Ec) := le_mul_of_one_le_left (mul_pos hX0 hEc0).le hα
      _ = α * X * Ec := by ring
  -- the Taylor error
  have hF0 : 0 < F := by linarith [pow_pos hX0 4]
  have hBpos : 0 < B := div_pos (mul_pos (Real.rpow_pos_of_pos hα0 _) hF0) (pow_pos hX0 r)
  have hBV : B * (V : ℝ) ^ (2 * (Rn + 1)) ≤ Real.exp (-L / 2) := by
    have hr3 : (V : ℝ) ^ (2 * r) ≤ Real.exp (r * L / 2) := by
      rw [pow_mul]
      calc ((V : ℝ) ^ 2) ^ r ≤ Real.exp (L / 2) ^ r := by gcongr
        _ = Real.exp (r * L / 2) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
    have hBe : B = Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L) := by
      rw [hBdef, Real.rpow_def_of_pos hα0, Real.exp_sub, Real.exp_add,
        show X ^ r = Real.exp (r * L) by rw [Real.exp_nat_mul, ← hexpL],
        show F = Real.exp LF from (Real.exp_log hF0).symm]
    have hexp := taylor_exponent_le hL hLF hlα hsmall₁ (r := (r : ℝ))
      (by rw [hrcast, ← hAdef]; linarith) (by rw [hrcast, ← hAdef]; linarith)
    calc B * (V : ℝ) ^ (2 * r) ≤ Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L) *
          Real.exp (r * L / 2) := by rw [hBe]; gcongr
      _ = Real.exp (Real.log α * (r : ℝ) ^ 3 + LF - r * L + r * L / 2) := by
          rw [← Real.exp_add]
      _ ≤ Real.exp (-L / 2) := Real.exp_le_exp.2 (by linarith)
  have hE2 : 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1)) ≤ 10 * Real.exp (L / 2) := by
    have hpi := Real.pi_lt_d2
    have hba : b - a + 1 ≤ X + 1 := by linarith
    have hX1 : X + 1 ≤ 3 / 2 * X := by linarith
    have hB0 : 0 ≤ B * (V : ℝ) ^ (2 * (Rn + 1)) := mul_nonneg hBpos.le (by positivity)
    calc 2 * π * (b - a + 1) * B * (V : ℝ) ^ (2 * (Rn + 1))
        = (2 * π * (b - a + 1)) * (B * (V : ℝ) ^ (2 * (Rn + 1))) := by ring
      _ ≤ (2 * π * (3 / 2 * X)) * Real.exp (-L / 2) := by
          gcongr
          exact hba.trans hX1
      _ = 3 * π * Real.exp (L / 2) := by rw [← hXexp]; ring
      _ ≤ 10 * Real.exp (L / 2) := by gcongr; linarith
  have hfinal : ‖∑ n ∈ Icc ⌈a⌉ ⌊b⌋, vinoE (f n)‖ ≤ (C₀ + 11) * α * X * Ec := by
    have hav : C₀ * α * X * Real.exp (-c₀ * L ^ 3 / LF ^ 2) ≤ C₀ * α * X * Ec := by
      gcongr
    linarith [h1, havg, hav, hV2, hXE, hE2]
  exact hfinal

end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov.Assembly (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's estimate: assembly (IK Step VII)

From the pointwise bound `vino_pointwise`, the derivative hypotheses of Lemma 4.1 and the
bookkeeping of the exponents, derive `VinogradovPoly` from `VinoMVT`, `VinoHolder` and
`VinoDBound`.
-/

namespace Singmaster

open Finset
open scoped Real

theorem sum_Ioc_gap (A : ℝ) (n : ℕ) (J : ℕ) :
    ∑ h ∈ Ioc n (n + J), ((h : ℝ) - A) = J * (n + 1 - A) + J * (J - 1) / 2 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [← add_assoc, Finset.sum_Ioc_succ_top (by omega), ih]
    push_cast
    ring

/-- The integers `h` in `(A, 4A/3]` give `∑ (h - A) ≥ A² / 288`, for `A ≥ 4`. -/
theorem sum_gap_ge {A : ℝ} (hA : 4 ≤ A) :
    ⌊A⌋₊ + 1 ≤ ⌊4 * A / 3⌋₊ ∧
      A ^ 2 / 288 ≤ ∑ h ∈ Ioc ⌊A⌋₊ ⌊4 * A / 3⌋₊, ((h : ℝ) - A) := by
  have hA0 : 0 ≤ A := by linarith
  have hn1 : (⌊A⌋₊ : ℝ) ≤ A := Nat.floor_le hA0
  have hn2 : A < ⌊A⌋₊ + 1 := Nat.lt_floor_add_one A
  have hN1 : (⌊4 * A / 3⌋₊ : ℝ) ≤ 4 * A / 3 := Nat.floor_le (by linarith)
  have hN2 : 4 * A / 3 < ⌊4 * A / 3⌋₊ + 1 := Nat.lt_floor_add_one _
  have hn4 : (4 : ℝ) ≤ ⌊A⌋₊ := by
    have : (4 : ℕ) ≤ ⌊A⌋₊ := Nat.le_floor (by exact_mod_cast hA)
    exact_mod_cast this
  set n := ⌊A⌋₊ with hn
  set N := ⌊4 * A / 3⌋₊ with hN
  have hnN : n + 1 ≤ N := by
    have : (n : ℝ) + 1 ≤ N := by
      by_contra hcon
      have h5 : (N : ℝ) < n + 1 := not_le.1 hcon
      -- N + 1 > 4A/3 ≥ 4n/3 and N < n + 1 so N ≤ n, 4n/3 < n + 1, n < 3, contradiction
      have : (N : ℝ) + 1 ≤ n + 1 := by
        have : N ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast h5)
        exact_mod_cast Nat.add_le_add_right this 1
      linarith
    exact_mod_cast this
  refine ⟨hnN, ?_⟩
  obtain ⟨J, hJ⟩ : ∃ J, N = n + J := ⟨N - n, by omega⟩
  rw [hJ, sum_Ioc_gap]
  have hJ1 : 1 ≤ J := by omega
  have hJR : (N : ℝ) = n + J := by rw [hJ]; push_cast; ring
  have hJlow : A / 3 - 1 < J := by
    have := hN2; rw [hJR] at this; linarith
  have hδ : 0 < (n : ℝ) + 1 - A := by linarith
  rcases Nat.lt_or_ge J 2 with hJ2 | hJ2
  · have hJe : J = 1 := by omega
    subst hJe
    have hup : A < 3 * (n + 2) / 4 := by
      have := hN2; rw [hJR] at this; push_cast at this; linarith
    have hAlt : A < 6 := by push_cast at hJlow; linarith
    have hhalf : 1 / 2 ≤ (n : ℝ) + 1 - A := by linarith
    push_cast
    nlinarith
  · have hJR2 : (2 : ℝ) ≤ J := by exact_mod_cast hJ2
    have hAJ : A < 3 * (J + 1) := by linarith
    have h1 : (J : ℝ) * ((J : ℝ) - 1) / 2 ≤ J * (n + 1 - A) + J * (J - 1) / 2 := by
      have : 0 ≤ (J : ℝ) * (n + 1 - A) := by positivity
      linarith
    have h2 : A ^ 2 / 288 ≤ (J : ℝ) * ((J : ℝ) - 1) / 2 := by
      have : A ^ 2 ≤ 9 * ((J : ℝ) + 1) ^ 2 := by nlinarith
      nlinarith
    exact h2.trans h1

theorem log_500_le : Real.log 500 ≤ 7 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have h1 := Real.exp_one_gt_d9
  have h77 : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h77]
  have h2 : (2.7 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := by gcongr; linarith
  have h3 : (500 : ℝ) ≤ 2.7 ^ 7 := by norm_num
  linarith

theorem piece_loglog {A L Λ : ℝ} {k : ℕ} (hA : 4 ≤ A) (hk2 : (k : ℝ) ≤ 25 / 2 * A)
    (hL16 : 16 * 10 ^ 15 ≤ L) (hAL : A ≤ L) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 40 * k * L) :
    (k : ℝ) * Real.log Λ ≤ (1 / 10 ^ 4) * (A ^ 2 * L) := by
  have hL0 : 0 < L := by linarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hlogL : Real.log L ≤ 2 * Real.sqrt L := by
    have := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 1 / 2 by norm_num)
    rw [Real.sqrt_eq_rpow]
    linarith [this, show L ^ ((1 : ℝ) / 2) / (1 / 2) = 2 * L ^ ((1 : ℝ) / 2) by ring]
  have hΛ' : Λ ≤ 500 * L ^ 2 := by
    calc Λ ≤ 40 * k * L := hΛ
      _ ≤ 40 * (25 / 2 * A) * L := by gcongr
      _ = 500 * A * L := by ring
      _ ≤ 500 * L * L := by gcongr
      _ = 500 * L ^ 2 := by ring
  have hlogΛ : Real.log Λ ≤ 7 + 4 * Real.sqrt L := by
    have hΛpos : 0 < Λ := by linarith
    calc Real.log Λ ≤ Real.log (500 * L ^ 2) := Real.log_le_log hΛpos hΛ'
      _ = Real.log 500 + 2 * Real.log L := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
      _ ≤ 7 + 4 * Real.sqrt L := by linarith [log_500_le]
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt L := ⟨_, rfl⟩
  rw [← hr] at hlogΛ
  have hr2 : r ^ 2 = L := by rw [hr]; exact Real.sq_sqrt hL0.le
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.sqrt_nonneg _
  have hrbig : 10 ^ 8 ≤ r := by
    rw [hr]
    refine Real.le_sqrt_of_sq_le ?_
    norm_num at hL16 ⊢
    linarith
  have h10 : 10 ^ 8 * r ≤ r * r := mul_le_mul_of_nonneg_right hrbig hr0
  have h11 : L = r * r := by rw [← hr2]; ring
  have h9 : 12.5 * (7 + 4 * r) ≤ 4 * L / 10 ^ 4 := by
    rw [h11]
    norm_num at h10 ⊢
    linarith
  have hkey : 12.5 * (7 + 4 * r) ≤ A * L / 10 ^ 4 :=
    h9.trans (by gcongr)
  calc (k : ℝ) * Real.log Λ ≤ (25 / 2 * A) * (7 + 4 * r) := by
        have : 0 ≤ Real.log Λ := Real.log_nonneg hΛ1
        gcongr
    _ = A * (12.5 * (7 + 4 * r)) := by ring
    _ ≤ A * (A * L / 10 ^ 4) := by gcongr
    _ = (1 / 10 ^ 4) * (A ^ 2 * L) := by ring

/-- The numerical core: all lower-order terms of the exponent are negligible against the
saving `L E ≥ A² L / 288`. -/
theorem num_core {A L lα C1 Cd ϑ Λ E : ℝ} {k : ℕ} (hA : 4 ≤ A) (hk1 : 10 * A ≤ k)
    (hk2 : (k : ℝ) ≤ 25 / 2 * A) (hC1 : 1 ≤ C1) (hCd : 0 < Cd)
    (hL : 10 ^ 15 * (1 + Real.log C1 + Real.log (3 + 2 * Cd)) * A ^ 2 ≤ L) (hlα0 : 0 ≤ lα)
    (hlα : lα * A ^ 2 ≤ L / 10 ^ 8) (hE : A ^ 2 / 288 ≤ E) (hϑ0 : 0 ≤ ϑ)
    (hϑ : ϑ ≤ 1 / 10 ^ 5) (hΛ1 : 1 ≤ Λ) (hΛ : Λ ≤ 40 * k * L) :
    312 * (k : ℝ) ^ 3 * Real.log C1 + 2 * k * Real.log (13 * (k : ℝ) ^ 2) +
      L * (k * (k + 1)) * ϑ / 4 +
      k * (Real.log (3 + 2 * Cd) + k * Real.log 8 + k ^ 3 * lα + Real.log Λ) - L * E ≤
      -(A ^ 2 * L) / 500 := by
  set M : ℝ := 1 + Real.log C1 + Real.log (3 + 2 * Cd) with hMdef
  have hlC1 : 0 ≤ Real.log C1 := Real.log_nonneg hC1
  have hlCd : 0 ≤ Real.log (3 + 2 * Cd) := Real.log_nonneg (by linarith)
  have hM1 : 1 ≤ M := by rw [hMdef]; linarith
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hA0 : 0 < A := by linarith
  have hL16 : 16 * 10 ^ 15 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  have hAL : 4 * 10 ^ 15 * A ≤ L := by nlinarith
  have hAL' : A ≤ L / (4 * 10 ^ 15) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hAM : A * M ≤ L / (4 * 10 ^ 15) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  have hu : 0 ≤ A ^ 2 * L := by positivity
  have hk3 : (k : ℝ) ^ 3 ≤ (25 / 2 * A) ^ 3 := pow_le_pow_left₀ hk0 hk2 3
  have hk4 : (k : ℝ) ^ 4 ≤ (25 / 2 * A) ^ 4 := pow_le_pow_left₀ hk0 hk2 4
  -- piece 1
  have h1 : 312 * (k : ℝ) ^ 3 * Real.log C1 ≤ 609375 * (A ^ 2 * (L / (4 * 10 ^ 15))) := by
    have h2 : Real.log C1 ≤ M := by rw [hMdef]; linarith
    calc 312 * (k : ℝ) ^ 3 * Real.log C1 ≤ 312 * (25 / 2 * A) ^ 3 * M := by gcongr
      _ = 609375 * (A ^ 2 * (A * M)) := by ring
      _ ≤ _ := by gcongr
  -- piece 2
  have h2 : 2 * (k : ℝ) * Real.log (13 * (k : ℝ) ^ 2) ≤
      50782 * (A ^ 2 * (L / (4 * 10 ^ 15))) := by
    have hl : Real.log (13 * (k : ℝ) ^ 2) ≤ 13 * (k : ℝ) ^ 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < 13 * (k : ℝ) ^ 2 by
        have : (0 : ℝ) < k := by linarith
        positivity)
      linarith
    calc 2 * (k : ℝ) * Real.log (13 * (k : ℝ) ^ 2) ≤ 2 * (k : ℝ) * (13 * (k : ℝ) ^ 2) := by
          gcongr
      _ = 26 * (k : ℝ) ^ 3 := by ring
      _ ≤ 26 * (25 / 2 * A) ^ 3 := by gcongr
      _ = 50781.25 * (A ^ 2 * A) := by ring
      _ ≤ 50782 * (A ^ 2 * A) := by gcongr; norm_num
      _ ≤ _ := by gcongr
  -- piece 3
  have h3 : L * (k * (k + 1)) * ϑ / 4 ≤ 313 / 4 * (A ^ 2 * L) / 10 ^ 5 := by
    have hk3' : (k : ℝ) * (k + 1) ≤ 313 * A ^ 2 := by nlinarith
    calc L * (k * (k + 1)) * ϑ / 4 ≤ L * (313 * A ^ 2) * (1 / 10 ^ 5) / 4 := by gcongr
      _ = 313 / 4 * (A ^ 2 * L) / 10 ^ 5 := by ring
  -- piece 4
  have h4 : (k : ℝ) * Real.log (3 + 2 * Cd) ≤ 13 * (L / (4 * 10 ^ 15)) := by
    have : Real.log (3 + 2 * Cd) ≤ M := by rw [hMdef]; linarith
    calc (k : ℝ) * Real.log (3 + 2 * Cd) ≤ (25 / 2 * A) * M := by gcongr
      _ ≤ 13 * (A * M) := by nlinarith
      _ ≤ _ := by gcongr
  have h4' : 13 * (L / (4 * 10 ^ 15)) ≤ (A ^ 2 * L) / 10 ^ 5 := by
    have hA2 : (16 : ℝ) ≤ A ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right hA2 hL0.le
    linarith
  -- piece 5
  have h5 : (k : ℝ) * ((k : ℝ) * Real.log 8) ≤ (A ^ 2 * L) / 10 ^ 5 := by
    have hl8 : Real.log 8 ≤ 3 := by
      have : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
      rw [this]
      have := Real.log_two_lt_d9
      linarith
    have hk2' : (k : ℝ) * k ≤ (25 / 2 * A) * (25 / 2 * A) := by gcongr
    have h6 : 469 * A ^ 2 * 10 ^ 5 ≤ A ^ 2 * L := by
      have h469 : 469 * 10 ^ 5 ≤ L := by linarith
      have := mul_le_mul_of_nonneg_left h469 (sq_nonneg A)
      linarith
    calc (k : ℝ) * ((k : ℝ) * Real.log 8) ≤ (k : ℝ) * ((k : ℝ) * 3) := by gcongr
      _ = 3 * ((k : ℝ) * k) := by ring
      _ ≤ 3 * ((25 / 2 * A) * (25 / 2 * A)) := by gcongr
      _ = 468.75 * A ^ 2 := by ring
      _ ≤ (A ^ 2 * L) / 10 ^ 5 := by linarith
  -- piece 6
  have h6 : (k : ℝ) * ((k : ℝ) ^ 3 * lα) ≤ 24415 * (A ^ 2 * (L / 10 ^ 8)) := by
    calc (k : ℝ) * ((k : ℝ) ^ 3 * lα) = (k : ℝ) ^ 4 * lα := by ring
      _ ≤ (25 / 2 * A) ^ 4 * lα := by gcongr
      _ = 24414.0625 * (A ^ 2 * (lα * A ^ 2)) := by ring
      _ ≤ 24415 * (A ^ 2 * (lα * A ^ 2)) := by
          have : 0 ≤ A ^ 2 * (lα * A ^ 2) := by positivity
          linarith
      _ ≤ _ := by gcongr
  have h7 := piece_loglog hA hk2 hL16 (by linarith) hΛ1 hΛ
  have hLE : L * (A ^ 2 / 288) ≤ L * E := by gcongr
  linarith [h1, h2, h3, h4, h4', h5, h6, h7, hLE]

/-- The size of a good coefficient: for `A < h ≤ 4A/3`, `|α_h| ≍ F X^(-h)` is both small and
not too small against `P^(-2h)` (IK (8.88), (8.89)). Here `X = exp L`, `F = exp (A L)`,
`α = exp lα`, and `q = |α_h|`, `n ∈ [X, 2X]`, `V ≥ X^(1/4) / 2`. -/
theorem hg_bound {L A lα n q V : ℝ} {h : ℕ} (hL : 0 < L) (hh2 : (h : ℝ) ≤ 4 / 3 * A)
    (hn1 : Real.exp L ≤ n) (hn2 : n ≤ 2 * Real.exp L) (hV : Real.exp (L / 4) / 2 ≤ V)
    (hlow : Real.exp (-(h : ℝ) ^ 3 * lα) * Real.exp (A * L) ≤ n ^ h * q)
    (hupp : n ^ h * q ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L)) :
    0 < q ∧ q + q⁻¹ * (V ^ (2 * h))⁻¹ ≤
      2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by
  have hn0 : 0 < n := lt_of_lt_of_le (Real.exp_pos _) hn1
  have hnh : 0 < n ^ h := pow_pos hn0 h
  have hEL : (Real.exp L) ^ h = Real.exp (h * L) := by rw [← Real.exp_nat_mul]
  have hq : 0 < q := by
    have : 0 < n ^ h * q := lt_of_lt_of_le (by positivity) hlow
    exact pos_of_mul_pos_right this hnh.le
  have hnhge : Real.exp (h * L) ≤ n ^ h := by
    rw [← hEL]; exact pow_le_pow_left₀ (Real.exp_pos _).le hn1 h
  have hnhle : n ^ h ≤ 2 ^ h * Real.exp (h * L) := by
    rw [← hEL, ← mul_pow]; exact pow_le_pow_left₀ hn0.le hn2 h
  have hqup : q ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by
    have h1 : q * Real.exp (h * L) ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L) := by
      calc q * Real.exp (h * L) ≤ q * n ^ h := by gcongr
        _ = n ^ h * q := by ring
        _ ≤ _ := hupp
    rw [Real.exp_sub, ← mul_div_assoc, le_div_iff₀ (Real.exp_pos _)]
    linarith
  have hqinv : q⁻¹ ≤ n ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹ := by
    have h1 : Real.exp (-(h : ℝ) ^ 3 * lα) = (Real.exp ((h : ℝ) ^ 3 * lα))⁻¹ := by
      rw [← Real.exp_neg]; ring_nf
    rw [h1] at hlow
    have hE1 := Real.exp_pos ((h : ℝ) ^ 3 * lα)
    have hE2 := Real.exp_pos (A * L)
    rw [inv_le_iff_one_le_mul₀' hq]
    have h2 := mul_le_mul_of_nonneg_right hlow
      (by positivity : 0 ≤ Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹)
    calc (1 : ℝ) = (Real.exp ((h : ℝ) ^ 3 * lα))⁻¹ * Real.exp (A * L) *
          (Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) := by field_simp
      _ ≤ n ^ h * q * (Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) := h2
      _ = q * (n ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) := by ring
  have hVh : Real.exp (h * L / 2) / 4 ^ h ≤ V ^ (2 * h) := by
    have h1 : (Real.exp (L / 4) / 2) ^ (2 * h) ≤ V ^ (2 * h) :=
      pow_le_pow_left₀ (by positivity) hV _
    have h2 : (Real.exp (L / 4) / 2) ^ (2 * h) = Real.exp (h * L / 2) / 4 ^ h := by
      rw [div_pow, ← Real.exp_nat_mul, pow_mul]
      congr 1
      · congr 1; push_cast; ring
      · norm_num
    rwa [h2] at h1
  have hVpos : 0 < V := lt_of_lt_of_le (by positivity) hV
  have hVinv : (V ^ (2 * h))⁻¹ ≤ 4 ^ h * Real.exp (-(h * L / 2)) := by
    have hpos : 0 < Real.exp (h * L / 2) / 4 ^ h := by positivity
    calc (V ^ (2 * h))⁻¹ ≤ (Real.exp (h * L / 2) / 4 ^ h)⁻¹ := inv_anti₀ hpos hVh
      _ = 4 ^ h * Real.exp (-(h * L / 2)) := by rw [inv_div, Real.exp_neg]; field_simp
  have hsecond : q⁻¹ * (V ^ (2 * h))⁻¹ ≤
      8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by
    have hE := Real.exp_pos ((h : ℝ) ^ 3 * lα)
    have h1 : q⁻¹ * (V ^ (2 * h))⁻¹ ≤
        (2 ^ h * Real.exp (h * L) * Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) *
          (4 ^ h * Real.exp (-(h * L / 2))) := by
      have hq1 : q⁻¹ ≤ 2 ^ h * Real.exp (h * L) * Real.exp ((h : ℝ) ^ 3 * lα) *
          (Real.exp (A * L))⁻¹ := by
        refine hqinv.trans ?_
        gcongr
      gcongr
    have h2 : (2 ^ h * Real.exp (h * L) * Real.exp ((h : ℝ) ^ 3 * lα) * (Real.exp (A * L))⁻¹) *
          (4 ^ h * Real.exp (-(h * L / 2))) =
        8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (h * L / 2 - A * L) := by
      have : (8 : ℝ) ^ h = 2 ^ h * 4 ^ h := by rw [← mul_pow]; norm_num
      rw [this, show h * L / 2 - A * L = h * L + -(A * L) + -(h * L / 2) by ring,
        Real.exp_add, Real.exp_add, Real.exp_neg (A * L)]
      ring
    have h3 : Real.exp (h * L / 2 - A * L) ≤ Real.exp (A * L - h * L) := by
      refine Real.exp_le_exp.2 ?_
      nlinarith
    calc q⁻¹ * (V ^ (2 * h))⁻¹ ≤ _ := h1
      _ = _ := h2
      _ ≤ _ := by gcongr
  refine ⟨hq, ?_⟩
  have h8 : (1 : ℝ) ≤ 8 ^ h := one_le_pow₀ (by norm_num)
  have hE := Real.exp_pos ((h : ℝ) ^ 3 * lα)
  have hE2 := Real.exp_pos (A * L - h * L)
  calc q + q⁻¹ * (V ^ (2 * h))⁻¹ ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) +
        8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := add_le_add hqup hsecond
    _ ≤ 2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by
        have : 0 ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) := by positivity
        nlinarith

theorem exp_24_le : Real.exp 24 ≤ 3 * 10 ^ 10 := by
  have h1 := Real.exp_one_lt_d9
  have h2 : Real.exp 24 = Real.exp 1 ^ 24 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h2]
  have h3 : Real.exp 1 ^ 24 ≤ (2.7182818286 : ℝ) ^ 24 := by
    gcongr
  have h4 : (2.7182818286 : ℝ) ^ 24 ≤ 3 * 10 ^ 10 := by norm_num
  linarith

theorem exp_neg_12_le : Real.exp (-12) ≤ 1 / 10 ^ 5 := by
  rw [Real.exp_neg]
  have h1 := Real.exp_one_gt_d9
  have h2 : Real.exp 12 = Real.exp 1 ^ 12 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : (2.7 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 := by gcongr; linarith
  have h4 : (10 : ℝ) ^ 5 ≤ 2.7 ^ 12 := by norm_num
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [h2]
  linarith

/-- `ϑ = (1 - 1/k)^(12 k) ≤ 10^-5`. -/
theorem theta_le {k : ℕ} (hk : 2 ≤ k) :
    (1 - 1 / (k : ℝ)) ^ (12 * k) ≤ 1 / 10 ^ 5 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h0 : 0 ≤ 1 - 1 / (k : ℝ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have h1 : 1 - 1 / (k : ℝ) ≤ Real.exp (-(1 / (k : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (k : ℝ)))
    linarith
  calc (1 - 1 / (k : ℝ)) ^ (12 * k) ≤ Real.exp (-(1 / (k : ℝ))) ^ (12 * k) :=
        pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-12) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        field_simp
    _ ≤ 1 / 10 ^ 5 := exp_neg_12_le

/-- `(1 - 1/k)^(-12k) ≤ e^24`. -/
theorem theta_inv_le {k : ℕ} (hk : 2 ≤ k) :
    (1 - 1 / (k : ℝ)) ^ (-((12 * k : ℕ) : ℤ)) ≤ Real.exp 24 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have h0 : 0 < 1 - 1 / (k : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hinv : (1 - 1 / (k : ℝ))⁻¹ ≤ Real.exp (1 / ((k : ℝ) - 1)) := by
    have h1 : (1 - 1 / (k : ℝ))⁻¹ = 1 + 1 / ((k : ℝ) - 1) := by
      field_simp; ring
    rw [h1]
    have := Real.add_one_le_exp (1 / ((k : ℝ) - 1))
    linarith
  rw [zpow_neg, zpow_natCast, ← inv_pow]
  calc ((1 - 1 / (k : ℝ))⁻¹) ^ (12 * k) ≤ Real.exp (1 / ((k : ℝ) - 1)) ^ (12 * k) :=
        pow_le_pow_left₀ (by positivity) hinv _
    _ = Real.exp (12 * k / ((k : ℝ) - 1)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
    _ ≤ Real.exp 24 := by
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ hk1]
        nlinarith

/-- The size condition of the mean value theorem holds for `k = 10 ⌈A⌉`, `m = 12 k`. -/
theorem threshold_le {k : ℕ} {C₂ A L V : ℝ} (hk : 2 ≤ k) (hk2 : (k : ℝ) ≤ 25 / 2 * A)
    (hC₂ : 1 ≤ C₂) (hLA : 10 ^ 15 * C₂ * A ^ 2 ≤ L) (hV : Real.exp (L / 8) ≤ V) :
    (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-((12 * k : ℕ) : ℤ))) ≤ V := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hθ := theta_inv_le hk
  have hy : C₂ * k * (1 - 1 / (k : ℝ)) ^ (-((12 * k : ℕ) : ℤ)) ≤ C₂ * k * (3 * 10 ^ 10) := by
    have := hθ.trans exp_24_le
    gcongr
  have hA0 : 0 ≤ A := by
    by_contra h
    have : (k : ℝ) ≤ 25 / 2 * A := hk2
    nlinarith
  calc (k : ℝ) ^ (C₂ * k * (1 - 1 / (k : ℝ)) ^ (-((12 * k : ℕ) : ℤ))) ≤
        (k : ℝ) ^ (C₂ * k * (3 * 10 ^ 10)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hy
    _ = Real.exp (C₂ * k * (3 * 10 ^ 10) * Real.log k) := by
        rw [Real.rpow_def_of_pos hk0]; ring_nf
    _ ≤ Real.exp (L / 8) := by
        refine Real.exp_le_exp.2 ?_
        have hlog : Real.log k ≤ k := by
          have := Real.log_le_sub_one_of_pos hk0
          linarith
        have h1 : C₂ * k * (3 * 10 ^ 10) * Real.log k ≤ C₂ * k * (3 * 10 ^ 10) * k := by
          gcongr
        have h2 : (k : ℝ) * k ≤ (25 / 2 * A) * (25 / 2 * A) := by gcongr
        have h3 : C₂ * (k * k) * (3 * 10 ^ 10) ≤ C₂ * ((25 / 2 * A) * (25 / 2 * A)) *
            (3 * 10 ^ 10) := by gcongr
        have h4 : C₂ * ((25 / 2 * A) * (25 / 2 * A)) * (3 * 10 ^ 10) ≤ L / 8 := by
          have : 8 * (C₂ * ((25 / 2 * A) * (25 / 2 * A)) * (3 * 10 ^ 10)) ≤
              10 ^ 15 * C₂ * A ^ 2 := by
            have hp : 0 ≤ C₂ * A ^ 2 := by positivity
            nlinarith
          linarith
        nlinarith
    _ ≤ V := hV

theorem prod_G_le {k : ℕ} (I : Finset ℕ) (hI : I ⊆ Icc 1 k) (G : ℕ → ℝ) {Γ L A : ℝ}
    (hG0 : ∀ h ∈ Icc 1 k, 0 ≤ G h)
    (hG : ∀ h ∈ Icc 1 k, G h ≤ Γ * Real.exp (-(L * (if h ∈ I then (h : ℝ) - A else 0)))) :
    ∏ h ∈ Icc 1 k, G h ≤ Γ ^ k * Real.exp (-(L * ∑ h ∈ I, ((h : ℝ) - A))) := by
  calc ∏ h ∈ Icc 1 k, G h ≤ ∏ h ∈ Icc 1 k,
        (Γ * Real.exp (-(L * (if h ∈ I then (h : ℝ) - A else 0)))) :=
        Finset.prod_le_prod hG0 hG
    _ = Γ ^ k * Real.exp (-(L * ∑ h ∈ I, ((h : ℝ) - A))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel,
          ← Real.exp_sum]
        congr 2
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_ite_mem,
          Finset.inter_eq_right.2 hI]

theorem cast_ell (k V h : ℕ) :
    ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ) = 13 * (k : ℝ) ^ 2 * (V : ℝ) ^ h := by
  push_cast; ring

theorem lambda_bounds {L : ℝ} {k V : ℕ} (hL16 : 16 * 10 ^ 15 ≤ L) (hkR : 2 ≤ (k : ℝ))
    (hV1 : (1 : ℝ) ≤ V) (hV2 : (V : ℝ) ≤ Real.exp (L / 4)) :
    1 ≤ Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)) ∧
      Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)) ≤ 40 * k * L := by
  have hVR : (0 : ℝ) < V := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hlogV : Real.log V ≤ L / 4 := by
    rw [Real.log_le_iff_le_exp hVR]; exact hV2
  have hlogV0 : 0 ≤ Real.log V := Real.log_nonneg hV1
  have hΛ' : Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)) =
      Real.log 39 + 2 * Real.log k + k * Real.log V := by
    rw [cast_ell, show 3 * (13 * (k : ℝ) ^ 2 * (V : ℝ) ^ k) = 39 * (k : ℝ) ^ 2 * (V : ℝ) ^ k by
      ring, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hΛ']
  constructor
  · have h39 : 1 ≤ Real.log 39 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    have : 0 ≤ Real.log k := Real.log_nonneg (by linarith)
    have : 0 ≤ (k : ℝ) * Real.log V := by positivity
    linarith
  · have h1 : Real.log 39 ≤ 38 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 39 by norm_num); linarith
    have h2 : Real.log k ≤ k := by
      have := Real.log_le_sub_one_of_pos hkpos; linarith
    have h3 : (k : ℝ) * Real.log V ≤ k * (L / 4) := by gcongr
    have h4 : (38 : ℝ) ≤ k * L := by nlinarith
    have h5 : (k : ℝ) ≤ k * L := by nlinarith
    nlinarith

theorem log_cast_nonneg {k V : ℕ} (h : ℕ) (hV : 1 ≤ V) (hk : 1 ≤ k) :
    0 ≤ Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) := by
  refine Real.log_nonneg ?_
  rw [cast_ell]
  have h0 : (1 : ℝ) ≤ V := by exact_mod_cast hV
  have h1 : (1 : ℝ) ≤ (V : ℝ) ^ h := one_le_pow₀ h0
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- The bound for the factor of an index `h` of the good set. -/
theorem G_term_bound {C_D lα L A Λ Γ : ℝ} {k V h : ℕ} (hCD : 0 < C_D) (hlα0 : 0 ≤ lα)
    (hV : 1 ≤ V) (hk : 1 ≤ k) (hh : h ≤ k)
    (hΛdef : Λ = Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)))
    (hΓ : 2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ ≤ Γ) :
    C_D * (2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L)) *
        Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) ≤
      Γ * Real.exp (-(L * ((h : ℝ) - A))) := by
  have hhk : (h : ℝ) ≤ k := by exact_mod_cast hh
  have h8 : (8 : ℝ) ^ h ≤ 8 ^ k := pow_le_pow_right₀ (by norm_num) hh
  have hexph : Real.exp ((h : ℝ) ^ 3 * lα) ≤ Real.exp ((k : ℝ) ^ 3 * lα) := by
    refine Real.exp_le_exp.2 ?_
    have : (h : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hhk 3
    exact mul_le_mul_of_nonneg_right this hlα0
  have hlogle : Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) ≤ Λ := by
    rw [hΛdef]
    have hpos : (0 : ℝ) < 3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ) := by
      rw [cast_ell]
      have : (0 : ℝ) < V := by exact_mod_cast hV
      have : (0 : ℝ) < k := by exact_mod_cast hk
      positivity
    refine Real.log_le_log hpos ?_
    have h1 : V ^ h ≤ V ^ k := Nat.pow_le_pow_right hV hh
    have h2 : k * (k + 12 * k) * V ^ h ≤ k * (k + 12 * k) * V ^ k := Nat.mul_le_mul_left _ h1
    have h3 : ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ) ≤ ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ) := by
      exact_mod_cast h2
    linarith
  have hE : Real.exp (A * L - h * L) = Real.exp (-(L * ((h : ℝ) - A))) := by
    congr 1; ring
  have h0 : 0 ≤ Real.exp (-(L * ((h : ℝ) - A))) := (Real.exp_pos _).le
  have hgle : 2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L) ≤
      2 * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Real.exp (-(L * ((h : ℝ) - A))) := by
    rw [hE]
    gcongr
  have hlog0 := log_cast_nonneg (k := k) h hV hk
  calc C_D * (2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L)) *
        Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ))
      ≤ C_D * (2 * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Real.exp (-(L * ((h : ℝ) - A)))) * Λ := by
        gcongr
    _ = (2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ) *
        Real.exp (-(L * ((h : ℝ) - A))) := by ring
    _ ≤ Γ * Real.exp (-(L * ((h : ℝ) - A))) := by gcongr

/-- Assembling the right-hand side of `vino_pointwise` into an exponential. -/
theorem rhs_bound {C₁ Γ ϑ L E G : ℝ} {k V : ℕ} (hC₁ : 1 ≤ C₁) (hΓ : 0 < Γ) (hk : 1 ≤ k)
    (hV1 : 1 ≤ V) (hVle : (V : ℝ) ≤ Real.exp (L / 4)) (hϑ0 : 0 ≤ ϑ) (hG0 : 0 ≤ G)
    (hG : G ≤ Γ ^ k * Real.exp (-(L * E))) :
    C₁ ^ (2 * (k * (k + 12 * k)) * (12 * k)) * ((k * (k + 12 * k) : ℕ) : ℝ) ^ (2 * k) *
        (V : ℝ) ^ ((4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) + k * (k + 1) * ϑ) * G ≤
      ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) *
        Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁ + 2 * k * Real.log (13 * (k : ℝ) ^ 2) +
          L * (k * (k + 1)) * ϑ / 4 + k * Real.log Γ - L * E) := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV1
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hC0 : 0 < C₁ := by linarith
  have hℓ : ((k * (k + 12 * k) : ℕ) : ℝ) = 13 * (k : ℝ) ^ 2 := by push_cast; ring
  -- the four factors
  have e1 : C₁ ^ (2 * (k * (k + 12 * k)) * (12 * k)) =
      Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁) := by
    conv_lhs => rw [← Real.exp_log hC0]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : ((k * (k + 12 * k) : ℕ) : ℝ) ^ (2 * k) =
      Real.exp (2 * k * Real.log (13 * (k : ℝ) ^ 2)) := by
    rw [hℓ]
    conv_lhs => rw [← Real.exp_log (show (0 : ℝ) < 13 * (k : ℝ) ^ 2 by positivity)]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e3 : (V : ℝ) ^ ((4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) + k * (k + 1) * ϑ) ≤
      ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) * Real.exp (L * (k * (k + 1)) * ϑ / 4) := by
    rw [Real.rpow_add hV0]
    have h1 : (V : ℝ) ^ (4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) =
        ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) := by
      have hexp : (4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) =
          ((2 * (2 * (k * (k + 12 * k)) ^ 2) : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_mul]
    have h2 : (V : ℝ) ^ ((k : ℝ) * (k + 1) * ϑ) ≤ Real.exp (L * (k * (k + 1)) * ϑ / 4) := by
      calc (V : ℝ) ^ ((k : ℝ) * (k + 1) * ϑ) ≤ (Real.exp (L / 4)) ^ ((k : ℝ) * (k + 1) * ϑ) :=
            Real.rpow_le_rpow hV0.le hVle (by positivity)
        _ = Real.exp (L * (k * (k + 1)) * ϑ / 4) := by
            rw [← Real.exp_mul]; congr 1; ring
    rw [h1]
    gcongr
  have e4 : Γ ^ k = Real.exp (k * Real.log Γ) := by
    conv_lhs => rw [← Real.exp_log hΓ]
    rw [← Real.exp_nat_mul]
  have hE4 : G ≤ Real.exp (k * Real.log Γ - L * E) := by
    refine hG.trans (le_of_eq ?_)
    rw [e4, ← Real.exp_add]; congr 1
  have hpos1 : 0 < Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (2 * k * Real.log (13 * (k : ℝ) ^ 2)) := Real.exp_pos _
  have hpos3 : 0 < ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) := by positivity
  calc C₁ ^ (2 * (k * (k + 12 * k)) * (12 * k)) * ((k * (k + 12 * k) : ℕ) : ℝ) ^ (2 * k) *
        (V : ℝ) ^ ((4 * ((k * (k + 12 * k) : ℕ) : ℝ) ^ 2) + k * (k + 1) * ϑ) * G
      ≤ Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁) *
        Real.exp (2 * k * Real.log (13 * (k : ℝ) ^ 2)) *
        (((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) * Real.exp (L * (k * (k + 1)) * ϑ / 4)) *
        Real.exp (k * Real.log Γ - L * E) := by
        rw [e1, e2]
        gcongr
    _ = ((V : ℝ) ^ 2) ^ (2 * (k * (k + 12 * k)) ^ 2) *
        (Real.exp (312 * (k : ℝ) ^ 3 * Real.log C₁) *
          Real.exp (2 * k * Real.log (13 * (k : ℝ) ^ 2)) *
          Real.exp (L * (k * (k + 1)) * ϑ / 4) * Real.exp (k * Real.log Γ - L * E)) := by ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring

theorem logGamma_le {C_D lα Λ Γ : ℝ} {k : ℕ} (hCD : 0 < C_D) (hlα0 : 0 ≤ lα) (hΛ1 : 1 ≤ Λ)
    (hΓ : Γ = 3 + 2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ) :
    Real.log Γ ≤ Real.log (3 + 2 * C_D) + k * Real.log 8 + (k : ℝ) ^ 3 * lα + Real.log Λ := by
  have h8 : (1 : ℝ) ≤ 8 ^ k := one_le_pow₀ (by norm_num)
  have hexp1 : (1 : ℝ) ≤ Real.exp ((k : ℝ) ^ 3 * lα) := Real.one_le_exp (by positivity)
  have hΓpos : 0 < Γ := by rw [hΓ]; positivity
  have hle : Γ ≤ (3 + 2 * C_D) * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ := by
    rw [hΓ]
    have h1 : 1 ≤ 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ := by
      have := one_le_mul_of_one_le_of_one_le h8 hexp1
      exact one_le_mul_of_one_le_of_one_le this hΛ1
    nlinarith
  calc Real.log Γ ≤ Real.log ((3 + 2 * C_D) * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ) :=
        Real.log_le_log hΓpos hle
    _ = Real.log (3 + 2 * C_D) + k * Real.log 8 + (k : ℝ) ^ 3 * lα + Real.log Λ := by
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]

theorem root_const {A L : ℝ} {k : ℕ} (hA : 4 ≤ A) (hkA2 : (k : ℝ) ≤ 25 / 2 * A) (hL0 : 0 < L) :
    ((2 * (k * (k + 12 * k)) ^ 2 : ℕ) : ℝ) * (1 / 10 ^ 10 * (L / A ^ 2)) ≤ A ^ 2 * L / 500 := by
  have hA0 : 0 < A := by linarith
  have hkpos : (0 : ℝ) ≤ k := by positivity
  have h1 : ((2 * (k * (k + 12 * k)) ^ 2 : ℕ) : ℝ) = 338 * (k : ℝ) ^ 4 := by push_cast; ring
  have hk4 : (k : ℝ) ^ 4 ≤ (25 / 2 * A) ^ 4 := pow_le_pow_left₀ hkpos hkA2 4
  rw [h1]
  have hA2 : 0 < A ^ 2 := by positivity
  have hu : 0 ≤ A ^ 2 * L := by positivity
  calc 338 * (k : ℝ) ^ 4 * (1 / 10 ^ 10 * (L / A ^ 2)) ≤
        338 * (25 / 2 * A) ^ 4 * (1 / 10 ^ 10 * (L / A ^ 2)) := by gcongr
    _ = 338 * 24414.0625 / 10 ^ 10 * (A ^ 2 * L) := by field_simp; ring
    _ ≤ A ^ 2 * L / 500 := by linarith

theorem finish_root {s V T A L : ℝ} {N : ℕ} (hs : 0 ≤ s) (hV : 0 ≤ V) (hNpos : N ≠ 0)
    (hN : s ^ N ≤ V ^ N * Real.exp T) (hT : T ≤ -(A ^ 2 * L) / 500)
    (hNc : (N : ℝ) * (1 / 10 ^ 10 * (L / A ^ 2)) ≤ A ^ 2 * L / 500) :
    s ≤ V * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
  have hfin : s ^ N ≤ (V * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) ^ N := by
    rw [mul_pow, ← Real.exp_nat_mul]
    refine hN.trans ?_
    gcongr
    have : -(A ^ 2 * L) / 500 ≤ -((N : ℝ) * (1 / 10 ^ 10 * (L / A ^ 2))) := by linarith
    calc T ≤ -(A ^ 2 * L) / 500 := hT
      _ ≤ _ := this
      _ = _ := by ring
  exact (pow_le_pow_iff_left₀ hs (by positivity) hNpos).1 hfin

/-- **The nontrivial regime** (IK Step VII, with `k = 10 ⌈A⌉`, `m = 12 k`, `ℓ = k (k + m)`):
`X = exp L`, `F = exp (A L)`, `α = exp lα`, the coefficients `αf h` of the polynomial satisfy
`α^(-h³) F ≤ n^h |αf h| ≤ α^(h³) F` for `h ≤ k`, `P = V ≈ X^(1/4)`, and `L ≥ K₀ A²`. -/
theorem nontrivial_core {C₁ C₂ C_D : ℝ} (hH : VinoHolder) (hM : MVTWith C₁ C₂) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hCD : 0 < C_D) (hD : DBoundWith C_D) {L A lα n : ℝ} (V : ℕ)
    (αf : ℕ → ℝ) (hA : 4 ≤ A) (hlα0 : 0 ≤ lα) (hlα : lα * A ^ 2 ≤ L / 10 ^ 8)
    (hL : 10 ^ 15 * (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂) * A ^ 2 ≤ L)
    (hn1 : Real.exp L ≤ n) (hn2 : n ≤ 2 * Real.exp L) (hV1 : Real.exp (L / 4) / 2 ≤ V)
    (hV2 : (V : ℝ) ≤ Real.exp (L / 4))
    (hcoef : ∀ h : ℕ, 1 ≤ h → h ≤ 10 * ⌈A⌉₊ →
      Real.exp (-(h : ℝ) ^ 3 * lα) * Real.exp (A * L) ≤ n ^ h * |αf h| ∧
        n ^ h * |αf h| ≤ Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L)) :
    ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (∑ j ∈ range (10 * ⌈A⌉₊ + 1), αf j * ((x * y : ℕ) : ℝ) ^ j)‖ ≤
      (V : ℝ) ^ 2 * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
  have hA0 : 0 < A := by linarith
  have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hlogD : 0 ≤ Real.log (3 + 2 * C_D) := Real.log_nonneg (by linarith)
  have hL16 : 16 * 10 ^ 15 ≤ L := by nlinarith
  have hL0 : 0 < L := by linarith
  obtain ⟨k, hk⟩ : ∃ k, k = 10 * ⌈A⌉₊ := ⟨_, rfl⟩
  rw [← hk] at hcoef ⊢
  have hkA1 : 10 * A ≤ k := by
    rw [hk]; push_cast; have := Nat.le_ceil A; linarith
  have hkA2 : (k : ℝ) ≤ 25 / 2 * A := by
    rw [hk]; push_cast; have := Nat.ceil_lt_add_one hA0.le; linarith
  have hk2 : 2 ≤ k := by
    by_contra hcon
    have : (k : ℝ) ≤ 1 := by exact_mod_cast (by omega : k ≤ 1)
    linarith
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hV8 : Real.exp (L / 8) ≤ V := by
    refine le_trans ?_ hV1
    have h1 : Real.exp (L / 4) = Real.exp (L / 8) * Real.exp (L / 8) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : (2 : ℝ) ≤ Real.exp (L / 8) := by
      have := Real.add_one_le_exp (L / 8); linarith
    rw [h1]; nlinarith [Real.exp_pos (L / 8)]
  have hV1' : (1 : ℝ) ≤ V := by
    have h1 : (1 : ℝ) ≤ Real.exp (L / 8) := Real.one_le_exp (by linarith)
    linarith
  have hVpos : 1 ≤ V := by exact_mod_cast hV1'
  have hP := threshold_le (C₂ := C₂) (A := A) (L := L) (V := V) hk2 hkA2 hC₂
    (by
      have : 10 ^ 15 * C₂ * A ^ 2 ≤ 10 ^ 15 * (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂) *
          A ^ 2 := by gcongr; linarith
      linarith) hV8
  -- the set of good indices
  set I : Finset ℕ := Ioc ⌊A⌋₊ ⌊4 * A / 3⌋₊ with hI
  have hIk : ∀ h ∈ I, 1 ≤ h ∧ h ≤ k ∧ (h : ℝ) ≤ 4 / 3 * A := by
    intro h hh
    rw [hI, Finset.mem_Ioc] at hh
    have h1 : (h : ℝ) ≤ 4 * A / 3 := le_trans (by exact_mod_cast hh.2) (Nat.floor_le (by linarith))
    refine ⟨by omega, ?_, by linarith⟩
    have : (h : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hIsub : I ⊆ Icc 1 k := fun h hh => by
    obtain ⟨h1, h2, -⟩ := hIk h hh
    exact Finset.mem_Icc.2 ⟨h1, h2⟩
  have hexpL : ∀ h : ℕ, (Real.exp L) ^ h = Real.exp (h * L) := fun h => by
    rw [← Real.exp_nat_mul]
  let g : ℕ → ℝ := fun h => 2 * 8 ^ h * Real.exp ((h : ℝ) ^ 3 * lα) * Real.exp (A * L - h * L)
  have hg : ∀ h ∈ I, αf h ≠ 0 ∧ |αf h| + |αf h|⁻¹ * ((V : ℝ) ^ (2 * h))⁻¹ ≤ g h := by
    intro h hh
    obtain ⟨h1, h2, h3⟩ := hIk h hh
    obtain ⟨hlow, hupp⟩ := hcoef h h1 (hk ▸ h2)
    obtain ⟨hq, hq2⟩ := hg_bound hL0 h3 hn1 hn2 hV1 hlow hupp
    exact ⟨abs_pos.1 hq, hq2⟩
  have hVR : (0 : ℝ) < V := by linarith
  have hkpos : (0 : ℝ) < k := by linarith
  have hkL : (k : ℝ) ≤ L := by
    have : A ≤ L / (4 * 10 ^ 15) := by rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith
  obtain ⟨hΛ1, hΛ2⟩ := lambda_bounds (k := k) (V := V) hL16 hkR hV1' hV2
  set Λ : ℝ := Real.log (3 * ((k * (k + 12 * k) * V ^ k : ℕ) : ℝ)) with hΛ
  set Γ : ℝ := 3 + 2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ with hΓ
  have hΓ3 : 3 ≤ Γ := by
    have : 0 ≤ 2 * C_D * 8 ^ k * Real.exp ((k : ℝ) ^ 3 * lα) * Λ := by positivity
    linarith
  have hGb : ∀ h ∈ Icc 1 k, (if h ∈ I then C_D * g h *
      Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) else 3) ≤
      Γ * Real.exp (-(L * (if h ∈ I then (h : ℝ) - A else 0))) := by
    intro h hh
    rw [Finset.mem_Icc] at hh
    by_cases hhI : h ∈ I
    · simp only [hhI, ↓reduceIte]
      exact G_term_bound hCD hlα0 hVpos (by omega) hh.2 hΛ (by rw [hΓ]; linarith)
    · simp only [hhI, ↓reduceIte]
      simpa using hΓ3
  have hG0 : ∀ h ∈ Icc 1 k, 0 ≤ (if h ∈ I then C_D * g h *
      Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) else 3) := by
    intro h _
    by_cases hhI : h ∈ I
    · simp only [hhI, ↓reduceIte]
      have := log_cast_nonneg (k := k) h hVpos (by omega)
      simp only [g]
      positivity
    · simp only [hhI, ↓reduceIte]; norm_num
  have hprodG := prod_G_le (A := A) (L := L) I hIsub
    (fun h => if h ∈ I then C_D * g h * Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ))
      else 3) (Γ := Γ) hG0 hGb
  have hpt := vino_pointwise hH hM hC₁ hC₂ hCD hD k (12 * k) V hk2 (by omega) hP αf I g hg
  have hϑ0 : 0 ≤ (1 - 1 / (k : ℝ)) ^ (12 * k) := by
    refine pow_nonneg ?_ _
    rw [sub_nonneg, div_le_one hkpos]; linarith
  have hΓpos : 0 < Γ := by linarith
  have hGprod0 : 0 ≤ ∏ h ∈ Icc 1 k, (if h ∈ I then C_D * g h *
      Real.log (3 * ((k * (k + 12 * k) * V ^ h : ℕ) : ℝ)) else 3) :=
    Finset.prod_nonneg hG0
  have hrhs := rhs_bound (C₁ := C₁) (Γ := Γ) (ϑ := (1 - 1 / (k : ℝ)) ^ (12 * k)) (L := L)
    (E := ∑ h ∈ I, ((h : ℝ) - A)) hC₁ hΓpos (by omega) hVpos hV2 hϑ0 hGprod0 hprodG
  have hN := hpt.trans hrhs
  -- the exponent
  obtain ⟨-, hEsum⟩ := sum_gap_ge hA
  have hlogΓ := logGamma_le (k := k) hCD hlα0 hΛ1 hΓ
  have hM1 : (1 + Real.log C₁ + Real.log (3 + 2 * C_D)) ≤
      (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂) := by linarith
  have hLM : 10 ^ 15 * (1 + Real.log C₁ + Real.log (3 + 2 * C_D)) * A ^ 2 ≤ L := by
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hM1 (by positivity : (0 : ℝ) ≤ 10 ^ 15)) (sq_nonneg A)
    linarith
  have hcore := num_core (A := A) (L := L) (lα := lα) (C1 := C₁) (Cd := C_D)
    (ϑ := (1 - 1 / (k : ℝ)) ^ (12 * k)) (Λ := Λ) (E := ∑ h ∈ I, ((h : ℝ) - A)) (k := k)
    hA hkA1 hkA2 hC₁ hCD hLM hlα0 hlα hEsum hϑ0 (theta_le hk2) hΛ1 hΛ2
  have hT : 312 * (k : ℝ) ^ 3 * Real.log C₁ + 2 * k * Real.log (13 * (k : ℝ) ^ 2) +
      L * (k * (k + 1)) * (1 - 1 / (k : ℝ)) ^ (12 * k) / 4 + k * Real.log Γ -
        L * ∑ h ∈ I, ((h : ℝ) - A) ≤ -(A ^ 2 * L) / 500 := by
    have : (k : ℝ) * Real.log Γ ≤ k * (Real.log (3 + 2 * C_D) + k * Real.log 8 +
        (k : ℝ) ^ 3 * lα + Real.log Λ) := by gcongr
    linarith
  have hNpos : 2 * (k * (k + 12 * k)) ^ 2 ≠ 0 := by
    have : 0 < k * (k + 12 * k) := Nat.mul_pos (by omega) (by omega)
    positivity
  exact finish_root (norm_nonneg _) (by positivity) hNpos hN hT (root_const hA hkA2 hL0)

theorem card_Icc_le_real {a b : ℝ} (hab : a ≤ b) :
    ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  have h7 : ((⌊b⌋ + 1 - ⌈a⌉ : ℤ) : ℝ) ≤ b - a + 1 := by
    have := Int.floor_le b
    have := Int.le_ceil a
    push_cast
    linarith
  rcases le_or_gt 0 (⌊b⌋ + 1 - ⌈a⌉) with h8 | h8
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg h8]
    exact h7
  · rw [Int.toNat_of_nonpos h8.le]
    simp
    linarith

theorem norm_double_sum_le (V : ℕ) (f : ℕ → ℕ → ℝ) :
    ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V, vinoE (f x y)‖ ≤ (V : ℝ) ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ x ∈ Icc 1 V, ‖∑ y ∈ Icc 1 V, vinoE (f x y)‖ ≤ V := by
    intro x _
    refine (norm_sum_le _ _).trans ?_
    simp [norm_vinoE]
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  simp [sq]

/-- The pointwise bound for one `n` (both regimes). -/
theorem pointwise_n {C₁ C₂ C_D : ℝ} (hH : VinoHolder) (hMV : MVTWith C₁ C₂) (hC₁ : 1 ≤ C₁)
    (hC₂ : 1 ≤ C₂) (hCD : 0 < C_D) (hDb : DBoundWith C_D) {X F α a b L A : ℝ} {f : ℝ → ℝ}
    {n : ℤ} (V : ℕ) (hX0 : 0 < X) (hα0 : 0 < α) (hlα : 0 ≤ Real.log α)
    (hder : VinoDerivBound X F α a b f) (hXe : X = Real.exp L) (hFe : F = Real.exp (A * L))
    (hA4 : 4 ≤ A) (hlαA : Real.log α * A ^ 2 ≤ L / 10 ^ 8) (ha : X ≤ a) (hna : a ≤ n)
    (hnb : (n : ℝ) ≤ b) (hb : b ≤ 2 * X) (hVdef : V = ⌊X ^ ((1 : ℝ) / 4)⌋₊)
    (hY : X ^ ((1 : ℝ) / 4) = Real.exp (L / 4)) (hAL : Real.log F / Real.log X = A) :
    ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      (V : ℝ) ^ 2 * Real.exp (1 / 10 ^ 10 * (10 ^ 15 *
        (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂))) *
        Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
  have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hlogD : 0 ≤ Real.log (3 + 2 * C_D) := Real.log_nonneg (by linarith)
  set M₂ : ℝ := 1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂ with hM₂
  have hM₂1 : 1 ≤ M₂ := by rw [hM₂]; linarith
  set Cmax : ℝ := Real.exp (1 / 10 ^ 10 * (10 ^ 15 * M₂)) with hCmax
  have hCmax1 : 1 ≤ Cmax := Real.one_le_exp (by positivity)
  have hceilZ : ((⌈A⌉ : ℤ) : ℝ) = (⌈A⌉₊ : ℝ) := by
    rw [← Int.natCast_ceil_eq_ceil (by linarith), Int.cast_natCast]
  by_cases hbig : 10 ^ 15 * M₂ * A ^ 2 < L
  · have hL16 : 16 * 10 ^ 15 ≤ L := by nlinarith
    have hYge : 2 ≤ Real.exp (L / 4) := by
      have := Real.add_one_le_exp (L / 4); linarith
    have hV1 : Real.exp (L / 4) / 2 ≤ V := by
      have h1 : X ^ ((1 : ℝ) / 4) < V + 1 := by rw [hVdef]; exact Nat.lt_floor_add_one _
      rw [hY] at h1; linarith
    have hV2 : (V : ℝ) ≤ Real.exp (L / 4) := by
      rw [← hY, hVdef]; exact Nat.floor_le (by positivity)
    have hnc := nontrivial_core (C₁ := C₁) (C₂ := C₂) (C_D := C_D) hH hMV hC₁ hC₂ hCD hDb
      (L := L) (A := A) (lα := Real.log α) (n := (n : ℝ)) V
      (fun j => iteratedDeriv j f n / j.factorial) hA4 hlα hlαA hbig.le
      (by rw [← hXe]; linarith) (by rw [← hXe]; linarith) hV1 hV2
      (by
        intro h h1 h2
        have hhr : (h : ℝ) ≤ 10 * ((⌈A⌉ : ℤ) : ℝ) + 1 := by
          rw [hceilZ]
          have : h ≤ 10 * ⌈A⌉₊ := h2
          have : (h : ℝ) ≤ 10 * (⌈A⌉₊ : ℝ) := by exact_mod_cast this
          linarith
        obtain ⟨hl, hu⟩ := hder h h1 (by rw [hAL]; exact hhr) (n : ℝ) ⟨hna, hnb⟩
        have hfac : (0 : ℝ) < h.factorial := by positivity
        have habs : ∀ x : ℝ, (n : ℝ) ^ h * |x / h.factorial| = (n : ℝ) ^ h * |x| / h.factorial := by
          intro x
          rw [abs_div, Nat.abs_cast, mul_div_assoc]
        have e1 : α ^ (-((h : ℝ) ^ 3)) = Real.exp (-(h : ℝ) ^ 3 * Real.log α) := by
          rw [Real.rpow_def_of_pos hα0]; congr 1; ring
        have e2 : α ^ ((h : ℝ) ^ 3) = Real.exp ((h : ℝ) ^ 3 * Real.log α) := by
          rw [Real.rpow_def_of_pos hα0]; congr 1; ring
        rw [e1, hFe] at hl
        rw [e2, hFe] at hu
        change _ ≤ (n : ℝ) ^ h * |iteratedDeriv h f n / h.factorial| ∧
          (n : ℝ) ^ h * |iteratedDeriv h f n / h.factorial| ≤ _
        rw [habs]
        exact ⟨hl, hu⟩)
    have : (V : ℝ) ^ 2 * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) ≤
        (V : ℝ) ^ 2 * Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
      have h0 : 0 ≤ (V : ℝ) ^ 2 * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by positivity
      nlinarith
    exact hnc.trans this
  · have hA0 : 0 < A := by linarith
    have hKle : L / A ^ 2 ≤ 10 ^ 15 * M₂ := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h1 : 1 ≤ Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
      rw [hCmax, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    have h2 := norm_double_sum_le V (fun x y => vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))
    calc _ ≤ (V : ℝ) ^ 2 := h2
      _ = (V : ℝ) ^ 2 * 1 := by ring
      _ ≤ (V : ℝ) ^ 2 * (Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) := by gcongr
      _ = _ := by ring

/-- **Lemma 4.1 from the three ingredients**: the polynomial-phase form of Vinogradov's estimate
(`VinogradovPoly`) follows from `VinoMVT`, `VinoHolder` and `VinoDBound`. -/
theorem vinogradovPoly_of (hM : VinoMVT) (hH : VinoHolder) (hD : VinoDBound) :
    VinogradovPoly := by
  obtain ⟨C₁, C₂, hC₁, hC₂, hMV⟩ := hM
  obtain ⟨C_D, hCD, hDb⟩ := hD
  set Cmax : ℝ := Real.exp (1 / 10 ^ 10 * (10 ^ 15 *
    (1 + Real.log C₁ + Real.log (3 + 2 * C_D) + C₂))) with hCmax
  have hlogC : 0 ≤ Real.log C₁ := Real.log_nonneg hC₁
  have hlogD : 0 ≤ Real.log (3 + 2 * C_D) := Real.log_nonneg (by linarith)
  have hCmax1 : 1 ≤ Cmax := Real.one_le_exp (by positivity)
  refine ⟨1 / 10 ^ 10, by norm_num, 1 / 10 ^ 8, by norm_num, 3 / 2 * Cmax, by positivity, ?_⟩
  intro X F α a b f hX hF hα ha hab hb hcd hder hsmall
  have hX0 : 0 < X := by linarith
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hLF : 4 * Real.log X ≤ Real.log F := by
    have := Real.log_le_log (by positivity) hF
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hα0 : 0 < α := by linarith
  have hlα : 0 ≤ Real.log α := Real.log_nonneg hα
  have hF0 : 0 < F := by linarith [pow_pos hX0 4]
  set L : ℝ := Real.log X with hLdef
  set A : ℝ := Real.log F / L with hAdef
  have hLF' : Real.log F = A * L := by rw [hAdef]; field_simp
  have hA4 : 4 ≤ A := by rw [hAdef, le_div_iff₀ hL]; exact hLF
  have hXe : X = Real.exp L := by rw [hLdef, Real.exp_log hX0]
  have hFe : F = Real.exp (A * L) := by rw [← hLF', Real.exp_log hF0]
  have hlαA : Real.log α * A ^ 2 ≤ L / 10 ^ 8 := by
    have h1 : Real.log α * Real.log F ^ 2 / L ^ 3 = Real.log α * A ^ 2 / L := by
      rw [hLF']; field_simp
    rw [h1, div_lt_iff₀ hL] at hsmall
    linarith
  have hKexp : -(1 / 10 ^ 10 : ℝ) * L ^ 3 / Real.log F ^ 2 = -(1 / 10 ^ 10) * (L / A ^ 2) := by
    rw [hLF']; field_simp
  rw [hKexp]
  set V : ℕ := ⌊X ^ ((1 : ℝ) / 4)⌋₊ with hVdef
  have hY : X ^ ((1 : ℝ) / 4) = Real.exp (L / 4) := by
    rw [Real.rpow_def_of_pos hX0, ← hLdef]; congr 1; ring
  have hV1' : 1 ≤ V := Nat.le_floor (by
    rw [hY, Nat.cast_one]; exact Real.one_le_exp (by linarith : 0 ≤ L / 4))
  have hpt : ∀ n ∈ Icc ⌈a⌉ ⌊b⌋,
      ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      (V : ℝ) ^ 2 * Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hna : a ≤ n := (Int.le_ceil a).trans (by exact_mod_cast hn.1)
    have hnb : (n : ℝ) ≤ b := (by exact_mod_cast hn.2 : (n : ℝ) ≤ ⌊b⌋).trans (Int.floor_le b)
    exact pointwise_n hH hMV hC₁ hC₂ hCD hDb V hX0 hα0 hlα hder hXe hFe hA4 hlαA ha hna hnb hb
      hVdef hY rfl
  have hVR : (0 : ℝ) < V := by exact_mod_cast hV1'
  have hE0 : 0 ≤ Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by positivity
  have hsum : ∑ n ∈ Icc ⌈a⌉ ⌊b⌋, ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))‖ ≤
      (Icc ⌈a⌉ ⌊b⌋).card * ((V : ℝ) ^ 2 * Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) := by
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ hpt
  have hcard : ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ 3 / 2 * (α * X) := by
    have := card_Icc_le_real hab
    nlinarith
  calc ((V : ℝ) ^ 2)⁻¹ * ∑ n ∈ Icc ⌈a⌉ ⌊b⌋, ‖∑ x ∈ Icc 1 V, ∑ y ∈ Icc 1 V,
        vinoE (vinoPoly f (10 * ⌈A⌉₊) n ((x * y : ℕ) : ℝ))‖
      ≤ ((V : ℝ) ^ 2)⁻¹ * ((Icc ⌈a⌉ ⌊b⌋).card *
        ((V : ℝ) ^ 2 * Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)))) := by gcongr
    _ = (Icc ⌈a⌉ ⌊b⌋).card * (Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) := by
        have hV2ne : ((V : ℝ) ^ 2) ≠ 0 := by positivity
        generalize ((Icc ⌈a⌉ ⌊b⌋).card : ℝ) = c
        generalize Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) = E
        generalize Cmax = C
        generalize ((V : ℝ) ^ 2) = W at hV2ne
        field_simp
    _ ≤ (3 / 2 * (α * X)) * (Cmax * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2))) := by gcongr
    _ = 3 / 2 * Cmax * α * X * Real.exp (-(1 / 10 ^ 10) * (L / A ^ 2)) := by ring

end Singmaster
end


/- ---- Singmaster.MRSTT.Vinogradov (public v1.0.0; embedded from its audited source) ---- -/

section
-- Port for Lean 4.34.1 from SingmasterBounds 6bbbb938 (2026-12-16); compatibility changes only. See LICENSE-SingmasterBounds.
/-
Copyright (c) 2026 Mohammad Razeghi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohammad Razeghi
-/

/-!
# Vinogradov's exponential sum estimate (MRSTT Lemma 4.1 = Iwaniec–Kowalski Theorem 8.25)

Let `X ≥ 2`, `F ≥ X^4`, `α ≥ 1`, `[a, b] ⊂ [X, 2X]`, and let `f` be smooth near `[a, b]` with
`α^(-r³) F ≤ t^r |f⁽ʳ⁾(t)| / r! ≤ α^(r³) F` for `t ∈ [a, b]` and `1 ≤ r ≤ 10 ⌈log F / log X⌉ + 1`.
If `log α (log F)² / (log X)³ < δ` then `∑_{a ≤ n ≤ b} e(f(n)) ≪ α X exp (-c (log X)³ / (log F)²)`.

The proof follows Iwaniec–Kowalski, §8.5, and is split over the files `Vinogradov/*.lean`:

* `Reduction`: Taylor expansion and averaging over `q = x y` (IK Steps I–II);
* `Holder`: Hölder's inequality and the reduction to linear sums (IK Steps III–IV);
* `MeanValue`, `Padic`: Vinogradov's mean value theorem (IK Step V);
* `LinearSums`: the linear sums (IK Step VI);
* `Pointwise`, `Assembly`: the choice of parameters (IK Step VII).

`vinogradov_expSum` is stated for `C^∞` phases, `ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)` (in Mathlib
`⊤ : WithTop ℕ∞` means analytic). `vinogradovEstimate` is the weaker form `VinogradovEstimate`
for analytic phases, which is the one used in Proposition 4.2.
-/

namespace Singmaster

open scoped Real

/-- **Vinogradov's exponential sum estimate** (MRSTT Lemma 4.1, IK Theorem 8.25). -/
theorem vinogradov_expSum :
    ∃ c > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ (X F α a b : ℝ) (f : ℝ → ℝ), 2 ≤ X → X ^ 4 ≤ F → 1 ≤ α →
    X ≤ a → a ≤ b → b ≤ 2 * X →
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f (Set.Ioo (a - 1) (b + 1)) →
    (∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 10 * ⌈Real.log F / Real.log X⌉ + 1 → ∀ t ∈ Set.Icc a b,
        α ^ (-((r : ℝ) ^ 3)) * F ≤ t ^ r * |iteratedDeriv r f t| / r.factorial ∧
          t ^ r * |iteratedDeriv r f t| / r.factorial ≤ α ^ ((r : ℝ) ^ 3) * F) →
    Real.log α * Real.log F ^ 2 / Real.log X ^ 3 < δ →
    ‖∑ n ∈ Finset.Icc ⌈a⌉ ⌊b⌋, Complex.exp (2 * π * Complex.I * f n)‖ ≤
      C * α * X * Real.exp (-c * Real.log X ^ 3 / Real.log F ^ 2) :=
  vinogradov_expSum_of_poly
    (vinogradovPoly_of (vino_mvt_of_padic vino_padic) vino_holder vino_dBound)

/-- MRSTT Lemma 4.1 in the form `VinogradovEstimate` (analytic phases). -/
theorem vinogradovEstimate : VinogradovEstimate := by
  obtain ⟨c, hc, δ, hδ, C, hC, h⟩ := vinogradov_expSum
  exact ⟨c, hc, δ, hδ, C, hC, fun X F α a b f hX hF hα hXa hab hb hf hr hδ' =>
    h X F α a b f hX hF hα hXa hab hb (hf.of_le le_top) hr hδ'⟩

end Singmaster
end


/- The same real endpoints, written using the challenge's natural indices.
The published auxiliary theorem sums over integer indices. -/
private theorem ltsMixed_window {X u : ℝ} (hX : 0 ≤ X) (hu : u ≤ 2 * X)
    (g : ℝ → ℂ) :
    (∑ n ∈ (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ => (n : ℝ) ≤ u), g n) =
      ∑ n ∈ Finset.Icc ⌈X⌉ ⌊u⌋, g n := by
  classical
  refine Finset.sum_bij (fun n _ => (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, Int.cast_natCast]
    exact ⟨Nat.ceil_le.mp (Finset.mem_Icc.mp hn1).1, hn2⟩
  · intro a _ b _ hab
    exact_mod_cast hab
  · intro b hb
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hb
    have hb0 : 0 ≤ b := by exact_mod_cast hX.trans hb.1
    have hbb := Int.toNat_of_nonneg hb0
    have hbr : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast hbb
    refine ⟨b.toNat, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩, hbb⟩
    · exact Nat.ceil_le.mpr (hbr.symm ▸ hb.1)
    · exact (Nat.le_floor_iff (by positivity : 0 ≤ 2 * X)).2 (hbr.symm ▸ hb.2.trans hu)
    · exact hbr.symm ▸ hb.2
  · intro n _
    simp only [Int.cast_natCast]

open Filter Real in
theorem OMA.solution : OMA.R_Singmaster_singmaster_R1_H2_R1.H2 := by
  classical
  unfold OMA.R_Singmaster_singmaster_R1_H2_R1.H2
  have h : Singmaster.ExpSumIntegersEstimate :=
    Singmaster.norm_sum_eC_inv_pow_le Singmaster.vinogradovEstimate
  obtain ⟨c, hc, B, hB, h⟩ := h
  let K : ℝ := (4 : ℝ) ^ (59 / 40 : ℝ) + (4 : ℝ) ^ (19 / 40 : ℝ) + |log 2| + 2
  have hK : 1 ≤ K := by
    have h₁ : 0 ≤ (4 : ℝ) ^ (59 / 40 : ℝ) := by positivity
    have h₂ : 0 ≤ (4 : ℝ) ^ (19 / 40 : ℝ) := by positivity
    dsimp [K]
    linarith [abs_nonneg (log 2)]
  obtain ⟨C, hC⟩ := h (1 / 40) (by norm_num) (by norm_num) 126 (by norm_num) K hK
  let D := max 1 C
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let R := B * 126 + 124
  have htailL : ∀ᶠ X : ℝ in atTop, max 1 (2 * D) ≤ log X :=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have htailR :=
    (isLittleO_log_rpow_rpow_atTop R (show 0 < c / 5 by positivity)).bound
      (one_div_pos.mpr (show 0 < 2 * D by positivity))
  filter_upwards [eventually_ge_atTop (2 : ℝ), htailL, htailR] with X hX hL hR
  intro a b ha hb j hj hjb hfreq u hu
  let l := log X
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hL
  have hlD : 2 * D ≤ l := (le_max_right _ _).trans hL
  have hl : 0 < l := zero_lt_one.trans_le hl1
  have hXpos : 0 < X := by linarith
  have hjB : (j : ℝ) ≤ K * l ^ (1 / 2 : ℝ) := by
    have hc1 : 1 ≤ l ^ (1 / 2 : ℝ) := by
      simpa only [one_rpow] using
        (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hl1
          (by norm_num : (0 : ℝ) ≤ 1 / 2))
    have hmul : (4 * l) ^ (19 / 40 : ℝ) = (4 : ℝ) ^ (19 / 40 : ℝ) * l ^ (19 / 40 : ℝ) :=
      Real.mul_rpow (by norm_num) hl.le
    have hle1 := Real.rpow_le_rpow_of_exponent_le hl1
        (show (19 / 40 : ℝ) ≤ 1 / 2 by norm_num)
    have hle2 : (1 + (4 : ℝ) ^ (19 / 40 : ℝ)) ≤ K := by
      have haux : 0 ≤ (4 : ℝ) ^ (59 / 40 : ℝ) := by positivity
      dsimp [K]
      linarith [abs_nonneg (log 2)]
    calc
      _ ≤ 1 + (4 * l) ^ (19 / 40 : ℝ) := hjb
      _ ≤ l ^ (1 / 2 : ℝ) + (4 : ℝ) ^ (19 / 40 : ℝ) * l ^ (1 / 2 : ℝ) := by
        rw [hmul]
        exact add_le_add hc1 (mul_le_mul_of_nonneg_left hle1 (by positivity))
      _ = (1 + (4 : ℝ) ^ (19 / 40 : ℝ)) * l ^ (1 / 2 : ℝ) := by ring
      _ ≤ K * l ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right hle2 (by positivity)
  have hLpow : 1 ≤ l ^ (59 / 40 : ℝ) := by
    simpa only [one_rpow] using
      (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 1) hl1
        (by norm_num : (0 : ℝ) ≤ 59 / 40))
  have hdom : 2 * exp ((4 * l) ^ (59 / 40 : ℝ)) ≤ exp (K * l ^ (59 / 40 : ℝ)) := by
    have hh : log 2 + (4 * l) ^ (59 / 40 : ℝ) ≤ K * l ^ (59 / 40 : ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hl.le]
      have habs : |log 2| ≤ |log 2| * l ^ (59 / 40 : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hLpow (abs_nonneg (log 2))
      have hcoef : (|log 2| + (4 : ℝ) ^ (59 / 40 : ℝ)) ≤ K := by
        have haux : 0 ≤ (4 : ℝ) ^ (19 / 40 : ℝ) := by positivity
        dsimp [K]
        linarith
      calc
        _ ≤ |log 2| * l ^ (59 / 40 : ℝ) + (4 : ℝ) ^ (59 / 40 : ℝ) *
            l ^ (59 / 40 : ℝ) :=
            add_le_add ((le_abs_self _).trans habs) le_rfl
        _ = (|log 2| + (4 : ℝ) ^ (59 / 40 : ℝ)) * l ^ (59 / 40 : ℝ) := by ring
        _ ≤ K * l ^ (59 / 40 : ℝ) := mul_le_mul_of_nonneg_right hcoef (by positivity)
    simpa only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      using Real.exp_le_exp.mpr hh
  have heps : (3 / 2 - 1 / 40 : ℝ) = 59 / 40 := by norm_num
  have ha' : |a| ≤ exp (K * log X ^ (3 / 2 - 1 / 40 : ℝ)) := by
    rw [heps]
    exact ha.trans hdom
  have hb' : |b| ≤ exp (K * log X ^ (3 / 2 - 1 / 40 : ℝ)) := by
    rw [heps]
    refine hb.trans (le_trans ?_ hdom)
    nlinarith [Real.exp_pos ((4 * l) ^ (59 / 40 : ℝ))]
  have h100 : l ^ (100 : ℝ) = l ^ (100 : ℕ) := by
    exact Real.rpow_natCast l 100
  have hu' : u ≤ X + X / log X ^ (100 : ℝ) := by
    change u ≤ X + X / l ^ (100 : ℝ)
    rw [h100]
    exact hu.2
  have hu2 : u ≤ 2 * X := by
    have h100one : 1 ≤ l ^ (100 : ℕ) := one_le_pow₀ hl1
    have hxdiv : X / l ^ (100 : ℕ) ≤ X := div_le_self hXpos.le h100one
    linarith [hu.2]
  let F := |a| / X + |b| / X ^ j
  have hF0 : 0 ≤ F := by dsimp [F]; positivity
  have hGpos : 0 < 1 + F := by positivity
  have hXpow : 0 < X ^ (c / 5) := by positivity
  have hN : (1 + F) ^ (-c) ≤ (X ^ (c / 5))⁻¹ := by
    have haux : X ^ (1 / 5 : ℝ) ≤ 1 + F := by linarith only [hfreq]
    calc
      _ ≤ (X ^ (1 / 5 : ℝ)) ^ (-c) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hXpos _) haux (neg_nonpos.mpr hc.le)
      _ = (X ^ (c / 5))⁻¹ := by
        rw [← Real.rpow_mul hXpos.le, ← Real.rpow_neg hXpos.le]
        congr 1
        ring
  have hMass : D * l ^ R ≤ X ^ (c / 5) / 2 := by
    have hr' : l ^ R ≤ 1 / (2 * D) * X ^ (c / 5) := by
      have hr0 : 0 ≤ log X ^ R := Real.rpow_nonneg (show 0 ≤ log X from hl.le) _
      simpa only [Real.norm_eq_abs, abs_of_nonneg hr0, abs_of_nonneg hXpow.le] using hR
    calc
      _ ≤ D * (1 / (2 * D) * X ^ (c / 5)) := mul_le_mul_of_nonneg_left hr' hD.le
      _ = _ := by field_simp [hD.ne']
  have h126 : l ^ (126 : ℝ) = l ^ (124 : ℝ) * l ^ (2 : ℝ) := by
    rw [← Real.rpow_add hl]
    norm_num
  have h124pos : 0 < l ^ (124 : ℝ) := Real.rpow_pos_of_pos hl _
  have h2pos : 0 < l ^ (2 : ℝ) := Real.rpow_pos_of_pos hl _
  have hterm1 : D * (X * (1 + F) ^ (-c) * l ^ (B * 126)) * l ^ (124 : ℝ) ≤ X / 2 := by
    calc
      _ = X * (D * l ^ R) * (1 + F) ^ (-c) := by
        dsimp [R]
        rw [Real.rpow_add hl]
        ring
      _ ≤ X * (X ^ (c / 5) / 2) * (X ^ (c / 5))⁻¹ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMass hXpos.le) hN
          (Real.rpow_nonneg hGpos.le _) (by positivity)
      _ = X / 2 := by field_simp [hXpow.ne']
  have hterm2 : D * (X / l ^ (126 : ℝ)) * l ^ (124 : ℝ) ≤ X / 2 := by
    have hD2 : 2 * D ≤ l ^ (2 : ℝ) := by
      rw [show l ^ (2 : ℝ) = l ^ (2 : ℕ) from Real.rpow_natCast l 2]
      exact hlD.trans (by nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hl1)])
    calc
      _ = D * X / l ^ (2 : ℝ) := by
        rw [h126]
        field_simp [h124pos.ne', h2pos.ne']
      _ ≤ X / 2 := by
        apply (div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 2)).mpr
        have := mul_le_mul_of_nonneg_left hD2 hXpos.le
        linarith only [show D * X * 2 = X * (2 * D) by ring, this]
  have hf : C * (X * (1 + F) ^ (-c) * l ^ (B * 126) + X / l ^ (126 : ℝ)) ≤
      X / l ^ (124 : ℝ) := by
    have hp : 0 ≤ X * (1 + F) ^ (-c) * l ^ (B * 126) + X / l ^ (126 : ℝ) := by positivity
    calc
      _ ≤ D * (X * (1 + F) ^ (-c) * l ^ (B * 126) + X / l ^ (126 : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hp
      _ ≤ _ := by
        apply (le_div_iff₀ h124pos).mpr
        rw [mul_add, add_mul]
        linarith only [hterm1, hterm2]
  have hsum := hC X a b X u j hX hj hjB ha' hb' le_rfl hu.1 hu'
  have heq := ltsMixed_window hXpos.le hu2 (fun t : ℝ => Singmaster.eC (a / t + b / t ^ j))
  have hf' := hsum.trans hf
  rw [← heq] at hf'
  have h124 : l ^ (124 : ℝ) = l ^ (124 : ℕ) := Real.rpow_natCast l 124
  change _ ≤ X / l ^ (124 : ℕ)
  rw [← h124]
  simpa only [Singmaster.eC] using hf'

