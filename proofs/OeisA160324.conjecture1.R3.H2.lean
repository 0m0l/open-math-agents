import OMAReductions.R_OeisA160324_conjecture1_R3
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Signed square, pentagonal and hexagonal representations

This is a formalization of Theorem 1.7(i) of Zhi-Wei Sun,
On universal sums of polygonal numbers, https://arxiv.org/abs/0905.0635.
The three-square theorem at 2 modulo 4 is adapted from David Thomas McAll's
Lean proof of Nathanson's Lemma 1.8. Only the required part is reproduced.
The excerpt uses project imports and explicit equality of coefficients.
https://github.com/dumdave-tech/lean-three-squares/blob/4258a9b9eafa0b8b852fd9c9c8b7c999d3cf2a59/ThreeSquares/SumThreeSquares.lean
Copyright (c) 2026 David Thomas McAll. All rights reserved.
Released under the Apache License, Version 2.0, reproduced below.
Credit: @vubui
-/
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

   Copyright {yyyy} {name of copyright owner}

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

namespace Nat.SumThreeSquares

/-- The binary form `a x² + 2 b x y + c y²`. -/
structure BForm where
  /-- The coefficient of `x²`. -/
  a : ℤ
  /-- Half the coefficient of `x y`. -/
  b : ℤ
  /-- The coefficient of `y²`. -/
  c : ℤ

namespace BForm

lemma same_coefficients {f g : BForm} (h0 : f.a = g.a) (h1 : f.b = g.b) (h2 : f.c = g.c) : f=g := by
  cases f
  cases g
  simp_all


variable (f : BForm)

/-- Value of the form at `(x, y)`. -/
def eval (x y : ℤ) : ℤ := f.a * x ^ 2 + 2 * f.b * x * y + f.c * y ^ 2

/-- Determinant `a c - b²`. -/
def det : ℤ := f.a * f.c - f.b ^ 2

/-- Positive definiteness. -/
def PosDef : Prop := ∀ x y : ℤ, (x, y) ≠ (0, 0) → 0 < f.eval x y

/-- The form obtained by the substitution `(x, y) ↦ (p x + q y, r x + s y)`. -/
def subst (p q r s : ℤ) : BForm where
  a := f.eval p r
  b := f.a * p * q + f.b * (p * s + q * r) + f.c * r * s
  c := f.eval q s

@[simp] lemma eval_subst (p q r s x y : ℤ) :
    (f.subst p q r s).eval x y = f.eval (p * x + q * y) (r * x + s * y) := by
  simp only [subst, eval]; ring

lemma det_subst (p q r s : ℤ) : (f.subst p q r s).det = f.det * (p * s - q * r) ^ 2 := by
  simp only [subst, det, eval]; ring

lemma PosDef.subst {f : BForm} (hf : f.PosDef) {p q r s : ℤ} (h : p * s - q * r = 1) :
    (f.subst p q r s).PosDef := by
  intro x y hxy
  rw [eval_subst]
  apply hf
  intro h0
  simp only [Prod.mk.injEq] at h0
  apply hxy
  simp only [Prod.mk.injEq]
  constructor
  · linear_combination s * h0.1 - q * h0.2 - x * h
  · linear_combination p * h0.2 - r * h0.1 - y * h

lemma PosDef.a_pos {f : BForm} (hf : f.PosDef) : 0 < f.a := by
  simpa [eval] using hf 1 0 (by simp)

lemma PosDef.c_pos {f : BForm} (hf : f.PosDef) : 0 < f.c := by
  simpa [eval] using hf 0 1 (by simp)

lemma subst_subst (p q r s p' q' r' s' : ℤ) :
    (f.subst p q r s).subst p' q' r' s' =
      f.subst (p * p' + q * r') (p * q' + q * s') (r * p' + s * r') (r * q' + s * s') := by
  apply same_coefficients <;> simp only [subst, eval] <;> ring

lemma subst_one : f.subst 1 0 0 1 = f := by
  apply same_coefficients <;> simp [subst, eval]

lemma det_eq_of_subst {g : BForm} {p q r s : ℤ} (hg : f.subst p q r s = g)
    (h : p * s - q * r = 1) : g.det = f.det := by
  rw [← hg, det_subst, h]; ring

/-- Every positive definite binary form of determinant one is equivalent to `x² + y²`. -/
theorem exists_subst_eq_one_of_det_eq_one :
    ∀ (n : ℕ) (f : BForm), f.a.toNat = n → f.PosDef → f.det = 1 →
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧ f.subst p q r s = ⟨1, 0, 1⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn hf hdet
  have ha := hf.a_pos
  -- shift `b` into `[-a/2, a/2]`
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * |f.b + f.a * t| ≤ f.a := by
    refine ⟨-(f.b / f.a) - (if 2 * (f.b % f.a) ≤ f.a then 0 else 1), ?_⟩
    have h1 := Int.emod_add_mul_ediv f.b f.a
    have h2 := Int.emod_nonneg f.b ha.ne'
    have h3 := Int.emod_lt_of_pos f.b ha
    split_ifs with hc
    · have e : f.b + f.a * (-(f.b / f.a) - 0) = f.b % f.a := by linarith
      rw [e, abs_of_nonneg h2]; linarith
    · have e : f.b + f.a * (-(f.b / f.a) - 1) = f.b % f.a - f.a := by linarith
      rw [e, abs_of_neg (by linarith)]; linarith
  set g := f.subst 1 t 0 1 with hg
  have hgpos : g.PosDef := hf.subst (by ring)
  have hgdet : g.det = 1 := by rw [det_eq_of_subst f hg.symm (by ring), hdet]
  have hga : g.a = f.a := by simp [hg, subst, eval]
  have hgb : g.b = f.b + f.a * t := by simp [hg, subst]; ring
  by_cases hac : g.a ≤ g.c
  · -- reduced: then `g = x² + y²`
    have hb2 : 4 * g.b ^ 2 ≤ g.a ^ 2 := by
      have : (2 * |g.b|) ^ 2 ≤ g.a ^ 2 := by
        apply pow_le_pow_left₀ (by positivity); rw [hgb, hga]; exact ht
      nlinarith [sq_abs g.b]
    have hd : g.a * g.c - g.b ^ 2 = 1 := hgdet
    have hga1 : g.a = 1 := by nlinarith [hgpos.a_pos]
    have hgb0 : g.b = 0 := by nlinarith [sq_nonneg g.b]
    have hgc1 : g.c = 1 := by rw [hga1, hgb0] at hd; linarith
    refine ⟨1, t, 0, 1, by ring, ?_⟩
    rw [← hg]; apply same_coefficients <;> simp [hga1, hgb0, hgc1]
  · -- swap the variables: the new leading coefficient is smaller
    push Not at hac
    set g' := g.subst 0 (-1) 1 0 with hg'
    have hg'pos : g'.PosDef := hgpos.subst (by ring)
    have hg'det : g'.det = 1 := by rw [det_eq_of_subst g hg'.symm (by ring), hgdet]
    have hg'a : g'.a = g.c := by simp [hg', subst, eval]
    have hlt : g'.a.toNat < n := by
      rw [← hn, hg'a]; have := hgpos.c_pos; omega
    obtain ⟨p, q, r, s, hdet', heq⟩ := ih _ hlt g' rfl hg'pos hg'det
    refine ⟨1 * (0 * p + -1 * r) + t * (1 * p + 0 * r),
      1 * (0 * q + -1 * s) + t * (1 * q + 0 * s),
      0 * (0 * p + -1 * r) + 1 * (1 * p + 0 * r),
      0 * (0 * q + -1 * s) + 1 * (1 * q + 0 * s), ?_, ?_⟩
    · linear_combination hdet'
    · rw [← heq, hg', hg, subst_subst, subst_subst]

/-- A positive definite binary form of determinant one takes only sums of two squares. -/
theorem eval_eq_sq_add_sq {f : BForm} (hf : f.PosDef) (hdet : f.det = 1) (x y : ℤ) :
    ∃ u v : ℤ, f.eval x y = u ^ 2 + v ^ 2 := by
  obtain ⟨p, q, r, s, h, hfs⟩ := exists_subst_eq_one_of_det_eq_one _ f rfl hf hdet
  refine ⟨s * x - q * y, -r * x + p * y, ?_⟩
  have := congrArg (fun g : BForm => g.eval (s * x - q * y) (-r * x + p * y)) hfs
  simp only [eval_subst] at this
  have e1 : p * (s * x - q * y) + q * (-r * x + p * y) = x := by linear_combination x * h
  have e2 : r * (s * x - q * y) + s * (-r * x + p * y) = y := by linear_combination y * h
  rw [e1, e2] at this
  rw [this]; simp [eval]

/-- Every positive definite binary form is equivalent to a reduced one, with `|2b| ≤ a ≤ c`. -/
theorem exists_reduced :
    ∀ (n : ℕ) (f : BForm), f.a.toNat = n → f.PosDef →
      ∃ p q r s : ℤ, p * s - q * r = 1 ∧ 2 * |(f.subst p q r s).b| ≤ (f.subst p q r s).a ∧
        (f.subst p q r s).a ≤ (f.subst p q r s).c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hn hf
  have ha := hf.a_pos
  obtain ⟨t, ht⟩ : ∃ t : ℤ, 2 * |f.b + f.a * t| ≤ f.a := by
    refine ⟨-(f.b / f.a) - (if 2 * (f.b % f.a) ≤ f.a then 0 else 1), ?_⟩
    have h1 := Int.emod_add_mul_ediv f.b f.a
    have h2 := Int.emod_nonneg f.b ha.ne'
    have h3 := Int.emod_lt_of_pos f.b ha
    split_ifs with hc
    · have e : f.b + f.a * (-(f.b / f.a) - 0) = f.b % f.a := by linarith
      rw [e, abs_of_nonneg h2]; linarith
    · have e : f.b + f.a * (-(f.b / f.a) - 1) = f.b % f.a - f.a := by linarith
      rw [e, abs_of_neg (by linarith)]; linarith
  set g := f.subst 1 t 0 1 with hg
  have hgpos : g.PosDef := hf.subst (by ring)
  have hga : g.a = f.a := by simp [hg, subst, eval]
  have hgb : g.b = f.b + f.a * t := by simp [hg, subst]; ring
  by_cases hac : g.a ≤ g.c
  · exact ⟨1, t, 0, 1, by ring, by rw [← hg, hgb, hga]; exact ht, by rw [← hg]; exact hac⟩
  · push Not at hac
    set g' := g.subst 0 (-1) 1 0 with hg'
    have hg'pos : g'.PosDef := hgpos.subst (by ring)
    have hg'a : g'.a = g.c := by simp [hg', subst, eval]
    have hlt : g'.a.toNat < n := by
      rw [← hn, hg'a]; have := hgpos.c_pos; omega
    obtain ⟨p, q, r, s, hdet', h1, h2⟩ := ih _ hlt g' rfl hg'pos
    have e : g'.subst p q r s = f.subst (1 * (0 * p + -1 * r) + t * (1 * p + 0 * r))
        (1 * (0 * q + -1 * s) + t * (1 * q + 0 * s)) (0 * (0 * p + -1 * r) + 1 * (1 * p + 0 * r))
        (0 * (0 * q + -1 * s) + 1 * (1 * q + 0 * s)) := by
      rw [hg', hg, subst_subst, subst_subst]
    rw [e] at h1 h2
    exact ⟨_, _, _, _, by linear_combination hdet', h1, h2⟩

/-- A positive definite binary form `f` takes a value `v > 0` with `3 v² ≤ 4 det f`. -/
theorem exists_small_value {f : BForm} (hf : f.PosDef) :
    ∃ x y : ℤ, (x, y) ≠ (0, 0) ∧ 3 * f.eval x y ^ 2 ≤ 4 * f.det := by
  obtain ⟨p, q, r, s, h, hb, hac⟩ := exists_reduced _ f rfl hf
  set g := f.subst p q r s with hg
  refine ⟨p, r, ?_, ?_⟩
  · intro h0; simp only [Prod.mk.injEq] at h0; rw [h0.1, h0.2] at h; simp at h
  · have hga : g.a = f.eval p r := by simp [hg, subst]
    have hgd : g.det = f.det := det_eq_of_subst f hg.symm h
    rw [← hga, ← hgd]
    have : (2 * |g.b|) ^ 2 ≤ g.a ^ 2 := pow_le_pow_left₀ (by positivity) hb 2
    have hpos : 0 < g.a := (hf.subst h).a_pos
    simp only [det]
    nlinarith [sq_abs g.b]

end BForm

end Nat.SumThreeSquares

namespace Nat.SumThreeSquares

/-- An integer `3 × 3` matrix, entry `mij` in row `i`, column `j`. -/
structure Mat3 where
  /-- The entry in row 1, column 1. -/
  m11 : ℤ
  /-- The entry in row 1, column 2. -/
  m12 : ℤ
  /-- The entry in row 1, column 3. -/
  m13 : ℤ
  /-- The entry in row 2, column 1. -/
  m21 : ℤ
  /-- The entry in row 2, column 2. -/
  m22 : ℤ
  /-- The entry in row 2, column 3. -/
  m23 : ℤ
  /-- The entry in row 3, column 1. -/
  m31 : ℤ
  /-- The entry in row 3, column 2. -/
  m32 : ℤ
  /-- The entry in row 3, column 3. -/
  m33 : ℤ

namespace Mat3

variable (M : Mat3)

/-- Determinant. -/
def det : ℤ :=
  M.m11 * (M.m22 * M.m33 - M.m23 * M.m32) - M.m12 * (M.m21 * M.m33 - M.m23 * M.m31) +
    M.m13 * (M.m21 * M.m32 - M.m22 * M.m31)

/-- Product. -/
def mul (N : Mat3) : Mat3 where
  m11 := M.m11 * N.m11 + M.m12 * N.m21 + M.m13 * N.m31
  m12 := M.m11 * N.m12 + M.m12 * N.m22 + M.m13 * N.m32
  m13 := M.m11 * N.m13 + M.m12 * N.m23 + M.m13 * N.m33
  m21 := M.m21 * N.m11 + M.m22 * N.m21 + M.m23 * N.m31
  m22 := M.m21 * N.m12 + M.m22 * N.m22 + M.m23 * N.m32
  m23 := M.m21 * N.m13 + M.m22 * N.m23 + M.m23 * N.m33
  m31 := M.m31 * N.m11 + M.m32 * N.m21 + M.m33 * N.m31
  m32 := M.m31 * N.m12 + M.m32 * N.m22 + M.m33 * N.m32
  m33 := M.m31 * N.m13 + M.m32 * N.m23 + M.m33 * N.m33

lemma det_mul (N : Mat3) : (M.mul N).det = M.det * N.det := by
  simp only [det, mul]; ring

/-- First component of `M` applied to the vector `(x, y, z)`. -/
def ap1 (x y z : ℤ) : ℤ := M.m11 * x + M.m12 * y + M.m13 * z
/-- Second component of `M` applied to the vector `(x, y, z)`. -/
def ap2 (x y z : ℤ) : ℤ := M.m21 * x + M.m22 * y + M.m23 * z
/-- Third component of `M` applied to the vector `(x, y, z)`. -/
def ap3 (x y z : ℤ) : ℤ := M.m31 * x + M.m32 * y + M.m33 * z

/-- A matrix of determinant one is injective on vectors. -/
lemma eq_zero_of_ap_eq_zero {M : Mat3} (hM : M.det = 1) {x y z : ℤ}
    (h1 : M.ap1 x y z = 0) (h2 : M.ap2 x y z = 0) (h3 : M.ap3 x y z = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  simp only [ap1, ap2, ap3, det] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (M.m22 * M.m33 - M.m23 * M.m32) * h1 - (M.m12 * M.m33 - M.m13 * M.m32) * h2 +
      (M.m12 * M.m23 - M.m13 * M.m22) * h3 - x * hM
  · linear_combination -(M.m21 * M.m33 - M.m23 * M.m31) * h1 +
      (M.m11 * M.m33 - M.m13 * M.m31) * h2 -
      (M.m11 * M.m23 - M.m13 * M.m21) * h3 - y * hM
  · linear_combination (M.m21 * M.m32 - M.m22 * M.m31) * h1 - (M.m11 * M.m32 - M.m12 * M.m31) * h2 +
      (M.m11 * M.m22 - M.m12 * M.m21) * h3 - z * hM

end Mat3

/-- The ternary form `a11 x² + a22 y² + a33 z² + 2 a12 x y + 2 a13 x z + 2 a23 y z`. -/
structure TForm where
  /-- The coefficient of `x²`. -/
  a11 : ℤ
  /-- The coefficient of `y²`. -/
  a22 : ℤ
  /-- The coefficient of `z²`. -/
  a33 : ℤ
  /-- Half the coefficient of `x y`. -/
  a12 : ℤ
  /-- Half the coefficient of `x z`. -/
  a13 : ℤ
  /-- Half the coefficient of `y z`. -/
  a23 : ℤ

namespace TForm

lemma same_coefficients {f g : TForm} (h0 : f.a11 = g.a11) (h1 : f.a22 = g.a22) (h2 : f.a33 = g.a33) (h3 : f.a12 = g.a12) (h4 : f.a13 = g.a13) (h5 : f.a23 = g.a23) : f=g := by
  cases f
  cases g
  simp_all


variable (f : TForm)

/-- The associated symmetric bilinear form. -/
def bil (x y z x' y' z' : ℤ) : ℤ :=
  f.a11 * x * x' + f.a22 * y * y' + f.a33 * z * z' + f.a12 * (x * y' + y * x') +
    f.a13 * (x * z' + z * x') + f.a23 * (y * z' + z * y')

/-- Value of the form at `(x, y, z)`. -/
def eval (x y z : ℤ) : ℤ := f.bil x y z x y z

/-- Determinant of the coefficient matrix. -/
def det : ℤ :=
  f.a11 * (f.a22 * f.a33 - f.a23 ^ 2) - f.a12 * (f.a12 * f.a33 - f.a23 * f.a13) +
    f.a13 * (f.a12 * f.a23 - f.a22 * f.a13)

/-- Positive definiteness. -/
def PosDef : Prop := ∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → 0 < f.eval x y z

/-- The form `v ↦ f (M v)`. -/
def subst (M : Mat3) : TForm where
  a11 := f.bil M.m11 M.m21 M.m31 M.m11 M.m21 M.m31
  a22 := f.bil M.m12 M.m22 M.m32 M.m12 M.m22 M.m32
  a33 := f.bil M.m13 M.m23 M.m33 M.m13 M.m23 M.m33
  a12 := f.bil M.m11 M.m21 M.m31 M.m12 M.m22 M.m32
  a13 := f.bil M.m11 M.m21 M.m31 M.m13 M.m23 M.m33
  a23 := f.bil M.m12 M.m22 M.m32 M.m13 M.m23 M.m33

@[simp] lemma eval_subst (M : Mat3) (x y z : ℤ) :
    (f.subst M).eval x y z = f.eval (M.ap1 x y z) (M.ap2 x y z) (M.ap3 x y z) := by
  simp only [subst, eval, bil, Mat3.ap1, Mat3.ap2, Mat3.ap3]; ring

lemma det_subst (M : Mat3) : (f.subst M).det = f.det * M.det ^ 2 := by
  simp only [subst, det, bil, Mat3.det]; ring

lemma subst_subst (M N : Mat3) : (f.subst M).subst N = f.subst (M.mul N) := by
  apply same_coefficients <;> simp only [subst, bil, Mat3.mul] <;> ring

lemma PosDef.subst {f : TForm} (hf : f.PosDef) {M : Mat3} (hM : M.det = 1) :
    (f.subst M).PosDef := by
  intro x y z hxyz
  rw [eval_subst]
  apply hf
  intro h
  exact hxyz (Mat3.eq_zero_of_ap_eq_zero hM h.1 h.2.1 h.2.2)

lemma PosDef.a11_pos {f : TForm} (hf : f.PosDef) : 0 < f.a11 := by
  simpa [eval, bil] using hf 1 0 0 (by simp)

end TForm

/-- Every primitive vector is the first column of a matrix of determinant one. -/
lemma exists_mat3_of_gcd_eq_one {x y z : ℤ} (h : Int.gcd (Int.gcd x y) z = 1) :
    ∃ M : Mat3, M.m11 = x ∧ M.m21 = y ∧ M.m31 = z ∧ M.det = 1 := by
  by_cases ha : Int.gcd x y = 0
  · have hx : x = 0 := Int.gcd_eq_zero_iff.mp ha |>.1
    have hy : y = 0 := Int.gcd_eq_zero_iff.mp ha |>.2
    rw [ha] at h
    have hz : z ^ 2 = 1 := by
      have : z.natAbs = 1 := by simpa using h
      rcases Int.natAbs_eq z with h' | h' <;> rw [h'] <;> simp [this]
    exact ⟨⟨0, 0, -1, 0, z, 0, z, 0, 0⟩, hx.symm, hy.symm, rfl, by simp [Mat3.det]; linarith⟩
  · set a : ℤ := (Int.gcd x y : ℤ) with hadef
    obtain ⟨p, hp⟩ : (a : ℤ) ∣ x := Int.gcd_dvd_left x y
    obtain ⟨q, hq⟩ : (a : ℤ) ∣ y := Int.gcd_dvd_right x y
    have hpq : Int.gcd p q = 1 := by
      have ha0 : (0 : ℤ) < a := by rw [hadef]; exact_mod_cast Nat.pos_of_ne_zero ha
      have : Int.gcd x y = Int.gcd x y * Int.gcd p q := by
        conv_lhs => rw [hp, hq]
        rw [Int.gcd_mul_left]; simp [hadef]
      have hg : 0 < Int.gcd x y := Nat.pos_of_ne_zero ha
      nlinarith [Nat.pos_of_ne_zero ha]
    -- Bézout for `p, q` and for `a, z`
    have b1 := Int.gcd_eq_gcd_ab p q
    have b2 := Int.gcd_eq_gcd_ab a z
    have haz : Int.gcd a z = 1 := h
    rw [hpq] at b1; rw [haz] at b2
    set s := p.gcdA q; set r := -(p.gcdB q)
    set l := a.gcdA z; set k := -(a.gcdB z)
    refine ⟨⟨a * p, k * p, -r, a * q, k * q, -s, z, l, 0⟩, hp.symm, hq.symm, rfl, ?_⟩
    simp only [Mat3.det]
    push_cast at b1 b2
    linear_combination (-(a * l - z * k)) * b1 - b2

namespace Mat3

/-- The adjugate matrix. -/
def adj (M : Mat3) : Mat3 where
  m11 := M.m22 * M.m33 - M.m23 * M.m32
  m12 := -(M.m12 * M.m33 - M.m13 * M.m32)
  m13 := M.m12 * M.m23 - M.m13 * M.m22
  m21 := -(M.m21 * M.m33 - M.m23 * M.m31)
  m22 := M.m11 * M.m33 - M.m13 * M.m31
  m23 := -(M.m11 * M.m23 - M.m13 * M.m21)
  m31 := M.m21 * M.m32 - M.m22 * M.m31
  m32 := -(M.m11 * M.m32 - M.m12 * M.m31)
  m33 := M.m11 * M.m22 - M.m12 * M.m21

lemma ap_adj {M : Mat3} (hM : M.det = 1) (x y z : ℤ) :
    M.ap1 (M.adj.ap1 x y z) (M.adj.ap2 x y z) (M.adj.ap3 x y z) = x ∧
      M.ap2 (M.adj.ap1 x y z) (M.adj.ap2 x y z) (M.adj.ap3 x y z) = y ∧
      M.ap3 (M.adj.ap1 x y z) (M.adj.ap2 x y z) (M.adj.ap3 x y z) = z := by
  simp only [adj, ap1, ap2, ap3, det] at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination x * hM
  · linear_combination y * hM
  · linear_combination z * hM

end Mat3

namespace TForm

variable (f : TForm)

/-- Scaling a vector scales the value by the square. -/
lemma eval_smul (g x y z : ℤ) : f.eval (g * x) (g * y) (g * z) = g ^ 2 * f.eval x y z := by
  simp only [eval, bil]; ring

/-- A positive definite form attains a least value on nonzero vectors, at a primitive vector. -/
lemma exists_min {f : TForm} (hf : f.PosDef) :
    ∃ x y z : ℤ, Int.gcd (Int.gcd x y) z = 1 ∧
      ∀ x' y' z' : ℤ, ¬ (x' = 0 ∧ y' = 0 ∧ z' = 0) → f.eval x y z ≤ f.eval x' y' z' := by
  classical
  have hex : ∃ k : ℕ, ∃ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) ∧ f.eval x y z = k :=
    ⟨(f.eval 1 0 0).toNat, 1, 0, 0, by simp, by
      have := hf 1 0 0 (by simp); omega⟩
  obtain ⟨x, y, z, hne, hk⟩ := Nat.find_spec hex
  have hmin : ∀ x' y' z' : ℤ, ¬ (x' = 0 ∧ y' = 0 ∧ z' = 0) → f.eval x y z ≤ f.eval x' y' z' := by
    intro x' y' z' hne'
    have hpos := hf x' y' z' hne'
    have := Nat.find_min' hex ⟨x', y', z', hne', (Int.toNat_of_nonneg hpos.le).symm⟩
    rw [hk]; omega
  refine ⟨x, y, z, ?_, hmin⟩
  -- primitivity: dividing by the gcd would give a smaller value
  set g := Int.gcd (Int.gcd x y) z with hg
  by_contra hg1
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hg, Int.gcd_eq_zero_iff] at h0
    have h1 : Int.gcd x y = 0 := by exact_mod_cast h0.1
    rw [Int.gcd_eq_zero_iff] at h1
    exact hne ⟨h1.1, h1.2, h0.2⟩
  have hg2 : 2 ≤ g := by omega
  obtain ⟨x1, hx1⟩ : (g : ℤ) ∣ x := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left x y)
  obtain ⟨y1, hy1⟩ : (g : ℤ) ∣ y := (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right x y)
  obtain ⟨z1, hz1⟩ : (g : ℤ) ∣ z := Int.gcd_dvd_right _ _
  have hne1 : ¬ (x1 = 0 ∧ y1 = 0 ∧ z1 = 0) := by
    rintro ⟨h1, h2, h3⟩; exact hne ⟨by simp [hx1, h1], by simp [hy1, h2], by simp [hz1, h3]⟩
  have hle := hmin x1 y1 z1 hne1
  have heq : f.eval x y z = (g : ℤ) ^ 2 * f.eval x1 y1 z1 := by
    rw [hx1, hy1, hz1, eval_smul]
  have hpos := hf x1 y1 z1 hne1
  have hg2' : (4 : ℤ) ≤ (g : ℤ) ^ 2 := by nlinarith [(by exact_mod_cast hg2 : (2 : ℤ) ≤ g)]
  nlinarith

/-- Completing the square in the first variable. -/
def rest : BForm where
  a := f.a11 * f.a22 - f.a12 ^ 2
  b := f.a11 * f.a23 - f.a12 * f.a13
  c := f.a11 * f.a33 - f.a13 ^ 2

lemma mul_eval_eq (x y z : ℤ) :
    f.a11 * f.eval x y z = (f.a11 * x + f.a12 * y + f.a13 * z) ^ 2 + f.rest.eval y z := by
  simp only [eval, bil, rest, BForm.eval]; ring

lemma rest_det : f.rest.det = f.a11 * f.det := by
  simp only [rest, BForm.det, det]; ring

lemma PosDef.rest {f : TForm} (hf : f.PosDef) : f.rest.PosDef := by
  intro y z hyz
  have ha := hf.a11_pos
  have hne : ¬ (-(f.a12 * y + f.a13 * z) = 0 ∧ f.a11 * y = 0 ∧ f.a11 * z = 0) := by
    rintro ⟨-, h2, h3⟩
    have hy : y = 0 := (Int.mul_eq_zero.mp h2).resolve_left ha.ne'
    have hz : z = 0 := (Int.mul_eq_zero.mp h3).resolve_left ha.ne'
    exact hyz (by rw [hy, hz])
  have hpos := hf _ _ _ hne
  have key := f.mul_eval_eq (-(f.a12 * y + f.a13 * z)) (f.a11 * y) (f.a11 * z)
  have e : f.rest.eval (f.a11 * y) (f.a11 * z) = f.a11 ^ 2 * f.rest.eval y z := by
    simp only [BForm.eval]; ring
  rw [e] at key
  have : 0 < f.a11 * f.eval (-(f.a12 * y + f.a13 * z)) (f.a11 * y) (f.a11 * z) := mul_pos ha hpos
  nlinarith

/-- **Theorem 1.3 of Nathanson.** A positive definite ternary form of determinant one takes only
sums of three squares. -/
theorem eval_eq_sum_three_sq {f : TForm} (hf : f.PosDef) (hdet : f.det = 1) (x y z : ℤ) :
    ∃ u v w : ℤ, f.eval x y z = u ^ 2 + v ^ 2 + w ^ 2 := by
  obtain ⟨x0, y0, z0, hprim, hmin⟩ := exists_min hf
  obtain ⟨M, h1, h2, h3, hM⟩ := exists_mat3_of_gcd_eq_one hprim
  set g := f.subst M with hg
  have hgpos : g.PosDef := hf.subst hM
  have hgdet : g.det = 1 := by rw [hg, det_subst, hdet, hM]; ring
  have hga : g.a11 = f.eval x0 y0 z0 := by
    have := f.eval_subst M 1 0 0
    simp only [Mat3.ap1, Mat3.ap2, Mat3.ap3, mul_one, mul_zero, add_zero, h1, h2, h3] at this
    rw [← this]; simp [hg, eval, subst, bil]
  -- `g` has the same minimum, attained at `(1, 0, 0)`
  have hgmin : ∀ x y z : ℤ, ¬ (x = 0 ∧ y = 0 ∧ z = 0) → g.a11 ≤ g.eval x y z := by
    intro x y z hne
    rw [hga, hg, eval_subst]
    apply hmin
    intro h0
    exact hne (Mat3.eq_zero_of_ap_eq_zero hM h0.1 h0.2.1 h0.2.2)
  set m := g.a11 with hm
  have hm0 : 0 < m := hgpos.a11_pos
  -- the binary form left after completing the square has determinant `m`
  have hGdet : g.rest.det = m := by rw [rest_det, hgdet]; ring
  obtain ⟨y1, z1, hyz1, hsmall⟩ := BForm.exists_small_value hgpos.rest
  rw [hGdet] at hsmall
  obtain ⟨x1, hx1⟩ : ∃ t : ℤ, 2 * |m * t + (g.a12 * y1 + g.a13 * z1)| ≤ m := by
    set c := g.a12 * y1 + g.a13 * z1
    refine ⟨-(c / m) - (if 2 * (c % m) ≤ m then 0 else 1), ?_⟩
    have e1 := Int.emod_add_mul_ediv c m
    have e2 := Int.emod_nonneg c hm0.ne'
    have e3 := Int.emod_lt_of_pos c hm0
    split_ifs with hc
    · have e : m * (-(c / m) - 0) + c = c % m := by linarith
      rw [e, abs_of_nonneg e2]; linarith
    · have e : m * (-(c / m) - 1) + c = c % m - m := by linarith
      rw [e, abs_of_neg (by linarith)]; linarith
  have hne1 : ¬ (x1 = 0 ∧ y1 = 0 ∧ z1 = 0) := by
    rintro ⟨-, h2, h3⟩; exact hyz1 (by rw [h2, h3])
  have hge := hgmin x1 y1 z1 hne1
  have key := g.mul_eval_eq x1 y1 z1
  set S := g.a11 * x1 + g.a12 * y1 + g.a13 * z1 with hS
  have hS2 : 4 * S ^ 2 ≤ m ^ 2 := by
    have : (2 * |S|) ^ 2 ≤ m ^ 2 := by
      apply pow_le_pow_left₀ (by positivity)
      rw [show S = m * x1 + (g.a12 * y1 + g.a13 * z1) by rw [hS]; ring]; exact hx1
    nlinarith [sq_abs S]
  set G1 := g.rest.eval y1 z1
  have hG1 : 3 * m ^ 2 ≤ 4 * G1 := by nlinarith
  have hm1 : m = 1 := by
    have hG1pos : 0 ≤ G1 := by nlinarith
    have : 9 * m ^ 4 ≤ 16 * G1 ^ 2 := by nlinarith
    have : 27 * m ^ 3 ≤ 64 := by nlinarith
    nlinarith
  -- now `g x y z = (x + a12 y + a13 z)² + G y z` with `G` of determinant one
  have hGdet1 : g.rest.det = 1 := by rw [hGdet, hm1]
  have hadj := Mat3.ap_adj hM x y z
  set N := M.adj
  obtain ⟨u, v, huv⟩ :=
    BForm.eval_eq_sq_add_sq hgpos.rest hGdet1 (N.ap2 x y z) (N.ap3 x y z)
  refine ⟨g.a11 * N.ap1 x y z + g.a12 * N.ap2 x y z + g.a13 * N.ap3 x y z, u, v, ?_⟩
  have hk := g.mul_eval_eq (N.ap1 x y z) (N.ap2 x y z) (N.ap3 x y z)
  rw [← hm, hm1, one_mul, huv] at hk
  have hfx : f.eval x y z = g.eval (N.ap1 x y z) (N.ap2 x y z) (N.ap3 x y z) := by
    rw [hg, eval_subst, hadj.1, hadj.2.1, hadj.2.2]
  rw [hfx, hk, ← hm, hm1]; ring

/-- Sylvester's criterion for binary forms. -/
lemma _root_.Nat.SumThreeSquares.BForm.posDef_of {f : BForm} (ha : 0 < f.a) (hd : 0 < f.det) :
    f.PosDef := by
  intro x y hxy
  have key : f.a * f.eval x y = (f.a * x + f.b * y) ^ 2 + f.det * y ^ 2 := by
    simp only [BForm.eval, BForm.det]; ring
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by rintro rfl; exact hxy (by rw [hy])
    have : 0 < f.a * f.eval x y := by
      rw [key, hy]
      have : (f.a * x + f.b * 0) ^ 2 + f.det * 0 ^ 2 = (f.a * x) ^ 2 := by ring
      rw [this]; positivity
    exact pos_of_mul_pos_right this ha.le
  · have : 0 < f.a * f.eval x y := by
      rw [key]; have := pow_pos (abs_pos.mpr hy) 2; rw [sq_abs] at this; positivity
    exact pos_of_mul_pos_right this ha.le

/-- Sylvester's criterion for ternary forms. -/
lemma posDef_of_minors {f : TForm} (h1 : 0 < f.a11) (h2 : 0 < f.a11 * f.a22 - f.a12 ^ 2)
    (h3 : 0 < f.det) : f.PosDef := by
  have hr : f.rest.PosDef := BForm.posDef_of h2 (by rw [rest_det]; positivity)
  intro x y z hxyz
  have key := f.mul_eval_eq x y z
  by_cases hyz : (y, z) = (0, 0)
  · simp only [Prod.mk.injEq] at hyz
    have hx : x ≠ 0 := fun hx => hxyz ⟨hx, hyz.1, hyz.2⟩
    have : 0 < f.a11 * f.eval x y z := by
      rw [key, hyz.1, hyz.2]
      have : (f.a11 * x + f.a12 * 0 + f.a13 * 0) ^ 2 + f.rest.eval 0 0 = (f.a11 * x) ^ 2 := by
        simp only [BForm.eval]; ring
      rw [this]; positivity
    exact pos_of_mul_pos_right this h1.le
  · have := hr y z hyz
    have : 0 < f.a11 * f.eval x y z := by rw [key]; positivity
    exact pos_of_mul_pos_right this h1.le

/-- **Lemma 1.7 of Nathanson.** If `-d` is a square modulo `d n - 1`, in the form
`x² + d = y (d n - 1)`, then `n` is a sum of three squares. -/
theorem sum_three_sq_of_sq_add_eq {n d x y : ℤ} (hn : 2 ≤ n) (hd : 0 < d)
    (h : x ^ 2 + d = y * (d * n - 1)) : ∃ u v w : ℤ, n = u ^ 2 + v ^ 2 + w ^ 2 := by
  have ha : 0 < d * n - 1 := by nlinarith
  have hy : 0 < y := by
    by_contra hy; push Not at hy
    have : y * (d * n - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hy ha.le
    nlinarith [sq_nonneg x]
  let f : TForm := ⟨y, d * n - 1, n, x, 1, 0⟩
  have hdet : f.det = 1 := by simp only [f, det]; linear_combination (-n) * h
  have hf : f.PosDef := posDef_of_minors (show 0 < y from hy)
    (by simp only [f]; nlinarith) (by rw [hdet]; norm_num)
  obtain ⟨u, v, w, huvw⟩ := eval_eq_sum_three_sq hf hdet 0 0 1
  exact ⟨u, v, w, by rw [← huvw]; simp [f, eval, bil]⟩

end TForm

end Nat.SumThreeSquares

namespace Nat.SumThreeSquares

/-- If `-d` is a square modulo the prime `p`, then `x² + d = y p` for some integers `x, y`. -/
lemma exists_sq_add_eq_mul {p : ℕ} [hp : Fact p.Prime] {d : ℤ} (hd : (d : ZMod p) ≠ 0)
    (h : jacobiSym (-d) p = 1) : ∃ x y : ℤ, x ^ 2 + d = y * p := by
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  have hd' : ((-d : ℤ) : ZMod p) ≠ 0 := by push_cast; exact neg_ne_zero.mpr hd
  obtain ⟨r, hr⟩ := (legendreSym.eq_one_iff p hd').mp h
  have hdvd : (p : ℤ) ∣ (r.val : ℤ) ^ 2 + d := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val, sq, ← hr]; push_cast; ring
  obtain ⟨y, hy⟩ := hdvd
  exact ⟨r.val, y, by rw [hy]; ring⟩

/-- **Lemma 1.8 of Nathanson.** Every `n ≡ 2 (mod 4)` is a sum of three squares. -/
theorem sum_three_sq_of_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    ∃ u v w : ℤ, (n : ℤ) = u ^ 2 + v ^ 2 + w ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  have hcop : (n - 1).Coprime (4 * n) := by
    have hodd : Odd (n - 1) := by rw [Nat.odd_iff]; omega
    have h4 : (n - 1).Coprime 4 := by
      simpa using Nat.Coprime.pow_right 2 (Nat.coprime_two_right.mpr hodd)
    have hn' : (n - 1).Coprime n := by
      have := (Nat.coprime_self_add_right (m := n - 1) (n := 1)).mpr (Nat.coprime_one_right _)
      rwa [show n - 1 + 1 = n by omega] at this
    exact Nat.Coprime.mul_right h4 hn'
  obtain ⟨p, hpn, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq n (by omega : 4 * n ≠ 0) hcop
  have := Fact.mk hp
  obtain ⟨j, hj⟩ : 4 * n ∣ p - (n - 1) := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  set d := 4 * j + 1 with hd
  have hpd : p + 1 = n * d := by
    have : p = (n - 1) + 4 * n * j := by omega
    rw [this, hd]; zify [(by omega : 1 ≤ n)]; ring
  have hp4 : p % 4 = 1 := by
    have : p = (n - 1) + 4 * (n * j) := by rw [← mul_assoc]; omega
    generalize n * j = t at this
    omega
  have hd4 : d % 4 = 1 := by omega
  have hdodd : Odd d := Nat.odd_iff.mpr (by omega)
  have hpodd : Odd p := Nat.odd_iff.mpr (by omega)
  -- `-d` is a square modulo `p`
  have hJ : jacobiSym (-(d : ℤ)) p = 1 := by
    rw [show (-(d : ℤ)) = -1 * d by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hpodd,
      ZMod.χ₄_nat_one_mod_four hp4, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hp4 hdodd]
    have : jacobiSym (p : ℤ) d = jacobiSym (-1) d := by
      apply jacobiSym.mod_left'
      have : (p : ℤ) = -1 + d * n := by
        have := congrArg (fun t : ℕ => (t : ℤ)) hpd; push_cast at this; linarith
      rw [this, Int.add_mul_emod_self_left]
    rw [this, jacobiSym.at_neg_one hdodd, ZMod.χ₄_nat_one_mod_four hd4]
  have hd0 : ((d : ℤ) : ZMod p) ≠ 0 := by
    intro h0
    have : ((p + 1 : ℕ) : ZMod p) = 0 := by
      rw [hpd]; push_cast; push_cast at h0; rw [h0, mul_zero]
    push_cast at this
    simp at this
  obtain ⟨x, y, hxy⟩ := exists_sq_add_eq_mul hd0 hJ
  apply TForm.sum_three_sq_of_sq_add_eq (n := n) (d := d) (x := x) (y := y) (by exact_mod_cast hn2)
    (by positivity)
  rw [hxy]
  congr 1
  have := congrArg (fun t : ℕ => (t : ℤ)) hpd; push_cast at this; linarith


end Nat.SumThreeSquares


namespace SunSignedPolygonal

private theorem sq4 (x : ℤ) : x^2 % 4 = x%2 := by
  have h : x = 2*(x/2)+x%2 := by omega
  have he : x^2 = 4*((x/2)^2+(x/2)*(x%2))+(x%2)^2 := by
    conv_lhs => rw [h]
    ring
  have e : x%2=0 ∨ x%2=1 := by omega
  rcases e with e | e <;> rw [e] at he ⊢ <;> omega

private theorem sq3 (x : ℤ) : x^2 % 3 = if x%3=0 then 0 else 1 := by
  have h := Int.mul_emod x x 3
  rw [← pow_two] at h
  have e : x%3=0 ∨ x%3=1 ∨ x%3=2 := by omega
  rcases e with e | e | e <;> norm_num [e] at h ⊢ <;> exact h

private theorem binary_div_three (u v : ℤ) (h : (u^2+2*v^2)%3=0) :
    ∃ a b : ℤ, u^2+2*v^2=3*a^2+6*b^2 := by
  have hu := sq3 u
  have hv := sq3 v
  have cases : u%3=v%3 ∨ u%3=(-v)%3 := by
    split at hu <;> split at hv <;> omega
  have get (t : ℤ) (hr : u%3=t%3) (ht : t^2=v^2) :
      ∃ a b : ℤ, u^2+2*v^2=3*a^2+6*b^2 := by
    let a := (u+2*t)/3
    let b := (u-t)/3
    have he : a+2*b=u := by dsimp [a,b]; omega
    have hf : a-b=t := by dsimp [a,b]; omega
    refine ⟨a,b,?_⟩
    calc
      _ = (a+2*b)^2 + 2*(a-b)^2 := by rw [he,hf,ht]
      _ = _ := by ring
  rcases cases with e | e
  · exact get v e rfl
  · exact get (-v) e (by ring)

private theorem primitive_at_three (n : ℕ) : ∀ u v : ℤ, 0 < n →
    u^2+2*v^2=(n:ℤ) → ∃ c d : ℤ, c^2+2*d^2=(n:ℤ) ∧ (c%3≠0 ∨ d%3≠0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u v hn he
    by_cases h : u%3=0 ∧ v%3=0
    · let a := u/3
      let b := v/3
      have ha : 3*a=u := by dsimp [a]; omega
      have hb : 3*b=v := by dsimp [b]; omega
      have hf : (n:ℤ)=9*(a^2+2*b^2) := by rw [← he,← ha,← hb]; ring
      let m := (a^2+2*b^2).toNat
      have hm : (m:ℤ)=a^2+2*b^2 := Int.toNat_of_nonneg (by positivity)
      obtain ⟨c,d,hcd,hprim⟩ := ih m (by omega) a b (by omega) hm.symm
      by_cases hsum : (c+4*d)%3=0
      · refine ⟨c-4*d,2*c+d,?_,Or.inl (by omega)⟩
        calc (c-4*d)^2+2*(2*c+d)^2 = 9*(c^2+2*d^2) := by ring
             _ = _ := by rw [hcd,hm,← hf]
      · refine ⟨c+4*d,2*c-d,?_,Or.inl hsum⟩
        calc (c+4*d)^2+2*(2*c-d)^2 = 9*(c^2+2*d^2) := by ring
             _ = _ := by rw [hcd,hm,← hf]
    · exact ⟨u,v,he,by omega⟩

private theorem two_one_one (n : ℕ) :
    ∃ r u v : ℤ, 2*r^2+u^2+v^2=6*(n:ℤ)+1 := by
  obtain ⟨a,b,c,hs⟩ := Nat.SumThreeSquares.sum_three_sq_of_mod_four_eq_two
    (n:=12*n+2) (by omega)
  push_cast at hs
  have ha := sq4 a
  have hb := sq4 b
  have hc := sq4 c
  have get (e f g : ℤ) (ee : e%2=0) (fg : f%2=g%2)
      (val : 12*(n:ℤ)+2=e^2+f^2+g^2) :
      ∃ r u v : ℤ, 2*r^2+u^2+v^2=6*(n:ℤ)+1 := by
    let r:=e/2
    let u:=(f+g)/2
    let v:=(f-g)/2
    have hr : 2*r=e := by dsimp [r]; omega
    have hu : u+v=f := by dsimp [u,v]; omega
    have hv : u-v=g := by dsimp [u,v]; omega
    refine ⟨r,u,v,?_⟩
    rw [← hr,← hu,← hv] at val
    linarith only [val]
  by_cases h : a%2=0
  · exact get a b c h (by omega) hs
  by_cases k : b%2=0
  · exact get b a c k (by omega) (by linarith only [hs])
  exact get c a b (by omega) (by omega) (by linarith only [hs])

private theorem even_leftover (n s t w : ℤ) (hs : s^2+3*t^2+6*w^2=6*n+1)
    (hpar : s%2=(n+1)%2) : 2*(w/2)=w := by
  have h1 := sq4 s
  have h2 := sq4 t
  have h3 := sq4 w
  have he : (s%2+3*(t%2)+6*(w%2))%4=(6*n+1)%4 := by omega
  clear hs h1 h2 h3
  rcases (show n%2=0 ∨ n%2=1 by omega) with e|e <;>
    rcases (show t%2=0 ∨ t%2=1 by omega) with f|f <;>
    rcases (show w%2=0 ∨ w%2=1 by omega) with g|g <;> omega

private theorem opposite_parity (n c d v : ℤ) (he : c^2+2*d^2+v^2=6*n+1)
    (hv : v%2≠(n+1)%2) : c%2=(n+1)%2 := by
  have hv2 := sq4 v
  have hc2 := sq4 c
  have eh : (c%2+v%2)%2=1 := by omega
  clear he hv2 hc2
  omega

private theorem norm_one_three_twentyfour (n : ℕ) :
    ∃ a b c : ℤ, a^2+3*b^2+24*c^2=6*(n:ℤ)+1 := by
  obtain ⟨r,u,v,h0⟩ := two_one_one n
  have choose (r u v : ℤ) (he : 2*r^2+u^2+v^2=6*(n:ℤ)+1) (hv3 : v%3≠0) :
      ∃ a b c : ℤ, a^2+3*b^2+24*c^2=6*(n:ℤ)+1 := by
    have small (s t w : ℤ) (hs : s^2+3*t^2+6*w^2=6*(n:ℤ)+1)
        (hpar : s%2=((n:ℤ)+1)%2) :
        ∃ a b c : ℤ, a^2+3*b^2+24*c^2=6*(n:ℤ)+1 := by
      have hz := even_leftover n s t w hs hpar
      refine ⟨s,t,w/2,?_⟩
      calc _ = s^2+3*t^2+6*(2*(w/2))^2 := by ring
           _ = _ := by rw [hz,hs]
    have v1 : v^2%3=1 := by simpa [hv3] using sq3 v
    have h3 : (u^2+2*r^2)%3=0 := by omega
    by_cases vp : v%2=((n:ℤ)+1)%2
    · obtain ⟨a,b,h⟩ := binary_div_three u r h3
      exact small v a b (by linarith only [he,h]) vp
    by_cases hz : u^2+2*r^2=0
    · exact ⟨v,0,0,by linarith only [he,hz]⟩
    let k := (u^2+2*r^2).toNat
    have hk : (k:ℤ)=u^2+2*r^2 := Int.toNat_of_nonneg (by positivity)
    obtain ⟨c,d,hcd,hpr⟩ := primitive_at_three k u r (by omega) hk.symm
    rw [hk] at hcd
    have hc3 := sq3 c
    have hd3 := sq3 d
    have hcv : c^2%3=1 := by split at hc3 <;> split at hd3 <;> omega
    have hdiv : (v^2+2*d^2)%3=0 := by omega
    obtain ⟨a,b,h⟩ := binary_div_three v d hdiv
    have hcv2 : c^2+2*d^2+v^2=6*(n:ℤ)+1 := by linarith only [he,hcd]
    have parity := opposite_parity n c d v hcv2 vp
    exact small c a b (by linarith only [he,h,hcd]) parity
  by_cases hv : v%3=0
  · have ru := sq3 r
    have uu := sq3 u
    have vv := sq3 v
    rw [if_pos hv] at vv
    have hu : u%3 ≠ 0 := by split at ru <;> split at uu <;> omega
    exact choose r v u (by linarith only [h0]) hu
  exact choose r u v h0 hv

theorem signed_even (n : ℕ) :
    ∃ x y z : ℤ, 24*(2*x)^2+(6*y-1)^2+3*(4*z-1)^2=24*(n:ℤ)+4 := by
  obtain ⟨a,b,c,h⟩ := norm_one_three_twentyfour n
  let u:=a+3*b
  let v:=a-b
  have ha := sq4 a
  have hb := sq4 b
  have ha3 := sq3 a
  have hu : u%6=1 ∨ u%6=5 := by dsimp [u]; split at ha3 <;> omega
  have hv : v%4=1 ∨ v%4=3 := by dsimp [v]; omega
  obtain ⟨y,hy⟩ : ∃ y : ℤ, (6*y-1)^2=u^2 := by
    rcases hu with e|e
    · exact ⟨(-u+1)/6,by rw [show 6*((-u+1)/6)-1= -u by omega]; ring⟩
    · exact ⟨(u+1)/6,by rw [show 6*((u+1)/6)-1=u by omega]⟩
  obtain ⟨z,hz⟩ : ∃ z : ℤ, (4*z-1)^2=v^2 := by
    rcases hv with e|e
    · exact ⟨(-v+1)/4,by rw [show 4*((-v+1)/4)-1= -v by omega]; ring⟩
    · exact ⟨(v+1)/4,by rw [show 4*((v+1)/4)-1=v by omega]⟩
  refine ⟨c,y,z,?_⟩
  rw [hy,hz]
  dsimp [u,v]
  linarith only [h]

end SunSignedPolygonal

theorem OMA.solution : OMA.R_OeisA160324_conjecture1_R3.H2 := SunSignedPolygonal.signed_even
