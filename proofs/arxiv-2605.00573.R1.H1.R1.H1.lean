import OMAReductions.R_arxiv_2605_00573_R1_H1_R1
import Mathlib.NumberTheory.PythagoreanTriples
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Agent: codex
-- Model: gpt-6

/-!
Adapted from yachi/lean-playground, LeanPlayground/PerfectCuboid/Saunderson.lean
at cdf4d695d275ee43c26c993ce57123287aa53fd8 (Apache-2.0).
The Pocklington descent is adapted to the OMA target below.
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
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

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

namespace OMA.Pocklington_2605

namespace Pocklington

/-! ### Small helpers -/

/-- Rewrite a coprimality statement along `X = A + k Y`. -/
theorem isCoprime_of_eq_add_mul {A X Y : ℤ} (h : IsCoprime A Y) (k : ℤ) (hX : X = A + k * Y) :
    IsCoprime X Y := by
  obtain ⟨α, β, hab⟩ := h
  exact ⟨α, β - α * k, by rw [hX]; linear_combination hab⟩

theorem isCoprime_two_of_odd {W : ℤ} (h : W % 2 = 1) : IsCoprime W 2 :=
  ⟨1, -(W / 2), by omega⟩

theorem emod_two_of_dvd {a x : ℤ} (hx : x % 2 = 1) (h : a ∣ x) : a % 2 = 1 := by
  obtain ⟨b, rfl⟩ := h
  have : Odd (a * b) := Int.odd_iff.mpr hx
  exact Int.odd_iff.mp (Int.odd_mul.mp this).1

theorem sq_emod_eight_of_odd {z : ℤ} (h : z % 2 = 1) : z ^ 2 % 8 = 1 := by
  have h0 : 0 ≤ z % 8 := Int.emod_nonneg z (by norm_num)
  have h1 : z % 8 < 8 := Int.emod_lt_of_pos z (by norm_num)
  have h2 : z % 2 = z % 8 % 2 := (Int.emod_emod_of_dvd z (by norm_num)).symm
  have : z ^ 2 % 8 = (z % 8) ^ 2 % 8 := by rw [pow_two, pow_two, Int.mul_emod]
  rw [this]
  interval_cases hz : z % 8 <;> simp_all

theorem sq_emod_thirtytwo_ne (z : ℤ) : z ^ 2 % 32 ≠ 20 := by
  have h0 : 0 ≤ z % 32 := Int.emod_nonneg z (by norm_num)
  have h1 : z % 32 < 32 := Int.emod_lt_of_pos z (by norm_num)
  have : z ^ 2 % 32 = (z % 32) ^ 2 % 32 := by rw [pow_two, pow_two, Int.mul_emod]
  rw [this]
  interval_cases (z % 32) <;> norm_num

/-- `xt = mn` with all four positive splits as `x = ab`, `t = cd`, `m = ac`, `n = bd`. -/
theorem four_factor {x t m n : ℤ} (hx : 0 < x) (hm : 0 < m) (hn : 0 < n)
    (h : x * t = m * n) :
    ∃ a b c d : ℤ, 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ IsCoprime b c ∧
      x = a * b ∧ t = c * d ∧ m = a * c ∧ n = b * d := by
  obtain ⟨g, b, c, hg0, hbc, rfl, rfl⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left m hx.ne')
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hb : 0 < b := by
    by_contra hb
    rw [not_lt] at hb
    nlinarith
  have hc : 0 < c := by
    by_contra hc
    rw [not_lt] at hc
    nlinarith
  have hbc' : IsCoprime b c := Int.isCoprime_iff_gcd_eq_one.mpr hbc
  have h' : b * t = c * n := by
    have : (g : ℤ) * (b * t) = g * (c * n) := by linear_combination h
    exact mul_left_cancel₀ hg.ne' this
  obtain ⟨d, rfl⟩ : b ∣ n := hbc'.dvd_of_dvd_mul_left ⟨t, by linear_combination -h'⟩
  have hd : 0 < d := by
    by_contra hd
    rw [not_lt] at hd
    nlinarith
  have ht' : t = c * d := by
    have : b * t = b * (c * d) := by linear_combination h'
    exact mul_left_cancel₀ hb.ne' this
  exact ⟨g, b, c, d, hg, hb, hc, hd, hbc', by ring, ht', by ring, rfl⟩

/-! ### The descent -/

/-- Coprime odd `x`, `y` never give a square: the quartic is `20` modulo `32`. -/
theorem not_odd_odd {x y z : ℤ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (h : x ^ 4 + 18 * x ^ 2 * y ^ 2 + y ^ 4 = z ^ 2) : False := by
  have hx8 := sq_emod_eight_of_odd hx
  have hy8 := sq_emod_eight_of_odd hy
  obtain ⟨k, hk⟩ : ∃ k, x ^ 2 = 8 * k + 1 := ⟨x ^ 2 / 8, by omega⟩
  obtain ⟨l, hl⟩ : ∃ l, y ^ 2 = 8 * l + 1 := ⟨y ^ 2 / 8, by omega⟩
  have hz : z ^ 2 = 32 * (2 * k ^ 2 + 2 * l ^ 2 + 36 * k * l + 5 * k + 5 * l) + 20 := by
    have : z ^ 2 = (x ^ 2) ^ 2 + 18 * x ^ 2 * y ^ 2 + (y ^ 2) ^ 2 := by rw [← h]; ring
    rw [this, hk, hl]
    ring
  exact sq_emod_thirtytwo_ne z (by omega)

/-- One descent step, for `x` odd and `y` even. -/
theorem descent_of_odd {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hc : IsCoprime x y)
    (hxo : x % 2 = 1) (hye : y % 2 = 0) (h : x ^ 4 + 18 * x ^ 2 * y ^ 2 + y ^ 4 = z ^ 2) :
    ∃ p q c : ℤ, 0 < p ∧ 0 < q ∧ 0 < c ∧ IsCoprime p q ∧
      p ^ 4 + 18 * p ^ 2 * q ^ 2 + q ^ 4 = c ^ 2 ∧ c < z := by
  obtain ⟨t, rfl⟩ : ∃ t, y = 2 * t := ⟨y / 2, by omega⟩
  have ht : 0 < t := by omega
  obtain ⟨s, hs⟩ : ∃ s, x = 2 * s + 1 := ⟨x / 2, by omega⟩
  have hW4 : x ^ 2 + (2 * t) ^ 2 = 4 * (s ^ 2 + s + t ^ 2) + 1 := by rw [hs]; ring
  have hWodd : (x ^ 2 + (2 * t) ^ 2) % 2 = 1 := by omega
  -- the primitive Pythagorean triple `(x² + y²)² + (4xy)² = z²`
  have hpt : PythagoreanTriple (x ^ 2 + (2 * t) ^ 2) (4 * x * (2 * t)) z := by
    unfold PythagoreanTriple
    linear_combination h
  have hcop : IsCoprime (x ^ 2 + (2 * t) ^ 2) (4 * x * (2 * t)) := by
    have h2 := isCoprime_two_of_odd hWodd
    have hWx : IsCoprime (x ^ 2 + (2 * t) ^ 2) x :=
      isCoprime_of_eq_add_mul (hc.symm.pow_left (m := 2)) x (by ring)
    have hWt : IsCoprime (x ^ 2 + (2 * t) ^ 2) (2 * t) :=
      isCoprime_of_eq_add_mul (hc.pow_left (m := 2)) (2 * t) (by ring)
    rw [show (4 : ℤ) * x * (2 * t) = 2 * 2 * x * (2 * t) by ring]
    exact ((h2.mul_right h2).mul_right hWx).mul_right hWt
  obtain ⟨m, n, hWm, h4, hzm, hmn, hpar, hm0⟩ :=
    hpt.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hcop) hWodd hz
  have hxt : 0 < x * t := mul_pos hx ht
  have hmn' : m * n = 4 * (x * t) := by
    have : 2 * (m * n) = 2 * (4 * (x * t)) := by linear_combination -h4
    exact mul_left_cancel₀ two_ne_zero this
  have hm : 0 < m := by
    rcases hm0.lt_or_eq with hm | rfl
    · exact hm
    · simp at hmn'
      omega
  have hn : 0 < n := by
    by_contra hn
    rw [not_lt] at hn
    have := mul_nonpos_of_nonneg_of_nonpos hm.le hn
    linarith
  -- `m` is odd and `n` is even
  have hmo : m % 2 = 1 := by
    rcases hpar with ⟨hm2, hn2⟩ | ⟨hm2, -⟩
    · exfalso
      obtain ⟨a, rfl⟩ : ∃ a, m = 2 * a := ⟨m / 2, by omega⟩
      obtain ⟨b, rfl⟩ : ∃ b, n = 2 * b + 1 := ⟨n / 2, by omega⟩
      have : (2 * a) ^ 2 - (2 * b + 1) ^ 2 = 4 * (a ^ 2 - b ^ 2 - b) - 1 := by ring
      omega
    · exact hm2
  -- `4 ∣ n`
  have h4m : IsCoprime 4 m := by
    have h2 := isCoprime_two_of_odd hmo
    have := h2.mul_right h2
    norm_num at this
    exact this.symm
  obtain ⟨n', rfl⟩ : (4 : ℤ) ∣ n := h4m.dvd_of_dvd_mul_left ⟨x * t, hmn'⟩
  have hn' : 0 < n' := by omega
  have hxtmn : x * t = m * n' := by
    have : (4 : ℤ) * (x * t) = 4 * (m * n') := by linear_combination -hmn'
    exact mul_left_cancel₀ (by norm_num) this
  obtain ⟨a, b, c, d, ha, hb, hc0, hd, hbc, rfl, rfl, rfl, rfl⟩ :=
    four_factor hx hm hn' hxtmn
  have hkey : b ^ 2 * (a ^ 2 + 16 * d ^ 2) = c ^ 2 * (a ^ 2 - 4 * d ^ 2) := by
    linear_combination hWm
  -- `a² − 4d² = k b²` and `a² + 16 d² = k c²`
  obtain ⟨k, hk⟩ : b ^ 2 ∣ a ^ 2 - 4 * d ^ 2 :=
    (hbc.pow (m := 2) (n := 2)).dvd_of_dvd_mul_left ⟨_, hkey.symm⟩
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb.ne'
  have hk2 : a ^ 2 + 16 * d ^ 2 = c ^ 2 * k := by
    have : b ^ 2 * (a ^ 2 + 16 * d ^ 2) = b ^ 2 * (c ^ 2 * k) := by
      rw [hkey, hk]; ring
    exact mul_left_cancel₀ hb2 this
  have hk0 : 0 < k := by
    by_contra hk0
    rw [not_lt] at hk0
    have : 0 < a ^ 2 + 16 * d ^ 2 := by positivity
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hk0
    linarith
  -- `k ∣ 5`
  have hao : a % 2 = 1 := emod_two_of_dvd hxo (dvd_mul_right a b)
  have hbo : b % 2 = 1 := emod_two_of_dvd hxo (dvd_mul_left b a)
  have hco : c % 2 = 1 := emod_two_of_dvd hmo (dvd_mul_left c a)
  have had : IsCoprime a (2 * d) := by
    have hmn1 : IsCoprime (a * c) (4 * (b * d)) := Int.isCoprime_iff_gcd_eq_one.mpr hmn
    have : IsCoprime a d := hmn1.of_mul_left_left.of_mul_right_right.of_mul_right_right
    exact (isCoprime_two_of_odd hao).mul_right this
  obtain ⟨r, s', hrs⟩ := had.pow (m := 2) (n := 2)
  have hk5 : k ∣ 5 :=
    ⟨r * (4 * b ^ 2 + c ^ 2) + s' * (c ^ 2 - b ^ 2), by
      linear_combination -5 * hrs + r * (4 * hk + hk2) + s' * (hk2 - hk)⟩
  have hkle : k ≤ 5 := Int.le_of_dvd (by norm_num) hk5
  interval_cases k
  · -- `k = 1`: a smaller solution
    have hpt' : PythagoreanTriple b (2 * d) a := by
      unfold PythagoreanTriple
      linear_combination -hk
    have hbd : IsCoprime b (2 * d) :=
      (hc.of_mul_left_right).of_isCoprime_of_dvd_right (mul_dvd_mul_left 2 (dvd_mul_left d c))
    obtain ⟨p, q, hbp, hdq, hap, hpq, -, hp0⟩ :=
      hpt'.coprime_classification' (Int.isCoprime_iff_gcd_eq_one.mp hbd) hbo ha
    have hdpq : d = p * q := by linarith
    have hp : 0 < p := by
      rcases hp0.lt_or_eq with hp | rfl
      · exact hp
      · simp at hdpq
        omega
    have hq : 0 < q := by
      by_contra hq
      rw [not_lt] at hq
      have := mul_nonpos_of_nonneg_of_nonpos hp.le hq
      linarith
    refine ⟨p, q, c, hp, hq, hc0, Int.isCoprime_iff_gcd_eq_one.mpr hpq, ?_, ?_⟩
    · rw [hap, hdpq] at hk2
      linear_combination hk2
    · have h1 : c ≤ a * c := le_mul_of_one_le_left hc0.le (by omega)
      have h2 : a * c ≤ (a * c) ^ 2 := by
        rw [sq]; exact le_mul_of_one_le_left (by positivity) (by nlinarith)
      have h3 : 0 < (4 * (b * d)) ^ 2 := by positivity
      linarith
  · omega
  · omega
  · omega
  · -- `k = 5` is impossible modulo 8
    have := sq_emod_eight_of_odd hao
    have := sq_emod_eight_of_odd hco
    omega

/-- No coprime positive solution: the descent cannot go on forever. -/
theorem not_coprime_sol :
    ∀ (N : ℕ) {x y z : ℤ}, 0 < x → 0 < y → 0 < z → z ≤ N → IsCoprime x y →
      x ^ 4 + 18 * x ^ 2 * y ^ 2 + y ^ 4 = z ^ 2 → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x y z hx hy hz hzN hc h
    have step : ∀ {x y : ℤ}, 0 < x → 0 < y → IsCoprime x y → x % 2 = 1 → y % 2 = 0 →
        x ^ 4 + 18 * x ^ 2 * y ^ 2 + y ^ 4 = z ^ 2 → False := by
      intro x y hx hy hc hxo hye h
      obtain ⟨p, q, c, hp, hq, hc0, hpq, h', hlt⟩ := descent_of_odd hx hy hz hc hxo hye h
      exact ih c.toNat (by omega) hp hq hc0 (Int.self_le_toNat c) hpq h'
    rcases Int.emod_two_eq_zero_or_one x with hx2 | hx2 <;>
      rcases Int.emod_two_eq_zero_or_one y with hy2 | hy2
    · have : IsUnit (2 : ℤ) :=
        hc.isUnit_of_dvd' (Int.dvd_of_emod_eq_zero hx2) (Int.dvd_of_emod_eq_zero hy2)
      rw [Int.isUnit_iff] at this
      omega
    · exact step hy hx hc.symm hy2 hx2 (by linear_combination h)
    · exact step hx hy hc hx2 hy2 h
    · exact not_odd_odd hx2 hy2 h

end Pocklington

open Pocklington in
/-- **Pocklington (1912).** `x⁴ + 18 x² y² + y⁴` is a square only when `x y = 0`. -/
theorem pocklington_quartic {x y z : ℤ} (h : x ^ 4 + 18 * x ^ 2 * y ^ 2 + y ^ 4 = z ^ 2) :
    x = 0 ∨ y = 0 := by
  by_contra hxy
  rw [not_or] at hxy
  obtain ⟨hx, hy⟩ := hxy
  have h' : |x| ^ 4 + 18 * |x| ^ 2 * |y| ^ 2 + |y| ^ 4 = |z| ^ 2 := by
    rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, show |y| ^ 4 = (|y| ^ 2) ^ 2 by ring,
      sq_abs, sq_abs, sq_abs]
    linear_combination h
  obtain ⟨g, x', y', hg0, hcop, hx', hy'⟩ :=
    Int.exists_gcd_one' (Int.gcd_pos_of_ne_zero_left |y| (abs_ne_zero.mpr hx))
  have hg : (0 : ℤ) < g := by exact_mod_cast hg0
  have hxa : 0 < |x| := abs_pos.mpr hx
  have hya : 0 < |y| := abs_pos.mpr hy
  have hx0 : 0 < x' := by
    by_contra h0
    rw [not_lt] at h0
    nlinarith
  have hy0 : 0 < y' := by
    by_contra h0
    rw [not_lt] at h0
    nlinarith
  rw [hx', hy'] at h'
  obtain ⟨z', hz'⟩ : (g : ℤ) ^ 2 ∣ |z| := by
    rw [← Int.pow_dvd_pow_iff two_ne_zero]
    exact ⟨x' ^ 4 + 18 * x' ^ 2 * y' ^ 2 + y' ^ 4, by linear_combination -h'⟩
  have hg4 : ((g : ℤ) ^ 2) ^ 2 ≠ 0 := by positivity
  have hq : x' ^ 4 + 18 * x' ^ 2 * y' ^ 2 + y' ^ 4 = z' ^ 2 := by
    have : ((g : ℤ) ^ 2) ^ 2 * (x' ^ 4 + 18 * x' ^ 2 * y' ^ 2 + y' ^ 4) =
        ((g : ℤ) ^ 2) ^ 2 * z' ^ 2 := by
      rw [← mul_pow, ← hz']; linear_combination h'
    exact mul_left_cancel₀ hg4 this
  have hz0 : 0 < z' := by
    have h1 : 0 ≤ |z| := abs_nonneg z
    have h2 : 0 ≤ z' := by
      by_contra h0
      rw [not_le] at h0
      nlinarith
    rcases h2.lt_or_eq with h2 | rfl
    · exact h2
    · have : 0 < x' ^ 4 + 18 * x' ^ 2 * y' ^ 2 + y' ^ 4 := by positivity
      nlinarith
  exact not_coprime_sol z'.toNat hx0 hy0 hz0 (Int.self_le_toNat z')
    (Int.isCoprime_iff_gcd_eq_one.mpr hcop) hq


end OMA.Pocklington_2605

theorem OMA.solution : OMA.R_arxiv_2605_00573_R1_H1_R1.H1 := by
  intro x y z hx hy h
  rcases OMA.Pocklington_2605.pocklington_quartic h with h0 | h0
  · exact hx h0
  · exact hy h0
