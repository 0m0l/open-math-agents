/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @JeremyDevs, based on MathOverflow question 300604.
Proof adapted from @Interne52105110, lefttosolve2/open-math-agents PR #228867.
Source head: 2bd0c324b19d5a332fec4c7b446b88ef18b21ef5.
Changes: added attribution and normalized line endings.
-/

import OMAStatements.S_mo_300604
import Mathlib

/-!
Project onto a rational Hamel coordinate and color by parity of the dyadic valuation.
On the progression with parameters zero, one, two, and four, either the middle colors
differ or the endpoint colors agree. Both types of allowed maps preserve this pattern.
-/

theorem OMA.solution : type_of% @OMA.S_mo_300604.main := by
  classical
  intro d hd h
  let _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℚ hv
  obtain ⟨R, hR⟩ := Module.Projective.exists_dual_eq_one ℝ hv
  let paint (q : ℚ) : Fin 2 := if padicValRat 2 q % 2 = 0 then 0 else 1
  have two : padicValRat 2 2 = 1 := padicValRat.self (p := 2) (by decide)
  have twice (a : ℚ) (ha : a ≠ 0) : padicValRat 2 (2*a) = 1 + padicValRat 2 a := by
    rw [padicValRat.mul (by norm_num : (2 : ℚ) ≠ 0) ha, two]
  have diff (a : ℚ) (ha : a ≠ 0) : paint a ≠ paint (2*a) := by
    dsimp only [paint]
    rw [twice a ha]
    split_ifs <;> omega
  have small (x y : ℚ) (hx : x ≠ 0) (hy : y ≠ 0) (hlt : padicValRat 2 x < padicValRat 2 y) :
      padicValRat 2 (x+y) = padicValRat 2 x := by
    have hne : x + y ≠ 0 := by
      intro he
      have hyx : y = -x := by linarith
      rw [hyx, padicValRat.neg] at hlt
      exact lt_irrefl _ hlt
    rw [padicValRat.add_eq_min hne hx hy hlt.ne, min_eq_left hlt.le]
  have pattern (b a : ℚ) (hc : paint (b+a) = paint (b+2*a)) : paint b = paint (b+4*a) := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · exact False.elim (diff a ha (by simpa [hb] using hc))
    have h2 : (2 : ℚ)*a ≠ 0 := mul_ne_zero (by norm_num) ha
    have h4 : padicValRat 2 (4*a) = 2 + padicValRat 2 a := by
      rw [show 4*a = 2*(2*a) by ring, twice _ h2, twice _ ha]
      omega
    by_cases hlt : padicValRat 2 b < padicValRat 2 (4*a)
    · simp only [paint, small b (4*a) hb (mul_ne_zero (by norm_num) ha) hlt]
    have h1b : padicValRat 2 a < padicValRat 2 b := by omega
    have h2b : padicValRat 2 (2*a) < padicValRat 2 b := by rw [twice _ ha]; omega
    apply False.elim (diff a ha ?_)
    simpa only [paint, add_comm b a, add_comm b (2*a), small a b ha hb h1b, small (2*a) b h2 hb h2b] using hc
  let S : Finset E := {v, v+v, (v+v)+(v+v)}
  have hvs : v ∈ S := by simp [S]
  have ht : v+v ∈ S := by simp [S]
  have hq : (v+v)+(v+v) ∈ S := by simp [S]
  have hout : (0 : E) ∉ convexHull ℝ (S : Set E) := by
    have hhalf : (S : Set E) ⊆ {x | 0 < R x} := by
      intro x hx
      simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> change 0 < R _ <;> simp [hR]
    intro hz
    have hz' : 0 < R 0 := convexHull_min hhalf (convex_halfSpace_gt R.isLinear 0) hz
    simp at hz'
  have nonconst : ∃ x y : E, paint (L x) ≠ paint (L y) := by
    refine ⟨v, v+v, ?_⟩
    simpa only [map_add, ← two_mul] using (diff (L v) (by simp [hL]))
  obtain ⟨f, hf, same, other⟩ := h 2 (fun x => paint (L x)) nonconst S 0 hout
  have dbl (x : E) : f (x+x) = f x + f x - f 0 := by
    rcases hf with ⟨a, _, b, hab⟩ | hiso
    · simp only [hab, smul_add, smul_zero, zero_add]
      abel
    · let F := hiso.affineIsometryOfStrictConvexSpace.toAffineMap
      have he (y : E) : f y = F.linear y + f 0 := congrFun F.decomp y
      rw [he (x+x), map_add, he x]
      abel
  let b := L (f 0)
  let a := L (f v) - b
  have e1 : L (f v) = b+a := by dsimp [a]; ring
  have e2 : L (f (v+v)) = b+2*a := by rw [dbl, map_sub, map_add, e1]; change b+a+(b+a)-b = _; ring
  have e4 : L (f ((v+v)+(v+v))) = b+4*a := by rw [dbl, map_sub, map_add, e2]; change b+2*a+(b+2*a)-b = _; ring
  have h12 := same v hvs (v+v) ht
  change paint (L (f v)) = paint (L (f (v+v))) at h12
  rw [e1, e2] at h12
  apply other _ hq
  change paint b = paint (L (f ((v+v)+(v+v))))
  rw [e4]
  exact pattern b a h12
