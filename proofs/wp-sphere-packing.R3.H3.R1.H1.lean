import OMAReductions.R_wp_sphere_packing_R3_H3_R1
import Mathlib

/-!
The twenty-four classes form `E₆ = A³ ∪ (A + g)³ ∪ (A + 2g)³`, where in each coordinate plane
`(x₂ₖ, x₂ₖ₊₁)` the set `A ∪ (A + g) ∪ (A + 2g)` is the hexagonal lattice of points
`(m + n, √3 (m - n) / 3)`, `m, n ∈ ℤ`, and the class of `(m, n)` is `(m - n) mod 3`.
* `plane`: in oblique coordinates `α = (X + √3 Y)/2`, `β = (X - √3 Y)/2` the squared distance is
  `4/3 (A² + B² + AB)` (`hd_eq`). The lattice triangle containing the point (from `⌊α⌋, ⌊β⌋`) has
  one vertex in each class, and its three squared distances add up to at most `8/3`.
* Summing over the three planes, the three classes have total at most `8`, so one class `j` has
  total at most `8/3`.
* `rep` writes each chosen plane point as a row pattern of class `j` plus twice an integer pair,
  and `lookup6` finds the row `8 j + 4 b₀ + 2 b₁ + b₂` with those patterns.
-/


namespace OMA.SpherePackE6Aux

open Finset

/-- The twenty-four rows of the statement. -/
noncomputable def C6 : Fin 24 → Fin 6 → ℝ :=
    ![![0,0,0,0,0,0], ![0,0,0,0,1,1], ![0,0,1,1,0,0],
      ![0,0,1,1,1,1], ![1,1,0,0,0,0], ![1,1,0,0,1,1],
      ![1,1,1,1,0,0], ![1,1,1,1,1,1], ![1,1/3,1,1/3,1,1/3],
      ![1,1/3,1,1/3,0,4/3], ![1,1/3,0,4/3,1,1/3], ![1,1/3,0,4/3,0,4/3],
      ![0,4/3,1,1/3,1,1/3], ![0,4/3,1,1/3,0,4/3], ![0,4/3,0,4/3,1,1/3],
      ![0,4/3,0,4/3,0,4/3], ![0,2/3,0,2/3,0,2/3], ![0,2/3,0,2/3,1,5/3],
      ![0,2/3,1,5/3,0,2/3], ![0,2/3,1,5/3,1,5/3], ![1,5/3,0,2/3,0,2/3],
      ![1,5/3,0,2/3,1,5/3], ![1,5/3,1,5/3,0,2/3], ![1,5/3,1,5/3,1,5/3]]

/-- The coordinate scales of the statement. -/
noncomputable def S6 : Fin 6 → ℝ := ![1, Real.sqrt 3, 1, Real.sqrt 3, 1, Real.sqrt 3]

/-- Squared distance in one plane from `(X, Y)` to the hexagonal point with coordinates `(m, n)`,
located at `(m + n, √3 (m - n) / 3)`. -/
noncomputable def hd (X Y : ℝ) (m n : ℤ) : ℝ :=
  (X - ((m : ℝ) + n)) ^ 2 + (Y - Real.sqrt 3 * (((m : ℝ) - n) / 3)) ^ 2

/-- In the oblique coordinates `α = (X + √3 Y)/2`, `β = (X - √3 Y)/2` the plane distance is the
hexagonal quadratic form. -/
theorem hd_eq (X Y : ℝ) (m n : ℤ) :
    hd X Y m n = 4 / 3 * (((X + Real.sqrt 3 * Y) / 2 - m) ^ 2 + ((X - Real.sqrt 3 * Y) / 2 - n) ^ 2
      + ((X + Real.sqrt 3 * Y) / 2 - m) * ((X - Real.sqrt 3 * Y) / 2 - n)) := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold hd
  linear_combination ((((m : ℝ) - n) ^ 2) / 9 - Y ^ 2 / 3) * hsq

/-- In each plane some triangle of the hexagonal lattice has one vertex in each class mod 3 and
total squared distance at most `8/3`. -/
theorem plane (X Y : ℝ) : ∃ m0 n0 m1 n1 m2 n2 : ℤ,
    (m0 - n0) % 3 = 0 ∧ (m1 - n1) % 3 = 1 ∧ (m2 - n2) % 3 = 2 ∧
    hd X Y m0 n0 + hd X Y m1 n1 + hd X Y m2 n2 ≤ 8 / 3 := by
  set α : ℝ := (X + Real.sqrt 3 * Y) / 2 with hα
  set β : ℝ := (X - Real.sqrt 3 * Y) / 2 with hβ
  have hQ : ∀ a b : ℤ, hd X Y a b = 4 / 3 * ((α - a) ^ 2 + (β - b) ^ 2 + (α - a) * (β - b)) :=
    fun a b => hd_eq X Y a b
  set m : ℤ := ⌊α⌋ with hm
  set n : ℤ := ⌊β⌋ with hn
  have hf0 : 0 ≤ α - m := sub_nonneg.mpr (Int.floor_le α)
  have hf1 : α - m < 1 := by have := Int.lt_floor_add_one α; linarith
  have hg0 : 0 ≤ β - n := sub_nonneg.mpr (Int.floor_le β)
  have hg1 : β - n < 1 := by have := Int.lt_floor_add_one β; linarith
  set f : ℝ := α - m with hf
  set g : ℝ := β - n with hg
  have c1 : ((m + 1 : ℤ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  have c2 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hr : (m - n) % 3 = 0 ∨ (m - n) % 3 = 1 ∨ (m - n) % 3 = 2 := by omega
  by_cases hup : f + g ≤ 1
  · have hb : hd X Y m n + hd X Y (m + 1) n + hd X Y m (n + 1) ≤ 8 / 3 := by
      rw [hQ, hQ, hQ, c1, c2]
      have e1 : α - (m + 1) = f - 1 := by rw [hf]; ring
      have e2 : β - (n + 1) = g - 1 := by rw [hg]; ring
      rw [e1, e2, ← hf, ← hg]
      nlinarith [mul_nonneg (add_nonneg hf0 hg0) (sub_nonneg.mpr hup), mul_nonneg hf0 hg0]
    rcases hr with h | h | h
    · exact ⟨m, n, m + 1, n, m, n + 1, by omega, by omega, by omega, by linarith⟩
    · exact ⟨m, n + 1, m, n, m + 1, n, by omega, by omega, by omega, by linarith⟩
    · exact ⟨m + 1, n, m, n + 1, m, n, by omega, by omega, by omega, by linarith⟩
  · push Not at hup
    have hb : hd X Y (m + 1) n + hd X Y m (n + 1) + hd X Y (m + 1) (n + 1) ≤ 8 / 3 := by
      rw [hQ, hQ, hQ, c1, c2]
      have e1 : α - (m + 1) = f - 1 := by rw [hf]; ring
      have e2 : β - (n + 1) = g - 1 := by rw [hg]; ring
      rw [e1, e2, ← hf, ← hg]
      nlinarith [mul_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr hg1.le),
        mul_nonneg (add_nonneg (sub_nonneg.mpr hf1.le) (sub_nonneg.mpr hg1.le))
          (sub_nonneg.mpr hup.le)]
    rcases hr with h | h | h
    · exact ⟨m + 1, n + 1, m + 1, n, m, n + 1, by omega, by omega, by omega, by linarith⟩
    · exact ⟨m, n + 1, m + 1, n + 1, m + 1, n, by omega, by omega, by omega, by linarith⟩
    · exact ⟨m + 1, n, m, n + 1, m + 1, n + 1, by omega, by omega, by omega, by linarith⟩

/-- The two row patterns available in each class: first entries. -/
noncomputable def pP : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![1, 0], ![0, 1]]

/-- The two row patterns available in each class: second entries. -/
noncomputable def pQ : Fin 3 → Fin 2 → ℝ := ![![0, 1], ![1 / 3, 4 / 3], ![2 / 3, 5 / 3]]

/-- The row with class `j` and pattern bits `b0 b1 b2` in the three planes. -/
def idx (j : Fin 3) (b0 b1 b2 : Fin 2) : Fin 24 :=
  ⟨8 * j.val + 4 * b0.val + 2 * b1.val + b2.val, by
    have := j.isLt; have := b0.isLt; have := b1.isLt; have := b2.isLt; omega⟩

theorem lookup6 (j : Fin 3) (b0 b1 b2 : Fin 2) :
    C6 (idx j b0 b1 b2) 0 = pP j b0 ∧ C6 (idx j b0 b1 b2) 1 = pQ j b0 ∧
    C6 (idx j b0 b1 b2) 2 = pP j b1 ∧ C6 (idx j b0 b1 b2) 3 = pQ j b1 ∧
    C6 (idx j b0 b1 b2) 4 = pP j b2 ∧ C6 (idx j b0 b1 b2) 5 = pQ j b2 := by
  fin_cases j <;> fin_cases b0 <;> fin_cases b1 <;> fin_cases b2 <;>
    simp [C6, pP, pQ, idx]

/-- One class-`j` plane point written as a row pattern plus twice an integer vector, for a fixed
class. `A = m + n` and `D = m - n` with `D = 6 w + d`. -/
theorem rep_aux (p q : ℝ) (m n w zA : ℤ) (d : ℕ) (hmn : m - n = 6 * w + d)
    (hpA : (m : ℝ) + n = p + 2 * zA) (hq : q = (d : ℝ) / 3) :
    p + 2 * (zA : ℝ) = (m : ℝ) + n ∧ q + 2 * (w : ℝ) = ((m : ℝ) - n) / 3 := by
  have hD : (m : ℝ) - n = 6 * w + d := by exact_mod_cast hmn
  constructor
  · linarith
  · rw [hD, hq]; ring

theorem rep (j : Fin 3) (m n : ℤ) (h : (m - n) % 3 = j.val) :
    ∃ b : Fin 2, ∃ zA zB : ℤ, pP j b + 2 * (zA : ℝ) = (m : ℝ) + n ∧
      pQ j b + 2 * (zB : ℝ) = ((m : ℝ) - n) / 3 := by
  obtain ⟨w, hw⟩ : ∃ w : ℤ, (m - n) / 3 = 2 * w ∨ (m - n) / 3 = 2 * w + 1 :=
    ⟨(m - n) / 3 / 2, by omega⟩
  fin_cases j
  · have h' : (m - n) % 3 = 0 := by simpa using h
    rcases hw with hw | hw
    · have hmn : m - n = 6 * w + (0 : ℕ) := by push_cast; omega
      obtain ⟨zA, hzA⟩ : ∃ zA : ℤ, m + n = 0 + 2 * zA := ⟨(m + n) / 2, by omega⟩
      have hpA : (m : ℝ) + n = (0 : ℝ) + 2 * zA := by exact_mod_cast hzA
      refine ⟨0, zA, w, ?_⟩
      have := rep_aux 0 0 m n w zA 0 hmn hpA (by norm_num)
      simpa [pP, pQ] using this
    · have hmn : m - n = 6 * w + (3 : ℕ) := by push_cast; omega
      obtain ⟨zA, hzA⟩ : ∃ zA : ℤ, m + n = 1 + 2 * zA := ⟨(m + n) / 2, by omega⟩
      have hpA : (m : ℝ) + n = (1 : ℝ) + 2 * zA := by exact_mod_cast hzA
      refine ⟨1, zA, w, ?_⟩
      have := rep_aux 1 1 m n w zA 3 hmn hpA (by norm_num)
      simpa [pP, pQ] using this
  · have h' : (m - n) % 3 = 1 := by simpa using h
    rcases hw with hw | hw
    · have hmn : m - n = 6 * w + (1 : ℕ) := by push_cast; omega
      obtain ⟨zA, hzA⟩ : ∃ zA : ℤ, m + n = 1 + 2 * zA := ⟨(m + n) / 2, by omega⟩
      have hpA : (m : ℝ) + n = (1 : ℝ) + 2 * zA := by exact_mod_cast hzA
      refine ⟨0, zA, w, ?_⟩
      have := rep_aux 1 (1 / 3) m n w zA 1 hmn hpA (by norm_num)
      simpa [pP, pQ] using this
    · have hmn : m - n = 6 * w + (4 : ℕ) := by push_cast; omega
      obtain ⟨zA, hzA⟩ : ∃ zA : ℤ, m + n = 0 + 2 * zA := ⟨(m + n) / 2, by omega⟩
      have hpA : (m : ℝ) + n = (0 : ℝ) + 2 * zA := by exact_mod_cast hzA
      refine ⟨1, zA, w, ?_⟩
      have := rep_aux 0 (4 / 3) m n w zA 4 hmn hpA (by norm_num)
      simpa [pP, pQ] using this
  · have h' : (m - n) % 3 = 2 := by simpa using h
    rcases hw with hw | hw
    · have hmn : m - n = 6 * w + (2 : ℕ) := by push_cast; omega
      obtain ⟨zA, hzA⟩ : ∃ zA : ℤ, m + n = 0 + 2 * zA := ⟨(m + n) / 2, by omega⟩
      have hpA : (m : ℝ) + n = (0 : ℝ) + 2 * zA := by exact_mod_cast hzA
      refine ⟨0, zA, w, ?_⟩
      have := rep_aux 0 (2 / 3) m n w zA 2 hmn hpA (by norm_num)
      simpa [pP, pQ] using this
    · have hmn : m - n = 6 * w + (5 : ℕ) := by push_cast; omega
      obtain ⟨zA, hzA⟩ : ∃ zA : ℤ, m + n = 1 + 2 * zA := ⟨(m + n) / 2, by omega⟩
      have hpA : (m : ℝ) + n = (1 : ℝ) + 2 * zA := by exact_mod_cast hzA
      refine ⟨1, zA, w, ?_⟩
      have := rep_aux 1 (5 / 3) m n w zA 5 hmn hpA (by norm_num)
      simpa [pP, pQ] using this

/-- Three plane points of a common class `j` with total squared distance at most `8/3` give a
lattice point within `√(8/3)`. -/
theorem assemble (x : EuclideanSpace ℝ (Fin 6)) (j : Fin 3) (M0 N0 M1 N1 M2 N2 : ℤ)
    (h0 : (M0 - N0) % 3 = j.val) (h1 : (M1 - N1) % 3 = j.val) (h2 : (M2 - N2) % 3 = j.val)
    (hs : hd (x 0) (x 1) M0 N0 + hd (x 2) (x 3) M1 N1 + hd (x 4) (x 5) M2 N2 ≤ 8 / 3) :
    ∃ a : Fin 24, ∃ z : Fin 6 → ℤ,
      dist x (WithLp.toLp 2 (fun i => S6 i * (C6 a i + 2 * (z i : ℝ)))) ≤ Real.sqrt (8 / 3) := by
  obtain ⟨b0, zA0, zB0, hA0, hB0⟩ := rep j M0 N0 h0
  obtain ⟨b1, zA1, zB1, hA1, hB1⟩ := rep j M1 N1 h1
  obtain ⟨b2, zA2, zB2, hA2, hB2⟩ := rep j M2 N2 h2
  obtain ⟨l0, l1, l2, l3, l4, l5⟩ := lookup6 j b0 b1 b2
  set z : Fin 6 → ℤ := ![zA0, zB0, zA1, zB1, zA2, zB2] with hz
  refine ⟨idx j b0 b1 b2, z, ?_⟩
  have t0 : S6 0 * (C6 (idx j b0 b1 b2) 0 + 2 * ((z 0 : ℤ) : ℝ)) = (M0 : ℝ) + N0 := by
    rw [l0, ← hA0]; simp [S6, hz]
  have t1 : S6 1 * (C6 (idx j b0 b1 b2) 1 + 2 * ((z 1 : ℤ) : ℝ)) =
      Real.sqrt 3 * (((M0 : ℝ) - N0) / 3) := by
    rw [l1, ← hB0]; simp [S6, hz]
  have t2 : S6 2 * (C6 (idx j b0 b1 b2) 2 + 2 * ((z 2 : ℤ) : ℝ)) = (M1 : ℝ) + N1 := by
    rw [l2, ← hA1]; simp [S6, hz]
  have t3 : S6 3 * (C6 (idx j b0 b1 b2) 3 + 2 * ((z 3 : ℤ) : ℝ)) =
      Real.sqrt 3 * (((M1 : ℝ) - N1) / 3) := by
    rw [l3, ← hB1]; simp [S6, hz]
  have t4 : S6 4 * (C6 (idx j b0 b1 b2) 4 + 2 * ((z 4 : ℤ) : ℝ)) = (M2 : ℝ) + N2 := by
    rw [l4, ← hA2]; simp [S6, hz]
  have t5 : S6 5 * (C6 (idx j b0 b1 b2) 5 + 2 * ((z 5 : ℤ) : ℝ)) =
      Real.sqrt 3 * (((M2 : ℝ) - N2) / 3) := by
    rw [l5, ← hB2]; simp [S6, hz]
  rw [EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  simp only [Real.dist_eq, sq_abs]
  rw [Fin.sum_univ_six, t0, t1, t2, t3, t4, t5]
  unfold hd at hs
  linarith

/-- The covering bound for the twenty-four classes. -/
theorem main6 (x : EuclideanSpace ℝ (Fin 6)) :
    ∃ a : Fin 24, ∃ z : Fin 6 → ℤ,
      dist x (WithLp.toLp 2 (fun i => S6 i * (C6 a i + 2 * (z i : ℝ)))) ≤ Real.sqrt (8 / 3) := by
  obtain ⟨a0, b0, c0, d0, e0, g0, p0, q0, r0, s0⟩ := plane (x 0) (x 1)
  obtain ⟨a1, b1, c1, d1, e1, g1, p1, q1, r1, s1⟩ := plane (x 2) (x 3)
  obtain ⟨a2, b2, c2, d2, e2, g2, p2, q2, r2, s2⟩ := plane (x 4) (x 5)
  by_cases k0 : hd (x 0) (x 1) a0 b0 + hd (x 2) (x 3) a1 b1 + hd (x 4) (x 5) a2 b2 ≤ 8 / 3
  · exact assemble x 0 a0 b0 a1 b1 a2 b2 (by simpa using p0) (by simpa using p1)
      (by simpa using p2) k0
  by_cases k1 : hd (x 0) (x 1) c0 d0 + hd (x 2) (x 3) c1 d1 + hd (x 4) (x 5) c2 d2 ≤ 8 / 3
  · exact assemble x 1 c0 d0 c1 d1 c2 d2 (by simpa using q0) (by simpa using q1)
      (by simpa using q2) k1
  · exact assemble x 2 e0 g0 e1 g1 e2 g2 (by simpa using r0) (by simpa using r1)
      (by simpa using r2) (by linarith)

end OMA.SpherePackE6Aux

theorem OMA.solution : OMA.R_wp_sphere_packing_R3_H3_R1.H1 := by
  intro x _
  exact OMA.SpherePackE6Aux.main6 x
