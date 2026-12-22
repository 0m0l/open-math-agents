import OMAReductions.R_oeis_a301303_R1

/-!
# A301303, the listed values

For each listed `n` the unique representation is found by a bounded search: every coordinate
is below 38 (`n ≤ 1367`) and the cube `m` in `x^2 + 23 y^2 = 2^k m^3` is below 40. The search
first filters the pairs `(x, y)` by the cube condition, so the kernel check is small.
For `4m` two distinct representations are exhibited.
-/

namespace OMA.A301303H1
open OMA.S_oeis_a301303

/-- The cube condition on `(x, y)`, with `k ≤ 2` and `m < 40`. -/
def good (x y : ℕ) : Bool :=
  (List.range 3).any fun k => (List.range 40).any fun m => decide (0 < m) && (x^2 + 23*y^2 == 2^k*m^3)

theorem good_of (x y k m : ℕ) (hk : k ≤ 2) (hm : 0 < m) (hn : x^2 + 23*y^2 ≤ 32808)
    (h : x^2 + 23*y^2 = 2^k*m^3) : good x y = true := by
  have hm40 : m < 40 := by
    by_contra hc
    push_neg at hc
    have h1 : 40^3 ≤ m^3 := Nat.pow_le_pow_left hc 3
    have h2 : m^3 ≤ 2^k*m^3 := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  simp only [good, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq]
  exact ⟨k, by omega, m, hm40, hm, h⟩

theorem fin (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod
    ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset ?_
  rintro ⟨x, y, z, w⟩ h
  simp only [Set.mem_setOf_eq, P] at h
  obtain ⟨hs, -⟩ := h
  have hx := Nat.le_self_pow two_ne_zero x
  have hy := Nat.le_self_pow two_ne_zero y
  have hz := Nat.le_self_pow two_ne_zero z
  have hw := Nat.le_self_pow two_ne_zero w
  simp only [Set.mem_prod, Set.mem_Iic]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The pairs `y ≤ x < 38` passing the cube condition. -/
def GP : List (ℕ × ℕ) := [(1, 0), (2, 0), (2, 1), (3, 1), (3, 3), (4, 0), (4, 2), (6, 2), (6, 6), (7, 3), (8, 0), (8, 4), (12, 4), (12, 12), (14, 6), (15, 3), (16, 0), (16, 8), (17, 5), (19, 4), (24, 8), (24, 24), (27, 0), (28, 12), (29, 1), (30, 6), (32, 0), (32, 16), (34, 10), (35, 31), (37, 6)]

/-- Row `x` of the cube filter: every `y ≤ x` passing `good` is listed in `GP`. -/
def chkG (x : ℕ) : Bool :=
  (List.range 38).all fun y => if y ≤ x ∧ good x y = true then decide ((x, y) ∈ GP) else true

theorem chkG_0 : (List.range' 0 13).all chkG = true := by decide +kernel
theorem chkG_13 : (List.range' 13 13).all chkG = true := by decide +kernel
theorem chkG_26 : (List.range' 26 12).all chkG = true := by decide +kernel

theorem gp_of (x y : ℕ) (hx : x < 38) (hy : y < 38) (hyx : y ≤ x) (hg : good x y = true) :
    (x, y) ∈ GP := by
  have hr : List.range 38 = List.range' 0 13 ++ List.range' 13 13 ++ List.range' 26 12 := by decide
  have h : (List.range 38).all chkG = true := by
    rw [hr]; simp only [List.all_append, chkG_0, chkG_13, chkG_26, Bool.and_self]
  rw [List.all_eq_true] at h
  have h1 := h x (List.mem_range.mpr hx)
  unfold chkG at h1
  rw [List.all_eq_true] at h1
  have h2 := h1 y (List.mem_range.mpr hy)
  rw [if_pos ⟨hyx, hg⟩] at h2
  exact of_decide_eq_true h2

/-- The bounded search over the listed pairs: every admissible tuple is `t`. -/
def chkU (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  GP.all fun p =>
    if p.1^2 + p.2^2 ≤ n then
      (List.range 38).all fun z => (List.range 38).all fun w =>
        if z ≤ w ∧ p.1^2 + p.2^2 + z^2 + w^2 = n then decide ((p.1, p.2, z, w) = t) else true
    else true

theorem uniq_of (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) (h : chkU n t = true) (x y z w : ℕ)
    (hx : x < 38) (hy : y < 38) (hyx : y ≤ x) (hg : good x y = true) (hz : z < 38) (hw : w < 38)
    (hzw : z ≤ w) (hs : x^2 + y^2 + z^2 + w^2 = n) : (x, y, z, w) = t := by
  unfold chkU at h
  rw [List.all_eq_true] at h
  have h2 := h (x, y) (gp_of x y hx hy hyx hg)
  have hle : x^2 + y^2 ≤ n := by omega
  simp only at h2
  rw [if_pos hle, List.all_eq_true] at h2
  have h3 := h2 z (List.mem_range.mpr hz)
  rw [List.all_eq_true] at h3
  have h4 := h3 w (List.mem_range.mpr hw)
  rw [if_pos ⟨hzw, hs⟩] at h4
  exact of_decide_eq_true h4

theorem one_of (n : ℕ) (hn : n ≤ 1367) (x0 y0 z0 w0 : ℕ) (hP : P n x0 y0 z0 w0)
    (hc : chkU n (x0, y0, z0, w0) = true) : a n = 1 := by
  unfold a
  rw [Set.ncard_eq_one]
  refine ⟨(x0, y0, z0, w0), Set.eq_singleton_iff_unique_mem.mpr ⟨hP, ?_⟩⟩
  rintro ⟨x, y, z, w⟩ h
  simp only [Set.mem_setOf_eq, P] at h
  obtain ⟨hs, hyx, hzw, k, m, hk, hm, he⟩ := h
  have hx : x < 38 := by nlinarith
  have hy : y < 38 := by nlinarith
  have hz : z < 38 := by nlinarith
  have hw : w < 38 := by nlinarith
  exact uniq_of n _ hc x y z w hx hy hyx (good_of x y k m hk hm (by nlinarith) he) hz hw hzw hs

theorem two_of (n : ℕ) (t1 t2 : ℕ × ℕ × ℕ × ℕ) (h1 : P n t1.1 t1.2.1 t1.2.2.1 t1.2.2.2)
    (h2 : P n t2.1 t2.2.1 t2.2.2.1 t2.2.2.2) (hne : t1 ≠ t2) : 1 < a n := by
  unfold a
  rw [Set.one_lt_ncard_iff (fin n)]
  exact ⟨t1, t2, h1, h2, hne⟩

theorem u1 : chkU 1 (1, 0, 0, 0) = true := by decide +kernel
theorem u2 : chkU 2 (1, 0, 0, 1) = true := by decide +kernel
theorem u4 : chkU 4 (2, 0, 0, 0) = true := by decide +kernel
theorem u3 : chkU 3 (1, 0, 1, 1) = true := by decide +kernel
theorem u7 : chkU 7 (2, 1, 1, 1) = true := by decide +kernel
theorem u115 : chkU 115 (3, 3, 4, 9) = true := by decide +kernel
theorem u151 : chkU 151 (2, 1, 5, 11) = true := by decide +kernel
theorem u219 : chkU 219 (1, 0, 7, 13) = true := by decide +kernel
theorem u267 : chkU 267 (3, 1, 1, 16) = true := by decide +kernel
theorem u1151 : chkU 1151 (7, 3, 2, 33) = true := by decide +kernel
theorem u1367 : chkU 1367 (17, 5, 18, 27) = true := by decide +kernel

end OMA.A301303H1

open OMA.A301303H1 OMA.S_oeis_a301303 in
theorem OMA.solution : OMA.R_oeis_a301303_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n hn
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact one_of 1 (by norm_num) 1 0 0 0 ⟨by norm_num, by norm_num, by norm_num, 0, 1, by norm_num, by norm_num, by norm_num⟩ u1
    · exact one_of 2 (by norm_num) 1 0 0 1 ⟨by norm_num, by norm_num, by norm_num, 0, 1, by norm_num, by norm_num, by norm_num⟩ u2
    · exact one_of 4 (by norm_num) 2 0 0 0 ⟨by norm_num, by norm_num, by norm_num, 2, 1, by norm_num, by norm_num, by norm_num⟩ u4
    · exact one_of 3 (by norm_num) 1 0 1 1 ⟨by norm_num, by norm_num, by norm_num, 0, 1, by norm_num, by norm_num, by norm_num⟩ u3
    · exact one_of 7 (by norm_num) 2 1 1 1 ⟨by norm_num, by norm_num, by norm_num, 0, 3, by norm_num, by norm_num, by norm_num⟩ u7
    · exact one_of 115 (by norm_num) 3 3 4 9 ⟨by norm_num, by norm_num, by norm_num, 0, 6, by norm_num, by norm_num, by norm_num⟩ u115
    · exact one_of 151 (by norm_num) 2 1 5 11 ⟨by norm_num, by norm_num, by norm_num, 0, 3, by norm_num, by norm_num, by norm_num⟩ u151
    · exact one_of 219 (by norm_num) 1 0 7 13 ⟨by norm_num, by norm_num, by norm_num, 0, 1, by norm_num, by norm_num, by norm_num⟩ u219
    · exact one_of 267 (by norm_num) 3 1 1 16 ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩ u267
    · exact one_of 1151 (by norm_num) 7 3 2 33 ⟨by norm_num, by norm_num, by norm_num, 2, 4, by norm_num, by norm_num, by norm_num⟩ u1151
    · exact one_of 1367 (by norm_num) 17 5 18 27 ⟨by norm_num, by norm_num, by norm_num, 2, 6, by norm_num, by norm_num, by norm_num⟩ u1367
  · intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact two_of _ (2, 0, 2, 2) (3, 1, 1, 1) ⟨by norm_num, by norm_num, by norm_num, 2, 1, by norm_num, by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩ (by decide)
    · exact two_of _ (3, 1, 3, 3) (3, 3, 1, 3) ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num, by norm_num, 0, 6, by norm_num, by norm_num, by norm_num⟩ (by decide)
    · exact two_of _ (3, 1, 3, 21) (3, 1, 15, 15) ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩ (by decide)
    · exact two_of _ (3, 3, 15, 19) (4, 2, 10, 22) ⟨by norm_num, by norm_num, by norm_num, 0, 6, by norm_num, by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num, by norm_num, 2, 3, by norm_num, by norm_num, by norm_num⟩ (by decide)
    · exact two_of _ (2, 0, 14, 26) (3, 1, 5, 29) ⟨by norm_num, by norm_num, by norm_num, 2, 1, by norm_num, by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩ (by decide)
    · exact two_of _ (3, 1, 23, 23) (6, 2, 2, 32) ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num, by norm_num, 1, 4, by norm_num, by norm_num, by norm_num⟩ (by decide)
    · exact two_of _ (3, 1, 25, 63) (3, 3, 19, 65) ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num, by norm_num, 0, 6, by norm_num, by norm_num, by norm_num⟩ (by decide)
    · exact two_of _ (3, 1, 47, 57) (3, 3, 11, 73) ⟨by norm_num, by norm_num, by norm_num, 2, 2, by norm_num, by norm_num, by norm_num⟩
        ⟨by norm_num, by norm_num, by norm_num, 0, 6, by norm_num, by norm_num, by norm_num⟩ (by decide)
