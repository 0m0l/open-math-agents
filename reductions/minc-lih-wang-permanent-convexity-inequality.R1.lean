import OMAStatements.S_minc_lih_wang_permanent_convexity_inequality

-- Reduction minc-lih-wang-permanent-convexity-inequality.R1 of the Lih-Wang half-segment
-- permanent convexity conjecture (Minc list, conjecture 34).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Source: K.-W. Lih and E. T. H. Wang, Congr. Numer. 36 (1982), 189-198; H. Minc, Linear and
-- Multilinear Algebra 21 (1987), conjecture 34; listed at https://yair-lavi.com/mincs-list/conjecture-34/
-- The target: for n ≥ 1, every real doubly stochastic n × n matrix A and 1/2 ≤ α ≤ 1,
-- per (α J + (1 - α) A) ≤ α per J + (1 - α) per A, where J has every entry 1/n.
--
-- What is proved here, with no gaps:
-- (a) n = 1: A = (1), so the segment is constant and equality holds.
-- (b) n = 2: A = [[a, 1 - a], [1 - a, a]] and the gap is 2 α (1 - α) (a - 1/2)^2 ≥ 0.
-- (c) n = 3 (first proved by Lih and Wang, 1982; the argument here is self-contained):
--     put E = A - J (zero line sums) and t = 1 - α ∈ [0, 1/2]. Then
--     per (J + t E) = 2/9 + t^2 |E|^2 / 6 + t^3 per E, so the gap equals
--     t (1 - t) (|E|^2 / 6 + (1 + t) per E). If per E ≥ 0 this is clearly ≥ 0; otherwise the
--     bracket is at least G = |E|^2 / 6 + (3/2) per E. Writing E i j = u (j - i) + v (i + j)
--     (indices mod 3, u and v summing to 0), u k is the mean of a broken diagonal of A minus
--     1/3, so u k ≥ -1/3, and likewise v m ≥ -1/3. A polynomial identity gives
--     G = h u + h v with h x = (x0^2 + x1^2 + x2^2) / 2 + 9 x0 x1 x2, and h x ≥ 0 on
--     x0 + x1 + x2 = 0, x k ≥ -1/3, by h x = (3/4) x0^2 (1 + 3 x0) + ((x1 - x2) / 2)^2 (1 - 9 x0)
--     taken at a coordinate x0 ≤ 0. Equality at α = 1/2 for A = (I + C) / 2, C a 3-cycle.
-- (d) the case split on n.
-- What is left: H1 (n = 4) and H2 (all n ≥ 5). For n = 4, T. H. Foregger (Linear and
-- Multilinear Algebra 23 (1988), 79-90) proved the inequality for 0.6217... ≤ α ≤ 1; the full
-- range α ∈ [1/2, 1] is reported on the Minc list page without a published reference. For n ≥ 5
-- the problem is listed as open (the page mentions 2026 preprints on n = 5 and an unrefereed
-- note on large n).

namespace OMA.R_minc_lih_wang_permanent_convexity_inequality_R1
open OMA.S_minc_lih_wang_permanent_convexity_inequality

/-- The case n = 4 of the conjecture (Foregger 1988 covers 0.6217... ≤ α ≤ 1). -/
def H1 : Prop := ∀ A : Matrix (Fin 4) (Fin 4) ℝ, IsDoublyStochastic A →
  ∀ α : ℝ, (1 / 2 : ℝ) ≤ α → α ≤ 1 →
    Matrix.permanent (α • J 4 + (1 - α) • A) ≤
      α * Matrix.permanent (J 4) + (1 - α) * Matrix.permanent A

/-- The open cases n ≥ 5 of the conjecture. -/
def H2 : Prop := ∀ n : ℕ, 5 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, IsDoublyStochastic A →
  ∀ α : ℝ, (1 / 2 : ℝ) ≤ α → α ≤ 1 →
    Matrix.permanent (α • J n + (1 - α) • A) ≤
      α * Matrix.permanent (J n) + (1 - α) * Matrix.permanent A

/-- The permanent of a 2 × 2 matrix. -/
theorem per_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.permanent = M 0 0 * M 1 1 + M 0 1 * M 1 0 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [Matrix.permanent, h, Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Fin.prod_univ_two, Equiv.Perm.one_apply]
  simp
  ring

/-- The permanent of a 3 × 3 matrix. -/
theorem per_three (M : Matrix (Fin 3) (Fin 3) ℝ) : M.permanent =
    M 0 0 * M 1 1 * M 2 2 + M 0 0 * M 1 2 * M 2 1 + M 0 1 * M 1 0 * M 2 2
    + M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 + M 0 2 * M 1 1 * M 2 0 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
        Equiv.swap 0 2 * Equiv.swap 1 2, Equiv.swap 0 2} := by decide
  rw [Matrix.permanent, h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [Fin.prod_univ_three, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
  simp [Equiv.swap_apply_def]
  ring

/-- The cubic h(x, y, z) = (x² + y² + z²) / 2 + 9xyz is nonnegative when x + y + z = 0 and
x, y, z ≥ -1/3. -/
theorem cubic_nonneg (x y z : ℝ) (hs : x + y + z = 0) (hx : -1 / 3 ≤ x) (hy : -1 / 3 ≤ y)
    (hz : -1 / 3 ≤ z) : 0 ≤ (x ^ 2 + y ^ 2 + z ^ 2) / 2 + 9 * (x * y * z) := by
  have key : ∀ p q r : ℝ, p + q + r = 0 → -1 / 3 ≤ p → p ≤ 0 →
      0 ≤ (p ^ 2 + q ^ 2 + r ^ 2) / 2 + 9 * (p * q * r) := by
    intro p q r hs hp hp0
    have hr : r = -p - q := by linarith
    subst hr
    have e : (p ^ 2 + q ^ 2 + (-p - q) ^ 2) / 2 + 9 * (p * q * (-p - q)) =
        3 / 4 * p ^ 2 * (1 + 3 * p) + ((q - (-p - q)) / 2) ^ 2 * (1 - 9 * p) := by ring
    rw [e]
    have h1 : 0 ≤ 3 / 4 * p ^ 2 * (1 + 3 * p) := by
      apply mul_nonneg
      · positivity
      · linarith
    have h2 : 0 ≤ ((q - (-p - q)) / 2) ^ 2 * (1 - 9 * p) := by
      apply mul_nonneg
      · positivity
      · linarith
    linarith
  rcases le_or_gt x 0 with h | h
  · exact key x y z hs hx h
  · rcases le_or_gt y 0 with h' | h'
    · have := key y z x (by linarith) hy h'
      linarith [show y * z * x = x * y * z by ring]
    · have := key z x y (by linarith) hz (by linarith)
      linarith [show z * x * y = x * y * z by ring]

/-- The case n = 3, for the nine entries of a doubly stochastic matrix. -/
theorem ineq_three (a b c d e f g h i α : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g) (hh : 0 ≤ h) (hi : 0 ≤ i)
    (r0 : a + b + c = 1) (r1 : d + e + f = 1) (r2 : g + h + i = 1)
    (c0 : a + d + g = 1) (c1 : b + e + h = 1) (c2 : c + f + i = 1)
    (hα1 : 1 / 2 ≤ α) (hα2 : α ≤ 1) :
    (α / 3 + (1 - α) * a) * (α / 3 + (1 - α) * e) * (α / 3 + (1 - α) * i)
      + (α / 3 + (1 - α) * a) * (α / 3 + (1 - α) * f) * (α / 3 + (1 - α) * h)
      + (α / 3 + (1 - α) * b) * (α / 3 + (1 - α) * d) * (α / 3 + (1 - α) * i)
      + (α / 3 + (1 - α) * b) * (α / 3 + (1 - α) * f) * (α / 3 + (1 - α) * g)
      + (α / 3 + (1 - α) * c) * (α / 3 + (1 - α) * d) * (α / 3 + (1 - α) * h)
      + (α / 3 + (1 - α) * c) * (α / 3 + (1 - α) * e) * (α / 3 + (1 - α) * g)
    ≤ α * (2 / 9) + (1 - α) * (a * e * i + a * f * h + b * d * i + b * f * g + c * d * h
      + c * e * g) := by
  have hc' : c = 1 - a - b := by linarith
  have hf' : f = 1 - d - e := by linarith
  have hg' : g = 1 - a - d := by linarith
  have hh' : h = 1 - b - e := by linarith
  have hi' : i = a + b + d + e - 1 := by linarith
  subst hc' hf' hg' hh' hi'
  -- S = |A - J|², P = per (A - J)
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (a - 1 / 3) ^ 2 + (b - 1 / 3) ^ 2 + (1 - a - b - 1 / 3) ^ 2
      + (d - 1 / 3) ^ 2 + (e - 1 / 3) ^ 2 + (1 - d - e - 1 / 3) ^ 2 + (1 - a - d - 1 / 3) ^ 2
      + (1 - b - e - 1 / 3) ^ 2 + (a + b + d + e - 1 - 1 / 3) ^ 2 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = (a - 1 / 3) * (e - 1 / 3) * (a + b + d + e - 1 - 1 / 3)
      + (a - 1 / 3) * (1 - d - e - 1 / 3) * (1 - b - e - 1 / 3)
      + (b - 1 / 3) * (d - 1 / 3) * (a + b + d + e - 1 - 1 / 3)
      + (b - 1 / 3) * (1 - d - e - 1 / 3) * (1 - a - d - 1 / 3)
      + (1 - a - b - 1 / 3) * (d - 1 / 3) * (1 - b - e - 1 / 3)
      + (1 - a - b - 1 / 3) * (e - 1 / 3) * (1 - a - d - 1 / 3) := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  -- the circulant part u and the anticirculant part v of A - J
  have hu := cubic_nonneg ((a + e + (a + b + d + e - 1)) / 3 - 1 / 3)
    ((b + (1 - d - e) + (1 - a - d)) / 3 - 1 / 3) ((1 - a - b + d + (1 - b - e)) / 3 - 1 / 3)
    (by ring) (by linarith) (by linarith) (by linarith)
  have hv := cubic_nonneg ((a + (1 - d - e) + (1 - b - e)) / 3 - 1 / 3)
    ((b + d + (a + b + d + e - 1)) / 3 - 1 / 3) ((1 - a - b + e + (1 - a - d)) / 3 - 1 / 3)
    (by ring) (by linarith) (by linarith) (by linarith)
  have hG : 0 ≤ S / 6 + 3 / 2 * P := by
    have e1 : S / 6 + 3 / 2 * P =
        ((((a + e + (a + b + d + e - 1)) / 3 - 1 / 3) ^ 2
          + ((b + (1 - d - e) + (1 - a - d)) / 3 - 1 / 3) ^ 2
          + ((1 - a - b + d + (1 - b - e)) / 3 - 1 / 3) ^ 2) / 2
          + 9 * (((a + e + (a + b + d + e - 1)) / 3 - 1 / 3)
            * ((b + (1 - d - e) + (1 - a - d)) / 3 - 1 / 3)
            * ((1 - a - b + d + (1 - b - e)) / 3 - 1 / 3)))
        + ((((a + (1 - d - e) + (1 - b - e)) / 3 - 1 / 3) ^ 2
          + ((b + d + (a + b + d + e - 1)) / 3 - 1 / 3) ^ 2
          + ((1 - a - b + e + (1 - a - d)) / 3 - 1 / 3) ^ 2) / 2
          + 9 * (((a + (1 - d - e) + (1 - b - e)) / 3 - 1 / 3)
            * ((b + d + (a + b + d + e - 1)) / 3 - 1 / 3)
            * ((1 - a - b + e + (1 - a - d)) / 3 - 1 / 3))) := by
      rw [hS, hP]
      ring
    rw [e1]
    exact add_nonneg hu hv
  -- the gap along the segment, with t = 1 - α
  have hgap : α * (2 / 9) + (1 - α) * (a * e * (a + b + d + e - 1)
      + a * (1 - d - e) * (1 - b - e) + b * d * (a + b + d + e - 1)
      + b * (1 - d - e) * (1 - a - d) + (1 - a - b) * d * (1 - b - e)
      + (1 - a - b) * e * (1 - a - d)) -
      ((α / 3 + (1 - α) * a) * (α / 3 + (1 - α) * e) * (α / 3 + (1 - α) * (a + b + d + e - 1))
      + (α / 3 + (1 - α) * a) * (α / 3 + (1 - α) * (1 - d - e))
        * (α / 3 + (1 - α) * (1 - b - e))
      + (α / 3 + (1 - α) * b) * (α / 3 + (1 - α) * d) * (α / 3 + (1 - α) * (a + b + d + e - 1))
      + (α / 3 + (1 - α) * b) * (α / 3 + (1 - α) * (1 - d - e))
        * (α / 3 + (1 - α) * (1 - a - d))
      + (α / 3 + (1 - α) * (1 - a - b)) * (α / 3 + (1 - α) * d)
        * (α / 3 + (1 - α) * (1 - b - e))
      + (α / 3 + (1 - α) * (1 - a - b)) * (α / 3 + (1 - α) * e)
        * (α / 3 + (1 - α) * (1 - a - d)))
      = (1 - α) * α * (S / 6 + (2 - α) * P) := by
    rw [hS, hP]
    ring
  have hB : 0 ≤ S / 6 + (2 - α) * P := by
    rcases le_or_gt 0 P with hP0 | hP0
    · have : 0 ≤ (2 - α) * P := mul_nonneg (by linarith) hP0
      linarith
    · have : 0 ≤ (1 / 2 - α) * P := mul_nonneg_of_nonpos_of_nonpos (by linarith) hP0.le
      have e2 : S / 6 + (2 - α) * P = (S / 6 + 3 / 2 * P) + (1 / 2 - α) * P := by ring
      linarith
  have hfin : 0 ≤ (1 - α) * α * (S / 6 + (2 - α) * P) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hB
  linarith

/-- The case n = 1: the segment is constant. -/
theorem case_one (A : Matrix (Fin 1) (Fin 1) ℝ) (hA : IsDoublyStochastic A) (α : ℝ) :
    Matrix.permanent (α • J 1 + (1 - α) • A) ≤
      α * Matrix.permanent (J 1) + (1 - α) * Matrix.permanent A := by
  have h0 : A 0 0 = 1 := by simpa using hA.2.1 0
  rw [Matrix.permanent_unique, Matrix.permanent_unique, Matrix.permanent_unique]
  simp [J, h0]

/-- The case n = 2: the permanent along the segment is a convex quadratic. -/
theorem case_two (A : Matrix (Fin 2) (Fin 2) ℝ) (hA : IsDoublyStochastic A) (α : ℝ)
    (hα1 : (1 / 2 : ℝ) ≤ α) (hα2 : α ≤ 1) :
    Matrix.permanent (α • J 2 + (1 - α) • A) ≤
      α * Matrix.permanent (J 2) + (1 - α) * Matrix.permanent A := by
  obtain ⟨-, hrow, hcol⟩ := hA
  have r0 := hrow 0
  have r1 := hrow 1
  have c0 := hcol 0
  have c1 := hcol 1
  simp only [Fin.sum_univ_two] at r0 r1 c0 c1
  have hJ : ∀ i j, J 2 i j = 1 / 2 := by
    intro i j
    simp [J]
  rw [per_two, per_two (J 2), per_two A]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ]
  have hb : A 0 1 = 1 - A 0 0 := by linarith
  have hc : A 1 0 = 1 - A 0 0 := by linarith
  have hd : A 1 1 = A 0 0 := by linarith
  rw [hb, hc, hd]
  have key : 0 ≤ α * (1 - α) * (A 0 0 - 1 / 2) ^ 2 :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  nlinarith [key]

/-- The case n = 3. -/
theorem case_three (A : Matrix (Fin 3) (Fin 3) ℝ) (hA : IsDoublyStochastic A) (α : ℝ)
    (hα1 : (1 / 2 : ℝ) ≤ α) (hα2 : α ≤ 1) :
    Matrix.permanent (α • J 3 + (1 - α) • A) ≤
      α * Matrix.permanent (J 3) + (1 - α) * Matrix.permanent A := by
  obtain ⟨hnn, hrow, hcol⟩ := hA
  have r0 := hrow 0
  have r1 := hrow 1
  have r2 := hrow 2
  have c0 := hcol 0
  have c1 := hcol 1
  have c2 := hcol 2
  simp only [Fin.sum_univ_three] at r0 r1 r2 c0 c1 c2
  have hJ : ∀ i j, J 3 i j = 1 / 3 := by
    intro i j
    simp [J]
  have key := ineq_three (A 0 0) (A 0 1) (A 0 2) (A 1 0) (A 1 1) (A 1 2) (A 2 0) (A 2 1)
    (A 2 2) α (hnn 0 0) (hnn 0 1) (hnn 0 2) (hnn 1 0) (hnn 1 1) (hnn 1 2) (hnn 2 0) (hnn 2 1)
    (hnn 2 2) r0 r1 r2 c0 c1 c2 hα1 hα2
  rw [per_three, per_three (J 3), per_three A]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ]
  linarith [key]

theorem main : H1 → H2 → type_of% @OMA.S_minc_lih_wang_permanent_convexity_inequality.main := by
  intro h1 h2 n hn A hA α hα1 hα2
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | rfl | h5
  · exact case_one A hA α
  · exact case_two A hA α hα1 hα2
  · exact case_three A hA α hα1 hα2
  · exact h1 A hA α hα1 hα2
  · exact h2 n h5 A hA α hα1 hα2

end OMA.R_minc_lih_wang_permanent_convexity_inequality_R1
