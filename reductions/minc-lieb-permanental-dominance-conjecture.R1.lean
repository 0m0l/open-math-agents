import OMAStatements.S_minc_lieb_permanental_dominance_conjecture

-- Reduction minc-lieb-permanental-dominance-conjecture.R1 of Lieb's permanental dominance
-- conjecture (Minc list, conjecture 42).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Source: E. H. Lieb, Proofs of some conjectures on permanents, J. Math. Mech. 16 (1966), 127-134;
-- H. Minc, Permanents (Addison-Wesley, 1978), conjecture 42; problem page
-- https://lefttosolve.com/p/minc-lieb-permanental-dominance-conjecture
-- The target: for n ≥ 1, a subgroup G of the symmetric group on Fin n, a nonzero
-- finite-dimensional complex representation ρ of G with character χ, and a hermitian positive
-- semidefinite A, Re (χ e · per A) ≥ Re (Σ over σ in G of χ σ · Π i, A i (σ i)).
--
-- What is proved here, with no gaps, for every subgroup and every representation (reducible ones
-- included, without splitting into irreducibles):
-- (a) n = 1: both sides equal (dim V) · A 0 0.
-- (b) n = 2: ρ σ is an involution, so (1 + ρ σ) / 2 is idempotent and Re χ σ ≤ dim V; both
--     products along permutations are nonnegative reals.
-- (c) n = 3 (known on paper: Bapat and Sunder; Tabata). Write d = dim V, c = (0 1 2), p the
--     product along c (the product along c c is its conjugate), and P1, P2, P3 the products along
--     the three transpositions (nonnegative reals). The difference of the two sides is
--     Σ over transpositions t of (d - Re chi t) P_t + Re ((d - chi c) p + (d - chi (c c)) conj p),
--     where chi is χ on G and 0 off G.
--     If c is in G, S = ρ c has S S S = 1, so with ω a primitive cube root of unity the three maps
--     (1 + z S + z z S S) / 3 for z = 1, ω, conj ω are idempotent; their traces are natural numbers
--     r0, r1, r2 with d = r0 + r1 + r2 and the 3-cycle part equal to
--     r1 (3 Re p - √3 Im p) + r2 (3 Re p + √3 Im p). For a transposition t in G, ρ t commutes with
--     (1 + S + S S) / 3, the product with (1 - ρ t) / 2 is idempotent, and the other two
--     transpositions are conjugate to t inside G, which gives Re χ t ≤ r0, so every coefficient
--     d - Re chi t is at least r1 + r2.
--     If c is not in G, at most one transposition lies in G, and the 3-cycle part is 2 d Re p.
--     The matrix inequalities used, for 3 by 3 hermitian positive semidefinite A, are
--     P_a + P_b + 2 Re p ≥ 0 for any two transpositions, and P1 + P2 + P3 + 3 Re p ± √3 Im p ≥ 0.
--     The second comes from P1 + P2 + P3 ≥ 3 |p|, from the AM-GM bound
--     (P1 + P2 + P3) ^ 3 ≥ 27 · A 0 0 · A 1 1 · A 2 2 · |p| ^ 2, and from det A ≥ 0.
-- (d) the case split on n.
-- What is left: H1 (n = 4) and H2 (all n ≥ 5), each for every subgroup and every representation.
-- A 2026 preprint (S. Zeng, arXiv 2608.21749) states a proof of the order-four case for
-- irreducible characters; it is not used here. The general conjecture is listed as open on the
-- problem page.

namespace OMA.R_minc_lieb_permanental_dominance_conjecture_R1
open OMA.S_minc_lieb_permanental_dominance_conjecture
open scoped ComplexOrder

/-- The case n = 4 of the conjecture. -/
def H1 : Prop :=
  ∀ (G : Subgroup (Equiv.Perm (Fin 4))) [Fintype ↥G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (A : Matrix (Fin 4) (Fin 4) ℂ),
    IsHermitianPSD A →
    (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
      (generalizedMatrixFunction G (reprChar V ρ) A).re

/-- The open cases n ≥ 5 of the conjecture. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))) [Fintype ↥G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (A : Matrix (Fin n) (Fin n) ℂ),
    IsHermitianPSD A →
    (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
      (generalizedMatrixFunction G (reprChar V ρ) A).re

/-- The trace of an involution has real part at most the dimension. -/
theorem trace_involution_re_le {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (hT : T * T = 1) :
    (LinearMap.trace ℂ V T).re ≤ (Module.finrank ℂ V : ℝ) := by
  have hsq : (1 + T) * (1 + T) = (2 : ℂ) • (1 + T) := by
    rw [add_mul, mul_add, mul_add, hT]
    simp only [one_mul, mul_one]
    rw [smul_add, two_smul, two_smul]
    abel
  have hidem : IsIdempotentElem ((1 / 2 : ℂ) • (1 + T)) := by
    unfold IsIdempotentElem
    rw [smul_mul_smul_comm, hsq, smul_smul]
    norm_num
  have htr := ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hidem).trace
  have hle := Submodule.finrank_le (LinearMap.range ((1 / 2 : ℂ) • (1 + T)))
  rw [map_smul, map_add, LinearMap.trace_one] at htr
  have hT' : LinearMap.trace ℂ V T =
      2 * (Module.finrank ℂ (LinearMap.range ((1 / 2 : ℂ) • (1 + T))) : ℂ) -
        (Module.finrank ℂ V : ℂ) := by
    rw [← htr, smul_eq_mul]
    ring
  rw [hT']
  simp only [Complex.sub_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
  norm_num
  have hle2 : 2 * Module.finrank ℂ (LinearMap.range ((1 / 2 : ℂ) • (1 + T))) ≤
      Module.finrank ℂ V + Module.finrank ℂ V := by omega
  exact_mod_cast hle2

/-- For n = 2 every product along a permutation is a nonnegative real number. -/
theorem prod_two_real (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsHermitianPSD A)
    (σ : Equiv.Perm (Fin 2)) :
    (∏ i : Fin 2, A i (σ i)) = (((∏ i : Fin 2, A i (σ i))).re : ℂ) ∧
      0 ≤ (∏ i : Fin 2, A i (σ i)).re := by
  obtain ⟨hH, hP⟩ := hA
  have hdiag : ∀ i : Fin 2, (A i i).im = 0 := by
    intro i
    have h := hH.apply i i
    have h2 := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  have hpos : ∀ i : Fin 2, 0 ≤ (A i i).re := by
    intro i
    have h := hP (Pi.single i 1)
    fin_cases i <;> simpa [dotProduct, Fin.sum_univ_two, Matrix.mulVec] using h
  have h10 : A 1 0 = star (A 0 1) := (hH.apply 1 0).symm
  have hσ : σ = 1 ∨ σ = Equiv.swap 0 1 := by
    revert σ
    decide
  rcases hσ with rfl | rfl
  · simp only [Fin.prod_univ_two, Equiv.Perm.one_apply]
    refine ⟨?_, ?_⟩
    · apply Complex.ext
      · simp
      · simp [Complex.mul_im, hdiag 0, hdiag 1]
    · simp only [Complex.mul_re, hdiag 0, hdiag 1, mul_zero, sub_zero]
      exact mul_nonneg (hpos 0) (hpos 1)
  · simp only [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right, h10]
    rw [Complex.star_def, Complex.mul_conj]
    refine ⟨?_, ?_⟩
    · simp
    · simp only [Complex.ofReal_re]
      exact Complex.normSq_nonneg _

/-- The conjecture for n = 2. -/
theorem case_two (G : Subgroup (Equiv.Perm (Fin 2))) [Fintype ↥G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : IsHermitianPSD A) :
    (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
      (generalizedMatrixFunction G (reprChar V ρ) A).re := by
  set f : Equiv.Perm (Fin 2) → ℝ := fun τ => (∏ i : Fin 2, A i (τ i)).re with hf
  set d : ℝ := (Module.finrank ℂ V : ℝ) with hd
  have hinv : ∀ σ : G, ρ σ * ρ σ = 1 := by
    intro σ
    have hσσ : σ * σ = 1 := by
      apply Subtype.ext
      have : ∀ τ : Equiv.Perm (Fin 2), τ * τ = 1 := by decide
      exact this σ.val
    rw [← map_mul, hσσ, map_one]
  have hchi : ∀ σ : G, (reprChar V ρ σ).re ≤ d := fun σ =>
    trace_involution_re_le (ρ σ) (hinv σ)
  have hterm : ∀ σ : G,
      (reprChar V ρ σ * ∏ i : Fin 2, A i (σ.val i)).re ≤ d * f σ.val := by
    intro σ
    obtain ⟨heq, hnn⟩ := prod_two_real A hA σ.val
    rw [heq, Complex.re_mul_ofReal]
    exact mul_le_mul_of_nonneg_right (hchi σ) hnn
  have hnn : ∀ τ : Equiv.Perm (Fin 2), 0 ≤ d * f τ := fun τ =>
    mul_nonneg (Nat.cast_nonneg _) (prod_two_real A hA τ).2
  have hsub : ∑ σ : G, d * f σ.val ≤ ∑ τ : Equiv.Perm (Fin 2), d * f τ := by
    classical
    rw [← Finset.sum_subtype (Finset.univ.filter (fun τ => τ ∈ G))
      (fun τ => by simp) (fun τ => d * f τ)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun τ _ _ => hnn τ)
  have hlhs : (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re = ∑ τ : Equiv.Perm (Fin 2), d * f τ := by
    rw [map_one, LinearMap.trace_one, perC, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    simp [hf, hd, Complex.mul_re]
  rw [ge_iff_le, hlhs, generalizedMatrixFunction, Complex.re_sum]
  exact (Finset.sum_le_sum (fun σ _ => hterm σ)).trans hsub

/-- The conjecture for n = 1. -/
theorem case_one (G : Subgroup (Equiv.Perm (Fin 1))) [Fintype ↥G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Matrix (Fin 1) (Fin 1) ℂ) :
    (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
      (generalizedMatrixFunction G (reprChar V ρ) A).re := by
  have hG : ∀ σ : G, σ = 1 := fun σ => Subtype.ext (Subsingleton.elim _ _)
  have hP : ∀ τ : Equiv.Perm (Fin 1), τ = 1 := fun τ => Subsingleton.elim _ _
  rw [generalizedMatrixFunction, perC, Finset.sum_eq_single (1 : G) (fun b _ hb => absurd (hG b) hb)
    (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (1 : Equiv.Perm (Fin 1)) (fun b _ hb => absurd (hP b) hb)
    (fun h => absurd (Finset.mem_univ _) h)]
  simp [reprChar]

/-- Entrywise consequences of positive semidefiniteness for a 3 by 3 matrix: hermitian
symmetry, real nonnegative diagonal, the 2 by 2 minors and the determinant. -/
theorem psd3 (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsHermitianPSD A) :
    A 1 0 = star (A 0 1) ∧ A 2 0 = star (A 0 2) ∧ A 2 1 = star (A 1 2) ∧
    (A 0 0).im = 0 ∧ (A 1 1).im = 0 ∧ (A 2 2).im = 0 ∧
    0 ≤ (A 0 0).re ∧ 0 ≤ (A 1 1).re ∧ 0 ≤ (A 2 2).re ∧
    Complex.normSq (A 0 1) ≤ (A 0 0).re * (A 1 1).re ∧
    Complex.normSq (A 0 2) ≤ (A 0 0).re * (A 2 2).re ∧
    Complex.normSq (A 1 2) ≤ (A 1 1).re * (A 2 2).re ∧
    0 ≤ (A 0 0).re * (A 1 1).re * (A 2 2).re - ((A 2 2).re * Complex.normSq (A 0 1) +
      (A 0 0).re * Complex.normSq (A 1 2) + (A 1 1).re * Complex.normSq (A 0 2)) +
      2 * (A 0 1 * A 1 2 * star (A 0 2)).re := by
  obtain ⟨hH, hQ⟩ := hA
  have hP : A.PosSemidef := Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH (fun x =>
    Complex.nonneg_iff.mpr ⟨hQ x, by simpa using (hH.im_star_dotProduct_mulVec_self x).symm⟩)
  have hdiag : ∀ i, (A i i).im = 0 := by
    intro i
    have h2 := congrArg Complex.im (hH.apply i i)
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  have hpos : ∀ i, 0 ≤ (A i i).re := by
    intro i
    have h := hQ (Pi.single i 1)
    fin_cases i <;> simpa [dotProduct, Fin.sum_univ_three, Matrix.mulVec] using h
  have h10 : A 1 0 = star (A 0 1) := (hH.apply 1 0).symm
  have h20 : A 2 0 = star (A 0 2) := (hH.apply 2 0).symm
  have h21 : A 2 1 = star (A 1 2) := (hH.apply 2 1).symm
  have hminor : ∀ i j : Fin 3, Complex.normSq (A i j) ≤ (A i i).re * (A j j).re := by
    intro i j
    have h := Complex.nonneg_iff.mp ((hP.submatrix ![i, j]).det_nonneg)
    have hji : A j i = star (A i j) := (hH.apply j i).symm
    rw [Matrix.det_fin_two] at h
    simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hji,
      Complex.sub_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      hdiag i, hdiag j] at h
    rw [Complex.normSq_apply]
    nlinarith [h.1]
  have hdet := (Complex.nonneg_iff.mp hP.det_nonneg).1
  rw [Matrix.det_fin_three, h10, h20, h21] at hdet
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, hdiag 0, hdiag 1, hdiag 2] at hdet
  refine ⟨h10, h20, h21, hdiag 0, hdiag 1, hdiag 2, hpos 0, hpos 1, hpos 2, hminor 0 1,
    hminor 0 2, hminor 1 2, ?_⟩
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im]
  linear_combination hdet

/-- AM-GM for three nonnegative reals, in cubed form. -/
theorem amgm3 (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - b)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (b - c)),
    mul_nonneg (add_nonneg (add_nonneg ha hb) hc) (sq_nonneg (a - c)),
    mul_nonneg ha (sq_nonneg (b - c)), mul_nonneg hb (sq_nonneg (a - c)),
    mul_nonneg hc (sq_nonneg (a - b))]

/-- Two-term AM-GM: 2 m ≤ c X + a Y when m ^ 2 = X Y Z and Z ≤ a c. -/
theorem pair_bound (a c X Y Z m : ℝ) (ha : 0 ≤ a) (hc : 0 ≤ c) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    (hZ : Z ≤ a * c) (hm : 0 ≤ m) (hm2 : m ^ 2 = X * Y * Z) :
    2 * m ≤ c * X + a * Y := by
  have h1 : (2 * m) ^ 2 ≤ (c * X + a * Y) ^ 2 := by
    nlinarith [sq_nonneg (c * X - a * Y), mul_nonneg hX hY, mul_le_mul_of_nonneg_left hZ (mul_nonneg hX hY)]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp h1

/-- The real inequality behind the 3-cycle terms: P + 3 R - s I ≥ 0, with s = √3. -/
theorem key_real (α β γ X Y Z R I m s : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hXl : X ≤ α * β) (hYl : Y ≤ β * γ) (hZl : Z ≤ α * γ)
    (hm : 0 ≤ m) (hm2 : m ^ 2 = X * Y * Z) (hRI : R ^ 2 + I ^ 2 = m ^ 2)
    (hdet : 0 ≤ α * β * γ - (γ * X + α * Y + β * Z) + 2 * R)
    (hs : 0 ≤ s) (hs2 : s ^ 2 = 3) :
    0 ≤ γ * X + α * Y + β * Z + 3 * R - s * I := by
  set P := γ * X + α * Y + β * Z with hP
  have e1 := pair_bound α γ X Y Z m hα hγ hX hY hZl hm hm2
  have e2 := pair_bound α β Z Y X m hα hβ hZ hY hXl hm (by rw [hm2]; ring)
  have e3 := pair_bound β γ X Z Y m hβ hγ hX hZ (by linarith) hm (by rw [hm2]; ring)
  have hP3 : 3 * m ≤ P := by linarith
  have hRm : R ^ 2 ≤ m ^ 2 := by nlinarith [sq_nonneg I]
  have hRm' : -m ≤ R := by nlinarith [abs_le_of_sq_le_sq hRm hm, neg_abs_le R]
  have hIm : |I| ≤ m := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg R]) hm
  have hs2' : s ≤ 2 := by nlinarith
  rcases le_or_gt 0 (2 * R + m) with hc | hc
  · have hQ : 0 ≤ P + 3 * R := by linarith
    have hsq : (s * I) ^ 2 ≤ (P + 3 * R) ^ 2 := by
      have : (3 * m + 3 * R) ^ 2 ≤ (P + 3 * R) ^ 2 := by nlinarith
      have h2 : (s * I) ^ 2 = 3 * (m ^ 2 - R ^ 2) := by rw [mul_pow, hs2]; linarith
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ m + R) hc]
    have := (abs_le_of_sq_le_sq hsq hQ)
    linarith [le_abs_self (s * I)]
  · have hmpos : 0 < m := by linarith
    have hamgm := amgm3 (γ * X) (α * Y) (β * Z) (by positivity) (by positivity) (by positivity)
    have hcube : 27 * (m ^ 2 * (P - 2 * R)) ≤ P ^ 3 := by
      have : γ * X * (α * Y) * (β * Z) = (α * β * γ) * m ^ 2 := by rw [hm2]; ring
      rw [this] at hamgm
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : P - 2 * R ≤ α * β * γ) (sq_nonneg m)]
    have hP5 : 5 * m ≤ P := by
      by_contra hcon
      replace hcon := lt_of_not_ge hcon
      have hP0 : 0 < P := by linarith
      have : P ^ 2 < 25 * m ^ 2 := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right this hP0]
    have : s * I ≤ 2 * m := by
      have := le_abs_self I
      nlinarith [abs_nonneg I]
    linarith
/-- The matrix inequalities used for n = 3, in terms of the entries of A. -/
theorem psd_real (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsHermitianPSD A) :
    0 ≤ (A 2 2).re * Complex.normSq (A 0 1) ∧ 0 ≤ (A 1 1).re * Complex.normSq (A 0 2) ∧
    0 ≤ (A 0 0).re * Complex.normSq (A 1 2) ∧
    0 ≤ (A 2 2).re * Complex.normSq (A 0 1) + (A 1 1).re * Complex.normSq (A 0 2) +
      2 * (A 0 1 * A 1 2 * star (A 0 2)).re ∧
    0 ≤ (A 2 2).re * Complex.normSq (A 0 1) + (A 0 0).re * Complex.normSq (A 1 2) +
      2 * (A 0 1 * A 1 2 * star (A 0 2)).re ∧
    0 ≤ (A 1 1).re * Complex.normSq (A 0 2) + (A 0 0).re * Complex.normSq (A 1 2) +
      2 * (A 0 1 * A 1 2 * star (A 0 2)).re ∧
    0 ≤ (A 2 2).re * Complex.normSq (A 0 1) + (A 1 1).re * Complex.normSq (A 0 2) +
      (A 0 0).re * Complex.normSq (A 1 2) + 3 * (A 0 1 * A 1 2 * star (A 0 2)).re -
      Real.sqrt 3 * (A 0 1 * A 1 2 * star (A 0 2)).im ∧
    0 ≤ (A 2 2).re * Complex.normSq (A 0 1) + (A 1 1).re * Complex.normSq (A 0 2) +
      (A 0 0).re * Complex.normSq (A 1 2) + 3 * (A 0 1 * A 1 2 * star (A 0 2)).re -
      Real.sqrt 3 * (-(A 0 1 * A 1 2 * star (A 0 2)).im) := by
  obtain ⟨-, -, -, -, -, -, hα, hβ, hγ, hX, hZ, hY, hdet⟩ := psd3 A hA
  set p := A 0 1 * A 1 2 * star (A 0 2) with hp
  have hX0 := Complex.normSq_nonneg (A 0 1)
  have hY0 := Complex.normSq_nonneg (A 1 2)
  have hZ0 := Complex.normSq_nonneg (A 0 2)
  have hXYZ : 0 ≤ Complex.normSq (A 0 1) * Complex.normSq (A 1 2) * Complex.normSq (A 0 2) := by
    positivity
  set m := Real.sqrt (Complex.normSq (A 0 1) * Complex.normSq (A 1 2) *
    Complex.normSq (A 0 2)) with hm
  have hm0 : 0 ≤ m := Real.sqrt_nonneg _
  have hm2 : m ^ 2 = Complex.normSq (A 0 1) * Complex.normSq (A 1 2) * Complex.normSq (A 0 2) :=
    Real.sq_sqrt hXYZ
  have hRI : p.re ^ 2 + p.im ^ 2 = m ^ 2 := by
    have hn : Complex.normSq p =
        Complex.normSq (A 0 1) * Complex.normSq (A 1 2) * Complex.normSq (A 0 2) := by
      rw [hp, Complex.normSq_mul, Complex.normSq_mul, Complex.star_def, Complex.normSq_conj]
    rw [hm2, ← hn, Complex.normSq_apply]
    ring
  have hRI' : p.re ^ 2 + (-p.im) ^ 2 = m ^ 2 := by rw [neg_sq]; exact hRI
  have hs2 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg _
  have e1 := pair_bound (A 0 0).re (A 2 2).re (Complex.normSq (A 0 1)) (Complex.normSq (A 1 2))
    (Complex.normSq (A 0 2)) m hα hγ hX0 hY0 hZ hm0 hm2
  have e2 := pair_bound (A 0 0).re (A 1 1).re (Complex.normSq (A 0 2)) (Complex.normSq (A 1 2))
    (Complex.normSq (A 0 1)) m hα hβ hZ0 hY0 hX hm0 (by rw [hm2]; ring)
  have e3 := pair_bound (A 1 1).re (A 2 2).re (Complex.normSq (A 0 1)) (Complex.normSq (A 0 2))
    (Complex.normSq (A 1 2)) m hβ hγ hX0 hZ0 hY hm0 (by rw [hm2]; ring)
  have hRm : -m ≤ p.re := by
    nlinarith [abs_le_of_sq_le_sq (by nlinarith [sq_nonneg p.im] : p.re ^ 2 ≤ m ^ 2) hm0,
      neg_abs_le p.re]
  have k1 := key_real (A 0 0).re (A 1 1).re (A 2 2).re (Complex.normSq (A 0 1))
    (Complex.normSq (A 1 2)) (Complex.normSq (A 0 2)) p.re p.im m (Real.sqrt 3) hα hβ hγ hX0 hY0
    hZ0 hX hY hZ hm0 hm2 hRI hdet hs0 hs2
  have k2 := key_real (A 0 0).re (A 1 1).re (A 2 2).re (Complex.normSq (A 0 1))
    (Complex.normSq (A 1 2)) (Complex.normSq (A 0 2)) p.re (-p.im) m (Real.sqrt 3) hα hβ hγ hX0
    hY0 hZ0 hX hY hZ hm0 hm2 hRI' hdet hs0 hs2
  refine ⟨mul_nonneg hγ hX0, mul_nonneg hβ hZ0, mul_nonneg hα hY0, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩
/-- The trace of an idempotent map is a natural number. -/
theorem trace_idem_nat {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (P : V →ₗ[ℂ] V) (hP : IsIdempotentElem P) : ∃ k : ℕ, LinearMap.trace ℂ V P = k :=
  ⟨_, ((LinearMap.isProj_range_iff_isIdempotentElem _).mpr hP).trace⟩

/-- If U U U = 1 then (1 + U + U U) / 3 is idempotent. -/
theorem idem_three {V : Type} [AddCommGroup V] [Module ℂ V]
    (U : V →ₗ[ℂ] V) (hU : U * U * U = 1) :
    IsIdempotentElem ((1 / 3 : ℂ) • (1 + U + U * U)) := by
  have hsq : (1 + U + U * U) * (1 + U + U * U) =
      (1 + U + U * U) + (1 + U + U * U) + (1 + U + U * U) + (U * U * U - 1) * (U + 1 + 1) := by
    noncomm_ring
  rw [hU, sub_self, zero_mul, add_zero] at hsq
  unfold IsIdempotentElem
  rw [smul_mul_smul_comm, hsq]
  rw [show (1 + U + U * U) + (1 + U + U * U) + (1 + U + U * U) = (3 : ℂ) • (1 + U + U * U) by
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
  rw [smul_smul]
  norm_num

/-- If U U U = 1 then the trace of 1 + U + U U is 3 times a natural number. -/
theorem trace_three {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (U : V →ₗ[ℂ] V) (hU : U * U * U = 1) :
    ∃ k : ℕ, LinearMap.trace ℂ V (1 + U + U * U) = 3 * k := by
  obtain ⟨k, hk⟩ := trace_idem_nat _ (idem_three U hU)
  refine ⟨k, ?_⟩
  rw [map_smul, smul_eq_mul] at hk
  rw [← hk]
  ring

/-- Characters are constant on conjugacy classes. -/
theorem trace_conj {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (g h : G) :
    LinearMap.trace ℂ V (ρ (g * h * g⁻¹)) = LinearMap.trace ℂ V (ρ h) := by
  rw [map_mul, LinearMap.trace_mul_comm, ← map_mul, inv_mul_cancel_left]

/-- If T T = 1 then (1 - T) / 2 is idempotent. -/
theorem idem_half {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : V →ₗ[ℂ] V) (hT : T * T = 1) : IsIdempotentElem ((1 / 2 : ℂ) • (1 - T)) := by
  have hsq : (1 - T) * (1 - T) = (2 : ℂ) • (1 - T) := by
    rw [show (1 - T) * (1 - T) = 1 - T - T + T * T by noncomm_ring, hT,
      show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    abel
  unfold IsIdempotentElem
  rw [smul_mul_smul_comm, hsq, smul_smul]
  norm_num

/-- For a transposition t and a 3-cycle c in G, Re χ t is at most the dimension of the space
fixed by ρ c. -/
theorem trans_bound {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) (cg tg : G) (hc3 : cg * cg * cg = 1)
    (ht2 : tg * tg = 1) (htc : tg * cg = cg * cg * tg) (htc2 : tg * (cg * cg) = cg * tg)
    (hi1 : cg * tg = cg * cg * tg * (cg * cg)⁻¹) (hi2 : cg * cg * tg = cg * tg * cg⁻¹)
    (r0 : ℕ) (h0 : LinearMap.trace ℂ V (1 + ρ cg + ρ cg * ρ cg) = 3 * r0) :
    (LinearMap.trace ℂ V (ρ tg)).re ≤ r0 := by
  have hS : ρ cg * ρ cg * ρ cg = 1 := by rw [← map_mul, ← map_mul, hc3, map_one]
  have hT : ρ tg * ρ tg = 1 := by rw [← map_mul, ht2, map_one]
  have hTS : ρ tg * ρ cg = ρ cg * ρ cg * ρ tg := by rw [← map_mul, ← map_mul, ← map_mul, htc]
  have hTSS : ρ tg * (ρ cg * ρ cg) = ρ cg * ρ tg := by
    rw [← map_mul, ← map_mul, ← map_mul, htc2]
  have hX : Commute (1 + ρ cg + ρ cg * ρ cg) (1 - ρ tg) := by
    unfold Commute SemiconjBy
    calc (1 + ρ cg + ρ cg * ρ cg) * (1 - ρ tg)
        = 1 + ρ cg + ρ cg * ρ cg - ρ tg - ρ cg * ρ tg - ρ cg * ρ cg * ρ tg := by noncomm_ring
      _ = 1 + ρ cg + ρ cg * ρ cg - ρ tg - ρ tg * (ρ cg * ρ cg) - ρ tg * ρ cg := by
          rw [← hTS, ← hTSS]
      _ = (1 - ρ tg) * (1 + ρ cg + ρ cg * ρ cg) := by noncomm_ring
  have hEF := IsIdempotentElem.mul_of_commute
    ((hX.smul_left (1 / 3 : ℂ)).smul_right (1 / 2 : ℂ)) (idem_three _ hS) (idem_half _ hT)
  obtain ⟨k, hk⟩ := trace_idem_nat _ hEF
  have hexp : (1 / 3 : ℂ) • (1 + ρ cg + ρ cg * ρ cg) * (1 / 2 : ℂ) • (1 - ρ tg) =
      (1 / 6 : ℂ) • ((1 + ρ cg + ρ cg * ρ cg) - ρ tg - ρ (cg * tg) - ρ (cg * cg * tg)) := by
    rw [smul_mul_smul_comm, map_mul, map_mul, map_mul,
      show (1 + ρ cg + ρ cg * ρ cg) * (1 - ρ tg) =
        (1 + ρ cg + ρ cg * ρ cg) - ρ tg - ρ cg * ρ tg - ρ cg * ρ cg * ρ tg by noncomm_ring]
    norm_num
  have e1 : LinearMap.trace ℂ V (ρ (cg * tg)) = LinearMap.trace ℂ V (ρ tg) := by
    rw [hi1, trace_conj]
  have e2 : LinearMap.trace ℂ V (ρ (cg * cg * tg)) = LinearMap.trace ℂ V (ρ tg) := by
    rw [hi2, trace_conj]
  rw [hexp, map_smul, map_sub, map_sub, map_sub, h0, e1, e2, smul_eq_mul] at hk
  have hre := congrArg Complex.re hk
  simp only [Complex.mul_re, Complex.sub_re, Complex.natCast_re, Complex.natCast_im,
    Complex.mul_im, Complex.sub_im] at hre
  norm_num at hre
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- Scaling a map of order three by a cube root of unity keeps its order three. -/
theorem cube_smul {V : Type} [AddCommGroup V] [Module ℂ V] (S : V →ₗ[ℂ] V) (z : ℂ)
    (hS : S * S * S = 1) (hz : z * z * z = 1) : (z • S) * (z • S) * (z • S) = 1 := by
  rw [smul_mul_smul_comm, smul_mul_smul_comm, hS, hz, one_smul]

/-- Character values on a 3-cycle: the eigenvalue multiplicities r0, r1, r2 and the resulting
formula for the 3-cycle part of the difference. -/
theorem cycle_decomp {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (S : V →ₗ[ℂ] V) (hS : S * S * S = 1) (s : ℝ) (hs2 : s ^ 2 = 3) :
    ∃ r0 r1 r2 : ℕ, LinearMap.trace ℂ V (1 + S + S * S) = 3 * r0 ∧
      (Module.finrank ℂ V : ℝ) = r0 + r1 + r2 ∧
      ∀ p : ℂ, (((Module.finrank ℂ V : ℂ) - LinearMap.trace ℂ V S) * p +
        ((Module.finrank ℂ V : ℂ) - LinearMap.trace ℂ V (S * S)) * star p).re =
        r1 * (3 * p.re - s * p.im) + r2 * (3 * p.re + s * p.im) := by
  obtain ⟨r0, h0⟩ := trace_three S hS
  have hw : (⟨-1 / 2, s / 2⟩ : ℂ) * ⟨-1 / 2, s / 2⟩ * ⟨-1 / 2, s / 2⟩ = 1 := by
    apply Complex.ext
    · simp
      linear_combination (3 / 8) * hs2
    · simp
      linear_combination (-s / 8) * hs2
  have hw' : (⟨-1 / 2, -s / 2⟩ : ℂ) * ⟨-1 / 2, -s / 2⟩ * ⟨-1 / 2, -s / 2⟩ = 1 := by
    apply Complex.ext
    · simp
      linear_combination (3 / 8) * hs2
    · simp
      linear_combination (s / 8) * hs2
  obtain ⟨r1, h1⟩ := trace_three _ (cube_smul S _ hS hw)
  obtain ⟨r2, h2⟩ := trace_three _ (cube_smul S _ hS hw')
  refine ⟨r0, r1, r2, h0, ?_, ?_⟩
  all_goals
    rw [smul_mul_smul_comm, map_add, map_add, map_smul, map_smul, LinearMap.trace_one] at h1 h2
    rw [map_add, map_add, LinearMap.trace_one] at h0
    have e0 := congrArg Complex.re h0
    have e1 := congrArg Complex.re h1
    have e2 := congrArg Complex.re h2
    simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      smul_eq_mul, Complex.mul_im] at e0 e1 e2
    norm_num at e0 e1 e2
  · linear_combination (e0 + e1 + e2) / 3 + ((LinearMap.trace ℂ V (S * S)).re / 6) * hs2
  · intro p
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.natCast_re,
      Complex.natCast_im, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    linear_combination p.re * (e1 + e2) - (p.im * s / 3) * (e1 - e2) -
      (p.im * ((LinearMap.trace ℂ V S).im - (LinearMap.trace ℂ V (S * S)).im) / 3) * hs2 +
      (p.re * (LinearMap.trace ℂ V (S * S)).re / 2) * hs2


/-- The conjecture for n = 3. -/
theorem case_three (G : Subgroup (Equiv.Perm (Fin 3))) [Fintype ↥G]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsHermitianPSD A) :
    (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re ≥
      (generalizedMatrixFunction G (reprChar V ρ) A).re := by
  classical
  obtain ⟨h10, h20, h21, hi0, hi1, hi2, -⟩ := psd3 A hA
  obtain ⟨q1, q2, q3, w12, w13, w23, wm, wp⟩ := psd_real A hA
  obtain ⟨chi, hin, hout⟩ : ∃ chi : Equiv.Perm (Fin 3) → ℂ,
      (∀ τ (h : τ ∈ G), chi τ = LinearMap.trace ℂ V (ρ ⟨τ, h⟩)) ∧ (∀ τ, τ ∉ G → chi τ = 0) :=
    ⟨fun τ => if h : τ ∈ G then LinearMap.trace ℂ V (ρ ⟨τ, h⟩) else 0,
      fun τ h => dif_pos h, fun τ h => dif_neg h⟩
  have hsum : generalizedMatrixFunction G (reprChar V ρ) A =
      ∑ τ : Equiv.Perm (Fin 3), chi τ * ∏ i, A i (τ i) := by
    have h1 : generalizedMatrixFunction G (reprChar V ρ) A =
        ∑ σ : G, chi σ.val * ∏ i, A i (σ.val i) := by
      unfold generalizedMatrixFunction reprChar
      exact Finset.sum_congr rfl (fun σ _ => by rw [hin σ.val σ.prop])
    rw [h1, ← Finset.sum_subtype (Finset.univ.filter (fun τ => τ ∈ G)) (fun τ => by simp)
      (fun τ => chi τ * ∏ i, A i (τ i)), Finset.sum_filter]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    split_ifs with h
    · rfl
    · rw [hout τ h, zero_mul]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) = {1, Equiv.swap 0 1 * Equiv.swap 1 2,
      Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2), Equiv.swap 0 1,
      Equiv.swap 0 2, Equiv.swap 1 2} := by decide
  have fc : ∏ i, A i ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) i) =
      A 0 1 * A 1 2 * star (A 0 2) := by
    rw [Fin.prod_univ_three]
    simp only [Equiv.Perm.mul_apply]
    rw [show (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 0) = 1 by decide,
      show (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 1) = 2 by decide,
      show (Equiv.swap (0 : Fin 3) 1) ((Equiv.swap (1 : Fin 3) 2) 2) = 0 by decide, h20]
  have fcc : ∏ i, A i ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 *
      (Equiv.swap 0 1 * Equiv.swap 1 2) : Equiv.Perm (Fin 3)) i) =
      star (A 0 1 * A 1 2 * star (A 0 2)) := by
    rw [Fin.prod_univ_three]
    rw [show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) :
        Equiv.Perm (Fin 3)) 0 = 2 by decide,
      show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) :
        Equiv.Perm (Fin 3)) 1 = 0 by decide,
      show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) :
        Equiv.Perm (Fin 3)) 2 = 1 by decide, h10, h21, star_mul', star_mul', star_star]
    ring
  have ft1 : ∏ i, A i ((Equiv.swap (0 : Fin 3) 1) i) =
      (((A 2 2).re * Complex.normSq (A 0 1) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_three]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), h10]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hi2,
      Complex.normSq_apply] <;> ring
  have ft2 : ∏ i, A i ((Equiv.swap (0 : Fin 3) 2) i) =
      (((A 1 1).re * Complex.normSq (A 0 2) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_three]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), h20]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hi1,
      Complex.normSq_apply] <;> ring
  have ft3 : ∏ i, A i ((Equiv.swap (1 : Fin 3) 2) i) =
      (((A 0 0).re * Complex.normSq (A 1 2) : ℝ) : ℂ) := by
    rw [Fin.prod_univ_three]
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide), h21]
    apply Complex.ext <;> simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, hi0,
      Complex.normSq_apply] <;> ring
  have h1 : chi 1 = (Module.finrank ℂ V : ℂ) := by
    rw [hin 1 G.one_mem, show (⟨1, G.one_mem⟩ : G) = 1 from rfl, map_one, LinearMap.trace_one]
  have hd0 : (0 : ℝ) ≤ Module.finrank ℂ V := Nat.cast_nonneg _
  set p := A 0 1 * A 1 2 * star (A 0 2) with hp
  set P1 := (A 2 2).re * Complex.normSq (A 0 1) with hP1
  set P2 := (A 1 1).re * Complex.normSq (A 0 2) with hP2
  set P3 := (A 0 0).re * Complex.normSq (A 1 2) with hP3
  set D := (Module.finrank ℂ V : ℂ) with hD
  have key : (LinearMap.trace ℂ V (ρ (1 : G)) * perC A).re -
      (generalizedMatrixFunction G (reprChar V ρ) A).re =
      ((D - chi (Equiv.swap 0 1 * Equiv.swap 1 2)) * p +
        (D - chi (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2))) *
          star p).re +
      (Module.finrank ℂ V - (chi (Equiv.swap 0 1)).re) * P1 +
      (Module.finrank ℂ V - (chi (Equiv.swap 0 2)).re) * P2 +
      (Module.finrank ℂ V - (chi (Equiv.swap 1 2)).re) * P3 := by
    rw [hsum, perC, map_one, LinearMap.trace_one, huniv]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      fc, fcc, ft1, ft2, ft3, h1]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.ofReal_re,
      Complex.ofReal_im, hD, Complex.natCast_re, Complex.natCast_im]
    ring
  rw [ge_iff_le, ← sub_nonneg, key]
  by_cases hc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 ∈ G
  · -- the 3-cycles lie in G
    have hcc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) ∈ G :=
      G.mul_mem hc hc
    have hS3 : ρ ⟨_, hc⟩ * ρ ⟨_, hc⟩ * ρ ⟨_, hc⟩ = 1 := by
      rw [← map_mul, ← map_mul,
        show (⟨_, hc⟩ : G) * ⟨_, hc⟩ * ⟨_, hc⟩ = 1 from Subtype.ext (by
          simp only [Subgroup.coe_mul, Subgroup.coe_one]; decide), map_one]
    obtain ⟨r0, r1, r2, h0, hdr, hpr⟩ := cycle_decomp (ρ ⟨_, hc⟩) hS3 (Real.sqrt 3)
      (Real.sq_sqrt (by norm_num))
    have ec : chi (Equiv.swap 0 1 * Equiv.swap 1 2) = LinearMap.trace ℂ V (ρ ⟨_, hc⟩) := hin _ hc
    have ecc : chi (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2)) =
        LinearMap.trace ℂ V (ρ ⟨_, hc⟩ * ρ ⟨_, hc⟩) := by
      rw [hin _ hcc, ← map_mul]
      rfl
    have hk : ∀ t : Equiv.Perm (Fin 3), t ∈ ({Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} :
        Finset (Equiv.Perm (Fin 3))) → (chi t).re ≤ r0 := by
      intro t ht
      by_cases htG : t ∈ G
      · rw [hin _ htG]
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl <;>
        exact trans_bound ρ ⟨_, hc⟩ ⟨_, htG⟩
          (Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_one]; decide))
          (Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_one]; decide))
          (Subtype.ext (by simp only [Subgroup.coe_mul]; decide))
          (Subtype.ext (by simp only [Subgroup.coe_mul]; decide))
          (Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; decide))
          (Subtype.ext (by simp only [Subgroup.coe_mul, Subgroup.coe_inv]; decide)) r0 h0
      · rw [hout _ htG, Complex.zero_re]
        exact Nat.cast_nonneg _
    have k1 := hk (Equiv.swap 0 1) (by decide)
    have k2 := hk (Equiv.swap 0 2) (by decide)
    have k3 := hk (Equiv.swap 1 2) (by decide)
    rw [ec, ecc, hD, hpr p, hdr]
    have hr1 : (0 : ℝ) ≤ r1 := Nat.cast_nonneg _
    have hr2 : (0 : ℝ) ≤ r2 := Nat.cast_nonneg _
    nlinarith [mul_nonneg hr1 wm, mul_nonneg hr2 wp, mul_nonneg (by linarith : (0 : ℝ) ≤
      r0 - (chi (Equiv.swap 0 1)).re) q1, mul_nonneg (by linarith : (0 : ℝ) ≤
      r0 - (chi (Equiv.swap 0 2)).re) q2, mul_nonneg (by linarith : (0 : ℝ) ≤
      r0 - (chi (Equiv.swap 1 2)).re) q3]
  · -- no 3-cycle lies in G
    have hcc : Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) ∉ G := by
      intro h
      apply hc
      have := G.mul_mem h h
      rwa [show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) *
        (Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2)) =
        Equiv.swap 0 1 * Equiv.swap 1 2 by decide] at this
    rw [hout _ hc, hout _ hcc]
    have hk : ∀ t : Equiv.Perm (Fin 3), t * t = 1 → (chi t).re ≤ Module.finrank ℂ V := by
      intro t htt
      by_cases htG : t ∈ G
      · rw [hin _ htG]
        exact trace_involution_re_le _ (by
          rw [← map_mul, show (⟨t, htG⟩ : G) * ⟨t, htG⟩ = 1 from Subtype.ext htt, map_one])
      · rw [hout _ htG, Complex.zero_re]
        exact hd0
    have k1 := hk (Equiv.swap 0 1) (by decide)
    have k2 := hk (Equiv.swap 0 2) (by decide)
    have k3 := hk (Equiv.swap 1 2) (by decide)
    have n12 : ¬ (Equiv.swap (0 : Fin 3) 1 ∈ G ∧ Equiv.swap (0 : Fin 3) 2 ∈ G) := by
      rintro ⟨ha, hb⟩
      have := G.mul_mem ha hb
      rw [show Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 =
        Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) by decide] at this
      exact hcc this
    have n13 : ¬ (Equiv.swap (0 : Fin 3) 1 ∈ G ∧ Equiv.swap (1 : Fin 3) 2 ∈ G) := by
      rintro ⟨ha, hb⟩
      exact hc (G.mul_mem ha hb)
    have n23 : ¬ (Equiv.swap (0 : Fin 3) 2 ∈ G ∧ Equiv.swap (1 : Fin 3) 2 ∈ G) := by
      rintro ⟨ha, hb⟩
      have := G.mul_mem ha hb
      rw [show Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 =
        Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1 * Equiv.swap 1 2) by decide] at this
      exact hcc this
    have hcyc : ((D - 0) * p + (D - 0) * star p).re = 2 * (Module.finrank ℂ V) * p.re := by
      simp only [Complex.add_re, Complex.mul_re, sub_zero, hD, Complex.natCast_re,
        Complex.natCast_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    rw [hcyc]
    by_cases ha : Equiv.swap (0 : Fin 3) 1 ∈ G
    · have hb : Equiv.swap (0 : Fin 3) 2 ∉ G := fun hb => n12 ⟨ha, hb⟩
      have hc' : Equiv.swap (1 : Fin 3) 2 ∉ G := fun hc' => n13 ⟨ha, hc'⟩
      rw [hout _ hb, hout _ hc', Complex.zero_re]
      nlinarith [mul_nonneg hd0 w23, mul_nonneg (by linarith : (0 : ℝ) ≤
        Module.finrank ℂ V - (chi (Equiv.swap 0 1)).re) q1]
    · rw [hout _ ha, Complex.zero_re]
      by_cases hb : Equiv.swap (0 : Fin 3) 2 ∈ G
      · have hc' : Equiv.swap (1 : Fin 3) 2 ∉ G := fun hc' => n23 ⟨hb, hc'⟩
        rw [hout _ hc', Complex.zero_re]
        nlinarith [mul_nonneg hd0 w13, mul_nonneg (by linarith : (0 : ℝ) ≤
          Module.finrank ℂ V - (chi (Equiv.swap 0 2)).re) q2]
      · rw [hout _ hb, Complex.zero_re]
        nlinarith [mul_nonneg hd0 w12, mul_nonneg (by linarith : (0 : ℝ) ≤
          Module.finrank ℂ V - (chi (Equiv.swap 1 2)).re) q3]

theorem main : H1 → H2 → type_of% @OMA.S_minc_lieb_permanental_dominance_conjecture.main := by
  intro h1 h2 n hn G _ V _ _ _ _ ρ A hA
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with rfl | rfl | rfl | rfl | h5
  · exact case_one G V ρ A
  · exact case_two G V ρ A hA
  · exact case_three G V ρ A hA
  · exact h1 G V ρ A hA
  · exact h2 n h5 G V ρ A hA

end OMA.R_minc_lieb_permanental_dominance_conjecture_R1
