import OMAStatements.S_mo_456385

open Filter Asymptotics Matrix Polynomial

namespace OMAProof456385

lemma mv0 (A : Matrix (Fin 2) (Fin 2) ℤ) (y : Fin 2 → ℤ) :
    (A *ᵥ y) 0 = A 0 0 * y 0 + A 0 1 * y 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma mv1 (A : Matrix (Fin 2) (Fin 2) ℤ) (y : Fin 2 → ℤ) :
    (A *ᵥ y) 1 = A 1 0 * y 0 + A 1 1 * y 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

def Q (A : Matrix (Fin 2) (Fin 2) ℤ) (z : Fin 2 → ℤ) : ℤ := z 0 * (A *ᵥ z) 1 - z 1 * (A *ᵥ z) 0

lemma Q_step (A : Matrix (Fin 2) (Fin 2) ℤ) (z : Fin 2 → ℤ) : Q A (A *ᵥ z) = A.det * Q A z := by
  simp only [Q, mv0, mv1, Matrix.det_fin_two]; ring

lemma Q_pow (A : Matrix (Fin 2) (Fin 2) ℤ) (y : Fin 2 → ℤ) (n : ℕ) :
    Q A ((A ^ n) *ᵥ y) = A.det ^ n * Q A y := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← Matrix.mulVec_mulVec, Q_step, ih]; ring

lemma Q_bound (A : Matrix (Fin 2) (Fin 2) ℤ) (z : Fin 2 → ℤ) :
    |(Q A z : ℝ)| ≤ (|(A 0 0:ℝ)| + |(A 0 1:ℝ)| + |(A 1 0 : ℝ)| + |(A 1 1:ℝ)|) *
      ((z 0:ℝ)^2 + (z 1:ℝ)^2) := by
  have h : (Q A z : ℝ) = (A 1 0:ℝ) * (z 0:ℝ)^2 + ((A 1 1:ℝ) - A 0 0) * ((z 0:ℝ) * z 1)
      - (A 0 1:ℝ) * (z 1:ℝ)^2 := by
    simp only [Q, mv0, mv1]; push_cast; ring
  rw [h]
  generalize (A 0 0 : ℝ) = a, (A 0 1 : ℝ) = b, (A 1 0 : ℝ) = c, (A 1 1 : ℝ) = d,
    (z 0 : ℝ) = x, (z 1 : ℝ) = y
  have e1 : |c*x^2 + (d-a)*(x*y) - b*y^2| ≤ |c| * x^2 + (|d|+|a|) * |x*y| + |b| * y^2 := by
    calc _ ≤ |c*x^2 + (d-a)*(x*y)| + |b*y^2| := abs_sub _ _
    _ ≤ |c*x^2| + |(d-a)*(x*y)| + |b*y^2| := by gcongr; exact abs_add_le _ _
    _ = |c| * x^2 + |d-a| * |x*y| + |b| * y^2 := by
        rw [abs_mul c, abs_mul (d-a), abs_mul b, abs_of_nonneg (sq_nonneg x),
          abs_of_nonneg (sq_nonneg y)]
    _ ≤ _ := by gcongr; exact abs_sub _ _
  have hxy : |x*y| ≤ x^2+y^2 := by
    rw [abs_mul]; nlinarith [abs_nonneg x, abs_nonneg y, sq_abs x, sq_abs y]
  have h2 := mul_le_mul_of_nonneg_left hxy (add_nonneg (abs_nonneg d) (abs_nonneg a))
  nlinarith [mul_nonneg (abs_nonneg c) (sq_nonneg y), mul_nonneg (abs_nonneg b) (sq_nonneg x),
    abs_nonneg a, abs_nonneg b]

lemma rat_root (p q t D : ℤ) (hq : q ≠ 0) (h : p^2 - t*p*q + D*q^2 = 0) :
    ∃ m : ℤ, p = m * q := by
  have hmon : (X ^ 2 - C t * X + C D : ℤ[X]).Monic := by monicity!
  have hr : aeval ((p:ℚ) / q) (X ^ 2 - C t * X + C D : ℤ[X]) = 0 := by
    simp
    have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
    field_simp
    have : ((p^2 - t*p*q + D*q^2 : ℤ) : ℚ) = 0 := by exact_mod_cast h
    push_cast at this
    linear_combination this
  obtain ⟨m, hm⟩ := isInteger_of_is_root_of_monic (A := ℤ) (K := ℚ) hmon hr
  refine ⟨m, ?_⟩
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast hq
  have : (m:ℚ) = p / q := by simpa using hm
  field_simp at this
  exact_mod_cast this.symm

lemma eigen_vec (A : Matrix (Fin 2) (Fin 2) ℤ)
    (hA : ∀ μ ∈ ({0, 1, -1} : Set ℝ),
      ¬ Module.End.HasEigenvalue (Matrix.toLin' (A.map (Int.cast : ℤ → ℝ))) μ)
    (y : Fin 2 → ℤ) (hy : y ≠ 0) (hQ : Q A y = 0) :
    ∃ m : ℤ, 2 ≤ |m| ∧ A *ᵥ y = m • y := by
  have hQ' : y 0 * (A 1 0 * y 0 + A 1 1 * y 1) - y 1 * (A 0 0 * y 0 + A 0 1 * y 1) = 0 := by
    simpa [Q, mv0, mv1] using hQ
  have hm : ∃ m : ℤ, A *ᵥ y = m • y := by
    by_cases h0 : y 0 = 0
    · have h1 : y 1 ≠ 0 := by
        intro h1; apply hy; ext i; fin_cases i <;> simp [h0, h1]
      obtain ⟨m, hm⟩ := rat_root (A 1 0 * y 0 + A 1 1 * y 1) (y 1) (A 0 0 + A 1 1)
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) h1 (by linear_combination (A 1 0) * hQ')
      refine ⟨m, ?_⟩
      have key : A 0 1 * y 1 = 0 := by
        apply mul_left_cancel₀ h1
        rw [h0] at hQ'
        linear_combination -hQ'
      ext i; fin_cases i
      · show (A *ᵥ y) 0 = m * y 0
        rw [mv0, h0]; linear_combination key
      · show (A *ᵥ y) 1 = m * y 1
        rw [mv1]; linear_combination hm
    · obtain ⟨m, hm⟩ := rat_root (A 0 0 * y 0 + A 0 1 * y 1) (y 0) (A 0 0 + A 1 1)
        (A 0 0 * A 1 1 - A 0 1 * A 1 0) h0 (by linear_combination (-(A 0 1)) * hQ')
      refine ⟨m, ?_⟩
      ext i; fin_cases i
      · show (A *ᵥ y) 0 = m * y 0
        rw [mv0]; linear_combination hm
      · show (A *ᵥ y) 1 = m * y 1
        rw [mv1]
        apply mul_right_cancel₀ h0
        linear_combination hQ' + (y 1) * hm
  obtain ⟨m, hm⟩ := hm
  refine ⟨m, ?_, hm⟩
  have hev : Module.End.HasEigenvalue (Matrix.toLin' (A.map (Int.cast : ℤ → ℝ))) (m : ℝ) := by
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := fun i => (y i : ℝ))
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
    constructor
    · rw [Matrix.toLin'_apply]
      ext i
      have := congrFun hm i
      fin_cases i
      · simp [mv0] at this; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact_mod_cast this
      · simp [mv1] at this; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; exact_mod_cast this
    · intro h; apply hy; ext i; have := congrFun h i; simpa using this
  by_contra hlt
  push Not at hlt
  have : m = 0 ∨ m = 1 ∨ m = -1 := by
    rcases abs_lt.mp hlt with ⟨h1, h2⟩; omega
  rcases this with h | h | h
  · exact hA 0 (by simp) (by simpa [h] using hev)
  · exact hA 1 (by simp) (by simpa [h] using hev)
  · exact hA (-1) (by simp) (by simpa [h] using hev)

end OMAProof456385

open OMAProof456385

theorem OMA.solution : type_of% @OMA.S_mo_456385.main := by
  intro A hA hdet
  set C : ℝ := |(A 0 0:ℝ)| + |(A 0 1:ℝ)| + |(A 1 0 : ℝ)| + |(A 1 1:ℝ)| with hC
  have hC0 : 0 ≤ C := by positivity
  set K : ℝ := Real.sqrt C + 1 with hK
  have hK1 : 1 ≤ K := by have := Real.sqrt_nonneg C; linarith
  have key : ∀ n : ℕ, ∀ y : Fin 2 → ℤ, (A ^ n) *ᵥ y ≠ 0 →
      Real.sqrt 2 ^ n ≤ K * OMA.S_mo_456385.norm2 ((A ^ n) *ᵥ y) := by
    intro n y hy
    have hsq : Real.sqrt 2 ^ n * Real.sqrt 2 ^ n = 2 ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
    have hs0 : 0 ≤ Real.sqrt 2 ^ n := by positivity
    unfold OMA.S_mo_456385.norm2
    set N : ℝ := (((A ^ n) *ᵥ y) 0 : ℝ) ^ 2 + (((A ^ n) *ᵥ y) 1 : ℝ) ^ 2 with hN
    have hN0 : 0 ≤ N := by positivity
    have hsN := Real.sqrt_nonneg N
    by_cases hQ : Q A y = 0
    · have hy0 : y ≠ 0 := by rintro rfl; simp at hy
      obtain ⟨m, hm2, hm⟩ := eigen_vec A hA y hy0 hQ
      have hpow : ∀ k : ℕ, (A ^ k) *ᵥ y = m ^ k • y := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hm, smul_smul, pow_succ]
      have hyN : (1:ℝ) ≤ (y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2 := by
        have : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
          by_contra h; push Not at h; apply hy0; ext i; fin_cases i <;> simp [h.1, h.2]
        have : (1:ℤ) ≤ y 0 ^ 2 + y 1 ^ 2 := by
          rcases this with h | h
          · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith
          · have := pow_pos (abs_pos.mpr h) 2; rw [sq_abs] at this; nlinarith
        exact_mod_cast this
      have hm4 : (4:ℝ) ≤ (m:ℝ) ^ 2 := by
        have : (2:ℝ) ≤ |(m:ℝ)| := by exact_mod_cast hm2
        nlinarith [sq_abs (m:ℝ), abs_nonneg (m:ℝ)]
      have hNe : N = ((m:ℝ) ^ 2) ^ n * ((y 0 : ℝ) ^ 2 + (y 1 : ℝ) ^ 2) := by
        rw [hN, hpow n]; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
      have h2N : (2:ℝ) ^ n ≤ N := by
        rw [hNe]
        calc (2:ℝ) ^ n ≤ 4 ^ n * 1 := by
              rw [mul_one]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
          _ ≤ _ := by gcongr
      have : Real.sqrt 2 ^ n ≤ Real.sqrt N := by
        rw [Real.le_sqrt hs0 hN0, sq, hsq]; exact h2N
      nlinarith
    · have h1 : (2:ℝ) ^ n ≤ |(Q A ((A ^ n) *ᵥ y) : ℝ)| := by
        rw [Q_pow, Int.cast_mul, Int.cast_pow, abs_mul, abs_pow]
        have hd : (2:ℝ) ≤ |(A.det:ℝ)| := by
          have : (2:ℤ) ≤ |A.det| := hdet
          exact_mod_cast this
        have hq : (1:ℝ) ≤ |(Q A y:ℝ)| := by exact_mod_cast Int.one_le_abs hQ
        calc (2:ℝ) ^ n = 2 ^ n * 1 := by ring
          _ ≤ |(A.det:ℝ)| ^ n * |(Q A y:ℝ)| := by gcongr
      have h2 : (2:ℝ) ^ n ≤ C * N := le_trans h1 (Q_bound A _)
      have : Real.sqrt 2 ^ n ≤ Real.sqrt C * Real.sqrt N := by
        rw [← Real.sqrt_mul hC0, Real.le_sqrt hs0 (by positivity), sq, hsq]; exact h2
      nlinarith
  refine ⟨Real.sqrt 2, ?_, ?_⟩
  · rw [Real.lt_sqrt] <;> norm_num
  apply IsBigO.of_bound K
  filter_upwards with n
  have hne : Set.Nonempty {r : ℝ | ∃ y : Fin 2 → ℤ, (A ^ n).mulVec y ≠ 0 ∧
      r = OMA.S_mo_456385.norm2 ((A ^ n).mulVec y)} := by
    refine ⟨_, ![1, 0], ?_, rfl⟩
    intro h
    have hdet0 : (A ^ n).det ≠ 0 := by
      rw [Matrix.det_pow]
      apply pow_ne_zero
      intro h0; rw [h0] at hdet; simp at hdet
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet0 h
    have := congrFun this 0
    simp at this
  have hd : Real.sqrt 2 ^ n / K ≤ OMA.S_mo_456385.delta A n := by
    apply le_csInf hne
    rintro r ⟨y, hy, rfl⟩
    rw [div_le_iff₀ (by linarith)]
    linarith [key n y hy]
  have hpos : 0 ≤ Real.sqrt 2 ^ n / K := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (le_trans hpos hd)]
  rwa [div_le_iff₀' (by linarith)] at hd
