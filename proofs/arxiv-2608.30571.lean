import OMAStatements.S_arxiv_2608_30571

/-!
# Lemma 11 of Wang–Sheu–Nguyen (arXiv:2608.30571)

Proof sketch. Write `q z = z ⬝ᵥ (A *ᵥ z)`.
* `Vᵀ A V ⪰ 0` is the same as `q ≥ 0` on the hyperplane `b ⬝ᵥ y = 0`.
* Diagonalize `A = U D Uᵀ`. With `i₀` the unique index of a negative eigenvalue, `q ≥ 0` on the
  hyperplane `(Uᵀ z) i₀ = 0`, and there `q z = 0` forces `A z = 0`; also `q v < 0` for the
  eigenvector `v` of index `i₀`.
* Forward: if `b ∉ R(A)`, then `z = b - A P b` is nonzero with `A z = 0` and `b ⬝ᵥ z = z ⬝ᵥ z > 0`;
  the vector `v - α z` with `b ⬝ᵥ (v - α z) = 0` has `q = q v < 0`. So `b = A w`, and
  `b ⬝ᵥ P b = q w`; if `q w > 0`, then `v - α w` with `b ⬝ᵥ (v - α w) = 0` has
  `q = q v - α² q w < 0`.
* Backward: `b = A w`, `q w ≤ 0`, and `q y < 0` with `b ⬝ᵥ y = 0`. Then `y` and `w` are
  `A`-orthogonal; the combination `s y + t w` with `s = (Uᵀ w) i₀`, `t = -(Uᵀ y) i₀` lies in the
  hyperplane `(Uᵀ z) i₀ = 0`, so `0 ≤ s² q y + t² q w`, whence `s = 0`, `q w = 0` and `A w = 0`,
  contradicting `b ≠ 0`.
-/

open Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_30571.main := by
  intro n A hA b V P hcard hb hV h1 _h2 h3 _h4
  -- `A` is symmetric
  have hAt : Aᵀ = A := by
    have e := hA.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at e
  have hsym : ∀ u v : Fin n → ℝ, u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
    intro u v
    rw [dotProduct_mulVec u A v, ← mulVec_transpose, hAt, dotProduct_comm]
  have qexp : ∀ (s t : ℝ) (y w : Fin n → ℝ),
      (s • y + t • w) ⬝ᵥ (A *ᵥ (s • y + t • w)) =
        s ^ 2 * (y ⬝ᵥ (A *ᵥ y)) + 2 * s * t * (y ⬝ᵥ (A *ᵥ w)) + t ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := by
    intro s t y w
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    rw [hsym w y]
    ring
  -- the hypothesis on `Vᵀ A V` is nonnegativity of `q` on the hyperplane `b ⬝ᵥ y = 0`
  have hPSD : (Vᵀ * A * V).PosSemidef ↔ ∀ y, b ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ (A *ᵥ y) := by
    have key : ∀ c, star c ⬝ᵥ ((Vᵀ * A * V) *ᵥ c) = (V *ᵥ c) ⬝ᵥ (A *ᵥ (V *ᵥ c)) := by
      intro c
      rw [star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec c Vᵀ,
        vecMul_transpose]
    constructor
    · intro hP y hy
      have hmem : y ∈ Set.range V.mulVec := by rw [hV]; exact hy
      obtain ⟨c, rfl⟩ := hmem
      have e := hP.dotProduct_mulVec_nonneg c
      rwa [key] at e
    · intro hH
      refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · have e := isHermitian_conjTranspose_mul_mul V hA
        rwa [conjTranspose_eq_transpose_of_trivial] at e
      · intro c
        rw [key]
        apply hH
        have hmem : V *ᵥ c ∈ Set.range V.mulVec := ⟨c, rfl⟩
        rw [hV] at hmem
        exact hmem
  rw [hPSD]
  -- facts from the Penrose equations
  have hAAP : A * A * P = A := by
    have e : (A * P * A)ᵀ = A := by rw [h1, hAt]
    rw [transpose_mul, hAt, h3, ← mul_assoc] at e
    exact e
  obtain ⟨z, hz⟩ : ∃ z, z = b - A *ᵥ (P *ᵥ b) := ⟨_, rfl⟩
  have hAz : A *ᵥ z = 0 := by
    rw [hz, mulVec_sub, mulVec_mulVec (P *ᵥ b) A A, mulVec_mulVec b (A * A) P, hAAP, sub_self]
  have hzz : z ⬝ᵥ z = b ⬝ᵥ z := by
    have e : (A *ᵥ (P *ᵥ b)) ⬝ᵥ z = 0 := by
      rw [dotProduct_comm, hsym z (P *ᵥ b), hAz, dotProduct_zero]
    have hbz : b = z + A *ᵥ (P *ᵥ b) := by rw [hz, sub_add_cancel]
    rw [hbz, add_dotProduct, e, add_zero]
  have hbPb : ∀ w, A *ᵥ w = b → b ⬝ᵥ (P *ᵥ b) = w ⬝ᵥ (A *ᵥ w) := by
    intro w hw
    rw [← hw, dotProduct_comm (A *ᵥ w) (P *ᵥ (A *ᵥ w)), hsym (P *ᵥ (A *ᵥ w)) w,
      mulVec_mulVec w P A, mulVec_mulVec w A (P * A), ← mul_assoc, h1]
  -- spectral data
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hcard
  have hmem : ∀ i, (hA.eigenvalues i < 0 ↔ i = i₀) := by
    intro i
    have e := Finset.ext_iff.mp hi₀ i
    simpa using e
  have hneg0 : hA.eigenvalues i₀ < 0 := (hmem i₀).mpr rfl
  have hnn0 : ∀ i, i ≠ i₀ → 0 ≤ hA.eigenvalues i := by
    intro i hi
    exact not_lt.mp (fun h => hi ((hmem i).mp h))
  obtain ⟨U, lam, hUU, hUU', hD, hneg, hnn⟩ : ∃ (U : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      star U * U = 1 ∧ U * star U = 1 ∧ star U * A * U = diagonal lam ∧ lam i₀ < 0 ∧
        ∀ i, i ≠ i₀ → 0 ≤ lam i := by
    refine ⟨hA.eigenvectorUnitary, hA.eigenvalues, Unitary.coe_star_mul_self _,
      Unitary.coe_mul_star_self _, ?_, hneg0, hnn0⟩
    have e := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa using e
  clear hmem hi₀ hcard hneg0 hnn0
  have hAU : A = U * diagonal lam * star U := by
    rw [← hD]
    simp only [← mul_assoc]
    rw [hUU', one_mul, mul_assoc, hUU', mul_one]
  have hstar : star U = Uᵀ := by
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  have hq : ∀ x, x ⬝ᵥ (A *ᵥ x) = ∑ i, lam i * (star U *ᵥ x) i ^ 2 := by
    intro x
    have e : A *ᵥ x = U *ᵥ (diagonal lam *ᵥ (star U *ᵥ x)) := by
      rw [hAU, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [e, dotProduct_mulVec x U, ← mulVec_transpose, ← hstar]
    simp only [dotProduct, mulVec_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hAv : ∀ x, A *ᵥ x = U *ᵥ (fun i => lam i * (star U *ᵥ x) i) := by
    intro x
    have e : A *ᵥ x = U *ᵥ (diagonal lam *ᵥ (star U *ᵥ x)) := by
      rw [hAU, ← mulVec_mulVec, ← mulVec_mulVec]
    rw [e]
    congr 1
    funext i
    rw [mulVec_diagonal]
  have G : ∀ x, (star U *ᵥ x) i₀ = 0 → ∀ i ∈ Finset.univ, 0 ≤ lam i * (star U *ᵥ x) i ^ 2 := by
    intro x hx i _
    by_cases hi : i = i₀
    · rw [hi, hx]
      simp
    · exact mul_nonneg (hnn i hi) (sq_nonneg _)
  have F2 : ∀ x, (star U *ᵥ x) i₀ = 0 → 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    intro x hx
    rw [hq]
    exact Finset.sum_nonneg (G x hx)
  have F3 : ∀ x, (star U *ᵥ x) i₀ = 0 → x ⬝ᵥ (A *ᵥ x) = 0 → A *ᵥ x = 0 := by
    intro x hx hx0
    rw [hq] at hx0
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg (G x hx)).mp hx0
    have hfun : (fun i => lam i * (star U *ᵥ x) i) = 0 := by
      funext i
      have h := hterm i (Finset.mem_univ i)
      rcases mul_eq_zero.mp h with h' | h'
      · simp [h']
      · have h'' : (star U *ᵥ x) i = 0 := (pow_eq_zero_iff two_ne_zero).mp h'
        simp [h'']
    rw [hAv, hfun, mulVec_zero]
  obtain ⟨v, hv⟩ : ∃ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) < 0 := by
    refine ⟨U *ᵥ Pi.single i₀ (1 : ℝ), ?_⟩
    rw [hq, mulVec_mulVec, hUU, one_mulVec, Finset.sum_eq_single i₀]
    · simpa using hneg
    · intro i _ hi
      simp [Pi.single_apply, hi]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  constructor
  · intro hH
    have hrange : b ∈ Set.range A.mulVec := by
      by_contra hnot
      have hz0 : z ≠ 0 := by
        intro h0
        apply hnot
        refine ⟨P *ᵥ b, ?_⟩
        rw [h0] at hz
        exact (sub_eq_zero.mp hz.symm).symm
      have hzpos : 0 < z ⬝ᵥ z := by
        have hnn' : 0 ≤ z ⬝ᵥ z := by
          simp only [dotProduct]
          exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (z i))
        have hne' : z ⬝ᵥ z ≠ 0 := fun h => hz0 (dotProduct_self_eq_zero.mp h)
        exact lt_of_le_of_ne hnn' (Ne.symm hne')
      have hne : b ⬝ᵥ z ≠ 0 := by rw [← hzz]; exact ne_of_gt hzpos
      obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (b ⬝ᵥ v) / (b ⬝ᵥ z) := ⟨_, rfl⟩
      have hαz : α * (b ⬝ᵥ z) = b ⬝ᵥ v := by rw [hα, div_mul_cancel₀ _ hne]
      have hy : b ⬝ᵥ ((1 : ℝ) • v + (-α) • z) = 0 := by
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        linarith
      have e := hH _ hy
      rw [qexp] at e
      simp only [hAz, dotProduct_zero, mul_zero, add_zero, one_pow, one_mul] at e
      linarith
    obtain ⟨w, hw⟩ := hrange
    refine ⟨⟨w, hw⟩, ?_⟩
    rw [hbPb w hw]
    by_contra hpos
    have hpos' : 0 < w ⬝ᵥ (A *ᵥ w) := not_le.mp hpos
    have hbw : b ⬝ᵥ w = w ⬝ᵥ (A *ᵥ w) := by rw [← hw, dotProduct_comm]
    have hne : b ⬝ᵥ w ≠ 0 := by rw [hbw]; exact ne_of_gt hpos'
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (b ⬝ᵥ v) / (b ⬝ᵥ w) := ⟨_, rfl⟩
    have hαw : α * (b ⬝ᵥ w) = b ⬝ᵥ v := by rw [hα, div_mul_cancel₀ _ hne]
    have hy : b ⬝ᵥ ((1 : ℝ) • v + (-α) • w) = 0 := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      linarith
    have e := hH _ hy
    rw [qexp] at e
    have hvAw : v ⬝ᵥ (A *ᵥ w) = b ⬝ᵥ v := by rw [hw, dotProduct_comm]
    rw [hvAw, ← hαw, hbw] at e
    have hsq : 0 ≤ α ^ 2 * (w ⬝ᵥ (A *ᵥ w)) := mul_nonneg (sq_nonneg α) hpos'.le
    nlinarith
  · rintro ⟨⟨w, hw⟩, hle⟩ y hy
    rw [hbPb w hw] at hle
    by_contra hneg'
    have hqy : y ⬝ᵥ (A *ᵥ y) < 0 := not_le.mp hneg'
    have hyw : y ⬝ᵥ (A *ᵥ w) = 0 := by rw [hw, dotProduct_comm]; exact hy
    have hz' : (star U *ᵥ ((star U *ᵥ w) i₀ • y + (-(star U *ᵥ y) i₀) • w)) i₀ = 0 := by
      rw [mulVec_add, mulVec_smul, mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have e := F2 _ hz'
    rw [qexp, hyw] at e
    have hs : (star U *ᵥ w) i₀ = 0 := by
      by_contra hs
      have hs2 : 0 < ((star U *ᵥ w) i₀) ^ 2 :=
        lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hs))
      have a1 : ((star U *ᵥ w) i₀) ^ 2 * (y ⬝ᵥ (A *ᵥ y)) < 0 := mul_neg_of_pos_of_neg hs2 hqy
      have a2 : (-(star U *ᵥ y) i₀) ^ 2 * (w ⬝ᵥ (A *ᵥ w)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hle
      linarith
    have hqw : w ⬝ᵥ (A *ᵥ w) = 0 := le_antisymm hle (F2 w hs)
    have e2 := F3 w hs hqw
    rw [hw] at e2
    exact hb e2

