import OMAStatements.S_mo_196691

open Polynomial Matrix

namespace Mo196691

private lemma fromBlocks_pow_zero21 {R m n : Type*} [CommRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m R) (B : Matrix m n R) (D : Matrix n n R) :
    ∀ r : ℕ, ∃ C : Matrix m n R,
      (Matrix.fromBlocks A B (0 : Matrix n m R) D) ^ r =
        Matrix.fromBlocks (A ^ r) C 0 (D ^ r)
  | 0 => ⟨0, by simp [Matrix.fromBlocks_one]⟩
  | r + 1 => by
    obtain ⟨C, hC⟩ := fromBlocks_pow_zero21 A B D r
    refine ⟨A ^ r * B + C * D, ?_⟩
    rw [pow_succ, hC, Matrix.fromBlocks_multiply]
    simp [← pow_succ]

private lemma toMatrix_pow_self {K ι V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K V) (f : Module.End K V) :
    ∀ r : ℕ, LinearMap.toMatrix b b (f ^ r) = (LinearMap.toMatrix b b f) ^ r
  | 0 => by simp [Module.End.one_eq_id]
  | r + 1 => by
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, LinearMap.toMatrix_comp (R := K) b b b,
      toMatrix_pow_self b f r]

private lemma trace_pow_eq_sum_roots_charpoly {K : Type*} [Field K] [IsAlgClosed K] :
    ∀ (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (B : Matrix ι ι K) (r : ℕ),
        (B ^ r).trace = (B.charpoly.roots.map (· ^ r)).sum
  | 0, ι, _, _, hcard, B, r => by
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    simp [Matrix.trace]
  | n + 1, ι, _, _, hcard, B, r => by
    have hdeg0 : B.charpoly.degree ≠ 0 := by
      rw [Matrix.charpoly_degree_eq_dim, hcard]
      exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_root B.charpoly hdeg0
    have hdet : (Matrix.scalar ι μ - B).det = 0 := by
      rw [← Matrix.eval_charpoly]
      exact hμ
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hBv : B *ᵥ v = μ • v := by
      have hv' : (Matrix.scalar ι μ) *ᵥ v - B *ᵥ v = 0 := by
        simpa [Matrix.sub_mulVec] using hv
      have h1 : (Matrix.scalar ι μ) *ᵥ v = μ • v := by
        ext i
        simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply, Matrix.diagonal_apply]
      rw [h1, sub_eq_zero] at hv'
      exact hv'.symm
    let φ : Module.End K (ι → K) := B.mulVecLin
    have hφv : φ v = μ • v := hBv
    let S : Submodule K (ι → K) := Submodule.span K {v}
    obtain ⟨T, hST⟩ := Submodule.exists_isCompl S
    have hS : Module.finrank K S = 1 := finrank_span_singleton hv0
    have hfin : Module.finrank K (ι → K) = n + 1 := by
      simp [hcard]
    have hadd : Module.finrank K S + Module.finrank K T = Module.finrank K (ι → K) := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq S T
      rw [hST.sup_eq_top, hST.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h
      exact h.symm
    have hT : Module.finrank K T = n := by omega
    let bS : Module.Basis (Fin 1) K S := Module.finBasisOfFinrankEq K S hS
    let bT : Module.Basis (Fin n) K T := Module.finBasisOfFinrankEq K T hT
    let b : Module.Basis (Fin 1 ⊕ Fin n) K (ι → K) :=
      (bS.prod bT).map (Submodule.prodEquivOfIsCompl S T hST)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (bS 0).2
    have hφ0 : φ (b (Sum.inl 0)) = μ • b (Sum.inl 0) := by
      have hb0 : b (Sum.inl 0) = (bS 0 : ι → K) := by
        simp [b, Submodule.coe_prodEquivOfIsCompl']
      rw [hb0, ← hc, map_smul, hφv, smul_comm]
    let M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) K := LinearMap.toMatrix b b φ
    let M₁₁ : Matrix (Fin 1) (Fin 1) K := Matrix.diagonal fun _ => μ
    let M₁₂ : Matrix (Fin 1) (Fin n) K := fun i j => M (Sum.inl i) (Sum.inr j)
    let M₂₂ : Matrix (Fin n) (Fin n) K := fun i j => M (Sum.inr i) (Sum.inr j)
    have hM_eq : M = Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂ := by
      have hcol : ∀ j : Fin 1, M (Sum.inl 0) (Sum.inl j) = μ ∧
          ∀ i : Fin n, M (Sum.inr i) (Sum.inl j) = 0 := by
        intro j
        have hj : j = 0 := Subsingleton.elim j 0
        subst hj
        have hrepr : b.repr (φ (b (Sum.inl 0))) = μ • b.repr (b (Sum.inl 0)) := by
          rw [hφ0, map_smul]
        constructor
        · simp [M, LinearMap.toMatrix_apply, hrepr]
        · intro i
          simp [M, LinearMap.toMatrix_apply, hrepr]
      ext (i | i) (j | j)
      · have hi : i = 0 := Subsingleton.elim i 0
        have hj : j = 0 := Subsingleton.elim j 0
        subst hi; subst hj
        simp [M₁₁, (hcol 0).1]
      · rfl
      · exact (hcol j).2 i
      · rfl
    have hcp : B.charpoly = M.charpoly := by
      rw [← Matrix.charpoly_mulVecLin, LinearMap.charpoly_toMatrix φ b]
    have htr : (B ^ r).trace = (M ^ r).trace := by
      have h1 : (B ^ r).trace = LinearMap.trace K (ι → K) (φ ^ r) := by
        have hmat : LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) φ = B := by
          ext i j
          simp [φ, Matrix.mulVec_single]
        rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K ι), toMatrix_pow_self, hmat]
      rw [h1, LinearMap.trace_eq_matrix_trace K b, toMatrix_pow_self]
    obtain ⟨C_blk, hMr⟩ := fromBlocks_pow_zero21 M₁₁ M₁₂ M₂₂ r
    rw [hM_eq] at hcp htr
    have htr_blocks : (Matrix.fromBlocks (M₁₁ ^ r) C_blk 0 (M₂₂ ^ r)).trace =
        (M₁₁ ^ r).trace + (M₂₂ ^ r).trace := by
      simp [Matrix.trace, Fintype.sum_sum_type]
    rw [htr, hMr, htr_blocks]
    have hM11_pow : (M₁₁ ^ r).trace = μ ^ r := by
      simp [M₁₁, Matrix.diagonal_pow, Matrix.trace]
    have hM22_pow : (M₂₂ ^ r).trace = (M₂₂.charpoly.roots.map (· ^ r)).sum :=
      trace_pow_eq_sum_roots_charpoly n (Fintype.card_fin n) M₂₂ r
    rw [hM11_pow, hM22_pow]
    have hcp_blocks : B.charpoly = (X - C μ) * M₂₂.charpoly := by
      rw [hcp, Matrix.charpoly_fromBlocks_zero₂₁]
      congr 1
      simp [M₁₁, Matrix.charpoly_diagonal]
    rw [hcp_blocks, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero μ) (Matrix.charpoly_monic M₂₂).ne_zero),
      Polynomial.roots_X_sub_C, Multiset.map_add, Multiset.sum_add]
    simp

private def A₀ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 1, 1, 0]

private lemma A₀_charpoly : A₀.charpoly = X ^ 3 - X - 1 := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [A₀, Matrix.charmatrix]
  ring

private lemma map_pow_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (f : ℤ →+* ℂ) :
    ∀ r : ℕ, (A ^ r).map f = A.map f ^ r
  | 0 => by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | r + 1 => by
    rw [pow_succ, pow_succ, ← map_pow_eq A f r]
    ext i j
    simp [Matrix.mul_apply]

private lemma trace_pow_eq_A₀ {k : ℕ} (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hcp : A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k) (r : ℕ) :
    (A ^ r).trace = (A₀ ^ r).trace + (k : ℤ) := by
  let f : ℤ →+* ℂ := Int.castRingHom ℂ
  have h1 : ((A ^ r).trace : ℂ) = (A.map f ^ r).trace := by
    rw [← map_pow_eq A f r, Matrix.trace, Matrix.trace, Int.cast_sum]
    simp [f]
  have h0 : ((A₀ ^ r).trace : ℂ) = (A₀.map f ^ r).trace := by
    rw [← map_pow_eq A₀ f r, Matrix.trace, Matrix.trace, Int.cast_sum]
    simp [f]
  have hcpA : (A.map f).charpoly = (A₀.map f).charpoly * (X - 1) ^ k := by
    rw [Matrix.charpoly_map, hcp, Matrix.charpoly_map, A₀_charpoly]
    simp
  have hroots : (A.map f).charpoly.roots =
      (A₀.map f).charpoly.roots + Multiset.replicate k (1 : ℂ) := by
    rw [hcpA, Polynomial.roots_mul
      (mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        (pow_ne_zero k (by rw [← Polynomial.C_1]; exact Polynomial.X_sub_C_ne_zero 1))),
      Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  have htrA := trace_pow_eq_sum_roots_charpoly (k + 3) (Fintype.card_fin (k + 3)) (A.map f) r
  have htr0 := trace_pow_eq_sum_roots_charpoly 3 (Fintype.card_fin 3) (A₀.map f) r
  have hc : ((A ^ r).trace : ℂ) = ((A₀ ^ r).trace : ℂ) + (k : ℂ) := by
    rw [h1, htrA, hroots, Multiset.map_add, Multiset.sum_add, ← htr0, ← h0]
    simp
  exact_mod_cast hc

private lemma submatrix_pow_le {m n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) (f : Fin m ↪ Fin n) :
    ∀ (r : ℕ) (a b : Fin m), ((A.submatrix f f) ^ r) a b ≤ (A ^ r) (f a) (f b)
  | 0, a, b => by
    simp only [pow_zero, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, f.injective.ne hab]
  | r + 1, a, b => by
    have hnn_pow : ∀ (t : ℕ) (i j : Fin n), 0 ≤ (A ^ t) i j := by
      intro t
      induction t with
      | zero => intro i j; by_cases hij : i = j <;> simp [hij]
      | succ t ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun x _ => mul_nonneg (ih i x) (hnn x j)
    have hnn_sub : ∀ (t : ℕ) (x y : Fin m), 0 ≤ ((A.submatrix f f) ^ t) x y := by
      intro t
      induction t with
      | zero => intro x y; by_cases hxy : x = y <;> simp [hxy]
      | succ t ih =>
        intro x y
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hnn (f z) (f y))
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    calc ∑ c : Fin m, ((A.submatrix f f) ^ r) a c * (A.submatrix f f) c b
        ≤ ∑ c : Fin m, (A ^ r) (f a) (f c) * A (f c) (f b) := by
          refine Finset.sum_le_sum fun c _ => ?_
          exact mul_le_mul_of_nonneg_right (submatrix_pow_le A hnn f r a c) (hnn (f c) (f b))
      _ = ∑ j ∈ Finset.univ.image f, (A ^ r) (f a) j * A j (f b) := by
          rw [Finset.sum_image]
          intro x _ y _ hxy
          exact f.injective hxy
      _ ≤ ∑ j : Fin n, (A ^ r) (f a) j * A j (f b) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun j => ?_
          exact mul_nonneg (hnn_pow r (f a) j) (hnn j (f b))

private lemma pow_diag_ge_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) {i : Fin n} (hi : A i i = 1) :
    ∀ r : ℕ, 1 ≤ (A ^ r) i i
  | 0 => by simp
  | r + 1 => by
    have hnn_pow : ∀ x y, 0 ≤ (A ^ r) x y := by
      clear hi i
      induction r with
      | zero => intro x y; by_cases hxy : x = y <;> simp [hxy]
      | succ t ih =>
        intro x y
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun z _ => mul_nonneg (ih x z) (hnn z y)
    rw [pow_succ, Matrix.mul_apply]
    have hsingle : (A ^ r) i i * A i i ≤ ∑ j : Fin n, (A ^ r) i j * A j i :=
      Finset.single_le_sum (fun j _ => mul_nonneg (hnn_pow i j) (hnn j i)) (Finset.mem_univ i)
    have ih := pow_diag_ge_one A hnn hi r
    rw [hi, mul_one] at hsingle
    omega

private lemma quadratic_classification : OMA.S_mo_196691.QuadraticClassification := by
  intro T D
  constructor
  · rintro ⟨A, hnn, ⟨m, hm⟩, hcp⟩
    let a := A 0 0
    let b := A 0 1
    let c := A 1 0
    let d := A 1 1
    have ha : 0 ≤ a := hnn 0 0
    have hb : 0 ≤ b := hnn 0 1
    have hc : 0 ≤ c := hnn 1 0
    have hd : 0 ≤ d := hnn 1 1
    have hpoly : X ^ 2 - C (a + d) * X + C (a * d - b * c) = X ^ 2 - C T * X + C D := by
      have h2 := Matrix.charpoly_fin_two A
      simp only [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, Matrix.diag_apply] at h2
      exact h2.symm.trans hcp
    have h1 := congr_arg (fun p : ℤ[X] => p.coeff 1) hpoly
    have h0 := congr_arg (fun p : ℤ[X] => p.coeff 0) hpoly
    simp only [coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at h1 h0
    norm_num at h1 h0
    have hT : a + d = T := by linarith
    have hD : a * d - b * c = D := by linarith
    have hb0 : b ≠ 0 := by
      intro hb_zero
      have hzero : ∀ n : ℕ, (A ^ n) 0 1 = 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
          change (A ^ n) 0 0 * b + (A ^ n) 0 1 * d = 0
          rw [hb_zero, ih]
          ring
      have := hm 0 1
      rw [hzero m] at this
      omega
    have hc0 : c ≠ 0 := by
      intro hc_zero
      have hzero : ∀ n : ℕ, (A ^ n) 1 0 = 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
          change (A ^ n) 1 0 * a + (A ^ n) 1 1 * c = 0
          rw [hc_zero, ih]
          ring
      have := hm 1 0
      rw [hzero m] at this
      omega
    have hb1 : 1 ≤ b := by omega
    have hc1 : 1 ≤ c := by omega
    have hbc : 1 ≤ b * c := by nlinarith
    have hDad : D < a * d := by omega
    have hmax : a * d ≤ T / 2 * (T - T / 2) := by
      rcases Int.emod_two_eq_zero_or_one T with hmod | hmod
      · have h2q : T = 2 * (T / 2) := by omega
        nlinarith [sq_nonneg (a - T / 2)]
      · have h2q : T = 2 * (T / 2) + 1 := by omega
        have hsq : 0 ≤ (a - T / 2) * (a - T / 2 - 1) := by
          rcases le_or_gt (a - T / 2) 0 with h | h <;> nlinarith
        nlinarith
    have hTpos : 1 ≤ T := by
      by_contra hle
      have hT0 : T = 0 := by omega
      have ha0 : a = 0 := by omega
      have hd0 : d = 0 := by omega
      have hpar : ∀ n : ℕ, (n % 2 = 0 → (A ^ n) 0 1 = 0) ∧ (n % 2 = 1 → (A ^ n) 0 0 = 0) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          constructor
          · intro hn
            have hn1 : n % 2 = 1 := by omega
            rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
            change (A ^ n) 0 0 * b + (A ^ n) 0 1 * d = 0
            rw [ih.2 hn1, hd0]
            ring
          · intro hn
            have hn0 : n % 2 = 0 := by omega
            rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
            change (A ^ n) 0 0 * a + (A ^ n) 0 1 * c = 0
            rw [ih.1 hn0, ha0]
            ring
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · have := hm 0 1
        rw [(hpar m).1 hm0] at this
        omega
      · have := hm 0 0
        rw [(hpar m).2 hm1] at this
        omega
    exact ⟨hTpos, lt_of_lt_of_le hDad hmax⟩
  · rintro ⟨hT, hD⟩
    let a : ℤ := T / 2
    let d : ℤ := T - T / 2
    let c : ℤ := a * d - D
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; c, d]
    have hc_pos : 1 ≤ c := by
      dsimp [a, d, c]
      omega
    refine ⟨A, ?_, ⟨2, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A] <;> omega
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two]
      · nlinarith
      · omega
      · nlinarith
      · nlinarith
    · rw [Matrix.charpoly_fin_two]
      simp [Matrix.trace, Matrix.det_fin_two, A, Fin.sum_univ_two]
      have had : (a : ℤ[X]) + (d : ℤ[X]) = (T : ℤ[X]) := by
        exact_mod_cast (by omega : a + d = T)
      have hc_eq : (a : ℤ[X]) * (d : ℤ[X]) - (c : ℤ[X]) = (D : ℤ[X]) := by
        exact_mod_cast (by omega : a * d - c = D)
      rw [had, hc_eq]

private lemma fin3_vec_injective {α : Type*} {x₀ x₁ x₂ : α}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) :
    Function.Injective ![x₀, x₁, x₂] := by
  intro a b hab
  fin_cases a <;> fin_cases b <;> dsimp at hab ⊢
  all_goals first | rfl | exact absurd hab h01 | exact absurd hab h01.symm |
    exact absurd hab h02 | exact absurd hab h02.symm |
    exact absurd hab h12 | exact absurd hab h12.symm

private lemma submatrix_vec_eq_A₀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (f : Fin 3 ↪ Fin n) {x₀ x₁ x₂ : Fin n}
    (hf0 : f 0 = x₀) (hf1 : f 1 = x₁) (hf2 : f 2 = x₂)
    (h00 : A x₀ x₀ = 0) (h01 : A x₀ x₁ = 1) (h02 : A x₀ x₂ = 0)
    (h10 : A x₁ x₀ = 0) (h11 : A x₁ x₁ = 0) (h12 : A x₁ x₂ = 1)
    (h20 : A x₂ x₀ = 1) (h21 : A x₂ x₁ = 1) (h22 : A x₂ x₂ = 0) :
    A.submatrix f f = A₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, hf0, hf1, hf2, A₀,
      h00, h01, h02, h10, h11, h12, h20, h21, h22]

private lemma diag_zero_or_one {k : ℕ} (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) (htr1 : A.trace = (k : ℤ))
    (htr3 : (A ^ 3).trace = 3 + (k : ℤ)) :
    ∀ i, A i i = 0 ∨ A i i = 1 := by
  intro i
  by_contra hne
  have hge2 : 2 ≤ A i i := by
    have := hnn i i
    omega
  have h3 : 6 ≤ (A ^ 3).trace - A.trace := by
    have hsum3 : ∑ x : Fin (k + 3), (A x x) ^ 3 ≤ (A ^ 3).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, pow_three, Matrix.mul_apply]
      refine Finset.sum_le_sum fun x _ => ?_
      calc A x x * (A x x * A x x)
          ≤ A x x * ∑ z : Fin (k + 3), A x z * A z x := by
            refine mul_le_mul_of_nonneg_left ?_ (hnn x x)
            exact Finset.single_le_sum (fun z _ => mul_nonneg (hnn x z) (hnn z x))
              (Finset.mem_univ x)
        _ ≤ ∑ y : Fin (k + 3), A x y * ∑ z : Fin (k + 3), A y z * A z x := by
            have h2 := Finset.single_le_sum
              (f := fun y => A x y * ∑ z : Fin (k + 3), A y z * A z x)
              (fun y _ => mul_nonneg (hnn x y) (Finset.sum_nonneg (s := Finset.univ) fun z _ =>
                mul_nonneg (hnn y z) (hnn z x)))
              (Finset.mem_univ x)
            exact h2
    have hdiff : ∑ x : Fin (k + 3), ((A x x) ^ 3 - A x x) =
        (∑ x : Fin (k + 3), (A x x) ^ 3) - A.trace := by
      simp [Matrix.trace, Finset.sum_sub_distrib]
    have hterm_ge : ∀ x : Fin (k + 3), 0 ≤ (A x x) ^ 3 - A x x := by
      intro x
      have hx := hnn x x
      rcases (by omega : A x x = 0 ∨ 1 ≤ A x x) with h0 | h1
      · simp [h0]
      · have hfac : A x x ^ 3 - A x x = (A x x - 1) * (A x x * (A x x + 1)) := by ring
        rw [hfac]
        exact mul_nonneg (by omega) (mul_nonneg hx (by omega))
    have hi6 : 6 ≤ (A i i) ^ 3 - A i i := by
      have hfac : (A i i) ^ 3 - A i i - 6 = (A i i - 2) * (A i i ^ 2 + 2 * A i i + 3) := by ring
      have hpos1 : 0 ≤ A i i - 2 := by omega
      have hpos2 : 0 ≤ A i i ^ 2 + 2 * A i i + 3 := by nlinarith
      linarith [mul_nonneg hpos1 hpos2]
    have hsingle := Finset.single_le_sum (fun x _ => hterm_ge x) (Finset.mem_univ i)
    omega
  omega

private lemma mul_eq_one_of_nonneg {x y : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x * y = 1) : x = 1 ∧ y = 1 := by
  rcases (by omega : x = 0 ∨ x = 1 ∨ 2 ≤ x) with rfl | rfl | hx2
  · simp at hxy
  · simp_all
  · rcases (by omega : y = 0 ∨ 1 ≤ y) with rfl | hy1
    · simp at hxy
    · nlinarith

private lemma unique_two_cycle {k : ℕ} (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) (htr1 : A.trace = (k : ℤ))
    (htr2 : (A ^ 2).trace = 2 + (k : ℤ)) (hdiag_01 : ∀ i, A i i = 0 ∨ A i i = 1) :
    ∃ u v : Fin (k + 3), u ≠ v ∧ A u v = 1 ∧ A v u = 1 ∧
      ∀ i j : Fin (k + 3), i ≠ j → (i, j) ≠ (u, v) → (i, j) ≠ (v, u) → A i j * A j i = 0 := by
  have h2_sum : (∑ i : Fin (k + 3), ∑ j : Fin (k + 3),
      if i = j then 0 else A i j * A j i) = 2 := by
    have h2exp : (A ^ 2).trace = ∑ i : Fin (k + 3), ∑ j : Fin (k + 3), A i j * A j i := by
      simp [Matrix.trace, pow_two, Matrix.mul_apply]
    have hsplit : (∑ i : Fin (k + 3), ∑ j : Fin (k + 3), A i j * A j i) =
        (∑ i : Fin (k + 3), A i i * A i i) +
          ∑ i : Fin (k + 3), ∑ j : Fin (k + 3), if i = j then 0 else A i j * A j i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [ite_true, zero_add]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [(Finset.mem_erase.mp hj).1.symm]
    have hdiag_sq : ∑ i : Fin (k + 3), A i i * A i i = (k : ℤ) := by
      rw [← htr1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hdiag_01 i with h | h <;> simp [h]
    omega
  have h2_exists : ∃ u v : Fin (k + 3), u ≠ v ∧ 1 ≤ A u v * A v u := by
    by_contra hnone
    push Not at hnone
    have h0 : (∑ i : Fin (k + 3), ∑ j : Fin (k + 3),
        if i = j then 0 else A i j * A j i) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      split_ifs with hij
      · rfl
      · have := hnone i j hij
        have := mul_nonneg (hnn i j) (hnn j i)
        omega
    omega
  obtain ⟨u, v, huv, huv_ge⟩ := h2_exists
  have hle2 : A u v * A v u + A v u * A u v ≤
      ∑ i : Fin (k + 3), ∑ j : Fin (k + 3), if i = j then 0 else A i j * A j i := by
    have hpair : ∀ i j, 0 ≤ (if i = j then (0 : ℤ) else A i j * A j i) := by
      intro i j; split_ifs <;> [exact le_refl 0; exact mul_nonneg (hnn i j) (hnn j i)]
    have hsum_u : A u v * A v u ≤ ∑ j : Fin (k + 3), if u = j then 0 else A u j * A j u := by
      have := Finset.single_le_sum (fun j _ => hpair u j) (Finset.mem_univ v)
      simpa [huv] using this
    have hsum_v : A v u * A u v ≤ ∑ j : Fin (k + 3), if v = j then 0 else A v j * A j v := by
      have := Finset.single_le_sum (fun j _ => hpair v j) (Finset.mem_univ u)
      simpa [huv.symm] using this
    have htwo := Finset.add_le_sum (fun i _ => Finset.sum_nonneg (s := Finset.univ) fun j _ => hpair i j)
      (Finset.mem_univ u) (Finset.mem_univ v) huv
    linarith
  rw [mul_comm (A v u) (A u v)] at hle2
  have huv_eq1 : A u v * A v u = 1 := by omega
  obtain ⟨hAu, hAv⟩ := mul_eq_one_of_nonneg (hnn u v) (hnn v u) huv_eq1
  refine ⟨u, v, huv, hAu, hAv, fun i j hij hne1 hne2 => ?_⟩
  by_contra hnz
  have hge1 : 1 ≤ A i j * A j i := by
    have := mul_nonneg (hnn i j) (hnn j i)
    omega
  have hpair : ∀ x y, 0 ≤ (if x = y then (0 : ℤ) else A x y * A y x) := by
    intro x y; split_ifs <;> [exact le_refl 0; exact mul_nonneg (hnn x y) (hnn y x)]
  have hsum_prod : (∑ p : Fin (k + 3) × Fin (k + 3),
      if p.1 = p.2 then 0 else A p.1 p.2 * A p.2 p.1) = 2 := by
    rw [← Finset.sum_product'] at *
    exact h2_sum
  have htri : (if u = v then 0 else A u v * A v u) +
      (if v = u then 0 else A v u * A u v) +
      (if i = j then 0 else A i j * A j i) ≤
      ∑ p : Fin (k + 3) × Fin (k + 3), if p.1 = p.2 then 0 else A p.1 p.2 * A p.2 p.1 := by
    have h12 : (u, v) ≠ (v, u) := by simp [huv]
    have s_sub : ({(u, v), (v, u), (i, j)} : Finset _) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg s_sub (fun p _ _ => hpair p.1 p.2)
    rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton] at hle
    · linarith
    · simp [hne2.symm]
    · simp [h12, hne1.symm]
  rw [hsum_prod] at htri
  rw [mul_comm (A v u) (A u v)] at htri
  simp only [huv, huv.symm, hij, ↓reduceIte, huv_eq1] at htri
  omega

private lemma four_cycle_vanish {k : ℕ} (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) (htr1 : A.trace = (k : ℤ))
    (htr4 : (A ^ 4).trace = 2 + (k : ℤ)) (hdiag_01 : ∀ i, A i i = 0 ∨ A i i = 1)
    {u v : Fin (k + 3)} (huv : u ≠ v) (hAuv : A u v = 1) (hAvu : A v u = 1) :
    ∀ i j l s : Fin (k + 3),
      ¬(i = j ∧ j = l ∧ l = s) → (i, j, l, s) ≠ (u, v, u, v) → (i, j, l, s) ≠ (v, u, v, u) →
      A i j * A j l * A l s * A s i = 0 := by
  have h4_sum : (∑ q : Fin (k + 3) × Fin (k + 3) × Fin (k + 3) × Fin (k + 3),
      A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1) = 2 + (k : ℤ) := by
    rw [← htr4]
    simp only [Matrix.trace, Matrix.diag_apply, show (4 : ℕ) = 2 + 2 from rfl, pow_add, pow_two,
      Matrix.mul_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
  have hterm_nn : ∀ q : Fin (k + 3) × Fin (k + 3) × Fin (k + 3) × Fin (k + 3),
      0 ≤ A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1 := by
    intro q
    exact mul_nonneg (mul_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (hnn _ _)) (hnn _ _)
  let diag4 : Finset (Fin (k + 3) × Fin (k + 3) × Fin (k + 3) × Fin (k + 3)) :=
    Finset.univ.image (fun i => (i, i, i, i))
  have hdiag4_sum : (∑ q ∈ diag4,
      A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1) = (k : ℤ) := by
    rw [Finset.sum_image]
    · rw [← htr1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hdiag_01 i with h | h <;> simp [h]
    · intro x _ y _ hxy; simpa using hxy
  let special : Finset (Fin (k + 3) × Fin (k + 3) × Fin (k + 3) × Fin (k + 3)) :=
    insert (u, v, u, v) (insert (v, u, v, u) diag4)
  have hu_not : (u, v, u, v) ∉ diag4 := by simp [diag4, huv]
  have hv_not : (v, u, v, u) ∉ diag4 := by simp [diag4, huv.symm]
  have huv_not : (u, v, u, v) ≠ (v, u, v, u) := by simp [huv]
  have hspec_sum : (∑ q ∈ special,
      A q.1 q.2.1 * A q.2.1 q.2.2.1 * A q.2.2.1 q.2.2.2 * A q.2.2.2 q.1) = 2 + (k : ℤ) := by
    rw [Finset.sum_insert, Finset.sum_insert, hdiag4_sum]
    · simp [hAuv, hAvu]; ring
    · exact hv_not
    · simp [huv_not, hu_not]
  intro i j l s hnd hnu hnv
  let q0 := (i, j, l, s)
  have hq0_not : q0 ∉ special := by
    simp only [special, Finset.mem_insert, diag4, Finset.mem_image, Finset.mem_univ, true_and,
      not_or, not_exists]
    refine ⟨hnu, hnv, fun x hx => hnd ?_⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := by simpa [q0] using hx
    exact ⟨rfl, rfl, rfl⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := insert q0 special)
    (Finset.subset_univ _) (fun q _ _ => hterm_nn q)
  rw [Finset.sum_insert hq0_not, hspec_sum, h4_sum] at hle
  have hnn_q0 := hterm_nn q0
  dsimp only [q0] at hle hnn_q0
  linarith

private lemma exists_submatrix_A0 {k : ℕ} (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hnn : ∀ i j, 0 ≤ A i j) (htr1 : A.trace = (k : ℤ))
    (htr3 : (A ^ 3).trace = 3 + (k : ℤ)) (hdiag_01 : ∀ i, A i i = 0 ∨ A i i = 1)
    {u v : Fin (k + 3)} (huv : u ≠ v) (hAuv : A u v = 1) (hAvu : A v u = 1)
    (hother2 : ∀ i j : Fin (k + 3), i ≠ j → (i, j) ≠ (u, v) → (i, j) ≠ (v, u) → A i j * A j i = 0)
    (h4_vanish : ∀ i j l s : Fin (k + 3),
      ¬(i = j ∧ j = l ∧ l = s) → (i, j, l, s) ≠ (u, v, u, v) → (i, j, l, s) ≠ (v, u, v, u) →
      A i j * A j l * A l s * A s i = 0) :
    ∃ f : Fin 3 ↪ Fin (k + 3),
      A.submatrix f f = A₀ ∧
      Set.range f = (Finset.univ.filter (fun i => A i i = 0) : Set (Fin (k + 3))) ∧
      (Finset.univ.filter (fun i => A i i = 0)).card = 3 := by
  have hAuu : A u u = 0 := by
    by_contra hne
    have hu1 : A u u = 1 := by rcases hdiag_01 u with h | h <;> [contradiction; exact h]
    have h0 := h4_vanish u u v u (by simp [huv]) (by simp [huv]) (by simp [huv])
    simp [hu1, hAuv, hAvu] at h0
  have hAvv : A v v = 0 := by
    by_contra hne
    have hv1 : A v v = 1 := by rcases hdiag_01 v with h | h <;> [contradiction; exact h]
    have h0 := h4_vanish v v u v (by simp [huv.symm]) (by simp [huv.symm]) (by simp [huv.symm])
    simp [hv1, hAuv, hAvu] at h0
  have h3_in_T : ∀ i j l : Fin (k + 3), ¬(i = j ∧ j = l) →
      A i j * A j l * A l i ≠ 0 → A i i = 0 ∧ A j j = 0 ∧ A l l = 0 := by
    intro i j l hnd hnz
    have hne_i : A i i = 0 := by
      by_contra hi
      have hi1 : A i i = 1 := by rcases hdiag_01 i with h | h <;> [contradiction; exact h]
      have h0 := h4_vanish i i j l (by intro ⟨_, h2, h3⟩; exact hnd ⟨h2, h3⟩)
        (by intro h; simp only [Prod.mk.injEq] at h; exact huv (h.1.symm.trans h.2.1))
        (by intro h; simp only [Prod.mk.injEq] at h; exact huv.symm (h.1.symm.trans h.2.1))
      have hmul : A i i * A i j * A j l * A l i = 0 := h0
      rw [hi1, one_mul] at hmul
      exact hnz hmul
    have hne_j : A j j = 0 := by
      by_contra hj
      have hj1 : A j j = 1 := by rcases hdiag_01 j with h | h <;> [contradiction; exact h]
      have h0 := h4_vanish j j l i (by intro ⟨_, h2, h3⟩; exact hnd ⟨h3.symm.trans h2.symm, h2⟩)
        (by intro h; simp only [Prod.mk.injEq] at h; exact huv (h.1.symm.trans h.2.1))
        (by intro h; simp only [Prod.mk.injEq] at h; exact huv.symm (h.1.symm.trans h.2.1))
      have hmul : A j j * A j l * A l i * A i j = 0 := h0
      rw [hj1, one_mul] at hmul
      apply hnz
      nlinarith [hnn i j, hnn j l, hnn l i]
    have hne_l : A l l = 0 := by
      by_contra hl
      have hl1 : A l l = 1 := by rcases hdiag_01 l with h | h <;> [contradiction; exact h]
      have h0 := h4_vanish l l i j (by intro ⟨_, h2, h3⟩; exact hnd ⟨h3, h3.symm.trans h2.symm⟩)
        (by intro h; simp only [Prod.mk.injEq] at h; exact huv (h.1.symm.trans h.2.1))
        (by intro h; simp only [Prod.mk.injEq] at h; exact huv.symm (h.1.symm.trans h.2.1))
      have hmul : A l l * A l i * A i j * A j l = 0 := h0
      rw [hl1, one_mul] at hmul
      apply hnz
      nlinarith [hnn i j, hnn j l, hnn l i]
    exact ⟨hne_i, hne_j, hne_l⟩
  let Tset : Finset (Fin (k + 3)) := Finset.univ.filter (fun i => A i i = 0)
  have hTcard : Tset.card = 3 := by
    have hS : (Finset.univ.filter (fun i => A i i = 1)).card = k := by
      have hsum : (∑ i : Fin (k + 3), A i i) =
          ((Finset.univ.filter (fun i => A i i = 1)).card : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => A i i = 1)]
        have h1 : (∑ i ∈ Finset.univ.filter (fun i => A i i = 1), A i i) =
            ((Finset.univ.filter (fun i => A i i = 1)).card : ℤ) := by
          rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2]
          simp
        have h0 : (∑ i ∈ Finset.univ.filter (fun i => ¬A i i = 1), A i i) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hne1 := (Finset.mem_filter.mp hi).2
          rcases hdiag_01 i with h | h <;> [exact h; exact absurd h hne1]
        omega
      rw [Matrix.trace] at htr1
      simp only [Matrix.diag_apply] at htr1
      omega
    have hdisj : Disjoint Tset (Finset.univ.filter (fun i => A i i = 1)) := by
      rw [Finset.disjoint_filter]
      intro i _ h0 h1
      omega
    have hunion : Tset ∪ Finset.univ.filter (fun i => A i i = 1) = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Tset]
      exact hdiag_01 i
    have hpart := congr_arg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, Fintype.card_fin] at hpart
    omega
  have huT : u ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hAuu⟩
  have hvT : v ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hAvv⟩
  have hT_erase : (Tset.erase u |>.erase v).card = 1 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem huT, hTcard]
    exact Finset.mem_erase.mpr ⟨huv.symm, hvT⟩
  obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hT_erase
  have ht_mem : t ∈ (Tset.erase u).erase v := by rw [ht_eq]; exact Finset.mem_singleton_self t
  have htv : t ≠ v := (Finset.mem_erase.mp ht_mem).1
  have htu : t ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).1
  have htT : t ∈ Tset := (Finset.mem_erase.mp (Finset.mem_erase.mp ht_mem).2).2
  have hAtt : A t t = 0 := (Finset.mem_filter.mp htT).2
  have hT_sub : ∀ x ∈ Tset, x = u ∨ x = v ∨ x = t := by
    intro x hx
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr (Or.inl hxv)
      · have hxin : x ∈ (Tset.erase u).erase v :=
          Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, hx⟩⟩
        rw [ht_eq, Finset.mem_singleton] at hxin
        exact Or.inr (Or.inr hxin)
  have h3_sum : 3 * (A u v * A v t * A t u) + 3 * (A u t * A t v * A v u) = 3 := by
    have h3exp : (A ^ 3).trace =
        ∑ p : Fin (k + 3) × Fin (k + 3) × Fin (k + 3), A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1 := by
      simp only [Matrix.trace, Matrix.diag_apply, show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_two,
        pow_one, Matrix.mul_apply, Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
    have hdiag3 : (∑ i : Fin (k + 3), A i i * A i i * A i i) = (k : ℤ) := by
      rw [← htr1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hdiag_01 i with h | h <;> simp [h]
    let cyc : Finset (Fin (k + 3) × Fin (k + 3) × Fin (k + 3)) :=
      {(u, v, t), (v, t, u), (t, u, v), (u, t, v), (t, v, u), (v, u, t)} ∪
      Finset.univ.image (fun i => (i, i, i))
    have hother3 : ∀ p : Fin (k + 3) × Fin (k + 3) × Fin (k + 3),
        p ∉ cyc → A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1 = 0 := by
      rintro ⟨i, j, l⟩ hp
      by_contra hnz
      have hnd : ¬(i = j ∧ j = l) := by
        rintro ⟨rfl, rfl⟩
        apply hp
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      obtain ⟨hi0, hj0, hl0⟩ := h3_in_T i j l hnd hnz
      have hiT : i ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi0⟩
      have hjT : j ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩
      have hlT : l ∈ Tset := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl0⟩
      have hij : i ≠ j := by
        rintro rfl
        rw [hi0, zero_mul, zero_mul] at hnz
        exact hnz rfl
      have hjl : j ≠ l := by
        rintro rfl
        rw [hj0, mul_zero, zero_mul] at hnz
        exact hnz rfl
      have hli : l ≠ i := by
        rintro rfl
        rw [hi0, mul_zero] at hnz
        exact hnz rfl
      apply hp
      rcases hT_sub i hiT with rfl | rfl | rfl <;>
      rcases hT_sub j hjT with rfl | rfl | rfl <;>
      rcases hT_sub l hlT with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hij
      | exact absurd rfl hjl
      | exact absurd rfl hli
      | exact Finset.mem_union_left _ (by simp)
    rw [← Finset.sum_subset (Finset.subset_univ cyc) (fun p _ hp => hother3 p hp)] at h3exp
    have hdisj : Disjoint
        ({(u, v, t), (v, t, u), (t, u, v), (u, t, v), (t, v, u), (v, u, t)} :
          Finset (Fin (k + 3) × Fin (k + 3) × Fin (k + 3)))
        (Finset.univ.image (fun i => (i, i, i))) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hp2
      obtain ⟨i, rfl⟩ := hp2
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp1
      rcases hp1 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
        ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
      · exact huv rfl
      · exact htv.symm rfl
      · exact htu rfl
      · exact htu.symm rfl
      · exact htv rfl
      · exact huv.symm rfl
    rw [Finset.sum_union hdisj, Finset.sum_image (by intro x _ y _ h; simpa using h)] at h3exp
    have h6_dist :
        (∑ p ∈ ({(u, v, t), (v, t, u), (t, u, v), (u, t, v), (t, v, u), (v, u, t)} :
          Finset (Fin (k + 3) × Fin (k + 3) × Fin (k + 3))),
          A p.1 p.2.1 * A p.2.1 p.2.2 * A p.2.2 p.1) =
        3 * (A u v * A v t * A t u) + 3 * (A u t * A t v * A v u) := by
      repeat rw [Finset.sum_insert]
      · rw [Finset.sum_singleton]; ring
      all_goals simp [huv, huv.symm, htu, htu.symm, htv, htv.symm]
    rw [h6_dist, hdiag3] at h3exp
    omega
  have hcase : (A v t = 1 ∧ A t u = 1 ∧ A u t = 0 ∧ A t v = 0) ∨
      (A u t = 1 ∧ A t v = 1 ∧ A t u = 0 ∧ A v t = 0) := by
    have hnn1 : 0 ≤ A u v * A v t * A t u := mul_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (hnn _ _)
    have hnn2 : 0 ≤ A u t * A t v * A v u := mul_nonneg (mul_nonneg (hnn _ _) (hnn _ _)) (hnn _ _)
    rcases (by omega : A u v * A v t * A t u = 1 ∨ A u t * A t v * A v u = 1) with h1 | h1
    · left
      rw [hAuv, one_mul] at h1
      obtain ⟨hAvt, hAtu⟩ := mul_eq_one_of_nonneg (hnn v t) (hnn t u) h1
      have hAut : A u t = 0 := by
        have := hother2 u t htu.symm (by simp [htv]) (by simp [htu])
        rw [hAtu, mul_one] at this
        exact this
      have hAtv : A t v = 0 := by
        have := hother2 v t htv.symm (by simp [htv]) (by simp [htu])
        rw [hAvt, one_mul] at this
        exact this
      exact ⟨hAvt, hAtu, hAut, hAtv⟩
    · right
      rw [hAvu, mul_one] at h1
      obtain ⟨hAut, hAtv⟩ := mul_eq_one_of_nonneg (hnn u t) (hnn t v) h1
      have hAtu : A t u = 0 := by
        have := hother2 u t htu.symm (by simp [htv]) (by simp [htu])
        rw [hAut, one_mul] at this
        exact this
      have hAvt : A v t = 0 := by
        have := hother2 v t htv.symm (by simp [htv]) (by simp [htu])
        rw [hAtv, mul_one] at this
        exact this
      exact ⟨hAut, hAtv, hAtu, hAvt⟩
  rcases hcase with ⟨hAvt, hAtu, hAut, hAtv⟩ | ⟨hAut, hAtv, hAtu, hAvt⟩
  · let f : Fin 3 ↪ Fin (k + 3) :=
      ⟨![t, u, v], fin3_vec_injective htu htv huv⟩
    refine ⟨f, submatrix_vec_eq_A₀ A f rfl rfl rfl
      hAtt hAtu hAtv hAut hAuu hAuv hAvt hAvu hAvv, ?_, hTcard⟩
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a <;> assumption
    · intro hx
      rcases hT_sub x hx with rfl | rfl | rfl
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
  · let f : Fin 3 ↪ Fin (k + 3) :=
      ⟨![t, v, u], fin3_vec_injective htv htu huv.symm⟩
    refine ⟨f, submatrix_vec_eq_A₀ A f rfl rfl rfl
      hAtt hAtv hAtu hAvt hAvv hAvu hAut hAuv hAuu, ?_, hTcard⟩
    ext x
    simp only [Set.mem_range, Finset.mem_coe]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a <;> assumption
    · intro hx
      rcases hT_sub x hx with rfl | rfl | rfl
      · exact ⟨2, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩

private lemma example_classification : OMA.S_mo_196691.ExampleClassification := by
  intro k
  constructor
  · rintro ⟨A, hnn, ⟨m, hm⟩, hcp⟩
    by_contra hk0
    have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have htr1 : A.trace = (k : ℤ) := by
      have h := trace_pow_eq_A₀ A hcp 1
      have h0 : A₀.trace = 0 := by simp [A₀, Matrix.trace, Fin.sum_univ_three]
      simpa [h0] using h
    have htr2 : (A ^ 2).trace = 2 + (k : ℤ) := by
      have h := trace_pow_eq_A₀ A hcp 2
      have h0 : (A₀ ^ 2).trace = 2 := by
        simp [A₀, pow_two, Matrix.trace, Fin.sum_univ_three]
      simpa [h0] using h
    have htr3 : (A ^ 3).trace = 3 + (k : ℤ) := by
      have h := trace_pow_eq_A₀ A hcp 3
      have h0 : (A₀ ^ 3).trace = 3 := by
        simp [A₀, pow_succ, Matrix.trace, Fin.sum_univ_three]
      simpa [h0] using h
    have htr4 : (A ^ 4).trace = 2 + (k : ℤ) := by
      have h := trace_pow_eq_A₀ A hcp 4
      have h0 : (A₀ ^ 4).trace = 2 := by
        simp [A₀, pow_succ, Matrix.trace, Fin.sum_univ_three]
      simpa [h0] using h
    have hdiag_01 := diag_zero_or_one A hnn htr1 htr3
    obtain ⟨u, v, huv, hAuv, hAvu, hother2⟩ :=
      unique_two_cycle A hnn htr1 htr2 hdiag_01
    have h4_vanish := four_cycle_vanish A hnn htr1 htr4 hdiag_01 huv hAuv hAvu
    obtain ⟨f, hsub, hrange, hTcard⟩ :=
      exists_submatrix_A0 A hnn htr1 htr3 hdiag_01 huv hAuv hAvu hother2 h4_vanish
    let Tset : Finset (Fin (k + 3)) := Finset.univ.filter (fun i => A i i = 0)
    have hcomp_card : (Finset.univ \ Finset.univ.image f).card = k := by
      have himg : Finset.univ.image f = Tset := by
        ext x
        rw [Finset.mem_image]
        have hx : x ∈ Set.range f ↔ x ∈ Tset := by rw [hrange]; exact Finset.mem_coe
        simpa [Set.mem_range] using hx
      rw [himg, Finset.card_sdiff_of_subset (Finset.subset_univ Tset), Finset.card_univ,
        Fintype.card_fin, hTcard]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ \ Finset.univ.image f).card)
    have hw_not_mem : w ∉ Finset.univ.image f := (Finset.mem_sdiff.mp hw).2
    have hw_not_T : w ∉ Tset := by
      rw [← Finset.mem_coe, ← hrange]
      simpa using hw_not_mem
    have hAww : A w w = 1 := by
      rcases hdiag_01 w with h | h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩) hw_not_T
      · exact h
    have hw_ne_f0 : w ≠ f 0 := fun h => hw_not_mem (h ▸ Finset.mem_image_of_mem f (Finset.mem_univ 0))
    have h2m_w : 2 ≤ (A ^ (2 * m)) w w := by
      rw [two_mul, pow_add, Matrix.mul_apply]
      have h1 : 1 ≤ (A ^ m) w w * (A ^ m) w w := by
        nlinarith [hm w w]
      have h2 : 1 ≤ (A ^ m) w (f 0) * (A ^ m) (f 0) w := by
        nlinarith [hm w (f 0), hm (f 0) w]
      have hsum := Finset.add_le_sum (fun j _ => mul_nonneg (hm w j).le (hm j w).le)
        (Finset.mem_univ w) (Finset.mem_univ (f 0)) hw_ne_f0
      linarith
    have hge1_other : ∀ i ∈ Finset.univ \ Finset.univ.image f, 1 ≤ (A ^ (2 * m)) i i := by
      intro i hi
      have hi_not_T : i ∉ Tset := by
        rw [← Finset.mem_coe, ← hrange]
        simpa using (Finset.mem_sdiff.mp hi).2
      have hAii : A i i = 1 := by
        rcases hdiag_01 i with h | h
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi_not_T
        · exact h
      exact pow_diag_ge_one A hnn hAii (2 * m)
    have htr_2m_ge : (A₀ ^ (2 * m)).trace + (k : ℤ) + 1 ≤ (A ^ (2 * m)).trace := by
      have hsplit_tr : (A ^ (2 * m)).trace =
          ∑ i ∈ Finset.univ \ Finset.univ.image f, (A ^ (2 * m)) i i +
            ∑ i ∈ Finset.univ.image f, (A ^ (2 * m)) i i := by
        rw [Matrix.trace, ← Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image f))]
        rfl
      have hT_le : (A₀ ^ (2 * m)).trace ≤ ∑ i ∈ Finset.univ.image f, (A ^ (2 * m)) i i := by
        rw [Finset.sum_image (fun x _ y _ hxy => f.injective hxy)]
        rw [← hsub]
        refine Finset.sum_le_sum fun a _ => ?_
        exact submatrix_pow_le A hnn f (2 * m) a a
      have hS_ge : (k : ℤ) + 1 ≤ ∑ i ∈ Finset.univ \ Finset.univ.image f, (A ^ (2 * m)) i i := by
        rw [← Finset.add_sum_erase _ _ hw]
        have hrest : (k : ℤ) - 1 ≤ ∑ i ∈ (Finset.univ \ Finset.univ.image f).erase w, (A ^ (2 * m)) i i := by
          have h1 : ∀ i ∈ (Finset.univ \ Finset.univ.image f).erase w, (1 : ℤ) ≤ (A ^ (2 * m)) i i :=
            fun i hi => hge1_other i (Finset.mem_of_mem_erase hi)
          have hle := Finset.sum_le_sum h1
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hw, hcomp_card] at hle
          omega
        omega
      linarith [hsplit_tr, hT_le, hS_ge]
    have htr_2m_eq := trace_pow_eq_A₀ A hcp (2 * m)
    omega
  · rintro rfl
    refine ⟨A₀, ?_, ⟨5, ?_⟩, by simpa using A₀_charpoly⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A₀]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A₀, pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

end Mo196691

theorem OMA.solution : type_of% @OMA.S_mo_196691.main :=
  ⟨Mo196691.example_classification, Mo196691.quadratic_classification⟩
