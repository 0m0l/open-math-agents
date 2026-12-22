import OMAStatements.S_mo_173196

open Matrix OMA.S_mo_173196

namespace OMA.P_mo_173196

private abbrev Jm := OMA.S_mo_173196.J

private lemma equiv_of_rel {α β : Type*} (R : α → β → Prop)
    (hExB : ∀ a, ∃ b, R a b) (hExA : ∀ b, ∃ a, R a b)
    (hUniqB : ∀ a b₁ b₂, R a b₁ → R a b₂ → b₁ = b₂) (hUniqA : ∀ a₁ a₂ b, R a₁ b → R a₂ b → a₁ = a₂) :
    ∃ e : α ≃ β, ∀ a b, e a = b ↔ R a b := by
  classical
  refine ⟨⟨fun a => (hExB a).choose, fun b => (hExA b).choose,
    fun a => hUniqA _ _ _ (hExA _).choose_spec (hExB a).choose_spec,
    fun b => hUniqB _ _ _ (hExB _).choose_spec (hExA b).choose_spec⟩,
    fun a b => ⟨fun h => h ▸ (hExB a).choose_spec, fun h => hUniqB a _ b (hExB a).choose_spec h⟩⟩

private lemma j_mul_j (p q : ℕ) : Jm p q * Jm p q = 1 := (JUnit p q).mul_inv

private lemma jr_mul_jr (p q : ℕ) : JR p q * JR p q = 1 := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hp : i.1 < p <;> simp [JR, hp]
  · simp [JR, hij]

private lemma j_eq_map (p q : ℕ) : Jm p q = (JR p q).map Complex.ofReal := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hp : i.1 < p <;> simp [S_mo_173196.J, JR, hp]
  · simp [S_mo_173196.J, JR, hij]

private lemma j_conj (p q : ℕ) : (Jm p q).map (starRingEnd ℂ) = Jm p q := by rw [j_eq_map]; ext i j; simp

private lemma j_conjTranspose (p q : ℕ) : (Jm p q)ᴴ = Jm p q := by
  ext i j; by_cases hij : i = j
  · subst hij; by_cases hp : i.1 < p <;> simp [S_mo_173196.J, hp]
  · simp [Matrix.conjTranspose_apply, S_mo_173196.J, hij, Ne.symm hij]

private lemma j_det_ne_zero (p q : ℕ) : (Jm p q).det ≠ 0 := fun h => by
  have h1 := congrArg Matrix.det (j_mul_j p q); rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at h1; exact zero_ne_one h1

private lemma jr_det_sq (p q : ℕ) : (JR p q).det * (JR p q).det = 1 := by rw [← Matrix.det_mul, jr_mul_jr, Matrix.det_one]

private lemma map_mul_rh {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (A B : Matrix (Fin n) (Fin n) R) : (A * B).map f = A.map f * B.map f :=
  (RingHom.mapMatrix f).map_mul A B

private lemma map_det_rh {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) : (A.map f).det = f A.det :=
  (RingHom.map_det f A).symm

private lemma sym_cong_inv {R : Type*} [CommRing R] {n : ℕ} (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) (h : M₂ = P.valᵀ * M₁ * P.val) : M₁ = (P⁻¹).valᵀ * M₂ * (P⁻¹).val := by
  have hT : (P⁻¹).valᵀ * P.valᵀ = 1 := by rw [← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one]
  calc M₁ = ((P⁻¹).valᵀ * P.valᵀ) * M₁ * (P.val * (P⁻¹).val) := by rw [hT, P.mul_inv, Matrix.one_mul, Matrix.mul_one]
    _ = (P⁻¹).valᵀ * (P.valᵀ * M₁ * P.val) * (P⁻¹).val := by simp only [Matrix.mul_assoc]
    _ = (P⁻¹).valᵀ * M₂ * (P⁻¹).val := by rw [h]

private lemma sym_cong_cancel {R : Type*} [CommRing R] {n : ℕ} (P : (Matrix (Fin n) (Fin n) R)ˣ)
    (X : Matrix (Fin n) (Fin n) R) : P.valᵀ * ((P⁻¹).valᵀ * X * (P⁻¹).val) * P.val = X :=
  (sym_cong_inv P⁻¹ X _ (by simp)).symm

private lemma herm_cong_inv {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (M₁ M₂ : Matrix (Fin n) (Fin n) ℂ) (h : M₂ = P.valᴴ * M₁ * P.val) : M₁ = (P⁻¹).valᴴ * M₂ * (P⁻¹).val := by
  have hH : (P⁻¹).valᴴ * P.valᴴ = 1 := by rw [← Matrix.conjTranspose_mul, P.mul_inv, Matrix.conjTranspose_one]
  calc M₁ = ((P⁻¹).valᴴ * P.valᴴ) * M₁ * (P.val * (P⁻¹).val) := by rw [hH, P.mul_inv, Matrix.one_mul, Matrix.mul_one]
    _ = (P⁻¹).valᴴ * (P.valᴴ * M₁ * P.val) * (P⁻¹).val := by simp only [Matrix.mul_assoc]
    _ = (P⁻¹).valᴴ * M₂ * (P⁻¹).val := by rw [h]

private def realToComplexGL {n : ℕ} : (Matrix (Fin n) (Fin n) ℝ)ˣ →* (Matrix (Fin n) (Fin n) ℂ)ˣ :=
  Units.map (RingHom.mapMatrix Complex.ofRealHom).toMonoidHom

private lemma realToComplexGL_conj {n : ℕ} (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) :
    (realToComplexGL P).val.map (starRingEnd ℂ) = (realToComplexGL P).val := by
  ext i j; simp [realToComplexGL, RingHom.mapMatrix_apply]

private lemma map_ofReal_inj {n : ℕ} :
    Function.Injective (fun A : Matrix (Fin n) (Fin n) ℝ => A.map Complex.ofReal) := fun _ _ h => by
  ext i j; exact Complex.ofReal_injective (congrArg (fun X => X i j) h)

private lemma unit_of_conj_real {n : ℕ} (M : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hM : M.val.map (starRingEnd ℂ) = M.val) : ∃ P : (Matrix (Fin n) (Fin n) ℝ)ˣ, realToComplexGL P = M := by
  have hMinv : (M⁻¹).val.map (starRingEnd ℂ) = (M⁻¹).val := by
    have h1 : M.val * (M⁻¹).val.map (starRingEnd ℂ) = 1 := by rw [← hM, ← map_mul_rh, M.mul_inv]; simp
    simpa [Matrix.mul_assoc, M.inv_mul] using congrArg (fun X => (M⁻¹).val * X) h1
  let Pr := M.val.map Complex.re; let Qr := (M⁻¹).val.map Complex.re
  have hPeq : Pr.map Complex.ofReal = M.val := by ext i j; exact Complex.conj_eq_iff_re.mp (congrArg (fun X => X i j) hM)
  have hQeq : Qr.map Complex.ofReal = (M⁻¹).val := by ext i j; exact Complex.conj_eq_iff_re.mp (congrArg (fun X => X i j) hMinv)
  refine ⟨⟨Pr, Qr, map_ofReal_inj (by
    change (Pr * Qr).map Complex.ofRealHom = (1 : Matrix _ _ ℝ).map Complex.ofRealHom
    rw [map_mul_rh]; change Pr.map Complex.ofReal * Qr.map Complex.ofReal = _; rw [hPeq, hQeq, M.mul_inv]; simp),
    map_ofReal_inj (by
    change (Qr * Pr).map Complex.ofRealHom = (1 : Matrix _ _ ℝ).map Complex.ofRealHom
    rw [map_mul_rh]; change Qr.map Complex.ofReal * Pr.map Complex.ofReal = _; rw [hPeq, hQeq, M.inv_mul]; simp)⟩, Units.ext hPeq⟩

private lemma gl_hilbert90 {n : ℕ} (a : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (ha : a.val * a.val.map (starRingEnd ℂ) = 1) :
    ∃ g : (Matrix (Fin n) (Fin n) ℂ)ˣ, a.val = (g⁻¹).val * g.val.map (starRingEnd ℂ) := by
  let B := a.val.map (starRingEnd ℂ)
  have hBa : B * a.val = 1 := by
    have haB : B = (a⁻¹).val := by simpa [Matrix.mul_assoc, a.inv_mul] using congrArg (fun X => (a⁻¹).val * X) ha
    rw [haB, a.inv_mul]
  let p := (-B).charpoly; let f : ℕ → ℂ := fun k => (1 + (k : ℂ) * Complex.I) / (1 - (k : ℂ) * Complex.I)
  have hden : ∀ k : ℕ, (1 - (k : ℂ) * Complex.I) ≠ 0 := fun k h => by have := congrArg Complex.re h; simp at this
  have hfinj : Function.Injective f := fun k₁ k₂ hk => by
    dsimp [f] at hk; rw [div_eq_div_iff (hden k₁) (hden k₂)] at hk
    have him := congrArg Complex.im hk; simp at him; exact Nat.cast_injective (R := ℝ) (by linarith)
  obtain ⟨u, ⟨k, rfl⟩, hu⟩ := (Set.infinite_range_of_injective hfinj).exists_notMem_finite p.roots.finite_toSet
  have hdetu : (f k • (1 : Matrix (Fin n) (Fin n) ℂ) + B).det ≠ 0 := by
    have hp0 : p ≠ 0 := (Matrix.charpoly_monic (-B)).ne_zero
    simpa [p, Matrix.eval_charpoly, sub_neg_eq_add, Matrix.smul_one_eq_diagonal] using mt (Polynomial.mem_roots hp0).mpr hu
  let t : ℂ := 1 + (k : ℂ) * Complex.I
  have hst : (starRingEnd ℂ) t = 1 - (k : ℂ) * Complex.I := by apply Complex.ext <;> simp [t]
  let G := t • (1 : Matrix (Fin n) (Fin n) ℂ) + (starRingEnd ℂ) t • B
  have hGeq : G = (starRingEnd ℂ) t • (f k • 1 + B) := by dsimp [G, t, f]; rw [smul_add, smul_smul, hst, mul_div_cancel₀ _ (hden k)]
  let g := Matrix.nonsingInvUnit G (by rw [hGeq, Matrix.det_smul]; exact IsUnit.mk0 _ (mul_ne_zero (pow_ne_zero _ (hst ▸ hden k)) hdetu))
  refine ⟨g, ?_⟩
  have hGa : g.val * a.val = g.val.map (starRingEnd ℂ) := by
    change G * a.val = G.map (starRingEnd ℂ)
    have hBB : B.map (starRingEnd ℂ) = a.val := by ext i j; simp [B]
    calc G * a.val = t • a.val + (starRingEnd ℂ) t • (B * a.val) := by simp [G, Matrix.add_mul]
      _ = t • a.val + (starRingEnd ℂ) t • 1 := by rw [hBa]
      _ = G.map (starRingEnd ℂ) := by ext i j; by_cases hij : i = j <;> simp [G, B, hij, add_comm]
  simpa [Matrix.mul_assoc, g.inv_mul] using congrArg (fun X => (g⁻¹).val * X) hGa

private lemma conj_ginv_eq {n : ℕ} (a g : (Matrix (Fin n) (Fin n) ℂ)ˣ)
    (hg : a.val = (g⁻¹).val * g.val.map (starRingEnd ℂ)) : (g⁻¹).val.map (starRingEnd ℂ) = (a⁻¹).val * (g⁻¹).val := by
  have hconj_g : g.val.map (starRingEnd ℂ) = g.val * a.val := by
    simpa [Matrix.mul_assoc, g.mul_inv] using (congrArg (fun X => g.val * X) hg).symm
  have h1 : (g⁻¹).val.map (starRingEnd ℂ) * g.val.map (starRingEnd ℂ) = 1 := by rw [← map_mul_rh, g.inv_mul]; simp
  rw [hconj_g] at h1
  calc (g⁻¹).val.map (starRingEnd ℂ) = (g⁻¹).val.map (starRingEnd ℂ) * (g.val * a.val) * (a⁻¹).val * (g⁻¹).val := by
          simp only [Matrix.mul_assoc, a.mul_inv, Matrix.mul_one, g.mul_inv]
    _ = (a⁻¹).val * (g⁻¹).val := by rw [h1, Matrix.one_mul]

private lemma so_form_of_split (p q : ℕ) (a : Cocycle (SO_C p q) (σ_SO p q))
    (g : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ) (hg : a.1.1.val = (g⁻¹).val * g.val.map (starRingEnd ℂ)) :
    ∃ M : RealForm p q, M.1.map Complex.ofReal = (g⁻¹).valᵀ * Jm p q * (g⁻¹).val := by
  let M_C := (g⁻¹).valᵀ * Jm p q * (g⁻¹).val
  have hMC_conj : M_C.map (starRingEnd ℂ) = M_C := by
    have hainv_SO : ((a.1.1⁻¹).val)ᵀ * Jm p q * (a.1.1⁻¹).val = Jm p q := by simpa using (a.1⁻¹).2.2
    calc M_C.map (starRingEnd ℂ) = ((g⁻¹).val.map (starRingEnd ℂ))ᵀ * (Jm p q).map (starRingEnd ℂ) * (g⁻¹).val.map (starRingEnd ℂ) := by
            simp [M_C, Matrix.transpose_map, map_mul_rh]
      _ = (g⁻¹).valᵀ * (((a.1.1⁻¹).val)ᵀ * Jm p q * (a.1.1⁻¹).val) * (g⁻¹).val := by
            rw [conj_ginv_eq a.1.1 g hg, j_conj]; simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = M_C := by rw [hainv_SO]
  let M_R := M_C.map Complex.re
  have hMR_eq : M_R.map Complex.ofReal = M_C := by ext i j; exact Complex.conj_eq_iff_re.mp (congrArg (fun X => X i j) hMC_conj)
  have hMR_sym : M_Rᵀ = M_R := map_ofReal_inj (by
    have hJRt : ((JR p q).map Complex.ofReal)ᵀ = (JR p q).map Complex.ofReal := by rw [← Matrix.transpose_map]; simp [JR]
    calc (M_Rᵀ).map Complex.ofReal = (M_R.map Complex.ofReal)ᵀ := by rw [Matrix.transpose_map]
      _ = M_Cᵀ := by rw [hMR_eq]
      _ = M_C := by simp [M_C, Matrix.transpose_mul, j_eq_map, hJRt, Matrix.mul_assoc]
      _ = M_R.map Complex.ofReal := hMR_eq.symm)
  have hg_conj_det : (starRingEnd ℂ) g.val.det = g.val.det := by
    have hconj_g : g.val.map (starRingEnd ℂ) = g.val * a.1.1.val := by
      simpa [Matrix.mul_assoc, g.mul_inv] using (congrArg (fun X => g.val * X) hg).symm
    have := congrArg Matrix.det hconj_g; rwa [map_det_rh, Matrix.det_mul, a.1.2.1, mul_one] at this
  let c : ℝ := ((g⁻¹).val.det).re
  have hmul : g.val.det * (g⁻¹).val.det = 1 := by rw [← Matrix.det_mul, g.mul_inv, Matrix.det_one]
  have hginv_conj : (starRingEnd ℂ) (g⁻¹).val.det = (g⁻¹).val.det := by
    have h2 := congrArg (starRingEnd ℂ) hmul; rw [map_mul, map_one, hg_conj_det] at h2
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hmul) (h2.trans hmul.symm)
  have hc_eq : (c : ℂ) = (g⁻¹).val.det := Complex.conj_eq_iff_re.mp hginv_conj
  have hc0 : c ≠ 0 := fun h0 => by have h1 := hmul; rw [← hc_eq, h0, Complex.ofReal_zero, mul_zero] at h1; exact zero_ne_one h1
  have hMR_det : M_R.det = c ^ 2 * (JR p q).det := Complex.ofReal_injective (by
    change Complex.ofRealHom M_R.det = ((c ^ 2 * (JR p q).det : ℝ) : ℂ)
    rw [← map_det_rh Complex.ofRealHom M_R]; change (M_R.map Complex.ofReal).det = _
    rw [hMR_eq]; simp only [M_C, Matrix.det_mul, Matrix.det_transpose, ← hc_eq, j_eq_map]
    rw [show ((JR p q).map Complex.ofReal).det = ((JR p q).det : ℂ) from map_det_rh Complex.ofRealHom (JR p q)]; push_cast; ring)
  have hMR_det0 : M_R.det ≠ 0 := by
    rw [hMR_det]; exact mul_ne_zero (pow_ne_zero 2 hc0) fun h0 => by have := jr_det_sq p q; rw [h0, mul_zero] at this; exact zero_ne_one this
  exact ⟨⟨M_R, hMR_sym, hMR_det0, c, hc0, hMR_det⟩, hMR_eq⟩

private lemma real_sym_spectral {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ = M) :
    ∃ (U : Matrix (Fin n) (Fin n) ℝ) (e : Fin n → ℝ), M = U * Matrix.diagonal e * Uᵀ ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
  have hH : M.IsHermitian := by simpa [Matrix.IsHermitian] using hM
  refine ⟨hH.eigenvectorUnitary, hH.eigenvalues, ?_, ?_, ?_⟩
  · simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] using hH.spectral_theorem
  · simpa [Unitary.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · simpa [Unitary.coe_star, star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using Unitary.coe_star_mul_self hH.eigenvectorUnitary

private lemma so_surjective (p q : ℕ) (M : RealForm p q) :
    ∃ (a : Cocycle (SO_C p q) (σ_SO p q)) (g : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ),
      a.1.1.val = (g⁻¹).val * g.val.map (starRingEnd ℂ) ∧ M.1.map Complex.ofReal = (g⁻¹).valᵀ * Jm p q * (g⁻¹).val := by
  obtain ⟨U, e, hspec, hUU, hUtU⟩ := real_sym_spectral M.1 M.2.1
  have he0 : ∀ i, e i ≠ 0 := fun i hi => M.2.2.1 (by
    have hd := congrArg Matrix.det hspec
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero, zero_mul] at hd; exact hd)
  let s : Fin (p + q) → ℝ := fun i => if 0 < e i then 1 else -1
  let r : Fin (p + q) → ℝ := fun i => Real.sqrt |e i|
  have hr0 : ∀ i, r i ≠ 0 := fun i => (Real.sqrt_pos.mpr (abs_pos.mpr (he0 i))).ne'
  have hrs : ∀ i, r i * r i * s i = e i := fun i => by
    rw [Real.mul_self_sqrt (abs_nonneg _)]; by_cases hp : 0 < e i
    · simp [s, hp, abs_of_pos hp]
    · have hn : e i < 0 := lt_of_le_of_ne (not_lt.mp hp) (he0 i); simp [s, hp, abs_of_neg hn]
  let P : (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ˣ := ⟨U * Matrix.diagonal r, Matrix.diagonal (fun i => (r i)⁻¹) * Uᵀ,
    by have hd : Matrix.diagonal r * Matrix.diagonal (fun i => (r i)⁻¹) = 1 := by
         rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
         · subst hij; simp [hr0]
         · simp [hij]
       rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal r), hd, Matrix.one_mul, hUU],
    by rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U, hUtU, Matrix.one_mul, Matrix.diagonal_mul_diagonal]
       ext i j; by_cases hij : i = j
       · subst hij; simp [hr0]
       · simp [hij]⟩
  have hM_P : M.1 = P.val * Matrix.diagonal s * P.valᵀ := by
    have hdiag : Matrix.diagonal r * Matrix.diagonal s * Matrix.diagonal r = Matrix.diagonal e := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.diagonal_mul_diagonal]; linarith [hrs i]
      · simp [hij]
    rw [hspec, ← hdiag]; change _ = (U * Matrix.diagonal r) * Matrix.diagonal s * (U * Matrix.diagonal r)ᵀ
    simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hPdet0 : P.val.det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det P.mul_inv; rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this; exact zero_ne_one this
  let jv : Fin (p + q) → ℝ := fun i => if i.1 < p then 1 else -1
  have hs_det : (Matrix.diagonal s).det = (JR p q).det := by
    obtain ⟨c, hc0, hc⟩ := M.2.2.2
    have h1 : M.1.det = P.val.det ^ 2 * (Matrix.diagonal s).det := by
      have hd := congrArg Matrix.det hM_P; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd; linarith [hd]
    have hs1 : (Matrix.diagonal s).det = 1 ∨ (Matrix.diagonal s).det = -1 := by
      rw [Matrix.det_diagonal]; refine mul_self_eq_one_iff.mp ?_
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun i _ => by by_cases h : 0 < e i <;> simp [s, h]
    rcases hs1 with hs1 | hs1 <;> rcases mul_self_eq_one_iff.mp (jr_det_sq p q) with hj1 | hj1
    · exact hs1.trans hj1.symm
    · exfalso; rw [hc, hj1, hs1] at h1; nlinarith [sq_pos_of_ne_zero hc0, sq_pos_of_ne_zero hPdet0]
    · exfalso; rw [hc, hj1, hs1] at h1; nlinarith [sq_pos_of_ne_zero hc0, sq_pos_of_ne_zero hPdet0]
    · exact hs1.trans hj1.symm
  let d : Fin (p + q) → ℂ := fun i => if s i = jv i then 1 else Complex.I
  have hd0 : ∀ i, d i ≠ 0 := fun i => by by_cases h : s i = jv i <;> simp [d, h, Complex.I_ne_zero]
  have hd_sq : ∀ i, d i * d i = ((s i * jv i : ℝ) : ℂ) := fun i => by
    by_cases hp : 0 < e i <;> by_cases hq : i.1 < p <;> simp [d, s, jv, hp, hq, Complex.I_mul_I] <;> norm_num
  have hprod_d : (starRingEnd ℂ) (∏ i, d i) = ∏ i, d i := by
    have hsq : (∏ i, d i) * (∏ i, d i) = 1 := by
      rw [← Finset.prod_mul_distrib]
      calc ∏ i, d i * d i = ((∏ i, s i * jv i : ℝ) : ℂ) := by rw [Finset.prod_congr rfl fun i _ => hd_sq i]; push_cast; rfl
        _ = (((Matrix.diagonal s).det * (JR p q).det : ℝ) : ℂ) := by rw [Finset.prod_mul_distrib, ← Matrix.det_diagonal, ← Matrix.det_diagonal]; rfl
        _ = 1 := by rw [hs_det, jr_det_sq]; simp
    rcases mul_self_eq_one_iff.mp hsq with h | h <;> simp [h]
  let D : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ := ⟨Matrix.diagonal d, Matrix.diagonal fun i => (d i)⁻¹,
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
       · subst hij; simp [hd0]
       · simp [hij],
    by rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
       · subst hij; simp [hd0]
       · simp [hij]⟩
  let PC := realToComplexGL P
  let PT : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ := ⟨PC.valᵀ, (PC⁻¹).valᵀ,
    by rw [← Matrix.transpose_mul, PC.inv_mul, Matrix.transpose_one], by rw [← Matrix.transpose_mul, PC.mul_inv, Matrix.transpose_one]⟩
  let g := (D * PT)⁻¹
  have hginv : (g⁻¹).val = D.val * PT.val := by simp [g]
  have hM_g : M.1.map Complex.ofReal = (g⁻¹).valᵀ * Jm p q * (g⁻¹).val := by
    have hDJD : D.val * Jm p q * D.val = (Matrix.diagonal s).map Complex.ofReal := by
      have hJdef : Jm p q = Matrix.diagonal (fun m : Fin (p + q) => if m.1 < p then (1 : ℂ) else -1) := rfl
      rw [hJdef]; ext i j; by_cases hij : i = j
      · subst hij; have hj2 : jv i * jv i = 1 := by by_cases hp : i.1 < p <;> simp [jv, hp]
        change (Matrix.diagonal d * (Matrix.diagonal fun m : Fin (p + q) => if m.1 < p then (1 : ℂ) else -1) * Matrix.diagonal d) i i = _
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.map_apply, Matrix.diagonal_apply_eq]
        calc d i * (if i.1 < p then (1 : ℂ) else -1) * d i
            = (d i * d i) * ((jv i : ℝ) : ℂ) := by by_cases hp : i.1 < p <;> simp [jv, hp, mul_comm]
          _ = ((s i * (jv i * jv i) : ℝ) : ℂ) := by rw [hd_sq]; push_cast; ring
          _ = (s i : ℂ) := by rw [hj2, mul_one]
      · simp [D, Matrix.diagonal_mul_diagonal, hij]
    calc M.1.map Complex.ofReal = PC.val * (D.val * Jm p q * D.val) * PC.valᵀ := by
            rw [hM_P, hDJD]; change ((P.val * _) * P.valᵀ).map Complex.ofRealHom = _; rw [map_mul_rh, map_mul_rh, Matrix.transpose_map]; rfl
      _ = (g⁻¹).valᵀ * Jm p q * (g⁻¹).val := by rw [hginv]; simp [PT, D, Matrix.transpose_mul, Matrix.mul_assoc]
  let aval := g⁻¹ * conjGL (p + q) g
  have ha_form : aval.valᵀ * Jm p q * aval.val = Jm p q := by
    have hM_conj : (M.1.map Complex.ofReal).map (starRingEnd ℂ) = M.1.map Complex.ofReal := by ext i j; simp
    have hMg_dual : g.valᵀ * M.1.map Complex.ofReal * g.val = Jm p q := by rw [hM_g]; exact sym_cong_cancel g (Jm p q)
    have hce := congrArg (fun X => X.map (starRingEnd ℂ)) hMg_dual
    rw [map_mul_rh, map_mul_rh, Matrix.transpose_map, hM_conj, j_conj] at hce
    calc aval.valᵀ * Jm p q * aval.val
        = (g.val.map (starRingEnd ℂ))ᵀ * (M.1.map Complex.ofReal) * (g.val.map (starRingEnd ℂ)) := by
            rw [hM_g]; simp [aval, conjGL, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Jm p q := hce
  have hgdet_conj : (starRingEnd ℂ) g.val.det = g.val.det := by
    have hdet_inv : (starRingEnd ℂ) (g⁻¹).val.det = (g⁻¹).val.det := by
      have h1 : (g⁻¹).val.det = (Matrix.diagonal d).det * PC.valᵀ.det := by
        rw [hginv]; change (D.val * PT.val).det = _; rw [Matrix.det_mul]
      rw [h1, map_mul, Matrix.det_transpose, Matrix.det_diagonal, hprod_d]
      have hPC := congrArg Matrix.det (realToComplexGL_conj P); rw [map_det_rh] at hPC; rw [hPC]
    have hmul : g.val.det * (g⁻¹).val.det = 1 := by rw [← Matrix.det_mul, g.mul_inv, Matrix.det_one]
    have h2 := congrArg (starRingEnd ℂ) hmul; rw [map_mul, map_one, hdet_inv] at h2
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one hmul) (h2.trans hmul.symm)
  have ha_det : aval.val.det = 1 := by
    change ((g⁻¹).val * g.val.map (starRingEnd ℂ)).det = 1
    rw [Matrix.det_mul, map_det_rh, hgdet_conj, ← Matrix.det_mul, g.inv_mul, Matrix.det_one]
  refine ⟨⟨⟨aval, ha_det, ha_form⟩, ?_⟩, g, rfl, hM_g⟩
  ext i j
  have hcc : (g.val.map (starRingEnd ℂ)).map (starRingEnd ℂ) = g.val := by ext u v; simp
  have hcinv : (g.val.map (starRingEnd ℂ)) * ((g⁻¹).val.map (starRingEnd ℂ)) = 1 := by rw [← map_mul_rh, g.mul_inv]; simp
  calc (⟨aval, ha_det, ha_form⟩ * σ_SO p q ⟨aval, ha_det, ha_form⟩ : SO_C p q).1.val i j
      = ((g⁻¹).val * (g.val.map (starRingEnd ℂ) * (g⁻¹).val.map (starRingEnd ℂ)) * g.val) i j := by simp [aval, σ_SO, conjGL, hcc, Matrix.mul_assoc]
    _ = (1 : Matrix (Fin (p + q)) (Fin (p + q)) ℂ) i j := by rw [hcinv]; simp

private lemma so_injective (p q : ℕ) (a b : Cocycle (SO_C p q) (σ_SO p q))
    (ga gb : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ)
    (hga : a.1.1.val = (ga⁻¹).val * ga.val.map (starRingEnd ℂ)) (hgb : b.1.1.val = (gb⁻¹).val * gb.val.map (starRingEnd ℂ))
    (Ma Mb : RealForm p q)
    (hMa : Ma.1.map Complex.ofReal = (ga⁻¹).valᵀ * Jm p q * (ga⁻¹).val) (hMb : Mb.1.map Complex.ofReal = (gb⁻¹).valᵀ * Jm p q * (gb⁻¹).val)
    (hcong : RealCongruent p q Ma Mb) : Cohomologous (σ_SO p q) a b := by
  obtain ⟨P, hP⟩ := hcong; let PC := realToComplexGL P; let k := ga⁻¹ * PC * gb
  have hk_form : k.valᵀ * Jm p q * k.val = Jm p q := by
    have hP_C : Mb.1.map Complex.ofReal = PC.valᵀ * Ma.1.map Complex.ofReal * PC.val := by
      have h := congrArg (fun X => X.map Complex.ofRealHom) hP; rwa [map_mul_rh, map_mul_rh, Matrix.transpose_map] at h
    rw [hMa, hMb] at hP_C
    calc k.valᵀ * Jm p q * k.val
        = gb.valᵀ * (PC.valᵀ * ((ga⁻¹).valᵀ * Jm p q * (ga⁻¹).val) * PC.val) * gb.val := by simp [k, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = gb.valᵀ * ((gb⁻¹).valᵀ * Jm p q * (gb⁻¹).val) * gb.val := by rw [← hP_C]
      _ = Jm p q := sym_cong_cancel gb (Jm p q)
  have hkb : b.1.1.val = (k⁻¹).val * a.1.1.val * (conjGL (p + q) k).val := by
    have h1 : ga.val.map (starRingEnd ℂ) * (ga⁻¹).val.map (starRingEnd ℂ) = 1 := by rw [← map_mul_rh, ga.mul_inv]; simp
    have h2 : (conjGL (p + q) k).val = (ga⁻¹).val.map (starRingEnd ℂ) * PC.val * gb.val.map (starRingEnd ℂ) := by
      calc (conjGL (p + q) k).val = ((ga⁻¹).val * PC.val * gb.val).map (starRingEnd ℂ) := rfl
        _ = (ga⁻¹).val.map (starRingEnd ℂ) * PC.val.map (starRingEnd ℂ) * gb.val.map (starRingEnd ℂ) := by rw [map_mul_rh, map_mul_rh]
        _ = _ := by rw [realToComplexGL_conj P]
    rw [h2, hga]; simp only [k, _root_.mul_inv_rev, inv_inv, Units.val_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ga.val.map _), h1, Matrix.one_mul, ← Matrix.mul_assoc ga.val, ga.mul_inv, Matrix.one_mul,
      ← Matrix.mul_assoc (PC⁻¹).val, PC.inv_mul, Matrix.one_mul, hgb]
  have hk_det : k.val.det = 1 ∨ k.val.det = -1 := by
    have hd := congrArg Matrix.det hk_form; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
    exact mul_self_eq_one_iff.mp (mul_right_cancel₀ (j_det_ne_zero p q) (by linear_combination hd))
  rcases hk_det with hk1 | hkneg1
  · exact ⟨⟨k, hk1, hk_form⟩, by ext i j; exact congrArg (fun X => X i j) hkb⟩
  · have hnpos : 0 < p + q := Nat.pos_of_ne_zero fun hz => by
      have : k.val.det = 1 := Matrix.det_eq_one_of_card_eq_zero (by simp [hz]); rw [this] at hkneg1; norm_num at hkneg1
    obtain ⟨U, e, hspec, hUU, hUtU⟩ := real_sym_spectral Ma.1 Ma.2.1
    let S : Matrix (Fin (p + q)) (Fin (p + q)) ℝ := Matrix.diagonal fun i => if i.1 = 0 then -1 else 1
    have hSS : S * S = 1 := by
      rw [Matrix.diagonal_mul_diagonal]; ext i j; by_cases hij : i = j
      · subst hij; by_cases h0 : i.1 = 0 <;> simp [h0]
      · simp [hij]
    let R : (Matrix (Fin (p + q)) (Fin (p + q)) ℝ)ˣ := ⟨U * S * Uᵀ, U * S * Uᵀ,
      by calc U * S * Uᵀ * (U * S * Uᵀ) = U * (S * (Uᵀ * U) * S) * Uᵀ := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hUtU, Matrix.mul_one, hSS, Matrix.mul_one, hUU],
      by calc U * S * Uᵀ * (U * S * Uᵀ) = U * (S * (Uᵀ * U) * S) * Uᵀ := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hUtU, Matrix.mul_one, hSS, Matrix.mul_one, hUU]⟩
    have hR_Ma : R.valᵀ * Ma.1 * R.val = Ma.1 := by
      have hRT : R.valᵀ = U * S * Uᵀ := by simp [R, S, Matrix.transpose_mul, Matrix.mul_assoc]
      have hSe : S * Matrix.diagonal e * S = Matrix.diagonal e := by
        ext i j; by_cases hij : i = j
        · subst hij; simp [S, Matrix.diagonal_mul_diagonal]; by_cases h0 : i.1 = 0 <;> simp [h0]
        · simp [S, hij]
      rw [hRT, hspec]
      calc (U * S * Uᵀ) * (U * Matrix.diagonal e * Uᵀ) * (U * S * Uᵀ)
          = U * (S * (Uᵀ * U) * Matrix.diagonal e * (Uᵀ * U) * S) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * Matrix.diagonal e * Uᵀ := by rw [hUtU, Matrix.mul_one, Matrix.mul_one, hSe]
    have hRdet : R.val.det = -1 := by
      have hUdet2 : U.det * U.det = 1 := by have := congrArg Matrix.det hUU; rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
      have hSdet : S.det = -1 := by
        rw [Matrix.det_diagonal]; let z : Fin (p + q) := ⟨0, hnpos⟩
        rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin (p + q) => if i.1 = 0 then (-1 : ℝ) else 1) (Finset.mem_univ z)]
        have h1 : ∏ i ∈ Finset.univ.erase z, (if i.1 = 0 then (-1 : ℝ) else 1) = 1 :=
          Finset.prod_eq_one fun i hi => by simp [show i.1 ≠ 0 from fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)]
        simp [z, h1]
      change (U * S * Uᵀ).det = -1; rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hSdet]; nlinarith [hUdet2]
    let RC := realToComplexGL R; let w := ga⁻¹ * RC * ga
    have hw_form : w.valᵀ * Jm p q * w.val = Jm p q := by
      have hRC_Ma : RC.valᵀ * Ma.1.map Complex.ofReal * RC.val = Ma.1.map Complex.ofReal := by
        have h := congrArg (fun X => X.map Complex.ofRealHom) hR_Ma; rwa [map_mul_rh, map_mul_rh, Matrix.transpose_map] at h
      calc w.valᵀ * Jm p q * w.val
          = ga.valᵀ * (RC.valᵀ * ((ga⁻¹).valᵀ * Jm p q * (ga⁻¹).val) * RC.val) * ga.val := by simp [w, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = ga.valᵀ * ((ga⁻¹).valᵀ * Jm p q * (ga⁻¹).val) * ga.val := by rw [← hMa, hRC_Ma, hMa]
        _ = Jm p q := sym_cong_cancel ga (Jm p q)
    have hw_det : w.val.det = -1 := by
      have hRCdet : RC.val.det = -1 := by change (R.val.map Complex.ofRealHom).det = -1; rw [map_det_rh, hRdet]; simp
      have hga_det : (ga⁻¹).val.det * ga.val.det = 1 := by rw [← Matrix.det_mul, ga.inv_mul, Matrix.det_one]
      simp only [w, Units.val_mul, Matrix.det_mul, hRCdet]; rw [mul_assoc, mul_comm (-1 : ℂ) _, ← mul_assoc, hga_det, one_mul]
    have hw_conj : (conjGL (p + q) w).val = (a.1.1⁻¹).val * w.val * a.1.1.val := by
      have hconj_ga : ga.val.map (starRingEnd ℂ) = ga.val * a.1.1.val := by
        simpa [Matrix.mul_assoc, ga.mul_inv] using (congrArg (fun X => ga.val * X) hga).symm
      calc (conjGL (p + q) w).val = ((ga⁻¹).val * RC.val * ga.val).map (starRingEnd ℂ) := rfl
        _ = (ga⁻¹).val.map (starRingEnd ℂ) * RC.val.map (starRingEnd ℂ) * ga.val.map (starRingEnd ℂ) := by rw [map_mul_rh, map_mul_rh]
        _ = (a.1.1⁻¹).val * w.val * a.1.1.val := by
              rw [conj_ginv_eq a.1.1 ga hga, realToComplexGL_conj R, hconj_ga]; dsimp [w, RC]; simp only [Matrix.mul_assoc]
    let k' := w * k
    refine ⟨⟨k', by simp [k', Matrix.det_mul, hw_det, hkneg1],
      by calc k'.valᵀ * Jm p q * k'.val = k.valᵀ * (w.valᵀ * Jm p q * w.val) * k.val := by simp [k', Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Jm p q := by rw [hw_form, hk_form]⟩, ?_⟩
    ext i j
    have hw_c : (w⁻¹).val * a.1.1.val * (conjGL (p + q) w).val = a.1.1.val := by
      rw [hw_conj]; simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc a.1.1.val (a.1.1⁻¹).val, a.1.1.mul_inv, Matrix.one_mul, ← Matrix.mul_assoc (w⁻¹).val, w.inv_mul, Matrix.one_mul]
    calc b.1.1.val i j = ((k⁻¹).val * a.1.1.val * (conjGL (p + q) k).val) i j := congrArg (fun X => X i j) hkb
      _ = ((k⁻¹).val * ((w⁻¹).val * a.1.1.val * (conjGL (p + q) w).val) * (conjGL (p + q) k).val) i j := by rw [hw_c]
      _ = ((k'⁻¹).val * a.1.1.val * (conjGL (p + q) k').val) i j := by simp [k', _root_.mul_inv_rev, map_mul, Matrix.mul_assoc]

private lemma part1 (p q : ℕ) :
    ∃ eSO : H1 (SO_C p q) (σ_SO p q) ≃ RealFormClass p q,
      ∀ (a : Cocycle (SO_C p q) (σ_SO p q)) (M : RealForm p q),
        eSO ⟦a⟧ = ⟦M⟧ ↔ ∃ g : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ,
          a.1.1.val = (g⁻¹).val * g.val.map (starRingEnd ℂ) ∧ M.1.map Complex.ofReal = (g⁻¹).valᵀ * Jm p q * (g⁻¹).val := by
  let R0 : Cocycle (SO_C p q) (σ_SO p q) → RealForm p q → Prop := fun a M =>
    ∃ g : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ,
      a.1.1.val = (g⁻¹).val * g.val.map (starRingEnd ℂ) ∧ M.1.map Complex.ofReal = (g⁻¹).valᵀ * Jm p q * (g⁻¹).val
  have hR_coc : ∀ {a b} (hab : Cohomologous (σ_SO p q) a b) {M}, R0 a M → R0 b M := by
    intro a b ⟨h, hh⟩ M ⟨g, hg1, hg2⟩
    have hainv_SO : ((h.1⁻¹).val)ᵀ * Jm p q * (h.1⁻¹).val = Jm p q := by simpa using (h⁻¹).2.2
    refine ⟨g * h.1, ?_, ?_⟩
    · have hhval : b.1.1.val = (h.1⁻¹).val * a.1.1.val * (conjGL (p + q) h.1).val := by
        simpa [σ_SO] using congrArg (fun X : SO_C p q => X.1.val) hh
      rw [hhval, hg1]; simp [_root_.mul_inv_rev, conjGL, Matrix.mul_assoc]
    · calc M.1.map Complex.ofReal = (g⁻¹).valᵀ * (((h.1⁻¹).val)ᵀ * Jm p q * (h.1⁻¹).val) * (g⁻¹).val := by rw [hainv_SO, hg2]
        _ = ((g * h.1)⁻¹).valᵀ * Jm p q * ((g * h.1)⁻¹).val := by simp [_root_.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_assoc]
  have hR_cong : ∀ {a M₁ M₂}, RealCongruent p q M₁ M₂ → R0 a M₁ → R0 a M₂ := by
    intro a M₁ M₂ ⟨P, hP⟩ ⟨g, hg1, hg2⟩; let PC := realToComplexGL P
    have hPCcinv : (PC⁻¹).val.map (starRingEnd ℂ) = (PC⁻¹).val := by
      have h1 : PC.val * (PC⁻¹).val.map (starRingEnd ℂ) = 1 := by rw [← realToComplexGL_conj P, ← map_mul_rh, PC.mul_inv]; simp
      simpa [Matrix.mul_assoc, PC.inv_mul] using congrArg (fun X => (PC⁻¹).val * X) h1
    refine ⟨PC⁻¹ * g, ?_, ?_⟩
    · calc a.1.1.val = (g⁻¹).val * (PC.val * (PC⁻¹).val) * g.val.map (starRingEnd ℂ) := by rw [PC.mul_inv, Matrix.mul_one, hg1]
        _ = (g⁻¹).val * PC.val * ((PC⁻¹).val.map (starRingEnd ℂ) * g.val.map (starRingEnd ℂ)) := by rw [hPCcinv]; simp only [Matrix.mul_assoc]
        _ = ((PC⁻¹ * g)⁻¹).val * (PC⁻¹ * g).val.map (starRingEnd ℂ) := by simp [_root_.mul_inv_rev, map_mul_rh, Matrix.mul_assoc]
    · have hP_C : M₂.1.map Complex.ofReal = PC.valᵀ * M₁.1.map Complex.ofReal * PC.val := by
        have h := congrArg (fun X => X.map Complex.ofRealHom) hP; rwa [map_mul_rh, map_mul_rh, Matrix.transpose_map] at h
      rw [hP_C, hg2]; simp [_root_.mul_inv_rev, Matrix.transpose_mul, Matrix.mul_assoc]
  let RQ := Quotient.lift₂ R0 (fun _ _ _ _ ha hM => propext
    ⟨fun h => hR_cong hM (hR_coc ha h), fun h => hR_cong ((realFormSetoid p q).symm hM) (hR_coc ((cohomologousSetoid _ _).symm ha) h)⟩)
  obtain ⟨eSO, heSO⟩ := equiv_of_rel RQ
    (Quotient.ind fun a => by
      have ha_conj : a.1.1.val * a.1.1.val.map (starRingEnd ℂ) = 1 := by simpa [σ_SO, conjGL] using congrArg (fun X : SO_C p q => X.1.val) a.2
      obtain ⟨g, hg⟩ := gl_hilbert90 a.1.1 ha_conj; obtain ⟨M, hM⟩ := so_form_of_split p q a g hg; exact ⟨⟦M⟧, ⟨g, hg, hM⟩⟩)
    (Quotient.ind fun M => by obtain ⟨a, g, hg, hM⟩ := so_surjective p q M; exact ⟨⟦a⟧, ⟨g, hg, hM⟩⟩)
    (Quotient.ind fun a => Quotient.ind fun M₁ => Quotient.ind fun M₂ => by
      rintro ⟨g₁, hg₁, hM₁⟩ ⟨g₂, hg₂, hM₂⟩; apply Quotient.sound
      have hQconj : (g₂ * g₁⁻¹).val.map (starRingEnd ℂ) = (g₂ * g₁⁻¹).val := by
        have hc2 : g₂.val.map (starRingEnd ℂ) = g₂.val * a.1.1.val := by
          simpa [Matrix.mul_assoc, g₂.mul_inv] using (congrArg (fun X => g₂.val * X) hg₂).symm
        rw [Units.val_mul, map_mul_rh, hc2, conj_ginv_eq a.1.1 g₁ hg₁]; simp [Matrix.mul_assoc, a.1.1.mul_inv]
      obtain ⟨Q, hQ⟩ := unit_of_conj_real (g₂ * g₁⁻¹) hQconj
      refine ⟨Q⁻¹, map_ofReal_inj ?_⟩
      change M₂.1.map Complex.ofRealHom = (Q⁻¹.valᵀ * M₁.1 * Q⁻¹.val).map Complex.ofRealHom
      have hQinv : (realToComplexGL Q⁻¹).val = (g₁ * g₂⁻¹).val := by rw [map_inv, hQ, _root_.mul_inv_rev, inv_inv]
      calc M₂.1.map Complex.ofRealHom = (g₂⁻¹).valᵀ * Jm p q * (g₂⁻¹).val := hM₂
        _ = (g₂⁻¹).valᵀ * (g₁.valᵀ * ((g₁⁻¹).valᵀ * Jm p q * (g₁⁻¹).val) * g₁.val) * (g₂⁻¹).val := by rw [sym_cong_cancel g₁ (Jm p q)]
        _ = (g₁ * g₂⁻¹).valᵀ * ((g₁⁻¹).valᵀ * Jm p q * (g₁⁻¹).val) * (g₁ * g₂⁻¹).val := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = (Q⁻¹.valᵀ * M₁.1 * Q⁻¹.val).map Complex.ofRealHom := by rw [← hM₁, ← hQinv, map_mul_rh, map_mul_rh, Matrix.transpose_map]; rfl)
    (Quotient.ind fun a₁ => Quotient.ind fun a₂ => Quotient.ind fun M => by
      rintro ⟨g₁, hg₁, hM₁⟩ ⟨g₂, hg₂, hM₂⟩; exact Quotient.sound (so_injective p q a₁ a₂ g₁ g₂ hg₁ hg₂ M M hM₁ hM₂ ⟨1, by simp⟩))
  exact ⟨eSO, fun a M => heSO ⟦a⟧ ⟦M⟧⟩

private lemma su_form_of_cocycle (p q : ℕ) (a : Cocycle (SU_C p q) (σ_SU p q)) : (a.1.1.val * Jm p q).IsHermitian := by
  have hcoc : a.1.1.val * (Jm p q * (a.1.1⁻¹).valᴴ * Jm p q) = 1 := by
    simpa [σ_SU, invConjT, JUnit] using congrArg (fun X : SU_C p q => X.1.val) a.2
  have h1 : a.1.1.val * Jm p q * (a.1.1⁻¹).valᴴ = Jm p q := by simpa [Matrix.mul_assoc, j_mul_j] using congrArg (· * Jm p q) hcoc
  have h2 : a.1.1.val * Jm p q = Jm p q * a.1.1.valᴴ := by
    have := congrArg (· * a.1.1.valᴴ) h1
    rwa [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, a.1.1.mul_inv, Matrix.conjTranspose_one, Matrix.mul_one] at this
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, j_conjTranspose]; exact h2.symm

private lemma su_surjective (p q : ℕ) (M : HermForm p q) :
    ∃ (a : Cocycle (SU_C p q) (σ_SU p q)) (P : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ),
      M.1 = P.valᴴ * (a.1.1.val * Jm p q) * P.val := by
  by_cases hn : p + q = 0
  · exact ⟨⟨1, by simp⟩, 1, by ext i j; exact (hn ▸ i).elim0⟩
  · obtain ⟨z, hz0, hz⟩ := M.2.2.2
    let r : ℝ := Complex.normSq z; have hrpos : 0 < r := Complex.normSq_pos.mpr hz0
    let c : ℝ := r ^ ((1 : ℝ) / ((p + q : ℕ) : ℝ)); have hcpos : 0 < c := Real.rpow_pos_of_pos hrpos _
    have hcn : c ^ (p + q) = r := by rw [← Real.rpow_natCast, ← Real.rpow_mul hrpos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
    let s : ℝ := Real.sqrt c; have hs0 : s ≠ 0 := (Real.sqrt_pos.mpr hcpos).ne'
    let P : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ := ⟨(s : ℂ) • 1, (s⁻¹ : ℂ) • 1,
      by ext i j; by_cases hij : i = j
         · subst hij; simp [hs0]
         · simp [hij],
      by ext i j; by_cases hij : i = j
         · subst hij; simp [hs0]
         · simp [hij]⟩
    let M₁ := (c⁻¹ : ℂ) • M.1
    have hM₁_H : M₁.IsHermitian := by simp [M₁, Matrix.IsHermitian, Matrix.conjTranspose_smul, M.2.1.eq]
    have hM₁_det : M₁.det = (Jm p q).det := by
      rw [Matrix.det_smul, hz, Fintype.card_fin, ← mul_assoc]
      have hcr : (c⁻¹ : ℂ) ^ (p + q) * (r : ℂ) = 1 := by
        have h : (((c ^ (p + q))⁻¹ * r : ℝ) : ℂ) = 1 := by rw [hcn, inv_mul_cancel₀ hrpos.ne']; simp
        simpa [inv_pow] using h
      rw [hcr, one_mul]
    let M₁u := Matrix.nonsingInvUnit M₁ (by rw [hM₁_det]; exact (j_det_ne_zero p q).isUnit)
    let au := M₁u * JUnit p q
    have ha_det : au.val.det = 1 := by change (M₁ * Jm p q).det = 1; rw [Matrix.det_mul, hM₁_det, ← Matrix.det_mul, j_mul_j, Matrix.det_one]
    have hM₁invH : (M₁u⁻¹).valᴴ = (M₁u⁻¹).val := by
      have h1 : M₁ * (M₁u⁻¹).valᴴ = 1 := by
        calc M₁ * (M₁u⁻¹).valᴴ = ((M₁u⁻¹).val * M₁ᴴ)ᴴ := by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
          _ = (M₁u⁻¹.val * M₁u.val)ᴴ := by rw [hM₁_H.eq]; rfl
          _ = 1 := by rw [M₁u.inv_mul, Matrix.conjTranspose_one]
      have h2 := congrArg (fun X => (M₁u⁻¹).val * X) h1
      rw [← Matrix.mul_assoc, show (M₁u⁻¹).val * M₁ = 1 from M₁u.inv_mul, Matrix.one_mul, Matrix.mul_one] at h2; exact h2
    have hcoc : (⟨au, ha_det⟩ : SU_C p q) * σ_SU p q ⟨au, ha_det⟩ = 1 := by
      ext i j; change (au.val * (Jm p q * (au⁻¹).valᴴ * Jm p q)) i j = (1 : Matrix _ _ ℂ) i j
      have hau_inv : (au⁻¹).valᴴ = (M₁u⁻¹).valᴴ * Jm p q := by simp [au, _root_.mul_inv_rev, Matrix.conjTranspose_mul, JUnit, j_conjTranspose]
      rw [hau_inv, hM₁invH]
      have hcalc : au.val * (Jm p q * ((M₁u⁻¹).val * Jm p q) * Jm p q) = 1 := by
        calc au.val * (Jm p q * ((M₁u⁻¹).val * Jm p q) * Jm p q)
            = M₁ * (Jm p q * Jm p q) * (M₁u⁻¹).val * (Jm p q * Jm p q) := by simp only [au, Units.val_mul, JUnit, Matrix.mul_assoc]; rfl
          _ = M₁ * (M₁u⁻¹).val := by rw [j_mul_j, Matrix.mul_one, Matrix.mul_one]
          _ = 1 := M₁u.mul_inv
      rw [hcalc]
    refine ⟨⟨⟨au, ha_det⟩, hcoc⟩, P, ?_⟩
    have hMJ : au.val * Jm p q = M₁ := by change M₁ * Jm p q * Jm p q = M₁; rw [Matrix.mul_assoc, j_mul_j, Matrix.mul_one]
    rw [hMJ]; simp only [P, M₁, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, smul_smul]
    have hsc : (s : ℂ) * ((c⁻¹ : ℂ) * (s : ℂ)) = 1 := by
      rw [mul_comm (c⁻¹ : ℂ), ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hcpos.le, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hcpos.ne')]
    rw [hsc, one_smul]

private lemma su_injective (p q : ℕ) (a b : Cocycle (SU_C p q) (σ_SU p q))
    (P : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ)
    (hP : b.1.1.val * Jm p q = P.valᴴ * (a.1.1.val * Jm p q) * P.val) : Cohomologous (σ_SU p q) a b := by
  have hPnorm : star P.val.det * P.val.det = 1 := by
    have hd := congrArg Matrix.det hP
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, a.1.2, b.1.2, one_mul] at hd
    have hmul : (star P.val.det * P.val.det) * (Jm p q).det = 1 * (Jm p q).det := by linear_combination -hd
    exact mul_right_cancel₀ (j_det_ne_zero p q) hmul
  have hQ_ex : ∃ Q : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ,
      Q.val.det = 1 ∧ b.1.1.val * Jm p q = Q.valᴴ * (a.1.1.val * Jm p q) * Q.val := by
    by_cases hn : p + q = 0
    · exact ⟨P, Matrix.det_eq_one_of_card_eq_zero (by simp [hn]), hP⟩
    · have hnpos : 0 < p + q := Nat.pos_of_ne_zero hn
      let Ma := a.1.1.val * Jm p q; have hH : Ma.IsHermitian := su_form_of_cocycle p q a
      let U : Matrix (Fin (p + q)) (Fin (p + q)) ℂ := hH.eigenvectorUnitary; let e := hH.eigenvalues
      have hspec : Ma = U * Matrix.diagonal (Complex.ofReal ∘ e) * Uᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose] using hH.spectral_theorem
      have hUU : U * Uᴴ = 1 := by simpa [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
      have hUhU : Uᴴ * U = 1 := by simpa [Unitary.coe_star, star_eq_conjTranspose] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
      have hPdet0 : P.val.det ≠ 0 := fun h0 => by rw [h0, mul_zero] at hPnorm; exact zero_ne_one hPnorm
      let μ : ℂ := (P.val.det)⁻¹
      have hμ : (starRingEnd ℂ) μ * μ = 1 := by change star μ * μ = 1; simp only [μ, star_inv₀]; rw [← mul_inv, hPnorm, inv_one]
      let Λ : Matrix (Fin (p + q)) (Fin (p + q)) ℂ := Matrix.diagonal fun i => if i.1 = 0 then μ else 1
      have hΛhΛ : Λᴴ * Λ = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; by_cases h0 : i.1 = 0 <;> simp [Λ, h0, hμ]
        · simp [Λ, hij]
      have hΛΛh : Λ * Λᴴ = 1 := by
        ext i j; by_cases hij : i = j
        · subst hij; by_cases h0 : i.1 = 0
          · simp [Λ, h0]; rw [mul_comm, hμ]
          · simp [Λ, h0]
        · simp [Λ, hij]
      let Rmat := U * Λ * Uᴴ
      let R : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ := ⟨Rmat, Rmatᴴ,
        by calc Rmat * Rmatᴴ = U * (Λ * (Uᴴ * U) * Λᴴ) * Uᴴ := by simp [Rmat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = 1 := by rw [hUhU, Matrix.mul_one, hΛΛh, Matrix.mul_one, hUU],
        by calc Rmatᴴ * Rmat = U * (Λᴴ * (Uᴴ * U) * Λ) * Uᴴ := by simp [Rmat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = 1 := by rw [hUhU, Matrix.mul_one, hΛhΛ, Matrix.mul_one, hUU]⟩
      have hR_Ma : R.valᴴ * Ma * R.val = Ma := by
        have hΛe : Λᴴ * Matrix.diagonal (Complex.ofReal ∘ e) * Λ = Matrix.diagonal (Complex.ofReal ∘ e) := by
          ext i j; by_cases hij : i = j
          · subst hij; by_cases h0 : i.1 = 0
            · simp [Λ, h0]; rw [mul_assoc, mul_comm (Complex.ofReal (e i)) μ, ← mul_assoc, hμ, one_mul]
            · simp [Λ, h0]
          · simp [Λ, hij]
        rw [hspec]
        calc Rmatᴴ * (U * Matrix.diagonal (Complex.ofReal ∘ e) * Uᴴ) * Rmat
            = U * (Λᴴ * (Uᴴ * U) * Matrix.diagonal (Complex.ofReal ∘ e) * (Uᴴ * U) * Λ) * Uᴴ := by simp [Rmat, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = U * Matrix.diagonal (Complex.ofReal ∘ e) * Uᴴ := by rw [hUhU, Matrix.mul_one, Matrix.mul_one, hΛe]
      have hRdet : R.val.det = μ := by
        have hUdet : U.det * Uᴴ.det = 1 := by rw [← Matrix.det_mul, hUU, Matrix.det_one]
        have hΛdet : Λ.det = μ := by
          rw [Matrix.det_diagonal]; let z : Fin (p + q) := ⟨0, hnpos⟩
          rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin (p + q) => if i.1 = 0 then μ else 1) (Finset.mem_univ z)]
          have h1 : ∏ i ∈ Finset.univ.erase z, (if i.1 = 0 then μ else 1) = 1 :=
            Finset.prod_eq_one fun i hi => by simp [show i.1 ≠ 0 from fun h => (Finset.ne_of_mem_erase hi) (Fin.ext h)]
          simp [z, h1]
        change (U * Λ * Uᴴ).det = μ
        rw [Matrix.det_mul, Matrix.det_mul, hΛdet, mul_assoc, mul_comm μ Uᴴ.det, ← mul_assoc, hUdet, one_mul]
      refine ⟨R * P, by simp [Matrix.det_mul, hRdet, μ, inv_mul_cancel₀ hPdet0], ?_⟩
      calc b.1.1.val * Jm p q = P.valᴴ * (R.valᴴ * Ma * R.val) * P.val := by rw [hR_Ma]; exact hP
        _ = (R * P).valᴴ * Ma * (R * P).val := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  obtain ⟨Q, hQdet, hQb⟩ := hQ_ex
  let g : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ := ⟨(Q⁻¹).valᴴ, Q.valᴴ,
    by rw [← Matrix.conjTranspose_mul, Q.mul_inv, Matrix.conjTranspose_one],
    by rw [← Matrix.conjTranspose_mul, Q.inv_mul, Matrix.conjTranspose_one]⟩
  have hgdet : g.val.det = 1 := by
    have hQinv : (Q⁻¹).val.det = 1 := by have := congrArg Matrix.det Q.mul_inv; rwa [Matrix.det_mul, hQdet, one_mul, Matrix.det_one] at this
    change (Q⁻¹).valᴴ.det = 1; rw [Matrix.det_conjTranspose, hQinv, star_one]
  refine ⟨⟨g, hgdet⟩, ?_⟩
  ext i j
  have h1 : b.1.1.val = (g⁻¹).val * a.1.1.val * (Jm p q * (g⁻¹).valᴴ * Jm p q) := by
    calc b.1.1.val = (b.1.1.val * Jm p q) * Jm p q := by rw [Matrix.mul_assoc, j_mul_j, Matrix.mul_one]
      _ = Q.valᴴ * (a.1.1.val * Jm p q) * Q.val * Jm p q := by rw [hQb]
      _ = (g⁻¹).val * a.1.1.val * (Jm p q * (g⁻¹).valᴴ * Jm p q) := by simp [g, Matrix.mul_assoc]
  simpa [σ_SU, invConjT, JUnit] using congrArg (fun X => X i j) h1

private lemma part2 (p q : ℕ) :
    ∃ eSU : H1 (SU_C p q) (σ_SU p q) ≃ HermFormClass p q,
      ∀ (a : Cocycle (SU_C p q) (σ_SU p q)) (M : HermForm p q),
        eSU ⟦a⟧ = ⟦M⟧ ↔ ∃ P : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ, M.1 = P.valᴴ * (a.1.1.val * Jm p q) * P.val := by
  let R0 : Cocycle (SU_C p q) (σ_SU p q) → HermForm p q → Prop := fun a M =>
    ∃ P : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ, M.1 = P.valᴴ * (a.1.1.val * Jm p q) * P.val
  have hR_coc : ∀ {a b} (hab : Cohomologous (σ_SU p q) a b) {M}, R0 a M → R0 b M := by
    intro a b ⟨g, hg⟩ M ⟨P, hP⟩
    have hbJ : b.1.1.val * Jm p q = (g.1⁻¹).val * (a.1.1.val * Jm p q) * (g.1⁻¹).valᴴ := by
      have hgval : b.1.1.val = (g.1⁻¹).val * a.1.1.val * (Jm p q * (g.1⁻¹).valᴴ * Jm p q) := by
        simpa [σ_SU, invConjT, JUnit] using congrArg (fun X : SU_C p q => X.1.val) hg
      rw [hgval]; simp only [Matrix.mul_assoc]; rw [j_mul_j, Matrix.mul_one]
    have haJ : a.1.1.val * Jm p q = g.1.val * (b.1.1.val * Jm p q) * g.1.valᴴ := by
      have hH : (g.1⁻¹).valᴴ * g.1.valᴴ = 1 := by
        rw [← Matrix.conjTranspose_mul, show g.1.val * (g.1⁻¹).val = 1 from g.1.mul_inv, Matrix.conjTranspose_one]
      calc a.1.1.val * Jm p q = (g.1.val * (g.1⁻¹).val) * (a.1.1.val * Jm p q) * ((g.1⁻¹).valᴴ * g.1.valᴴ) := by
              rw [g.1.mul_inv, hH, Matrix.one_mul, Matrix.mul_one]
        _ = g.1.val * ((g.1⁻¹).val * (a.1.1.val * Jm p q) * (g.1⁻¹).valᴴ) * g.1.valᴴ := by simp only [Matrix.mul_assoc]
        _ = g.1.val * (b.1.1.val * Jm p q) * g.1.valᴴ := by rw [hbJ]
    let gh : (Matrix (Fin (p + q)) (Fin (p + q)) ℂ)ˣ := ⟨g.1.valᴴ, (g.1⁻¹).valᴴ,
      by rw [← Matrix.conjTranspose_mul, g.1.inv_mul, Matrix.conjTranspose_one],
      by rw [← Matrix.conjTranspose_mul, g.1.mul_inv, Matrix.conjTranspose_one]⟩
    exact ⟨gh * P, by rw [hP, haJ]; simp [gh, Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
  have hR_cong : ∀ {a M₁ M₂}, HermCongruent p q M₁ M₂ → R0 a M₁ → R0 a M₂ := by
    intro a M₁ M₂ ⟨Q, hQ⟩ ⟨P, hP⟩; exact ⟨P * Q, by rw [hQ, hP]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩
  let RQ := Quotient.lift₂ R0 (fun _ _ _ _ ha hM => propext
    ⟨fun h => hR_cong hM (hR_coc ha h), fun h => hR_cong ((hermFormSetoid p q).symm hM) (hR_coc ((cohomologousSetoid _ _).symm ha) h)⟩)
  obtain ⟨eSU, heSU⟩ := equiv_of_rel RQ
    (Quotient.ind fun a => by
      have hH := su_form_of_cocycle p q a
      have hdet : (a.1.1.val * Jm p q).det = (Complex.normSq 1 : ℂ) * (Jm p q).det := by
        rw [Matrix.det_mul, a.1.2, one_mul, Complex.normSq_one, Complex.ofReal_one, one_mul]
      have hdet0 : (a.1.1.val * Jm p q).det ≠ 0 := by rw [hdet, Complex.normSq_one, Complex.ofReal_one, one_mul]; exact j_det_ne_zero p q
      exact ⟨⟦⟨a.1.1.val * Jm p q, hH, hdet0, 1, one_ne_zero, hdet⟩⟧, ⟨1, by simp⟩⟩)
    (Quotient.ind fun M => by obtain ⟨a, P, hP⟩ := su_surjective p q M; exact ⟨⟦a⟧, ⟨P, hP⟩⟩)
    (Quotient.ind fun a => Quotient.ind fun M₁ => Quotient.ind fun M₂ => by
      rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩; apply Quotient.sound
      exact ⟨P₁⁻¹ * P₂, by rw [hP₂, herm_cong_inv P₁ _ _ hP₁]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]⟩)
    (Quotient.ind fun a₁ => Quotient.ind fun a₂ => Quotient.ind fun M => by
      rintro ⟨P₁, hP₁⟩ ⟨P₂, hP₂⟩; apply Quotient.sound
      exact su_injective p q a₁ a₂ (P₁ * P₂⁻¹) (by rw [herm_cong_inv P₂ _ _ hP₂, hP₁]; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]))
  exact ⟨eSU, fun a M => heSU ⟦a⟧ ⟦M⟧⟩

end OMA.P_mo_173196

theorem OMA.solution : type_of% @OMA.S_mo_173196.main := fun p q =>
  ⟨OMA.P_mo_173196.part1 p q, OMA.P_mo_173196.part2 p q⟩
