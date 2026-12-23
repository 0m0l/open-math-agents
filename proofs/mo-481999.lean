import OMAStatements.S_mo_481999

-- Credit: @andreafulcheri

section Helpers

open OMA.S_mo_481999

private abbrev sQ : Fin 3 → Fin 2 := fun _ => 0
private abbrev tQ : Fin 3 → Fin 2 := fun _ => 1
private abbrev dQ : Fin 2 → ℕ := fun _ => 2
private abbrev M2 (R : Type*) := Matrix (Fin 2) (Fin 2) R

private lemma acyclicQ :
    ∀ i : Fin 2, ¬ Relation.TransGen (fun j l => ∃ a : Fin 3, sQ a = j ∧ tQ a = l) i i := by
  have h : ∀ j l : Fin 2,
      Relation.TransGen (fun x y => ∃ a : Fin 3, sQ a = x ∧ tQ a = y) j l → j = 0 ∧ l = 1 := by
    intro j l hgen
    induction hgen with
    | single hab =>
      obtain ⟨_, hj, hl⟩ := hab
      exact ⟨hj.symm, hl.symm⟩
    | tail _ hbc ih =>
      obtain ⟨_, hb, _⟩ := hbc
      have : (1 : Fin 2) = 0 := ih.2.symm.trans hb.symm
      exact absurd this (by decide)
  intro i hi
  have ⟨h0, h1⟩ := h i i hi
  exact absurd (h0.symm.trans h1) (by decide)

/-! ### Step 1: Quaternion test representations -/

private def quatB (r : ℂ) : M2 ℂ :=
  Matrix.of ![![r, 0], ![0, -r]]

private def quatC (b : ℂ) : M2 ℂ :=
  Matrix.of ![![0, b], ![1, 0]]

private def quatRep (r b : ℂ) : Rep ℂ sQ tQ dQ :=
  ![1, quatB r, quatC b]

private lemma quatB_mul_self (r a : ℂ) (hr : r * r = a) : quatB r * quatB r = a • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatB, Matrix.mul_apply, Fin.sum_univ_two, hr]

private lemma quatC_mul_self (b : ℂ) : quatC b * quatC b = b • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatC, Matrix.mul_apply, Fin.sum_univ_two]

private lemma quatB_anticomm_quatC (r b : ℂ) :
    quatB r * quatC b + quatC b * quatB r = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [quatB, quatC]; try ring)

private lemma indecomposable_quatRep (r b : ℂ) (hr : r ≠ 0) :
    Indecomposable (quatRep r b) := by
  refine ⟨⟨0, by decide⟩, ?_⟩
  intro g hidem hcomm
  have hg1 : g 1 = g 0 := by
    have h0 := hcomm 0
    simpa [quatRep] using h0
  have h1 := hcomm 1
  rw [hg1] at h1
  have h01 : g 0 0 1 = 0 := by
    have he := congr_fun (congr_fun h1 0) 1
    simp [quatRep, quatB, Matrix.mul_apply, Fin.sum_univ_two] at he
    have h2 : (2 * r) * g 0 0 1 = 0 := by linear_combination -he
    have h2r : (2 * r : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hr
    exact (mul_eq_zero.mp h2).resolve_left h2r
  have h10 : g 0 1 0 = 0 := by
    have he := congr_fun (congr_fun h1 1) 0
    simp [quatRep, quatB, Matrix.mul_apply, Fin.sum_univ_two] at he
    have h2 : (2 * r) * g 0 1 0 = 0 := by linear_combination he
    have h2r : (2 * r : ℂ) ≠ 0 := mul_ne_zero (by norm_num) hr
    exact (mul_eq_zero.mp h2).resolve_left h2r
  have h2 := hcomm 2
  rw [hg1] at h2
  have hdiag : g 0 1 1 = g 0 0 0 := by
    have he := congr_fun (congr_fun h2 1) 0
    simp [quatRep, quatC, Matrix.mul_apply, Fin.sum_univ_two, h10] at he
    exact he
  have hcc : g 0 0 0 * g 0 0 0 = g 0 0 0 := by
    have he := congr_fun (congr_fun (hidem 0) 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10] at he
    exact he
  have h0or1 : g 0 0 0 = 0 ∨ g 0 0 0 = 1 := by
    have : g 0 0 0 * (g 0 0 0 - 1) = 0 := by linear_combination hcc
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  rcases h0or1 with h00 | h00
  · left
    intro i
    fin_cases i
    · ext x y; fin_cases x <;> fin_cases y <;> simp [h00, h01, h10, hdiag]
    · show g 1 = 0; rw [hg1]; ext x y; fin_cases x <;> fin_cases y <;> simp [h00, h01, h10, hdiag]
  · right
    intro i
    fin_cases i
    · ext x y; fin_cases x <;> fin_cases y <;> simp [h00, h01, h10, hdiag]
    · show g 1 = 1; rw [hg1]; ext x y; fin_cases x <;> fin_cases y <;> simp [h00, h01, h10, hdiag]

private lemma exists_sqrt_complex (a : ℂ) : ∃ r : ℂ, r * r = a := by
  have hdeg : (Polynomial.X * Polynomial.X - Polynomial.C a : Polynomial ℂ).degree ≠ 0 := by
    have hd : (Polynomial.X * Polynomial.X - Polynomial.C a : Polynomial ℂ).natDegree = 2 := by
      have h1 : (Polynomial.X * Polynomial.X : Polynomial ℂ).natDegree = 2 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero Polynomial.X_ne_zero,
          Polynomial.natDegree_X]
      have h2 : (Polynomial.C a : Polynomial ℂ).natDegree <
          (Polynomial.X * Polynomial.X : Polynomial ℂ).natDegree := by
        rw [Polynomial.natDegree_C, h1]; decide
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt h2, h1]
    intro h0
    have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root _ hdeg
  refine ⟨r, ?_⟩
  simp [Polynomial.IsRoot] at hr
  exact sub_eq_zero.mp hr

private lemma isomorphic_quatRep_to_quatPair
    (A : Rep ℂ sQ tQ dQ) (a b r : ℂ) (hr : r * r = a)
    (hiso : Isomorphic A (quatRep r b)) :
    ∃ u : ℂ, u * (A 0).det = 1 ∧
      let B := (u • (A 0).adjugate) * A 1
      let C := (u • (A 0).adjugate) * A 2
      B * B = a • 1 ∧ C * C = b • 1 ∧ B * C + C * B = 0 := by
  obtain ⟨g, hg⟩ := hiso
  have hg0 : (g 1).val * A 0 = (g 0).val := by simpa [quatRep] using hg 0
  have hdet0 : IsUnit (A 0).det := by
    have hunit_lhs : IsUnit ((g 1).val * A 0) := hg0 ▸ (g 0).isUnit
    have hdet_mul : IsUnit (((g 1).val * A 0).det) :=
      (Matrix.isUnit_iff_isUnit_det _).mp hunit_lhs
    rw [Matrix.det_mul] at hdet_mul
    exact isUnit_of_mul_isUnit_right hdet_mul
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv'.mp hdet0
  refine ⟨u, hu, ?_⟩
  have hinv_left : (u • (A 0).adjugate) * A 0 = 1 := by
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hu, one_smul]
  have hB : (u • (A 0).adjugate) * A 1 =
      (g 0).inv * quatB r * (g 0).val := by
    have h1 : (g 1).val * A 1 = quatB r * (g 0).val := by simpa [quatRep] using hg 1
    calc (u • (A 0).adjugate) * A 1
        = (u • (A 0).adjugate) * (((g 1).inv * (g 1).val) * A 1) := by
          rw [(g 1).inv_val, one_mul]
      _ = ((u • (A 0).adjugate) * (g 1).inv) * ((g 1).val * A 1) := by
          simp only [Matrix.mul_assoc]
      _ = (g 0).inv * (quatB r * (g 0).val) := by
          rw [h1]
          congr 1
          have hA0eq : A 0 = (g 1).inv * (g 0).val := by
            calc A 0 = (g 1).inv * ((g 1).val * A 0) := by
                  rw [← Matrix.mul_assoc, (g 1).inv_val, one_mul]
              _ = (g 1).inv * (g 0).val := by rw [hg0]
          have hinv_eq : u • (A 0).adjugate = (g 0).inv * (g 1).val := by
            calc u • (A 0).adjugate
                = (u • (A 0).adjugate) * (A 0 * ((g 0).inv * (g 1).val)) := by
                  rw [hA0eq]; simp [Matrix.mul_assoc]
              _ = ((u • (A 0).adjugate) * A 0) * ((g 0).inv * (g 1).val) := by
                  rw [Matrix.mul_assoc]
              _ = (g 0).inv * (g 1).val := by rw [hinv_left, one_mul]
          rw [hinv_eq, Matrix.mul_assoc, (g 1).val_inv, Matrix.mul_one]
      _ = (g 0).inv * quatB r * (g 0).val := by rw [Matrix.mul_assoc]
  have hC : (u • (A 0).adjugate) * A 2 =
      (g 0).inv * quatC b * (g 0).val := by
    have h2 : (g 1).val * A 2 = quatC b * (g 0).val := by simpa [quatRep] using hg 2
    have hA0eq : A 0 = (g 1).inv * (g 0).val := by
      calc A 0 = (g 1).inv * ((g 1).val * A 0) := by
            rw [← Matrix.mul_assoc, (g 1).inv_val, one_mul]
        _ = (g 1).inv * (g 0).val := by rw [hg0]
    have hinv_eq : u • (A 0).adjugate = (g 0).inv * (g 1).val := by
      calc u • (A 0).adjugate
          = (u • (A 0).adjugate) * (A 0 * ((g 0).inv * (g 1).val)) := by
            rw [hA0eq]; simp [Matrix.mul_assoc]
        _ = ((u • (A 0).adjugate) * A 0) * ((g 0).inv * (g 1).val) := by
            rw [Matrix.mul_assoc]
        _ = (g 0).inv * (g 1).val := by rw [hinv_left, one_mul]
    rw [hinv_eq, Matrix.mul_assoc, h2, ← Matrix.mul_assoc]
  dsimp only
  rw [hB, hC]
  refine ⟨?_, ?_, ?_⟩
  · calc ((g 0).inv * quatB r * (g 0).val) * ((g 0).inv * quatB r * (g 0).val)
        = (g 0).inv * quatB r * ((g 0).val * (g 0).inv) * quatB r * (g 0).val := by
          simp only [Matrix.mul_assoc]
      _ = (g 0).inv * (quatB r * quatB r) * (g 0).val := by
          rw [(g 0).val_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (g 0).inv * (a • 1) * (g 0).val := by rw [quatB_mul_self r a hr]
      _ = a • 1 := by simp
  · calc ((g 0).inv * quatC b * (g 0).val) * ((g 0).inv * quatC b * (g 0).val)
        = (g 0).inv * quatC b * ((g 0).val * (g 0).inv) * quatC b * (g 0).val := by
          simp only [Matrix.mul_assoc]
      _ = (g 0).inv * (quatC b * quatC b) * (g 0).val := by
          rw [(g 0).val_inv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (g 0).inv * (b • 1) * (g 0).val := by rw [quatC_mul_self b]
      _ = b • 1 := by simp
  · calc ((g 0).inv * quatB r * (g 0).val) * ((g 0).inv * quatC b * (g 0).val) +
          ((g 0).inv * quatC b * (g 0).val) * ((g 0).inv * quatB r * (g 0).val)
        = (g 0).inv * (quatB r * quatC b + quatC b * quatB r) * (g 0).val := by
          simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
          congr 1 <;> rw [← Matrix.mul_assoc (g 0).val (g 0).inv, (g 0).val_inv, one_mul]
      _ = 0 := by rw [quatB_anticomm_quatC r b, Matrix.mul_zero, Matrix.zero_mul]

private lemma quatPair_to_isomorphic_quatRep
    (A : Rep ℂ sQ tQ dQ) (u a b r : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hr : r * r = a)
    (hu : u * (A 0).det = 1)
    (hBB : ((u • (A 0).adjugate) * A 1) * ((u • (A 0).adjugate) * A 1) = a • 1)
    (hCC : ((u • (A 0).adjugate) * A 2) * ((u • (A 0).adjugate) * A 2) = b • 1)
    (hBC : ((u • (A 0).adjugate) * A 1) * ((u • (A 0).adjugate) * A 2) +
           ((u • (A 0).adjugate) * A 2) * ((u • (A 0).adjugate) * A 1) = 0) :
    Isomorphic A (quatRep r b) := by
  have hr_ne : r ≠ 0 := by intro h0; apply ha; rw [← hr, h0, zero_mul]
  set B : M2 ℂ := (u • (A 0).adjugate) * A 1
  set C : M2 ℂ := (u • (A 0).adjugate) * A 2
  have hBplus_ne : B + r • 1 ≠ 0 := by
    intro h0
    have hBeq : B = -r • 1 := by
      have := eq_neg_of_add_eq_zero_left h0
      simpa [neg_smul] using this
    rw [hBeq] at hBC
    have hC0 : (-2 * r) • C = 0 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, ← add_smul,
        show (-r) + (-r) = -2 * r by ring] at hBC
      exact hBC
    have hCzero : C = 0 := (smul_eq_zero.mp hC0).resolve_left
      (mul_ne_zero (by norm_num) hr_ne)
    rw [hCzero, Matrix.zero_mul] at hCC
    have hb0 : b = 0 := by
      have he := congr_fun (congr_fun hCC 0) 0
      simpa using he.symm
    exact hb hb0
  have hv_ex : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ B.mulVec v = r • v := by
    have hne : ∃ i j, (B + r • 1) i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hBplus_ne
      ext i j; exact hall i j
    obtain ⟨i, j, hij⟩ := hne
    let e : Fin 2 → ℂ := Pi.single j 1
    let v : Fin 2 → ℂ := (B + r • 1).mulVec e
    have hv_ne : v ≠ 0 := by
      intro hv0
      apply hij
      have := congr_fun hv0 i
      simpa [v, e, Matrix.mulVec_single] using this
    have hmul0 : (B - r • 1) * (B + r • 1) = 0 := by
      calc (B - r • 1) * (B + r • 1)
          = B * B - (r * r) • 1 := by
            simp [Matrix.sub_mul, Matrix.mul_add]
            module
        _ = 0 := by rw [hr, hBB, sub_self]
    have hBv : B.mulVec v = r • v := by
      have h0 : (B - r • 1).mulVec v = 0 := by
        show (B - r • 1).mulVec ((B + r • 1).mulVec e) = 0
        rw [Matrix.mulVec_mulVec, hmul0, Matrix.zero_mulVec]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
      exact sub_eq_zero.mp h0
    exact ⟨v, hv_ne, hBv⟩
  obtain ⟨v, hv_ne, hBv⟩ := hv_ex
  let w : Fin 2 → ℂ := C.mulVec v
  have hBw : B.mulVec w = (-r) • w := by
    have hCB : B * C = -(C * B) := eq_neg_of_add_eq_zero_left hBC
    calc B.mulVec w = (B * C).mulVec v := Matrix.mulVec_mulVec v B C
      _ = (-(C * B)).mulVec v := by rw [hCB]
      _ = -C.mulVec (B.mulVec v) := by rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
      _ = -C.mulVec (r • v) := by rw [hBv]
      _ = (-r) • w := by rw [Matrix.mulVec_smul, neg_smul]
  have hCw : C.mulVec w = b • v := by
    calc C.mulVec w = (C * C).mulVec v := Matrix.mulVec_mulVec v C C
      _ = (b • (1 : M2 ℂ)).mulVec v := by rw [hCC]
      _ = b • v := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, Matrix.mulVec_zero] at hCw
    exact hv_ne ((smul_eq_zero.mp hCw.symm).resolve_left hb)
  let P : M2 ℂ := Matrix.of fun i j => if j = 0 then v i else w i
  have hPdet : P.det ≠ 0 := by
    intro hd
    rw [Matrix.det_fin_two] at hd
    simp [P] at hd
    have hrel : w 1 • v - v 1 • w = 0 := by
      ext i
      fin_cases i
      · simp; linear_combination hd
      · simp; ring
    have hrel2 : w 0 • v - v 0 • w = 0 := by
      ext i
      fin_cases i
      · simp; ring
      · simp; linear_combination -hd
    have hlin : ∀ c₀ c₁ : ℂ, c₀ • v + c₁ • w = 0 → c₀ = 0 ∧ c₁ = 0 := by
      intro c₀ c₁ hsum
      have hBsum : (c₀ * r) • v + (-c₁ * r) • w = 0 := by
        have := congr_arg B.mulVec hsum
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hBv, hBw,
          Matrix.mulVec_zero, smul_smul, smul_smul] at this
        simpa [mul_neg, neg_mul] using this
      have h1 : (2 * c₀ * r) • v = 0 := by
        have : r • (c₀ • v + c₁ • w) + ((c₀ * r) • v + (-c₁ * r) • w) = 0 := by
          rw [hsum, hBsum, smul_zero, add_zero]
        have heq : r • (c₀ • v + c₁ • w) + ((c₀ * r) • v + (-c₁ * r) • w) =
            (2 * c₀ * r) • v := by
          ext i; simp; ring
        rwa [heq] at this
      have hc0 : c₀ = 0 := by
        have := (smul_eq_zero.mp h1).resolve_right hv_ne
        have := (mul_eq_zero.mp this).resolve_right hr_ne
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      rw [hc0, zero_smul, zero_add] at hsum
      exact ⟨hc0, (smul_eq_zero.mp hsum).resolve_right hw_ne⟩
    have ⟨hw1, hv1⟩ := hlin (w 1) (-v 1) (by rw [sub_eq_add_neg, ← neg_smul] at hrel; exact hrel)
    have ⟨hw0, hv0⟩ := hlin (w 0) (-v 0) (by rw [sub_eq_add_neg, ← neg_smul] at hrel2; exact hrel2)
    apply hv_ne; ext i; fin_cases i
    · exact neg_eq_zero.mp hv0
    · exact neg_eq_zero.mp hv1
  have hPunit : IsUnit P := (Matrix.isUnit_iff_isUnit_det P).mpr (Ne.isUnit hPdet)
  have hA0unit : IsUnit (A 0) :=
    (Matrix.isUnit_iff_isUnit_det (A 0)).mpr (isUnit_iff_exists_inv'.mpr ⟨u, hu⟩)
  let pU : (M2 ℂ)ˣ := hPunit.unit
  let aU : (M2 ℂ)ˣ := hA0unit.unit
  let g0 : (M2 ℂ)ˣ := pU⁻¹
  let g1 : (M2 ℂ)ˣ := pU⁻¹ * aU⁻¹
  have haU_inv : aU.inv = u • (A 0).adjugate := by
    have hmul : aU.val * (u • (A 0).adjugate) = 1 := by
      show A 0 * (u • (A 0).adjugate) = 1
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hu, one_smul]
    calc aU.inv = aU.inv * (aU.val * (u • (A 0).adjugate)) := by rw [hmul, Matrix.mul_one]
      _ = (aU.inv * aU.val) * (u • (A 0).adjugate) := by rw [Matrix.mul_assoc]
      _ = u • (A 0).adjugate := by rw [aU.inv_val, one_mul]
  have hBP : B * P = P * quatB r := by
    ext i j
    fin_cases j
    · have := congr_fun hBv i
      simp [P, quatB, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this ⊢
      linear_combination this
    · have := congr_fun hBw i
      simp [P, quatB, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this ⊢
      linear_combination this
  have hCP : C * P = P * quatC b := by
    ext i j
    fin_cases j
    · fin_cases i <;> simp [P, quatC, w, Matrix.mul_apply, Fin.sum_univ_two]
    · have := congr_fun hCw i
      simp [P, quatC, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this ⊢
      linear_combination this
  refine ⟨![g0, g1], ?_⟩
  intro aIdx
  fin_cases aIdx
  · show g1.val * A 0 = (quatRep r b 0) * g0.val
    calc g1.val * A 0 = pU.inv * (aU.inv * aU.val) := by simp [g1, aU, Matrix.mul_assoc]
      _ = g0.val := by rw [aU.inv_val, Matrix.mul_one]; rfl
      _ = (quatRep r b 0) * g0.val := by simp [quatRep]
  · show g1.val * A 1 = (quatRep r b 1) * g0.val
    calc g1.val * A 1
        = pU.inv * (aU.inv * A 1) := by simp [g1, Matrix.mul_assoc]
      _ = pU.inv * (B * pU.val * pU.inv) := by
          rw [haU_inv, Matrix.mul_assoc B, pU.val_inv, Matrix.mul_one]
      _ = pU.inv * ((B * P) * pU.inv) := by rfl
      _ = pU.inv * ((P * quatB r) * pU.inv) := by rw [hBP]
      _ = (pU.inv * pU.val) * quatB r * pU.inv := by simp [pU, Matrix.mul_assoc]
      _ = quatB r * g0.val := by rw [pU.inv_val, one_mul]; rfl
  · show g1.val * A 2 = (quatRep r b 2) * g0.val
    calc g1.val * A 2
        = pU.inv * (aU.inv * A 2) := by simp [g1, Matrix.mul_assoc]
      _ = pU.inv * (C * pU.val * pU.inv) := by
          rw [haU_inv, Matrix.mul_assoc C, pU.val_inv, Matrix.mul_one]
      _ = pU.inv * ((C * P) * pU.inv) := by rfl
      _ = pU.inv * ((P * quatC b) * pU.inv) := by rw [hCP]
      _ = (pU.inv * pU.val) * quatC b * pU.inv := by simp [pU, Matrix.mul_assoc]
      _ = quatC b * g0.val := by rw [pU.inv_val, one_mul]; rfl

/-! ### Step 3: Algebraic geometry lemma via Chevalley's theorem -/

private lemma exists_basicOpen_subset_of_isConstructible_of_bot_mem
    {B : Type*} [CommRing B] [IsDomain B] {s : Set (PrimeSpectrum B)}
    (hs : Topology.IsConstructible s) (hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) ∈ s) :
    ∃ h : B, h ≠ 0 ∧ (PrimeSpectrum.basicOpen h : Set (PrimeSpectrum B)) ⊆ s := by
  obtain ⟨S, rfl⟩ := PrimeSpectrum.exists_constructibleSetData_iff.mpr hs
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
    PrimeSpectrum.mem_zeroLocus, Set.subset_def, Set.mem_range, forall_exists_index,
    Set.mem_singleton_iff, forall_eq] at hbot
  obtain ⟨C, hCS, hCg, hCf⟩ := hbot
  have hCg0 : ∀ i, C.g i = 0 := fun i => hCg _ i rfl
  refine ⟨C.f, hCf, fun p hp => ?_⟩
  simp only [PrimeSpectrum.ConstructibleSetData.toSet, Set.mem_iUnion,
    PrimeSpectrum.BasicConstructibleSetData.toSet, Set.mem_sdiff,
    PrimeSpectrum.mem_zeroLocus, Set.subset_def, Set.mem_range, forall_exists_index,
    Set.mem_singleton_iff, forall_eq]
  refine ⟨C, hCS, fun _ i hi => by rw [← hi, hCg0 i]; exact p.asIdeal.zero_mem, hp⟩

private lemma exists_lift_of_mem_basicOpen
    {B S : Type*} [CommRing B] [IsDomain B] [CommRing S] [IsDomain S]
    [Algebra ℂ B] [Algebra ℂ S] [Algebra.FiniteType ℂ B] [Algebra.FiniteType ℂ S]
    (φ : B →ₐ[ℂ] S) (hφ : Function.Injective φ) :
    ∃ h : B, h ≠ 0 ∧
      ∀ ev : B →ₐ[ℂ] ℂ, ev h ≠ 0 → ∃ f : S →ₐ[ℂ] ℂ, f.comp φ = ev := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  let : Algebra B S := φ.toRingHom.toAlgebra
  have : IsScalarTower ℂ B S := IsScalarTower.of_algebraMap_eq fun c => (φ.commutes c).symm
  have : Algebra.FiniteType B S := Algebra.FiniteType.of_restrictScalars_finiteType ℂ B S
  have : Algebra.FinitePresentation B S := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have hcons : Topology.IsConstructible (Set.range (PrimeSpectrum.comap φ.toRingHom)) :=
    PrimeSpectrum.isConstructible_range_comap (RingHom.finitePresentation_algebraMap.mpr inferInstance)
  have hbot : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum B) ∈
      Set.range (PrimeSpectrum.comap φ.toRingHom) := by
    refine ⟨⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    exact Ideal.ext fun x => by
      simp only [Ideal.mem_bot, AlgHom.toRingHom_eq_coe]
      exact ⟨fun hx => hφ (by simpa using hx), fun hx => by simp [hx]⟩
  obtain ⟨h, hh, hsub⟩ := exists_basicOpen_subset_of_isConstructible_of_bot_mem hcons hbot
  refine ⟨h, hh, fun ev hev => ?_⟩
  let m : Ideal B := RingHom.ker ev.toRingHom
  have hm_surj : Function.Surjective ev.toRingHom := fun c => ⟨algebraMap ℂ B c, ev.commutes c⟩
  have hm_max : m.IsMaximal := RingHom.ker_isMaximal_of_surjective ev.toRingHom hm_surj
  have hmem : (⟨m, hm_max.isPrime⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen h := by
    change h ∉ m
    simpa [m, RingHom.mem_ker] using hev
  obtain ⟨p, hp⟩ := hsub hmem
  obtain ⟨M, hM_max, hpM⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  have hm_le : m ≤ M.comap φ.toRingHom := by
    have : p.asIdeal.comap φ.toRingHom = m := congr_arg PrimeSpectrum.asIdeal hp
    rw [← this]
    exact Ideal.comap_mono hpM
  have hcomap_ne_top : M.comap φ.toRingHom ≠ ⊤ := by
    intro htop
    exact hM_max.ne_top ((Ideal.eq_top_iff_one M).mpr (by
      have : (1 : B) ∈ M.comap φ.toRingHom := htop ▸ Submodule.mem_top
      simpa using this))
  have hm_eq : M.comap φ.toRingHom = m := (hm_max.eq_of_le hcomap_ne_top hm_le).symm
  let : Field (S ⧸ M) := Ideal.Quotient.field M
  have : Algebra.FiniteType ℂ (S ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ M) Ideal.Quotient.mk_surjective
  have : Module.Finite ℂ (S ⧸ M) :=
    finite_of_finite_type_of_isJacobsonRing ℂ (S ⧸ M)
  have : Algebra.IsAlgebraic ℂ (S ⧸ M) := Algebra.IsIntegral.isAlgebraic
  let e : (S ⧸ M) →ₐ[ℂ] ℂ := IsAlgClosed.lift
  let f : S →ₐ[ℂ] ℂ := e.comp (Ideal.Quotient.mkₐ ℂ M)
  refine ⟨f, AlgHom.ext fun b => ?_⟩
  have hmem_m : b - algebraMap ℂ B (ev b) ∈ m := by
    change ev (b - algebraMap ℂ B (ev b)) = 0
    simp [ev.commutes]
  have hmem_M : φ b - algebraMap ℂ S (ev b) ∈ M := by
    have : b - algebraMap ℂ B (ev b) ∈ M.comap φ.toRingHom := hm_eq.symm ▸ hmem_m
    simpa [Ideal.mem_comap, map_sub, φ.commutes] using this
  have hq0 : Ideal.Quotient.mk M (φ b - algebraMap ℂ S (ev b)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hmem_M
  have hf0 : f (φ b - algebraMap ℂ S (ev b)) = 0 := by
    change e (Ideal.Quotient.mk M (φ b - algebraMap ℂ S (ev b))) = 0
    rw [hq0, map_zero]
  rw [map_sub, f.commutes, sub_eq_zero] at hf0
  exact hf0

private lemma exists_nonzero_eval_fin2 (g : MvPolynomial (Fin 2) ℂ) (hg : g ≠ 0) :
    ∃ t : Fin 2 → ℂ, MvPolynomial.eval t g ≠ 0 := by
  by_contra h
  push Not at h
  exact hg (MvPolynomial.funext fun t => by simpa using h t)

private lemma exists_poly_clear_denom {A : Type*} [CommRing A] [IsDomain A]
    (q : Polynomial (FractionRing A)) :
    ∃ (s : A) (qA : Polynomial A), s ≠ 0 ∧
      qA.map (algebraMap A (FractionRing A)) =
        Polynomial.C (algebraMap A (FractionRing A) s) * q := by
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ ih₁ ih₂ =>
    obtain ⟨s₁, q₁A, hs₁, h₁⟩ := ih₁
    obtain ⟨s₂, q₂A, hs₂, h₂⟩ := ih₂
    refine ⟨s₁ * s₂, Polynomial.C s₂ * q₁A + Polynomial.C s₁ * q₂A, mul_ne_zero hs₁ hs₂, ?_⟩
    simp [Polynomial.map_add, Polynomial.map_mul, h₁, h₂]
    ring
  | monomial n c =>
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) c
    refine ⟨b, Polynomial.monomial n a, mem_nonZeroDivisors_iff_ne_zero.mp hb, ?_⟩
    rw [Polynomial.map_monomial, Polynomial.C_mul_monomial]
    congr 1
    have hbz : algebraMap A (FractionRing A) b ≠ 0 :=
      fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp hb
        ((IsFractionRing.to_map_eq_zero_iff (K := FractionRing A)).mp h0)
    rw [mul_div_cancel₀ _ hbz]

private lemma exists_two_distinct_roots (p0 : Polynomial ℂ)
    (hp0_monic : p0.Monic) (hp0_sep : p0.Separable) (hp0_deg : 2 ≤ p0.natDegree) :
    ∃ θ₁ θ₂ : ℂ, θ₁ ≠ θ₂ ∧ p0.eval θ₁ = 0 ∧ p0.eval θ₂ = 0 := by
  have hroots_nodup : p0.roots.Nodup := Polynomial.nodup_roots hp0_sep
  have hroots_card : 2 ≤ p0.roots.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree]; exact hp0_deg
  cases hrl : p0.roots.toList with
  | nil =>
    have : p0.roots.card = 0 := by rw [← Multiset.length_toList, hrl]; rfl
    omega
  | cons a tl =>
    cases tl with
    | nil =>
      have : p0.roots.card = 1 := by rw [← Multiset.length_toList, hrl]; rfl
      omega
    | cons b tl' =>
      have hnd : (a :: b :: tl').Nodup := by
        rw [← Multiset.coe_nodup, ← hrl, Multiset.coe_toList]; exact hroots_nodup
      have ha : a ∈ p0.roots := by rw [← Multiset.mem_toList, hrl]; simp
      have hb : b ∈ p0.roots := by rw [← Multiset.mem_toList, hrl]; simp
      have hab : a ≠ b := fun heq => (List.nodup_cons.mp hnd).1 (by simp [heq])
      exact ⟨a, b, hab,
        (Polynomial.mem_roots hp0_monic.ne_zero).mp ha,
        (Polynomial.mem_roots hp0_monic.ne_zero).mp hb⟩

private lemma finiteType_away {A : Type*} [CommRing A] (s : A) :
    Algebra.FiniteType A (Localization.Away s) := by
  let inv : Localization.Away s := IsLocalization.Away.invSelf s
  have hinv : inv * algebraMap A (Localization.Away s) s = 1 := by
    rw [mul_comm]; exact IsLocalization.Away.mul_invSelf s
  have hsurj : Function.Surjective (Polynomial.aeval inv : Polynomial A →ₐ[A] Localization.Away s) := by
    intro y
    obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) y
    obtain ⟨m, hm⟩ := b.2
    refine ⟨Polynomial.C a * Polynomial.X ^ m, ?_⟩
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
    symm
    rw [IsLocalization.mk'_eq_iff_eq_mul, mul_assoc, ← hm, map_pow, ← mul_pow, hinv, one_pow,
      mul_one]
  exact Algebra.FiniteType.of_surjective (Polynomial.aeval inv) hsurj

private lemma isLocalization_away_lift_inj {A R K : Type*} [CommRing A] [IsDomain A]
    [CommRing R] [IsDomain R] [Algebra A R] [CommRing K] [Algebra A K]
    [IsFractionRing A K] (s : A) (_hs : s ≠ 0) (j : R →+* K)
    [IsLocalization.Away s R]
    (hcomp : ∀ a : A, j (algebraMap A R a) = algebraMap A K a) :
    Function.Injective j := by
  intro y₁ y₂ hy
  obtain ⟨a₁, b₁, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) y₁
  obtain ⟨a₂, b₂, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers s) y₂
  have hmul : ∀ (a : A) (b : Submonoid.powers s),
      j (IsLocalization.mk' R a b) * algebraMap A K b.1 = algebraMap A K a := fun a b => by
    rw [← hcomp b.1, ← map_mul, IsLocalization.mk'_spec, hcomp]
  have h1 : algebraMap A K (a₁ * b₂.1) = algebraMap A K (a₂ * b₁.1) := by
    calc algebraMap A K (a₁ * b₂.1) = algebraMap A K a₁ * algebraMap A K b₂.1 := map_mul _ _ _
      _ = j (IsLocalization.mk' R a₁ b₁) * algebraMap A K b₁.1 * algebraMap A K b₂.1 := by
          rw [hmul]
      _ = j (IsLocalization.mk' R a₂ b₂) * algebraMap A K b₂.1 * algebraMap A K b₁.1 := by
          rw [hy]; ring
      _ = algebraMap A K a₂ * algebraMap A K b₁.1 := by rw [hmul]
      _ = algebraMap A K (a₂ * b₁.1) := (map_mul _ _ _).symm
  exact IsLocalization.mk'_eq_of_eq' (IsFractionRing.injective A K h1).symm

private lemma case2_contradiction
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] R) (hι : Function.Injective ι)
    (hinj : ∀ f₁ f₂ : R →ₐ[ℂ] ℂ,
      f₁ (ι (MvPolynomial.X 0)) ≠ 0 → f₁ (ι (MvPolynomial.X 1)) ≠ 0 →
      f₁.comp ι = f₂.comp ι → f₁ = f₂)
    (x : R)
    (p : Polynomial (FractionRing (MvPolynomial (Fin 2) ℂ)))
    (hp_monic : p.Monic) (hp_irred : Irreducible p) (hp_deg : 2 ≤ p.natDegree)
    (hp_eval : Polynomial.eval₂
      (IsFractionRing.map (A := MvPolynomial (Fin 2) ℂ) (B := R)
        (K := FractionRing (MvPolynomial (Fin 2) ℂ)) (L := FractionRing R) hι)
      (algebraMap R (FractionRing R) x) p = 0) : False := by
  let A := MvPolynomial (Fin 2) ℂ
  let K := FractionRing A
  let L := FractionRing R
  let jKL : K →+* L := IsFractionRing.map (A := A) (B := R) (K := K) (L := L) hι
  have hjKL_comp : ∀ a : A, jKL (algebraMap A K a) = algebraMap R L (ι a) := fun a =>
    IsLocalization.map_eq _ a
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  obtain ⟨uK, vK, huvK⟩ := hp_irred.separable
  obtain ⟨sp, pA, hsp, hpA⟩ := exists_poly_clear_denom p
  obtain ⟨su, uA, hsu, huA⟩ := exists_poly_clear_denom uK
  obtain ⟨sv, vA, hsv, hvA⟩ := exists_poly_clear_denom vK
  let s : A := sp * su * sv
  have hs_ne : s ≠ 0 := mul_ne_zero (mul_ne_zero hsp hsu) hsv
  have hιs_ne : ι s ≠ 0 := fun h0 => hs_ne (hι (by simpa using h0))
  let As := Localization.Away s
  let Rs := Localization.Away (ι s)
  have : IsDomain As := IsLocalization.isDomain_localization (by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hs_ne))
  have : IsDomain Rs := IsLocalization.isDomain_localization (by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hιs_ne))
  have hsK_ne : algebraMap A K s ≠ 0 :=
    fun h0 => hs_ne ((IsFractionRing.to_map_eq_zero_iff (K := K)).mp h0)
  have hιsL_ne : algebraMap R L (ι s) ≠ 0 :=
    fun h0 => hιs_ne ((IsFractionRing.to_map_eq_zero_iff (K := L)).mp h0)
  let jAsK : As →+* K := IsLocalization.lift (g := algebraMap A K) fun y : Submonoid.powers s => by
    obtain ⟨n, hn⟩ := y.2; rw [← hn, map_pow]; exact (IsUnit.mk0 _ hsK_ne).pow n
  have hjAsK_comp : ∀ a : A, jAsK (algebraMap A As a) = algebraMap A K a := IsLocalization.lift_eq _
  have hjAsK_inj : Function.Injective jAsK :=
    isLocalization_away_lift_inj s hs_ne jAsK hjAsK_comp
  let jRsL : Rs →+* L := IsLocalization.lift (g := algebraMap R L) fun y : Submonoid.powers (ι s) => by
    obtain ⟨n, hn⟩ := y.2; rw [← hn, map_pow]; exact (IsUnit.mk0 _ hιsL_ne).pow n
  have hjRsL_comp : ∀ r : R, jRsL (algebraMap R Rs r) = algebraMap R L r := IsLocalization.lift_eq _
  have hjRsL_inj : Function.Injective jRsL :=
    isLocalization_away_lift_inj (ι s) hιs_ne jRsL hjRsL_comp
  let ιs : As →+* Rs := IsLocalization.map (M := Submonoid.powers s) (T := Submonoid.powers (ι s))
    Rs ι.toRingHom (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)
  have hιs_comp : ∀ a : A, ιs (algebraMap A As a) = algebraMap R Rs (ι a) := IsLocalization.map_eq _
  have hj_comm : jRsL.comp ιs = jKL.comp jAsK := by
    apply IsLocalization.ringHom_ext (Submonoid.powers s)
    exact RingHom.ext fun a => by
      change jRsL (ιs (algebraMap A As a)) = jKL (jAsK (algebraMap A As a))
      rw [hιs_comp, hjRsL_comp, hjAsK_comp, hjKL_comp]
  have hunit_fac : ∀ t₁ t₂ : A, t₁ * t₂ = s → IsUnit (algebraMap A As t₁) := fun t₁ t₂ hfac => by
    have : IsUnit (algebraMap A As (t₁ * t₂)) := by
      rw [hfac]; exact IsLocalization.Away.algebraMap_isUnit s
    rw [map_mul] at this; exact isUnit_of_mul_isUnit_left this
  have hsp_unit := hunit_fac sp (su * sv) (by ring)
  have hsu_unit := hunit_fac su (sp * sv) (by ring)
  have hsv_unit := hunit_fac sv (sp * su) (by ring)
  have hcancel_unit : ∀ (qA : Polynomial A) (qK : Polynomial K) (t : A)
      (ht : IsUnit (algebraMap A As t)),
      qA.map (algebraMap A K) = Polynomial.C (algebraMap A K t) * qK →
      (Polynomial.C ht.unit.inv * qA.map (algebraMap A As)).map jAsK = qK :=
    fun qA qK t ht hq => by
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map,
        show jAsK.comp (algebraMap A As) = algebraMap A K from RingHom.ext hjAsK_comp,
        hq, ← mul_assoc, ← Polynomial.C_mul]
      have hm : ht.unit.inv * algebraMap A As t = 1 := ht.unit.inv_val
      have h1 : jAsK ht.unit.inv * algebraMap A K t = 1 := by
        rw [← hjAsK_comp t, ← map_mul, hm, map_one]
      rw [h1, Polynomial.C_1, one_mul]
  let p1 : Polynomial As := Polynomial.C hsp_unit.unit.inv * pA.map (algebraMap A As)
  let u1 : Polynomial As := Polynomial.C hsu_unit.unit.inv * uA.map (algebraMap A As)
  let v1 : Polynomial As := Polynomial.C hsv_unit.unit.inv * vA.map (algebraMap A As)
  have hp1_map : p1.map jAsK = p := hcancel_unit pA p sp hsp_unit hpA
  have hu1_map : u1.map jAsK = uK := hcancel_unit uA uK su hsu_unit huA
  have hv1_map : v1.map jAsK = vK := hcancel_unit vA vK sv hsv_unit hvA
  have hp1_deg : p1.natDegree = p.natDegree := by
    have := Polynomial.natDegree_map_eq_of_injective hjAsK_inj p1
    rw [hp1_map] at this; exact this.symm
  have hp1_monic : p1.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp1_deg]
    apply hjAsK_inj; rw [map_one]
    have hcoeff := congr_arg (fun q : Polynomial K => q.coeff p.natDegree) hp1_map
    rw [Polynomial.coeff_map] at hcoeff
    exact hcoeff.trans hp_monic.leadingCoeff
  have hp1_eval_x : Polynomial.eval₂ ιs (algebraMap R Rs x) p1 = 0 := by
    apply hjRsL_inj
    rw [map_zero, Polynomial.hom_eval₂, hj_comm, hjRsL_comp, ← Polynomial.eval₂_map, hp1_map]
    exact hp_eval
  have huv1 : u1 * p1 + v1 * Polynomial.derivative p1 = 1 := by
    apply Polynomial.map_injective jAsK hjAsK_inj
    rw [Polynomial.map_add, Polynomial.map_mul jAsK (p := u1) (q := p1),
      Polynomial.map_mul jAsK (p := v1), Polynomial.map_one, ← Polynomial.derivative_map,
      hp1_map, hu1_map, hv1_map, huvK]
  -- Use AdjoinRoot p1 (over As) and AdjoinRoot p (field over K)
  have : Fact (Irreducible p) := ⟨hp_irred⟩
  let α : AdjoinRoot p1 →+* AdjoinRoot p :=
    AdjoinRoot.lift ((AdjoinRoot.of p).comp jAsK) (AdjoinRoot.root p) (by
      rw [← Polynomial.eval₂_map, hp1_map]; exact AdjoinRoot.eval₂_root p)
  have hα_mk : ∀ q : Polynomial As, α (AdjoinRoot.mk p1 q) = AdjoinRoot.mk p (q.map jAsK) :=
    fun q => by
      change AdjoinRoot.lift _ _ _ (AdjoinRoot.mk p1 q) = _
      rw [AdjoinRoot.lift_mk, ← Polynomial.eval₂_map]
      exact AdjoinRoot.aeval_eq (q.map jAsK)
  have hα_inj : Function.Injective α := by
    intro b₁ b₂ hb
    obtain ⟨q₁, rfl⟩ := AdjoinRoot.mk_surjective b₁
    obtain ⟨q₂, rfl⟩ := AdjoinRoot.mk_surjective b₂
    have h0 : α (AdjoinRoot.mk p1 (q₁ - q₂)) = 0 := by
      rw [map_sub (AdjoinRoot.mk p1), map_sub, hb, sub_self]
    rw [hα_mk, AdjoinRoot.mk_eq_zero] at h0
    apply sub_eq_zero.mp
    rw [← map_sub, AdjoinRoot.mk_eq_zero]
    have hdiv := Polynomial.modByMonic_add_div (q₁ - q₂) p1
    set rem := (q₁ - q₂) %ₘ p1
    have hrem_dvd : p ∣ rem.map jAsK := by
      have hmap_eq : rem.map jAsK + p * ((q₁ - q₂) /ₘ p1).map jAsK = (q₁ - q₂).map jAsK := by
        have := congr_arg (Polynomial.map jAsK) hdiv
        simpa [Polynomial.map_add, Polynomial.map_mul, hp1_map] using this
      rw [eq_sub_of_add_eq hmap_eq]
      exact dvd_sub h0 (dvd_mul_right p _)
    have hrem_zero : rem.map jAsK = 0 := by
      by_contra hne
      have hle := Polynomial.natDegree_le_of_dvd hrem_dvd hne
      have hlt : rem.degree < p1.degree := Polynomial.degree_modByMonic_lt _ hp1_monic
      have hdeg_rem : (rem.map jAsK).natDegree ≤ rem.natDegree := Polynomial.natDegree_map_le
      have hrem_ne : rem ≠ 0 := fun h0 => hne (by simp [h0])
      have hlt_nat : rem.natDegree < p1.natDegree := Polynomial.natDegree_lt_natDegree hrem_ne hlt
      omega
    have hrem0 : rem = 0 := Polynomial.map_injective jAsK hjAsK_inj (by simpa using hrem_zero)
    exact ⟨(q₁ - q₂) /ₘ p1, by simpa [rem, hrem0] using hdiv.symm⟩
  have : IsDomain (AdjoinRoot p1) := Function.Injective.isDomain α hα_inj
  have : Algebra.FiniteType ℂ As :=
    Algebra.FiniteType.trans (R := ℂ) (S := A) (A := As) inferInstance (finiteType_away s)
  have : Algebra.FiniteType ℂ Rs :=
    Algebra.FiniteType.trans (R := ℂ) (S := R) (A := Rs) inferInstance (finiteType_away (ι s))
  have : Algebra.FiniteType ℂ (AdjoinRoot p1) := inferInstance
  have hιs_comm_C : ∀ c : ℂ, ιs (algebraMap ℂ As c) = algebraMap ℂ Rs c := fun c => by
    change ιs (algebraMap A As (algebraMap ℂ A c)) = algebraMap R Rs (algebraMap ℂ R c)
    rw [hιs_comp, ι.commutes]
  let φRing : AdjoinRoot p1 →+* Rs := AdjoinRoot.lift ιs (algebraMap R Rs x) hp1_eval_x
  let φ : AdjoinRoot p1 →ₐ[ℂ] Rs :=
    { toRingHom := φRing
      commutes' := fun c => by
        change φRing (AdjoinRoot.mk p1 (Polynomial.C (algebraMap ℂ As c))) = algebraMap ℂ Rs c
        rw [AdjoinRoot.lift_mk, Polynomial.eval₂_C, hιs_comm_C] }
  have hφ_inj : Function.Injective φ := by
    let β : AdjoinRoot p →+* L := AdjoinRoot.lift jKL (algebraMap R L x) hp_eval
    have hcomp : jRsL.comp φ.toRingHom = β.comp α := by
      refine RingHom.ext fun b => ?_
      obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective b
      change jRsL (AdjoinRoot.lift ιs (algebraMap R Rs x) hp1_eval_x (AdjoinRoot.mk p1 q)) =
        β (α (AdjoinRoot.mk p1 q))
      rw [AdjoinRoot.lift_mk, hα_mk, AdjoinRoot.lift_mk,
        Polynomial.hom_eval₂, hj_comm, hjRsL_comp, Polynomial.eval₂_map]
    intro b₁ b₂ hb
    apply hα_inj
    have hβ_inj : Function.Injective β := fun x₁ x₂ hxeq => by
      by_contra hne
      have h0 : β (x₁ - x₂) = 0 := by rw [map_sub, hxeq, sub_self]
      have h1 : β ((x₁ - x₂) * (x₁ - x₂)⁻¹) = 0 := by rw [map_mul, h0, zero_mul]
      rw [mul_inv_cancel₀ (sub_ne_zero.mpr hne), map_one] at h1
      exact one_ne_zero h1
    apply hβ_inj
    have := congr_arg jRsL hb
    exact (RingHom.congr_fun hcomp b₁).symm.trans (this.trans (RingHom.congr_fun hcomp b₂))
  obtain ⟨h, hh, hlift⟩ := exists_lift_of_mem_basicOpen φ hφ_inj
  -- Use inverse of α h in the field AdjoinRoot p to get h * h' = algebraMap A _ g0 (g0 ≠ 0)
  have hαh_ne : α h ≠ 0 := fun h0 => hh (hα_inj (by simpa using h0))
  obtain ⟨qInv, hqInv⟩ := AdjoinRoot.mk_surjective (α h)⁻¹
  obtain ⟨g0, qA, hg0_ne, hqA⟩ := exists_poly_clear_denom qInv
  let h' : AdjoinRoot p1 := AdjoinRoot.mk p1 (qA.map (algebraMap A As))
  have hhh' : h * h' = AdjoinRoot.mk p1 (Polynomial.C (algebraMap A As g0)) := by
    apply hα_inj
    rw [map_mul, hα_mk, hα_mk, Polynomial.map_C, hjAsK_comp, Polynomial.map_map,
      show jAsK.comp (algebraMap A As) = algebraMap A K from RingHom.ext hjAsK_comp, hqA,
      map_mul, hqInv, mul_left_comm, mul_inv_cancel₀ hαh_ne, mul_one]
  -- Pick t : Fin 2 → ℂ where X 0 * X 1 * (s * g0) ≠ 0
  have hbig_ne : MvPolynomial.X 0 * MvPolynomial.X 1 * (s * g0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
      (mul_ne_zero hs_ne hg0_ne)
  obtain ⟨t, ht⟩ := exists_nonzero_eval_fin2 _ hbig_ne
  have ht0 : t 0 ≠ 0 := by intro h0; apply ht; simp [h0]
  have ht1 : t 1 ≠ 0 := by intro h0; apply ht; simp [h0]
  have hst : MvPolynomial.eval t s ≠ 0 := by intro h0; apply ht; simp [h0]
  have hg0t : MvPolynomial.eval t g0 ≠ 0 := by intro h0; apply ht; simp [h0]
  let evAsRing : As →+* ℂ := IsLocalization.lift (g := MvPolynomial.eval t) fun y : Submonoid.powers s => by
    obtain ⟨n, hn⟩ := y.2; rw [← hn, map_pow]; exact (IsUnit.mk0 _ hst).pow n
  have hevAs_comp : ∀ a : A, evAsRing (algebraMap A As a) = MvPolynomial.eval t a :=
    IsLocalization.lift_eq _
  let p0 : Polynomial ℂ := p1.map evAsRing
  have hp0_monic : p0.Monic := hp1_monic.map evAsRing
  have hp0_deg : 2 ≤ p0.natDegree := by
    rw [hp1_monic.natDegree_map evAsRing, hp1_deg]; exact hp_deg
  have hp0_sep : p0.Separable := by
    refine ⟨u1.map evAsRing, v1.map evAsRing, ?_⟩
    have := congr_arg (Polynomial.map evAsRing) huv1
    simpa [p0, Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using this
  obtain ⟨θ₁, θ₂, hθ12, hp0_θ₁, hp0_θ₂⟩ :=
    exists_two_distinct_roots p0 hp0_monic hp0_sep hp0_deg
  let mkEvB : (θ : ℂ) → p0.eval θ = 0 → (AdjoinRoot p1 →ₐ[ℂ] ℂ) := fun θ hθ =>
    { toRingHom := AdjoinRoot.lift evAsRing θ (by rw [← Polynomial.eval_map]; exact hθ)
      commutes' := fun c => by
        change AdjoinRoot.lift evAsRing θ _ (AdjoinRoot.mk p1 (Polynomial.C (algebraMap ℂ As c))) = c
        rw [AdjoinRoot.lift_mk, Polynomial.eval₂_C]
        change evAsRing (algebraMap A As (algebraMap ℂ A c)) = c
        rw [hevAs_comp]
        exact MvPolynomial.eval_C c }
  have hevB_h_ne : ∀ (θ : ℂ) (hθ : p0.eval θ = 0), mkEvB θ hθ h ≠ 0 := fun θ hθ h0 => by
    have hm := congr_arg (mkEvB θ hθ) hhh'
    rw [map_mul, h0, zero_mul] at hm
    have hrhs : mkEvB θ hθ (AdjoinRoot.mk p1 (Polynomial.C (algebraMap A As g0))) =
        MvPolynomial.eval t g0 := by
      change AdjoinRoot.lift evAsRing θ (by rw [← Polynomial.eval_map]; exact hθ)
        (AdjoinRoot.mk p1 (Polynomial.C (algebraMap A As g0))) = _
      rw [AdjoinRoot.lift_mk, Polynomial.eval₂_C, hevAs_comp]
    rw [hrhs] at hm
    exact hg0t hm.symm
  obtain ⟨f₁, hf₁⟩ := hlift (mkEvB θ₁ hp0_θ₁) (hevB_h_ne θ₁ hp0_θ₁)
  obtain ⟨f₂, hf₂⟩ := hlift (mkEvB θ₂ hp0_θ₂) (hevB_h_ne θ₂ hp0_θ₂)
  let f₁' : R →ₐ[ℂ] ℂ := f₁.comp (IsScalarTower.toAlgHom ℂ R Rs)
  let f₂' : R →ₐ[ℂ] ℂ := f₂.comp (IsScalarTower.toAlgHom ℂ R Rs)
  have hf'_evalA : ∀ (f : Rs →ₐ[ℂ] ℂ) (θ : ℂ) (hθ : p0.eval θ = 0),
      f.comp φ = mkEvB θ hθ → ∀ a : A, f (algebraMap R Rs (ι a)) = MvPolynomial.eval t a := by
    intro f θ hθ hf a
    have hpt := congr_arg (fun g : AdjoinRoot p1 →ₐ[ℂ] ℂ =>
      g (AdjoinRoot.mk p1 (Polynomial.C (algebraMap A As a)))) hf
    have hL : φ (AdjoinRoot.mk p1 (Polynomial.C (algebraMap A As a))) = algebraMap R Rs (ι a) := by
      change AdjoinRoot.lift ιs (algebraMap R Rs x) hp1_eval_x
        (AdjoinRoot.mk p1 (Polynomial.C (algebraMap A As a))) = _
      rw [AdjoinRoot.lift_mk, Polynomial.eval₂_C, hιs_comp]
    have hR : mkEvB θ hθ (AdjoinRoot.mk p1 (Polynomial.C (algebraMap A As a))) =
        MvPolynomial.eval t a := by
      change AdjoinRoot.lift evAsRing θ (by rw [← Polynomial.eval_map]; exact hθ)
        (AdjoinRoot.mk p1 (Polynomial.C (algebraMap A As a))) = _
      rw [AdjoinRoot.lift_mk, Polynomial.eval₂_C, hevAs_comp]
    rw [AlgHom.comp_apply, hL, hR] at hpt
    exact hpt
  have hf'_comp : f₁'.comp ι = f₂'.comp ι := AlgHom.ext fun a => by
    change f₁ (algebraMap R Rs (ι a)) = f₂ (algebraMap R Rs (ι a))
    rw [hf'_evalA f₁ θ₁ hp0_θ₁ hf₁ a, hf'_evalA f₂ θ₂ hp0_θ₂ hf₂ a]
  have hf'_a0 : f₁' (ι (MvPolynomial.X 0)) ≠ 0 := by
    change f₁ (algebraMap R Rs (ι (MvPolynomial.X 0))) ≠ 0
    rw [hf'_evalA f₁ θ₁ hp0_θ₁ hf₁]; simpa using ht0
  have hf'_a1 : f₁' (ι (MvPolynomial.X 1)) ≠ 0 := by
    change f₁ (algebraMap R Rs (ι (MvPolynomial.X 1))) ≠ 0
    rw [hf'_evalA f₁ θ₁ hp0_θ₁ hf₁]; simpa using ht1
  have hfeq := hinj f₁' f₂' hf'_a0 hf'_a1 hf'_comp
  have hfx1 : f₁' x = θ₁ := by
    have hpt := congr_arg (fun g : AdjoinRoot p1 →ₐ[ℂ] ℂ => g (AdjoinRoot.root p1)) hf₁
    change f₁ (AdjoinRoot.lift ιs (algebraMap R Rs x) hp1_eval_x (AdjoinRoot.mk p1 Polynomial.X)) =
      AdjoinRoot.lift evAsRing θ₁ (by rw [← Polynomial.eval_map]; exact hp0_θ₁)
        (AdjoinRoot.mk p1 Polynomial.X) at hpt
    rw [AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, Polynomial.eval₂_X, Polynomial.eval₂_X] at hpt
    exact hpt
  have hfx2 : f₂' x = θ₂ := by
    have hpt := congr_arg (fun g : AdjoinRoot p1 →ₐ[ℂ] ℂ => g (AdjoinRoot.root p1)) hf₂
    change f₂ (AdjoinRoot.lift ιs (algebraMap R Rs x) hp1_eval_x (AdjoinRoot.mk p1 Polynomial.X)) =
      AdjoinRoot.lift evAsRing θ₂ (by rw [← Polynomial.eval_map]; exact hp0_θ₂)
        (AdjoinRoot.mk p1 Polynomial.X) at hpt
    rw [AdjoinRoot.lift_mk, AdjoinRoot.lift_mk, Polynomial.eval₂_X, Polynomial.eval₂_X] at hpt
    exact hpt
  exact hθ12 (hfx1 ▸ hfx2 ▸ congr_arg (fun g : R →ₐ[ℂ] ℂ => g x) hfeq)

private lemma injective_fibers_implies_algHom_frac
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℂ R] [Algebra.FiniteType ℂ R]
    (ι : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] R) (hι : Function.Injective ι)
    (hinj : ∀ f₁ f₂ : R →ₐ[ℂ] ℂ,
      f₁ (ι (MvPolynomial.X 0)) ≠ 0 → f₁ (ι (MvPolynomial.X 1)) ≠ 0 →
      f₁.comp ι = f₂.comp ι → f₁ = f₂) :
    ∃ ψ : R →ₐ[ℂ] FractionRing (MvPolynomial (Fin 2) ℂ),
      ∀ p : MvPolynomial (Fin 2) ℂ, ψ (ι p) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ)) p := by
  let A := MvPolynomial (Fin 2) ℂ
  let K := FractionRing A
  let L := FractionRing R
  let : Algebra A R := ι.toRingHom.toAlgebra
  have : IsScalarTower ℂ A R := IsScalarTower.of_algebraMap_eq fun c => (ι.commutes c).symm
  let jKL : K →+* L := IsFractionRing.map (A := A) (B := R) (K := K) (L := L) hι
  have hjKL_comp : ∀ a : A, jKL (algebraMap A K a) = algebraMap R L (ι a) := fun a =>
    IsLocalization.map_eq _ a
  let : Algebra K L := jKL.toAlgebra
  have : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a => (hjKL_comp a).symm
  suffices hsurj : Function.Surjective jKL by
    let eKL : K ≃+* L := RingEquiv.ofBijective jKL ⟨jKL.injective, hsurj⟩
    have heKL_symm_alg : ∀ a : A, eKL.symm (algebraMap R L (ι a)) = algebraMap A K a := fun a => by
      apply eKL.injective
      rw [eKL.apply_symm_apply]
      exact (hjKL_comp a).symm
    let ψRing : R →+* K := eKL.symm.toRingHom.comp (algebraMap R L)
    refine ⟨{ toRingHom := ψRing, commutes' := fun c => ?_ }, fun p => heKL_symm_alg p⟩
    change eKL.symm (algebraMap R L (algebraMap ℂ R c)) = algebraMap ℂ K c
    rw [show algebraMap ℂ R c = ι (algebraMap ℂ A c) from (ι.commutes c).symm, heKL_symm_alg]
    rfl
  by_contra hnsurj
  have hx_ex : ∃ x : R, algebraMap R L x ∉ Set.range jKL := by
    by_contra hall
    push Not at hall
    apply hnsurj
    intro y
    obtain ⟨r₁, r₂, hr₂, rfl⟩ := IsFractionRing.div_surjective (A := R) y
    obtain ⟨k₁, hk₁⟩ := hall r₁
    obtain ⟨k₂, hk₂⟩ := hall r₂
    refine ⟨k₁ / k₂, ?_⟩
    rw [map_div₀, hk₁, hk₂]
  obtain ⟨x, hx⟩ := hx_ex
  by_cases htr : Transcendental K (algebraMap R L x)
  · -- Case 1: x is transcendental over K
    let φ : Polynomial A →ₐ[ℂ] R :=
      { toRingHom := Polynomial.eval₂RingHom ι.toRingHom x
        commutes' := fun c => by
          show Polynomial.eval₂ ι.toRingHom x (Polynomial.C (algebraMap ℂ A c)) = algebraMap ℂ R c
          rw [Polynomial.eval₂_C]
          exact ι.commutes c }
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      apply sub_eq_zero.mp
      have hp0 : φ (p - q) = 0 := by rw [map_sub, hpq, sub_self]
      have hmap0 : Polynomial.aeval (algebraMap R L x) ((p - q).map (algebraMap A K)) = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomp : (algebraMap K L).comp (algebraMap A K) =
            (algebraMap R L).comp ι.toRingHom := RingHom.ext fun a => hjKL_comp a
        rw [hcomp, ← Polynomial.hom_eval₂]
        change algebraMap R L (φ (p - q)) = 0
        rw [hp0, map_zero]
      have hpoly0 : (p - q).map (algebraMap A K) = 0 := by
        by_contra hne
        exact htr ⟨(p - q).map (algebraMap A K), hne, hmap0⟩
      exact Polynomial.map_injective (algebraMap A K) (IsFractionRing.injective A K)
        (by simpa using hpoly0)
    obtain ⟨h, hh, hlift⟩ := exists_lift_of_mem_basicOpen φ hφ_inj
    obtain ⟨k, hk⟩ : ∃ k : ℕ, h.coeff k ≠ 0 := by
      by_contra hall; push Not at hall
      exact hh (Polynomial.ext fun k => by simpa using hall k)
    have hprod_ne : MvPolynomial.X 0 * MvPolynomial.X 1 * h.coeff k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hk
    obtain ⟨t, ht⟩ := exists_nonzero_eval_fin2 _ hprod_ne
    have ht0 : t 0 ≠ 0 := by
      intro h0; apply ht; simp [h0]
    have ht1 : t 1 ≠ 0 := by
      intro h0; apply ht; simp [h0]
    have hck : MvPolynomial.eval t (h.coeff k) ≠ 0 := by
      intro h0; apply ht; simp [h0]
    let pC : Polynomial ℂ := h.map (MvPolynomial.eval t)
    have hpC_ne : pC ≠ 0 := by
      intro h0
      have := congr_arg (fun q : Polynomial ℂ => q.coeff k) h0
      simp [pC, hck] at this
    obtain ⟨x₁, hx₁⟩ := Infinite.exists_notMem_finset pC.roots.toFinset
    obtain ⟨x₂, hx₂⟩ := Infinite.exists_notMem_finset (insert x₁ pC.roots.toFinset)
    have hx12 : x₁ ≠ x₂ := fun heq => hx₂ (Finset.mem_insert.mpr (Or.inl heq.symm))
    have hpx1 : pC.eval x₁ ≠ 0 := fun h0 => hx₁ (by simp [Polynomial.mem_roots hpC_ne, h0])
    have hpx2 : pC.eval x₂ ≠ 0 := fun h0 => hx₂ (Finset.mem_insert.mpr (Or.inr
      (by simp [Polynomial.mem_roots hpC_ne, h0])))
    let mkEv : ℂ → (Polynomial A →ₐ[ℂ] ℂ) := fun z =>
      (Polynomial.aeval z).comp (Polynomial.mapAlgHom (MvPolynomial.aeval t))
    have hev_h : ∀ z, mkEv z h = pC.eval z := fun z => by
      have hring : (MvPolynomial.aeval t : A →ₐ[ℂ] ℂ).toRingHom = MvPolynomial.eval t :=
        RingHom.ext fun q => by simp
      change Polynomial.eval z (h.map (MvPolynomial.aeval t : A →ₐ[ℂ] ℂ).toRingHom) = pC.eval z
      rw [hring]
    obtain ⟨f₁, hf₁⟩ := hlift (mkEv x₁) (by rw [hev_h]; exact hpx1)
    obtain ⟨f₂, hf₂⟩ := hlift (mkEv x₂) (by rw [hev_h]; exact hpx2)
    have hf_comp : f₁.comp ι = f₂.comp ι := AlgHom.ext fun a => by
      have h1 := congr_arg (fun g : Polynomial A →ₐ[ℂ] ℂ => g (Polynomial.C a)) hf₁
      have h2 := congr_arg (fun g : Polynomial A →ₐ[ℂ] ℂ => g (Polynomial.C a)) hf₂
      simp [φ, mkEv] at h1 h2
      rw [AlgHom.comp_apply, AlgHom.comp_apply, h1, h2]
    have hf_a0 : f₁ (ι (MvPolynomial.X 0)) ≠ 0 := by
      have h1 := congr_arg (fun g : Polynomial A →ₐ[ℂ] ℂ => g (Polynomial.C (MvPolynomial.X 0))) hf₁
      simp [φ, mkEv] at h1
      rw [h1, MvPolynomial.aeval_X]; exact ht0
    have hf_a1 : f₁ (ι (MvPolynomial.X 1)) ≠ 0 := by
      have h1 := congr_arg (fun g : Polynomial A →ₐ[ℂ] ℂ => g (Polynomial.C (MvPolynomial.X 1))) hf₁
      simp [φ, mkEv] at h1
      rw [h1, MvPolynomial.aeval_X]; exact ht1
    have hfeq := hinj f₁ f₂ hf_a0 hf_a1 hf_comp
    have hfx1 : f₁ x = x₁ := by
      have h1 := congr_arg (fun g : Polynomial A →ₐ[ℂ] ℂ => g Polynomial.X) hf₁
      simpa [φ, mkEv] using h1
    have hfx2 : f₂ x = x₂ := by
      have h2 := congr_arg (fun g : Polynomial A →ₐ[ℂ] ℂ => g Polynomial.X) hf₂
      simpa [φ, mkEv] using h2
    exact hx12 (hfx1 ▸ hfx2 ▸ congr_arg (fun g : R →ₐ[ℂ] ℂ => g x) hfeq)
  · -- Case 2: x is algebraic over K, not in K
    have hInt : IsIntegral K (algebraMap R L x) :=
      isAlgebraic_iff_isIntegral.mp (not_not.mp htr)
    let p : Polynomial K := minpoly K (algebraMap R L x)
    have hp_monic : p.Monic := minpoly.monic hInt
    have hp_irred : Irreducible p := minpoly.irreducible hInt
    have hp_deg : 2 ≤ p.natDegree := by
      have hpos : 0 < p.natDegree := minpoly.natDegree_pos hInt
      by_contra hlt
      have h1 : p.natDegree = 1 := by omega
      have hp_eq : p = Polynomial.X + Polynomial.C (p.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp [show p.coeff 1 = 1 by rw [← h1, ← Polynomial.leadingCoeff]; exact hp_monic]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + 2),
            Polynomial.coeff_X_of_ne_one (by omega : n + 2 ≠ 1)]
      have heval0 : Polynomial.aeval (algebraMap R L x) p = 0 := minpoly.aeval K _
      rw [hp_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C] at heval0
      exact hx ⟨-p.coeff 0, by
        change algebraMap K L (-p.coeff 0) = algebraMap R L x
        rw [map_neg]
        exact (eq_neg_of_add_eq_zero_left heval0).symm⟩
    exact case2_contradiction ι hι hinj x p hp_monic hp_irred hp_deg (minpoly.aeval K _)

private lemma rational_section_of_cover
    (n : ℕ) (σ : Fin n → Type) [∀ i, Finite (σ i)]
    (I : ∀ i : Fin n, Ideal (MvPolynomial (σ i ⊕ Fin 2) ℂ))
    (hsurj : ∀ t : Fin 2 → ℂ, t 0 ≠ 0 → t 1 ≠ 0 →
      ∃ (i : Fin n) (f : MvPolynomial (σ i ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ),
        (∀ p ∈ I i, f p = 0) ∧ (∀ j : Fin 2, f (MvPolynomial.X (Sum.inr j)) = t j))
    (hinj : ∀ (i : Fin n) (f₁ f₂ : MvPolynomial (σ i ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ),
      (∀ p ∈ I i, f₁ p = 0) → (∀ p ∈ I i, f₂ p = 0) →
      f₁ (MvPolynomial.X (Sum.inr 0)) ≠ 0 → f₁ (MvPolynomial.X (Sum.inr 1)) ≠ 0 →
      (∀ j : Fin 2, f₁ (MvPolynomial.X (Sum.inr j)) = f₂ (MvPolynomial.X (Sum.inr j))) →
      f₁ = f₂) :
    ∃ (i : Fin n) (ψ : MvPolynomial (σ i ⊕ Fin 2) ℂ →ₐ[ℂ] FractionRing (MvPolynomial (Fin 2) ℂ)),
      (∀ p ∈ I i, ψ p = 0) ∧
      (∀ j : Fin 2, ψ (MvPolynomial.X (Sum.inr j)) =
        algebraMap (MvPolynomial (Fin 2) ℂ) (FractionRing (MvPolynomial (Fin 2) ℂ))
          (MvPolynomial.X j)) := by
  let A := MvPolynomial (Fin 2) ℂ
  let incl : ∀ i : Fin n, A →ₐ[ℂ] MvPolynomial (σ i ⊕ Fin 2) ℂ :=
    fun i => MvPolynomial.aeval fun j => MvPolynomial.X (Sum.inr j)
  have : ∀ i : Fin n, IsNoetherianRing (MvPolynomial (σ i ⊕ Fin 2) ℂ) := fun i => by
    have : Finite (σ i ⊕ Fin 2) := inferInstance
    infer_instance
  have hfin_min : ∀ i : Fin n, (I i).minimalPrimes.Finite := fun i =>
    Ideal.finite_minimalPrimes_of_isNoetherianRing _ (I i)
  let pairs := Σ i : Fin n, (I i).minimalPrimes
  have : Finite pairs := by
    have : ∀ i : Fin n, Finite (I i).minimalPrimes := fun i => (hfin_min i).to_subtype
    infer_instance
  -- Find (i, P) such that P.comap (incl i) = ⊥
  have hgood_ex : ∃ z : pairs, z.2.1.comap (incl z.1).toRingHom = ⊥ := by
    by_contra hall
    push Not at hall
    classical
    have : Fintype pairs := Fintype.ofFinite pairs
    have hpick : ∀ z : pairs, ∃ g : A, g ∈ z.2.1.comap (incl z.1).toRingHom ∧ g ≠ 0 := fun z =>
      Submodule.exists_mem_ne_zero_of_ne_bot (hall z)
    choose g hg_mem hg_ne using hpick
    let G : A := MvPolynomial.X 0 * MvPolynomial.X 1 * ∏ z : pairs, g z
    have hG_ne : G ≠ 0 :=
      mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
        (Finset.prod_ne_zero_iff.mpr fun z _ => hg_ne z)
    obtain ⟨t, ht⟩ := exists_nonzero_eval_fin2 G hG_ne
    have ht0 : t 0 ≠ 0 := by intro h0; apply ht; simp [G, h0]
    have ht1 : t 1 ≠ 0 := by intro h0; apply ht; simp [G, h0]
    obtain ⟨i, f, hfI, hft⟩ := hsurj t ht0 ht1
    have hle_ker : I i ≤ RingHom.ker f.toRingHom := fun p hp => hfI p hp
    have : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime _
    obtain ⟨P, hP_min, hP_le⟩ := Ideal.exists_minimalPrimes_le hle_ker
    let z : pairs := ⟨i, ⟨P, hP_min⟩⟩
    have hfz : f (incl i (g z)) = 0 := hP_le (hg_mem z)
    have hf_incl : f.comp (incl i) = MvPolynomial.aeval t := by
      ext j; simp [incl, hft]
    have hgt : MvPolynomial.eval t (g z) = 0 := by
      have : (f.comp (incl i)) (g z) = MvPolynomial.eval t (g z) := by
        rw [hf_incl, MvPolynomial.aeval_eq_eval]
      rw [← this]
      exact hfz
    apply ht
    have hdvd : g z ∣ ∏ z' : pairs, g z' := Finset.dvd_prod_of_mem g (Finset.mem_univ z)
    obtain ⟨q, hq⟩ := hdvd
    simp [G, hq, hgt]
  obtain ⟨⟨i, ⟨P, hP_min⟩⟩, hcomap_bot⟩ := hgood_ex
  have hI_le_P : I i ≤ P := hP_min.1.2
  have : P.IsPrime := hP_min.1.1
  let R := MvPolynomial (σ i ⊕ Fin 2) ℂ ⧸ P
  let : IsDomain R := Ideal.Quotient.isDomain P
  let : Algebra.FiniteType ℂ R :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ P) Ideal.Quotient.mk_surjective
  let ι : A →ₐ[ℂ] R := (Ideal.Quotient.mkₐ ℂ P).comp (incl i)
  have hι_inj : Function.Injective ι := by
    intro a b hab
    apply sub_eq_zero.mp
    have h0 : ι (a - b) = 0 := by rw [map_sub, hab, sub_self]
    have hmem : incl i (a - b) ∈ P := Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hmem_bot : a - b ∈ P.comap (incl i).toRingHom := hmem
    rw [hcomap_bot] at hmem_bot
    exact Ideal.mem_bot.mp hmem_bot
  have hinjR : ∀ f₁ f₂ : R →ₐ[ℂ] ℂ,
      f₁ (ι (MvPolynomial.X 0)) ≠ 0 → f₁ (ι (MvPolynomial.X 1)) ≠ 0 →
      f₁.comp ι = f₂.comp ι → f₁ = f₂ := by
    intro f₁ f₂ h0 h1 hcomp
    let q := Ideal.Quotient.mkₐ ℂ P
    have hιX : ∀ j : Fin 2, ι (MvPolynomial.X j) = q (MvPolynomial.X (Sum.inr j)) := fun j => by
      change q (incl i (MvPolynomial.X j)) = q (MvPolynomial.X (Sum.inr j))
      congr 1; exact MvPolynomial.aeval_X _ j
    have hfeq : f₁.comp q = f₂.comp q :=
      hinj i (f₁.comp q) (f₂.comp q)
        (fun p hp => by
          change f₁ (Ideal.Quotient.mk P p) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le_P hp), map_zero])
        (fun p hp => by
          change f₂ (Ideal.Quotient.mk P p) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le_P hp), map_zero])
        (by rw [hιX 0] at h0; exact h0)
        (by rw [hιX 1] at h1; exact h1)
        (fun j => by
          have := congr_arg (fun g : A →ₐ[ℂ] ℂ => g (MvPolynomial.X j)) hcomp
          change f₁ (ι (MvPolynomial.X j)) = f₂ (ι (MvPolynomial.X j)) at this
          rw [hιX j] at this; exact this)
    ext r
    induction r using Quotient.inductionOn with | h p =>
    exact congr_arg (fun g : MvPolynomial (σ i ⊕ Fin 2) ℂ →ₐ[ℂ] ℂ => g p) hfeq
  obtain ⟨ψR, hψR⟩ := injective_fibers_implies_algHom_frac ι hι_inj hinjR
  refine ⟨i, ψR.comp (Ideal.Quotient.mkₐ ℂ P), ?_, ?_⟩
  · intro p hp
    change ψR (Ideal.Quotient.mk P p) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI_le_P hp), map_zero]
  · intro j
    have hιX : ι (MvPolynomial.X j) = Ideal.Quotient.mkₐ ℂ P (MvPolynomial.X (Sum.inr j)) := by
      change Ideal.Quotient.mkₐ ℂ P (incl i (MvPolynomial.X j)) = _
      congr 1; exact MvPolynomial.aeval_X _ j
    change ψR (Ideal.Quotient.mkₐ ℂ P (MvPolynomial.X (Sum.inr j))) = _
    rw [← hιX]; exact hψR (MvPolynomial.X j)

/-! ### Step 4: Non-splitting of the generic quaternion algebra `(a, b)_{ℂ(a, b)}` -/

private lemma poly_sq_sub_X_mul_sq_eq_zero (p q : Polynomial ℂ)
    (h : p * p - Polynomial.X * (q * q) = 0) : p = 0 ∧ q = 0 := by
  have heq : p * p = Polynomial.X * (q * q) := sub_eq_zero.mp h
  by_cases hp : p = 0
  · subst hp
    simp at heq
    exact ⟨rfl, heq⟩
  · by_cases hq : q = 0
    · subst hq
      simp at heq
      exact absurd heq hp
    · exfalso
      have hdeg := congr_arg Polynomial.natDegree heq
      rw [Polynomial.natDegree_mul hp hp,
        Polynomial.natDegree_mul Polynomial.X_ne_zero (mul_ne_zero hq hq),
        Polynomial.natDegree_X, Polynomial.natDegree_mul hq hq] at hdeg
      omega

private lemma no_quat_norm_zero (w x y z : Polynomial (Polynomial ℂ))
    (h : w * w - Polynomial.C Polynomial.X * (x * x) -
         Polynomial.X * (y * y) + Polynomial.C Polynomial.X * Polynomial.X * (z * z) = 0) :
    w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 := by
  suffices H : ∀ d : ℕ, ∀ w x y z : Polynomial (Polynomial ℂ),
      w.natDegree + x.natDegree + y.natDegree + z.natDegree ≤ d →
      w * w - Polynomial.C Polynomial.X * (x * x) -
      Polynomial.X * (y * y) + Polynomial.C Polynomial.X * Polynomial.X * (z * z) = 0 →
      w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 from
    H _ w x y z le_rfl h
  intro d
  induction d with
  | zero =>
    intro w x y z hd heq
    have h0 := congr_arg (fun p : Polynomial (Polynomial ℂ) => p.coeff 0) heq
    simp [Polynomial.mul_coeff_zero] at h0
    have hw0 := (poly_sq_sub_X_mul_sq_eq_zero _ _ h0).1
    have hx0 := (poly_sq_sub_X_mul_sq_eq_zero _ _ h0).2
    have hwd : w = Polynomial.C (w.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hxd : x = Polynomial.C (x.coeff 0) :=
      Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hw : w = 0 := by rw [hwd, hw0, map_zero]
    have hx : x = 0 := by rw [hxd, hx0, map_zero]
    rw [hw, hx] at heq
    have heq' : Polynomial.X * (Polynomial.C Polynomial.X * (z * z) - y * y) = 0 := by
      linear_combination heq
    have hzy : y * y - Polynomial.C Polynomial.X * (z * z) = 0 := by
      have := (mul_eq_zero.mp heq').resolve_left Polynomial.X_ne_zero
      linear_combination -this
    have hzy0 := congr_arg (fun p : Polynomial (Polynomial ℂ) => p.coeff 0) hzy
    simp [Polynomial.mul_coeff_zero] at hzy0
    have ⟨hy0, hz0⟩ := poly_sq_sub_X_mul_sq_eq_zero _ _ hzy0
    have hyd : y = Polynomial.C (y.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hzd : z = Polynomial.C (z.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    exact ⟨hw, hx, by rw [hyd, hy0, map_zero], by rw [hzd, hz0, map_zero]⟩
  | succ d ih =>
    intro w x y z hd heq
    have h0 := congr_arg (fun p : Polynomial (Polynomial ℂ) => p.coeff 0) heq
    simp [Polynomial.mul_coeff_zero] at h0
    have ⟨hw0, hx0⟩ := poly_sq_sub_X_mul_sq_eq_zero _ _ h0
    obtain ⟨w', rfl⟩ := Polynomial.X_dvd_iff.mpr hw0
    obtain ⟨x', rfl⟩ := Polynomial.X_dvd_iff.mpr hx0
    have heq1 : Polynomial.X * (Polynomial.X * (w' * w') -
        Polynomial.C Polynomial.X * Polynomial.X * (x' * x') -
        y * y + Polynomial.C Polynomial.X * (z * z)) = 0 := by
      linear_combination heq
    have heq2 : Polynomial.X * (w' * w') -
        Polynomial.C Polynomial.X * Polynomial.X * (x' * x') -
        y * y + Polynomial.C Polynomial.X * (z * z) = 0 :=
      (mul_eq_zero.mp heq1).resolve_left Polynomial.X_ne_zero
    have h0' := congr_arg (fun p : Polynomial (Polynomial ℂ) => p.coeff 0) heq2
    simp [Polynomial.mul_coeff_zero] at h0'
    have h0'' : y.coeff 0 * y.coeff 0 - Polynomial.X * (z.coeff 0 * z.coeff 0) = 0 := by
      linear_combination -h0'
    have ⟨hy0, hz0⟩ := poly_sq_sub_X_mul_sq_eq_zero _ _ h0''
    obtain ⟨y', rfl⟩ := Polynomial.X_dvd_iff.mpr hy0
    obtain ⟨z', rfl⟩ := Polynomial.X_dvd_iff.mpr hz0
    have heq3 : Polynomial.X * (w' * w' - Polynomial.C Polynomial.X * (x' * x') -
        Polynomial.X * (y' * y') + Polynomial.C Polynomial.X * Polynomial.X * (z' * z')) = 0 := by
      linear_combination heq2
    have heq4 : w' * w' - Polynomial.C Polynomial.X * (x' * x') -
        Polynomial.X * (y' * y') + Polynomial.C Polynomial.X * Polynomial.X * (z' * z') = 0 :=
      (mul_eq_zero.mp heq3).resolve_left Polynomial.X_ne_zero
    by_cases hall0 : w' = 0 ∧ x' = 0 ∧ y' = 0 ∧ z' = 0
    · obtain ⟨h1, h2, h3, h4⟩ := hall0
      simp [h1, h2, h3, h4]
    · have hlt : w'.natDegree + x'.natDegree + y'.natDegree + z'.natDegree ≤ d := by
        have hdegX : ∀ p : Polynomial (Polynomial ℂ), p ≠ 0 →
            (Polynomial.X * p).natDegree = p.natDegree + 1 := fun p hp => by
          rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hp, Polynomial.natDegree_X, add_comm]
        have hleX : ∀ p : Polynomial (Polynomial ℂ),
            p.natDegree ≤ (Polynomial.X * p).natDegree := fun p => by
          by_cases hp : p = 0
          · simp [hp]
          · rw [hdegX p hp]; omega
        have hwle := hleX w'
        have hxle := hleX x'
        have hyle := hleX y'
        have hzle := hleX z'
        by_cases hw' : w' = 0
        · by_cases hx' : x' = 0
          · by_cases hy' : y' = 0
            · have hz' : z' ≠ 0 := fun h => hall0 ⟨hw', hx', hy', h⟩
              have := hdegX z' hz'; omega
            · have := hdegX y' hy'; omega
          · have := hdegX x' hx'; omega
        · have := hdegX w' hw'; omega
      obtain ⟨h1, h2, h3, h4⟩ := ih w' x' y' z' hlt heq4
      simp [h1, h2, h3, h4]

private lemma no_generic_quatPair
    (a b : FractionRing (Polynomial (Polynomial ℂ)))
    (ha_eq : a = algebraMap (Polynomial (Polynomial ℂ)) (FractionRing (Polynomial (Polynomial ℂ)))
      (Polynomial.C Polynomial.X))
    (hb_eq : b = algebraMap (Polynomial (Polynomial ℂ)) (FractionRing (Polynomial (Polynomial ℂ)))
      Polynomial.X)
    (B C : M2 (FractionRing (Polynomial (Polynomial ℂ))))
    (hBB : B * B = a • 1) (hCC : C * C = b • 1) (hBC : B * C + C * B = 0) : False := by
  let P2 := Polynomial (Polynomial ℂ)
  let K := FractionRing P2
  have h2 : (2 : K) ≠ 0 := by norm_num
  have ha : a ≠ 0 := by
    rw [ha_eq]; intro h0
    have hCX : (Polynomial.C Polynomial.X : P2) = 0 :=
      (IsFractionRing.to_map_eq_zero_iff (K := K)).mp h0
    exact Polynomial.X_ne_zero (Polynomial.C_eq_zero.mp hCX)
  have hb : b ≠ 0 := by
    rw [hb_eq]; intro h0
    exact Polynomial.X_ne_zero ((IsFractionRing.to_map_eq_zero_iff (K := K)).mp h0)
  have hCB : C * B = -(B * C) := eq_neg_of_add_eq_zero_right hBC
  have htrBC : (B * C).trace = 0 := by
    have h1 : (B * C).trace + (C * B).trace = 0 := by
      rw [← Matrix.trace_add, hBC, Matrix.trace_zero]
    rw [Matrix.trace_mul_comm C B] at h1
    exact (mul_eq_zero.mp (show 2 * (B * C).trace = 0 by linear_combination h1)).resolve_left h2
  have htrB : B.trace = 0 := by
    have h1 : (C * (B * C)).trace = b * B.trace := by
      rw [Matrix.trace_mul_comm C (B * C), Matrix.mul_assoc, hCC,
        Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have h2' : (C * (B * C)).trace = -(b * B.trace) := by
      rw [← Matrix.mul_assoc, hCB, Matrix.neg_mul, Matrix.trace_neg,
        Matrix.mul_assoc, hCC, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hbtr : 2 * b * B.trace = 0 := by linear_combination h2' - h1
    exact (mul_eq_zero.mp hbtr).resolve_left (mul_ne_zero h2 hb)
  have htrC : C.trace = 0 := by
    have h1 : (B * (C * B)).trace = a * C.trace := by
      rw [Matrix.trace_mul_comm B (C * B), Matrix.mul_assoc, hBB,
        Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have h2' : (B * (C * B)).trace = -(a * C.trace) := by
      rw [← Matrix.mul_assoc, show B * C = -(C * B) from eq_neg_of_add_eq_zero_left hBC,
        Matrix.neg_mul, Matrix.trace_neg,
        Matrix.mul_assoc, hBB, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
    have hatr : 2 * a * C.trace = 0 := by linear_combination h2' - h1
    exact (mul_eq_zero.mp hatr).resolve_left (mul_ne_zero h2 ha)
  have htr1 : (1 : M2 K).trace = 2 := by
    simp [Matrix.trace, Matrix.diag]
  have htrBB : (B * B).trace = 2 * a := by
    rw [hBB, Matrix.trace_smul, htr1, smul_eq_mul]; ring
  have htrCC : (C * C).trace = 2 * b := by
    rw [hCC, Matrix.trace_smul, htr1, smul_eq_mul]; ring
  have hBCBC : (B * C) * (B * C) = -(a * b) • 1 := by
    calc (B * C) * (B * C)
        = B * (C * B) * C := by simp only [Matrix.mul_assoc]
      _ = B * (-(B * C)) * C := by rw [hCB]
      _ = -((B * B) * (C * C)) := by simp [Matrix.mul_assoc]
      _ = -((a • 1) * (b • 1)) := by rw [hBB, hCC]
      _ = -(a * b) • 1 := by
          simp [smul_smul, mul_comm]
  have htrBCBC : ((B * C) * (B * C)).trace = -2 * a * b := by
    rw [hBCBC, Matrix.trace_smul, htr1, smul_eq_mul]; ring
  let fam : Fin 4 → M2 K := ![1, B, C, B * C]
  have hli : LinearIndependent K fam := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • (1 : M2 K) + c 1 • B + c 2 • C + c 3 • (B * C) = 0 := by
      simpa [fam, Fin.sum_univ_four, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      have ht := congr_arg Matrix.trace hsum
      simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero,
        htr1, htrB, htrC, htrBC, smul_eq_mul, mul_zero, add_zero] at ht
      exact (mul_eq_zero.mp ht).resolve_right h2
    have hBCB_tr : ((B * C) * B).trace = 0 := by
      rw [Matrix.trace_mul_comm (B * C) B, ← Matrix.mul_assoc, hBB,
        Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htrC, smul_zero]
    have hc1 : c 1 = 0 := by
      have hm := congr_arg (fun M : M2 K => (M * B).trace) hsum
      simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero,
        htrB, htrBB, Matrix.trace_mul_comm C B, htrBC, hBCB_tr,
        smul_eq_mul, mul_zero, add_zero, zero_add] at hm
      exact (mul_eq_zero.mp hm).resolve_right (mul_ne_zero h2 ha)
    have hBCC_tr : ((B * C) * C).trace = 0 := by
      rw [Matrix.mul_assoc, hCC, Matrix.mul_smul, Matrix.mul_one,
        Matrix.trace_smul, htrB, smul_zero]
    have hc2 : c 2 = 0 := by
      have hm := congr_arg (fun M : M2 K => (M * C).trace) hsum
      simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero,
        htrC, htrBC, htrCC, hBCC_tr,
        smul_eq_mul, mul_zero, add_zero, zero_add] at hm
      exact (mul_eq_zero.mp hm).resolve_right (mul_ne_zero h2 hb)
    have hc3 : c 3 = 0 := by
      have hm := congr_arg (fun M : M2 K => (M * (B * C)).trace) hsum
      simp only [Matrix.add_mul, Matrix.zero_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_zero,
        htrBC, htrBCBC,
        show (B * (B * C)).trace = 0 by
          rw [← Matrix.mul_assoc, hBB, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, htrC, smul_zero],
        show (C * (B * C)).trace = 0 by
          rw [Matrix.trace_mul_comm C (B * C), hBCC_tr],
        smul_eq_mul, mul_zero, add_zero, zero_add] at hm
      exact (mul_eq_zero.mp hm).resolve_right (mul_ne_zero (mul_ne_zero (by norm_num) ha) hb)
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span K (Set.range fam) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix])
  let E : M2 K := Matrix.of ![![1, 0], ![0, 0]]
  have hEmem : E ∈ Submodule.span K (Set.range fam) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hEmem
  obtain ⟨c, hc⟩ := hEmem
  let w := c 0; let x := c 1; let y := c 2; let z := c 3
  have hEeq : w • (1 : M2 K) + x • B + y • C + z • (B * C) = E := by
    simpa [fam, w, x, y, z, Fin.sum_univ_four, add_assoc] using hc
  have hne : ¬ (w = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) := by
    rintro ⟨hw, hx, hy, hz⟩
    rw [hw, hx, hy, hz] at hEeq
    have := congr_fun (congr_fun hEeq 0) 0
    simp [E] at this
  let E' : M2 K := w • (1 : M2 K) - x • B - y • C - z • (B * C)
  have hEE' : E * E' = (w * w - a * (x * x) - b * (y * y) + a * b * (z * z)) • 1 := by
    rw [← hEeq]
    have hBBC : B * (B * C) = a • C := by
      rw [← Matrix.mul_assoc, hBB, Matrix.smul_mul, Matrix.one_mul]
    have hBCB : (B * C) * B = -(a • C) := by
      rw [Matrix.mul_assoc, hCB, Matrix.mul_neg, hBBC]
    have hCBC : C * (B * C) = -(b • B) := by
      rw [← Matrix.mul_assoc, hCB, Matrix.neg_mul, Matrix.mul_assoc, hCC,
        Matrix.mul_smul, Matrix.mul_one]
    have hBCC : (B * C) * C = b • B := by
      rw [Matrix.mul_assoc, hCC, Matrix.mul_smul, Matrix.mul_one]
    simp only [E', Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hBB, hCC, hCB, hBCBC, hBBC, hBCB, hCBC,
      hBCC]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hdetE : E.det = 0 := by simp [E, Matrix.det_fin_two]
  have hnorm : w * w - a * (x * x) - b * (y * y) + a * b * (z * z) = 0 := by
    have hd := congr_arg Matrix.det hEE'
    rw [Matrix.det_mul, hdetE, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin] at hd
    exact eq_zero_of_pow_eq_zero hd.symm
  -- Clear denominators in P2
  obtain ⟨w1, dw, hdw, hw1⟩ := IsFractionRing.div_surjective (A := P2) w
  obtain ⟨x1, dx, hdx, hx1⟩ := IsFractionRing.div_surjective (A := P2) x
  obtain ⟨y1, dy, hdy, hy1⟩ := IsFractionRing.div_surjective (A := P2) y
  obtain ⟨z1, dz, hdz, hz1⟩ := IsFractionRing.div_surjective (A := P2) z
  have hd_ne : ∀ d : P2, d ∈ nonZeroDivisors P2 → algebraMap P2 K d ≠ 0 := fun d hd h0 =>
    mem_nonZeroDivisors_iff_ne_zero.mp hd ((IsFractionRing.to_map_eq_zero_iff (K := K)).mp h0)
  let D : P2 := dw * dx * dy * dz
  have hD_ne : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mem_nonZeroDivisors_iff_ne_zero.mp hdw) (mem_nonZeroDivisors_iff_ne_zero.mp hdx))
    (mem_nonZeroDivisors_iff_ne_zero.mp hdy)) (mem_nonZeroDivisors_iff_ne_zero.mp hdz)
  let W : P2 := w1 * dx * dy * dz
  let X_ : P2 := x1 * dw * dy * dz
  let Y : P2 := y1 * dw * dx * dz
  let Z : P2 := z1 * dw * dx * dy
  have hW : algebraMap P2 K W = algebraMap P2 K D * w := by
    rw [← hw1, mul_comm _ (algebraMap P2 K w1 / algebraMap P2 K dw),
      div_mul_eq_mul_div, eq_div_iff (hd_ne dw hdw)]
    simp only [W, D, map_mul]; ring
  have hX : algebraMap P2 K X_ = algebraMap P2 K D * x := by
    rw [← hx1, mul_comm _ (algebraMap P2 K x1 / algebraMap P2 K dx),
      div_mul_eq_mul_div, eq_div_iff (hd_ne dx hdx)]
    simp only [X_, D, map_mul]; ring
  have hY : algebraMap P2 K Y = algebraMap P2 K D * y := by
    rw [← hy1, mul_comm _ (algebraMap P2 K y1 / algebraMap P2 K dy),
      div_mul_eq_mul_div, eq_div_iff (hd_ne dy hdy)]
    simp only [Y, D, map_mul]; ring
  have hZ : algebraMap P2 K Z = algebraMap P2 K D * z := by
    rw [← hz1, mul_comm _ (algebraMap P2 K z1 / algebraMap P2 K dz),
      div_mul_eq_mul_div, eq_div_iff (hd_ne dz hdz)]
    simp only [Z, D, map_mul]; ring
  have hpoly_eq : W * W - Polynomial.C Polynomial.X * (X_ * X_) -
      Polynomial.X * (Y * Y) + Polynomial.C Polynomial.X * Polynomial.X * (Z * Z) = 0 := by
    apply IsFractionRing.injective P2 K
    simp only [map_add, map_sub, map_mul, map_zero, hW, hX, hY, hZ]
    have ha' : algebraMap P2 K (Polynomial.C Polynomial.X) = a := ha_eq.symm
    have hb' : algebraMap P2 K Polynomial.X = b := hb_eq.symm
    rw [ha', hb']
    calc algebraMap P2 K D * w * (algebraMap P2 K D * w) -
          a * (algebraMap P2 K D * x * (algebraMap P2 K D * x)) -
          b * (algebraMap P2 K D * y * (algebraMap P2 K D * y)) +
          a * b * (algebraMap P2 K D * z * (algebraMap P2 K D * z))
        = (algebraMap P2 K D * algebraMap P2 K D) *
            (w * w - a * (x * x) - b * (y * y) + a * b * (z * z)) := by ring
      _ = 0 := by rw [hnorm, mul_zero]
  obtain ⟨hW0, hX0, hY0, hZ0⟩ := no_quat_norm_zero W X_ Y Z hpoly_eq
  have hDK_ne : algebraMap P2 K D ≠ 0 := fun h0 =>
    hD_ne ((IsFractionRing.to_map_eq_zero_iff (K := K)).mp h0)
  exact hne ⟨
    (mul_eq_zero.mp (by rw [← hW, hW0, map_zero])).resolve_left hDK_ne,
    (mul_eq_zero.mp (by rw [← hX, hX0, map_zero])).resolve_left hDK_ne,
    (mul_eq_zero.mp (by rw [← hY, hY0, map_zero])).resolve_left hDK_ne,
    (mul_eq_zero.mp (by rw [← hZ, hZ0, map_zero])).resolve_left hDK_ne⟩

private noncomputable def finTwoToPoly2 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  MvPolynomial.aeval ![Polynomial.C Polynomial.X, Polynomial.X]

private noncomputable def poly2ToFinTwo : Polynomial (Polynomial ℂ) →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  { toRingHom := Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
      (MvPolynomial.X 1)
    commutes' := fun c => by
      show Polynomial.eval₂ _ _ (Polynomial.C (Polynomial.C c)) = MvPolynomial.C c
      simp }

private lemma finTwoToPoly2_injective : Function.Injective finTwoToPoly2 := by
  have hcomp : poly2ToFinTwo.comp finTwoToPoly2 = AlgHom.id ℂ _ := by
    ext j
    fin_cases j <;> simp [finTwoToPoly2, poly2ToFinTwo]
  exact Function.LeftInverse.injective fun p =>
    congr_arg (fun g : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ => g p) hcomp

end Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481999.main) := by
  open OMA.S_mo_481999 in
  intro h
  obtain ⟨n, F, _hInd, hUniq⟩ := h ℂ 2 3 sQ tQ dQ acyclicQ
  -- Variable type for family i: (Fin ambientDim ⊕ Unit) ⊕ Fin 2
  -- inl (inl j) = x_j, inl (inr ()) = u, inr 0 = a, inr 1 = b
  let σ : Fin n → Type := fun i => Fin (F i).ambientDim ⊕ Unit
  let varType : Fin n → Type := fun i => σ i ⊕ Fin 2
  let embedF : ∀ i : Fin n, MvPolynomial (Fin (F i).ambientDim) ℂ →ₐ[ℂ]
      MvPolynomial (varType i) ℂ :=
    fun i => MvPolynomial.rename fun j => Sum.inl (Sum.inl j)
  let polyU : ∀ i : Fin n, MvPolynomial (varType i) ℂ :=
    fun i => MvPolynomial.X (Sum.inl (Sum.inr ()))
  let polyA : ∀ i : Fin n, MvPolynomial (varType i) ℂ :=
    fun i => MvPolynomial.X (Sum.inr 0)
  let polyB : ∀ i : Fin n, MvPolynomial (varType i) ℂ :=
    fun i => MvPolynomial.X (Sum.inr 1)
  let pA0 : ∀ i : Fin n, M2 (MvPolynomial (varType i) ℂ) :=
    fun i => ((F i).arrows 0).map (embedF i)
  let pA1 : ∀ i : Fin n, M2 (MvPolynomial (varType i) ℂ) :=
    fun i => ((F i).arrows 1).map (embedF i)
  let pA2 : ∀ i : Fin n, M2 (MvPolynomial (varType i) ℂ) :=
    fun i => ((F i).arrows 2).map (embedF i)
  let pB : ∀ i : Fin n, M2 (MvPolynomial (varType i) ℂ) :=
    fun i => (polyU i • (pA0 i).adjugate) * pA1 i
  let pC : ∀ i : Fin n, M2 (MvPolynomial (varType i) ℂ) :=
    fun i => (polyU i • (pA0 i).adjugate) * pA2 i
  let eqSet : ∀ i : Fin n, Set (MvPolynomial (varType i) ℂ) := fun i =>
    { p | ∃ q ∈ (F i).equations, p = embedF i q } ∪
    { polyU i * (pA0 i).det - 1 } ∪
    { p | ∃ r c : Fin 2, p = (pB i * pB i - polyA i • 1) r c } ∪
    { p | ∃ r c : Fin 2, p = (pC i * pC i - polyB i • 1) r c } ∪
    { p | ∃ r c : Fin 2, p = (pB i * pC i + pC i * pB i) r c }
  let I : ∀ i : Fin n, Ideal (MvPolynomial (varType i) ℂ) := fun i => Ideal.span (eqSet i)
  have hmem_of_eval : ∀ (i : Fin n) (f : MvPolynomial (varType i) ℂ →ₐ[ℂ] ℂ),
      (∀ p ∈ I i, f p = 0) ↔
      (∀ q ∈ (F i).equations, f (embedF i q) = 0) ∧
      f (polyU i) * ((pA0 i).map f).det = 1 ∧
      ((pB i).map f) * ((pB i).map f) = f (polyA i) • 1 ∧
      ((pC i).map f) * ((pC i).map f) = f (polyB i) • 1 ∧
      ((pB i).map f) * ((pC i).map f) + ((pC i).map f) * ((pB i).map f) = 0 := by
    intro i f
    have hmap_det : f (pA0 i).det = ((pA0 i).map f).det := by
      exact f.toRingHom.map_det (pA0 i)
    have hmap_mul : ∀ M N : M2 (MvPolynomial (varType i) ℂ),
        (M * N).map f = M.map f * N.map f := fun M N => by
      ext r c; simp [Matrix.mul_apply, map_mul]
    have hmap_add : ∀ M N : M2 (MvPolynomial (varType i) ℂ),
        (M + N).map f = M.map f + N.map f := fun M N => by ext r c; simp
    have hmap_sub : ∀ M N : M2 (MvPolynomial (varType i) ℂ),
        (M - N).map f = M.map f - N.map f := fun M N => by ext r c; simp
    have hmap_smul : ∀ (a : MvPolynomial (varType i) ℂ) (M : M2 (MvPolynomial (varType i) ℂ)),
        (a • M).map f = f a • M.map f := fun a M => by ext r c; simp
    have hmap_one : (1 : M2 (MvPolynomial (varType i) ℂ)).map f = 1 := by
      ext r c; fin_cases r <;> fin_cases c <;> simp
    constructor
    · intro hf
      have heq0 : ∀ p ∈ eqSet i, f p = 0 := fun p hp => hf p (Ideal.subset_span hp)
      refine ⟨fun q hq => heq0 _ (Or.inl (Or.inl (Or.inl (Or.inl ⟨q, hq, rfl⟩)))), ?_, ?_, ?_, ?_⟩
      · have h0 := heq0 _ (Or.inl (Or.inl (Or.inl (Or.inr rfl))))
        rw [map_sub, map_mul, map_one, hmap_det] at h0
        exact sub_eq_zero.mp h0
      · ext r c
        have h0 := heq0 _ (Or.inl (Or.inl (Or.inr ⟨r, c, rfl⟩)))
        have hEq : (pB i * pB i - polyA i • 1).map f =
            (pB i).map f * (pB i).map f - f (polyA i) • 1 := by
          rw [hmap_sub, hmap_mul (pB i), hmap_smul, hmap_one]
        have hrc : ((pB i).map f * (pB i).map f - f (polyA i) • 1) r c = 0 := by
          rw [← congr_fun (congr_fun hEq r) c]; exact h0
        exact sub_eq_zero.mp hrc
      · ext r c
        have h0 := heq0 _ (Or.inl (Or.inr ⟨r, c, rfl⟩))
        have hEq : (pC i * pC i - polyB i • 1).map f =
            (pC i).map f * (pC i).map f - f (polyB i) • 1 := by
          rw [hmap_sub, hmap_mul (pC i), hmap_smul, hmap_one]
        have hrc : ((pC i).map f * (pC i).map f - f (polyB i) • 1) r c = 0 := by
          rw [← congr_fun (congr_fun hEq r) c]; exact h0
        exact sub_eq_zero.mp hrc
      · ext r c
        have h0 := heq0 _ (Or.inr ⟨r, c, rfl⟩)
        have hEq : (pB i * pC i + pC i * pB i).map f =
            (pB i).map f * (pC i).map f + (pC i).map f * (pB i).map f := by
          rw [hmap_add, hmap_mul (pB i) (pC i), hmap_mul (pC i) (pB i)]
        rw [← congr_fun (congr_fun hEq r) c]; exact h0
    · rintro ⟨hF, hu, hBB, hCC, hBC⟩ p hp
      have hsub : eqSet i ⊆ RingHom.ker f.toRingHom := by
        rintro p ((((⟨q, hq, rfl⟩ | rfl) | ⟨r, c, rfl⟩) | ⟨r, c, rfl⟩) | ⟨r, c, rfl⟩)
        · exact hF q hq
        · change f (polyU i * (pA0 i).det - 1) = 0
          rw [map_sub, map_mul, map_one, hmap_det, hu, sub_self]
        · change (pB i * pB i - polyA i • 1).map f r c = 0
          rw [hmap_sub, hmap_mul (pB i), hmap_smul, hmap_one, hBB, sub_self]; rfl
        · change (pC i * pC i - polyB i • 1).map f r c = 0
          rw [hmap_sub, hmap_mul (pC i), hmap_smul, hmap_one, hCC, sub_self]; rfl
        · change (pB i * pC i + pC i * pB i).map f r c = 0
          rw [hmap_add, hmap_mul (pB i) (pC i), hmap_mul (pC i) (pB i), hBC]; rfl
      exact Ideal.span_le.mpr hsub hp
  have hmap_adj : ∀ (i : Fin n) (f : MvPolynomial (varType i) ℂ →ₐ[ℂ] ℂ),
      ((pA0 i).adjugate).map f = ((pA0 i).map f).adjugate := fun i f =>
    f.toRingHom.map_adjugate (pA0 i)
  have hpB_map : ∀ (i : Fin n) (f : MvPolynomial (varType i) ℂ →ₐ[ℂ] ℂ),
      (pB i).map f = (f (polyU i) • ((pA0 i).map f).adjugate) * (pA1 i).map f := fun i f => by
    rw [← hmap_adj i f]; ext r c; simp [pB, Matrix.mul_apply, map_mul]; ring
  have hpC_map : ∀ (i : Fin n) (f : MvPolynomial (varType i) ℂ →ₐ[ℂ] ℂ),
      (pC i).map f = (f (polyU i) • ((pA0 i).map f).adjugate) * (pA2 i).map f := fun i f => by
    rw [← hmap_adj i f]; ext r c; simp [pC, Matrix.mul_apply, map_mul]; ring
  have hsurj : ∀ t : Fin 2 → ℂ, t 0 ≠ 0 → t 1 ≠ 0 →
      ∃ (i : Fin n) (f : MvPolynomial (varType i) ℂ →ₐ[ℂ] ℂ),
        (∀ p ∈ I i, f p = 0) ∧ (∀ j : Fin 2, f (MvPolynomial.X (Sum.inr j)) = t j) := by
    intro t ht0 _ht1
    obtain ⟨r, hr⟩ := exists_sqrt_complex (t 0)
    have hr_ne : r ≠ 0 := by intro h0; apply ht0; rw [← hr, h0, zero_mul]
    obtain ⟨⟨i, x⟩, hiso, _⟩ := hUniq (quatRep r (t 1)) (indecomposable_quatRep r (t 1) hr_ne)
    obtain ⟨u, hu, hBB, hCC, hBC⟩ :=
      isomorphic_quatRep_to_quatPair ((F i).rep x) (t 0) (t 1) r hr hiso
    let assign : varType i → ℂ := Sum.elim (Sum.elim x.val fun _ => u) t
    let f : MvPolynomial (varType i) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval assign
    have hcomp_embed : ∀ q : MvPolynomial (Fin (F i).ambientDim) ℂ,
        f (embedF i q) = MvPolynomial.eval x.val q := fun q => by
      rw [← MvPolynomial.aeval_eq_eval]
      have heq : f.comp (embedF i) = MvPolynomial.aeval x.val :=
        MvPolynomial.algHom_ext fun j => by
          change f (embedF i (MvPolynomial.X j)) = MvPolynomial.aeval x.val (MvPolynomial.X j)
          simp [f, embedF, assign]
      exact AlgHom.congr_fun heq q
    have hA_eq : ∀ a : Fin 3, (((F i).arrows a).map (embedF i)).map f = (F i).rep x a := fun a => by
      ext r' c'
      simp [Family.rep, hcomp_embed]
    refine ⟨i, f, ?_, fun j => by simp [f, assign]⟩
    rw [hmem_of_eval]
    have hfu : f (polyU i) = u := by simp [f, polyU, assign]
    have hfa : f (polyA i) = t 0 := by simp [f, polyA, assign]
    have hfb : f (polyB i) = t 1 := by simp [f, polyB, assign]
    refine ⟨fun q hq => by rw [hcomp_embed]; exact x.property q hq, ?_, ?_, ?_, ?_⟩
    · rw [hfu, show (pA0 i).map f = (F i).rep x 0 from hA_eq 0]; exact hu
    · rw [hpB_map, hfu, hfa, show (pA0 i).map f = (F i).rep x 0 from hA_eq 0,
        show (pA1 i).map f = (F i).rep x 1 from hA_eq 1]; exact hBB
    · rw [hpC_map, hfu, hfb, show (pA0 i).map f = (F i).rep x 0 from hA_eq 0,
        show (pA2 i).map f = (F i).rep x 2 from hA_eq 2]; exact hCC
    · rw [hpB_map, hpC_map, hfu, show (pA0 i).map f = (F i).rep x 0 from hA_eq 0,
        show (pA1 i).map f = (F i).rep x 1 from hA_eq 1,
        show (pA2 i).map f = (F i).rep x 2 from hA_eq 2]; exact hBC
  have hinj : ∀ (i : Fin n) (f₁ f₂ : MvPolynomial (varType i) ℂ →ₐ[ℂ] ℂ),
      (∀ p ∈ I i, f₁ p = 0) → (∀ p ∈ I i, f₂ p = 0) →
      f₁ (MvPolynomial.X (Sum.inr 0)) ≠ 0 → f₁ (MvPolynomial.X (Sum.inr 1)) ≠ 0 →
      (∀ j : Fin 2, f₁ (MvPolynomial.X (Sum.inr j)) = f₂ (MvPolynomial.X (Sum.inr j))) →
      f₁ = f₂ := by
    intro i f₁ f₂ hf₁ hf₂ ha hb hfeq
    rw [hmem_of_eval] at hf₁ hf₂
    obtain ⟨hF1, hu1, hBB1, hCC1, hBC1⟩ := hf₁
    obtain ⟨hF2, hu2, hBB2, hCC2, hBC2⟩ := hf₂
    have hcomp_f : ∀ (g : MvPolynomial (varType i) ℂ →ₐ[ℂ] ℂ)
        (q : MvPolynomial (Fin (F i).ambientDim) ℂ),
        g (embedF i q) = MvPolynomial.eval (fun j => g (MvPolynomial.X (Sum.inl (Sum.inl j)))) q :=
      fun g q => by
        rw [← MvPolynomial.aeval_eq_eval]
        have heq : g.comp (embedF i) =
            MvPolynomial.aeval (fun j => g (MvPolynomial.X (Sum.inl (Sum.inl j)))) :=
          MvPolynomial.algHom_ext fun j => by
            change g (embedF i (MvPolynomial.X j)) =
              MvPolynomial.aeval (fun j => g (MvPolynomial.X (Sum.inl (Sum.inl j)))) (MvPolynomial.X j)
            simp [embedF]
        exact AlgHom.congr_fun heq q
    let x1 : (F i).Point := ⟨fun j => f₁ (MvPolynomial.X (Sum.inl (Sum.inl j))), fun q hq => by
      rw [← hcomp_f f₁ q]; exact hF1 q hq⟩
    let x2 : (F i).Point := ⟨fun j => f₂ (MvPolynomial.X (Sum.inl (Sum.inl j))), fun q hq => by
      rw [← hcomp_f f₂ q]; exact hF2 q hq⟩
    have hrep1 : ∀ a : Fin 3, (((F i).arrows a).map (embedF i)).map f₁ = (F i).rep x1 a := fun a => by
      ext r' c'; simp [Family.rep, hcomp_f, x1]
    have hrep2 : ∀ a : Fin 3, (((F i).arrows a).map (embedF i)).map f₂ = (F i).rep x2 a := fun a => by
      ext r' c'; simp [Family.rep, hcomp_f, x2]
    let a := f₁ (polyA i)
    let b := f₁ (polyB i)
    obtain ⟨r, hr⟩ := exists_sqrt_complex a
    have hr_ne : r ≠ 0 := by intro h0; apply ha; change a = 0; rw [← hr, h0, zero_mul]
    have hA0_1 : (pA0 i).map f₁ = (F i).rep x1 0 := hrep1 0
    have hA1_1 : (pA1 i).map f₁ = (F i).rep x1 1 := hrep1 1
    have hA2_1 : (pA2 i).map f₁ = (F i).rep x1 2 := hrep1 2
    have hA0_2 : (pA0 i).map f₂ = (F i).rep x2 0 := hrep2 0
    have hA1_2 : (pA1 i).map f₂ = (F i).rep x2 1 := hrep2 1
    have hA2_2 : (pA2 i).map f₂ = (F i).rep x2 2 := hrep2 2
    have hiso1 : Isomorphic ((F i).rep x1) (quatRep r b) :=
      quatPair_to_isomorphic_quatRep ((F i).rep x1) (f₁ (polyU i)) a b r ha hb hr
        (by rw [hA0_1] at hu1; exact hu1)
        (by rw [hpB_map, hA0_1, hA1_1] at hBB1; exact hBB1)
        (by rw [hpC_map, hA0_1, hA2_1] at hCC1; exact hCC1)
        (by rw [hpB_map, hpC_map, hA0_1, hA1_1, hA2_1] at hBC1; exact hBC1)
    have hiso2 : Isomorphic ((F i).rep x2) (quatRep r b) :=
      quatPair_to_isomorphic_quatRep ((F i).rep x2) (f₂ (polyU i)) a b r ha hb hr
        (by rw [hA0_2] at hu2; exact hu2)
        (by rw [hpB_map, hA0_2, hA1_2, ← hfeq 0] at hBB2; exact hBB2)
        (by rw [hpC_map, hA0_2, hA2_2, ← hfeq 1] at hCC2; exact hCC2)
        (by rw [hpB_map, hpC_map, hA0_2, hA1_2, hA2_2] at hBC2; exact hBC2)
    obtain ⟨_, _, huniq⟩ := hUniq (quatRep r b) (indecomposable_quatRep r b hr_ne)
    have hz_eq : (⟨i, x1⟩ : (j : Fin n) × (F j).Point) = ⟨i, x2⟩ :=
      (huniq ⟨i, x1⟩ hiso1).trans (huniq ⟨i, x2⟩ hiso2).symm
    have hx_eq : x1 = x2 := eq_of_heq (Sigma.mk.inj hz_eq).2
    have hA0_eq : ((pA0 i).map f₁).det = ((pA0 i).map f₂).det := by
      rw [hA0_1, hA0_2, hx_eq]
    have hu_eq : f₁ (polyU i) = f₂ (polyU i) := by
      rw [hA0_eq] at hu1
      calc f₁ (polyU i) = f₁ (polyU i) * (((pA0 i).map f₂).det * f₂ (polyU i)) := by
            rw [mul_comm _ (f₂ (polyU i)), hu2, mul_one]
        _ = (f₁ (polyU i) * ((pA0 i).map f₂).det) * f₂ (polyU i) := by ring
        _ = f₂ (polyU i) := by rw [hu1, one_mul]
    apply MvPolynomial.algHom_ext
    intro v
    rcases v with (j | ⟨⟩) | j
    · exact congr_fun (congr_arg Subtype.val hx_eq) j
    · exact hu_eq
    · exact hfeq j
  -- Apply Step 3 to extract a rational section over FractionRing (MvPolynomial (Fin 2) ℂ)
  obtain ⟨i, ψ, hψI, hψab⟩ := rational_section_of_cover n σ I hsurj hinj
  -- Map into FractionRing (Polynomial (Polynomial ℂ)) and invoke Step 4
  let jP2 : FractionRing (MvPolynomial (Fin 2) ℂ) →+* FractionRing (Polynomial (Polynomial ℂ)) :=
    IsFractionRing.map (j := finTwoToPoly2.toRingHom) finTwoToPoly2_injective
  let χ : MvPolynomial (varType i) ℂ →+* FractionRing (Polynomial (Polynomial ℂ)) :=
    jP2.comp ψ.toRingHom
  have hχ_mul : ∀ M N : M2 (MvPolynomial (varType i) ℂ),
      (M * N).map χ = M.map χ * N.map χ := fun M N => by
    ext r c; simp [Matrix.mul_apply, map_mul]
  have hχ_add : ∀ M N : M2 (MvPolynomial (varType i) ℂ),
      (M + N).map χ = M.map χ + N.map χ := fun M N => by ext r c; simp
  have hχ_sub : ∀ M N : M2 (MvPolynomial (varType i) ℂ),
      (M - N).map χ = M.map χ - N.map χ := fun M N => by ext r c; simp
  have hχ_smul : ∀ (a : MvPolynomial (varType i) ℂ) (M : M2 (MvPolynomial (varType i) ℂ)),
      (a • M).map χ = χ a • M.map χ := fun a M => by ext r c; simp
  have hχ_one : (1 : M2 (MvPolynomial (varType i) ℂ)).map χ = 1 := by
    ext r c; fin_cases r <;> fin_cases c <;> simp
  have hBB : (pB i).map χ * (pB i).map χ = χ (polyA i) • 1 := by
    ext r c
    have h0 : χ ((pB i * pB i - polyA i • 1) r c) = 0 := by
      change jP2 (ψ ((pB i * pB i - polyA i • 1) r c)) = 0
      rw [hψI _ (Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨r, c, rfl⟩)))), map_zero]
    have hEq : (pB i * pB i - polyA i • 1).map χ =
        (pB i).map χ * (pB i).map χ - χ (polyA i) • 1 := by
      rw [hχ_sub, hχ_mul (pB i), hχ_smul, hχ_one]
    have hrc : ((pB i).map χ * (pB i).map χ - χ (polyA i) • 1) r c = 0 := by
      rw [← congr_fun (congr_fun hEq r) c]; exact h0
    exact sub_eq_zero.mp hrc
  have hCC : (pC i).map χ * (pC i).map χ = χ (polyB i) • 1 := by
    ext r c
    have h0 : χ ((pC i * pC i - polyB i • 1) r c) = 0 := by
      change jP2 (ψ ((pC i * pC i - polyB i • 1) r c)) = 0
      rw [hψI _ (Ideal.subset_span (Or.inl (Or.inr ⟨r, c, rfl⟩))), map_zero]
    have hEq : (pC i * pC i - polyB i • 1).map χ =
        (pC i).map χ * (pC i).map χ - χ (polyB i) • 1 := by
      rw [hχ_sub, hχ_mul (pC i), hχ_smul, hχ_one]
    have hrc : ((pC i).map χ * (pC i).map χ - χ (polyB i) • 1) r c = 0 := by
      rw [← congr_fun (congr_fun hEq r) c]; exact h0
    exact sub_eq_zero.mp hrc
  have hBC : (pB i).map χ * (pC i).map χ + (pC i).map χ * (pB i).map χ = 0 := by
    ext r c
    have h0 : χ ((pB i * pC i + pC i * pB i) r c) = 0 := by
      change jP2 (ψ ((pB i * pC i + pC i * pB i) r c)) = 0
      rw [hψI _ (Ideal.subset_span (Or.inr ⟨r, c, rfl⟩)), map_zero]
    have hEq : (pB i * pC i + pC i * pB i).map χ =
        (pB i).map χ * (pC i).map χ + (pC i).map χ * (pB i).map χ := by
      rw [hχ_add, hχ_mul (pB i) (pC i), hχ_mul (pC i) (pB i)]
    rw [← congr_fun (congr_fun hEq r) c]; exact h0
  have ha_eq : χ (polyA i) =
      algebraMap (Polynomial (Polynomial ℂ)) (FractionRing (Polynomial (Polynomial ℂ)))
        (Polynomial.C Polynomial.X) := by
    change jP2 (ψ (MvPolynomial.X (Sum.inr 0))) = _
    rw [hψab 0]
    exact (IsLocalization.map_eq _ (MvPolynomial.X 0)).trans (by simp [finTwoToPoly2])
  have hb_eq : χ (polyB i) =
      algebraMap (Polynomial (Polynomial ℂ)) (FractionRing (Polynomial (Polynomial ℂ)))
        Polynomial.X := by
    change jP2 (ψ (MvPolynomial.X (Sum.inr 1))) = _
    rw [hψab 1]
    exact (IsLocalization.map_eq _ (MvPolynomial.X 1)).trans (by simp [finTwoToPoly2])
  exact no_generic_quatPair (χ (polyA i)) (χ (polyB i)) ha_eq hb_eq
    ((pB i).map χ) ((pC i).map χ) hBB hCC hBC
