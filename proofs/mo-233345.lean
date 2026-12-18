import OMAStatements.S_mo_233345

namespace OMA.P_mo_233345

open OMA.S_mo_233345

/-!
# Proof of MathOverflow 233345

We prove both parts of `OMA.S_mo_233345.main`:
1. Every outer super tensor product `outerTensor L` of irreducible highest-weight
   `gl(m_i | n_i)`-supermodules is irreducible and belongs to BGG category O with
   highest weight `dsWeight lam`.
2. Every irreducible object `M` in BGG category O for `⨁_i gl(m_i | n_i)` (with `k > 0`)
   is isomorphic as a supermodule to `outerTensor L` for irreducible highest-weight
   `gl(m_i | n_i)`-supermodules `L i` in BGG category O.
-/

/-! ## Section 1: Elementary Algebra of gl(m|n) and DirectSumGL m n -/

private lemma glPart_add {m n : ℕ} (p : ZMod 2) (A B : gl m n) :
    glPart p (A + B) = glPart p A + glPart p B := by
  ext i j; simp only [glPart, Matrix.of_apply, Matrix.add_apply]; split_ifs <;> simp

private lemma glPart_smul {m n : ℕ} (p : ZMod 2) (c : ℂ) (A : gl m n) :
    glPart p (c • A) = c • glPart p A := by
  ext i j; simp only [glPart, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

private lemma glPart_zero_mat {m n : ℕ} (p : ZMod 2) :
    glPart p (0 : gl m n) = 0 := by
  ext i j; simp [glPart]

private lemma glPart_zero_add_one {m n : ℕ} (A : gl m n) :
    glPart 0 A + glPart 1 A = A := by
  ext i j
  simp only [glPart, Matrix.of_apply, Matrix.add_apply]
  have h : idxParity i + idxParity j = 0 ∨ idxParity i + idxParity j = 1 := by
    cases i <;> cases j <;> (simp [idxParity]; try decide)
  rcases h with h0 | h1
  · rw [if_pos h0, if_neg (by rw [h0]; decide), add_zero]
  · rw [if_neg (by rw [h1]; decide), if_pos h1, zero_add]

private lemma glPart_idem {m n : ℕ} (p : ZMod 2) (A : gl m n) :
    glPart p (glPart p A) = glPart p A := by
  ext i j; simp only [glPart, Matrix.of_apply]; split_ifs <;> simp

private lemma glPart_other {m n : ℕ} {p q : ZMod 2} (hpq : p ≠ q) (A : gl m n) :
    glPart p (glPart q A) = 0 := by
  ext i j; simp only [glPart, Matrix.of_apply, Matrix.zero_apply]
  split_ifs with h1 h2
  · exact absurd (h1.symm.trans h2) hpq
  · rfl
  · rfl

private lemma glPart_zero_of_cartan {m n : ℕ} {H : gl m n} (hH : H ∈ glCartan m n) :
    glPart 0 H = H := by
  ext i j
  simp only [glPart, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    have h0 : idxParity i + idxParity i = 0 := by cases i <;> (simp [idxParity]; try decide)
    rw [if_pos h0]
  · rw [hH i j hij]; split_ifs <;> rfl

private lemma glPart_one_of_cartan {m n : ℕ} {H : gl m n} (hH : H ∈ glCartan m n) :
    glPart 1 H = 0 := by
  rw [← glPart_zero_of_cartan hH]
  exact glPart_other (by decide) H

private lemma glPart_mem_upper {m n : ℕ} {A : gl m n} (hA : A ∈ glUpper m n) (p : ZMod 2) :
    glPart p A ∈ glUpper m n := by
  intro i j hij
  simp only [glPart, Matrix.of_apply]
  rw [hA i j hij]; split_ifs <;> rfl

private lemma glPart_mem_lower {m n : ℕ} {A : gl m n} (hA : A ∈ glLower m n) (p : ZMod 2) :
    glPart p A ∈ glLower m n := by
  intro i j hij
  simp only [glPart, Matrix.of_apply]
  rw [hA i j hij]; split_ifs <;> rfl

private lemma idxPos_injective {m n : ℕ} : Function.Injective (@idxPos m n) := by
  intro a b h
  cases a with
  | inl i =>
    cases b with
    | inl j => simp only [idxPos] at h; exact congrArg Sum.inl (Fin.ext h)
    | inr j => simp only [idxPos] at h; omega
  | inr i =>
    cases b with
    | inl j => simp only [idxPos] at h; omega
    | inr j => simp only [idxPos] at h; exact congrArg Sum.inr (Fin.ext (by omega))

/-- Elementary matrix unit E_{a, b} in gl(m|n). -/
private def glSingle {m n : ℕ} (a b : Fin m ⊕ Fin n) : gl m n :=
  Matrix.single a b (1 : ℂ)

private lemma glSingle_part_self {m n : ℕ} (a b : Fin m ⊕ Fin n) :
    glPart (idxParity a + idxParity b) (glSingle a b) = glSingle a b := by
  ext i j
  simp only [glPart, Matrix.of_apply, glSingle, Matrix.single_apply]
  by_cases h : a = i ∧ b = j
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp [h]

private lemma glSingle_part_other {m n : ℕ} (a b : Fin m ⊕ Fin n) {p : ZMod 2}
    (hp : idxParity a + idxParity b ≠ p) :
    glPart p (glSingle a b) = 0 := by
  ext i j
  simp only [glPart, Matrix.of_apply, glSingle, Matrix.single_apply, Matrix.zero_apply]
  by_cases h : a = i ∧ b = j
  · rcases h with ⟨rfl, rfl⟩; simp [hp]
  · simp [h]

private lemma glSingle_mem_upper {m n : ℕ} {a b : Fin m ⊕ Fin n} (hab : idxPos a < idxPos b) :
    glSingle a b ∈ glUpper m n := by
  intro i j hij
  simp only [glSingle, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; omega
  · rfl

private lemma glSingle_mem_lower {m n : ℕ} {a b : Fin m ⊕ Fin n} (hab : idxPos b < idxPos a) :
    glSingle a b ∈ glLower m n := by
  intro i j hij
  simp only [glSingle, Matrix.single_apply]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; omega
  · rfl

private lemma gl_eq_sum_single {m n : ℕ} (A : gl m n) :
    A = ∑ a : Fin m ⊕ Fin n, ∑ b : Fin m ⊕ Fin n, A a b • glSingle a b := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, glSingle, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hbj; simp [hbj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ hai
    apply Finset.sum_eq_zero; intro b _; simp [hai]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma gl_decomp {m n : ℕ} (A : gl m n) :
    ∃ (Al Ac Au : gl m n), Al ∈ glLower m n ∧ Ac ∈ glCartan m n ∧ Au ∈ glUpper m n ∧
      A = Al + Ac + Au := by
  refine ⟨Matrix.of (fun i j => if idxPos j < idxPos i then A i j else 0),
          Matrix.of (fun i j => if i = j then A i j else 0),
          Matrix.of (fun i j => if idxPos i < idxPos j then A i j else 0), ?_, ?_, ?_, ?_⟩
  · intro i j hij; simp [not_lt.mpr hij]
  · intro i j hij; simp [hij]
  · intro i j hij; simp [not_lt.mpr hij]
  · ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    rcases lt_trichotomy (idxPos i) (idxPos j) with hlt | heq | hgt
    · have hne : i ≠ j := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      simp [not_lt.mpr (le_of_lt hlt), hne, hlt]
    · have hij : i = j := idxPos_injective heq
      subst hij; simp
    · have hne : i ≠ j := fun h => by rw [h] at hgt; exact lt_irrefl _ hgt
      simp [hgt, hne, not_lt.mpr (le_of_lt hgt)]

private lemma glBracket_cartan_single {m n : ℕ} {H : gl m n} (hH : H ∈ glCartan m n)
    (a b : Fin m ⊕ Fin n) :
    glBracket H (glSingle a b) = (H a a - H b b) • glSingle a b := by
  have hH0 : glPart 0 H = H := glPart_zero_of_cartan hH
  have hH1 : glPart 1 H = 0 := glPart_one_of_cartan hH
  have hcomm : glBracket H (glSingle a b) = H * glSingle a b - glSingle a b * H := by
    simp only [glBracket, hH0, hH1, zero_mul, mul_zero, sub_self, add_zero]
    have hsplit := glPart_zero_add_one (glSingle a b)
    calc H * glPart 0 (glSingle a b) - glPart 0 (glSingle a b) * H +
          (H * glPart 1 (glSingle a b) - glPart 1 (glSingle a b) * H)
        = H * (glPart 0 (glSingle a b) + glPart 1 (glSingle a b)) -
          (glPart 0 (glSingle a b) + glPart 1 (glSingle a b)) * H := by noncomm_ring
      _ = H * glSingle a b - glSingle a b * H := by rw [hsplit]
  rw [hcomm]
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, glSingle,
    Matrix.single_apply, smul_eq_mul]
  have hl : ∑ k : Fin m ⊕ Fin n, H i k * (if a = k ∧ b = j then (1 : ℂ) else 0) =
      if a = i ∧ b = j then H a a else 0 := by
    rw [Finset.sum_eq_single a]
    · by_cases hbj : b = j
      · subst hbj
        by_cases hai : a = i
        · subst hai; simp
        · simp [hai, hH i a (Ne.symm hai)]
      · simp [hbj]
    · intro k _ hka; simp [Ne.symm hka]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hr : ∑ k : Fin m ⊕ Fin n, (if a = i ∧ b = k then (1 : ℂ) else 0) * H k j =
      if a = i ∧ b = j then H b b else 0 := by
    rw [Finset.sum_eq_single b]
    · by_cases hai : a = i
      · subst hai
        by_cases hbj : b = j
        · subst hbj; simp
        · simp [hbj, hH b j hbj]
      · simp [hai]
    · intro k _ hkb; simp [Ne.symm hkb]
    · intro hb; exact absurd (Finset.mem_univ b) hb
  rw [hl, hr]
  split_ifs <;> ring

/-- Height diagonal element in glCartan m n: eigenvalues on upper triangular units are >= 1. -/
private def glRho (m n : ℕ) : gl m n :=
  Matrix.diagonal fun a => -(idxPos a : ℂ)

private lemma glRho_mem_cartan (m n : ℕ) : glRho m n ∈ glCartan m n := by
  intro i j hij
  exact Matrix.diagonal_apply_ne _ hij

/-! ### Direct sum embeddings and triangular decomposition -/

private lemma dsPart_add {k : ℕ} {m n : Fin k → ℕ} (p : ZMod 2) (X Y : DirectSumGL m n) :
    dsPart p (X + Y) = dsPart p X + dsPart p Y := by
  funext i; exact glPart_add p (X i) (Y i)

private lemma dsPart_zero_add_one {k : ℕ} {m n : Fin k → ℕ} (X : DirectSumGL m n) :
    dsPart 0 X + dsPart 1 X = X := by
  funext i; exact glPart_zero_add_one (X i)

private lemma dsPart_zero_of_cartan {k : ℕ} {m n : Fin k → ℕ} {H : DirectSumGL m n}
    (hH : H ∈ dsCartan m n) : dsPart 0 H = H := by
  funext i; exact glPart_zero_of_cartan (hH i)

private lemma dsPart_one_of_cartan {k : ℕ} {m n : Fin k → ℕ} {H : DirectSumGL m n}
    (hH : H ∈ dsCartan m n) : dsPart 1 H = 0 := by
  funext i; exact glPart_one_of_cartan (hH i)

private def dsLower {k : ℕ} (m n : Fin k → ℕ) : Submodule ℂ (DirectSumGL m n) where
  carrier := { X | ∀ i, X i ∈ glLower (m i) (n i) }
  add_mem' ha hb i := (glLower (m i) (n i)).add_mem (ha i) (hb i)
  zero_mem' i := (glLower (m i) (n i)).zero_mem
  smul_mem' c _ ha i := (glLower (m i) (n i)).smul_mem c (ha i)

/-- Embedding of the i-th summand gl(m i | n i) into DirectSumGL m n. -/
private def dsEmbed {k : ℕ} {m n : Fin k → ℕ} (i : Fin k) :
    gl (m i) (n i) →ₗ[ℂ] DirectSumGL m n where
  toFun A j := if h : j = i then h ▸ A else 0
  map_add' A B := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  map_smul' c A := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · simp [hj]

private lemma dsEmbed_apply_same {k : ℕ} {m n : Fin k → ℕ} (i : Fin k) (A : gl (m i) (n i)) :
    dsEmbed i A i = A := by simp [dsEmbed]

private lemma dsEmbed_apply_ne {k : ℕ} {m n : Fin k → ℕ} {i j : Fin k} (hji : j ≠ i)
    (A : gl (m i) (n i)) : dsEmbed i A j = 0 := by simp [dsEmbed, hji]

private lemma ds_eq_sum_embed {k : ℕ} {m n : Fin k → ℕ} (X : DirectSumGL m n) :
    X = ∑ i : Fin k, dsEmbed i (X i) := by
  funext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · exact (dsEmbed_apply_same j (X j)).symm
  · intro i _ hij; exact dsEmbed_apply_ne (Ne.symm hij) (X i)
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma dsEmbed_part {k : ℕ} {m n : Fin k → ℕ} (i : Fin k) (p : ZMod 2)
    (A : gl (m i) (n i)) :
    dsPart p (dsEmbed i A) = dsEmbed i (glPart p A) := by
  funext j; by_cases hj : j = i
  · subst hj; simp [dsPart, dsEmbed]
  · simp [dsPart, dsEmbed, hj, glPart_zero_mat]

private lemma dsEmbed_bracket {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    (A B : gl (m i) (n i)) :
    dsBracket (dsEmbed i A) (dsEmbed i B) = dsEmbed i (glBracket A B) := by
  funext j; by_cases hj : j = i
  · subst hj; simp [dsBracket, dsEmbed]
  · simp [dsBracket, dsEmbed, hj, glBracket, glPart_zero_mat]

private lemma dsEmbed_mem_cartan {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    {A : gl (m i) (n i)} (hA : A ∈ glCartan (m i) (n i)) :
    dsEmbed i A ∈ dsCartan m n := by
  intro j; by_cases hj : j = i
  · subst hj; simpa [dsEmbed] using hA
  · simp [dsEmbed, hj]

private lemma dsEmbed_mem_upper {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    {A : gl (m i) (n i)} (hA : A ∈ glUpper (m i) (n i)) :
    dsEmbed i A ∈ dsUpper m n := by
  intro j; by_cases hj : j = i
  · subst hj; simpa [dsEmbed] using hA
  · simp [dsEmbed, hj]

/-- Elementary matrix unit in the i-th summand of DirectSumGL m n. -/
private def dsSingle {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    (a b : Fin (m i) ⊕ Fin (n i)) : DirectSumGL m n :=
  dsEmbed i (glSingle a b)

private lemma dsSingle_part_self {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    (a b : Fin (m i) ⊕ Fin (n i)) :
    dsPart (idxParity a + idxParity b) (dsSingle i a b) = dsSingle i a b := by
  rw [dsSingle, dsEmbed_part, glSingle_part_self]

private lemma dsSingle_part_other {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    (a b : Fin (m i) ⊕ Fin (n i)) {p : ZMod 2} (hp : idxParity a + idxParity b ≠ p) :
    dsPart p (dsSingle i a b) = 0 := by
  rw [dsSingle, dsEmbed_part, glSingle_part_other a b hp, map_zero]

private lemma dsSingle_mem_upper {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    {a b : Fin (m i) ⊕ Fin (n i)} (hab : idxPos a < idxPos b) :
    dsSingle i a b ∈ dsUpper m n :=
  dsEmbed_mem_upper i (glSingle_mem_upper hab)

private lemma dsSingle_mem_lower {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    {a b : Fin (m i) ⊕ Fin (n i)} (hab : idxPos b < idxPos a) :
    dsSingle i a b ∈ dsLower m n := by
  intro j; by_cases hj : j = i
  · subst hj; simpa [dsSingle, dsEmbed] using glSingle_mem_lower hab
  · simp [dsSingle, dsEmbed, hj]

private lemma ds_decomp {k : ℕ} {m n : Fin k → ℕ} (X : DirectSumGL m n) :
    ∃ (Xl Xc Xu : DirectSumGL m n), Xl ∈ dsLower m n ∧ Xc ∈ dsCartan m n ∧ Xu ∈ dsUpper m n ∧
      X = Xl + Xc + Xu := by
  choose Al Ac Au hAl hAc hAu hEq using fun i : Fin k => gl_decomp (X i)
  refine ⟨Al, Ac, Au, hAl, hAc, hAu, ?_⟩
  funext i; exact hEq i

/-- Root functional alpha_{i, a, b} in h* corresponding to dsSingle i a b. -/
private def dsRoot {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    (a b : Fin (m i) ⊕ Fin (n i)) : dsCartan m n →ₗ[ℂ] ℂ where
  toFun H := H.1 i a a - H.1 i b b
  map_add' H₁ H₂ := by
    change (H₁.1 i a a + H₂.1 i a a) - (H₁.1 i b b + H₂.1 i b b) = _
    ring
  map_smul' c H := by
    change (c * H.1 i a a) - (c * H.1 i b b) = c * (H.1 i a a - H.1 i b b)
    ring

private lemma dsBracket_cartan_single {k : ℕ} {m n : Fin k → ℕ}
    (H : dsCartan m n) (i : Fin k) (a b : Fin (m i) ⊕ Fin (n i)) :
    dsBracket H.1 (dsSingle i a b) = dsRoot i a b H • dsSingle i a b := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [dsBracket, dsSingle, dsEmbed_apply_same, Pi.smul_apply, dsRoot, LinearMap.coe_mk,
      AddHom.coe_mk]
    exact glBracket_cartan_single (H.2 j) a b
  · simp [dsBracket, dsSingle, dsEmbed_apply_ne hj, glBracket, glPart_zero_mat]

/-- Height element H_rho in dsCartan m n. -/
private def dsRho {k : ℕ} (m n : Fin k → ℕ) : dsCartan m n :=
  ⟨fun i => glRho (m i) (n i), fun i => glRho_mem_cartan (m i) (n i)⟩

private lemma dsRoot_rho_re {k : ℕ} {m n : Fin k → ℕ} (i : Fin k)
    (a b : Fin (m i) ⊕ Fin (n i)) :
    (dsRoot i a b (dsRho m n)).re = (idxPos b : ℝ) - (idxPos a : ℝ) := by
  simp [dsRoot, dsRho, glRho]; ring

private lemma dsUpper_eq_sum_single {k : ℕ} {m n : Fin k → ℕ} {X : DirectSumGL m n}
    (hX : X ∈ dsUpper m n) :
    X = ∑ i : Fin k, ∑ a : Fin (m i) ⊕ Fin (n i), ∑ b : Fin (m i) ⊕ Fin (n i),
      if idxPos a < idxPos b then X i a b • dsSingle i a b else 0 := by
  conv_lhs => rw [ds_eq_sum_embed X]
  apply Finset.sum_congr rfl; intro i _
  conv_lhs => rw [gl_eq_sum_single (X i)]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hab : idxPos a < idxPos b
  · simp [hab, dsSingle]
  · have hle : idxPos b ≤ idxPos a := not_lt.mp hab
    simp [hab, hX i a b hle]

private lemma dsLower_eq_sum_single {k : ℕ} {m n : Fin k → ℕ} {X : DirectSumGL m n}
    (hX : X ∈ dsLower m n) :
    X = ∑ i : Fin k, ∑ a : Fin (m i) ⊕ Fin (n i), ∑ b : Fin (m i) ⊕ Fin (n i),
      if idxPos b < idxPos a then X i a b • dsSingle i a b else 0 := by
  conv_lhs => rw [ds_eq_sum_embed X]
  apply Finset.sum_congr rfl; intro i _
  conv_lhs => rw [gl_eq_sum_single (X i)]
  simp only [map_sum, map_smul]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  by_cases hab : idxPos b < idxPos a
  · simp [hab, dsSingle]
  · have hle : idxPos a ≤ idxPos b := not_lt.mp hab
    simp [hab, hX i a b hle]

/-! ## Section 2: General Supermodule & Weight-Space Machinery -/

private lemma gradeInv_invol {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M : SuperMod part bracket) (v : M.carrier) :
    M.gradeInv (M.gradeInv v) = v :=
  LinearMap.ext_iff.mp M.gradeInv_comp v

private lemma act_single_gradeInv {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (i : Fin k) (a b : Fin (m i) ⊕ Fin (n i)) (v : M.carrier) :
    M.act (dsSingle i a b) (M.gradeInv v) =
      (if idxParity a + idxParity b = 0 then (1 : ℂ) else -1) •
      M.gradeInv (M.act (dsSingle i a b) v) := by
  have hpar : idxParity a + idxParity b = 0 ∨ idxParity a + idxParity b = 1 := by
    cases a <;> cases b <;> (simp [idxParity]; try decide)
  rcases hpar with h0 | h1
  · rw [if_pos h0, one_smul]
    have hs : dsPart 0 (dsSingle i a b) = dsSingle i a b := by
      rw [← h0]; exact dsSingle_part_self i a b
    have hcomm := LinearMap.ext_iff.mp (M.act_even_comm (dsSingle i a b)) v
    simpa [hs] using hcomm
  · rw [if_neg (by rw [h1]; decide), neg_one_smul]
    have hs : dsPart 1 (dsSingle i a b) = dsSingle i a b := by
      rw [← h1]; exact dsSingle_part_self i a b
    have hanti := LinearMap.ext_iff.mp (M.act_odd_anticomm (dsSingle i a b)) v
    simpa [hs] using hanti

private lemma gradeInv_act_single {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (i : Fin k) (a b : Fin (m i) ⊕ Fin (n i)) (v : M.carrier) :
    M.gradeInv (M.act (dsSingle i a b) v) =
      (if idxParity a + idxParity b = 0 then (1 : ℂ) else -1) •
      M.act (dsSingle i a b) (M.gradeInv v) := by
  rw [act_single_gradeInv, smul_smul]
  split_ifs <;> simp

private lemma act_bracket_single {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (i j : Fin k)
    (a b : Fin (m i) ⊕ Fin (n i)) (c d : Fin (m j) ⊕ Fin (n j)) (v : M.carrier) :
    M.act (dsSingle i a b) (M.act (dsSingle j c d) v) =
      M.act (dsBracket (dsSingle i a b) (dsSingle j c d)) v +
      (if idxParity a + idxParity b = 1 ∧ idxParity c + idxParity d = 1 then (-1 : ℂ) else 1) •
      M.act (dsSingle j c d) (M.act (dsSingle i a b) v) := by
  have h1 : idxParity a + idxParity b = 0 ∨ idxParity a + idxParity b = 1 := by
    cases a <;> cases b <;> (simp [idxParity]; try decide)
  have h2 : idxParity c + idxParity d = 0 ∨ idxParity c + idxParity d = 1 := by
    cases c <;> cases d <;> (simp [idxParity]; try decide)
  have hbr := LinearMap.ext_iff.mp (M.act_bracket (dsSingle i a b) (dsSingle j c d)) v
  rcases h1 with ha0 | ha1 <;> rcases h2 with hc0 | hc1
  · have hA0 : dsPart 0 (dsSingle i a b) = dsSingle i a b := by rw [← ha0]; exact dsSingle_part_self i a b
    have hA1 : dsPart 1 (dsSingle i a b) = 0 := dsSingle_part_other i a b (by rw [ha0]; decide)
    have hB0 : dsPart 0 (dsSingle j c d) = dsSingle j c d := by rw [← hc0]; exact dsSingle_part_self j c d
    have hB1 : dsPart 1 (dsSingle j c d) = 0 := dsSingle_part_other j c d (by rw [hc0]; decide)
    simp only [hA0, hA1, hB0, hB1, map_zero, LinearMap.comp_zero, LinearMap.zero_comp,
      sub_self, add_zero, LinearMap.sub_apply, LinearMap.comp_apply] at hbr
    rw [if_neg (fun h => by rw [ha0] at h; exact absurd h.1 (by decide)), one_smul, hbr]; abel
  · have hA0 : dsPart 0 (dsSingle i a b) = dsSingle i a b := by rw [← ha0]; exact dsSingle_part_self i a b
    have hA1 : dsPart 1 (dsSingle i a b) = 0 := dsSingle_part_other i a b (by rw [ha0]; decide)
    have hB0 : dsPart 0 (dsSingle j c d) = 0 := dsSingle_part_other j c d (by rw [hc1]; decide)
    have hB1 : dsPart 1 (dsSingle j c d) = dsSingle j c d := by rw [← hc1]; exact dsSingle_part_self j c d
    simp only [hA0, hA1, hB0, hB1, map_zero, LinearMap.comp_zero, LinearMap.zero_comp,
      sub_self, add_zero, zero_add, LinearMap.sub_apply, LinearMap.comp_apply] at hbr
    rw [if_neg (fun h => by rw [ha0] at h; exact absurd h.1 (by decide)), one_smul, hbr]; abel
  · have hA0 : dsPart 0 (dsSingle i a b) = 0 := dsSingle_part_other i a b (by rw [ha1]; decide)
    have hA1 : dsPart 1 (dsSingle i a b) = dsSingle i a b := by rw [← ha1]; exact dsSingle_part_self i a b
    have hB0 : dsPart 0 (dsSingle j c d) = dsSingle j c d := by rw [← hc0]; exact dsSingle_part_self j c d
    have hB1 : dsPart 1 (dsSingle j c d) = 0 := dsSingle_part_other j c d (by rw [hc0]; decide)
    simp only [hA0, hA1, hB0, hB1, map_zero, LinearMap.comp_zero, LinearMap.zero_comp,
      sub_self, add_zero, zero_add, LinearMap.sub_apply, LinearMap.comp_apply] at hbr
    rw [if_neg (fun h => by rw [hc0] at h; exact absurd h.2 (by decide)), one_smul, hbr]; abel
  · have hA0 : dsPart 0 (dsSingle i a b) = 0 := dsSingle_part_other i a b (by rw [ha1]; decide)
    have hA1 : dsPart 1 (dsSingle i a b) = dsSingle i a b := by rw [← ha1]; exact dsSingle_part_self i a b
    have hB0 : dsPart 0 (dsSingle j c d) = 0 := dsSingle_part_other j c d (by rw [hc1]; decide)
    have hB1 : dsPart 1 (dsSingle j c d) = dsSingle j c d := by rw [← hc1]; exact dsSingle_part_self j c d
    simp only [hA0, hA1, hB0, hB1, map_zero, LinearMap.comp_zero, LinearMap.zero_comp,
      sub_self, add_zero, zero_add, LinearMap.add_apply, LinearMap.comp_apply] at hbr
    rw [if_pos ⟨ha1, hc1⟩, neg_one_smul, hbr]; abel

private lemma act_cartan_single_comm {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (H : dsCartan m n)
    (i : Fin k) (a b : Fin (m i) ⊕ Fin (n i)) (v : M.carrier) :
    M.act H.1 (M.act (dsSingle i a b) v) =
      M.act (dsSingle i a b) (M.act H.1 v) +
      dsRoot i a b H • M.act (dsSingle i a b) v := by
  have hH0 : dsPart 0 H.1 = H.1 := dsPart_zero_of_cartan H.2
  have hH1 : dsPart 1 H.1 = 0 := dsPart_one_of_cartan H.2
  have hbr := LinearMap.ext_iff.mp (M.act_bracket H.1 (dsSingle i a b)) v
  rw [dsBracket_cartan_single, map_smul, LinearMap.smul_apply, hH0, hH1] at hbr
  simp only [map_zero, LinearMap.zero_comp, LinearMap.comp_zero, sub_self, add_zero,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply] at hbr
  have hsplit : M.act (dsPart 0 (dsSingle i a b)) v + M.act (dsPart 1 (dsSingle i a b)) v =
      M.act (dsSingle i a b) v := by
    rw [← LinearMap.add_apply, ← map_add, dsPart_zero_add_one]
  have hsplit2 : M.act (dsPart 0 (dsSingle i a b)) (M.act H.1 v) +
      M.act (dsPart 1 (dsSingle i a b)) (M.act H.1 v) =
      M.act (dsSingle i a b) (M.act H.1 v) := by
    rw [← LinearMap.add_apply, ← map_add, dsPart_zero_add_one]
  have hlhs : M.act H.1 (M.act (dsSingle i a b) v) =
      M.act H.1 (M.act (dsPart 0 (dsSingle i a b)) v) +
      M.act H.1 (M.act (dsPart 1 (dsSingle i a b)) v) := by
    rw [← map_add, hsplit]
  rw [hlhs, ← hsplit2, hbr]
  abel

private lemma act_single_mem_weightSpace {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (i : Fin k) (a b : Fin (m i) ⊕ Fin (n i))
    {mu : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hv : v ∈ weightSpace (dsCartan m n) M mu) :
    M.act (dsSingle i a b) v ∈ weightSpace (dsCartan m n) M (mu + dsRoot i a b) := by
  intro H
  rw [act_cartan_single_comm, hv H, map_smul, LinearMap.add_apply, add_smul]

private lemma gradeInv_mem_weightSpace {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {mu : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hv : v ∈ weightSpace (dsCartan m n) M mu) :
    M.gradeInv v ∈ weightSpace (dsCartan m n) M mu := by
  intro H
  have hH0 : dsPart 0 H.1 = H.1 := dsPart_zero_of_cartan H.2
  have hcomm := LinearMap.ext_iff.mp (M.act_even_comm H.1) v
  simp only [hH0, LinearMap.comp_apply] at hcomm
  rw [hcomm, hv H, map_smul]

/-- Weight-Projection Lemma: if a subspace W is h-invariant and contains a finite sum
of weight vectors of distinct weights, then W contains every weight component. -/
private lemma mem_weightSpace_of_sum_mem {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    {h : Submodule ℂ L} (M : SuperMod part bracket)
    (W : Submodule ℂ M.carrier) (hW : ∀ H : h, ∀ w ∈ W, M.act H.1 w ∈ W)
    (S : Finset (h →ₗ[ℂ] ℂ)) (v : (h →ₗ[ℂ] ℂ) → M.carrier)
    (hv : ∀ mu ∈ S, v mu ∈ weightSpace h M mu)
    (hsum : ∑ mu ∈ S, v mu ∈ W) :
    ∀ mu ∈ S, v mu ∈ W := by
  classical
  induction S using Finset.induction_on generalizing v with
  | empty => intro mu hmu; exact absurd hmu (Finset.notMem_empty mu)
  | insert mu₀ S' hnotmem ih =>
    intro mu hmu
    by_cases hS' : S' = ∅
    · subst hS'
      rcases Finset.mem_insert.mp hmu with rfl | hmem
      · simpa using hsum
      · exact absurd hmem (Finset.notMem_empty _)
    · have hall_S' : ∀ nu ∈ S', v nu ∈ W := by
        intro nu hnu
        have hne_nu : nu ≠ mu₀ := fun h => hnotmem (h ▸ hnu)
        have hHnu_ex : ∃ H' : h, nu H' ≠ mu₀ H' := by
          by_contra hall; push Not at hall; exact hne_nu (LinearMap.ext hall)
        obtain ⟨H', hH'⟩ := hHnu_ex
        have hact' : M.act H'.1 (∑ r ∈ insert mu₀ S', v r) -
            mu₀ H' • (∑ r ∈ insert mu₀ S', v r) ∈ W :=
          W.sub_mem (hW H' _ hsum) (W.smul_mem _ hsum)
        have hrw' : M.act H'.1 (∑ r ∈ insert mu₀ S', v r) -
            mu₀ H' • (∑ r ∈ insert mu₀ S', v r) =
            ∑ r ∈ S', (r H' - mu₀ H') • v r := by
          rw [map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
              Finset.sum_insert hnotmem]
          rw [hv mu₀ (Finset.mem_insert_self mu₀ S') H', sub_self, zero_add]
          apply Finset.sum_congr rfl; intro r hr
          rw [hv r (Finset.mem_insert_of_mem hr) H', sub_smul]
        rw [hrw'] at hact'
        have hproj' := ih (fun r => (r H' - mu₀ H') • v r)
          (fun r hr => (weightSpace h M r).smul_mem _ (hv r (Finset.mem_insert_of_mem hr)))
          hact'
        have h1 := hproj' nu hnu
        have hnz : nu H' - mu₀ H' ≠ 0 := sub_ne_zero.mpr hH'
        have := W.smul_mem (nu H' - mu₀ H')⁻¹ h1
        rwa [smul_smul, inv_mul_cancel₀ hnz, one_smul] at this
      rcases Finset.mem_insert.mp hmu with rfl | hmem
      · have hsumS' : ∑ nu ∈ S', v nu ∈ W := W.sum_mem hall_S'
        rw [Finset.sum_insert hnotmem] at hsum
        have : v mu = (v mu + ∑ nu ∈ S', v nu) - ∑ nu ∈ S', v nu := by abel
        rw [this]
        exact W.sub_mem hsum hsumS'
      · exact hall_S' mu hmem

private lemma weightSpace_sum_eq_zero {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    {h : Submodule ℂ L} (M : SuperMod part bracket)
    (S : Finset (h →ₗ[ℂ] ℂ)) (v : (h →ₗ[ℂ] ℂ) → M.carrier)
    (hv : ∀ mu ∈ S, v mu ∈ weightSpace h M mu)
    (hsum : ∑ mu ∈ S, v mu = 0) :
    ∀ mu ∈ S, v mu = 0 := by
  have hbot : ∀ mu ∈ S, v mu ∈ (⊥ : Submodule ℂ M.carrier) :=
    mem_weightSpace_of_sum_mem M ⊥ (fun H w hw => by
      rw [(Submodule.mem_bot ℂ).mp hw, map_zero]; exact (Submodule.mem_bot ℂ).mpr rfl)
      S v hv ((Submodule.mem_bot ℂ).mpr hsum)
  intro mu hmu
  exact (Submodule.mem_bot ℂ).mp (hbot mu hmu)

/-- Every vector in a supremum of weight spaces is a finite sum of weight vectors. -/
private lemma exists_finset_sum_weight {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    {h : Submodule ℂ L} (M : SuperMod part bracket)
    {P : (h →ₗ[ℂ] ℂ) → Prop} {w : M.carrier}
    (hw : w ∈ ⨆ (mu : h →ₗ[ℂ] ℂ) (_ : P mu), weightSpace h M mu) :
    ∃ (S : Finset (h →ₗ[ℂ] ℂ)) (v : (h →ₗ[ℂ] ℂ) → M.carrier),
      (∀ mu ∈ S, P mu ∧ v mu ∈ weightSpace h M mu) ∧ w = ∑ mu ∈ S, v mu := by
  classical
  refine Submodule.iSup_induction' (motive := fun x _ =>
    ∃ (S : Finset (h →ₗ[ℂ] ℂ)) (v : (h →ₗ[ℂ] ℂ) → M.carrier),
      (∀ mu ∈ S, P mu ∧ v mu ∈ weightSpace h M mu) ∧ x = ∑ mu ∈ S, v mu)
    (p := fun mu => ⨆ (_ : P mu), weightSpace h M mu) ?_ ?_ ?_ hw
  · intro mu x hx
    by_cases hP : P mu
    · simp only [iSup_pos hP] at hx
      exact ⟨{mu}, fun _ => x, fun nu hnu => by
        rw [Finset.mem_singleton.mp hnu]; exact ⟨hP, hx⟩, by simp⟩
    · simp only [iSup_neg hP, Submodule.mem_bot] at hx
      exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp [hx]⟩
  · exact ⟨∅, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _), by simp⟩
  · rintro x y _ _ ⟨S₁, v₁, hv₁, rfl⟩ ⟨S₂, v₂, hv₂, rfl⟩
    refine ⟨S₁ ∪ S₂, fun mu => (if mu ∈ S₁ then v₁ mu else 0) + (if mu ∈ S₂ then v₂ mu else 0),
      ?_, ?_⟩
    · intro mu hmu
      rcases Finset.mem_union.mp hmu with h1 | h2
      · refine ⟨(hv₁ mu h1).1, (weightSpace h M mu).add_mem ?_ ?_⟩
        · simp [h1, (hv₁ mu h1).2]
        · split_ifs with h2'
          · exact (hv₂ mu h2').2
          · exact (weightSpace h M mu).zero_mem
      · refine ⟨(hv₂ mu h2).1, (weightSpace h M mu).add_mem ?_ ?_⟩
        · split_ifs with h1'
          · exact (hv₁ mu h1').2
          · exact (weightSpace h M mu).zero_mem
        · simp [h2, (hv₂ mu h2).2]
    · rw [Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext mu; simp
      · rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext mu; simp

/-! ## Section 3: Highest-Weight Filtration & Structure Theorem -/

/-- Strictly lower weight subspace with respect to the height element dsRho. -/
private def lowerWeightSpan {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (lam : dsCartan m n →ₗ[ℂ] ℂ) : Submodule ℂ M.carrier :=
  ⨆ (mu : dsCartan m n →ₗ[ℂ] ℂ) (_ : (mu (dsRho m n)).re < (lam (dsRho m n)).re),
    weightSpace (dsCartan m n) M mu

/-- Filtration F_d = span of words of length <= d in n- applied to v+. -/
private def hwFilt {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (v : M.carrier) : ℕ → Submodule ℂ M.carrier
  | 0 => Submodule.span ℂ {v}
  | d + 1 =>
    hwFilt M v d ⊔
      ⨆ (i : Fin k) (a : Fin (m i) ⊕ Fin (n i)) (b : Fin (m i) ⊕ Fin (n i))
        (_ : idxPos b < idxPos a),
        (hwFilt M v d).map (M.act (dsSingle i a b))

private lemma hwFilt_mono {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (v : M.carrier) :
    Monotone (hwFilt M v) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private lemma finite_sup {V : Type} [AddCommGroup V] [Module ℂ V]
    (A B : Submodule ℂ V) [Module.Finite ℂ A] [Module.Finite ℂ B] :
    Module.Finite ℂ ↥(A ⊔ B) :=
  Module.Finite.iff_fg.mpr
    (Submodule.FG.sup (Module.Finite.iff_fg.mp inferInstance)
      (Module.Finite.iff_fg.mp inferInstance))

private lemma finite_iSup_fin {V ι : Type} [AddCommGroup V] [Module ℂ V] [Finite ι]
    (f : ι → Submodule ℂ V) [∀ i, Module.Finite ℂ (f i)] :
    Module.Finite ℂ ↥(⨆ i, f i) :=
  Module.Finite.iff_fg.mpr (Submodule.fg_iSup f fun _ => Module.Finite.iff_fg.mp inferInstance)

private lemma hwFilt_finite {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (v : M.carrier) (d : ℕ) :
    Module.Finite ℂ (hwFilt M v d) := by
  induction d with
  | zero =>
    change Module.Finite ℂ (Submodule.span ℂ {v})
    exact Module.Finite.span_of_finite ℂ (Set.finite_singleton v)
  | succ d ih =>
    have : Module.Finite ℂ (hwFilt M v d) := ih
    have : ∀ (i : Fin k) (a b : Fin (m i) ⊕ Fin (n i)),
        Module.Finite ℂ ↥(⨆ (_ : idxPos b < idxPos a), (hwFilt M v d).map (M.act (dsSingle i a b))) := by
      intro i a b
      by_cases h : idxPos b < idxPos a
      · have heq : (⨆ (_ : idxPos b < idxPos a), (hwFilt M v d).map (M.act (dsSingle i a b))) =
            (hwFilt M v d).map (M.act (dsSingle i a b)) := iSup_pos h
        rw [heq]
        exact Module.Finite.map (hwFilt M v d) (M.act (dsSingle i a b))
      · have heq : (⨆ (_ : idxPos b < idxPos a), (hwFilt M v d).map (M.act (dsSingle i a b))) =
            ⊥ := iSup_neg h
        rw [heq]
        infer_instance
    have : ∀ (i : Fin k) (a : Fin (m i) ⊕ Fin (n i)),
        Module.Finite ℂ ↥(⨆ (b : Fin (m i) ⊕ Fin (n i)) (_ : idxPos b < idxPos a),
          (hwFilt M v d).map (M.act (dsSingle i a b))) :=
      fun i a => finite_iSup_fin _
    have : ∀ (i : Fin k),
        Module.Finite ℂ ↥(⨆ (a : Fin (m i) ⊕ Fin (n i)) (b : Fin (m i) ⊕ Fin (n i))
          (_ : idxPos b < idxPos a), (hwFilt M v d).map (M.act (dsSingle i a b))) :=
      fun i => finite_iSup_fin _
    have : Module.Finite ℂ ↥(⨆ (i : Fin k) (a : Fin (m i) ⊕ Fin (n i)) (b : Fin (m i) ⊕ Fin (n i))
        (_ : idxPos b < idxPos a), (hwFilt M v d).map (M.act (dsSingle i a b))) :=
      finite_iSup_fin _
    exact finite_sup (hwFilt M v d) _

private lemma hwFilt_gradeInv {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {v : M.carrier}
    (hgr : M.gradeInv v = v ∨ M.gradeInv v = -v) (d : ℕ) :
    ∀ w ∈ hwFilt M v d, M.gradeInv w ∈ hwFilt M v d := by
  induction d with
  | zero =>
    intro w hw
    rw [hwFilt, Submodule.mem_span_singleton] at hw ⊢
    rcases hw with ⟨c, rfl⟩
    rw [map_smul]
    rcases hgr with h1 | h2
    · exact ⟨c, by rw [h1]⟩
    · exact ⟨-c, by rw [h2, smul_neg, neg_smul]⟩
  | succ d ih =>
    have hle : (hwFilt M v (d + 1)).map M.gradeInv ≤ hwFilt M v (d + 1) := by
      simp only [hwFilt, Submodule.map_sup, Submodule.map_iSup, sup_le_iff, iSup_le_iff]
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
        exact Submodule.mem_sup_left (ih u hu)
      · intro i a b hab w hw
        rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
        rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
        rw [gradeInv_act_single]
        apply Submodule.smul_mem
        apply Submodule.mem_sup_right
        refine Submodule.mem_iSup_of_mem i ?_
        refine Submodule.mem_iSup_of_mem a ?_
        refine Submodule.mem_iSup_of_mem b ?_
        refine Submodule.mem_iSup_of_mem hab ?_
        exact Submodule.mem_map_of_mem (ih x hx)
    intro w hw
    exact hle (Submodule.mem_map_of_mem hw)

private lemma hwFilt_le_weights {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {lam : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hv : v ∈ weightSpace (dsCartan m n) M lam) (d : ℕ) :
    hwFilt M v d ≤ Submodule.span ℂ {v} ⊔ lowerWeightSpan M lam := by
  induction d with
  | zero => exact le_sup_left
  | succ d ih =>
    simp only [hwFilt, sup_le_iff, iSup_le_iff]
    refine ⟨ih, fun i a b hab w hw => ?_⟩
    rcases Submodule.mem_map.mp hw with ⟨x, hx, rfl⟩
    have hx' := ih hx
    rcases Submodule.mem_sup.mp hx' with ⟨u, hu, y, hy, rfl⟩
    rw [map_add]
    apply Submodule.add_mem
    · rw [Submodule.mem_span_singleton] at hu
      rcases hu with ⟨c, rfl⟩
      rw [map_smul]
      apply Submodule.smul_mem
      apply Submodule.mem_sup_right
      refine Submodule.mem_iSup_of_mem (lam + dsRoot i a b) ?_
      have hlt : ((lam + dsRoot i a b) (dsRho m n)).re < (lam (dsRho m n)).re := by
        simp only [LinearMap.add_apply, Complex.add_re, dsRoot_rho_re]
        have : (idxPos b : ℝ) < (idxPos a : ℝ) := Nat.cast_lt.mpr hab
        linarith
      refine Submodule.mem_iSup_of_mem hlt ?_
      exact act_single_mem_weightSpace M i a b hv
    · obtain ⟨S, f, hf, rfl⟩ := exists_finset_sum_weight M hy
      rw [map_sum]
      apply Submodule.sum_mem
      intro mu hmu
      apply Submodule.mem_sup_right
      refine Submodule.mem_iSup_of_mem (mu + dsRoot i a b) ?_
      have hlt : ((mu + dsRoot i a b) (dsRho m n)).re < (lam (dsRho m n)).re := by
        simp only [LinearMap.add_apply, Complex.add_re, dsRoot_rho_re]
        have h1 : (mu (dsRho m n)).re < (lam (dsRho m n)).re := (hf mu hmu).1
        have h2 : (idxPos b : ℝ) < (idxPos a : ℝ) := Nat.cast_lt.mpr hab
        linarith
      refine Submodule.mem_iSup_of_mem hlt ?_
      exact act_single_mem_weightSpace M i a b (hf mu hmu).2

private lemma hwFilt_cartan {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {lam : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hv : v ∈ weightSpace (dsCartan m n) M lam) (d : ℕ) :
    ∀ H : dsCartan m n, ∀ w ∈ hwFilt M v d, M.act H.1 w ∈ hwFilt M v d := by
  induction d with
  | zero =>
    intro H w hw
    rw [hwFilt, Submodule.mem_span_singleton] at hw ⊢
    rcases hw with ⟨c, rfl⟩
    rw [map_smul, hv H]
    exact ⟨c * lam H, by rw [mul_smul]⟩
  | succ d ih =>
    intro H
    have hle : (hwFilt M v (d + 1)).map (M.act H.1) ≤ hwFilt M v (d + 1) := by
      simp only [hwFilt, Submodule.map_sup, Submodule.map_iSup, sup_le_iff, iSup_le_iff]
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
        exact Submodule.mem_sup_left (ih H u hu)
      · intro i a b hab w hw
        rcases Submodule.mem_map.mp hw with ⟨u, hu, rfl⟩
        rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
        rw [act_cartan_single_comm]
        apply Submodule.add_mem
        · apply Submodule.mem_sup_right
          refine Submodule.mem_iSup_of_mem i ?_
          refine Submodule.mem_iSup_of_mem a ?_
          refine Submodule.mem_iSup_of_mem b ?_
          refine Submodule.mem_iSup_of_mem hab ?_
          exact Submodule.mem_map_of_mem (ih H x hx)
        · apply Submodule.smul_mem
          apply Submodule.mem_sup_right
          refine Submodule.mem_iSup_of_mem i ?_
          refine Submodule.mem_iSup_of_mem a ?_
          refine Submodule.mem_iSup_of_mem b ?_
          refine Submodule.mem_iSup_of_mem hab ?_
          exact Submodule.mem_map_of_mem hx
    intro w hw
    exact hle (Submodule.mem_map_of_mem hw)

private lemma hwFilt_lower_succ {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (v : M.carrier) (d : ℕ)
    {X : DirectSumGL m n} (hX : X ∈ dsLower m n) {w : M.carrier} (hw : w ∈ hwFilt M v d) :
    M.act X w ∈ hwFilt M v (d + 1) := by
  rw [dsLower_eq_sum_single hX]
  simp only [map_sum, LinearMap.sum_apply]
  apply Submodule.sum_mem; intro i _
  apply Submodule.sum_mem; intro a _
  apply Submodule.sum_mem; intro b _
  split_ifs with hab
  · rw [map_smul, LinearMap.smul_apply]
    apply Submodule.smul_mem
    apply Submodule.mem_sup_right
    refine Submodule.mem_iSup_of_mem i ?_
    refine Submodule.mem_iSup_of_mem a ?_
    refine Submodule.mem_iSup_of_mem b ?_
    refine Submodule.mem_iSup_of_mem hab ?_
    exact Submodule.mem_map_of_mem hw
  · simp

private lemma hwFilt_upper {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {lam : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hv : v ∈ weightSpace (dsCartan m n) M lam)
    (hup : ∀ X ∈ dsUpper m n, M.act X v = 0) (d : ℕ) :
    ∀ X ∈ dsUpper m n, ∀ w ∈ hwFilt M v d, M.act X w ∈ hwFilt M v d := by
  induction d with
  | zero =>
    intro X hX w hw
    rw [hwFilt, Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [map_smul, hup X hX, smul_zero]
    exact Submodule.zero_mem _
  | succ d ih =>
    intro X hX w hw
    rw [dsUpper_eq_sum_single hX]
    simp only [map_sum, LinearMap.sum_apply]
    apply Submodule.sum_mem; intro j _
    apply Submodule.sum_mem; intro c _
    apply Submodule.sum_mem; intro d' _
    split_ifs with hcd
    · rw [map_smul, LinearMap.smul_apply]
      apply Submodule.smul_mem
      have hle : (hwFilt M v (d + 1)).map (M.act (dsSingle j c d')) ≤ hwFilt M v (d + 1) := by
        simp only [hwFilt, Submodule.map_sup, Submodule.map_iSup, sup_le_iff, iSup_le_iff]
        refine ⟨?_, ?_⟩
        · intro u hu
          rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
          exact Submodule.mem_sup_left (ih _ (dsSingle_mem_upper j hcd) x hx)
        · intro i a b hab u hu
          rcases Submodule.mem_map.mp hu with ⟨y, hy, rfl⟩
          rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
          rw [act_bracket_single]
          apply Submodule.add_mem
          · obtain ⟨Zl, Zc, Zu, hZl, hZc, hZu, hZ⟩ :=
              ds_decomp (dsBracket (dsSingle j c d') (dsSingle i a b))
            rw [hZ, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
            apply Submodule.add_mem
            · apply Submodule.add_mem
              · exact hwFilt_lower_succ M v d hZl hx
              · exact Submodule.mem_sup_left (hwFilt_cartan M hv d ⟨Zc, hZc⟩ x hx)
            · exact Submodule.mem_sup_left (ih Zu hZu x hx)
          · apply Submodule.smul_mem
            apply Submodule.mem_sup_right
            refine Submodule.mem_iSup_of_mem i ?_
            refine Submodule.mem_iSup_of_mem a ?_
            refine Submodule.mem_iSup_of_mem b ?_
            refine Submodule.mem_iSup_of_mem hab ?_
            exact Submodule.mem_map_of_mem (ih _ (dsSingle_mem_upper j hcd) x hx)
      exact hle (Submodule.mem_map_of_mem hw)
    · simp

/-- Cyclic super-submodule generated by a highest-weight vector v+. -/
private def hwCyclic {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (v : M.carrier) : Submodule ℂ M.carrier :=
  ⨆ d : ℕ, hwFilt M v d

private lemma hwCyclic_mem_self {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (v : M.carrier) : v ∈ hwCyclic M v :=
  Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (Set.mem_singleton v))

private lemma hwCyclic_isSuperSubmodule {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {lam : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hgr : M.gradeInv v = v ∨ M.gradeInv v = -v)
    (hv : v ∈ weightSpace (dsCartan m n) M lam)
    (hup : ∀ X ∈ dsUpper m n, M.act X v = 0) :
    IsSuperSubmodule M (hwCyclic M v) := by
  constructor
  · intro w hw
    have hdir : Directed (· ≤ ·) (hwFilt M v) := (hwFilt_mono M v).directed_le
    rw [hwCyclic, Submodule.mem_iSup_of_directed _ hdir] at hw ⊢
    rcases hw with ⟨d, hd⟩
    exact ⟨d, hwFilt_gradeInv M hgr d w hd⟩
  · intro X w hw
    have hdir : Directed (· ≤ ·) (hwFilt M v) := (hwFilt_mono M v).directed_le
    rw [hwCyclic, Submodule.mem_iSup_of_directed _ hdir] at hw ⊢
    rcases hw with ⟨d, hd⟩
    obtain ⟨Xl, Xc, Xu, hXl, hXc, hXu, hX⟩ := ds_decomp X
    refine ⟨d + 1, ?_⟩
    rw [hX, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
    apply Submodule.add_mem
    · apply Submodule.add_mem
      · exact hwFilt_lower_succ M v d hXl hd
      · exact hwFilt_mono M v (Nat.le_succ d) (hwFilt_cartan M hv d ⟨Xc, hXc⟩ w hd)
    · exact hwFilt_mono M v (Nat.le_succ d) (hwFilt_upper M hv hup d Xu hXu w hd)

private lemma hwCyclic_le_weights {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {lam : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hv : v ∈ weightSpace (dsCartan m n) M lam) :
    hwCyclic M v ≤ Submodule.span ℂ {v} ⊔ lowerWeightSpan M lam :=
  iSup_le fun d => hwFilt_le_weights M hv d

private lemma hwCyclic_inf_weightSpace_top {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {lam : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hv : v ∈ weightSpace (dsCartan m n) M lam) :
    hwCyclic M v ⊓ weightSpace (dsCartan m n) M lam = Submodule.span ℂ {v} := by
  apply le_antisymm
  · intro w ⟨hwc, hwl⟩
    have hmem := hwCyclic_le_weights M hv hwc
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hu
    rcases hu with ⟨c, rfl⟩
    have hyl : y ∈ weightSpace (dsCartan m n) M lam := by
      have : y = (c • v + y) - c • v := by abel
      rw [this]
      exact (weightSpace (dsCartan m n) M lam).sub_mem hwl
        ((weightSpace (dsCartan m n) M lam).smul_mem c hv)
    obtain ⟨S, f, hf, rfl⟩ := exists_finset_sum_weight M hy
    classical
    have hnot : lam ∉ S := fun hmem => lt_irrefl _ (hf lam hmem).1
    have hsum0 : ∑ mu ∈ insert lam S,
        (if mu = lam then -(∑ nu ∈ S, f nu) else f mu) = 0 := by
      rw [Finset.sum_insert hnot, if_pos rfl]
      have : ∑ mu ∈ S, (if mu = lam then -(∑ nu ∈ S, f nu) else f mu) = ∑ nu ∈ S, f nu := by
        apply Finset.sum_congr rfl; intro mu hmu
        rw [if_neg (fun h => hnot (by rwa [← h]))]
      rw [this, neg_add_cancel]
    have hws : ∀ mu ∈ insert lam S,
        (if mu = lam then -(∑ nu ∈ S, f nu) else f mu) ∈ weightSpace (dsCartan m n) M mu := by
      intro mu hmu
      rcases Finset.mem_insert.mp hmu with rfl | hmem
      · rw [if_pos rfl]; exact (weightSpace (dsCartan m n) M mu).neg_mem hyl
      · rw [if_neg (fun h => hnot (by rwa [← h]))]; exact (hf mu hmem).2
    have hall0 := weightSpace_sum_eq_zero M (insert lam S) _ hws hsum0
    have hy0 : -(∑ nu ∈ S, f nu) = 0 := by
      have := hall0 lam (Finset.mem_insert_self lam S)
      rwa [if_pos rfl] at this
    rw [neg_eq_zero.mp hy0, add_zero]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton v))
  · intro w hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    exact ⟨(hwCyclic M v).smul_mem c (hwCyclic_mem_self M v),
           (weightSpace (dsCartan m n) M lam).smul_mem c hv⟩

/-- Every highest-weight DirectSumSuperMod automatically belongs to BGG category O. -/
private lemma inCategoryO_of_highestWeight {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {lam : dsCartan m n →ₗ[ℂ] ℂ}
    (hhw : IsHighestWeight (dsCartan m n) (dsUpper m n) M lam) :
    InCategoryO (dsCartan m n) (dsUpper m n) M := by
  obtain ⟨v, _, hgr, hv, hup, hgen⟩ := hhw
  have hcyc : hwCyclic M v = ⊤ :=
    hgen (hwCyclic M v) (hwCyclic_isSuperSubmodule M hgr hv hup) (hwCyclic_mem_self M v)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{v}, fun W hW hS => hgen W hW (hS (by simp))⟩
  · rw [eq_top_iff, ← hcyc]
    refine (hwCyclic_le_weights M hv).trans (sup_le ?_ ?_)
    · rw [Submodule.span_singleton_le_iff_mem]
      exact Submodule.mem_iSup_of_mem lam hv
    · refine iSup_le fun mu => iSup_le fun _ => le_iSup (weightSpace (dsCartan m n) M) mu
  · intro w
    have hw : w ∈ hwCyclic M v := by rw [hcyc]; trivial
    have hdir : Directed (· ≤ ·) (hwFilt M v) := (hwFilt_mono M v).directed_le
    rw [hwCyclic, Submodule.mem_iSup_of_directed _ hdir] at hw
    rcases hw with ⟨d, hd⟩
    exact ⟨hwFilt M v d, hwFilt_finite M v d, hd, hwFilt_upper M hv hup d⟩

/-- Highest-weight space of a highest-weight module is 1-dimensional: span {v}. -/
private lemma weightSpace_top_eq_span {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) {lam : dsCartan m n →ₗ[ℂ] ℂ} {v : M.carrier}
    (hgr : M.gradeInv v = v ∨ M.gradeInv v = -v)
    (hv : v ∈ weightSpace (dsCartan m n) M lam)
    (hup : ∀ X ∈ dsUpper m n, M.act X v = 0)
    (hgen : ∀ W : Submodule ℂ M.carrier, IsSuperSubmodule M W → v ∈ W → W = ⊤) :
    weightSpace (dsCartan m n) M lam = Submodule.span ℂ {v} := by
  have hcyc : hwCyclic M v = ⊤ :=
    hgen (hwCyclic M v) (hwCyclic_isSuperSubmodule M hgr hv hup) (hwCyclic_mem_self M v)
  have h := hwCyclic_inf_weightSpace_top M hv
  rwa [hcyc, top_inf_eq] at h

/-! ## Section 4: Existence of Highest-Weight Vector in Category O -/

private lemma exists_highestWeight_of_inCategoryO {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n)
    (hO : InCategoryO (dsCartan m n) (dsUpper m n) M)
    (hnt : Nontrivial M.carrier) :
    ∃ (lam : dsCartan m n →ₗ[ℂ] ℂ) (v : M.carrier),
      v ≠ 0 ∧ (M.gradeInv v = v ∨ M.gradeInv v = -v) ∧
      v ∈ weightSpace (dsCartan m n) M lam ∧
      (∀ X ∈ dsUpper m n, M.act X v = 0) := by
  classical
  rcases hO with ⟨_, hss, hloc⟩
  -- Pick a nonzero weight vector v0 of some weight mu0
  have hne_wt : ∃ (mu₀ : dsCartan m n →ₗ[ℂ] ℂ) (v₀ : M.carrier),
      v₀ ≠ 0 ∧ v₀ ∈ weightSpace (dsCartan m n) M mu₀ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
    have hxmem : x ∈ ⨆ (mu : dsCartan m n →ₗ[ℂ] ℂ) (_ : True), weightSpace (dsCartan m n) M mu := by
      have : (⨆ (mu : dsCartan m n →ₗ[ℂ] ℂ) (_ : True), weightSpace (dsCartan m n) M mu) = ⊤ := by
        simp [hss]
      rw [this]; trivial
    obtain ⟨S, f, hf, rfl⟩ := exists_finset_sum_weight M hxmem
    have : ∃ mu ∈ S, f mu ≠ 0 := by
      by_contra hall; push Not at hall
      exact hx (Finset.sum_eq_zero hall)
    obtain ⟨mu₀, hmu₀, hnz⟩ := this
    exact ⟨mu₀, f mu₀, hnz, (hf mu₀ hmu₀).2⟩
  obtain ⟨mu₀, v₀, hv₀_ne, hv₀_wt⟩ := hne_wt
  obtain ⟨F, hF_fin, hv₀_F, hF_up⟩ := hloc v₀
  -- Symmetrize F under gradeInv so F' is finite-dimensional, gradeInv-invariant, and dsUpper-invariant
  let F' : Submodule ℂ M.carrier := F ⊔ F.map M.gradeInv
  have : Module.Finite ℂ F := hF_fin
  have : Module.Finite ℂ (F.map M.gradeInv) := Module.Finite.map F M.gradeInv
  have : Module.Finite ℂ F' := finite_sup F (F.map M.gradeInv)
  have hv₀_F' : v₀ ∈ F' := Submodule.mem_sup_left hv₀_F
  have hF'_gr : ∀ w ∈ F', M.gradeInv w ∈ F' := by
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, y, hy, rfl⟩
    rw [map_add]
    apply Submodule.add_mem
    · exact Submodule.mem_sup_right (Submodule.mem_map_of_mem hu)
    · rcases Submodule.mem_map.mp hy with ⟨z, hz, rfl⟩
      rw [gradeInv_invol]
      exact Submodule.mem_sup_left hz
  have hF'_up : ∀ X ∈ dsUpper m n, ∀ w ∈ F', M.act X w ∈ F' := by
    intro X hX w hw
    rw [dsUpper_eq_sum_single hX]
    simp only [map_sum, LinearMap.sum_apply]
    apply Submodule.sum_mem; intro i _
    apply Submodule.sum_mem; intro a _
    apply Submodule.sum_mem; intro b _
    split_ifs with hab
    · rw [map_smul, LinearMap.smul_apply]
      apply Submodule.smul_mem
      rcases Submodule.mem_sup.mp hw with ⟨u, hu, y, hy, rfl⟩
      rw [map_add]
      apply Submodule.add_mem
      · exact Submodule.mem_sup_left (hF_up _ (dsSingle_mem_upper i hab) u hu)
      · rcases Submodule.mem_map.mp hy with ⟨z, hz, rfl⟩
        rw [act_single_gradeInv]
        apply Submodule.smul_mem
        exact Submodule.mem_sup_right (Submodule.mem_map_of_mem (hF_up _ (dsSingle_mem_upper i hab) z hz))
    · simp
  -- The set of weights occurring in F' is finite because distinct weight spaces are linearly independent
  let Wset : Set (dsCartan m n →ₗ[ℂ] ℂ) := { mu | (F' ⊓ weightSpace (dsCartan m n) M mu) ≠ ⊥ }
  have hW_nonempty : Wset.Nonempty := ⟨mu₀, fun hbot => by
    have : v₀ ∈ (⊥ : Submodule ℂ M.carrier) := hbot ▸ ⟨hv₀_F', hv₀_wt⟩
    exact hv₀_ne ((Submodule.mem_bot ℂ).mp this)⟩
  have hW_fin : Wset.Finite := by
    by_contra hinf
    have hnat : ∀ N : ℕ, ∃ T : Finset (dsCartan m n →ₗ[ℂ] ℂ), (↑T : Set _) ⊆ Wset ∧ T.card = N :=
      fun N => Set.Infinite.exists_subset_card_eq hinf N
    obtain ⟨T, hTW, hTcard⟩ := hnat (Module.finrank ℂ F' + 1)
    have hpick : ∀ mu : T, ∃ w : F', w ≠ 0 ∧ (w : M.carrier) ∈ weightSpace (dsCartan m n) M mu.1 := by
      intro mu
      have hne : (F' ⊓ weightSpace (dsCartan m n) M mu.1) ≠ ⊥ := hTW mu.2
      obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
      exact ⟨⟨x, hxmem.1⟩, fun h => hxne (congrArg Subtype.val h), hxmem.2⟩
    choose w hw_ne hw_wt using hpick
    have hli : LinearIndependent ℂ w := by
      rw [linearIndependent_iff']
      intro s g hsum mu hmu
      have hsumM : ∑ nu ∈ s, g nu • (w nu : M.carrier) = 0 := by
        have := congrArg Subtype.val hsum
        simpa [Submodule.coe_sum] using this
      -- Map to a sum indexed by T.image Subtype.val
      have hsumT : ∑ x ∈ s.image Subtype.val,
          (if hx : x ∈ T then
            if hmem : (⟨x, hx⟩ : T) ∈ s then g ⟨x, hx⟩ • (w ⟨x, hx⟩ : M.carrier) else 0
          else 0) = 0 := by
        rw [Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
        rw [← hsumM]
        apply Finset.sum_congr rfl; intro nu hnu
        simp [nu.2, hnu]
      have hws : ∀ x ∈ s.image Subtype.val,
          (if hx : x ∈ T then
            if hmem : (⟨x, hx⟩ : T) ∈ s then g ⟨x, hx⟩ • (w ⟨x, hx⟩ : M.carrier) else 0
          else 0) ∈ weightSpace (dsCartan m n) M x := by
        intro x _
        split_ifs with hx hmem
        · exact (weightSpace (dsCartan m n) M x).smul_mem _ (hw_wt ⟨x, hx⟩)
        · exact (weightSpace (dsCartan m n) M x).zero_mem
        · exact (weightSpace (dsCartan m n) M x).zero_mem
      have h0 := weightSpace_sum_eq_zero M (s.image Subtype.val) _ hws hsumT
        mu.1 (Finset.mem_image_of_mem Subtype.val hmu)
      simp only [mu.2, ↓reduceDIte, hmu] at h0
      rcases smul_eq_zero.mp h0 with hg0 | hw0
      · exact hg0
      · exact absurd (Subtype.ext hw0) (hw_ne mu)
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_coe, hTcard] at hle
    omega
  -- Choose lam in Wset maximizing (mu (dsRho m n)).re
  let Sfin : Finset (dsCartan m n →ₗ[ℂ] ℂ) := hW_fin.toFinset
  have hSfin_ne : Sfin.Nonempty := by
    obtain ⟨mu, hmu⟩ := hW_nonempty
    exact ⟨mu, hW_fin.mem_toFinset.mpr hmu⟩
  obtain ⟨lam, hlam_mem, hlam_max⟩ :=
    Finset.exists_max_image Sfin (fun mu => (mu (dsRho m n)).re) hSfin_ne
  have hlam_W : (F' ⊓ weightSpace (dsCartan m n) M lam) ≠ ⊥ := hW_fin.mem_toFinset.mp hlam_mem
  obtain ⟨w, ⟨hw_F', hw_wt⟩, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_W
  -- Extract a nonzero homogeneous component of w in F' ⊓ weightSpace M lam
  let w₀ : M.carrier := (2 : ℂ)⁻¹ • (w + M.gradeInv w)
  let w₁ : M.carrier := (2 : ℂ)⁻¹ • (w - M.gradeInv w)
  have hw_split : w₀ + w₁ = w := by
    dsimp only [w₀, w₁]
    rw [← smul_add]
    have h2 : (w + M.gradeInv w) + (w - M.gradeInv w) = (2 : ℂ) • w := by
      rw [two_smul]; abel
    rw [h2, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
  have hw₀_gr : M.gradeInv w₀ = w₀ := by
    dsimp only [w₀]; rw [map_smul, map_add, gradeInv_invol, add_comm]
  have hw₁_gr : M.gradeInv w₁ = -w₁ := by
    dsimp only [w₁]; rw [map_smul, map_sub, gradeInv_invol, ← smul_neg, neg_sub]
  have hw₀_F' : w₀ ∈ F' := F'.smul_mem _ (F'.add_mem hw_F' (hF'_gr w hw_F'))
  have hw₁_F' : w₁ ∈ F' := F'.smul_mem _ (F'.sub_mem hw_F' (hF'_gr w hw_F'))
  have hw₀_wt : w₀ ∈ weightSpace (dsCartan m n) M lam :=
    (weightSpace (dsCartan m n) M lam).smul_mem _
      ((weightSpace (dsCartan m n) M lam).add_mem hw_wt (gradeInv_mem_weightSpace M hw_wt))
  have hw₁_wt : w₁ ∈ weightSpace (dsCartan m n) M lam :=
    (weightSpace (dsCartan m n) M lam).smul_mem _
      ((weightSpace (dsCartan m n) M lam).sub_mem hw_wt (gradeInv_mem_weightSpace M hw_wt))
  have hpick_hom : ∃ v : M.carrier, v ≠ 0 ∧ (M.gradeInv v = v ∨ M.gradeInv v = -v) ∧
      v ∈ F' ∧ v ∈ weightSpace (dsCartan m n) M lam := by
    by_cases h0 : w₀ ≠ 0
    · exact ⟨w₀, h0, Or.inl hw₀_gr, hw₀_F', hw₀_wt⟩
    · push Not at h0
      have h1 : w₁ ≠ 0 := fun h1 => hw_ne (by rw [← hw_split, h0, h1, add_zero])
      exact ⟨w₁, h1, Or.inr hw₁_gr, hw₁_F', hw₁_wt⟩
  obtain ⟨v, hv_ne, hv_gr, hv_F', hv_wt⟩ := hpick_hom
  refine ⟨lam, v, hv_ne, hv_gr, hv_wt, ?_⟩
  intro X hX
  rw [dsUpper_eq_sum_single hX]
  simp only [map_sum, LinearMap.sum_apply]
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro a _
  apply Finset.sum_eq_zero; intro b _
  split_ifs with hab
  · rw [map_smul, LinearMap.smul_apply]
    have hzero : M.act (dsSingle i a b) v = 0 := by
      by_contra hnz
      have hmemF : M.act (dsSingle i a b) v ∈ F' := hF'_up _ (dsSingle_mem_upper i hab) v hv_F'
      have hmemW : M.act (dsSingle i a b) v ∈ weightSpace (dsCartan m n) M (lam + dsRoot i a b) :=
        act_single_mem_weightSpace M i a b hv_wt
      have hinS : lam + dsRoot i a b ∈ Sfin := by
        rw [hW_fin.mem_toFinset]
        intro hbot
        have : M.act (dsSingle i a b) v ∈ (⊥ : Submodule ℂ M.carrier) := hbot ▸ ⟨hmemF, hmemW⟩
        exact hnz ((Submodule.mem_bot ℂ).mp this)
      have hle := hlam_max (lam + dsRoot i a b) hinS
      simp only [LinearMap.add_apply, Complex.add_re, dsRoot_rho_re] at hle
      have hgt : (idxPos a : ℝ) < (idxPos b : ℝ) := Nat.cast_lt.mpr hab
      linarith
    rw [hzero, smul_zero]
  · simp

/-! ## Section 5: Uniqueness of Irreducible Highest-Weight Supermodules -/

/-- Direct sum of two supermodules over the same Lie superalgebra. -/
private def prodSuperMod {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M N : SuperMod part bracket) : SuperMod part bracket where
  carrier := M.carrier × N.carrier
  addCommGroup := inferInstance
  module := inferInstance
  gradeInv := LinearMap.prodMap M.gradeInv N.gradeInv
  gradeInv_comp := by
    apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (gradeInv_invol M a) (gradeInv_invol N b)
  act :=
    { toFun := fun X => LinearMap.prodMap (M.act X) (N.act X)
      map_add' := fun X Y => by apply LinearMap.ext; rintro ⟨a, b⟩; exact Prod.ext (by simp) (by simp)
      map_smul' := fun c X => by apply LinearMap.ext; rintro ⟨a, b⟩; exact Prod.ext (by simp) (by simp) }
  act_even_comm := fun X => by
    apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (LinearMap.ext_iff.mp (M.act_even_comm X) a)
      (LinearMap.ext_iff.mp (N.act_even_comm X) b)
  act_odd_anticomm := fun X => by
    apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (LinearMap.ext_iff.mp (M.act_odd_anticomm X) a)
      (LinearMap.ext_iff.mp (N.act_odd_anticomm X) b)
  act_bracket := fun X Y => by
    apply LinearMap.ext; rintro ⟨a, b⟩
    exact Prod.ext (LinearMap.ext_iff.mp (M.act_bracket X Y) a)
      (LinearMap.ext_iff.mp (N.act_bracket X Y) b)

/-- Two irreducible DirectSumSuperMods with the same highest weight and same highest-weight
parity are evenly isomorphic (diagonal cyclic submodule proof). -/
private lemma superModIso_of_highestWeight {k : ℕ} {m n : Fin k → ℕ}
    (M N : DirectSumSuperMod m n)
    (hM_irr : IsIrreducible M) (hN_irr : IsIrreducible N)
    {lam : dsCartan m n →ₗ[ℂ] ℂ} {s : ℂ} (hs : s = 1 ∨ s = -1)
    {vM : M.carrier} (hvM_ne : vM ≠ 0) (hvM_gr : M.gradeInv vM = s • vM)
    (hvM_wt : vM ∈ weightSpace (dsCartan m n) M lam)
    (hvM_up : ∀ X ∈ dsUpper m n, M.act X vM = 0)
    {vN : N.carrier} (hvN_ne : vN ≠ 0) (hvN_gr : N.gradeInv vN = s • vN)
    (hvN_wt : vN ∈ weightSpace (dsCartan m n) N lam)
    (hvN_up : ∀ X ∈ dsUpper m n, N.act X vN = 0) :
    Nonempty (SuperModIso M N) := by
  let P := prodSuperMod M N
  let vP : P.carrier := (vM, vN)
  have hvP_gr : P.gradeInv vP = vP ∨ P.gradeInv vP = -vP := by
    rcases hs with rfl | rfl
    · left
      change (M.gradeInv vM, N.gradeInv vN) = (vM, vN)
      exact Prod.ext (by simpa using hvM_gr) (by simpa using hvN_gr)
    · right
      change (M.gradeInv vM, N.gradeInv vN) = (-vM, -vN)
      exact Prod.ext (by simpa using hvM_gr) (by simpa using hvN_gr)
  have hvP_wt : vP ∈ weightSpace (dsCartan m n) P lam := fun H =>
    Prod.ext (hvM_wt H) (hvN_wt H)
  have hvP_up : ∀ X ∈ dsUpper m n, P.act X vP = 0 := fun X hX =>
    Prod.ext (hvM_up X hX) (hvN_up X hX)
  let D : Submodule ℂ P.carrier := hwCyclic P vP
  have hD_sub : IsSuperSubmodule P D := hwCyclic_isSuperSubmodule P hvP_gr hvP_wt hvP_up
  have hD_mem : vP ∈ D := hwCyclic_mem_self P vP
  have hD_top : D ⊓ weightSpace (dsCartan m n) P lam = Submodule.span ℂ {vP} :=
    hwCyclic_inf_weightSpace_top P hvP_wt
  -- Projections from D to M and N
  let π₁ : D →ₗ[ℂ] M.carrier := (LinearMap.fst ℂ M.carrier N.carrier).comp D.subtype
  let π₂ : D →ₗ[ℂ] N.carrier := (LinearMap.snd ℂ M.carrier N.carrier).comp D.subtype
  have hπ₁_surj : Function.Surjective π₁ := by
    let R₁ : Submodule ℂ M.carrier := LinearMap.range π₁
    have hR₁_sub : IsSuperSubmodule M R₁ := by
      constructor
      · intro x hx
        rcases hx with ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
        exact ⟨⟨P.gradeInv (a, b), hD_sub.1 _ hab⟩, rfl⟩
      · intro X x hx
        rcases hx with ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
        exact ⟨⟨P.act X (a, b), hD_sub.2 X _ hab⟩, rfl⟩
    have hR₁_ne : R₁ ≠ ⊥ := fun hbot => by
      have : vM ∈ R₁ := ⟨⟨vP, hD_mem⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hvM_ne this
    have hR₁_top : R₁ = ⊤ := (hM_irr.2 R₁ hR₁_sub).resolve_left hR₁_ne
    intro x
    have hx : x ∈ R₁ := by rw [hR₁_top]; trivial
    exact hx
  have hπ₂_surj : Function.Surjective π₂ := by
    let R₂ : Submodule ℂ N.carrier := LinearMap.range π₂
    have hR₂_sub : IsSuperSubmodule N R₂ := by
      constructor
      · intro y hy
        rcases hy with ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
        exact ⟨⟨P.gradeInv (a, b), hD_sub.1 _ hab⟩, rfl⟩
      · intro X y hy
        rcases hy with ⟨⟨⟨a, b⟩, hab⟩, rfl⟩
        exact ⟨⟨P.act X (a, b), hD_sub.2 X _ hab⟩, rfl⟩
    have hR₂_ne : R₂ ≠ ⊥ := fun hbot => by
      have : vN ∈ R₂ := ⟨⟨vP, hD_mem⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hvN_ne this
    have hR₂_top : R₂ = ⊤ := (hN_irr.2 R₂ hR₂_sub).resolve_left hR₂_ne
    intro y
    have hy : y ∈ R₂ := by rw [hR₂_top]; trivial
    exact hy
  have hπ₁_inj : Function.Injective π₁ := by
    let K₂ : Submodule ℂ N.carrier :=
      { carrier := { y | ((0, y) : P.carrier) ∈ D }
        add_mem' := fun {y₁ y₂} ha hb => by
          change ((0, y₁ + y₂) : P.carrier) ∈ D
          have heq : ((0, y₁) : P.carrier) + (0, y₂) = (0, y₁ + y₂) :=
            Prod.ext (add_zero 0) rfl
          exact heq ▸ D.add_mem ha hb
        zero_mem' := D.zero_mem
        smul_mem' := fun c y hy => by
          change ((0, c • y) : P.carrier) ∈ D
          have heq : c • ((0, y) : P.carrier) = (0, c • y) :=
            Prod.ext (smul_zero c) rfl
          exact heq ▸ D.smul_mem c hy }
    have hK₂_sub : IsSuperSubmodule N K₂ := by
      constructor
      · intro y hy
        have h := hD_sub.1 (0, y) hy
        have heq : P.gradeInv (0, y) = ((0, N.gradeInv y) : P.carrier) :=
          Prod.ext (map_zero M.gradeInv) rfl
        rwa [heq] at h
      · intro X y hy
        have h := hD_sub.2 X (0, y) hy
        have heq : P.act X (0, y) = ((0, N.act X y) : P.carrier) :=
          Prod.ext (map_zero (M.act X)) rfl
        rwa [heq] at h
    have hK₂_bot : K₂ = ⊥ := by
      rcases hN_irr.2 K₂ hK₂_sub with hbot | htop
      · exact hbot
      · exfalso
        have hvN_K : ((0, vN) : P.carrier) ∈ D := by
          change vN ∈ K₂; rw [htop]; trivial
        have hvN_wtP : ((0, vN) : P.carrier) ∈ weightSpace (dsCartan m n) P lam := fun H =>
          Prod.ext (by change M.act H.1 0 = lam H • (0 : M.carrier); simp) (hvN_wt H)
        have hmem : ((0, vN) : P.carrier) ∈ Submodule.span ℂ {vP} := by
          rw [← hD_top]; exact ⟨hvN_K, hvN_wtP⟩
        have hspan : ∃ c : ℂ, c • vP = ((0, vN) : P.carrier) :=
          (Submodule.mem_span_singleton (R := ℂ)).mp hmem
        rcases hspan with ⟨c, hc⟩
        have h1 : c • vM = 0 := congrArg Prod.fst hc
        have h2 : c • vN = vN := congrArg Prod.snd hc
        have hc0 : c = 0 := (smul_eq_zero.mp h1).resolve_right hvM_ne
        rw [hc0, zero_smul] at h2
        exact hvN_ne h2.symm
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, hab⟩ h0
    change a = 0 at h0
    subst h0
    have hb : b ∈ K₂ := hab
    rw [hK₂_bot, Submodule.mem_bot] at hb
    subst hb
    rfl
  have hπ₂_inj : Function.Injective π₂ := by
    let K₁ : Submodule ℂ M.carrier :=
      { carrier := { x | ((x, 0) : P.carrier) ∈ D }
        add_mem' := fun {x₁ x₂} ha hb => by
          change ((x₁ + x₂, 0) : P.carrier) ∈ D
          have heq : ((x₁, 0) : P.carrier) + (x₂, 0) = (x₁ + x₂, 0) :=
            Prod.ext rfl (add_zero 0)
          exact heq ▸ D.add_mem ha hb
        zero_mem' := D.zero_mem
        smul_mem' := fun c x hx => by
          change ((c • x, 0) : P.carrier) ∈ D
          have heq : c • ((x, 0) : P.carrier) = (c • x, 0) :=
            Prod.ext rfl (smul_zero c)
          exact heq ▸ D.smul_mem c hx }
    have hK₁_sub : IsSuperSubmodule M K₁ := by
      constructor
      · intro x hx
        have h := hD_sub.1 (x, 0) hx
        have heq : P.gradeInv (x, 0) = ((M.gradeInv x, 0) : P.carrier) :=
          Prod.ext rfl (map_zero N.gradeInv)
        rwa [heq] at h
      · intro X x hx
        have h := hD_sub.2 X (x, 0) hx
        have heq : P.act X (x, 0) = ((M.act X x, 0) : P.carrier) :=
          Prod.ext rfl (map_zero (N.act X))
        rwa [heq] at h
    have hK₁_bot : K₁ = ⊥ := by
      rcases hM_irr.2 K₁ hK₁_sub with hbot | htop
      · exact hbot
      · exfalso
        have hvM_K : ((vM, 0) : P.carrier) ∈ D := by
          change vM ∈ K₁; rw [htop]; trivial
        have hvM_wtP : ((vM, 0) : P.carrier) ∈ weightSpace (dsCartan m n) P lam := fun H =>
          Prod.ext (hvM_wt H) (by change N.act H.1 0 = lam H • (0 : N.carrier); simp)
        have hmem : ((vM, 0) : P.carrier) ∈ Submodule.span ℂ {vP} := by
          rw [← hD_top]; exact ⟨hvM_K, hvM_wtP⟩
        have hspan : ∃ c : ℂ, c • vP = ((vM, 0) : P.carrier) :=
          (Submodule.mem_span_singleton (R := ℂ)).mp hmem
        rcases hspan with ⟨c, hc⟩
        have h1 : c • vM = vM := congrArg Prod.fst hc
        have h2 : c • vN = 0 := congrArg Prod.snd hc
        have hc0 : c = 0 := (smul_eq_zero.mp h2).resolve_right hvN_ne
        rw [hc0, zero_smul] at h1
        exact hvM_ne h1.symm
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨a, b⟩, hab⟩ h0
    change b = 0 at h0
    subst h0
    have ha : a ∈ K₁ := hab
    rw [hK₁_bot, Submodule.mem_bot] at ha
    subst ha
    rfl
  let e₁ : D ≃ₗ[ℂ] M.carrier := LinearEquiv.ofBijective π₁ ⟨hπ₁_inj, hπ₁_surj⟩
  let e₂ : D ≃ₗ[ℂ] N.carrier := LinearEquiv.ofBijective π₂ ⟨hπ₂_inj, hπ₂_surj⟩
  refine ⟨⟨e₁.symm.trans e₂, ?_, ?_⟩⟩
  · intro x
    obtain ⟨d, rfl⟩ := e₁.surjective x
    have hd : e₁ ⟨P.gradeInv d.1, hD_sub.1 _ d.2⟩ = M.gradeInv (e₁ d) := rfl
    change e₂ (e₁.symm (M.gradeInv (e₁ d))) = N.gradeInv (e₂ (e₁.symm (e₁ d)))
    rw [← hd, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl
  · intro X x
    obtain ⟨d, rfl⟩ := e₁.surjective x
    have hd : e₁ ⟨P.act X d.1, hD_sub.2 X _ d.2⟩ = M.act X (e₁ d) := rfl
    change e₂ (e₁.symm (M.act X (e₁ d))) = N.act X (e₂ (e₁.symm (e₁ d)))
    rw [← hd, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    rfl

/-! ## Section 6: Transfer Between GLSuperMod (m n) and DirectSumSuperMod (Fin 1) -/

private def glToDS {m n : ℕ} (M : GLSuperMod m n) :
    DirectSumSuperMod (fun _ : Fin 1 => m) (fun _ : Fin 1 => n) where
  carrier := M.carrier
  addCommGroup := M.addCommGroup
  module := M.module
  gradeInv := M.gradeInv
  gradeInv_comp := M.gradeInv_comp
  act :=
    { toFun := fun X => M.act (X 0)
      map_add' := fun X Y => M.act.map_add (X 0) (Y 0)
      map_smul' := fun c X => M.act.map_smul c (X 0) }
  act_even_comm := fun X => M.act_even_comm (X 0)
  act_odd_anticomm := fun X => M.act_odd_anticomm (X 0)
  act_bracket := fun X Y => M.act_bracket (X 0) (Y 0)

private def glWeightToDS {m n : ℕ} (lam : glCartan m n →ₗ[ℂ] ℂ) :
    dsCartan (fun _ : Fin 1 => m) (fun _ : Fin 1 => n) →ₗ[ℂ] ℂ where
  toFun H := lam ⟨H.1 0, H.2 0⟩
  map_add' H₁ H₂ := by
    have heq : (⟨(H₁ + H₂).1 0, (H₁ + H₂).2 0⟩ : glCartan m n) =
        ⟨H₁.1 0, H₁.2 0⟩ + ⟨H₂.1 0, H₂.2 0⟩ := rfl
    rw [heq, map_add]
  map_smul' c H := by
    have heq : (⟨(c • H).1 0, (c • H).2 0⟩ : glCartan m n) =
        c • ⟨H.1 0, H.2 0⟩ := rfl
    rw [heq, map_smul]; rfl

private lemma glToDS_isSuperSubmodule {m n : ℕ} (M : GLSuperMod m n)
    (W : Submodule ℂ M.carrier) :
    IsSuperSubmodule (glToDS M) W ↔ IsSuperSubmodule M W := by
  constructor
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun A v hv => h2 (fun _ => A) v hv⟩
  · intro ⟨h1, h2⟩
    exact ⟨h1, fun X v hv => h2 (X 0) v hv⟩

private lemma glToDS_weightSpace {m n : ℕ} (M : GLSuperMod m n) (lam : glCartan m n →ₗ[ℂ] ℂ) :
    weightSpace (dsCartan (fun _ : Fin 1 => m) (fun _ : Fin 1 => n)) (glToDS M) (glWeightToDS lam) =
    weightSpace (glCartan m n) M lam := by
  ext v
  constructor
  · intro hv H
    exact hv ⟨fun _ => H.1, fun _ => H.2⟩
  · intro hv H
    exact hv ⟨H.1 0, H.2 0⟩

private lemma glToDS_isHighestWeight {m n : ℕ} (M : GLSuperMod m n) (lam : glCartan m n →ₗ[ℂ] ℂ) :
    IsHighestWeight (dsCartan (fun _ : Fin 1 => m) (fun _ : Fin 1 => n))
      (dsUpper (fun _ : Fin 1 => m) (fun _ : Fin 1 => n)) (glToDS M) (glWeightToDS lam) ↔
    IsHighestWeight (glCartan m n) (glUpper m n) M lam := by
  constructor
  · rintro ⟨v, hne, hgr, hwt, hup, hgen⟩
    refine ⟨v, hne, hgr, ?_, ?_, ?_⟩
    · rwa [← glToDS_weightSpace]
    · intro A hA; exact hup (fun _ => A) (fun _ => hA)
    · intro W hW hvW; exact hgen W ((glToDS_isSuperSubmodule M W).mpr hW) hvW
  · rintro ⟨v, hne, hgr, hwt, hup, hgen⟩
    refine ⟨v, hne, hgr, ?_, ?_, ?_⟩
    · rwa [glToDS_weightSpace]
    · intro X hX; exact hup (X 0) (hX 0)
    · intro W hW hvW; exact hgen W ((glToDS_isSuperSubmodule M W).mp hW) hvW

private lemma gl_inCategoryO_of_highestWeight {m n : ℕ} (M : GLSuperMod m n)
    {lam : glCartan m n →ₗ[ℂ] ℂ}
    (hhw : IsHighestWeight (glCartan m n) (glUpper m n) M lam) :
    InCategoryO (glCartan m n) (glUpper m n) M := by
  have hO := inCategoryO_of_highestWeight (glToDS M) ((glToDS_isHighestWeight M lam).mpr hhw)
  rcases hO with ⟨⟨S, hS⟩, hss, hloc⟩
  refine ⟨⟨S, fun W hW hSW => hS W ((glToDS_isSuperSubmodule M W).mpr hW) hSW⟩, ?_, ?_⟩
  · have hss' : (⨆ mu, weightSpace (dsCartan (fun _ : Fin 1 => m) (fun _ : Fin 1 => n)) (glToDS M) mu :
        Submodule ℂ M.carrier) = ⊤ := hss
    rw [eq_top_iff, ← hss']
    refine iSup_le fun mu => ?_
    let mu0 : glCartan m n →ₗ[ℂ] ℂ :=
      { toFun := fun H => mu ⟨fun _ => H.1, fun _ => H.2⟩
        map_add' := fun H₁ H₂ => by
          have heq : (⟨fun _ => (H₁ + H₂).1, fun _ => (H₁ + H₂).2⟩ :
              dsCartan (fun _ : Fin 1 => m) (fun _ : Fin 1 => n)) =
            ⟨fun _ => H₁.1, fun _ => H₁.2⟩ + ⟨fun _ => H₂.1, fun _ => H₂.2⟩ := by
            ext i; rfl
          rw [heq, map_add]
        map_smul' := fun c H => by
          have heq : (⟨fun _ => (c • H).1, fun _ => (c • H).2⟩ :
              dsCartan (fun _ : Fin 1 => m) (fun _ : Fin 1 => n)) =
            c • ⟨fun _ => H.1, fun _ => H.2⟩ := by
            ext i; rfl
          rw [heq, map_smul]; rfl }
    have hmu : glWeightToDS mu0 = mu := by
      ext H
      have heq : (⟨fun _ => H.1 0, fun _ => H.2 0⟩ :
          dsCartan (fun _ : Fin 1 => m) (fun _ : Fin 1 => n)) = H := by
        ext i; rw [Subsingleton.elim i 0]
      simp [glWeightToDS, mu0, heq]
    rw [← hmu, glToDS_weightSpace]
    exact le_iSup (weightSpace (glCartan m n) M) mu0
  · intro v
    obtain ⟨F, hF_fin, hvF, hF_up⟩ := hloc v
    exact ⟨F, hF_fin, hvF, fun A hA w hw => hF_up (fun _ => A) (fun _ => hA) w hw⟩

/-! ## Section 7: Part 1 — Irreducibility of Outer Super Tensor Products -/

/-- Split a vector space with an involution sigma^2 = id into a homogeneous basis. -/
private lemma exists_homogeneous_basis {V : Type} [AddCommGroup V] [Module ℂ V]
    (σ : V →ₗ[ℂ] V) (hσ : σ.comp σ = LinearMap.id) :
    ∃ (ι : Type) (b : Module.Basis ι ℂ V),
      ∀ r : ι, σ (b r) = b r ∨ σ (b r) = -b r := by
  classical
  let V₀ : Submodule ℂ V := LinearMap.ker (σ - LinearMap.id)
  let V₁ : Submodule ℂ V := LinearMap.ker (σ + LinearMap.id)
  have hcompl : IsCompl V₀ V₁ := by
    constructor
    · rw [Submodule.disjoint_def]
      intro x hx0 hx1
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hx0
      rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hx1
      have h2 : (2 : ℂ) • x = 0 := by
        rw [two_smul]
        calc x + x = σ x + x := by rw [hx0]
          _ = -x + x := by rw [hx1]
          _ = 0 := neg_add_cancel x
      exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      let x₀ : V := (2 : ℂ)⁻¹ • (x + σ x)
      let x₁ : V := (2 : ℂ)⁻¹ • (x - σ x)
      have hσx : σ (σ x) = x := LinearMap.ext_iff.mp hσ x
      have hx0 : x₀ ∈ V₀ := by
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
        dsimp only [x₀]
        rw [map_smul, map_add, hσx, add_comm]
      have hx1 : x₁ ∈ V₁ := by
        rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply]
        dsimp only [x₁]
        rw [map_smul, map_sub, hσx, ← smul_add]
        have : (σ x - x) + (x - σ x) = 0 := by abel
        rw [this, smul_zero]
      have hx : x₀ + x₁ = x := by
        dsimp only [x₀, x₁]
        rw [← smul_add]
        have : (x + σ x) + (x - σ x) = (2 : ℂ) • x := by rw [two_smul]; abel
        rw [this, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
      rw [← hx]
      exact Submodule.add_mem_sup hx0 hx1
  let b₀ := Module.Basis.ofVectorSpace ℂ V₀
  let b₁ := Module.Basis.ofVectorSpace ℂ V₁
  let e : (V₀ × V₁) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl V₀ V₁ hcompl
  let b : Module.Basis (Module.Basis.ofVectorSpaceIndex ℂ V₀ ⊕
      Module.Basis.ofVectorSpaceIndex ℂ V₁) ℂ V :=
    (b₀.prod b₁).map e
  refine ⟨_, b, fun r => ?_⟩
  cases r with
  | inl r₀ =>
    left
    have hmem : (b₀ r₀ : V) ∈ V₀ := (b₀ r₀).2
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hmem
    simpa [b, e, Module.Basis.prod_apply] using hmem
  | inr r₁ =>
    right
    have hmem : (b₁ r₁ : V) ∈ V₁ := (b₁ r₁).2
    rw [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply, add_eq_zero_iff_eq_neg] at hmem
    simpa [b, e, Module.Basis.prod_apply] using hmem

/-- Coordinate projection A ⊗ B → A along a basis element of B. -/
private noncomputable def tensorCoord {A B ι : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (b : Module.Basis ι ℂ B) (r : ι) :
    TensorProduct ℂ A B →ₗ[ℂ] A :=
  TensorProduct.lift
    (LinearMap.mk₂ ℂ (fun (a : A) (y : B) => b.coord r y • a)
      (fun a₁ a₂ y => smul_add _ _ _)
      (fun c a y => smul_comm _ _ _)
      (fun a y₁ y₂ => by rw [map_add, add_smul])
      (fun c a y => by rw [map_smul, smul_eq_mul, mul_smul]))

private lemma tensorCoord_tmul {A B ι : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (b : Module.Basis ι ℂ B) (r : ι) (a : A) (y : B) :
    tensorCoord b r (TensorProduct.tmul ℂ a y) = b.coord r y • a := rfl

private lemma tensorCoord_map_left {A B ι : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (b : Module.Basis ι ℂ B) (r : ι)
    (T : A →ₗ[ℂ] A) (w : TensorProduct ℂ A B) :
    tensorCoord b r (TensorProduct.map T LinearMap.id w) = T (tensorCoord b r w) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a y => simp [tensorCoord_tmul, map_smul]
  | add x y hx hy => simp [map_add, hx, hy]

private lemma tensor_eq_sum_coord {A B ι : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B] (b : Module.Basis ι ℂ B) (w : TensorProduct ℂ A B) :
    ∃ S : Finset ι, w = ∑ r ∈ S, TensorProduct.tmul ℂ (tensorCoord b r w) (b r) := by
  classical
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨∅, by simp⟩
  | tmul a y =>
    refine ⟨(b.repr y).support, ?_⟩
    have hy : y = ∑ r ∈ (b.repr y).support, b.repr y r • b r := (b.linearCombination_repr y).symm
    conv_lhs => rw [hy]
    rw [TensorProduct.tmul_sum]
    apply Finset.sum_congr rfl; intro r _
    rw [tensorCoord_tmul, Module.Basis.coord_apply, TensorProduct.smul_tmul]
  | add x y hx hy =>
    rcases hx with ⟨Sx, hxeq⟩
    rcases hy with ⟨Sy, hyeq⟩
    refine ⟨Sx ∪ Sy, ?_⟩
    have hx_sub : ∀ r ∉ Sx, tensorCoord b r x = 0 := fun r hr => by
      rw [hxeq, map_sum]
      apply Finset.sum_eq_zero; intro s hs
      rw [tensorCoord_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, if_neg (fun h => hr (by rwa [← h])), zero_smul]
    have hy_sub : ∀ r ∉ Sy, tensorCoord b r y = 0 := fun r hr => by
      rw [hyeq, map_sum]
      apply Finset.sum_eq_zero; intro s hs
      rw [tensorCoord_tmul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, if_neg (fun h => hr (by rwa [← h])), zero_smul]
    have hxU : x = ∑ r ∈ Sx ∪ Sy, TensorProduct.tmul ℂ (tensorCoord b r x) (b r) := by
      conv_lhs => rw [hxeq]
      refine Finset.sum_subset Finset.subset_union_left fun r _ hr => ?_
      rw [hx_sub r hr, TensorProduct.zero_tmul]
    have hyU : y = ∑ r ∈ Sx ∪ Sy, TensorProduct.tmul ℂ (tensorCoord b r y) (b r) := by
      conv_lhs => rw [hyeq]
      refine Finset.sum_subset Finset.subset_union_right fun r _ hr => ?_
      rw [hy_sub r hr, TensorProduct.zero_tmul]
    conv_lhs => rw [hxU, hyU]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro r _
    rw [map_add, TensorProduct.add_tmul]

/-- Forward map for piTensorSnocEquiv: (⨂_{i : Fin k} V i.castSucc) ⊗ V (Fin.last k) → ⨂ V. -/
private noncomputable def piTensorSnocFwd {k : ℕ} (V : Fin (k + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] :
    TensorProduct ℂ (PiTensorProduct ℂ fun i : Fin k => V i.castSucc) (V (Fin.last k)) →ₗ[ℂ]
      PiTensorProduct ℂ V :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y =>
            PiTensorProduct.lift
              { toFun := fun f => PiTensorProduct.tprod ℂ (Fin.snoc f y)
                map_update_add' := fun f i a b => by
                  have h1 : Fin.snoc (Function.update f i (a + b)) y =
                      Function.update (Fin.snoc f y) i.castSucc (a + b) := by
                    funext j
                    refine Fin.lastCases ?_ ?_ j
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · intro r; by_cases hr : r = i
                      · subst hr; simp [Fin.snoc_castSucc]
                      · simp [Fin.snoc_castSucc, hr, Fin.castSucc_inj]
                  have h2 : Fin.snoc (Function.update f i a) y =
                      Function.update (Fin.snoc f y) i.castSucc a := by
                    funext j
                    refine Fin.lastCases ?_ ?_ j
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · intro r; by_cases hr : r = i
                      · subst hr; simp [Fin.snoc_castSucc]
                      · simp [Fin.snoc_castSucc, hr, Fin.castSucc_inj]
                  have h3 : Fin.snoc (Function.update f i b) y =
                      Function.update (Fin.snoc f y) i.castSucc b := by
                    funext j
                    refine Fin.lastCases ?_ ?_ j
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · intro r; by_cases hr : r = i
                      · subst hr; simp [Fin.snoc_castSucc]
                      · simp [Fin.snoc_castSucc, hr, Fin.castSucc_inj]
                  rw [h1, h2, h3, MultilinearMap.map_update_add]
                map_update_smul' := fun f i c a => by
                  have h1 : Fin.snoc (Function.update f i (c • a)) y =
                      Function.update (Fin.snoc f y) i.castSucc (c • a) := by
                    funext j
                    refine Fin.lastCases ?_ ?_ j
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · intro r; by_cases hr : r = i
                      · subst hr; simp [Fin.snoc_castSucc]
                      · simp [Fin.snoc_castSucc, hr, Fin.castSucc_inj]
                  have h2 : Fin.snoc (Function.update f i a) y =
                      Function.update (Fin.snoc f y) i.castSucc a := by
                    funext j
                    refine Fin.lastCases ?_ ?_ j
                    · simp [Fin.snoc_last, Function.update_of_ne (Fin.castSucc_ne_last i).symm]
                    · intro r; by_cases hr : r = i
                      · subst hr; simp [Fin.snoc_castSucc]
                      · simp [Fin.snoc_castSucc, hr, Fin.castSucc_inj]
                  rw [h1, h2, MultilinearMap.map_update_smul] } x
          map_add' := fun y₁ y₂ => by
            induction x using PiTensorProduct.induction_on with
            | smul_tprod c f =>
              simp only [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk, ← smul_add]
              apply congrArg (c • ·)
              have h1 : Fin.snoc f (y₁ + y₂) =
                  Function.update (Fin.snoc f y₁) (Fin.last k) (y₁ + y₂) := by
                funext j
                refine Fin.lastCases ?_ ?_ j
                · simp [Fin.snoc_last]
                · intro r; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
              have h2 : Fin.snoc f y₁ =
                  Function.update (Fin.snoc f y₁) (Fin.last k) y₁ := by
                funext j
                refine Fin.lastCases ?_ ?_ j
                · simp [Fin.snoc_last]
                · intro r; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
              have h3 : Fin.snoc f y₂ =
                  Function.update (Fin.snoc f y₁) (Fin.last k) y₂ := by
                funext j
                refine Fin.lastCases ?_ ?_ j
                · simp [Fin.snoc_last]
                · intro r; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
              rw [h1, MultilinearMap.map_update_add, ← h2, ← h3]
            | add x₁ x₂ hx₁ hx₂ =>
              simp only [map_add, hx₁, hx₂]; abel
          map_smul' := fun c y => by
            simp only [RingHom.id_apply]
            induction x using PiTensorProduct.induction_on with
            | smul_tprod r f =>
              simp only [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.coe_mk]
              rw [smul_comm]
              apply congrArg (r • ·)
              have h1 : Fin.snoc f (c • y) =
                  Function.update (Fin.snoc f y) (Fin.last k) (c • y) := by
                funext j
                refine Fin.lastCases ?_ ?_ j
                · simp [Fin.snoc_last]
                · intro s; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
              have h2 : Fin.snoc f y =
                  Function.update (Fin.snoc f y) (Fin.last k) y := by
                funext j
                refine Fin.lastCases ?_ ?_ j
                · simp [Fin.snoc_last]
                · intro s; simp [Fin.snoc_castSucc, Fin.castSucc_ne_last]
              rw [h1, MultilinearMap.map_update_smul, ← h2]
            | add x₁ x₂ hx₁ hx₂ =>
              simp only [map_add, smul_add, hx₁, hx₂] }
      map_add' := fun x₁ x₂ => by ext y; simp
      map_smul' := fun c x => by ext y; simp }

/-- Backward map for piTensorSnocEquiv: ⨂ V → (⨂_{i : Fin k} V i.castSucc) ⊗ V (Fin.last k). -/
private noncomputable def piTensorSnocBwd {k : ℕ} (V : Fin (k + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] :
    PiTensorProduct ℂ V →ₗ[ℂ]
      TensorProduct ℂ (PiTensorProduct ℂ fun i : Fin k => V i.castSucc) (V (Fin.last k)) :=
  PiTensorProduct.lift
    { toFun := fun g =>
        TensorProduct.tmul ℂ (PiTensorProduct.tprod ℂ fun i : Fin k => g i.castSucc)
          (g (Fin.last k))
      map_update_add' := fun g j => by
        refine Fin.lastCases ?_ ?_ j
        · intro a b
          simp [TensorProduct.tmul_add]
        · intro r a b
          have hlast : Function.update g r.castSucc (a + b) (Fin.last k) = g (Fin.last k) :=
            Function.update_of_ne (Fin.castSucc_ne_last r).symm _ _
          have hlast1 : Function.update g r.castSucc a (Fin.last k) = g (Fin.last k) :=
            Function.update_of_ne (Fin.castSucc_ne_last r).symm _ _
          have hlast2 : Function.update g r.castSucc b (Fin.last k) = g (Fin.last k) :=
            Function.update_of_ne (Fin.castSucc_ne_last r).symm _ _
          rw [hlast, hlast1, hlast2, ← TensorProduct.add_tmul]
          congr 1
          have h1 : (fun i : Fin k => Function.update g r.castSucc (a + b) i.castSucc) =
              Function.update (fun i : Fin k => g i.castSucc) r (a + b) := by
            funext i; by_cases hi : i = r
            · subst hi; simp
            · simp [hi, Fin.castSucc_inj]
          have h2 : (fun i : Fin k => Function.update g r.castSucc a i.castSucc) =
              Function.update (fun i : Fin k => g i.castSucc) r a := by
            funext i; by_cases hi : i = r
            · subst hi; simp
            · simp [hi, Fin.castSucc_inj]
          have h3 : (fun i : Fin k => Function.update g r.castSucc b i.castSucc) =
              Function.update (fun i : Fin k => g i.castSucc) r b := by
            funext i; by_cases hi : i = r
            · subst hi; simp
            · simp [hi, Fin.castSucc_inj]
          rw [h1, h2, h3, MultilinearMap.map_update_add]
      map_update_smul' := fun g j c => by
        refine Fin.lastCases ?_ ?_ j
        · intro a
          simp [TensorProduct.tmul_smul]
        · intro r a
          have hlast : Function.update g r.castSucc (c • a) (Fin.last k) = g (Fin.last k) :=
            Function.update_of_ne (Fin.castSucc_ne_last r).symm _ _
          have hlast1 : Function.update g r.castSucc a (Fin.last k) = g (Fin.last k) :=
            Function.update_of_ne (Fin.castSucc_ne_last r).symm _ _
          rw [hlast, hlast1]
          have h1 : (fun i : Fin k => Function.update g r.castSucc (c • a) i.castSucc) =
              Function.update (fun i : Fin k => g i.castSucc) r (c • a) := by
            funext i; by_cases hi : i = r
            · subst hi; simp
            · simp [hi, Fin.castSucc_inj]
          have h2 : (fun i : Fin k => Function.update g r.castSucc a i.castSucc) =
              Function.update (fun i : Fin k => g i.castSucc) r a := by
            funext i; by_cases hi : i = r
            · subst hi; simp
            · simp [hi, Fin.castSucc_inj]
          rw [h1, MultilinearMap.map_update_smul, h2, TensorProduct.smul_tmul'] }

private lemma piTensorSnocFwd_apply {k : ℕ} (V : Fin (k + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (f : ∀ i : Fin k, V i.castSucc) (y : V (Fin.last k)) :
    piTensorSnocFwd V (TensorProduct.tmul ℂ (PiTensorProduct.tprod ℂ f) y) =
      PiTensorProduct.tprod ℂ (Fin.snoc f y) := by
  simp [piTensorSnocFwd]

private lemma piTensorSnocBwd_apply {k : ℕ} (V : Fin (k + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (g : ∀ i : Fin (k + 1), V i) :
    piTensorSnocBwd V (PiTensorProduct.tprod ℂ g) =
      TensorProduct.tmul ℂ (PiTensorProduct.tprod ℂ fun i : Fin k => g i.castSucc)
        (g (Fin.last k)) := by
  simp [piTensorSnocBwd]

/-- Canonical linear equivalence splitting the last factor off a PiTensorProduct over Fin (k + 1). -/
private noncomputable def piTensorSnocEquiv {k : ℕ} (V : Fin (k + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] :
    TensorProduct ℂ (PiTensorProduct ℂ fun i : Fin k => V i.castSucc) (V (Fin.last k)) ≃ₗ[ℂ]
      PiTensorProduct ℂ V :=
  LinearEquiv.ofLinearMap (piTensorSnocFwd V) (piTensorSnocBwd V)
    (by
      apply PiTensorProduct.ext; ext g
      simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearMap.id_apply,
        piTensorSnocBwd_apply, piTensorSnocFwd_apply]
      congr 1
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last]
      · intro r; simp [Fin.snoc_castSucc])
    (by
      apply TensorProduct.ext'
      intro x y
      induction x using PiTensorProduct.induction_on with
      | smul_tprod c f =>
        simp only [LinearMap.comp_apply, LinearMap.id_apply, ← TensorProduct.smul_tmul',
          map_smul, piTensorSnocFwd_apply, piTensorSnocBwd_apply]
        apply congrArg (c • ·)
        congr 1
        · congr 1; funext i; simp [Fin.snoc_castSucc]
        · simp [Fin.snoc_last]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [TensorProduct.add_tmul, map_add, LinearMap.comp_apply, LinearMap.id_apply] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂])

private lemma piTensorSnocEquiv_apply {k : ℕ} (V : Fin (k + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (f : ∀ i : Fin k, V i.castSucc) (y : V (Fin.last k)) :
    piTensorSnocEquiv V (TensorProduct.tmul ℂ (PiTensorProduct.tprod ℂ f) y) =
      PiTensorProduct.tprod ℂ (Fin.snoc f y) :=
  piTensorSnocFwd_apply V f y

private lemma piTensorSnocEquiv_symm_apply {k : ℕ} (V : Fin (k + 1) → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (g : ∀ i : Fin (k + 1), V i) :
    (piTensorSnocEquiv V).symm (PiTensorProduct.tprod ℂ g) =
      TensorProduct.tmul ℂ (PiTensorProduct.tprod ℂ fun i : Fin k => g i.castSucc)
        (g (Fin.last k)) :=
  piTensorSnocBwd_apply V g

/-- Highest-weight vector properties of tprod ℂ v in outerTensor L. -/
private lemma outerTensor_tprod_ne_zero {k : ℕ} {m n : Fin k → ℕ}
    (L : ∀ i : Fin k, GLSuperMod (m i) (n i))
    (v : ∀ i : Fin k, (L i).carrier) (hv : ∀ i, v i ≠ 0) :
    PiTensorProduct.tprod ℂ v ≠ 0 := by
  classical
  have hfun : ∀ i : Fin k, ∃ φ : (L i).carrier →ₗ[ℂ] ℂ, φ (v i) = 1 := by
    intro i
    let b := Module.Basis.ofVectorSpace ℂ (L i).carrier
    have hne : b.repr (v i) ≠ 0 := fun h => hv i (b.repr.injective (by simpa using h))
    obtain ⟨r, hr⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hnz : b.coord r (v i) ≠ 0 := by
      simpa [Module.Basis.coord_apply] using Finsupp.mem_support_iff.mp hr
    exact ⟨(b.coord r (v i))⁻¹ • b.coord r, by
      simp only [LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hnz]⟩
  choose φ hφ using hfun
  let ψ : MultilinearMap ℂ (fun i : Fin k => (L i).carrier) ℂ :=
    MultilinearMap.mkPiRing ℂ (Fin k) (1 : ℂ) |>.compLinearMap φ
  intro h0
  have h1 : PiTensorProduct.lift ψ (PiTensorProduct.tprod ℂ v) = 0 := by rw [h0, map_zero]
  rw [PiTensorProduct.lift.tprod] at h1
  simp only [ψ, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiRing_apply,
    hφ, Finset.prod_const_one, smul_eq_mul, mul_one] at h1
  exact one_ne_zero h1

private lemma outerTensor_tprod_hw {k : ℕ} {m n : Fin k → ℕ}
    (lam : ∀ i : Fin k, glCartan (m i) (n i) →ₗ[ℂ] ℂ)
    (L : ∀ i : Fin k, GLSuperMod (m i) (n i))
    (v : ∀ i : Fin k, (L i).carrier) (s : Fin k → ℂ)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hv_ne : ∀ i, v i ≠ 0)
    (hv_gr : ∀ i, (L i).gradeInv (v i) = s i • v i)
    (hv_wt : ∀ i, v i ∈ weightSpace (glCartan (m i) (n i)) (L i) (lam i))
    (hv_up : ∀ i, ∀ A ∈ glUpper (m i) (n i), (L i).act A (v i) = 0) :
    let vAll := PiTensorProduct.tprod ℂ v
    vAll ≠ 0 ∧
    (outerTensor L).gradeInv vAll = (∏ i : Fin k, s i) • vAll ∧
    ((∏ i : Fin k, s i) = 1 ∨ (∏ i : Fin k, s i) = -1) ∧
    vAll ∈ weightSpace (dsCartan m n) (outerTensor L) (dsWeight lam) ∧
    (∀ X ∈ dsUpper m n, (outerTensor L).act X vAll = 0) := by
  refine ⟨outerTensor_tprod_ne_zero L v hv_ne, ?_, ?_, ?_, ?_⟩
  · change PiTensorProduct.map (fun i => (L i).gradeInv) (PiTensorProduct.tprod ℂ v) = _
    rw [PiTensorProduct.map_tprod]
    simp_rw [hv_gr]
    exact (PiTensorProduct.tprod ℂ).map_smul_univ s v
  · clear hv_ne hv_gr hv_wt hv_up
    have hprod : ∀ S : Finset (Fin k), (∏ i ∈ S, s i) = 1 ∨ (∏ i ∈ S, s i) = -1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => left; simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        rcases hs a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
    exact hprod Finset.univ
  · intro H
    change (∑ i : Fin k, (outerActEven L i H.1 + outerActOdd L i H.1))
      (PiTensorProduct.tprod ℂ v) = (∑ i : Fin k, lam i ⟨H.1 i, H.2 i⟩) • _
    rw [LinearMap.sum_apply, Finset.sum_smul]
    apply Finset.sum_congr rfl; intro i _
    rw [LinearMap.add_apply]
    have hodd : outerActOdd L i H.1 (PiTensorProduct.tprod ℂ v) = 0 := by
      simp only [outerActOdd, PiTensorProduct.map_tprod]
      apply MultilinearMap.map_coord_zero _ i
      simp [glPart_one_of_cartan (H.2 i)]
    rw [hodd, add_zero]
    simp only [outerActEven, PiTensorProduct.map_tprod]
    have h1 : (fun j : Fin k => (if j = i then (L j).act (glPart 0 (H.1 j)) else LinearMap.id) (v j)) =
        Function.update v i (lam i ⟨H.1 i, H.2 i⟩ • v i) := by
      funext j; by_cases hj : j = i
      · subst hj
        simp only [Function.update_self, ↓reduceIte, glPart_zero_of_cartan (H.2 j)]
        exact hv_wt j ⟨H.1 j, H.2 j⟩
      · simp [hj]
    rw [h1, MultilinearMap.map_update_smul, Function.update_eq_self]
  · intro X hX
    change (∑ i : Fin k, (outerActEven L i X + outerActOdd L i X))
      (PiTensorProduct.tprod ℂ v) = 0
    rw [LinearMap.sum_apply]
    apply Finset.sum_eq_zero; intro i _
    rw [LinearMap.add_apply]
    have he : outerActEven L i X (PiTensorProduct.tprod ℂ v) = 0 := by
      simp only [outerActEven, PiTensorProduct.map_tprod]
      apply MultilinearMap.map_coord_zero _ i
      simp [hv_up i _ (glPart_mem_upper (hX i) 0)]
    have ho : outerActOdd L i X (PiTensorProduct.tprod ℂ v) = 0 := by
      simp only [outerActOdd, PiTensorProduct.map_tprod]
      apply MultilinearMap.map_coord_zero _ i
      simp [hv_up i _ (glPart_mem_upper (hX i) 1)]
    rw [he, ho, add_zero]

private lemma piTensorSnoc_gradeInv {k : ℕ} {m n : Fin (k + 1) → ℕ}
    (L : ∀ i : Fin (k + 1), GLSuperMod (m i) (n i))
    (w : TensorProduct ℂ (PiTensorProduct ℂ fun i : Fin k => (L i.castSucc).carrier) (L (Fin.last k)).carrier) :
    (piTensorSnocEquiv fun i : Fin (k + 1) => (L i).carrier).symm
      (PiTensorProduct.map (fun i => (L i).gradeInv)
        ((piTensorSnocEquiv fun i : Fin (k + 1) => (L i).carrier) w)) =
      TensorProduct.map (PiTensorProduct.map fun i : Fin k => (L i.castSucc).gradeInv)
        (L (Fin.last k)).gradeInv w := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a y =>
    induction a using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul]
      apply congrArg (c • ·)
      rw [piTensorSnocEquiv_apply, PiTensorProduct.map_tprod, piTensorSnocEquiv_symm_apply,
          TensorProduct.map_tmul, PiTensorProduct.map_tprod]
      congr 1
      · congr 1; funext i; simp [Fin.snoc_castSucc]
      · simp [Fin.snoc_last]
    | add a₁ a₂ ha₁ ha₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha₁, ha₂]

private lemma piTensorSnoc_actInit {k : ℕ} {m n : Fin (k + 1) → ℕ}
    (L : ∀ i : Fin (k + 1), GLSuperMod (m i) (n i))
    (X : DirectSumGL (fun i : Fin k => m i.castSucc) (fun i : Fin k => n i.castSucc))
    (w : TensorProduct ℂ (PiTensorProduct ℂ fun i : Fin k => (L i.castSucc).carrier) (L (Fin.last k)).carrier) :
    (piTensorSnocEquiv fun i : Fin (k + 1) => (L i).carrier).symm
      (outerAct L (Fin.snoc X (0 : gl (m (Fin.last k)) (n (Fin.last k))))
        ((piTensorSnocEquiv fun i : Fin (k + 1) => (L i).carrier) w)) =
      TensorProduct.map (outerAct (fun i : Fin k => L i.castSucc) X) LinearMap.id w := by
  let L' : ∀ i : Fin k, GLSuperMod (m i.castSucc) (n i.castSucc) := fun i => L i.castSucc
  let embA : DirectSumGL m n := Fin.snoc X (0 : gl (m (Fin.last k)) (n (Fin.last k)))
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | tmul a y =>
    induction a using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul]
      apply congrArg (c • ·)
      change (piTensorSnocEquiv fun i => (L i).carrier).symm
        ((∑ i : Fin (k + 1), (outerActEven L i embA + outerActOdd L i embA))
          ((piTensorSnocEquiv fun i => (L i).carrier)
            (TensorProduct.tmul ℂ (PiTensorProduct.tprod ℂ f) y))) =
        TensorProduct.tmul ℂ ((∑ i : Fin k, (outerActEven L' i X + outerActOdd L' i X))
          (PiTensorProduct.tprod ℂ f)) y
      rw [piTensorSnocEquiv_apply, LinearMap.sum_apply, Fin.sum_univ_castSucc,
          LinearMap.sum_apply, TensorProduct.sum_tmul, map_add, map_sum]
      have hlast_zero : (outerActEven L (Fin.last k) embA + outerActOdd L (Fin.last k) embA)
          (PiTensorProduct.tprod ℂ (Fin.snoc f y)) = 0 := by
        rw [LinearMap.add_apply]
        have h0 : embA (Fin.last k) = 0 := by simp [embA, Fin.snoc_last]
        have he0 : outerActEven L (Fin.last k) embA (PiTensorProduct.tprod ℂ (Fin.snoc f y)) = 0 := by
          simp only [outerActEven, PiTensorProduct.map_tprod]
          exact MultilinearMap.map_coord_zero _ (Fin.last k) (by simp [h0, glPart_zero_mat])
        have ho0 : outerActOdd L (Fin.last k) embA (PiTensorProduct.tprod ℂ (Fin.snoc f y)) = 0 := by
          simp only [outerActOdd, PiTensorProduct.map_tprod]
          exact MultilinearMap.map_coord_zero _ (Fin.last k) (by simp [h0, glPart_zero_mat])
        rw [he0, ho0, add_zero]
      rw [hlast_zero, map_zero, add_zero]
      apply Finset.sum_congr rfl; intro i _
      rw [LinearMap.add_apply, LinearMap.add_apply, map_add, TensorProduct.add_tmul]
      congr 1
      · simp only [outerActEven, PiTensorProduct.map_tprod, piTensorSnocEquiv_symm_apply]
        congr 1
        · congr 1; funext j
          simp only [Fin.castSucc_inj, Fin.snoc_castSucc, embA, L']
        · simp [(Fin.castSucc_ne_last i).symm, Fin.snoc_last]
      · simp only [outerActOdd, PiTensorProduct.map_tprod, piTensorSnocEquiv_symm_apply]
        congr 1
        · congr 1; funext j
          simp only [Fin.castSucc_inj, Fin.castSucc_lt_castSucc_iff, Fin.snoc_castSucc, embA, L']
        · have hne : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
          have hnotlt : ¬ (Fin.last k < i.castSucc) := not_lt.mpr (Fin.le_last _)
          simp [hne, hnotlt, Fin.snoc_last]
    | add a₁ a₂ ha₁ ha₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, ha₁, ha₂]

private lemma piTensorSnoc_actLast {k : ℕ} {m n : Fin (k + 1) → ℕ}
    (L : ∀ i : Fin (k + 1), GLSuperMod (m i) (n i))
    (Y : gl (m (Fin.last k)) (n (Fin.last k)))
    (w : TensorProduct ℂ (PiTensorProduct ℂ fun i : Fin k => (L i.castSucc).carrier) (L (Fin.last k)).carrier) :
    (piTensorSnocEquiv fun i : Fin (k + 1) => (L i).carrier).symm
      (outerAct L (dsEmbed (Fin.last k) Y)
        ((piTensorSnocEquiv fun i : Fin (k + 1) => (L i).carrier) w)) =
      TensorProduct.map LinearMap.id ((L (Fin.last k)).act (glPart 0 Y)) w +
      TensorProduct.map (PiTensorProduct.map fun i : Fin k => (L i.castSucc).gradeInv)
        ((L (Fin.last k)).act (glPart 1 Y)) w := by
  let L' : ∀ i : Fin k, GLSuperMod (m i.castSucc) (n i.castSucc) := fun i => L i.castSucc
  let embB : DirectSumGL m n := dsEmbed (Fin.last k) Y
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]; abel
  | tmul a y =>
    induction a using PiTensorProduct.induction_on with
    | smul_tprod c f =>
      rw [← TensorProduct.smul_tmul', map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
      apply congrArg (c • ·)
      change (piTensorSnocEquiv fun i => (L i).carrier).symm
        ((∑ i : Fin (k + 1), (outerActEven L i embB + outerActOdd L i embB))
          ((piTensorSnocEquiv fun i => (L i).carrier)
            (TensorProduct.tmul ℂ (PiTensorProduct.tprod ℂ f) y))) =
        TensorProduct.tmul ℂ (PiTensorProduct.tprod ℂ f) ((L (Fin.last k)).act (glPart 0 Y) y) +
        TensorProduct.tmul ℂ (PiTensorProduct.map (fun i => (L' i).gradeInv)
          (PiTensorProduct.tprod ℂ f)) ((L (Fin.last k)).act (glPart 1 Y) y)
      rw [piTensorSnocEquiv_apply, LinearMap.sum_apply, Finset.sum_eq_single (Fin.last k)]
      · rw [LinearMap.add_apply, map_add]
        congr 1
        · simp only [outerActEven, PiTensorProduct.map_tprod, piTensorSnocEquiv_symm_apply]
          congr 1
          · congr 1; funext j; simp [Fin.castSucc_ne_last, Fin.snoc_castSucc]
          · simp [embB, dsEmbed_apply_same, Fin.snoc_last]
        · simp only [outerActOdd, PiTensorProduct.map_tprod, piTensorSnocEquiv_symm_apply]
          congr 1
          · congr 1; funext j
            simp [Fin.castSucc_ne_last, Fin.castSucc_lt_last, Fin.snoc_castSucc, L']
          · simp [embB, dsEmbed_apply_same, Fin.snoc_last]
      · intro i _ hne
        rw [LinearMap.add_apply]
        have h0 : embB i = 0 := dsEmbed_apply_ne hne Y
        have he0 : outerActEven L i embB (PiTensorProduct.tprod ℂ (Fin.snoc f y)) = 0 := by
          simp only [outerActEven, PiTensorProduct.map_tprod]
          exact MultilinearMap.map_coord_zero _ i (by simp [h0, glPart_zero_mat])
        have ho0 : outerActOdd L i embB (PiTensorProduct.tprod ℂ (Fin.snoc f y)) = 0 := by
          simp only [outerActOdd, PiTensorProduct.map_tprod]
          exact MultilinearMap.map_coord_zero _ i (by simp [h0, glPart_zero_mat])
        rw [he0, ho0, add_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    | add a₁ a₂ ha₁ ha₂ =>
      rw [TensorProduct.add_tmul, map_add, map_add, map_add, map_add, map_add, ha₁, ha₂]; abel

/-- Part 1 (for all k : ℕ): outerTensor L of irreducible highest-weight gl(m_i|n_i)-supermodules
is irreducible, belongs to category O, and has highest weight dsWeight lam. -/
private lemma outerTensor_irreducible_all :
    ∀ {k : ℕ} (m n : Fin k → ℕ)
      (lam : ∀ i : Fin k, glCartan (m i) (n i) →ₗ[ℂ] ℂ)
      (L : ∀ i : Fin k, GLSuperMod (m i) (n i)),
      (∀ i, IsIrreducible (L i) ∧
            IsHighestWeight (glCartan (m i) (n i)) (glUpper (m i) (n i)) (L i) (lam i)) →
      IsIrreducible (outerTensor L) ∧
      InCategoryO (dsCartan m n) (dsUpper m n) (outerTensor L) ∧
      IsHighestWeight (dsCartan m n) (dsUpper m n) (outerTensor L) (dsWeight lam) := by
  intro k
  induction k with
  | zero =>
    intro m n lam L _
    let e : (outerTensor L).carrier ≃ₗ[ℂ] ℂ :=
      PiTensorProduct.isEmptyEquiv (R := ℂ) (ι := Fin 0) (s := fun i => (L i).carrier)
    have hnt : Nontrivial (outerTensor L).carrier := e.symm.injective.nontrivial
    have hirr : IsIrreducible (outerTensor L) := by
      refine ⟨hnt, fun W _ => ?_⟩
      by_cases hW : W = ⊥
      · exact Or.inl hW
      · right
        obtain ⟨x, hxW, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
        rw [eq_top_iff]; intro y _
        have hxe : e x ≠ 0 := fun h => hxne (e.injective (by simpa using h))
        have hy : y = (e y * (e x)⁻¹) • x := by
          apply e.injective
          simp [mul_assoc, inv_mul_cancel₀ hxe]
        rw [hy]
        exact W.smul_mem _ hxW
    let f0 : ∀ i : Fin 0, (L i).carrier := fun i => i.elim0
    have hhw : IsHighestWeight (dsCartan m n) (dsUpper m n) (outerTensor L) (dsWeight lam) := by
      refine ⟨PiTensorProduct.tprod ℂ f0, ?_, ?_, ?_, ?_, ?_⟩
      · exact outerTensor_tprod_ne_zero L f0 (fun i => i.elim0)
      · left
        change PiTensorProduct.map (fun i => (L i).gradeInv) (PiTensorProduct.tprod ℂ f0) = _
        rw [PiTensorProduct.map_tprod]; congr 1; funext i; exact i.elim0
      · intro H
        change (∑ i : Fin 0, (outerActEven L i H.1 + outerActOdd L i H.1))
          (PiTensorProduct.tprod ℂ f0) = (∑ i : Fin 0, lam i ⟨H.1 i, H.2 i⟩) • _
        simp
      · intro X _
        change (∑ i : Fin 0, (outerActEven L i X + outerActOdd L i X))
          (PiTensorProduct.tprod ℂ f0) = 0
        simp
      · intro W hW hmem
        refine (hirr.2 W hW).resolve_left fun hbot => ?_
        exact outerTensor_tprod_ne_zero L f0 (fun i => i.elim0) ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
    exact ⟨hirr, inCategoryO_of_highestWeight (outerTensor L) hhw, hhw⟩
  | succ k ih =>
    intro m n lam L hL
    -- Extract highest-weight vectors of each L i
    have hhw_pick : ∀ i : Fin (k + 1), ∃ (v : (L i).carrier) (s : ℂ),
        (s = 1 ∨ s = -1) ∧ v ≠ 0 ∧ (L i).gradeInv v = s • v ∧
        v ∈ weightSpace (glCartan (m i) (n i)) (L i) (lam i) ∧
        (∀ A ∈ glUpper (m i) (n i), (L i).act A v = 0) := by
      intro i
      obtain ⟨v, hne, hgr, hwt, hup, _⟩ := (hL i).2
      rcases hgr with h1 | h2
      · exact ⟨v, 1, Or.inl rfl, hne, by simpa using h1, hwt, hup⟩
      · exact ⟨v, -1, Or.inr rfl, hne, by simpa using h2, hwt, hup⟩
    choose v s hs hv_ne hv_gr hv_wt hv_up using hhw_pick
    -- Apply IH to the first k factors
    let m' : Fin k → ℕ := fun i => m i.castSucc
    let n' : Fin k → ℕ := fun i => n i.castSucc
    let lam' : ∀ i : Fin k, glCartan (m' i) (n' i) →ₗ[ℂ] ℂ := fun i => lam i.castSucc
    let L' : ∀ i : Fin k, GLSuperMod (m' i) (n' i) := fun i => L i.castSucc
    obtain ⟨hA_irr, hA_O, hA_hw⟩ := ih m' n' lam' L' (fun i => hL i.castSucc)
    let A : DirectSumSuperMod m' n' := outerTensor L'
    let B : GLSuperMod (m (Fin.last k)) (n (Fin.last k)) := L (Fin.last k)
    have hB_irr : IsIrreducible B := (hL (Fin.last k)).1
    -- Highest-weight vector vA of A
    let vA : A.carrier := PiTensorProduct.tprod ℂ fun i : Fin k => v i.castSucc
    let sA : ℂ := ∏ i : Fin k, s i.castSucc
    have hvA_props := outerTensor_tprod_hw lam' L' (fun i => v i.castSucc) (fun i => s i.castSucc)
      (fun i => hs i.castSucc) (fun i => hv_ne i.castSucc) (fun i => hv_gr i.castSucc)
      (fun i => hv_wt i.castSucc) (fun i => hv_up i.castSucc)
    have hvA_ne : vA ≠ 0 := hvA_props.1
    have hvA_gr : A.gradeInv vA = sA • vA := hvA_props.2.1
    have hsA : sA = 1 ∨ sA = -1 := hvA_props.2.2.1
    have hvA_wt : vA ∈ weightSpace (dsCartan m' n') A (dsWeight lam') := hvA_props.2.2.2.1
    have hvA_up : ∀ X ∈ dsUpper m' n', A.act X vA = 0 := hvA_props.2.2.2.2
    have hA_top_wt : weightSpace (dsCartan m' n') A (dsWeight lam') = Submodule.span ℂ {vA} := by
      apply weightSpace_top_eq_span A
      · rcases hsA with h1 | h2
        · left; simpa [h1] using hvA_gr
        · right; simpa [h2] using hvA_gr
      · exact hvA_wt
      · exact hvA_up
      · intro W hW hvW
        exact (hA_irr.2 W hW).resolve_left fun hbot => hvA_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hvW))
    -- Equivalence e : A ⊗ B ≃ₗ outerTensor L
    let e : TensorProduct ℂ A.carrier B.carrier ≃ₗ[ℂ] (outerTensor L).carrier :=
      piTensorSnocEquiv fun i : Fin (k + 1) => (L i).carrier
    -- Embedding of DirectSumGL m' n' and gl (m last) (n last) into DirectSumGL m n
    let embA : DirectSumGL m' n' → DirectSumGL m n := fun X =>
      Fin.snoc X (0 : gl (m (Fin.last k)) (n (Fin.last k)))
    let embB : gl (m (Fin.last k)) (n (Fin.last k)) → DirectSumGL m n :=
      dsEmbed (Fin.last k)
    -- How gradeInv, embA, embB act across e
    have he_gradeInv : ∀ w : TensorProduct ℂ A.carrier B.carrier,
        e.symm ((outerTensor L).gradeInv (e w)) =
          TensorProduct.map A.gradeInv B.gradeInv w :=
      piTensorSnoc_gradeInv L
    have he_embA : ∀ (X : DirectSumGL m' n') (w : TensorProduct ℂ A.carrier B.carrier),
        e.symm ((outerTensor L).act (embA X) (e w)) =
          TensorProduct.map (A.act X) LinearMap.id w :=
      piTensorSnoc_actInit L
    have he_embB : ∀ (Y : gl (m (Fin.last k)) (n (Fin.last k)))
        (w : TensorProduct ℂ A.carrier B.carrier),
        e.symm ((outerTensor L).act (embB Y) (e w)) =
          TensorProduct.map LinearMap.id (B.act (glPart 0 Y)) w +
          TensorProduct.map A.gradeInv (B.act (glPart 1 Y)) w :=
      piTensorSnoc_actLast L
    -- Prove IsIrreducible (outerTensor L)
    have htot_props := outerTensor_tprod_hw lam L v s hs hv_ne hv_gr hv_wt hv_up
    have hirr : IsIrreducible (outerTensor L) := by
      refine ⟨⟨PiTensorProduct.tprod ℂ v, 0, htot_props.1⟩, fun W₀ hW₀ => ?_⟩
      by_cases hbot : W₀ = ⊥
      · exact Or.inl hbot
      · right
        -- Pull W₀ back across e to W ≤ A ⊗ B
        let W : Submodule ℂ (TensorProduct ℂ A.carrier B.carrier) := W₀.comap e.toLinearMap
        have hW_ne : W ≠ ⊥ := by
          intro hWbot
          obtain ⟨x, hxW₀, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
          have : e.symm x ∈ W := by change e (e.symm x) ∈ W₀; simpa using hxW₀
          rw [hWbot, Submodule.mem_bot] at this
          exact hxne (e.symm.injective (by simpa using this))
        have hW_gr : ∀ w ∈ W, TensorProduct.map A.gradeInv B.gradeInv w ∈ W := by
          intro w hw
          change e (TensorProduct.map A.gradeInv B.gradeInv w) ∈ W₀
          rw [← he_gradeInv w, LinearEquiv.apply_symm_apply]
          exact hW₀.1 (e w) hw
        have hW_actA : ∀ (X : DirectSumGL m' n'), ∀ w ∈ W,
            TensorProduct.map (A.act X) LinearMap.id w ∈ W := by
          intro X w hw
          change e (TensorProduct.map (A.act X) LinearMap.id w) ∈ W₀
          rw [← he_embA X w, LinearEquiv.apply_symm_apply]
          exact hW₀.2 (embA X) (e w) hw
        have hW_actB0 : ∀ (Y : gl (m (Fin.last k)) (n (Fin.last k))), ∀ w ∈ W,
            TensorProduct.map LinearMap.id (B.act (glPart 0 Y)) w ∈ W := by
          intro Y w hw
          have hmem : e.symm ((outerTensor L).act (embB (glPart 0 Y)) (e w)) ∈ W := by
            change e _ ∈ W₀; rw [LinearEquiv.apply_symm_apply]
            exact hW₀.2 (embB (glPart 0 Y)) (e w) hw
          have hzero : TensorProduct.map A.gradeInv (0 : B.carrier →ₗ[ℂ] B.carrier) = 0 :=
            TensorProduct.ext' fun _ _ => by simp
          rw [he_embB, glPart_idem, glPart_other (by decide : (1 : ZMod 2) ≠ 0), map_zero,
              hzero, LinearMap.zero_apply, add_zero] at hmem
          exact hmem
        have hW_actB1 : ∀ (Y : gl (m (Fin.last k)) (n (Fin.last k))), ∀ w ∈ W,
            TensorProduct.map A.gradeInv (B.act (glPart 1 Y)) w ∈ W := by
          intro Y w hw
          have hmem : e.symm ((outerTensor L).act (embB (glPart 1 Y)) (e w)) ∈ W := by
            change e _ ∈ W₀; rw [LinearEquiv.apply_symm_apply]
            exact hW₀.2 (embB (glPart 1 Y)) (e w) hw
          have hzero : TensorProduct.map (LinearMap.id : A.carrier →ₗ[ℂ] A.carrier)
              (0 : B.carrier →ₗ[ℂ] B.carrier) = 0 :=
            TensorProduct.ext' fun _ _ => by simp
          rw [he_embB, glPart_other (by decide : (0 : ZMod 2) ≠ 1), glPart_idem, map_zero,
              hzero, LinearMap.zero_apply, zero_add] at hmem
          exact hmem
        -- Step 1: Pick a nonzero homogeneous w in W
        obtain ⟨w_raw, hw_raw, hw_raw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
        let σAB : TensorProduct ℂ A.carrier B.carrier →ₗ[ℂ] TensorProduct ℂ A.carrier B.carrier :=
          TensorProduct.map A.gradeInv B.gradeInv
        have hσAB_inv : ∀ x, σAB (σAB x) = x := by
          intro x
          have : σAB.comp σAB = LinearMap.id := by
            rw [← TensorProduct.map_comp, A.gradeInv_comp, B.gradeInv_comp, TensorProduct.map_id]
          exact LinearMap.ext_iff.mp this x
        have hw_hom_ex : ∃ (w : TensorProduct ℂ A.carrier B.carrier) (sw : ℂ),
            (sw = 1 ∨ sw = -1) ∧ w ∈ W ∧ w ≠ 0 ∧ σAB w = sw • w := by
          let x₀ := (2 : ℂ)⁻¹ • (w_raw + σAB w_raw)
          let x₁ := (2 : ℂ)⁻¹ • (w_raw - σAB w_raw)
          have hsum : x₀ + x₁ = w_raw := by
            dsimp only [x₀, x₁]; rw [← smul_add]
            have : (w_raw + σAB w_raw) + (w_raw - σAB w_raw) = (2 : ℂ) • w_raw := by
              rw [two_smul]; abel
            rw [this, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
          by_cases h0 : x₀ ≠ 0
          · refine ⟨x₀, 1, Or.inl rfl, W.smul_mem _ (W.add_mem hw_raw (hW_gr _ hw_raw)), h0, ?_⟩
            dsimp only [x₀]; rw [one_smul, map_smul, map_add, hσAB_inv, add_comm]
          · push Not at h0
            have h1 : x₁ ≠ 0 := fun h1 => hw_raw_ne (by rw [← hsum, h0, h1, add_zero])
            refine ⟨x₁, -1, Or.inr rfl, W.smul_mem _ (W.sub_mem hw_raw (hW_gr _ hw_raw)), h1, ?_⟩
            dsimp only [x₁]; rw [neg_one_smul, map_smul, map_sub, hσAB_inv, ← smul_neg, neg_sub]
        obtain ⟨w, sw, hsw, hwW, hw_ne, hw_gr⟩ := hw_hom_ex
        -- Step 2: Expand w along a homogeneous basis b of B
        obtain ⟨ι, b, hb_hom⟩ := exists_homogeneous_basis B.gradeInv B.gradeInv_comp
        have hb_sign : ∀ r : ι, ∃ t : ℂ, (t = 1 ∨ t = -1) ∧ B.gradeInv (b r) = t • b r := by
          intro r; rcases hb_hom r with h1 | h2
          · exact ⟨1, Or.inl rfl, by simpa using h1⟩
          · exact ⟨-1, Or.inr rfl, by simpa using h2⟩
        choose t ht hb_gr using hb_sign
        obtain ⟨S, hw_eq⟩ := tensor_eq_sum_coord b w
        have hcoord_ne : ∃ r₀ ∈ S, tensorCoord b r₀ w ≠ 0 := by
          by_contra hall; push Not at hall
          apply hw_ne; rw [hw_eq]
          exact Finset.sum_eq_zero fun r hr => by rw [hall r hr, TensorProduct.zero_tmul]
        obtain ⟨r₀, hr₀S, hr₀_ne⟩ := hcoord_ne
        -- Every coordinate tensorCoord b r w is homogeneous in A
        have hcoord_hom : ∀ r ∈ S, A.gradeInv (tensorCoord b r w) = (sw * t r) • tensorCoord b r w := by
          intro r hr
          have h1 : tensorCoord b r (σAB w) = sw • tensorCoord b r w := by
            rw [hw_gr, map_smul]
          have h2 : tensorCoord b r (σAB w) = t r • A.gradeInv (tensorCoord b r w) := by
            conv_lhs => rw [hw_eq]
            rw [map_sum, map_sum]
            rw [Finset.sum_eq_single r]
            · simp [σAB, hb_gr r, tensorCoord_tmul, Module.Basis.coord_apply]
            · intro j _ hjr
              simp [σAB, hb_gr j, tensorCoord_tmul, Module.Basis.coord_apply, hjr]
            · intro h; exact absurd hr h
          have ht2 : t r * t r = 1 := by rcases ht r with h | h <;> rw [h] <;> norm_num
          calc A.gradeInv (tensorCoord b r w)
              = (t r * t r) • A.gradeInv (tensorCoord b r w) := by rw [ht2, one_smul]
            _ = t r • (t r • A.gradeInv (tensorCoord b r w)) := by rw [mul_smul]
            _ = t r • (sw • tensorCoord b r w) := by rw [← h2, h1]
            _ = (sw * t r) • tensorCoord b r w := by rw [smul_smul, mul_comm]
        -- Step 3: Find an operator T in Op(W) mapping tensorCoord b r₀ w to vA
        let Op : Submodule ℂ (A.carrier →ₗ[ℂ] A.carrier) :=
          { carrier := { T | ∀ x ∈ W, TensorProduct.map T LinearMap.id x ∈ W }
            add_mem' := fun {T₁ T₂} h1 h2 x hx => by
              rw [TensorProduct.map_add_left]; exact W.add_mem (h1 x hx) (h2 x hx)
            zero_mem' := fun x _ => by simp
            smul_mem' := fun c T hT x hx => by
              rw [TensorProduct.map_smul_left]; exact W.smul_mem c (hT x hx) }
        have hOp_id : LinearMap.id ∈ Op := fun x hx => by simpa using hx
        have hOp_act : ∀ X : DirectSumGL m' n', ∀ T ∈ Op, (A.act X).comp T ∈ Op := by
          intro X T hT x hx
          have h1 := hW_actA X _ (hT x hx)
          rwa [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.id_comp] at h1
        let u₀ : A.carrier := tensorCoord b r₀ w
        -- Define inductively the subspace U = span of homogeneous words in A.act applied to u₀
        let homWords : ℕ → Submodule ℂ A.carrier := Nat.rec
          (Submodule.span ℂ {u₀})
          (fun _ prev => prev ⊔ ⨆ (p : ZMod 2) (X : DirectSumGL m' n'), prev.map (A.act (dsPart p X)))
        have hU_sub_Op : ∀ d : ℕ, ∀ u ∈ homWords d, ∃ T ∈ Op, T u₀ = u := by
          intro d
          induction d with
          | zero =>
            intro u hu
            change u ∈ Submodule.span ℂ {u₀} at hu
            rw [Submodule.mem_span_singleton] at hu
            rcases hu with ⟨c, rfl⟩
            exact ⟨c • LinearMap.id, Op.smul_mem c hOp_id, by simp⟩
          | succ d ihd =>
            have hle : homWords (d + 1) ≤
                { carrier := { u | ∃ T ∈ Op, T u₀ = u }
                  add_mem' := fun ⟨T₁, h1, e1⟩ ⟨T₂, h2, e2⟩ =>
                    ⟨T₁ + T₂, Op.add_mem h1 h2, by simp [e1, e2]⟩
                  zero_mem' := ⟨0, Op.zero_mem, rfl⟩
                  smul_mem' := fun c _ ⟨T, hT, eT⟩ =>
                    ⟨c • T, Op.smul_mem c hT, by simp [eT]⟩ } := by
              simp only [homWords, sup_le_iff, iSup_le_iff]
              refine ⟨ihd, fun p X u hu => ?_⟩
              rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
              obtain ⟨T, hT, rfl⟩ := ihd x hx
              exact ⟨(A.act (dsPart p X)).comp T, hOp_act (dsPart p X) T hT, rfl⟩
            exact fun u hu => hle hu
        have hU_gr : ∀ d : ℕ, ∀ u ∈ homWords d, A.gradeInv u ∈ homWords d := by
          intro d
          induction d with
          | zero =>
            intro u hu
            change u ∈ Submodule.span ℂ {u₀} at hu
            change A.gradeInv u ∈ Submodule.span ℂ {u₀}
            rw [Submodule.mem_span_singleton] at hu ⊢
            rcases hu with ⟨c, rfl⟩
            rw [map_smul, hcoord_hom r₀ hr₀S, smul_smul]
            exact ⟨c * (sw * t r₀), rfl⟩
          | succ d ihd =>
            have hle : (homWords (d + 1)).map A.gradeInv ≤ homWords (d + 1) := by
              simp only [homWords, Submodule.map_sup, Submodule.map_iSup, sup_le_iff, iSup_le_iff]
              refine ⟨?_, ?_⟩
              · intro u hu
                rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
                exact Submodule.mem_sup_left (ihd x hx)
              · intro p X u hu
                rcases Submodule.mem_map.mp hu with ⟨y, hy, rfl⟩
                rcases Submodule.mem_map.mp hy with ⟨x, hx, rfl⟩
                fin_cases p
                · have hcomm : A.gradeInv (A.act (dsPart 0 X) x) =
                      A.act (dsPart 0 X) (A.gradeInv x) :=
                    (LinearMap.ext_iff.mp (A.act_even_comm X) x).symm
                  change A.gradeInv (A.act (dsPart 0 X) x) ∈ _
                  rw [hcomm]
                  apply Submodule.mem_sup_right
                  refine Submodule.mem_iSup_of_mem (0 : ZMod 2) ?_
                  refine Submodule.mem_iSup_of_mem X ?_
                  exact Submodule.mem_map_of_mem (ihd x hx)
                · have hanti : A.act (dsPart 1 X) (A.gradeInv x) =
                      -(A.gradeInv (A.act (dsPart 1 X) x)) :=
                    LinearMap.ext_iff.mp (A.act_odd_anticomm X) x
                  have hneg : A.gradeInv (A.act (dsPart 1 X) x) =
                      -(A.act (dsPart 1 X) (A.gradeInv x)) := by
                    rw [hanti, neg_neg]
                  change A.gradeInv (A.act (dsPart 1 X) x) ∈ _
                  rw [hneg]
                  apply Submodule.neg_mem
                  apply Submodule.mem_sup_right
                  refine Submodule.mem_iSup_of_mem (1 : ZMod 2) ?_
                  refine Submodule.mem_iSup_of_mem X ?_
                  exact Submodule.mem_map_of_mem (ihd x hx)
            exact fun u hu => hle (Submodule.mem_map_of_mem hu)
        let U : Submodule ℂ A.carrier := ⨆ d : ℕ, homWords d
        have hU_dir : Directed (· ≤ ·) homWords :=
          (monotone_nat_of_le_succ fun d => le_sup_left).directed_le
        have hU_sub : IsSuperSubmodule A U := by
          constructor
          · intro u hu
            rw [Submodule.mem_iSup_of_directed _ hU_dir] at hu ⊢
            rcases hu with ⟨d, hd⟩
            exact ⟨d, hU_gr d u hd⟩
          · intro X u hu
            rw [Submodule.mem_iSup_of_directed _ hU_dir] at hu ⊢
            rcases hu with ⟨d, hd⟩
            refine ⟨d + 1, ?_⟩
            rw [← dsPart_zero_add_one X, map_add, LinearMap.add_apply]
            apply Submodule.add_mem
            · apply Submodule.mem_sup_right
              refine Submodule.mem_iSup_of_mem (0 : ZMod 2) ?_
              refine Submodule.mem_iSup_of_mem X ?_
              exact Submodule.mem_map_of_mem hd
            · apply Submodule.mem_sup_right
              refine Submodule.mem_iSup_of_mem (1 : ZMod 2) ?_
              refine Submodule.mem_iSup_of_mem X ?_
              exact Submodule.mem_map_of_mem hd
        have hU_top : U = ⊤ := by
          refine (hA_irr.2 U hU_sub).resolve_left fun hbot => ?_
          have hu0_mem : u₀ ∈ U :=
            Submodule.mem_iSup_of_mem 0 (Submodule.subset_span (Set.mem_singleton u₀))
          rw [hbot, Submodule.mem_bot] at hu0_mem
          exact hr₀_ne hu0_mem
        have hvA_U : vA ∈ U := by rw [hU_top]; trivial
        rw [Submodule.mem_iSup_of_directed _ hU_dir] at hvA_U
        obtain ⟨d₀, hd₀⟩ := hvA_U
        obtain ⟨T, hT_Op, hT_eq⟩ := hU_sub_Op d₀ vA hd₀
        -- Step 4: Apply T ⊗ id to w and project to the dsWeight lam' weight space of A!
        let w' : TensorProduct ℂ A.carrier B.carrier := TensorProduct.map T LinearMap.id w
        have hw'_W : w' ∈ W := hT_Op w hwW
        have hw'_eq : w' = ∑ r ∈ S, TensorProduct.tmul ℂ (T (tensorCoord b r w)) (b r) := by
          dsimp only [w']
          conv_lhs => rw [hw_eq]
          rw [map_sum]
          apply Finset.sum_congr rfl; intro r _
          simp
        -- Write each T (tensorCoord b r w) as a finite sum of A-weight vectors
        have hA_ss : ∀ u : A.carrier, ∃ (Su : Finset (dsCartan m' n' →ₗ[ℂ] ℂ))
            (fu : (dsCartan m' n' →ₗ[ℂ] ℂ) → A.carrier),
            (∀ mu ∈ Su, fu mu ∈ weightSpace (dsCartan m' n') A mu) ∧ u = ∑ mu ∈ Su, fu mu := by
          intro u
          have hu : u ∈ ⨆ (mu : dsCartan m' n' →ₗ[ℂ] ℂ) (_ : True),
              weightSpace (dsCartan m' n') A mu := by
            have htop : (⨆ (mu : dsCartan m' n' →ₗ[ℂ] ℂ) (_ : True),
                weightSpace (dsCartan m' n') A mu) = ⊤ := by
              have h1 : (⨆ (mu : dsCartan m' n' →ₗ[ℂ] ℂ) (_ : True),
                  weightSpace (dsCartan m' n') A mu) =
                  ⨆ (mu : dsCartan m' n' →ₗ[ℂ] ℂ), weightSpace (dsCartan m' n') A mu := by
                simp only [ciSup_unique]
              rw [h1]
              exact hA_O.2.1
            rw [htop]; trivial
          obtain ⟨Su, fu, hfu, hEq⟩ := exists_finset_sum_weight A hu
          exact ⟨Su, fu, fun mu hmu => (hfu mu hmu).2, hEq⟩
        classical
        choose Sr fr hfr_wt hfr_eq using fun r : ι => hA_ss (T (tensorCoord b r w))
        let Mset : Finset (dsCartan m' n' →ₗ[ℂ] ℂ) :=
          insert (dsWeight lam') (S.biUnion Sr)
        let g : (dsCartan m' n' →ₗ[ℂ] ℂ) → TensorProduct ℂ A.carrier B.carrier :=
          fun mu => ∑ r ∈ S, TensorProduct.tmul ℂ (if mu ∈ Sr r then fr r mu else 0) (b r)
        have hw'_sum : w' = ∑ mu ∈ Mset, g mu := by
          rw [hw'_eq]
          trans ∑ r ∈ S, ∑ mu ∈ Mset, TensorProduct.tmul ℂ (if mu ∈ Sr r then fr r mu else 0) (b r)
          · apply Finset.sum_congr rfl; intro r hr
            rw [hfr_eq r, TensorProduct.sum_tmul]
            have hpush : ∀ mu, TensorProduct.tmul ℂ (if mu ∈ Sr r then fr r mu else 0) (b r) =
                if mu ∈ Sr r then TensorProduct.tmul ℂ (fr r mu) (b r) else 0 := fun mu => by
              split_ifs <;> simp
            simp_rw [hpush]
            symm
            rw [← Finset.sum_filter]
            have hsub : Sr r ⊆ Mset :=
              (Finset.subset_biUnion_of_mem Sr hr).trans (Finset.subset_insert _ _)
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext mu; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hsub h, h⟩⟩
          · rw [Finset.sum_comm]
        -- Auxiliary DirectSumSuperMod on A ⊗ B (acting only on A) to apply mem_weightSpace_of_sum_mem
        let ABmod : DirectSumSuperMod m' n' :=
          { carrier := TensorProduct ℂ A.carrier B.carrier
            addCommGroup := inferInstance
            module := inferInstance
            gradeInv := TensorProduct.map A.gradeInv LinearMap.id
            gradeInv_comp := by
              rw [← TensorProduct.map_comp, A.gradeInv_comp, LinearMap.id_comp, TensorProduct.map_id]
            act :=
              { toFun := fun X => TensorProduct.map (A.act X) LinearMap.id
                map_add' := fun X Y => by rw [map_add, TensorProduct.map_add_left]
                map_smul' := fun c X => by rw [map_smul, TensorProduct.map_smul_left]; rfl }
            act_even_comm := fun X => by
              simp only [LinearMap.coe_mk, AddHom.coe_mk, ← TensorProduct.map_comp,
                LinearMap.id_comp, A.act_even_comm X]
            act_odd_anticomm := fun X => by
              apply TensorProduct.ext'; intro a y
              simp only [LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.coe_mk,
                AddHom.coe_mk, TensorProduct.map_tmul, LinearMap.id_apply, ← TensorProduct.neg_tmul]
              congr 1
              exact LinearMap.ext_iff.mp (A.act_odd_anticomm X) a
            act_bracket := fun X Y => by
              apply TensorProduct.ext'; intro a y
              simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply,
                LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_tmul, LinearMap.id_apply,
                ← TensorProduct.add_tmul, ← TensorProduct.sub_tmul]
              congr 1
              exact LinearMap.ext_iff.mp (A.act_bracket X Y) a }
        have hg_wt : ∀ mu ∈ Mset, g mu ∈ weightSpace (dsCartan m' n') ABmod mu := by
          intro mu _ H
          dsimp only [g, ABmod]
          rw [map_sum, Finset.smul_sum]
          apply Finset.sum_congr rfl; intro r _
          simp only [LinearMap.coe_mk, AddHom.coe_mk, TensorProduct.map_tmul, LinearMap.id_apply]
          split_ifs with hmr
          · rw [hfr_wt r mu hmr H, TensorProduct.smul_tmul']
          · simp
        have hW_cartan : ∀ H : dsCartan m' n', ∀ x ∈ W, ABmod.act H.1 x ∈ W :=
          fun H x hx => hW_actA H.1 x hx
        have hg_top_W : g (dsWeight lam') ∈ W :=
          mem_weightSpace_of_sum_mem ABmod W hW_cartan Mset g hg_wt (hw'_sum ▸ hw'_W)
            (dsWeight lam') (Finset.mem_insert_self _ _)
        -- Identify each coefficient in g (dsWeight lam') as c r • vA, with c r₀ = 1
        have hcoeff_span : ∀ r ∈ S, ∃ c : ℂ,
            (if dsWeight lam' ∈ Sr r then fr r (dsWeight lam') else 0) = c • vA := by
          intro r _
          by_cases hmem : dsWeight lam' ∈ Sr r
          · have hw' : fr r (dsWeight lam') ∈ Submodule.span ℂ {vA} := by
              rw [← hA_top_wt]; exact hfr_wt r (dsWeight lam') hmem
            rw [Submodule.mem_span_singleton] at hw'
            rcases hw' with ⟨c, hc⟩
            exact ⟨c, by rw [if_pos hmem, hc]⟩
          · exact ⟨0, by rw [if_neg hmem, zero_smul]⟩
        choose coeff hcoeff using fun r : S => hcoeff_span r.1 r.2
        -- Check coeff r₀ = 1!
        have hr₀_coeff : coeff ⟨r₀, hr₀S⟩ = 1 := by
          have heq0 : vA = ∑ mu ∈ Sr r₀, fr r₀ mu := by
            rw [← hfr_eq r₀, hT_eq]
          have hsum0 : ∑ mu ∈ insert (dsWeight lam') (Sr r₀),
              (if mu = dsWeight lam' then
                (if dsWeight lam' ∈ Sr r₀ then fr r₀ (dsWeight lam') else 0) - vA
              else fr r₀ mu) = 0 := by
            by_cases hmem : dsWeight lam' ∈ Sr r₀
            · rw [Finset.insert_eq_of_mem hmem]
              have hsplit := Finset.add_sum_erase (Sr r₀) (fun mu =>
                if mu = dsWeight lam' then
                  (if dsWeight lam' ∈ Sr r₀ then fr r₀ (dsWeight lam') else 0) - vA
                else fr r₀ mu) hmem
              rw [← hsplit, if_pos rfl, if_pos hmem]
              have hrest : ∑ mu ∈ (Sr r₀).erase (dsWeight lam'),
                  (if mu = dsWeight lam' then fr r₀ (dsWeight lam') - vA else fr r₀ mu) =
                  ∑ mu ∈ (Sr r₀).erase (dsWeight lam'), fr r₀ mu := by
                apply Finset.sum_congr rfl; intro mu hmu
                rw [if_neg (Finset.ne_of_mem_erase hmu)]
              rw [hrest]
              have := Finset.add_sum_erase (Sr r₀) (fr r₀) hmem
              rw [← heq0] at this
              calc (fr r₀ (dsWeight lam') - vA) + ∑ mu ∈ (Sr r₀).erase (dsWeight lam'), fr r₀ mu
                  = (fr r₀ (dsWeight lam') + ∑ mu ∈ (Sr r₀).erase (dsWeight lam'), fr r₀ mu) - vA := by abel
                _ = vA - vA := by rw [this]
                _ = 0 := sub_self vA
            · rw [Finset.sum_insert hmem, if_pos rfl, if_neg hmem, zero_sub]
              have hrest : ∑ mu ∈ Sr r₀,
                  (if mu = dsWeight lam' then -vA else fr r₀ mu) = ∑ mu ∈ Sr r₀, fr r₀ mu := by
                apply Finset.sum_congr rfl; intro mu hmu
                rw [if_neg (fun h => hmem (by rwa [← h]))]
              rw [hrest, ← heq0, neg_add_cancel]
          have hws0 : ∀ mu ∈ insert (dsWeight lam') (Sr r₀),
              (if mu = dsWeight lam' then
                (if dsWeight lam' ∈ Sr r₀ then fr r₀ (dsWeight lam') else 0) - vA
              else fr r₀ mu) ∈ weightSpace (dsCartan m' n') A mu := by
            intro mu hmu
            split_ifs with h1 h2
            · subst h1
              exact (weightSpace _ A _).sub_mem (hfr_wt r₀ _ h2) hvA_wt
            · subst h1
              exact (weightSpace _ A _).sub_mem (weightSpace _ A _).zero_mem hvA_wt
            · rcases Finset.mem_insert.mp hmu with rfl | hmem
              · exact absurd rfl h1
              · exact hfr_wt r₀ mu hmem
          have h0 := weightSpace_sum_eq_zero A _ _ hws0 hsum0 (dsWeight lam')
            (Finset.mem_insert_self _ _)
          rw [if_pos rfl, sub_eq_zero] at h0
          have hc := hcoeff ⟨r₀, hr₀S⟩
          rw [h0] at hc
          have h1 : (1 - coeff ⟨r₀, hr₀S⟩) • vA = 0 := by
            rw [sub_smul, one_smul, ← hc, sub_self]
          exact (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hvA_ne)).symm
        -- Thus vA ⊗ y ∈ W with y ≠ 0!
        let y : B.carrier := ∑ r ∈ S.attach, coeff r • b r.1
        have hy_ne : y ≠ 0 := by
          intro hy0
          have hcoord := congrArg (b.coord r₀) hy0
          rw [map_zero, map_sum] at hcoord
          rw [Finset.sum_eq_single ⟨r₀, hr₀S⟩] at hcoord
          · simp [Module.Basis.coord_apply, hr₀_coeff] at hcoord
          · intro r _ hne
            have hne' : r.1 ≠ r₀ := fun h => hne (Subtype.ext h)
            simp [Module.Basis.coord_apply, hne']
          · intro h; exact absurd (Finset.mem_attach S ⟨r₀, hr₀S⟩) h
        have hvAy_W : TensorProduct.tmul ℂ vA y ∈ W := by
          have heq : TensorProduct.tmul ℂ vA y = g (dsWeight lam') := by
            dsimp only [y, g]
            rw [TensorProduct.tmul_sum, ← Finset.sum_attach S]
            apply Finset.sum_congr rfl; intro r _
            rw [hcoeff r, TensorProduct.smul_tmul]
          rwa [heq]
        -- Step 5: K = { z : B | vA ⊗ z ∈ W } is a nonzero super-submodule of B, so K = ⊤
        let K : Submodule ℂ B.carrier :=
          { carrier := { z | TensorProduct.tmul ℂ vA z ∈ W }
            add_mem' := fun {z₁ z₂} ha hb => by
              change TensorProduct.tmul ℂ vA (z₁ + z₂) ∈ W
              rw [TensorProduct.tmul_add]; exact W.add_mem ha hb
            zero_mem' := by change TensorProduct.tmul ℂ vA 0 ∈ W; simp
            smul_mem' := fun c z hz => by
              change TensorProduct.tmul ℂ vA (c • z) ∈ W
              rw [TensorProduct.tmul_smul]; exact W.smul_mem c hz }
        have hsA2 : sA * sA = 1 := by rcases hsA with h | h <;> rw [h] <;> norm_num
        have hK_sub : IsSuperSubmodule B K := by
          constructor
          · intro z hz
            have h1 := hW_gr _ hz
            rw [TensorProduct.map_tmul, hvA_gr, ← TensorProduct.smul_tmul'] at h1
            have h2 := W.smul_mem sA h1
            rw [smul_smul, hsA2, one_smul] at h2
            exact h2
          · intro Y z hz
            rw [← glPart_zero_add_one Y, map_add, LinearMap.add_apply]
            apply K.add_mem
            · have h0 := hW_actB0 Y _ hz
              rw [TensorProduct.map_tmul, LinearMap.id_apply] at h0
              exact h0
            · have h1 := hW_actB1 Y _ hz
              rw [TensorProduct.map_tmul, hvA_gr, ← TensorProduct.smul_tmul'] at h1
              have h2 := W.smul_mem sA h1
              rw [smul_smul, hsA2, one_smul] at h2
              exact h2
        have hK_top : K = ⊤ :=
          (hB_irr.2 K hK_sub).resolve_left fun hbot =>
            hy_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hvAy_W))
        -- Step 6: For each basis element b r, J r = { u : A | u ⊗ b r ∈ W } = ⊤
        have hJ_top : ∀ r : ι, ∀ u : A.carrier, TensorProduct.tmul ℂ u (b r) ∈ W := by
          intro r
          let J : Submodule ℂ A.carrier :=
            { carrier := { u | TensorProduct.tmul ℂ u (b r) ∈ W }
              add_mem' := fun {u₁ u₂} ha hb => by
                change TensorProduct.tmul ℂ (u₁ + u₂) (b r) ∈ W
                rw [TensorProduct.add_tmul]; exact W.add_mem ha hb
              zero_mem' := by change TensorProduct.tmul ℂ 0 (b r) ∈ W; simp
              smul_mem' := fun c u hu => by
                change TensorProduct.tmul ℂ (c • u) (b r) ∈ W
                rw [← TensorProduct.smul_tmul']; exact W.smul_mem c hu }
          have htr2 : t r * t r = 1 := by rcases ht r with h | h <;> rw [h] <;> norm_num
          have hJ_sub : IsSuperSubmodule A J := by
            constructor
            · intro u hu
              have h1 := hW_gr _ hu
              rw [TensorProduct.map_tmul, hb_gr r, TensorProduct.tmul_smul] at h1
              have h2 := W.smul_mem (t r) h1
              rw [smul_smul, htr2, one_smul] at h2
              exact h2
            · intro X u hu
              have h1 := hW_actA X _ hu
              rw [TensorProduct.map_tmul, LinearMap.id_apply] at h1
              exact h1
          have hJ_ne : J ≠ ⊥ := fun hbot => by
            have hvA_J : vA ∈ J := by
              change b r ∈ K; rw [hK_top]; trivial
            rw [hbot, Submodule.mem_bot] at hvA_J
            exact hvA_ne hvA_J
          have hJt : J = ⊤ := (hA_irr.2 J hJ_sub).resolve_left hJ_ne
          intro u
          change u ∈ J; rw [hJt]; trivial
        -- Step 7: Therefore W = ⊤, hence W₀ = ⊤!
        have hW_top : W = ⊤ := by
          rw [eq_top_iff]
          intro x _
          obtain ⟨Sx, hxeq⟩ := tensor_eq_sum_coord b x
          rw [hxeq]
          exact W.sum_mem fun r _ => hJ_top r (tensorCoord b r x)
        rw [eq_top_iff]
        intro x _
        have hx : e.symm x ∈ W := by rw [hW_top]; trivial
        have hx' : e (e.symm x) ∈ W₀ := hx
        rwa [LinearEquiv.apply_symm_apply] at hx'
    -- Highest-weight and Category O for outerTensor L
    have hhw : IsHighestWeight (dsCartan m n) (dsUpper m n) (outerTensor L) (dsWeight lam) := by
      refine ⟨PiTensorProduct.tprod ℂ v, htot_props.1, ?_, htot_props.2.2.2.1, htot_props.2.2.2.2, ?_⟩
      · have hgrTot := htot_props.2.1
        rcases htot_props.2.2.1 with h1 | h2
        · left; rw [h1, one_smul] at hgrTot; exact hgrTot
        · right; rw [h2, neg_one_smul] at hgrTot; exact hgrTot
      · intro W hW hmem
        exact (hirr.2 W hW).resolve_left fun hbot =>
          htot_props.1 ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
    exact ⟨hirr, inCategoryO_of_highestWeight (outerTensor L) hhw, hhw⟩

/-! ## Section 8: Part 2 — Classification of Irreducible Objects in Category O -/

/-- Restrict a DirectSumSuperMod to its i-th summand gl(m i | n i). -/
private def restrictSummand {k : ℕ} {m n : Fin k → ℕ}
    (M : DirectSumSuperMod m n) (i : Fin k) : GLSuperMod (m i) (n i) where
  carrier := M.carrier
  addCommGroup := M.addCommGroup
  module := M.module
  gradeInv := M.gradeInv
  gradeInv_comp := M.gradeInv_comp
  act := M.act.comp (dsEmbed i)
  act_even_comm := fun A => by
    simp only [LinearMap.comp_apply, ← dsEmbed_part]
    exact M.act_even_comm (dsEmbed i A)
  act_odd_anticomm := fun A => by
    simp only [LinearMap.comp_apply, ← dsEmbed_part]
    exact M.act_odd_anticomm (dsEmbed i A)
  act_bracket := fun A B => by
    simp only [LinearMap.comp_apply, ← dsEmbed_bracket, ← dsEmbed_part]
    exact M.act_bracket (dsEmbed i A) (dsEmbed i B)

/-- Submodule of a supermodule as a supermodule in its own right. -/
private def subSuperMod {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M : SuperMod part bracket) (N : Submodule ℂ M.carrier) (hN : IsSuperSubmodule M N) :
    SuperMod part bracket where
  carrier := N
  addCommGroup := inferInstance
  module := inferInstance
  gradeInv := M.gradeInv.restrict fun x hx => hN.1 x hx
  gradeInv_comp := by ext x; exact gradeInv_invol M x.1
  act :=
    { toFun := fun X => (M.act X).restrict fun x hx => hN.2 X x hx
      map_add' := fun X Y => by ext x; simp
      map_smul' := fun c X => by ext x; simp }
  act_even_comm := fun X => by
    ext x; exact LinearMap.ext_iff.mp (M.act_even_comm X) x.1
  act_odd_anticomm := fun X => by
    ext x; exact LinearMap.ext_iff.mp (M.act_odd_anticomm X) x.1
  act_bracket := fun X Y => by
    ext x; exact LinearMap.ext_iff.mp (M.act_bracket X Y) x.1

/-- Quotient of a supermodule by a subsupermodule. -/
private def quotSuperMod {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M : SuperMod part bracket) (J : Submodule ℂ M.carrier) (hJ : IsSuperSubmodule M J) :
    SuperMod part bracket where
  carrier := M.carrier ⧸ J
  addCommGroup := inferInstance
  module := inferInstance
  gradeInv := Submodule.mapQ J J M.gradeInv fun x hx => hJ.1 x hx
  gradeInv_comp := by
    apply Submodule.linearMap_qext
    ext x
    simp [gradeInv_invol]
  act :=
    { toFun := fun X => Submodule.mapQ J J (M.act X) fun x hx => hJ.2 X x hx
      map_add' := fun X Y => by
        apply Submodule.linearMap_qext; ext x; simp
      map_smul' := fun c X => by
        apply Submodule.linearMap_qext; ext x; simp }
  act_even_comm := fun X => by
    apply Submodule.linearMap_qext; ext x
    simpa [LinearMap.comp_apply] using congrArg J.mkQ (LinearMap.ext_iff.mp (M.act_even_comm X) x)
  act_odd_anticomm := fun X => by
    apply Submodule.linearMap_qext; ext x
    have h := congrArg J.mkQ (LinearMap.ext_iff.mp (M.act_odd_anticomm X) x)
    simpa [LinearMap.comp_apply, map_neg] using h
  act_bracket := fun X Y => by
    apply Submodule.linearMap_qext; ext x
    have h := congrArg J.mkQ (LinearMap.ext_iff.mp (M.act_bracket X Y) x)
    simpa [LinearMap.comp_apply, map_add, map_sub] using h

/-- Parity-shift functor Pi on a supermodule (negates gradeInv). -/
private def parityShift {L : Type} [AddCommGroup L] [Module ℂ L]
    {part : ZMod 2 → L → L} {bracket : L → L → L}
    (M : SuperMod part bracket) : SuperMod part bracket where
  carrier := M.carrier
  addCommGroup := M.addCommGroup
  module := M.module
  gradeInv := -M.gradeInv
  gradeInv_comp := by ext x; simp [gradeInv_invol]
  act := M.act
  act_even_comm := fun X => by
    ext x; simp [LinearMap.ext_iff.mp (M.act_even_comm X) x]
  act_odd_anticomm := fun X => by
    ext x
    have h := LinearMap.ext_iff.mp (M.act_odd_anticomm X) x
    simp only [LinearMap.comp_apply, LinearMap.neg_apply] at h ⊢
    rw [map_neg, h, neg_neg]
  act_bracket := M.act_bracket

/-- Build an irreducible highest-weight gl(a|b)-supermodule of weight lam and desired parity sign
from any gl(a|b)-supermodule containing a nonzero homogeneous highest-weight vector of weight lam. -/
private lemma exists_irred_hw_from_vector {a b : ℕ}
    (M : GLSuperMod a b) (lam : glCartan a b →ₗ[ℂ] ℂ)
    {v : M.carrier} (hv_ne : v ≠ 0) (hv_gr : M.gradeInv v = v ∨ M.gradeInv v = -v)
    (hv_wt : v ∈ weightSpace (glCartan a b) M lam)
    (hv_up : ∀ A ∈ glUpper a b, M.act A v = 0)
    (sTarget : ℂ) (hsTarget : sTarget = 1 ∨ sTarget = -1) :
    ∃ (L : GLSuperMod a b) (vL : L.carrier),
      IsIrreducible L ∧
      InCategoryO (glCartan a b) (glUpper a b) L ∧
      IsHighestWeight (glCartan a b) (glUpper a b) L lam ∧
      vL ≠ 0 ∧ L.gradeInv vL = sTarget • vL ∧
      vL ∈ weightSpace (glCartan a b) L lam ∧
      (∀ A ∈ glUpper a b, L.act A vL = 0) := by
  let vds : (glToDS M).carrier := v
  let lamds := glWeightToDS lam
  have hv_wt_ds : vds ∈ weightSpace (dsCartan (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) (glToDS M) lamds := by
    rwa [glToDS_weightSpace]
  have hv_up_ds : ∀ X ∈ dsUpper (fun _ : Fin 1 => a) (fun _ : Fin 1 => b), (glToDS M).act X vds = 0 :=
    fun X hX => hv_up (X 0) (hX 0)
  let Nsub : Submodule ℂ M.carrier := hwCyclic (glToDS M) vds
  have hN_sub_ds : IsSuperSubmodule (glToDS M) Nsub :=
    hwCyclic_isSuperSubmodule (glToDS M) hv_gr hv_wt_ds hv_up_ds
  have hN_sub : IsSuperSubmodule M Nsub := (glToDS_isSuperSubmodule M Nsub).mp hN_sub_ds
  let N : GLSuperMod a b := subSuperMod M Nsub hN_sub
  let vN : N.carrier := ⟨v, hwCyclic_mem_self (glToDS M) vds⟩
  have hvN_gr : N.gradeInv vN = vN ∨ N.gradeInv vN = -vN := by
    rcases hv_gr with h1 | h2
    · left; exact Subtype.ext h1
    · right; exact Subtype.ext h2
  have hvN_wt : vN ∈ weightSpace (glCartan a b) N lam := fun H => Subtype.ext (hv_wt H)
  have hvN_up : ∀ A ∈ glUpper a b, N.act A vN = 0 := fun A hA => Subtype.ext (hv_up A hA)
  -- N is generated by vN: any super-submodule K of N containing vN equals ⊤
  have hN_gen : ∀ K : Submodule ℂ N.carrier, IsSuperSubmodule N K → vN ∈ K → K = ⊤ := by
    intro K hK hvK
    have hK_map : IsSuperSubmodule (glToDS M) (K.map Nsub.subtype) := by
      refine ⟨?_, ?_⟩
      · intro w hw
        rcases Submodule.mem_map.mp hw with ⟨x, hx, rfl⟩
        exact Submodule.mem_map_of_mem (hK.1 x hx)
      · intro X w hw
        rcases Submodule.mem_map.mp hw with ⟨x, hx, rfl⟩
        exact Submodule.mem_map_of_mem (hK.2 (X 0) x hx)
    have hfilt_le : ∀ d : ℕ, hwFilt (glToDS M) vds d ≤ (K.map Nsub.subtype : Submodule ℂ (glToDS M).carrier) := by
      intro d
      induction d with
      | zero =>
        change Submodule.span ℂ {vds} ≤ (K.map Nsub.subtype : Submodule ℂ (glToDS M).carrier)
        rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨vN, hvK, rfl⟩
      | succ d ih =>
        change hwFilt (glToDS M) vds d ⊔ _ ≤ (K.map Nsub.subtype : Submodule ℂ (glToDS M).carrier)
        refine sup_le ih (iSup_le fun i => iSup_le fun r => iSup_le fun s => iSup_le fun _ => ?_)
        intro w hw
        rcases Submodule.mem_map.mp hw with ⟨x, hx, rfl⟩
        exact hK_map.2 (dsSingle i r s) x (ih hx)
    have hN_le : Nsub ≤ K.map Nsub.subtype := iSup_le hfilt_le
    rw [eq_top_iff]
    intro x _
    have hx : x.1 ∈ K.map Nsub.subtype := hN_le x.2
    rcases Submodule.mem_map.mp hx with ⟨y, hy, hyx⟩
    have : y = x := Subtype.ext hyx
    rwa [← this]
  -- Sum J of all proper subsupermodules of N
  let J : Submodule ℂ N.carrier :=
    sSup { K : Submodule ℂ N.carrier | IsSuperSubmodule N K ∧ K ≠ ⊤ }
  have hJ_sub : IsSuperSubmodule N J := by
    constructor
    · have hle : J.map N.gradeInv ≤ J := by
        rw [Submodule.map_le_iff_le_comap]
        exact sSup_le fun K hK => fun x hx => le_sSup hK (hK.1.1 x hx)
      exact fun x hx => hle (Submodule.mem_map_of_mem hx)
    · intro A
      have hle : J.map (N.act A) ≤ J := by
        rw [Submodule.map_le_iff_le_comap]
        exact sSup_le fun K hK => fun x hx => le_sSup hK (hK.1.2 A x hx)
      exact fun x hx => hle (Submodule.mem_map_of_mem hx)
  -- Every proper super-submodule K of N maps into lowerWeightSpan (glToDS M) lamds
  have hK_lower : ∀ K : Submodule ℂ N.carrier, IsSuperSubmodule N K → K ≠ ⊤ →
      (K.map Nsub.subtype : Submodule ℂ (glToDS M).carrier) ≤ lowerWeightSpan (glToDS M) lamds := by
    intro K hK hK_ne w hw
    rcases Submodule.mem_map.mp hw with ⟨x, hxK, rfl⟩
    let Kds : Submodule ℂ (glToDS M).carrier := K.map Nsub.subtype
    have hxN : (x.1 : (glToDS M).carrier) ∈
        (Submodule.span ℂ ({vds} : Set (glToDS M).carrier) ⊔ lowerWeightSpan (glToDS M) lamds) :=
      hwCyclic_le_weights (glToDS M) hv_wt_ds x.2
    rcases (Submodule.mem_sup (p := Submodule.span ℂ ({vds} : Set (glToDS M).carrier))).mp hxN with
      ⟨u, hu, y, hy, hxy⟩
    rcases (Submodule.mem_span_singleton (R := ℂ)).mp hu with ⟨c, rfl⟩
    obtain ⟨S, f, hf, rfl⟩ := exists_finset_sum_weight (glToDS M) hy
    classical
    have hnot : lamds ∉ S := fun h => lt_irrefl _ (hf lamds h).1
    have hK_map_cart : ∀ H : dsCartan (fun _ : Fin 1 => a) (fun _ : Fin 1 => b),
        ∀ z ∈ Kds, (glToDS M).act H.1 z ∈ Kds := by
      intro H z hz
      rcases Submodule.mem_map.mp hz with ⟨q, hq, rfl⟩
      exact Submodule.mem_map_of_mem (hK.2 (H.1 0) q hq)
    let gfun : (dsCartan (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) →ₗ[ℂ] ℂ) → (glToDS M).carrier :=
      fun mu => if mu = lamds then c • vds else f mu
    have hsum_mem : ∑ mu ∈ insert lamds S, gfun mu ∈ Kds := by
      rw [Finset.sum_insert hnot]
      have h0 : gfun lamds = c • vds := if_pos rfl
      have hrest : ∑ mu ∈ S, gfun mu = ∑ mu ∈ S, f mu :=
        Finset.sum_congr rfl fun mu hmu => if_neg fun h => hnot (by rwa [← h])
      rw [h0, hrest, hxy]
      exact ⟨x, hxK, rfl⟩
    have hws : ∀ mu ∈ insert lamds S, gfun mu ∈ weightSpace _ (glToDS M) mu := by
      intro mu hmu
      rcases Finset.mem_insert.mp hmu with rfl | hmem
      · show gfun lamds ∈ _; dsimp only [gfun]; rw [if_pos rfl]
        exact (weightSpace _ (glToDS M) _).smul_mem c hv_wt_ds
      · show gfun mu ∈ _; dsimp only [gfun]; rw [if_neg (fun h => hnot (by rwa [← h]))]
        exact (hf mu hmem).2
    have hcv_mem : c • vds ∈ Kds := by
      have h1 := mem_weightSpace_of_sum_mem (glToDS M) Kds hK_map_cart
        (insert lamds S) gfun hws hsum_mem lamds (Finset.mem_insert_self _ _)
      have h0 : gfun lamds = c • vds := if_pos rfl
      rwa [h0] at h1
    have hc0 : c = 0 := by
      by_contra hcnz
      have hv_mem : vds ∈ Kds := by
        have h1 := Kds.smul_mem c⁻¹ hcv_mem
        rwa [smul_smul, inv_mul_cancel₀ hcnz, one_smul] at h1
      rcases Submodule.mem_map.mp hv_mem with ⟨q, hq, hqv⟩
      have hqvN : q = vN := Subtype.ext hqv
      exact hK_ne (hN_gen K hK (hqvN ▸ hq))
    change (x.1 : (glToDS M).carrier) ∈ lowerWeightSpan (glToDS M) lamds
    rw [← hxy, hc0, zero_smul, zero_add]
    exact hy
  have hJ_lower : (J.map Nsub.subtype : Submodule ℂ (glToDS M).carrier) ≤ lowerWeightSpan (glToDS M) lamds := by
    intro w hw
    rcases Submodule.mem_map.mp hw with ⟨x, hxJ, rfl⟩
    have hle : J ≤ (lowerWeightSpan (glToDS M) lamds : Submodule ℂ M.carrier).comap Nsub.subtype :=
      sSup_le fun K ⟨hK, hKne⟩ => fun q hq => hK_lower K hK hKne ⟨q, hq, rfl⟩
    exact hle hxJ
  have hvN_not_J : vN ∉ J := by
    intro hvJ
    have hv_low : vds ∈ lowerWeightSpan (glToDS M) lamds := hJ_lower ⟨vN, hvJ, rfl⟩
    obtain ⟨S, f, hf, hEq⟩ := exists_finset_sum_weight (glToDS M) hv_low
    classical
    have hnot : lamds ∉ S := fun h => lt_irrefl _ (hf lamds h).1
    let gfun : (dsCartan (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) →ₗ[ℂ] ℂ) → (glToDS M).carrier :=
      fun mu => if mu = lamds then -vds else f mu
    have hsum0 : ∑ mu ∈ insert lamds S, gfun mu = 0 := by
      rw [Finset.sum_insert hnot]
      have h0 : gfun lamds = -vds := if_pos rfl
      have hrest : ∑ mu ∈ S, gfun mu = ∑ mu ∈ S, f mu :=
        Finset.sum_congr rfl fun mu hmu => if_neg fun h => hnot (by rwa [← h])
      rw [h0, hrest, ← hEq, neg_add_cancel]
    have hws : ∀ mu ∈ insert lamds S, gfun mu ∈ weightSpace _ (glToDS M) mu := by
      intro mu hmu
      rcases Finset.mem_insert.mp hmu with rfl | hmem
      · show gfun lamds ∈ _; dsimp only [gfun]; rw [if_pos rfl]
        exact (weightSpace _ (glToDS M) _).neg_mem hv_wt_ds
      · show gfun mu ∈ _; dsimp only [gfun]; rw [if_neg (fun h => hnot (by rwa [← h]))]
        exact (hf mu hmem).2
    have h0 := weightSpace_sum_eq_zero (glToDS M) _ gfun hws hsum0 lamds (Finset.mem_insert_self _ _)
    have h1 : gfun lamds = -vds := if_pos rfl
    rw [h1] at h0
    exact hv_ne (neg_eq_zero.mp h0)
  -- Quotient supermodule Q = N ⧸ J
  let Q : GLSuperMod a b := quotSuperMod N J hJ_sub
  let vQ : Q.carrier := J.mkQ vN
  have hvQ_ne : vQ ≠ 0 := by
    intro h0; exact hvN_not_J ((Submodule.Quotient.mk_eq_zero J).mp h0)
  have hQ_irr : IsIrreducible Q := by
    refine ⟨⟨vQ, 0, hvQ_ne⟩, fun W hW => ?_⟩
    let W' : Submodule ℂ N.carrier := W.comap J.mkQ
    have hW'_sub : IsSuperSubmodule N W' := by
      constructor
      · intro x hx
        change Q.gradeInv (J.mkQ x) ∈ W
        exact hW.1 (J.mkQ x) hx
      · intro A x hx
        change Q.act A (J.mkQ x) ∈ W
        exact hW.2 A (J.mkQ x) hx
    by_cases htop : W' = ⊤
    · right
      rw [eq_top_iff]; intro y _
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J y
      have hx : x ∈ W' := by rw [htop]; trivial
      exact hx
    · left
      have hle : W' ≤ J := le_sSup ⟨hW'_sub, htop⟩
      rw [eq_bot_iff]; intro y hy
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective J y
      have hx : x ∈ J := hle hy
      exact (Submodule.mem_bot ℂ).mpr ((Submodule.Quotient.mk_eq_zero J).mpr hx)
  have hvQ_wt : vQ ∈ weightSpace (glCartan a b) Q lam := fun H => by
    change J.mkQ (N.act H.1 vN) = lam H • J.mkQ vN
    rw [hvN_wt H, map_smul]
  have hvQ_up : ∀ A ∈ glUpper a b, Q.act A vQ = 0 := fun A hA => by
    change J.mkQ (N.act A vN) = 0
    rw [hvN_up A hA, map_zero]
  have hvQ_gr : Q.gradeInv vQ = vQ ∨ Q.gradeInv vQ = -vQ := by
    rcases hvN_gr with h1 | h2
    · left; change J.mkQ (N.gradeInv vN) = J.mkQ vN; rw [h1]
    · right; change J.mkQ (N.gradeInv vN) = -J.mkQ vN; rw [h2, map_neg]
  -- Extract actual parity sign sQ of vQ, and parity-shift if sQ ≠ sTarget
  have hsQ_ex : ∃ sQ : ℂ, (sQ = 1 ∨ sQ = -1) ∧ Q.gradeInv vQ = sQ • vQ := by
    rcases hvQ_gr with h1 | h2
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h2⟩
  obtain ⟨sQ, hsQ, hvQ_sQ⟩ := hsQ_ex
  by_cases hsame : sQ = sTarget
  · have hQ_hw : IsHighestWeight (glCartan a b) (glUpper a b) Q lam :=
      ⟨vQ, hvQ_ne, hvQ_gr, hvQ_wt, hvQ_up, fun W hW hmem =>
        (hQ_irr.2 W hW).resolve_left fun hbot => hvQ_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))⟩
    exact ⟨Q, vQ, hQ_irr, gl_inCategoryO_of_highestWeight Q hQ_hw, hQ_hw,
      hvQ_ne, hsame ▸ hvQ_sQ, hvQ_wt, hvQ_up⟩
  · have hneg : -sQ = sTarget := by
      rcases hsQ with rfl | rfl <;> rcases hsTarget with rfl | rfl <;> simp_all
    let Q' : GLSuperMod a b := parityShift Q
    have hQ'_irr : IsIrreducible Q' := by
      refine ⟨hQ_irr.1, fun W hW => hQ_irr.2 W ⟨fun x hx => ?_, hW.2⟩⟩
      have := hW.1 x hx
      change -(Q.gradeInv x) ∈ W at this
      exact neg_neg (Q.gradeInv x) ▸ W.neg_mem this
    have hvQ'_gr : Q'.gradeInv vQ = sTarget • vQ := by
      change -(Q.gradeInv vQ) = sTarget • vQ
      rw [hvQ_sQ, ← neg_smul, hneg]
    have hvQ'_gr_or : Q'.gradeInv vQ = vQ ∨ Q'.gradeInv vQ = -vQ := by
      rcases hsTarget with rfl | rfl
      · left; simpa using hvQ'_gr
      · right; simpa using hvQ'_gr
    have hQ'_hw : IsHighestWeight (glCartan a b) (glUpper a b) Q' lam :=
      ⟨vQ, hvQ_ne, hvQ'_gr_or, hvQ_wt, hvQ_up, fun W hW hmem =>
        (hQ'_irr.2 W hW).resolve_left fun hbot => hvQ_ne ((Submodule.mem_bot ℂ).mp (hbot ▸ hmem))⟩
    exact ⟨Q', vQ, hQ'_irr, gl_inCategoryO_of_highestWeight Q' hQ'_hw, hQ'_hw,
      hvQ_ne, hvQ'_gr, hvQ_wt, hvQ_up⟩

/-- Part 2: Every irreducible object in BGG category O for a nonempty direct sum of gl(m_i|n_i)
is isomorphic to an outer super tensor product L(lam_1) ⊗ ... ⊗ L(lam_k). -/
private lemma categoryO_irred_classification {k : ℕ} (hk : 0 < k) (m n : Fin k → ℕ)
    (M : DirectSumSuperMod m n)
    (hO : InCategoryO (dsCartan m n) (dsUpper m n) M)
    (hirr : IsIrreducible M) :
    ∃ (lam : ∀ i : Fin k, glCartan (m i) (n i) →ₗ[ℂ] ℂ)
      (L : ∀ i : Fin k, GLSuperMod (m i) (n i)),
      (∀ i, IsIrreducible (L i) ∧
            InCategoryO (glCartan (m i) (n i)) (glUpper (m i) (n i)) (L i) ∧
            IsHighestWeight (glCartan (m i) (n i)) (glUpper (m i) (n i)) (L i) (lam i)) ∧
      Nonempty (SuperModIso M (outerTensor L)) := by
  obtain ⟨lamTot, v, hv_ne, hv_gr, hv_wt, hv_up⟩ :=
    exists_highestWeight_of_inCategoryO M hO hirr.1
  have hsM_ex : ∃ sM : ℂ, (sM = 1 ∨ sM = -1) ∧ M.gradeInv v = sM • v := by
    rcases hv_gr with h1 | h2
    · exact ⟨1, Or.inl rfl, by simpa using h1⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h2⟩
  obtain ⟨sM, hsM, hv_sM⟩ := hsM_ex
  -- Component weights lam i in h_i*
  let lam : ∀ i : Fin k, glCartan (m i) (n i) →ₗ[ℂ] ℂ := fun i =>
    { toFun := fun H => lamTot ⟨dsEmbed i H.1, dsEmbed_mem_cartan i H.2⟩
      map_add' := fun H₁ H₂ => by
        have heq : (⟨dsEmbed i (H₁ + H₂).1, dsEmbed_mem_cartan i (H₁ + H₂).2⟩ : dsCartan m n) =
            ⟨dsEmbed i H₁.1, dsEmbed_mem_cartan i H₁.2⟩ +
            ⟨dsEmbed i H₂.1, dsEmbed_mem_cartan i H₂.2⟩ := by
          apply Subtype.ext; exact map_add (dsEmbed i) H₁.1 H₂.1
        rw [heq, map_add]
      map_smul' := fun c H => by
        have heq : (⟨dsEmbed i (c • H).1, dsEmbed_mem_cartan i (c • H).2⟩ : dsCartan m n) =
            c • ⟨dsEmbed i H.1, dsEmbed_mem_cartan i H.2⟩ := by
          apply Subtype.ext; exact map_smul (dsEmbed i) c H.1
        rw [heq, map_smul]; rfl }
  have hlam_eq : dsWeight lam = lamTot := by
    ext H
    simp only [dsWeight, LinearMap.coe_mk, AddHom.coe_mk, lam]
    rw [← map_sum]
    congr 1
    apply Subtype.ext
    simpa [Submodule.coe_sum] using (ds_eq_sum_embed H.1).symm
  -- Target parity signs: sM on coordinate 0, 1 on all other coordinates
  let sTgt : Fin k → ℂ := fun i => if i.val = 0 then sM else 1
  have hsTgt : ∀ i : Fin k, sTgt i = 1 ∨ sTgt i = -1 := fun i => by
    dsimp only [sTgt]; split_ifs
    · exact hsM
    · exact Or.inl rfl
  have hprod_sTgt : ∏ i : Fin k, sTgt i = sM := by
    let i0 : Fin k := ⟨0, hk⟩
    rw [Finset.prod_eq_single i0]
    · simp [sTgt, i0]
    · intro i _ hi
      have hne : i.val ≠ 0 := fun h => hi (Fin.ext h)
      simp [sTgt, hne]
    · intro h; exact absurd (Finset.mem_univ i0) h
  -- Construct L i for each i : Fin k
  have hbuild : ∀ i : Fin k, ∃ (Li : GLSuperMod (m i) (n i)) (vi : Li.carrier),
      IsIrreducible Li ∧
      InCategoryO (glCartan (m i) (n i)) (glUpper (m i) (n i)) Li ∧
      IsHighestWeight (glCartan (m i) (n i)) (glUpper (m i) (n i)) Li (lam i) ∧
      vi ≠ 0 ∧ Li.gradeInv vi = sTgt i • vi ∧
      vi ∈ weightSpace (glCartan (m i) (n i)) Li (lam i) ∧
      (∀ A ∈ glUpper (m i) (n i), Li.act A vi = 0) := by
    intro i
    exact exists_irred_hw_from_vector (restrictSummand M i) (lam i)
      hv_ne hv_gr
      (fun H => hv_wt ⟨dsEmbed i H.1, dsEmbed_mem_cartan i H.2⟩)
      (fun A hA => hv_up (dsEmbed i A) (dsEmbed_mem_upper i hA))
      (sTgt i) (hsTgt i)
  choose L vL hL_irr hL_O hL_hw hvL_ne hvL_gr hvL_wt hvL_up using hbuild
  refine ⟨lam, L, fun i => ⟨hL_irr i, hL_O i, hL_hw i⟩, ?_⟩
  have hOT := outerTensor_irreducible_all m n lam L (fun i => ⟨hL_irr i, hL_hw i⟩)
  have hOT_v := outerTensor_tprod_hw lam L vL sTgt hsTgt hvL_ne hvL_gr hvL_wt hvL_up
  rw [hprod_sTgt, hlam_eq] at hOT_v
  exact superModIso_of_highestWeight M (outerTensor L) hirr hOT.1 hsM
    hv_ne hv_sM hv_wt hv_up
    hOT_v.1 hOT_v.2.1 hOT_v.2.2.2.1 hOT_v.2.2.2.2

end OMA.P_mo_233345

theorem OMA.solution : type_of% @OMA.S_mo_233345.main := by
  intro k hk m n
  exact ⟨fun lam L hL => OMA.P_mo_233345.outerTensor_irreducible_all m n lam L hL,
         fun M hO hirr => OMA.P_mo_233345.categoryO_irred_classification hk m n M hO hirr⟩
