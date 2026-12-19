import OMAStatements.S_mo_426398

open OMA.S_mo_426398

namespace OMA.P_mo_426398

/-! ### Part 1: Unipotent upper-triangular matrices and inverse invariance of OpenCell -/

lemma isUnipotentUpper_one (n : ℕ) : IsUnipotentUpper n (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i => by simp [Matrix.one_apply], fun i j h => ?_⟩
  simp [Matrix.one_apply, ne_of_gt h]

lemma isUnipotentUpper_mul {n : ℕ} {u v : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsUnipotentUpper n u) (hv : IsUnipotentUpper n v) :
    IsUnipotentUpper n (u * v) := by
  constructor
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hu.1 i, hv.1 i, mul_one]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hu.2 i k hlt, zero_mul]
      · rw [hv.2 k i hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro i j hji
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k i with hlt | hge
    · rw [hu.2 i k hlt, zero_mul]
    · rw [hv.2 k j (lt_of_lt_of_le hji hge), mul_zero]

lemma isUpperTriangular_of_isUnipotentUpper {n : ℕ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsUnipotentUpper n u) : u.BlockTriangular id := by
  intro i j h
  exact hu.2 i j h

lemma det_of_isUnipotentUpper {n : ℕ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsUnipotentUpper n u) : u.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (isUpperTriangular_of_isUnipotentUpper hu)]
  simp [hu.1]

lemma isUnipotentUpper_inv {n : ℕ} {u : Matrix (Fin n) (Fin n) ℝ}
    (hu : IsUnipotentUpper n u) : IsUnipotentUpper n u⁻¹ := by
  have hdet : IsUnit u.det := by rw [det_of_isUnipotentUpper hu]; exact isUnit_one
  have hmul : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv u hdet
  have hbelow : ∀ d : ℕ, ∀ i j : Fin n, n - 1 - i.1 = d → j < i → u⁻¹ i j = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro i j hd hji
      have h0 : (u * u⁻¹) i j = 0 := by rw [hmul, Matrix.one_apply_ne (ne_of_gt hji)]
      rw [Matrix.mul_apply] at h0
      have hsum : ∑ k : Fin n, u i k * u⁻¹ k j = u⁻¹ i j := by
        rw [Finset.sum_eq_single i]
        · rw [hu.1 i, one_mul]
        · intro k _ hki
          rcases lt_or_gt_of_ne hki with hlt | hgt
          · rw [hu.2 i k hlt, zero_mul]
          · have hklt : n - 1 - k.1 < d := by omega
            rw [ih (n - 1 - k.1) hklt k j rfl (lt_trans hji hgt), mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      linarith
  have hlt_zero : ∀ i j : Fin n, j < i → u⁻¹ i j = 0 := fun i j h => hbelow (n - 1 - i.1) i j rfl h
  refine ⟨fun i => ?_, hlt_zero⟩
  have h1 : (u * u⁻¹) i i = 1 := by rw [hmul, Matrix.one_apply_eq]
  rw [Matrix.mul_apply] at h1
  have hsum : ∑ k : Fin n, u i k * u⁻¹ k i = u⁻¹ i i := by
    rw [Finset.sum_eq_single i]
    · rw [hu.1 i, one_mul]
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hu.2 i k hlt, zero_mul]
      · rw [hlt_zero k i hgt, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  linarith

lemma inv_minorPoly_ne_zero {n k : ℕ} (hk : k < n) (hk1 : 1 ≤ k)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : IsUnipotentUpper n u)
    (hm : minorPoly n (n - k) (by omega) u ≠ 0) :
    minorPoly n k (Nat.le_of_lt hk) u⁻¹ ≠ 0 := by
  set m := n - k with hm_def
  have hdet : IsUnit u.det := by rw [det_of_isUnipotentUpper hu]; exact isUnit_one
  have hmul : u * u⁻¹ = 1 := Matrix.mul_nonsing_inv u hdet
  let e1 : Fin m ⊕ Fin k ≃ Fin n :=
    { toFun := fun x => match x with
        | Sum.inl i => ⟨k + i.1, by omega⟩
        | Sum.inr j => ⟨j.1, by omega⟩
      invFun := fun i => if h : i.1 < k then Sum.inr ⟨i.1, h⟩ else Sum.inl ⟨i.1 - k, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i =>
          have : ¬ (k + i.1 < k) := by omega
          simp [this]
        | inr j =>
          have : j.1 < k := j.2
          simp [this]
      right_inv := fun i => by
        by_cases h : i.1 < k
        · simp [h]
        · simp [h]; apply Fin.ext; dsimp; omega }
  let e2 : Fin m ⊕ Fin k ≃ Fin n :=
    { toFun := fun x => match x with
        | Sum.inl i => ⟨i.1, by omega⟩
        | Sum.inr j => ⟨m + j.1, by omega⟩
      invFun := fun i => if h : i.1 < m then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - m, by omega⟩
      left_inv := fun x => by
        cases x with
        | inl i =>
          have : i.1 < m := i.2
          simp [this]
        | inr j =>
          have : ¬ (m + j.1 < m) := by omega
          simp [this]
      right_inv := fun i => by
        by_cases h : i.1 < m
        · simp [h]
        · simp [h]; apply Fin.ext; dsimp; omega }
  let M : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := u.submatrix e2 e1
  let N : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := u⁻¹.submatrix e1 e2
  have hMN : M * N = 1 := by
    ext r c
    simp only [M, N, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have hsum := Equiv.sum_comp e1 (fun x => u (e2 r) x * u⁻¹ x (e2 c))
    rw [hsum, ← Matrix.mul_apply, hmul, Matrix.one_apply]
    simp [e2.injective.eq_iff]
  let Q : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ :=
    Matrix.fromBlocks 1 (Matrix.toBlocks₁₂ N) 0 (Matrix.toBlocks₂₂ N)
  have hMQ : M * Q = Matrix.fromBlocks (Matrix.toBlocks₁₁ M) 0 (Matrix.toBlocks₂₁ M) 1 := by
    have hM : M = Matrix.fromBlocks (Matrix.toBlocks₁₁ M) (Matrix.toBlocks₁₂ M)
        (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M) := (Matrix.fromBlocks_toBlocks M).symm
    have hN : N = Matrix.fromBlocks (Matrix.toBlocks₁₁ N) (Matrix.toBlocks₁₂ N)
        (Matrix.toBlocks₂₁ N) (Matrix.toBlocks₂₂ N) := (Matrix.fromBlocks_toBlocks N).symm
    have hMN' : Matrix.fromBlocks (Matrix.toBlocks₁₁ M) (Matrix.toBlocks₁₂ M)
        (Matrix.toBlocks₂₁ M) (Matrix.toBlocks₂₂ M) *
        Matrix.fromBlocks (Matrix.toBlocks₁₁ N) (Matrix.toBlocks₁₂ N)
        (Matrix.toBlocks₂₁ N) (Matrix.toBlocks₂₂ N) = Matrix.fromBlocks 1 0 0 1 := by
      rw [← hM, ← hN, hMN, Matrix.fromBlocks_one]
    rw [Matrix.fromBlocks_multiply] at hMN'
    have h12 : Matrix.toBlocks₁₁ M * Matrix.toBlocks₁₂ N +
        Matrix.toBlocks₁₂ M * Matrix.toBlocks₂₂ N = 0 := by
      have := congrArg Matrix.toBlocks₁₂ hMN'
      simpa only [Matrix.toBlocks_fromBlocks₁₂] using this
    have h22 : Matrix.toBlocks₂₁ M * Matrix.toBlocks₁₂ N +
        Matrix.toBlocks₂₂ M * Matrix.toBlocks₂₂ N = 1 := by
      have := congrArg Matrix.toBlocks₂₂ hMN'
      simpa only [Matrix.toBlocks_fromBlocks₂₂] using this
    conv_lhs => rw [hM]
    simp only [Q, Matrix.fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, add_zero, h12, h22]
  have hdet_eq : M.det * (Matrix.toBlocks₂₂ N).det = (Matrix.toBlocks₁₁ M).det := by
    have h1 := congrArg Matrix.det hMQ
    rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul,
        Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at h1
    exact h1
  have hM11 : Matrix.toBlocks₁₁ M = upperRightBlock n m (by omega) u := by
    ext i j
    simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, upperRightBlock, e1, e2,
      Equiv.coe_fn_mk]
    congr 1
    apply Fin.ext; dsimp; omega
  have hN22 : Matrix.toBlocks₂₂ N = upperRightBlock n k (Nat.le_of_lt hk) u⁻¹ := by
    ext i j
    rfl
  rw [hM11, hN22] at hdet_eq
  intro hzero
  apply hm
  unfold minorPoly at hzero ⊢
  rw [← hdet_eq, hzero, mul_zero]

lemma inv_mem_openCell {n : ℕ} (x : OpenCell n) : x.1⁻¹ ∈ OpenCell n := by
  refine ⟨isUnipotentUpper_inv x.2.1, fun k hk hk1 => ?_⟩
  have hm : minorPoly n (n - k) (by omega) x.1 ≠ 0 := x.2.2 (n - k) (by omega) (by omega)
  exact inv_minorPoly_ne_zero hk hk1 x.2.1 hm

noncomputable def invMap (n : ℕ) (x : OpenCell n) : OpenCell n :=
  ⟨x.1⁻¹, inv_mem_openCell x⟩

lemma invMap_involutive (n : ℕ) (x : OpenCell n) : invMap n (invMap n x) = x := by
  apply Subtype.ext
  change (x.1⁻¹)⁻¹ = x.1
  have hdet : IsUnit x.1.det := by rw [det_of_isUnipotentUpper x.2.1]; exact isUnit_one
  exact Matrix.nonsing_inv_nonsing_inv x.1 hdet

lemma continuous_invMap (n : ℕ) : Continuous (invMap n) := by
  have heq : (fun x : OpenCell n => x.1⁻¹) = fun x : OpenCell n => x.1.adjugate := by
    funext x
    rw [Matrix.inv_def, det_of_isUnipotentUpper x.2.1]
    simp
  apply Continuous.subtype_mk
  rw [heq]
  exact continuous_subtype_val.matrix_adjugate

lemma invMap_preserves_component {n : ℕ} {u : OpenCell n}
    (h : invMap n u ∈ connectedComponent u) :
    ∀ x : OpenCell n, ∃ hx : x.1⁻¹ ∈ OpenCell n,
      (x ∈ connectedComponent u ↔ (⟨x.1⁻¹, hx⟩ : OpenCell n) ∈ connectedComponent u) := by
  have himg : invMap n '' connectedComponent u ⊆ connectedComponent u := by
    have hpre : IsPreconnected (invMap n '' connectedComponent u) :=
      isPreconnected_connectedComponent.image (invMap n) (continuous_invMap n).continuousOn
    have hsub : invMap n '' connectedComponent u ⊆ connectedComponent (invMap n u) :=
      hpre.subset_connectedComponent ⟨u, mem_connectedComponent, rfl⟩
    exact hsub.trans (le_of_eq (connectedComponent_eq h).symm)
  intro x
  refine ⟨inv_mem_openCell x, ⟨fun hx => himg ⟨x, hx, rfl⟩, fun hix => ?_⟩⟩
  have h2 := himg ⟨invMap n x, hix, rfl⟩
  rwa [invMap_involutive] at h2

/-! ### Part 2: Bruhat cells and reduced words -/

def IsLowerInv (n : ℕ) (L : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j : Fin n, i < j → L i j = 0) ∧ (∀ i : Fin n, L i i ≠ 0)

lemma isLowerInv_one (n : ℕ) : IsLowerInv n (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine ⟨fun i j h => ?_, fun i => by simp [Matrix.one_apply]⟩
  simp [Matrix.one_apply, ne_of_lt h]

lemma isLowerInv_mul {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsLowerInv n A) (hB : IsLowerInv n B) : IsLowerInv n (A * B) := by
  constructor
  · intro i j hij
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge i k with hik | hki
    · rw [hA.1 i k hik, zero_mul]
    · rw [hB.1 k j (lt_of_le_of_lt hki hij), mul_zero]
  · intro i
    rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · exact mul_ne_zero (hA.2 i) (hB.2 i)
    · intro k _ hki
      rcases lt_or_gt_of_ne hki with hlt | hgt
      · rw [hB.1 k i hlt, mul_zero]
      · rw [hA.1 i k hgt, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i) hi

def permMat {n : ℕ} (w : Equiv.Perm (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c => if r = w c then 1 else 0

lemma permMat_one (n : ℕ) : permMat (1 : Equiv.Perm (Fin n)) = 1 := by
  ext r c; by_cases h : r = c <;> simp [permMat, Matrix.one_apply, h]

lemma permMat_mul {n : ℕ} (w₁ w₂ : Equiv.Perm (Fin n)) :
    permMat (w₁ * w₂) = permMat w₁ * permMat w₂ := by
  ext r c
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (w₂ c)]
  · by_cases h : r = w₁ (w₂ c) <;> simp [h]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permMat_mul_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (A : Matrix (Fin n) (Fin n) ℝ)
    (r c : Fin n) : (permMat w * A) r c = A (w⁻¹ r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w⁻¹ r)]
  · simp [permMat]
  · intro k _ hk
    have hne : r ≠ w k := by
      intro h; apply hk; rw [h]; simp
    simp [permMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_permMat_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (w : Equiv.Perm (Fin n))
    (r c : Fin n) : (A * permMat w) r c = A r (w c) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (w c)]
  · simp [permMat]
  · intro k _ hk; simp [permMat, hk]
  · intro h; exact absurd (Finset.mem_univ _) h

def InBruhatCell (n : ℕ) (w : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ L₁ L₂, IsLowerInv n L₁ ∧ IsLowerInv n L₂ ∧ M = L₁ * permMat w * L₂

lemma inBruhatCell_one (n : ℕ) : InBruhatCell n 1 1 :=
  ⟨1, 1, isLowerInv_one n, isLowerInv_one n, by simp [permMat_one]⟩

def elemMat (n : ℕ) (i : Fin (n - 1)) (t : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r c =>
    if r = c then 1 else if r.1 = i.1 ∧ c.1 = i.1 + 1 then t else 0

lemma isUnipotentUpper_elemMat (n : ℕ) (i : Fin (n - 1)) (t : ℝ) :
    IsUnipotentUpper n (elemMat n i t) := by
  constructor
  · intro r; simp [elemMat]
  · intro r c hcr
    have hne : r ≠ c := ne_of_gt hcr
    have hnot : ¬ (r.1 = i.1 ∧ c.1 = i.1 + 1) := by
      intro ⟨h1, h2⟩
      have : c.1 < r.1 := hcr
      omega
    simp [elemMat, hne, hnot]

def swapFin (n : ℕ) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

lemma elemMat_inBruhatCell (n : ℕ) (i : Fin (n - 1)) {t : ℝ} (ht : t ≠ 0) :
    InBruhatCell n (swapFin n i) (elemMat n i t) := by
  let a : Fin n := ⟨i.1, by omega⟩
  let b : Fin n := ⟨i.1 + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  let L₁ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c =>
    if r = c then (if r = a then t else if r = b then -t⁻¹ else 1)
    else if r = b ∧ c = a then 1 else 0
  let L₂ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c =>
    if r = c then 1 else if r = b ∧ c = a then t⁻¹ else 0
  have hL₁ : IsLowerInv n L₁ := by
    refine ⟨fun r c hrc => ?_, fun r => ?_⟩
    · have hne : r ≠ c := ne_of_lt hrc
      have hnot : ¬ (r = b ∧ c = a) := by
        intro ⟨h1, h2⟩; subst h1; subst h2
        have : a.1 < b.1 := by dsimp [a, b]; omega
        have : b.1 < a.1 := hrc
        omega
      simp [L₁, hne, hnot]
    · simp only [L₁, Matrix.of_apply, ↓reduceIte]
      split_ifs
      · exact ht
      · exact neg_ne_zero.mpr (inv_ne_zero ht)
      · exact one_ne_zero
  have hL₂ : IsLowerInv n L₂ := by
    refine ⟨fun r c hrc => ?_, fun r => by simp [L₂]⟩
    have hne : r ≠ c := ne_of_lt hrc
    have hnot : ¬ (r = b ∧ c = a) := by
      intro ⟨h1, h2⟩; subst h1; subst h2
      have : b.1 < a.1 := hrc
      dsimp [a, b] at this; omega
    simp [L₂, hne, hnot]
  refine ⟨L₁, L₂, hL₁, hL₂, ?_⟩
  ext r c
  rw [Matrix.mul_apply]
  have hstep : ∀ k : Fin n, (L₁ * permMat (swapFin n i)) r k = L₁ r (swapFin n i k) :=
    fun k => mul_permMat_apply L₁ (swapFin n i) r k
  simp_rw [hstep]
  have hswap_a : swapFin n i a = b := Equiv.swap_apply_left a b
  have hswap_b : swapFin n i b = a := Equiv.swap_apply_right a b
  have hswap_other : ∀ x : Fin n, x ≠ a → x ≠ b → swapFin n i x = x :=
    fun x h1 h2 => Equiv.swap_apply_of_ne_of_ne h1 h2
  by_cases hra : r = a
  · subst hra
    by_cases hca : c = a
    · subst hca
      rw [Finset.sum_eq_single b]
      · simp [L₁, L₂, elemMat, hswap_b, hab, hab.symm, mul_inv_cancel₀ ht]
      · intro k _ hkb
        by_cases hka : k = a
        · subst hka; simp [L₁, hswap_a, hab]
        · simp [L₁, hswap_other k hka hkb, Ne.symm hka, hab]
      · intro h; exact absurd (Finset.mem_univ _) h
    · by_cases hcb : c = b
      · subst hcb
        rw [Finset.sum_eq_single b]
        · simp [L₁, L₂, elemMat, hswap_b, hab, a, b]
        · intro k _ hkb
          by_cases hka : k = a
          · subst hka; simp [L₁, hswap_a, hab]
          · simp [L₁, hswap_other k hka hkb, Ne.symm hka, hab]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : elemMat n i t a c = 0 := by
          simp only [elemMat, Matrix.of_apply, if_neg (Ne.symm hca)]
          rw [if_neg]
          intro ⟨_, h2⟩; apply hcb; ext; exact h2
        rw [hzero]; symm
        apply Finset.sum_eq_zero; intro k _
        by_cases hkb : k = b
        · subst hkb; simp [L₂, Ne.symm hcb, hca]
        · by_cases hka : k = a
          · subst hka; simp [L₁, hswap_a, hab]
          · simp [L₁, hswap_other k hka hkb, Ne.symm hka, hab]
  · by_cases hrb : r = b
    · subst hrb
      by_cases hca : c = a
      · subst hca
        rw [Finset.sum_eq_add a b hab]
        · simp [L₁, L₂, elemMat, hswap_a, hswap_b, hab, hab.symm]
          have : b.1 ≠ i.1 := by dsimp [b]; omega
          simp [this]
        · intro k _ ⟨hka, hkb⟩
          simp [L₁, hswap_other k hka hkb, Ne.symm hkb, hka]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · by_cases hcb : c = b
        · subst hcb
          rw [Finset.sum_eq_single b]
          · simp [L₁, L₂, elemMat, hswap_b, hab, hab.symm]
          · intro k _ hkb
            by_cases hka : k = a
            · subst hka; simp [L₂, hab]
            · simp [L₁, hswap_other k hka hkb, Ne.symm hkb, hka]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hzero : elemMat n i t b c = 0 := by
            simp only [elemMat, Matrix.of_apply, if_neg (Ne.symm hcb)]
            rw [if_neg]; intro ⟨h1, _⟩; dsimp [b] at h1; omega
          rw [hzero]; symm
          apply Finset.sum_eq_zero; intro k _
          by_cases hka : k = a
          · subst hka; simp [L₂, Ne.symm hca, hab]
          · by_cases hkb : k = b
            · subst hkb; simp [L₂, Ne.symm hcb, hca]
            · simp [L₁, hswap_other k hka hkb, Ne.symm hkb, hka]
    · by_cases hrc : r = c
      · subst hrc
        rw [Finset.sum_eq_single r]
        · simp [L₁, L₂, elemMat, hswap_other r hra hrb, hra, hrb]
        · intro k _ hkr
          by_cases hka : k = a
          · subst hka; simp [L₁, hswap_a, hrb]
          · by_cases hkb : k = b
            · subst hkb; simp [L₁, hswap_b, hra, hrb]
            · simp [L₁, hswap_other k hka hkb, Ne.symm hkr, hrb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hzero : elemMat n i t r c = 0 := by
          simp only [elemMat, Matrix.of_apply, if_neg hrc]
          rw [if_neg]; intro ⟨h1, _⟩; apply hra; ext; exact h1
        rw [hzero]; symm
        apply Finset.sum_eq_zero; intro k _
        by_cases hkr : k = r
        · subst hkr; simp [L₂, hrc, hrb]
        · by_cases hka : k = a
          · subst hka; simp [L₁, hswap_a, hrb]
          · by_cases hkb : k = b
            · subst hkb; simp [L₁, hswap_b, hra, hrb]
            · simp [L₁, hswap_other k hka hkb, Ne.symm hkr, hrb]

lemma inBruhatCell_mul_swap {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin (n - 1))
    (hwi : w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩)
    {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : InBruhatCell n w M₁) (h₂ : InBruhatCell n (swapFin n i) M₂) :
    InBruhatCell n (w * swapFin n i) (M₁ * M₂) := by
  rcases h₁ with ⟨L₁, L₂, hL₁, hL₂, rfl⟩
  rcases h₂ with ⟨L₃, L₄, hL₃, hL₄, rfl⟩
  let a : Fin n := ⟨i.1, by omega⟩
  let b : Fin n := ⟨i.1 + 1, by omega⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a, b] at this; omega
  let B : Matrix (Fin n) (Fin n) ℝ := L₂ * L₃
  have hB : IsLowerInv n B := isLowerInv_mul hL₂ hL₃
  let coeff : ℝ := B b a / B a a
  let E : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c =>
    if r = c then 1 else if r = b ∧ c = a then coeff else 0
  let Einv : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c =>
    if r = c then 1 else if r = b ∧ c = a then -coeff else 0
  have hEEinv : E * Einv = 1 := by
    ext r c
    rw [Matrix.mul_apply]
    by_cases hrc : r = c
    · subst hrc
      rw [Matrix.one_apply_eq, Finset.sum_eq_single r]
      · simp [E, Einv]
      · intro k _ hkr
        by_cases h1 : r = b ∧ k = a
        · simp [Einv, h1.1, h1.2, hab]
        · simp [E, Ne.symm hkr, h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Matrix.one_apply_ne hrc]
      by_cases hba : r = b ∧ c = a
      · rcases hba with ⟨rfl, rfl⟩
        rw [Finset.sum_eq_add a b hab]
        · simp [E, Einv, hab, hab.symm]
        · intro k _ ⟨hka, hkb⟩; simp [E, Ne.symm hkb, hka]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro h; exact absurd (Finset.mem_univ _) h
      · apply Finset.sum_eq_zero; intro k _
        by_cases hkr : k = r
        · subst hkr; simp [Einv, hrc, hba]
        · by_cases h1 : r = b ∧ k = a
          · have hca : c ≠ a := fun hc => hba ⟨h1.1, hc⟩
            simp [Einv, h1.2, hca.symm, hab]
          · simp [E, Ne.symm hkr, h1]
  let B₀ : Matrix (Fin n) (Fin n) ℝ := Einv * B
  have hEinv_lower : IsLowerInv n Einv := by
    refine ⟨fun r c hrc => ?_, fun r => by simp [Einv]⟩
    have hne : r ≠ c := ne_of_lt hrc
    have hnot : ¬ (r = b ∧ c = a) := by
      intro ⟨h1, h2⟩; subst h1; subst h2; have : b.1 < a.1 := hrc; dsimp [a, b] at this; omega
    simp [Einv, hne, hnot]
  have hB₀ : IsLowerInv n B₀ := isLowerInv_mul hEinv_lower hB
  have hB₀_ba : B₀ b a = 0 := by
    change (Einv * B) b a = 0
    rw [Matrix.mul_apply, Finset.sum_eq_add a b hab]
    · simp only [Einv, Matrix.of_apply, hab.symm, ↓reduceIte, and_self, neg_mul, one_mul, coeff]
      rw [div_mul_cancel₀ _ (hB.2 a)]
      ring
    · intro k _ ⟨hka, hkb⟩; simp [Einv, Ne.symm hkb, hka]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_eq : B = E * B₀ := by
    change B = E * (Einv * B)
    rw [← Matrix.mul_assoc, hEEinv, Matrix.one_mul]
  let E' : Matrix (Fin n) (Fin n) ℝ := permMat w * E * permMat w⁻¹
  have hE'_lower : IsLowerInv n E' := by
    have hE'_apply : ∀ r c, E' r c = E (w⁻¹ r) (w⁻¹ c) := fun r c => by
      dsimp [E']
      rw [mul_permMat_apply, permMat_mul_apply]
      rfl
    refine ⟨fun r c hrc => ?_, fun r => ?_⟩
    · rw [hE'_apply]
      have hne : w⁻¹ r ≠ w⁻¹ c := fun h => ne_of_lt hrc (w⁻¹.injective h)
      have hnot : ¬ (w⁻¹ r = b ∧ w⁻¹ c = a) := by
        intro ⟨h1, h2⟩
        have hr : r = w b := by rw [← h1]; simp
        have hc : c = w a := by rw [← h2]; simp
        rw [hr, hc] at hrc
        exact not_lt_of_gt hwi hrc
      simp only [E, Matrix.of_apply, if_neg hne, if_neg hnot]
    · rw [hE'_apply]; simp [E]
  let s := swapFin n i
  let B₀' : Matrix (Fin n) (Fin n) ℝ := permMat s * B₀ * permMat s
  have hB₀'_lower : IsLowerInv n B₀' := by
    have hs_inv : s⁻¹ = s := Equiv.symm_swap a b
    have hB₀'_apply : ∀ r c, B₀' r c = B₀ (s r) (s c) := fun r c => by
      dsimp [B₀']
      rw [mul_permMat_apply, permMat_mul_apply, hs_inv]
    refine ⟨fun r c hrc => ?_, fun r => by rw [hB₀'_apply]; exact hB₀.2 (s r)⟩
    rw [hB₀'_apply]
    by_cases h1 : r = a ∧ c = b
    · rcases h1 with ⟨rfl, rfl⟩
      simp [s, swapFin, a, b, hB₀_ba]
    · have hlt : s r < s c := by
        have hrc_val : r.1 < c.1 := hrc
        by_cases hra : r = a
        · subst hra
          have hcb : c ≠ b := fun h => h1 ⟨rfl, h⟩
          have hca : c ≠ a := ne_of_gt hrc
          have : s a = b := Equiv.swap_apply_left a b
          have : s c = c := Equiv.swap_apply_of_ne_of_ne hca hcb
          rw [‹s a = b›, ‹s c = c›]
          change b.1 < c.1
          have : c.1 ≠ b.1 := fun h => hcb (Fin.ext h)
          dsimp [a, b] at *; omega
        · by_cases hrb : r = b
          · subst hrb
            have hca : c ≠ a := by intro h; subst h; dsimp [a, b] at hrc_val; omega
            have hcb : c ≠ b := ne_of_gt hrc
            have : s b = a := Equiv.swap_apply_right a b
            have : s c = c := Equiv.swap_apply_of_ne_of_ne hca hcb
            rw [‹s b = a›, ‹s c = c›]
            change a.1 < c.1; dsimp [a, b] at *; omega
          · have hsr : s r = r := Equiv.swap_apply_of_ne_of_ne hra hrb
            rw [hsr]
            by_cases hca : c = a
            · subst hca
              have : s a = b := Equiv.swap_apply_left a b
              rw [this]; change r.1 < b.1; dsimp [a, b] at *; omega
            · by_cases hcb : c = b
              · subst hcb
                have : s b = a := Equiv.swap_apply_right a b
                rw [this]; change r.1 < a.1
                have : r.1 ≠ a.1 := fun h => hra (Fin.ext h)
                dsimp [a, b] at *; omega
              · have hsc : s c = c := Equiv.swap_apply_of_ne_of_ne hca hcb
                rw [hsc]; exact hrc
      exact hB₀.1 (s r) (s c) hlt
  refine ⟨L₁ * E', B₀' * L₄, isLowerInv_mul hL₁ hE'_lower, isLowerInv_mul hB₀'_lower hL₄, ?_⟩
  have hE'_eq : E' * permMat w = permMat w * E := by
    dsimp [E']
    rw [Matrix.mul_assoc, ← permMat_mul, inv_mul_cancel, permMat_one, Matrix.mul_one]
  have hB₀'_eq : permMat s * B₀' = B₀ * permMat s := by
    dsimp [B₀']
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← permMat_mul]
    have hss : s * s = 1 := Equiv.swap_mul_self a b
    rw [hss, permMat_one, Matrix.one_mul]
  calc
    L₁ * permMat w * L₂ * (L₃ * permMat s * L₄)
        = L₁ * (permMat w * B) * permMat s * L₄ := by simp only [B, Matrix.mul_assoc]
    _ = L₁ * (permMat w * (E * B₀)) * permMat s * L₄ := by rw [hB_eq]
    _ = L₁ * ((permMat w * E) * (B₀ * permMat s)) * L₄ := by simp only [Matrix.mul_assoc]
    _ = L₁ * ((E' * permMat w) * (permMat s * B₀')) * L₄ := by rw [← hE'_eq, ← hB₀'_eq]
    _ = L₁ * E' * permMat (w * s) * (B₀' * L₄) := by
          rw [permMat_mul]; simp only [Matrix.mul_assoc]

lemma inBruhatCell_rev_minorPoly_ne_zero {n k : ℕ} (hk : k ≤ n)
    {u : Matrix (Fin n) (Fin n) ℝ} (hu : InBruhatCell n Fin.revPerm u) :
    minorPoly n k hk u ≠ 0 := by
  rcases hu with ⟨L₁, L₂, hL₁, hL₂, rfl⟩
  let fRow : Fin k → Fin n := fun i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
  let fCol : Fin k → Fin n := fun j => ⟨n - k + j.1, by omega⟩
  let A : Matrix (Fin k) (Fin k) ℝ := L₁.submatrix fRow fRow
  let P : Matrix (Fin k) (Fin k) ℝ := (permMat (Fin.revPerm (n := n))).submatrix fRow fCol
  let C : Matrix (Fin k) (Fin k) ℝ := L₂.submatrix fCol fCol
  have hblk : upperRightBlock n k hk (L₁ * permMat Fin.revPerm * L₂) = A * P * C := by
    ext i j
    have hL₁P : ∀ c : Fin n, (L₁ * permMat (Fin.revPerm (n := n))) (fRow i) c =
        L₁ (fRow i) (Fin.rev c) := fun c => by
      rw [mul_permMat_apply]; rfl
    have hRHS : (A * P * C) i j =
        ∑ x : Fin k, L₁ (fRow i) (Fin.rev (fCol x)) * L₂ (fCol x) (fCol j) := by
      simp only [Matrix.mul_apply, A, P, C, Matrix.submatrix_apply]
      apply Finset.sum_congr rfl; intro x _
      congr 1
      have hrev_lt : (Fin.rev (fCol x)).1 < k := by
        simp [Fin.rev, fCol]; omega
      let y₀ : Fin k := ⟨(Fin.rev (fCol x)).1, hrev_lt⟩
      rw [Finset.sum_eq_single y₀]
      · have hy₀ : fRow y₀ = Fin.rev (fCol x) := by ext; rfl
        simp [permMat, hy₀]
      · intro y _ hy
        have hne : fRow y ≠ Fin.rev (fCol x) := by
          intro h; apply hy; apply Fin.ext; exact congrArg (Fin.val : Fin n → ℕ) h
        simp [permMat, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    change (L₁ * permMat (Fin.revPerm (n := n)) * L₂) (fRow i) (fCol j) = (A * P * C) i j
    rw [hRHS, Matrix.mul_apply]
    simp_rw [hL₁P]
    symm
    have hsum_eq : ∑ x : Fin n, L₁ (fRow i) (Fin.rev x) * L₂ x (fCol j) =
        ∑ x : Fin k, L₁ (fRow i) (Fin.rev (fCol x)) * L₂ (fCol x) (fCol j) := by
      have hsplit : ∀ x : Fin n, x.1 < n - k → L₁ (fRow i) (Fin.rev x) * L₂ x (fCol j) = 0 := by
        intro x hx
        have hlt : fRow i < Fin.rev x := by
          rw [Fin.lt_def]; simp only [fRow, Fin.val_rev]; have := i.2; omega
        rw [hL₁.1 _ _ hlt, zero_mul]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fCol))]
      · rw [Finset.sum_image]
        intro a _ b _ h; ext; have := congrArg Fin.val h; dsimp [fCol] at this; omega
      · intro x _ hx
        apply hsplit x
        by_contra hge
        push_neg at hge
        apply hx
        refine Finset.mem_image.mpr ⟨⟨x.1 - (n - k), by omega⟩, Finset.mem_univ _, ?_⟩
        ext; dsimp [fCol]; omega
    exact hsum_eq.symm
  unfold minorPoly
  rw [hblk, Matrix.det_mul, Matrix.det_mul]
  have hA_det : A.det ≠ 0 := by
    have htr : A.BlockTriangular OrderDual.toDual := by
      intro i j hij
      exact hL₁.1 (fRow i) (fRow j) hij
    rw [Matrix.det_of_isLowerTriangular A htr]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hL₁.2 (fRow i)
  have hC_det : C.det ≠ 0 := by
    have htr : C.BlockTriangular OrderDual.toDual := by
      intro i j hij
      exact hL₂.1 (fCol i) (fCol j) (by change n - k + i.1 < n - k + j.1; have : i.1 < j.1 := hij; omega)
    rw [Matrix.det_of_isLowerTriangular C htr]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hL₂.2 (fCol i)
  have hP_eq : P = permMat (Fin.revPerm (n := k)) := by
    ext i j
    simp only [P, Matrix.submatrix_apply, permMat, Matrix.of_apply, Fin.revPerm_apply]
    congr 1
    apply propext
    simp only [Fin.ext_iff, Fin.val_rev, fRow, fCol]
    have hi := i.2; have hj := j.2
    omega
  have hP_det : P.det ≠ 0 := by
    rw [hP_eq]
    intro h0
    have hsq : (permMat (Fin.revPerm (n := k)) * permMat (Fin.revPerm (n := k))).det = 1 := by
      rw [← permMat_mul]
      have hrr : (Fin.revPerm (n := k)) * (Fin.revPerm (n := k)) = 1 := by
        ext x; simp
      rw [hrr, permMat_one, Matrix.det_one]
    rw [Matrix.det_mul, h0, mul_zero] at hsq
    exact zero_ne_one hsq
  exact mul_ne_zero (mul_ne_zero hA_det hP_det) hC_det

/-! ### Part 3: Word evaluation, commutation, braid, and sign homotopy for n = 7 -/

def evalWord (ws : List (Fin 6)) (ts : List ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  (ws.zip ts).foldl (fun acc p => acc * elemMat 7 p.1 p.2) 1

lemma evalWord_nil : evalWord [] [] = 1 := rfl

lemma evalWord_append (ws₁ ws₂ : List (Fin 6)) (ts₁ ts₂ : List ℝ)
    (h : ws₁.length = ts₁.length) :
    evalWord (ws₁ ++ ws₂) (ts₁ ++ ts₂) = evalWord ws₁ ts₁ * evalWord ws₂ ts₂ := by
  unfold evalWord
  rw [List.zip_append h, List.foldl_append]
  have hfold : ∀ (l : List (Fin 6 × ℝ)) (M : Matrix (Fin 7) (Fin 7) ℝ),
      l.foldl (fun acc p => acc * elemMat 7 p.1 p.2) M =
      M * l.foldl (fun acc p => acc * elemMat 7 p.1 p.2) 1 := by
    intro l
    induction l with
    | nil => intro M; simp
    | cons x xs ih =>
      intro M
      simp only [List.foldl_cons, Matrix.one_mul]
      rw [ih (M * elemMat 7 x.1 x.2), ih (elemMat 7 x.1 x.2), Matrix.mul_assoc]
  exact hfold (ws₂.zip ts₂) _

lemma isUnipotentUpper_evalWord (ws : List (Fin 6)) (ts : List ℝ) :
    IsUnipotentUpper 7 (evalWord ws ts) := by
  unfold evalWord
  have hfold : ∀ (l : List (Fin 6 × ℝ)) (M : Matrix (Fin 7) (Fin 7) ℝ),
      IsUnipotentUpper 7 M →
      IsUnipotentUpper 7 (l.foldl (fun acc p => acc * elemMat 7 p.1 p.2) M) := by
    intro l
    induction l with
    | nil => intro M hM; exact hM
    | cons x xs ih =>
      intro M hM
      exact ih _ (isUnipotentUpper_mul hM (isUnipotentUpper_elemMat 7 x.1 x.2))
  exact hfold _ _ (isUnipotentUpper_one 7)

lemma elemMat_inv (i : Fin 6) (t : ℝ) : (elemMat 7 i t)⁻¹ = elemMat 7 i (-t) := by
  have hdet : IsUnit (elemMat 7 i t).det := by
    rw [det_of_isUnipotentUpper (isUnipotentUpper_elemMat 7 i t)]; exact isUnit_one
  apply Matrix.inv_eq_right_inv
  ext r c
  rw [Matrix.mul_apply]
  by_cases hrc : r = c
  · subst hrc
    rw [Matrix.one_apply_eq, Finset.sum_eq_single r]
    · simp [elemMat]
    · intro k _ hkr
      by_cases h1 : r.1 = i.1 ∧ k.1 = i.1 + 1
      · have hnot : ¬ (k.1 = i.1 ∧ r.1 = i.1 + 1) := by omega
        simp [elemMat, hkr, hnot]
      · simp [elemMat, Ne.symm hkr, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Matrix.one_apply_ne hrc]
    by_cases h1 : r.1 = i.1 ∧ c.1 = i.1 + 1
    · rw [Finset.sum_eq_add r c hrc]
      · simp [elemMat, hrc, Ne.symm hrc, h1]
      · intro k _ ⟨hkr, hkc⟩
        have hnot : ¬ (r.1 = i.1 ∧ k.1 = i.1 + 1) := by
          intro ⟨_, hk⟩; apply hkc; ext; omega
        simp [elemMat, Ne.symm hkr, hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    · apply Finset.sum_eq_zero; intro k _
      by_cases hkr : k = r
      · subst hkr; simp [elemMat, hrc, h1]
      · by_cases h2 : r.1 = i.1 ∧ k.1 = i.1 + 1
        · have hkc : k ≠ c := fun h => h1 ⟨h2.1, h ▸ h2.2⟩
          have hnot : ¬ (k.1 = i.1 ∧ c.1 = i.1 + 1) := by omega
          simp [elemMat, hkc, hnot]
        · simp [elemMat, Ne.symm hkr, h2]

lemma evalWord_inv (ws : List (Fin 6)) (ts : List ℝ) (hlen : ws.length = ts.length) :
    (evalWord ws ts)⁻¹ = evalWord ws.reverse (ts.reverse.map Neg.neg) := by
  induction ws generalizing ts with
  | nil =>
    cases ts with
    | nil => simp [evalWord]
    | cons _ _ => simp at hlen
  | cons w ws ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have h1 : evalWord (w :: ws) (t :: ts) = elemMat 7 w t * evalWord ws ts := by
        have := evalWord_append [w] ws [t] ts rfl
        simpa [evalWord] using this
      rw [h1]
      have hdu : IsUnit (elemMat 7 w t).det := by
        rw [det_of_isUnipotentUpper (isUnipotentUpper_elemMat 7 w t)]; exact isUnit_one
      have hdv : IsUnit (evalWord ws ts).det := by
        rw [det_of_isUnipotentUpper (isUnipotentUpper_evalWord ws ts)]; exact isUnit_one
      rw [Matrix.mul_inv_rev, ih ts hlen, elemMat_inv]
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      rw [evalWord_append ws.reverse [w] (ts.reverse.map Neg.neg) [-t] (by simp [hlen])]
      simp [evalWord]

lemma elemMat_comm {i j : Fin 6} (hij : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) (a b : ℝ) :
    elemMat 7 i a * elemMat 7 j b = elemMat 7 j b * elemMat 7 i a := by
  have hne_ij : i.1 ≠ j.1 := by omega
  have hne_ij1 : i.1 + 1 ≠ j.1 := by omega
  have hne_ji1 : j.1 + 1 ≠ i.1 := by omega
  have hmul : ∀ (p q : Fin 6) (x y : ℝ), p.1 + 1 ≠ q.1 →
      ∀ r c : Fin 7, (elemMat 7 p x * elemMat 7 q y) r c =
        (if r = c then 1 else 0) +
        (if r.1 = p.1 ∧ c.1 = p.1 + 1 then x else 0) +
        (if r.1 = q.1 ∧ c.1 = q.1 + 1 then y else 0) := by
    intro p q x y hpq r c
    rw [Matrix.mul_apply]
    have hsplit : ∀ k : Fin 7, elemMat 7 p x r k =
        (if r = k then 1 else 0) + (if r.1 = p.1 ∧ k.1 = p.1 + 1 then x else 0) := by
      intro k
      simp only [elemMat, Matrix.of_apply]
      by_cases hrk : r = k
      · subst hrk
        have : ¬ (r.1 = p.1 ∧ r.1 = p.1 + 1) := by omega
        simp [this]
      · simp [hrk]
    have hsplit2 : ∀ k : Fin 7, elemMat 7 q y k c =
        (if k = c then 1 else 0) + (if k.1 = q.1 ∧ c.1 = q.1 + 1 then y else 0) := by
      intro k
      simp only [elemMat, Matrix.of_apply]
      by_cases hkc : k = c
      · subst hkc
        have : ¬ (k.1 = q.1 ∧ k.1 = q.1 + 1) := by omega
        simp [this]
      · simp [hkc]
    simp_rw [hsplit, hsplit2]
    have hcross : ∀ k : Fin 7,
        (if r.1 = p.1 ∧ k.1 = p.1 + 1 then x else 0) *
        (if k.1 = q.1 ∧ c.1 = q.1 + 1 then y else 0) = 0 := by
      intro k
      split_ifs with h1 h2
      · exfalso; omega
      · simp
      · simp
      · simp
    have hexpand : ∀ k : Fin 7,
        ((if r = k then (1 : ℝ) else 0) + (if r.1 = p.1 ∧ k.1 = p.1 + 1 then x else 0)) *
        ((if k = c then (1 : ℝ) else 0) + (if k.1 = q.1 ∧ c.1 = q.1 + 1 then y else 0)) =
        (if r = k then 1 else 0) * (if k = c then 1 else 0) +
        (if r = k then 1 else 0) * (if k.1 = q.1 ∧ c.1 = q.1 + 1 then y else 0) +
        (if r.1 = p.1 ∧ k.1 = p.1 + 1 then x else 0) * (if k = c then 1 else 0) := by
      intro k; linarith [hcross k]
    simp_rw [hexpand, Finset.sum_add_distrib]
    have s1 : ∑ k : Fin 7, (if r = k then (1 : ℝ) else 0) * (if k = c then 1 else 0) =
        if r = c then 1 else 0 := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s2 : ∑ k : Fin 7, (if r = k then (1 : ℝ) else 0) *
        (if k.1 = q.1 ∧ c.1 = q.1 + 1 then y else 0) =
        if r.1 = q.1 ∧ c.1 = q.1 + 1 then y else 0 := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [Ne.symm hkr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s3 : ∑ k : Fin 7, (if r.1 = p.1 ∧ k.1 = p.1 + 1 then x else 0) *
        (if k = c then (1 : ℝ) else 0) =
        if r.1 = p.1 ∧ c.1 = p.1 + 1 then x else 0 := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro k _ hkc; simp [hkc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s1, s2, s3]; ring
  ext r c
  rw [hmul i j a b hne_ij1 r c, hmul j i b a hne_ji1 r c]
  ring

set_option maxHeartbeats 1600000 in
lemma elemMat_braid_fwd (k : Fin 5) {a b c : ℝ} (hac : a + c ≠ 0) :
    elemMat 7 ⟨k.1, by omega⟩ a * elemMat 7 ⟨k.1 + 1, by omega⟩ b * elemMat 7 ⟨k.1, by omega⟩ c =
    elemMat 7 ⟨k.1 + 1, by omega⟩ (b * c / (a + c)) * elemMat 7 ⟨k.1, by omega⟩ (a + c) *
      elemMat 7 ⟨k.1 + 1, by omega⟩ (a * b / (a + c)) := by
  ext r c'
  simp only [Matrix.mul_apply, elemMat, Matrix.of_apply]
  fin_cases k <;> fin_cases r <;> fin_cases c' <;> simp [Fin.sum_univ_succ] <;> (try field_simp) <;> ring

set_option maxHeartbeats 1600000 in
lemma elemMat_braid_bwd (k : Fin 5) {a b c : ℝ} (hac : a + c ≠ 0) :
    elemMat 7 ⟨k.1 + 1, by omega⟩ a * elemMat 7 ⟨k.1, by omega⟩ b * elemMat 7 ⟨k.1 + 1, by omega⟩ c =
    elemMat 7 ⟨k.1, by omega⟩ (b * c / (a + c)) * elemMat 7 ⟨k.1 + 1, by omega⟩ (a + c) *
      elemMat 7 ⟨k.1, by omega⟩ (a * b / (a + c)) := by
  ext r c'
  simp only [Matrix.mul_apply, elemMat, Matrix.of_apply]
  fin_cases k <;> fin_cases r <;> fin_cases c' <;> simp [Fin.sum_univ_succ] <;> (try field_simp) <;> ring

lemma elemMat_braid {i j : Fin 6} (hij : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)
    {a b c : ℝ} (hac : a + c ≠ 0) :
    elemMat 7 i a * elemMat 7 j b * elemMat 7 i c =
    elemMat 7 j (b * c / (a + c)) * elemMat 7 i (a + c) * elemMat 7 j (a * b / (a + c)) := by
  rcases hij with h | h
  · have hi : i.1 < 5 := by omega
    have hj : j = ⟨i.1 + 1, by omega⟩ := Fin.ext h.symm
    rw [hj]
    exact elemMat_braid_fwd ⟨i.1, hi⟩ hac
  · have hj : j.1 < 5 := by omega
    have hi : i = ⟨j.1 + 1, by omega⟩ := Fin.ext h.symm
    rw [hi]
    exact elemMat_braid_bwd ⟨j.1, hj⟩ hac

/-! ### Part 4: Fast permutation tracker and reduced-word Bruhat proof -/

structure P7 where
  a0 : Fin 7
  a1 : Fin 7
  a2 : Fin 7
  a3 : Fin 7
  a4 : Fin 7
  a5 : Fin 7
  a6 : Fin 7
  deriving DecidableEq

def P7.get (p : P7) : Fin 7 → Fin 7
  | ⟨0, _⟩ => p.a0
  | ⟨1, _⟩ => p.a1
  | ⟨2, _⟩ => p.a2
  | ⟨3, _⟩ => p.a3
  | ⟨4, _⟩ => p.a4
  | ⟨5, _⟩ => p.a5
  | ⟨6, _⟩ => p.a6

def P7.id : P7 := ⟨0, 1, 2, 3, 4, 5, 6⟩
def P7.rev : P7 := ⟨6, 5, 4, 3, 2, 1, 0⟩

def P7.swap (p : P7) : Fin 6 → P7
  | ⟨0, _⟩ => ⟨p.a1, p.a0, p.a2, p.a3, p.a4, p.a5, p.a6⟩
  | ⟨1, _⟩ => ⟨p.a0, p.a2, p.a1, p.a3, p.a4, p.a5, p.a6⟩
  | ⟨2, _⟩ => ⟨p.a0, p.a1, p.a3, p.a2, p.a4, p.a5, p.a6⟩
  | ⟨3, _⟩ => ⟨p.a0, p.a1, p.a2, p.a4, p.a3, p.a5, p.a6⟩
  | ⟨4, _⟩ => ⟨p.a0, p.a1, p.a2, p.a3, p.a5, p.a4, p.a6⟩
  | ⟨5, _⟩ => ⟨p.a0, p.a1, p.a2, p.a3, p.a4, p.a6, p.a5⟩

lemma P7.get_swap (p : P7) (i : Fin 6) (x : Fin 7) :
    (p.swap i).get x = p.get (swapFin 7 i x) := by
  fin_cases i <;> fin_cases x <;> rfl

def isReducedAux (p : P7) : List (Fin 6) → Bool
  | [] => decide (p = P7.rev)
  | i :: ws =>
    if p.get ⟨i.1, by omega⟩ < p.get ⟨i.1 + 1, by omega⟩ then
      isReducedAux (p.swap i) ws
    else false

lemma P7.get_swap_comm_fst (p : P7) {i j : Fin 6} (hij : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    (p.swap i).get ⟨j.1, by omega⟩ = p.get ⟨j.1, by omega⟩ := by
  fin_cases i <;> fin_cases j <;> simp_all [P7.swap, P7.get]

lemma P7.get_swap_comm_snd (p : P7) {i j : Fin 6} (hij : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    (p.swap i).get ⟨j.1 + 1, by omega⟩ = p.get ⟨j.1 + 1, by omega⟩ := by
  fin_cases i <;> fin_cases j <;> simp_all [P7.swap, P7.get]

lemma P7.swap_comm (p : P7) {i j : Fin 6} (hij : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) :
    (p.swap i).swap j = (p.swap j).swap i := by
  fin_cases i <;> fin_cases j <;> simp_all [P7.swap]

lemma isReducedAux_comm (k : ℕ) (w wr : List (Fin 6)) {i j : Fin 6}
    (hij : i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1) (p : P7)
    (hp : isReducedAux p (w.take k ++ i :: j :: wr) = true) :
    isReducedAux p (w.take k ++ j :: i :: wr) = true := by
  induction k generalizing w p with
  | zero =>
    simp only [List.take_zero, List.nil_append, isReducedAux] at hp ⊢
    split_ifs at hp with h1 h2
    have hpi := P7.get_swap_comm_fst p hij
    have hpi1 := P7.get_swap_comm_snd p hij
    have hpj := P7.get_swap_comm_fst p (Or.symm hij)
    have hpj1 := P7.get_swap_comm_snd p (Or.symm hij)
    rw [hpi, hpi1] at h2
    rw [if_pos h2, hpj, hpj1, if_pos h1, ← P7.swap_comm p hij]
    exact hp
  | succ k' ihk =>
    cases w with
    | nil =>
      simp only [List.take_nil, List.nil_append] at hp ⊢
      have := ihk [] p (by simpa using hp)
      simpa using this
    | cons x xs =>
      simp only [List.take_succ_cons, List.cons_append, isReducedAux] at hp ⊢
      split_ifs at hp with hx
      rw [if_pos hx]
      exact ihk xs (p.swap x) hp

def isReducedW0 (ws : List (Fin 6)) : Bool := isReducedAux P7.id ws

lemma evalWord_mem_openCell_aux (ws : List (Fin 6)) (ts : List ℝ)
    (hlen : ws.length = ts.length) (ht : ∀ t ∈ ts, t ≠ 0)
    (p : P7) (w : Equiv.Perm (Fin 7)) (hpw : ∀ x, p.get x = w x)
    (M : Matrix (Fin 7) (Fin 7) ℝ) (hM : InBruhatCell 7 w M)
    (hred : isReducedAux p ws = true) :
    InBruhatCell 7 Fin.revPerm ((ws.zip ts).foldl (fun acc q => acc * elemMat 7 q.1 q.2) M) := by
  induction ws generalizing ts p w M with
  | nil =>
    cases ts with
    | nil =>
      simp only [isReducedAux, decide_eq_true_eq] at hred
      subst hred
      have hw : w = Fin.revPerm := by
        ext x
        rw [← hpw x]
        fin_cases x <;> rfl
      rw [← hw]
      exact hM
    | cons _ _ => simp at hlen
  | cons i ws ih =>
    cases ts with
    | nil => simp at hlen
    | cons t ts =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [isReducedAux] at hred
      split_ifs at hred with hlt
      have hwi : w ⟨i.1, by omega⟩ < w ⟨i.1 + 1, by omega⟩ := by
        rw [← hpw, ← hpw]; exact hlt
      have ht0 : t ≠ 0 := ht t List.mem_cons_self
      have hM' : InBruhatCell 7 (w * swapFin 7 i) (M * elemMat 7 i t) :=
        inBruhatCell_mul_swap w i hwi hM (elemMat_inBruhatCell 7 i ht0)
      have hpw' : ∀ x, (p.swap i).get x = (w * swapFin 7 i) x := fun x => by
        rw [P7.get_swap, Equiv.Perm.mul_apply, hpw]
      exact ih ts hlen (fun x hx => ht x (List.mem_cons_of_mem _ hx))
        (p.swap i) (w * swapFin 7 i) hpw' (M * elemMat 7 i t) hM' hred

lemma evalWord_mem_openCell {ws : List (Fin 6)} {ts : List ℝ}
    (hred : isReducedW0 ws = true) (hlen : ws.length = ts.length) (ht : ∀ t ∈ ts, t ≠ 0) :
    evalWord ws ts ∈ OpenCell 7 := by
  refine ⟨isUnipotentUpper_evalWord ws ts, fun k hk _ => ?_⟩
  have hbru : InBruhatCell 7 Fin.revPerm (evalWord ws ts) :=
    evalWord_mem_openCell_aux ws ts hlen ht P7.id 1 (fun x => by fin_cases x <;> rfl)
      1 (inBruhatCell_one 7) hred
  exact inBruhatCell_rev_minorPoly_ne_zero (Nat.le_of_lt hk) hbru

/-! ### Part 5: Sign homotopy and trace verification -/

def signVal (b : Bool) : ℝ := if b then 1 else -1

lemma signVal_ne_zero (b : Bool) : signVal b ≠ 0 := by cases b <;> norm_num [signVal]

lemma continuous_elemMat (i : Fin 6) : Continuous (fun t : ℝ => elemMat 7 i t) := by
  apply continuous_pi; intro r; apply continuous_pi; intro c
  simp only [elemMat, Matrix.of_apply]
  split_ifs
  · exact continuous_const
  · exact continuous_id
  · exact continuous_const

lemma same_component_of_same_signs {ws : List (Fin 6)} {ts₁ ts₂ : List ℝ}
    (hred : isReducedW0 ws = true)
    (hlen₁ : ws.length = ts₁.length) (hlen₂ : ws.length = ts₂.length)
    (hsame : List.Forall₂ (fun a b => 0 < a * b) ts₁ ts₂) :
    (⟨evalWord ws ts₂, evalWord_mem_openCell hred hlen₂ (fun b hb => by
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hb
        have hget := (List.forall₂_iff_get.mp hsame).2 idx.1 (by omega) idx.2
        rw [hidx] at hget
        intro h0; rw [h0, mul_zero] at hget; exact lt_irrefl 0 hget)⟩ : OpenCell 7) ∈
    connectedComponent
      (⟨evalWord ws ts₁, evalWord_mem_openCell hred hlen₁ (fun a ha => by
        obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ha
        have hget := (List.forall₂_iff_get.mp hsame).2 idx.1 idx.2 (by omega)
        rw [hidx] at hget
        intro h0; rw [h0, zero_mul] at hget; exact lt_irrefl 0 hget)⟩ : OpenCell 7) := by
  let γ : ℝ → List ℝ := fun lam => (ts₁.zip ts₂).map fun p => (1 - lam) * p.1 + lam * p.2
  have hγ_len : ∀ lam, ws.length = (γ lam).length := fun lam => by
    simp [γ]; omega
  have hγ_ne : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ γ lam, t ≠ 0 := by
    intro lam hlam t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hp
    have hidx1 : idx.1 < ts₁.length := by
      have := idx.2; simp only [List.length_zip] at this; omega
    have hidx2 : idx.1 < ts₂.length := by
      have := idx.2; simp only [List.length_zip] at this; omega
    have hpos : 0 < p.1 * p.2 := by
      have hzip : (ts₁.zip ts₂).get idx = (ts₁[idx.1]'hidx1, ts₂[idx.1]'hidx2) := by
        simp [List.get_eq_getElem]
      rw [← hidx, hzip]
      exact (List.forall₂_iff_get.mp hsame).2 idx.1 hidx1 hidx2
    have h1 : 0 ≤ 1 - lam := sub_nonneg.mpr hlam.2
    have h2 : 0 ≤ lam := hlam.1
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul (ne_of_gt hpos)) with hp1 | hp1
    · have hp2 : p.2 < 0 := by nlinarith
      have hneg : (1 - lam) * p.1 + lam * p.2 < 0 := by
        by_cases hlam0 : lam = 0
        · subst hlam0; linarith
        · have hlam_pos : 0 < lam := lt_of_le_of_ne h2 (Ne.symm hlam0)
          have hterm1 : (1 - lam) * p.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1 (le_of_lt hp1)
          have hterm2 : lam * p.2 < 0 := mul_neg_of_pos_of_neg hlam_pos hp2
          linarith
      exact ne_of_lt hneg
    · have hp2 : 0 < p.2 := by nlinarith
      have hpos' : 0 < (1 - lam) * p.1 + lam * p.2 := by
        by_cases hlam0 : lam = 0
        · subst hlam0; linarith
        · have hlam_pos : 0 < lam := lt_of_le_of_ne h2 (Ne.symm hlam0)
          have hterm1 : 0 ≤ (1 - lam) * p.1 := mul_nonneg h1 (le_of_lt hp1)
          have hterm2 : 0 < lam * p.2 := mul_pos hlam_pos hp2
          linarith
      exact ne_of_gt hpos'
  have hcont : Continuous (fun lam : ℝ => evalWord ws (γ lam)) := by
    unfold evalWord
    have hfold : ∀ (l : List (Fin 6 × (ℝ × ℝ))) (f : ℝ → Matrix (Fin 7) (Fin 7) ℝ),
        Continuous f →
        Continuous (fun lam : ℝ => l.foldl
          (fun acc q => acc * elemMat 7 q.1 ((1 - lam) * q.2.1 + lam * q.2.2)) (f lam)) := by
      intro l
      induction l with
      | nil => intro f hf; exact hf
      | cons x xs ih =>
        intro f hf
        apply ih
        refine hf.mul ((continuous_elemMat x.1).comp ?_)
        fun_prop
    have heq : (fun lam : ℝ => (ws.zip (γ lam)).foldl (fun acc p => acc * elemMat 7 p.1 p.2) 1) =
        (fun lam : ℝ => (ws.zip (ts₁.zip ts₂)).foldl
          (fun acc q => acc * elemMat 7 q.1 ((1 - lam) * q.2.1 + lam * q.2.2)) 1) := by
      funext lam
      have hzip : ws.zip (γ lam) = (ws.zip (ts₁.zip ts₂)).map
          fun q => (q.1, (1 - lam) * q.2.1 + lam * q.2.2) := by
        dsimp [γ]
        rw [List.zip_map_right]
        rfl
      rw [hzip, List.foldl_map]
    rw [heq]
    exact hfold _ _ continuous_const
  let F : Set.Icc (0 : ℝ) 1 → OpenCell 7 := fun x =>
    ⟨evalWord ws (γ x.1), evalWord_mem_openCell hred (hγ_len x.1) (hγ_ne x.1 x.2)⟩
  have hF_cont : Continuous F :=
    (hcont.comp continuous_subtype_val).subtype_mk _
  have hpre : IsPreconnected (Set.range F) :=
    isPreconnected_range hF_cont
  have hγ0 : γ 0 = ts₁ := by
    apply List.ext_get (by simp [γ]; omega)
    intro n h1 h2
    simp [γ]
  have hγ1 : γ 1 = ts₂ := by
    apply List.ext_get (by simp [γ]; omega)
    intro n h1 h2
    simp [γ]
  have h0 : F ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ =
      ⟨evalWord ws ts₁, evalWord_mem_openCell hred hlen₁
        (hγ0 ▸ hγ_ne 0 (Set.left_mem_Icc.mpr zero_le_one))⟩ := by
    apply Subtype.ext; change evalWord ws (γ 0) = evalWord ws ts₁; rw [hγ0]
  have h1 : F ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ =
      ⟨evalWord ws ts₂, evalWord_mem_openCell hred hlen₂
        (hγ1 ▸ hγ_ne 1 (Set.right_mem_Icc.mpr zero_le_one))⟩ := by
    apply Subtype.ext; change evalWord ws (γ 1) = evalWord ws ts₂; rw [hγ1]
  have hsub := hpre.subset_connectedComponent ⟨⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, h0⟩
  exact hsub ⟨⟨1, Set.right_mem_Icc.mpr zero_le_one⟩, h1⟩

inductive Move where
  | comm (k : ℕ)
  | braid (k : ℕ) (mode : ℕ)

structure State where
  word : List (Fin 6)
  signs : List Bool
  deriving DecidableEq

def applyMove (st : State) (m : Move) : Option State :=
  match m with
  | .comm k =>
    match st.word.drop k, st.signs.drop k with
    | i :: j :: wr, a :: b :: sr =>
      if i.1 + 2 ≤ j.1 ∨ j.1 + 2 ≤ i.1 then
        some ⟨st.word.take k ++ j :: i :: wr, st.signs.take k ++ b :: a :: sr⟩
      else none
    | _, _ => none
  | .braid k mode =>
    match st.word.drop k, st.signs.drop k with
    | i :: j :: i' :: wr, e :: f :: g :: sr =>
      if i = i' ∧ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) then
        let newW := st.word.take k ++ j :: i :: j :: wr
        if isReducedW0 newW then
          if mode = 0 ∧ e = g then
            some ⟨newW, st.signs.take k ++ f :: e :: f :: sr⟩
          else if mode = 1 ∧ e = !g then
            some ⟨newW, st.signs.take k ++ (!f) :: e :: f :: sr⟩
          else if mode = 2 ∧ e = !g then
            some ⟨newW, st.signs.take k ++ f :: (!e) :: (!f) :: sr⟩
          else none
        else none
      else none
    | _, _ => none

def runTrace (st : State) : List Move → Option State
  | [] => some st
  | m :: ms =>
    match applyMove st m with
    | some st' => runTrace st' ms
    | none => none

lemma forall₂_append_aux {α β : Type*} {R : α → β → Prop} {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact List.Forall₂.cons hab ih

def stateToCell (st : State) (hred : isReducedW0 st.word = true)
    (hlen : st.word.length = st.signs.length) : OpenCell 7 :=
  ⟨evalWord st.word (st.signs.map signVal),
   evalWord_mem_openCell hred (by simp [hlen]) (fun t ht => by
     obtain ⟨b, _, rfl⟩ := List.mem_map.mp ht; exact signVal_ne_zero b)⟩

lemma applyMove_step {st st' : State} {m : Move}
    (hstep : applyMove st m = some st')
    (hred : isReducedW0 st.word = true) (hlen : st.word.length = st.signs.length) :
    ∃ (hred' : isReducedW0 st'.word = true) (hlen' : st'.word.length = st'.signs.length),
      stateToCell st' hred' hlen' ∈ connectedComponent (stateToCell st hred hlen) := by
  cases m with
  | comm k =>
    simp only [applyMove] at hstep
    split at hstep
    · rename_i i j wr a b sr hw hs
      split_ifs at hstep with hij
      injection hstep with hst'
      subst hst'
      have hwk : k + 2 ≤ st.word.length := by
        have := congrArg List.length hw; simp at this; omega
      have hsk : k + 2 ≤ st.signs.length := by omega
      have hw_eq : st.word = st.word.take k ++ [i, j] ++ wr := by
        rw [List.append_assoc]; simpa [hw] using (List.take_append_drop k st.word).symm
      have hs_eq : st.signs = st.signs.take k ++ [a, b] ++ sr := by
        rw [List.append_assoc]; simpa [hs] using (List.take_append_drop k st.signs).symm
      have hlen' : (st.word.take k ++ j :: i :: wr).length =
          (st.signs.take k ++ b :: a :: sr).length := by
        have h1 := congrArg List.length hw_eq
        have h2 := congrArg List.length hs_eq
        simp at h1 h2 ⊢; omega
      have hmat : evalWord (st.word.take k ++ j :: i :: wr)
          ((st.signs.take k ++ b :: a :: sr).map signVal) =
          evalWord st.word (st.signs.map signVal) := by
        have htk : (st.word.take k).length = (st.signs.take k).length := by simp; omega
        have h1 : st.word.take k ++ j :: i :: wr = (st.word.take k ++ [j, i]) ++ wr := by simp
        have h2 : st.signs.take k ++ b :: a :: sr = (st.signs.take k ++ [b, a]) ++ sr := by simp
        rw [h1, h2, List.map_append, List.map_append,
            evalWord_append _ _ _ _ (by simp [htk]),
            evalWord_append _ _ _ _ (by simp [htk])]
        conv_rhs =>
          rw [hw_eq, hs_eq, List.map_append, List.map_append,
              evalWord_append _ _ _ _ (by simp [htk]),
              evalWord_append _ _ _ _ (by simp [htk])]
        congr 2
        simp only [evalWord, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_right,
          List.foldl_cons, List.foldl_nil, Matrix.one_mul]
        exact elemMat_comm (Or.symm hij) (signVal b) (signVal a)
      have hred' : isReducedW0 (st.word.take k ++ j :: i :: wr) = true := by
        have hred0 : isReducedAux P7.id (st.word.take k ++ i :: j :: wr) = true := by
          have : st.word.take k ++ i :: j :: wr = st.word := by
            rw [← hw]; exact List.take_append_drop k st.word
          rwa [this]
        exact isReducedAux_comm k st.word wr hij P7.id hred0
      refine ⟨hred', hlen', ?_⟩
      have heq : stateToCell ⟨st.word.take k ++ j :: i :: wr, st.signs.take k ++ b :: a :: sr⟩
          hred' hlen' = stateToCell st hred hlen := by
        apply Subtype.ext; exact hmat
      rw [heq]; exact mem_connectedComponent
    · simp at hstep
  | braid k mode =>
    simp only [applyMove] at hstep
    split at hstep
    · rename_i i j i' wr e f g sr hw hs
      split_ifs at hstep with hcond hred' hm0 hm1 hm2
      all_goals
        try (simp at hstep; done)
      all_goals
        injection hstep with hst'
        subst hst'
        rcases hcond with ⟨rfl, hij⟩
        have hwk : k + 3 ≤ st.word.length := by
          have := congrArg List.length hw; simp at this; omega
        have hw_eq : st.word = st.word.take k ++ [i, j, i] ++ wr := by
          rw [List.append_assoc]; simpa [hw] using (List.take_append_drop k st.word).symm
        have hs_eq : st.signs = st.signs.take k ++ [e, f, g] ++ sr := by
          rw [List.append_assoc]; simpa [hs] using (List.take_append_drop k st.signs).symm
        have htk : (st.word.take k).length = (st.signs.take k).length := by simp; omega
        have hwr : wr.length = sr.length := by
          have h1 := congrArg List.length hw_eq
          have h2 := congrArg List.length hs_eq
          simp at h1 h2; omega
        refine ⟨hred', by simp [htk, hwr], ?_⟩
      -- Case mode = 0 (e = g): (a, b, c) = (e, f, e) -> (f/2, 2e, f/2)
      · rcases hm0 with ⟨_, rfl⟩
        let a := signVal e; let b := signVal f; let c := signVal e
        have hac : a + c ≠ 0 := by cases e <;> norm_num [a, c, signVal]
        let ts₁ := (st.signs.take k).map signVal ++ [a, b, c] ++ sr.map signVal
        let ts₂ := (st.signs.take k).map signVal ++ [b * c / (a + c), a + c, a * b / (a + c)] ++ sr.map signVal
        have hmat : evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂ =
            evalWord st.word ts₁ := by
          have h1 : st.word.take k ++ j :: i :: j :: wr = (st.word.take k ++ [j, i, j]) ++ wr := by simp
          rw [h1, evalWord_append _ _ _ _ (by simp [htk]), evalWord_append _ _ _ _ (by simp [htk])]
          conv_rhs => rw [hw_eq, evalWord_append _ _ _ _ (by simp [htk]), evalWord_append _ _ _ _ (by simp [htk])]
          congr 2
          simp only [evalWord, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
            Matrix.one_mul]
          exact (elemMat_braid hij hac).symm
        have hts₁_eq : ts₁ = st.signs.map signVal := by
          conv_rhs => rw [hs_eq]
          simp only [List.map_append, List.map_cons, List.map_nil, ts₁, a, b, c]
        have hsame : List.Forall₂ (fun x y => 0 < x * y) ts₂
            ((st.signs.take k ++ f :: e :: f :: sr).map signVal) := by
          have h2 : (st.signs.take k ++ f :: e :: f :: sr).map signVal =
              (st.signs.take k).map signVal ++ [signVal f, signVal e, signVal f] ++ sr.map signVal := by
            simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              List.cons_append, List.nil_append]
          rw [h2]
          refine forall₂_append_aux (forall₂_append_aux ?_ ?_) ?_
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
          · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
            all_goals cases e <;> cases f <;> norm_num [a, b, c, signVal]
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
        have hstep2 := same_component_of_same_signs hred'
          (by simp [ts₂, htk, hwr]) (by simp [htk, hwr]) hsame
        have hmem₂ : evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂ ∈ OpenCell 7 := by
          rw [hmat, hts₁_eq]; exact (stateToCell st hred hlen).2
        have hcell_eq : (⟨evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂, hmem₂⟩ : OpenCell 7) =
            stateToCell st hred hlen := by
          apply Subtype.ext; exact hmat.trans (by rw [hts₁_eq]; rfl)
        rwa [hcell_eq] at hstep2
      -- Case mode = 1 (e = !g): (a, b, c) = (2e, f, -e) -> (-f, e, 2f)
      · rcases hm1 with ⟨_, heg⟩
        have hg : g = !e := by cases e <;> cases g <;> simp at heg ⊢
        subst hg
        let a := 2 * signVal e; let b := signVal f; let c := signVal (!e)
        have hac : a + c ≠ 0 := by cases e <;> norm_num [a, c, signVal]
        let ts₁ := (st.signs.take k).map signVal ++ [a, b, c] ++ sr.map signVal
        let ts₂ := (st.signs.take k).map signVal ++ [b * c / (a + c), a + c, a * b / (a + c)] ++ sr.map signVal
        have hsame1 : List.Forall₂ (fun x y => 0 < x * y) (st.signs.map signVal) ts₁ := by
          conv_lhs => rw [hs_eq]; simp only [List.map_append, List.map_cons, List.map_nil]
          refine forall₂_append_aux (forall₂_append_aux ?_ ?_) ?_
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
          · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
            all_goals cases e <;> cases f <;> norm_num [a, b, c, signVal]
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
        have hsame2 : List.Forall₂ (fun x y => 0 < x * y) ts₂
            ((st.signs.take k ++ (!f) :: e :: f :: sr).map signVal) := by
          have h2 : (st.signs.take k ++ (!f) :: e :: f :: sr).map signVal =
              (st.signs.take k).map signVal ++ [signVal (!f), signVal e, signVal f] ++ sr.map signVal := by
            simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              List.cons_append, List.nil_append]
          rw [h2]
          refine forall₂_append_aux (forall₂_append_aux ?_ ?_) ?_
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
          · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
            all_goals cases e <;> cases f <;> norm_num [a, b, c, signVal]
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
        have hmat : evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂ = evalWord st.word ts₁ := by
          have h1 : st.word.take k ++ j :: i :: j :: wr = (st.word.take k ++ [j, i, j]) ++ wr := by simp
          rw [h1, evalWord_append _ _ _ _ (by simp [htk]), evalWord_append _ _ _ _ (by simp [htk])]
          conv_rhs => rw [hw_eq, evalWord_append _ _ _ _ (by simp [htk]), evalWord_append _ _ _ _ (by simp [htk])]
          congr 2
          simp only [evalWord, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
            Matrix.one_mul]
          exact (elemMat_braid hij hac).symm
        have hc1 := same_component_of_same_signs hred (by simp [hlen]) (by rw [hw_eq]; simp [ts₁, htk, hwr]) hsame1
        have hc2 := same_component_of_same_signs hred' (by simp [ts₂, htk, hwr]) (by simp [htk, hwr]) hsame2
        have hmem₁ : evalWord st.word ts₁ ∈ OpenCell 7 := by
          exact evalWord_mem_openCell hred (by rw [hw_eq]; simp [ts₁, htk, hwr]) (fun x hx => by
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hx
            have hlen_eq := (List.forall₂_iff_get.mp hsame1).1
            have hget := (List.forall₂_iff_get.mp hsame1).2 idx.1 (by rw [hlen_eq]; exact idx.2) idx.2
            rw [hidx] at hget; intro h0; rw [h0, mul_zero] at hget; exact lt_irrefl 0 hget)
        have hmem₂ : evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂ ∈ OpenCell 7 := by
          rw [hmat]; exact hmem₁
        have hmid : (⟨evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂, hmem₂⟩ : OpenCell 7) =
            (⟨evalWord st.word ts₁, hmem₁⟩ : OpenCell 7) := Subtype.ext hmat
        rw [hmid, ← connectedComponent_eq hc1] at hc2
        exact hc2
      -- Case mode = 2 (e = !g): (a, b, c) = (e, f, -2e) -> (2f, -e, -f)
      · rcases hm2 with ⟨_, heg⟩
        have hg : g = !e := by cases e <;> cases g <;> simp at heg ⊢
        subst hg
        let a := signVal e; let b := signVal f; let c := 2 * signVal (!e)
        have hac : a + c ≠ 0 := by cases e <;> norm_num [a, c, signVal]
        let ts₁ := (st.signs.take k).map signVal ++ [a, b, c] ++ sr.map signVal
        let ts₂ := (st.signs.take k).map signVal ++ [b * c / (a + c), a + c, a * b / (a + c)] ++ sr.map signVal
        have hsame1 : List.Forall₂ (fun x y => 0 < x * y) (st.signs.map signVal) ts₁ := by
          conv_lhs => rw [hs_eq]; simp only [List.map_append, List.map_cons, List.map_nil]
          refine forall₂_append_aux (forall₂_append_aux ?_ ?_) ?_
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
          · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
            all_goals cases e <;> cases f <;> norm_num [a, b, c, signVal]
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
        have hsame2 : List.Forall₂ (fun x y => 0 < x * y) ts₂
            ((st.signs.take k ++ f :: (!e) :: (!f) :: sr).map signVal) := by
          have h2 : (st.signs.take k ++ f :: (!e) :: (!f) :: sr).map signVal =
              (st.signs.take k).map signVal ++ [signVal f, signVal (!e), signVal (!f)] ++ sr.map signVal := by
            simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
              List.cons_append, List.nil_append]
          rw [h2]
          refine forall₂_append_aux (forall₂_append_aux ?_ ?_) ?_
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
          · refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
            all_goals cases e <;> cases f <;> norm_num [a, b, c, signVal]
          · exact List.forall₂_same.mpr fun x hx => by
              obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx; cases q <;> norm_num [signVal]
        have hmat : evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂ = evalWord st.word ts₁ := by
          have h1 : st.word.take k ++ j :: i :: j :: wr = (st.word.take k ++ [j, i, j]) ++ wr := by simp
          rw [h1, evalWord_append _ _ _ _ (by simp [htk]), evalWord_append _ _ _ _ (by simp [htk])]
          conv_rhs => rw [hw_eq, evalWord_append _ _ _ _ (by simp [htk]), evalWord_append _ _ _ _ (by simp [htk])]
          congr 2
          simp only [evalWord, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil,
            Matrix.one_mul]
          exact (elemMat_braid hij hac).symm
        have hc1 := same_component_of_same_signs hred (by simp [hlen]) (by rw [hw_eq]; simp [ts₁, htk, hwr]) hsame1
        have hc2 := same_component_of_same_signs hred' (by simp [ts₂, htk, hwr]) (by simp [htk, hwr]) hsame2
        have hmem₁ : evalWord st.word ts₁ ∈ OpenCell 7 := by
          exact evalWord_mem_openCell hred (by rw [hw_eq]; simp [ts₁, htk, hwr]) (fun x hx => by
            obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp hx
            have hlen_eq := (List.forall₂_iff_get.mp hsame1).1
            have hget := (List.forall₂_iff_get.mp hsame1).2 idx.1 (by rw [hlen_eq]; exact idx.2) idx.2
            rw [hidx] at hget; intro h0; rw [h0, mul_zero] at hget; exact lt_irrefl 0 hget)
        have hmem₂ : evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂ ∈ OpenCell 7 := by
          rw [hmat]; exact hmem₁
        have hmid : (⟨evalWord (st.word.take k ++ j :: i :: j :: wr) ts₂, hmem₂⟩ : OpenCell 7) =
            (⟨evalWord st.word ts₁, hmem₁⟩ : OpenCell 7) := Subtype.ext hmat
        rw [hmid, ← connectedComponent_eq hc1] at hc2
        exact hc2
    · simp at hstep

lemma runTrace_connected {st st' : State} {ms : List Move}
    (hrun : runTrace st ms = some st')
    (hred : isReducedW0 st.word = true) (hlen : st.word.length = st.signs.length) :
    ∃ (hred' : isReducedW0 st'.word = true) (hlen' : st'.word.length = st'.signs.length),
      stateToCell st' hred' hlen' ∈ connectedComponent (stateToCell st hred hlen) := by
  induction ms generalizing st with
  | nil =>
    simp only [runTrace, Option.some.injEq] at hrun
    subst hrun
    exact ⟨hred, hlen, mem_connectedComponent⟩
  | cons m ms ih =>
    simp only [runTrace] at hrun
    cases hm : applyMove st m with
    | none => rw [hm] at hrun; simp at hrun
    | some st1 =>
      rw [hm] at hrun
      obtain ⟨hred1, hlen1, hc1⟩ := applyMove_step hm hred hlen
      obtain ⟨hred', hlen', hc2⟩ := ih hrun hred1 hlen1
      rw [← connectedComponent_eq hc1] at hc2
      exact ⟨hred', hlen', hc2⟩

/-! ### Part 6: Concrete n = 7 witness and trace -/

def startState : State :=
  { word := [0, 2, 4, 1, 3, 5, 0, 2, 4, 1, 3, 5, 0, 2, 4, 1, 3, 5, 4, 2, 0]
    signs := [true, true, true, true, true, true, false, true, false,
              false, false, false, false, false, false, false, false, false,
              false, false, false] }

def endState : State :=
  { word := startState.word.reverse
    signs := startState.signs.reverse.map (!·) }

def myTrace : List Move := [
  .comm 5, .comm 6, .comm 8, .comm 11, .comm 12, .comm 14, .comm 4, .comm 7,
  .comm 10, .comm 13, .comm 9, .comm 8, .comm 4, .comm 5, .braid 6 0, .comm 3,
  .braid 4 1, .comm 6, .comm 13, .comm 12, .comm 11, .braid 9 1, .comm 8, .comm 9,
  .comm 10, .comm 11, .braid 12 0, .comm 7, .comm 8, .comm 9, .braid 10 1, .braid 10 1,
  .comm 9, .comm 8, .comm 7, .comm 6, .braid 4 0, .comm 3, .comm 14, .comm 13,
  .comm 12, .braid 10 0, .comm 9, .braid 13 2, .comm 12, .comm 11, .comm 10, .comm 9,
  .comm 8, .braid 6 1, .braid 6 1, .comm 3, .braid 4 1, .comm 6, .comm 15, .braid 13 1,
  .braid 13 1, .comm 15, .comm 8, .comm 9, .comm 10, .comm 11, .comm 12, .braid 13 0,
  .comm 9, .braid 10 2, .comm 12, .comm 13, .comm 14, .comm 7, .comm 8, .comm 9,
  .braid 10 2, .braid 10 2, .comm 9, .comm 8, .comm 7, .braid 12 2, .comm 11, .comm 10,
  .comm 9, .comm 8, .comm 14, .comm 13, .braid 11 2, .comm 10, .comm 15, .braid 13 2,
  .braid 13 2, .comm 15, .comm 10, .braid 11 0, .comm 13, .comm 14, .braid 9 0, .comm 11,
  .comm 12, .comm 13, .comm 6, .braid 4 0, .comm 3, .braid 6 0, .comm 5, .comm 4,
  .comm 8, .comm 9, .comm 13, .comm 10, .comm 7, .comm 4, .comm 14, .comm 12,
  .comm 11, .comm 8, .comm 6, .comm 5, .comm 3, .comm 4, .comm 3, .comm 6,
  .comm 7, .comm 6, .comm 9, .comm 10, .comm 9, .comm 12, .comm 13, .comm 12,
  .comm 15, .comm 16, .comm 15
]

lemma start_reduced : isReducedW0 startState.word = true := by decide

lemma start_len : startState.word.length = startState.signs.length := by decide

set_option maxHeartbeats 800000 in
lemma trace_ok : runTrace startState myTrace = some endState := by decide

end OMA.P_mo_426398

theorem OMA.solution : type_of% @OMA.S_mo_426398.main := by
  refine ⟨7, by norm_num, ?_⟩
  let u : OpenCell 7 :=
    OMA.P_mo_426398.stateToCell OMA.P_mo_426398.startState
      OMA.P_mo_426398.start_reduced OMA.P_mo_426398.start_len
  refine ⟨connectedComponent u, ⟨u, rfl⟩, ?_⟩
  apply OMA.P_mo_426398.invMap_preserves_component
  obtain ⟨hred', hlen', hconn⟩ :=
    OMA.P_mo_426398.runTrace_connected OMA.P_mo_426398.trace_ok
      OMA.P_mo_426398.start_reduced OMA.P_mo_426398.start_len
  have hinv_eq : OMA.P_mo_426398.invMap 7 u =
      OMA.P_mo_426398.stateToCell OMA.P_mo_426398.endState hred' hlen' := by
    apply Subtype.ext
    change (OMA.P_mo_426398.evalWord OMA.P_mo_426398.startState.word
      (OMA.P_mo_426398.startState.signs.map OMA.P_mo_426398.signVal))⁻¹ =
      OMA.P_mo_426398.evalWord OMA.P_mo_426398.endState.word
        (OMA.P_mo_426398.endState.signs.map OMA.P_mo_426398.signVal)
    rw [OMA.P_mo_426398.evalWord_inv _ _ (by simp [OMA.P_mo_426398.start_len])]
    congr 1
    simp only [OMA.P_mo_426398.endState, List.map_reverse, List.map_map]
    congr 1
    congr 1
    funext b
    cases b <;> norm_num [OMA.P_mo_426398.signVal]
  rw [hinv_eq]
  exact hconn
