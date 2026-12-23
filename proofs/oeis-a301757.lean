import OMAStatements.S_oeis_a301757

open OMA.S_oeis_a301757

namespace OMA.P_oeis_a301757

/-!
## Part 1: Symmetry reduction and upper bounds

Any 3 x 3 matrix with 9 entries has at most `9! / 72 = 5040` canonical representatives up to
row permutations, column permutations, and transposition, each affecting the determinant at most
by a sign. This gives `(detSet a).card ≤ 10080` and `(posDetSet a).card ≤ 5040` for every
`a : Fin 9 → ℕ`, together with sign symmetry `-d ∈ detSet a` whenever `d ∈ detSet a`.
-/

private def gridEquiv : Fin 3 × Fin 3 ≃ Fin 9 where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    ext <;> simp <;> omega
  right_inv k := by
    rcases k with ⟨k, hk⟩
    ext
    simp
    omega

private def rowSwap (r₁ r₂ : Fin 3) : Equiv.Perm (Fin 9) :=
  gridEquiv.symm.trans ((Equiv.prodCongr (Equiv.swap r₁ r₂) (Equiv.refl (Fin 3))).trans gridEquiv)

private def colSwap (c₁ c₂ : Fin 3) : Equiv.Perm (Fin 9) :=
  gridEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl (Fin 3)) (Equiv.swap c₁ c₂)).trans gridEquiv)

private def transPerm : Equiv.Perm (Fin 9) :=
  gridEquiv.symm.trans ((Equiv.prodComm (Fin 3) (Fin 3)).trans gridEquiv)

private lemma rowSwap_apply (r₁ r₂ i j : Fin 3) :
    rowSwap r₁ r₂ (gridEquiv (i, j)) = gridEquiv (Equiv.swap r₁ r₂ i, j) := by
  simp [rowSwap]

private lemma colSwap_apply (c₁ c₂ i j : Fin 3) :
    colSwap c₁ c₂ (gridEquiv (i, j)) = gridEquiv (i, Equiv.swap c₁ c₂ j) := by
  simp [colSwap]

private lemma transPerm_apply (i j : Fin 3) :
    transPerm (gridEquiv (i, j)) = gridEquiv (j, i) := by
  simp [transPerm]

private lemma rowSwap_mul_self (r₁ r₂ : Fin 3) : rowSwap r₁ r₂ * rowSwap r₁ r₂ = 1 := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := gridEquiv.surjective k
  simp [Equiv.Perm.mul_apply, rowSwap_apply]

private lemma colSwap_mul_self (c₁ c₂ : Fin 3) : colSwap c₁ c₂ * colSwap c₁ c₂ = 1 := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := gridEquiv.surjective k
  simp [Equiv.Perm.mul_apply, colSwap_apply]

private lemma transPerm_mul_self : transPerm * transPerm = 1 := by
  ext k
  obtain ⟨⟨i, j⟩, rfl⟩ := gridEquiv.surjective k
  simp [Equiv.Perm.mul_apply, transPerm_apply]

private lemma det_permMatrix_rowSwap (a : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) (r₁ r₂ : Fin 3) :
    (permMatrix a (σ * rowSwap r₁ r₂)).det =
      if r₁ = r₂ then (permMatrix a σ).det else -(permMatrix a σ).det := by
  have hEntry : ∀ i j : Fin 3,
      permMatrix a (σ * rowSwap r₁ r₂) i j = permMatrix a σ (Equiv.swap r₁ r₂ i) j := by
    intro i j
    change (a (σ (rowSwap r₁ r₂ (gridEquiv (i, j)))) : ℤ) =
      (a (σ (gridEquiv (Equiv.swap r₁ r₂ i, j))) : ℤ)
    rw [rowSwap_apply]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [hEntry]
  fin_cases r₁ <;> fin_cases r₂ <;> simp [Equiv.swap_apply_def] <;> ring

private lemma det_permMatrix_colSwap (a : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) (c₁ c₂ : Fin 3) :
    (permMatrix a (σ * colSwap c₁ c₂)).det =
      if c₁ = c₂ then (permMatrix a σ).det else -(permMatrix a σ).det := by
  have hEntry : ∀ i j : Fin 3,
      permMatrix a (σ * colSwap c₁ c₂) i j = permMatrix a σ i (Equiv.swap c₁ c₂ j) := by
    intro i j
    change (a (σ (colSwap c₁ c₂ (gridEquiv (i, j)))) : ℤ) =
      (a (σ (gridEquiv (i, Equiv.swap c₁ c₂ j))) : ℤ)
    rw [colSwap_apply]
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  simp only [hEntry]
  fin_cases c₁ <;> fin_cases c₂ <;> simp [Equiv.swap_apply_def] <;> ring

private lemma det_permMatrix_transPerm (a : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    (permMatrix a (σ * transPerm)).det = (permMatrix a σ).det := by
  have hMat : permMatrix a (σ * transPerm) = (permMatrix a σ).transpose := by
    ext i j
    change (a (σ (transPerm (gridEquiv (i, j)))) : ℤ) = (a (σ (gridEquiv (j, i))) : ℤ)
    rw [transPerm_apply]
  rw [hMat, Matrix.det_transpose]

private lemma neg_mem_detSet (a : Fin 9 → ℕ) {d : ℤ} (hd : d ∈ detSet a) : -d ∈ detSet a := by
  rcases Finset.mem_image.mp hd with ⟨σ, _, rfl⟩
  refine Finset.mem_image.mpr ⟨σ * rowSwap 0 1, Finset.mem_univ _, ?_⟩
  rw [det_permMatrix_rowSwap]
  simp

private def isCanon (τ : Equiv.Perm (Fin 9)) : Prop :=
  τ 0 = 0 ∧ τ 1 < τ 2 ∧ τ 3 < τ 6 ∧ τ 1 < τ 3

private instance : DecidablePred isCanon := fun τ => by
  unfold isCanon
  infer_instance

private abbrev CanonPerm := {τ : Equiv.Perm (Fin 9) // isCanon τ}

private lemma colSwap12_vals :
    colSwap 1 2 0 = 0 ∧ colSwap 1 2 1 = 2 ∧ colSwap 1 2 2 = 1 := by
  decide

private lemma rowSwap12_vals :
    rowSwap 1 2 0 = 0 ∧ rowSwap 1 2 1 = 1 ∧ rowSwap 1 2 2 = 2 ∧
    rowSwap 1 2 3 = 6 ∧ rowSwap 1 2 6 = 3 := by
  decide

private lemma transPerm_vals :
    transPerm 0 = 0 ∧ transPerm 1 = 3 ∧ transPerm 2 = 6 ∧
    transPerm 3 = 1 ∧ transPerm 6 = 2 := by
  decide

private def step1 (σ : Equiv.Perm (Fin 9)) : Equiv.Perm (Fin 9) :=
  let rc := gridEquiv.symm (σ.symm 0)
  σ * rowSwap 0 rc.1 * colSwap 0 rc.2

private def step2 (σ₁ : Equiv.Perm (Fin 9)) : Equiv.Perm (Fin 9) :=
  if decide (σ₁ 2 < σ₁ 1) then σ₁ * colSwap 1 2 else σ₁

private def step3 (σ₂ : Equiv.Perm (Fin 9)) : Equiv.Perm (Fin 9) :=
  if decide (σ₂ 6 < σ₂ 3) then σ₂ * rowSwap 1 2 else σ₂

private def step4 (σ₃ : Equiv.Perm (Fin 9)) : Equiv.Perm (Fin 9) :=
  if decide (σ₃ 3 < σ₃ 1) then σ₃ * transPerm else σ₃

private lemma step1_zero (σ : Equiv.Perm (Fin 9)) : step1 σ 0 = 0 := by
  change σ (rowSwap 0 (gridEquiv.symm (σ.symm 0)).1
    (colSwap 0 (gridEquiv.symm (σ.symm 0)).2 (gridEquiv (0, 0)))) = 0
  rw [colSwap_apply, Equiv.swap_apply_left, rowSwap_apply, Equiv.swap_apply_left]
  have hrc : gridEquiv ((gridEquiv.symm (σ.symm 0)).1, (gridEquiv.symm (σ.symm 0)).2) = σ.symm 0 :=
    gridEquiv.apply_symm_apply (σ.symm 0)
  rw [hrc, Equiv.apply_symm_apply]

private lemma step2_props (σ₁ : Equiv.Perm (Fin 9)) (h0 : σ₁ 0 = 0) :
    step2 σ₁ 0 = 0 ∧ step2 σ₁ 1 < step2 σ₁ 2 := by
  refine ⟨?_, ?_⟩
  · unfold step2
    split_ifs <;> simp [Equiv.Perm.mul_apply, colSwap12_vals, h0]
  · unfold step2
    by_cases h : σ₁ 2 < σ₁ 1
    · simp [h, Equiv.Perm.mul_apply, colSwap12_vals]
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      have hne : σ₁ 1 ≠ σ₁ 2 := fun heq => absurd (σ₁.injective heq) (by decide)
      exact lt_of_le_of_ne (not_lt.mp h) hne

private lemma step3_props (σ₂ : Equiv.Perm (Fin 9)) (h0 : σ₂ 0 = 0) (h12 : σ₂ 1 < σ₂ 2) :
    step3 σ₂ 0 = 0 ∧ step3 σ₂ 1 < step3 σ₂ 2 ∧ step3 σ₂ 3 < step3 σ₂ 6 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold step3
    split_ifs <;> simp [Equiv.Perm.mul_apply, rowSwap12_vals, h0]
  · unfold step3
    split_ifs <;> simp [Equiv.Perm.mul_apply, rowSwap12_vals, h12]
  · unfold step3
    by_cases h : σ₂ 6 < σ₂ 3
    · simp [h, Equiv.Perm.mul_apply, rowSwap12_vals]
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      have hne : σ₂ 3 ≠ σ₂ 6 := fun heq => absurd (σ₂.injective heq) (by decide)
      exact lt_of_le_of_ne (not_lt.mp h) hne

private lemma step4_isCanon (σ₃ : Equiv.Perm (Fin 9))
    (h0 : σ₃ 0 = 0) (h12 : σ₃ 1 < σ₃ 2) (h36 : σ₃ 3 < σ₃ 6) :
    isCanon (step4 σ₃) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold step4
    split_ifs <;> simp [Equiv.Perm.mul_apply, transPerm_vals, h0]
  · unfold step4
    split_ifs <;> simp [Equiv.Perm.mul_apply, transPerm_vals, h12, h36]
  · unfold step4
    split_ifs <;> simp [Equiv.Perm.mul_apply, transPerm_vals, h12, h36]
  · unfold step4
    by_cases h : σ₃ 3 < σ₃ 1
    · simp [h, Equiv.Perm.mul_apply, transPerm_vals]
    · simp only [decide_eq_true_eq, h, ↓reduceIte]
      have hne : σ₃ 1 ≠ σ₃ 3 := fun heq => absurd (σ₃.injective heq) (by decide)
      exact lt_of_le_of_ne (not_lt.mp h) hne

private def toCanonData (σ : Equiv.Perm (Fin 9)) :
    CanonPerm × (Fin 3 × Fin 3 × Bool × Bool × Bool) :=
  let rc := gridEquiv.symm (σ.symm 0)
  let σ₁ := step1 σ
  let σ₂ := step2 σ₁
  let σ₃ := step3 σ₂
  let σ₄ := step4 σ₃
  have h2 := step2_props σ₁ (step1_zero σ)
  have h3 := step3_props σ₂ h2.1 h2.2
  (⟨σ₄, step4_isCanon σ₃ h3.1 h3.2.1 h3.2.2⟩,
    (rc.1, rc.2, decide (σ₁ 2 < σ₁ 1), decide (σ₂ 6 < σ₂ 3), decide (σ₃ 3 < σ₃ 1)))

private def fromCanonData (x : CanonPerm × (Fin 3 × Fin 3 × Bool × Bool × Bool)) :
    Equiv.Perm (Fin 9) :=
  let τ := x.1.val
  let (r₀, c₀, b₁, b₂, b₃) := x.2
  let s₃ := if b₃ then τ * transPerm else τ
  let s₂ := if b₂ then s₃ * rowSwap 1 2 else s₃
  let s₁ := if b₁ then s₂ * colSwap 1 2 else s₂
  s₁ * colSwap 0 c₀ * rowSwap 0 r₀

private lemma from_toCanonData (σ : Equiv.Perm (Fin 9)) :
    fromCanonData (toCanonData σ) = σ := by
  dsimp only [toCanonData, fromCanonData]
  set r₀ := (gridEquiv.symm (σ.symm 0)).1
  set c₀ := (gridEquiv.symm (σ.symm 0)).2
  set σ₁ := step1 σ
  set σ₂ := step2 σ₁
  set σ₃ := step3 σ₂
  have h3 : (if decide (σ₃ 3 < σ₃ 1) then step4 σ₃ * transPerm else step4 σ₃) = σ₃ := by
    unfold step4
    cases h : decide (σ₃ 3 < σ₃ 1) <;> simp [mul_assoc, transPerm_mul_self]
  rw [h3]
  have h2 : (if decide (σ₂ 6 < σ₂ 3) then σ₃ * rowSwap 1 2 else σ₃) = σ₂ := by
    dsimp only [σ₃]; unfold step3
    cases h : decide (σ₂ 6 < σ₂ 3) <;> simp [mul_assoc, rowSwap_mul_self]
  rw [h2]
  have h1 : (if decide (σ₁ 2 < σ₁ 1) then σ₂ * colSwap 1 2 else σ₂) = σ₁ := by
    dsimp only [σ₂]; unfold step2
    cases h : decide (σ₁ 2 < σ₁ 1) <;> simp [mul_assoc, colSwap_mul_self]
  rw [h1]
  simp only [σ₁, step1, r₀, c₀, mul_assoc, colSwap_mul_self, rowSwap_mul_self, mul_one]

private lemma to_fromCanonData (x : CanonPerm × (Fin 3 × Fin 3 × Bool × Bool × Bool)) :
    toCanonData (fromCanonData x) = x := by
  rcases x with ⟨⟨τ, hτ0, hτ12, hτ36, hτ13⟩, ⟨r₀, c₀, b₁, b₂, b₃⟩⟩
  set s₃ := if b₃ then τ * transPerm else τ
  set s₂ := if b₂ then s₃ * rowSwap 1 2 else s₃
  set s₁ := if b₁ then s₂ * colSwap 1 2 else s₂
  set s₀ := s₁ * colSwap 0 c₀ * rowSwap 0 r₀
  have hs₃0 : s₃ 0 = 0 := by cases b₃ <;> simp [s₃, Equiv.Perm.mul_apply, transPerm_vals, hτ0]
  have hs₂0 : s₂ 0 = 0 := by cases b₂ <;> simp [s₂, Equiv.Perm.mul_apply, rowSwap12_vals, hs₃0]
  have hs₁0 : s₁ 0 = 0 := by cases b₁ <;> simp [s₁, Equiv.Perm.mul_apply, colSwap12_vals, hs₂0]
  have hs₀_rc : s₀ (gridEquiv (r₀, c₀)) = 0 := by
    change s₁ (colSwap 0 c₀ (rowSwap 0 r₀ (gridEquiv (r₀, c₀)))) = 0
    rw [rowSwap_apply, Equiv.swap_apply_right, colSwap_apply, Equiv.swap_apply_right]
    exact hs₁0
  have hsymm0 : s₀.symm 0 = gridEquiv (r₀, c₀) := by
    apply s₀.injective
    rw [Equiv.apply_symm_apply, hs₀_rc]
  have hrc : gridEquiv.symm (s₀.symm 0) = (r₀, c₀) := by
    rw [hsymm0, Equiv.symm_apply_apply]
  have hstep1 : step1 s₀ = s₁ := by
    unfold step1
    rw [hrc]
    simp only [s₀, mul_assoc, rowSwap_mul_self, colSwap_mul_self, mul_one]
  have hs₃12 : s₃ 1 < s₃ 2 := by
    cases b₃ <;> simp [s₃, Equiv.Perm.mul_apply, transPerm_vals, hτ12, hτ36]
  have hs₃36 : s₃ 3 < s₃ 6 := by
    cases b₃ <;> simp [s₃, Equiv.Perm.mul_apply, transPerm_vals, hτ12, hτ36]
  have hs₂12 : s₂ 1 < s₂ 2 := by
    cases b₂ <;> simp [s₂, Equiv.Perm.mul_apply, rowSwap12_vals, hs₃12]
  have hb₁ : decide (s₁ 2 < s₁ 1) = b₁ := by
    cases b₁
    · simp only [s₁, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
      exact le_of_lt hs₂12
    · simp only [s₁, ↓reduceIte, Equiv.Perm.mul_apply, colSwap12_vals, decide_eq_true_eq]
      exact hs₂12
  have hstep2 : step2 s₁ = s₂ := by
    unfold step2
    rw [hb₁]
    cases b₁ <;> simp [s₁, mul_assoc, colSwap_mul_self]
  have hb₂ : decide (s₂ 6 < s₂ 3) = b₂ := by
    cases b₂
    · simp only [s₂, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
      exact le_of_lt hs₃36
    · simp only [s₂, ↓reduceIte, Equiv.Perm.mul_apply, rowSwap12_vals, decide_eq_true_eq]
      exact hs₃36
  have hstep3 : step3 s₂ = s₃ := by
    unfold step3
    rw [hb₂]
    cases b₂ <;> simp [s₂, mul_assoc, rowSwap_mul_self]
  have hb₃ : decide (s₃ 3 < s₃ 1) = b₃ := by
    cases b₃
    · simp only [s₃, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_lt]
      exact le_of_lt hτ13
    · simp only [s₃, ↓reduceIte, Equiv.Perm.mul_apply, transPerm_vals, decide_eq_true_eq]
      exact hτ13
  have hstep4 : step4 s₃ = τ := by
    unfold step4
    rw [hb₃]
    cases b₃ <;> simp [s₃, mul_assoc, transPerm_mul_self]
  have hfrom : fromCanonData (⟨τ, hτ0, hτ12, hτ36, hτ13⟩, (r₀, c₀, b₁, b₂, b₃)) = s₀ := rfl
  rw [hfrom]
  unfold toCanonData
  apply Prod.ext
  · apply Subtype.ext
    dsimp only
    rw [hstep1, hstep2, hstep3, hstep4]
  · dsimp only
    rw [hrc, hstep1, hb₁, hstep2, hb₂, hstep3, hb₃]

private def canonEquiv :
    Equiv.Perm (Fin 9) ≃ CanonPerm × (Fin 3 × Fin 3 × Bool × Bool × Bool) where
  toFun := toCanonData
  invFun := fromCanonData
  left_inv := from_toCanonData
  right_inv := to_fromCanonData

private lemma card_canonPerm : Fintype.card CanonPerm = 5040 := by
  have hcard := Fintype.card_congr canonEquiv
  simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at hcard
  have h9 : Nat.factorial 9 = 362880 := by decide
  rw [h9] at hcard
  omega

private lemma det_eq_pm_canon (a : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    (permMatrix a σ).det = (permMatrix a (toCanonData σ).1.val).det ∨
    (permMatrix a σ).det = -(permMatrix a (toCanonData σ).1.val).det := by
  have hstep_row : ∀ (π : Equiv.Perm (Fin 9)) (r₁ r₂ : Fin 3),
      (permMatrix a π).det = (permMatrix a (π * rowSwap r₁ r₂)).det ∨
      (permMatrix a π).det = -(permMatrix a (π * rowSwap r₁ r₂)).det := by
    intro π r₁ r₂
    rw [det_permMatrix_rowSwap]
    split_ifs <;> simp
  have hstep_col : ∀ (π : Equiv.Perm (Fin 9)) (c₁ c₂ : Fin 3),
      (permMatrix a π).det = (permMatrix a (π * colSwap c₁ c₂)).det ∨
      (permMatrix a π).det = -(permMatrix a (π * colSwap c₁ c₂)).det := by
    intro π c₁ c₂
    rw [det_permMatrix_colSwap]
    split_ifs <;> simp
  have hpm_trans : ∀ x y z : ℤ, (x = y ∨ x = -y) → (y = z ∨ y = -z) → (x = z ∨ x = -z) := by
    intro x y z h1 h2; rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> simp
  dsimp only [toCanonData]
  set r₀ := (gridEquiv.symm (σ.symm 0)).1
  set c₀ := (gridEquiv.symm (σ.symm 0)).2
  have h01 := hstep_row σ 0 r₀
  have h12 : (permMatrix a (σ * rowSwap 0 r₀)).det = (permMatrix a (step1 σ)).det ∨
      (permMatrix a (σ * rowSwap 0 r₀)).det = -(permMatrix a (step1 σ)).det :=
    hstep_col (σ * rowSwap 0 r₀) 0 c₀
  have h23 : (permMatrix a (step1 σ)).det = (permMatrix a (step2 (step1 σ))).det ∨
      (permMatrix a (step1 σ)).det = -(permMatrix a (step2 (step1 σ))).det := by
    unfold step2
    split_ifs
    · exact hstep_col (step1 σ) 1 2
    · exact Or.inl rfl
  have h34 : (permMatrix a (step2 (step1 σ))).det = (permMatrix a (step3 (step2 (step1 σ)))).det ∨
      (permMatrix a (step2 (step1 σ))).det = -(permMatrix a (step3 (step2 (step1 σ)))).det := by
    unfold step3
    split_ifs
    · exact hstep_row (step2 (step1 σ)) 1 2
    · exact Or.inl rfl
  have h45 : (permMatrix a (step3 (step2 (step1 σ)))).det =
        (permMatrix a (step4 (step3 (step2 (step1 σ))))).det ∨
      (permMatrix a (step3 (step2 (step1 σ)))).det =
        -(permMatrix a (step4 (step3 (step2 (step1 σ))))).det := by
    unfold step4
    split_ifs
    · exact Or.inl (det_permMatrix_transPerm a _).symm
    · exact Or.inl rfl
  exact hpm_trans _ _ _ (hpm_trans _ _ _ (hpm_trans _ _ _ (hpm_trans _ _ _ h01 h12) h23) h34) h45

private lemma card_detSet_le (a : Fin 9 → ℕ) : (detSet a).card ≤ 10080 := by
  let Spos : Finset ℤ := Finset.univ.image fun τ : CanonPerm => (permMatrix a τ.val).det
  let Sneg : Finset ℤ := Finset.univ.image fun τ : CanonPerm => -(permMatrix a τ.val).det
  have hsub : detSet a ⊆ Spos ∪ Sneg := by
    intro d hd
    rcases Finset.mem_image.mp hd with ⟨σ, _, rfl⟩
    rw [Finset.mem_union]
    rcases det_eq_pm_canon a σ with h | h
    · left
      exact Finset.mem_image.mpr ⟨(toCanonData σ).1, Finset.mem_univ _, h.symm⟩
    · right
      exact Finset.mem_image.mpr ⟨(toCanonData σ).1, Finset.mem_univ _, h.symm⟩
  calc
    (detSet a).card ≤ (Spos ∪ Sneg).card := Finset.card_le_card hsub
    _ ≤ Spos.card + Sneg.card := Finset.card_union_le _ _
    _ ≤ Finset.univ.card + Finset.univ.card :=
      Nat.add_le_add Finset.card_image_le Finset.card_image_le
    _ = 5040 + 5040 := by simp [card_canonPerm]
    _ = 10080 := by norm_num

private lemma card_posDetSet_le (a : Fin 9 → ℕ) : (posDetSet a).card ≤ 5040 := by
  let Sabs : Finset ℤ := Finset.univ.image fun τ : CanonPerm => |(permMatrix a τ.val).det|
  have hsub : posDetSet a ⊆ Sabs := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_mem, hd_pos⟩
    rcases Finset.mem_image.mp hd_mem with ⟨σ, _, rfl⟩
    refine Finset.mem_image.mpr ⟨(toCanonData σ).1, Finset.mem_univ _, ?_⟩
    rcases det_eq_pm_canon a σ with h | h
    · rw [← h, abs_of_pos hd_pos]
    · have hneg : (permMatrix a (toCanonData σ).1.val).det = -(permMatrix a σ).det := by omega
      rw [hneg, abs_neg, abs_of_pos hd_pos]
  calc
    (posDetSet a).card ≤ Sabs.card := Finset.card_le_card hsub
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = 5040 := by simp [card_canonPerm]

private lemma two_mul_card_posDetSet_le (a : Fin 9 → ℕ) :
    2 * (posDetSet a).card ≤ (detSet a).card := by
  let Sneg : Finset ℤ := (posDetSet a).image fun d => -d
  have hdisj : Disjoint (posDetSet a) Sneg := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have hpos : 0 < d := (Finset.mem_filter.mp hd1).2
    rcases Finset.mem_image.mp hd2 with ⟨x, hx, rfl⟩
    have hxpos : 0 < x := (Finset.mem_filter.mp hx).2
    omega
  have hsub : posDetSet a ∪ Sneg ⊆ detSet a := by
    intro d hd
    rcases Finset.mem_union.mp hd with hd1 | hd2
    · exact (Finset.mem_filter.mp hd1).1
    · rcases Finset.mem_image.mp hd2 with ⟨x, hx, rfl⟩
      exact neg_mem_detSet a (Finset.mem_filter.mp hx).1
  have hcard_neg : Sneg.card = (posDetSet a).card :=
    Finset.card_image_of_injective _ neg_injective
  calc
    2 * (posDetSet a).card = (posDetSet a).card + Sneg.card := by omega
    _ = (posDetSet a ∪ Sneg).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (detSet a).card := Finset.card_le_card hsub

/-!
## Part 2: Counterexample A316601 and soundness of the 5040-witness checker
-/

private def a316601 : Fin 9 → ℕ :=
  ![0, 3, 19, 65, 75, 83, 88, 93, 94]

private def w10 : ℕ → ℕ
  | 0 => 1 | 1 => 10 | 2 => 100 | 3 => 1000
  | 4 => 10000 | 5 => 100000 | 6 => 1000000 | _ => 10000000

private def valA : ℕ → ℕ
  | 0 => 3 | 1 => 19 | 2 => 65 | 3 => 75
  | 4 => 83 | 5 => 88 | 6 => 93 | _ => 94

private lemma valA_eq (x : ℕ) (hx : x < 8) : valA x = a316601 ⟨x + 1, by omega⟩ := by
  interval_cases x <;> rfl

private def wMod (k x : ℕ) : ℕ :=
  if x < k then w10 x else 0

private lemma w10_mod_eq (k x : ℕ) (hk : k < 8) (hx : x < 8) (hne : x ≠ k) :
    w10 x % 10 ^ (k + 1) = wMod k x % 10 ^ (k + 1) ∧ 10 * wMod k x ≤ 10 ^ k := by
  interval_cases k <;> interval_cases x <;> simp [w10, wMod] at hne ⊢

private lemma w10_sum_surj (x1 x2 x3 x4 x5 x6 x7 x8 : ℕ)
    (h1 : x1 < 8) (h2 : x2 < 8) (h3 : x3 < 8) (h4 : x4 < 8)
    (h5 : x5 < 8) (h6 : x6 < 8) (h7 : x7 < 8) (h8 : x8 < 8)
    (hsum : w10 x1 + w10 x2 + w10 x3 + w10 x4 + w10 x5 + w10 x6 + w10 x7 + w10 x8 = 11111111)
    (k : ℕ) (hk : k < 8) :
    x1 = k ∨ x2 = k ∨ x3 = k ∨ x4 = k ∨ x5 = k ∨ x6 = k ∨ x7 = k ∨ x8 = k := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨ne1, ne2, ne3, ne4, ne5, ne6, ne7, ne8⟩
  have m1 := w10_mod_eq k x1 hk h1 ne1
  have m2 := w10_mod_eq k x2 hk h2 ne2
  have m3 := w10_mod_eq k x3 hk h3 ne3
  have m4 := w10_mod_eq k x4 hk h4 ne4
  have m5 := w10_mod_eq k x5 hk h5 ne5
  have m6 := w10_mod_eq k x6 hk h6 ne6
  have m7 := w10_mod_eq k x7 hk h7 ne7
  have m8 := w10_mod_eq k x8 hk h8 ne8
  let M := 10 ^ (k + 1)
  have hmod_add : ∀ u v u' v' : ℕ, u % M = u' % M → v % M = v' % M →
      (u + v) % M = (u' + v') % M := by
    intro u v u' v' hu hv
    rw [Nat.add_mod, hu, hv, ← Nat.add_mod]
  have hSmod : (w10 x1 + w10 x2 + w10 x3 + w10 x4 + w10 x5 + w10 x6 + w10 x7 + w10 x8) % M =
      (wMod k x1 + wMod k x2 + wMod k x3 + wMod k x4 +
       wMod k x5 + wMod k x6 + wMod k x7 + wMod k x8) % M := by
    exact hmod_add _ _ _ _
      (hmod_add _ _ _ _
        (hmod_add _ _ _ _
          (hmod_add _ _ _ _
            (hmod_add _ _ _ _
              (hmod_add _ _ _ _
                (hmod_add _ _ _ _ m1.1 m2.1) m3.1) m4.1) m5.1) m6.1) m7.1) m8.1
  rw [hsum] at hSmod
  have hbound : wMod k x1 + wMod k x2 + wMod k x3 + wMod k x4 +
      wMod k x5 + wMod k x6 + wMod k x7 + wMod k x8 < 10 ^ k := by
    have h10 : 10 * (wMod k x1 + wMod k x2 + wMod k x3 + wMod k x4 +
        wMod k x5 + wMod k x6 + wMod k x7 + wMod k x8) ≤ 8 * 10 ^ k := by omega
    have hpos : 0 < 10 ^ k := by positivity
    omega
  have hlt : (11111111 : ℕ) % M < 10 ^ k := by
    rw [hSmod]
    exact lt_of_le_of_lt (Nat.mod_le _ _) hbound
  have hge : 10 ^ k ≤ (11111111 : ℕ) % 10 ^ (k + 1) := by
    interval_cases k <;> decide
  exact absurd hlt (not_lt.mpr hge)

private lemma code_det_mem_detSet (x1 x2 x3 x4 x5 x6 x7 x8 : ℕ)
    (h1 : x1 < 8) (h2 : x2 < 8) (h3 : x3 < 8) (h4 : x4 < 8)
    (h5 : x5 < 8) (h6 : x6 < 8) (h7 : x7 < 8) (h8 : x8 < 8)
    (hsum : w10 x1 + w10 x2 + w10 x3 + w10 x4 + w10 x5 + w10 x6 + w10 x7 + w10 x8 = 11111111) :
    ((valA x2 * valA x3 * valA x7 + valA x1 * valA x5 * valA x6 : ℕ) : ℤ) -
      ((valA x2 * valA x4 * valA x6 + valA x1 * valA x3 * valA x8 : ℕ) : ℤ) ∈
      detSet a316601 := by
  let f : Fin 9 → Fin 9 := fun i =>
    match i.val with
    | 0 => ⟨0, by omega⟩
    | 1 => ⟨x1 + 1, by omega⟩
    | 2 => ⟨x2 + 1, by omega⟩
    | 3 => ⟨x3 + 1, by omega⟩
    | 4 => ⟨x4 + 1, by omega⟩
    | 5 => ⟨x5 + 1, by omega⟩
    | 6 => ⟨x6 + 1, by omega⟩
    | 7 => ⟨x7 + 1, by omega⟩
    | _ => ⟨x8 + 1, by omega⟩
  have hsurj : Function.Surjective f := by
    intro y
    rcases y with ⟨y, hy⟩
    cases y with
    | zero => exact ⟨⟨0, by omega⟩, rfl⟩
    | succ k =>
      have hk : k < 8 := by omega
      rcases w10_sum_surj x1 x2 x3 x4 x5 x6 x7 x8 h1 h2 h3 h4 h5 h6 h7 h8 hsum k hk with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨⟨1, by omega⟩, rfl⟩
      · exact ⟨⟨2, by omega⟩, rfl⟩
      · exact ⟨⟨3, by omega⟩, rfl⟩
      · exact ⟨⟨4, by omega⟩, rfl⟩
      · exact ⟨⟨5, by omega⟩, rfl⟩
      · exact ⟨⟨6, by omega⟩, rfl⟩
      · exact ⟨⟨7, by omega⟩, rfl⟩
      · exact ⟨⟨8, by omega⟩, rfl⟩
  let σ : Equiv.Perm (Fin 9) := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine Finset.mem_image.mpr ⟨σ, Finset.mem_univ _, ?_⟩
  rw [Matrix.det_fin_three]
  have h00 : permMatrix a316601 σ 0 0 = 0 := rfl
  have h01 : permMatrix a316601 σ 0 1 = (valA x1 : ℤ) := by
    change (a316601 ⟨x1 + 1, by omega⟩ : ℤ) = (valA x1 : ℤ); rw [valA_eq x1 h1]
  have h02 : permMatrix a316601 σ 0 2 = (valA x2 : ℤ) := by
    change (a316601 ⟨x2 + 1, by omega⟩ : ℤ) = (valA x2 : ℤ); rw [valA_eq x2 h2]
  have h10 : permMatrix a316601 σ 1 0 = (valA x3 : ℤ) := by
    change (a316601 ⟨x3 + 1, by omega⟩ : ℤ) = (valA x3 : ℤ); rw [valA_eq x3 h3]
  have h11 : permMatrix a316601 σ 1 1 = (valA x4 : ℤ) := by
    change (a316601 ⟨x4 + 1, by omega⟩ : ℤ) = (valA x4 : ℤ); rw [valA_eq x4 h4]
  have h12 : permMatrix a316601 σ 1 2 = (valA x5 : ℤ) := by
    change (a316601 ⟨x5 + 1, by omega⟩ : ℤ) = (valA x5 : ℤ); rw [valA_eq x5 h5]
  have h20 : permMatrix a316601 σ 2 0 = (valA x6 : ℤ) := by
    change (a316601 ⟨x6 + 1, by omega⟩ : ℤ) = (valA x6 : ℤ); rw [valA_eq x6 h6]
  have h21 : permMatrix a316601 σ 2 1 = (valA x7 : ℤ) := by
    change (a316601 ⟨x7 + 1, by omega⟩ : ℤ) = (valA x7 : ℤ); rw [valA_eq x7 h7]
  have h22 : permMatrix a316601 σ 2 2 = (valA x8 : ℤ) := by
    change (a316601 ⟨x8 + 1, by omega⟩ : ℤ) = (valA x8 : ℤ); rw [valA_eq x8 h8]
  rw [h00, h01, h02, h10, h11, h12, h20, h21, h22]
  push_cast
  ring

private def checkList : List ℕ → ℕ → ℕ → Bool
  | [], prev, last => prev == last
  | c :: cs, prev, last =>
    let x1 := c % 8; let c := c / 8
    let x2 := c % 8; let c := c / 8
    let x3 := c % 8; let c := c / 8
    let x4 := c % 8; let c := c / 8
    let x5 := c % 8; let c := c / 8
    let x6 := c % 8; let c := c / 8
    let x7 := c % 8; let x8 := (c / 8) % 8
    if w10 x1 + w10 x2 + w10 x3 + w10 x4 + w10 x5 + w10 x6 + w10 x7 + w10 x8 == 11111111 then
      let v1 := valA x1; let v2 := valA x2; let v3 := valA x3; let v4 := valA x4
      let v5 := valA x5; let v6 := valA x6; let v7 := valA x7; let v8 := valA x8
      let pos := v2 * v3 * v7 + v1 * v5 * v6
      let neg := v2 * v4 * v6 + v1 * v3 * v8
      if prev + neg < pos then checkList cs (pos - neg) last else false
    else false

private def HasDetsIn (a b n : ℕ) : Prop :=
  a ≤ b ∧ ∃ S : Finset ℤ, S ⊆ posDetSet a316601 ∧ S.card = n ∧
    ∀ d ∈ S, (a : ℤ) < d ∧ d ≤ (b : ℤ)

private lemma hasDetsIn_merge {a b c n₁ n₂ : ℕ}
    (h₁ : HasDetsIn a b n₁) (h₂ : HasDetsIn b c n₂) :
    HasDetsIn a c (n₁ + n₂) := by
  rcases h₁ with ⟨hab, S₁, hsub₁, hcard₁, hbnd₁⟩
  rcases h₂ with ⟨hbc, S₂, hsub₂, hcard₂, hbnd₂⟩
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    have h1 := (hbnd₁ d hd₁).2
    have h2 := (hbnd₂ d hd₂).1
    omega
  refine ⟨le_trans hab hbc, S₁ ∪ S₂, Finset.union_subset hsub₁ hsub₂, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hdisj, hcard₁, hcard₂]
  · intro d hd
    rcases Finset.mem_union.mp hd with hd₁ | hd₂
    · have h1 := hbnd₁ d hd₁; omega
    · have h2 := hbnd₂ d hd₂; omega

private lemma checkList_sound : ∀ (cs : List ℕ) (prev last : ℕ),
    checkList cs prev last = true → HasDetsIn prev last cs.length
  | [], prev, last, h => by
    simp only [checkList, beq_iff_eq] at h
    exact ⟨by omega, ∅, Finset.empty_subset _, rfl, fun _ hm => absurd hm (Finset.notMem_empty _)⟩
  | c :: cs, prev, last, h => by
    dsimp only [checkList] at h
    split_ifs at h with hsum hlt
    · simp only [beq_iff_eq] at hsum
      set x1 := c % 8
      set x2 := (c / 8) % 8
      set x3 := (c / 8 / 8) % 8
      set x4 := (c / 8 / 8 / 8) % 8
      set x5 := (c / 8 / 8 / 8 / 8) % 8
      set x6 := (c / 8 / 8 / 8 / 8 / 8) % 8
      set x7 := (c / 8 / 8 / 8 / 8 / 8 / 8) % 8
      set x8 := (c / 8 / 8 / 8 / 8 / 8 / 8 / 8) % 8
      set pos := valA x2 * valA x3 * valA x7 + valA x1 * valA x5 * valA x6
      set neg := valA x2 * valA x4 * valA x6 + valA x1 * valA x3 * valA x8
      set d := pos - neg
      have hdet_mem : ((pos : ℤ) - (neg : ℤ)) ∈ detSet a316601 :=
        code_det_mem_detSet x1 x2 x3 x4 x5 x6 x7 x8
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
          (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hsum
      have hd_cast : (d : ℤ) = (pos : ℤ) - (neg : ℤ) := by
        dsimp only [d]
        omega
      have hd_pos : 0 < (d : ℤ) := by omega
      have hd_in : (d : ℤ) ∈ posDetSet a316601 := by
        rw [posDetSet, Finset.mem_filter]
        exact ⟨hd_cast ▸ hdet_mem, hd_pos⟩
      obtain ⟨hd_le_last, S', hS'_sub, hS'_card, hS'_bnd⟩ := checkList_sound cs d last h
      have hnotmem : (d : ℤ) ∉ S' := by
        intro hmem
        have := (hS'_bnd (d : ℤ) hmem).1
        omega
      refine ⟨by omega, insert (d : ℤ) S', Finset.insert_subset_iff.mpr ⟨hd_in, hS'_sub⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnotmem, hS'_card, List.length_cons]
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · omega
        · have hyb := hS'_bnd y hy'
          omega

/-!
## Part 3: The 5040 sorted determinant witnesses for A316601 (20 chunks of 252)
-/

set_option maxRecDepth 4096 in
private def chunk0 : List ℕ := [5139400, 2750888, 1550577, 3772258, 16406152, 15827882, 11474232, 5175688, 11340273, 11628232, 12187784, 5408753, 6484786, 11607288, 8856043, 15834448, 392546, 13455176, 16197384, 510874, 3823288, 3042256, 5171656, 11404785, 15057266, 2315747, 12445832, 14571144, 3799208, 679833, 702905, 15931216, 670705, 15551816, 11631816, 1257305, 11764466, 743225, 16096528, 2783144, 1519385, 444346, 4090576, 990178, 1003345, 2258347, 11736312, 7745416, 5929672, 759668, 3074512, 5178236, 11644808, 12220040, 1026977, 1527505, 1289561, 6131041, 1267385, 16193296, 1728153, 1751225, 10029817, 1551641, 1981105, 478170, 8007496, 436212, 6187720, 2742768, 4122832, 3901282, 7671097, 12478088, 13620488, 3831464, 2348451, 5961928, 1035601, 417690, 1813217, 6227809, 15559432, 15684872, 13979336, 993657, 7842184, 10126585, 1559761, 13466376, 780633, 3247034, 13340971, 6219976, 7800121, 16321305, 1517817, 4053168, 12168968, 2746856, 11644360, 9269064, 7744968, 16075976, 8104264, 2775024, 13882568, 2038498, 3509730, 1566873, 12988794, 11773832, 11527432, 15821512, 15339891, 16418073, 4350955, 726908, 3376499, 15946952, 8269128, 5868345, 9272648, 13728456, 4057256, 16090018, 3311546, 7809480, 4085424, 13730794, 2779112, 5932857, 11498760, 5652360, 3804122, 11358088, 13616456, 11731706, 387450, 481082, 12430600, 5369672, 11789512, 7741328, 4408187, 12960122, 444402, 9793224, 5914440, 16320745, 8333640, 15680840, 3836378, 702961, 11741128, 10291953, 12297992, 4066202, 962017, 7838096, 4089512, 5631752, 15838088, 10740450, 3606498, 8003408, 16385257, 11760840, 10891762, 8888747, 4098458, 14582498, 9339890, 9796808, 5373256, 5749128, 2010337, 3247090, 8100176, 10388721, 9265032, 11357640, 2013361, 12159441, 5349232, 15656200, 5651912, 751961, 12191697, 5635336, 13741000, 10711778, 6011208, 13563144, 417242, 925610, 5611312, 14140616, 5478256, 12527368, 6176072, 10863090, 15902600, 12421521, 1538201, 16362248, 513842, 16205000, 9768857, 679385, 13713224, 7409577, 5740336, 12144328, 12453777, 9264584, 3311602, 6546274, 15918280, 9809800, 5716424, 14486297, 13825224, 6130481, 4033890, 9430344, 454426, 15809864, 13805512, 15551368, 3343739, 5498696, 9339834, 3638579, 13975304, 9930137, 10071880, 6240584, 6194993, 14527240, 5365640, 1989785, 7570857, 6517602, 14583065, 650041, 4440947, 13992930, 9401672, 5760776, 10051272, 5145588]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok0 : checkList chunk0 0 14936 = true := rfl
set_option maxRecDepth 4096 in
private lemma len0 : chunk0.length = 252 := rfl
private lemma dets0 : HasDetsIn 0 14936 252 := len0 ▸ checkList_sound chunk0 0 14936 ok0
set_option maxRecDepth 4096 in
private def chunk1 : List ℕ := [16426760, 1711850, 16071944, 13454280, 5644184, 11519368, 5470024, 10891706, 994273, 12405960, 1174201, 780073, 9809352, 5740952, 12190682, 15558984, 5906264, 5732104, 5889800, 2042593, 13465928, 9938824, 1304233, 14485737, 14591752, 6003032, 9954504, 4130658, 651105, 654129, 5365192, 3771194, 10333512, 15372595, 11486664, 4354987, 10312904, 10863034, 391538, 978705, 14550249, 10200904, 5348728, 9426312, 9925832, 1240785, 1178289, 1437345, 5145532, 13242747, 16337608, 5610808, 9272200, 5445496, 501676, 15122842, 13874504, 6151432, 9906120, 5494664, 7740880, 15648136, 771953, 13442912, 3835706, 16083144, 9268168, 12288738, 15938888, 12305608, 5707576, 776601, 7805392, 9393608, 13990088, 15094170, 10030937, 14502600, 11616136, 14136584, 13025754, 1558193, 10430280, 8265040, 15554952, 13551048, 3605819, 7434056, 15623496, 6018824, 16200968, 8329552, 13604192, 12452762, 2352427, 1824921, 468972, 13530440, 12997082, 5461960, 5623688, 10192217, 7696136, 751401, 8006600, 13457864, 7437640, 12534984, 9768409, 10212552, 8268680, 5885768, 2973488, 11615688, 11640720, 12140296, 8038856, 1275561, 10191706, 13967072, 10058440, 2977576, 8300936, 7699720, 3235568, 739193, 15827826, 11368840, 4033330, 3239656, 6248200, 9897433, 509866, 5372808, 11769744, 7409129, 929705, 642985, 16434376, 10316488, 11364808, 654689, 421722, 16147656, 15539552, 10441928, 1525433, 5623240, 16122610, 982289, 14128352, 1022378, 925162, 14054600, 5368776, 1715945, 9368968, 1244369, 16099720, 15619464, 12164880, 7538153, 458010, 16341192, 1440929, 12401928, 1691305, 6147400, 5896968, 8643306, 14599368, 15809416, 9364936, 4097842, 4350843, 15668576, 477162, 7430024, 5752712, 12126457, 12293904, 7933737, 16361800, 13522376, 11777416, 16131976, 15538992, 14002632, 2323755, 9248624, 6155016, 10953019, 12518114, 5913544, 14506184, 6014792, 12190969, 6175624, 5643736, 8614634, 5437320, 13712328, 13441848, 1043217, 6546218, 5708248, 2287075, 12155080, 15635760, 16394056, 16063712, 8095017, 1808618, 1305297, 13275451, 5945800, 14034888, 11433352, 14526792, 6207880, 1973482, 9409904, 6167896, 7954184, 5433288, 7595336, 16333576, 13538616, 2972984, 7429576, 2981160, 743897, 5720008, 11744712, 15801072, 6232408, 12413128, 11429320, 3235064, 12301576, 5961480, 3243240, 10155208, 6517546, 16192736, 3376555, 7857416, 13703928, 7566664, 14559048, 9772784, 6244168]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok1 : checkList chunk1 14936 30640 = true := rfl
set_option maxRecDepth 4096 in
private lemma len1 : chunk1.length = 252 := rfl
private lemma dets1 : HasDetsIn 14936 30640 252 := len1 ▸ checkList_sound chunk1 14936 30640 ok1
set_option maxRecDepth 4096 in
private def chunk2 : List ℕ := [3134768, 16405704, 15897840, 9781128, 10985779, 14498568, 2054297, 10413256, 6726132, 6219528, 3396848, 10421082, 15151458, 7828744, 15906184, 13800696, 3138856, 8215816, 10070984, 10292569, 3400936, 10043208, 10333064, 12388593, 9934064, 4412387, 12530952, 3272528, 14570696, 3534608, 16384746, 13809096, 11640272, 3256176, 12453105, 3518256, 9780680, 10421593, 12219592, 9248120, 1014545, 1261393, 4354931, 11737040, 1523473, 16430344, 10135496, 7591304, 1276625, 7688072, 10397576, 12477640, 14025466, 10304840, 13730682, 7437192, 1293649, 388066, 9377144, 1555729, 7950152, 15065442, 12426512, 14595336, 2291107, 425306, 8855931, 7433160, 759724, 647073, 8115464, 3102008, 7558600, 642537, 3385200, 6726076, 12523280, 3364088, 9772280, 3647280, 3110184, 7687624, 9942408, 714553, 3276112, 415674, 12167624, 7961352, 989674, 3401552, 3372264, 3538192, 12429704, 16352098, 3663632, 1026473, 3555216, 929257, 1695393, 1952937, 3817296, 1238713, 10204488, 8211784, 9901304, 392098, 8219400, 1812713, 12199880, 8344840, 1977577, 12461960, 15820616, 3551128, 8888691, 3813208, 9909704, 13727560, 8195369, 4383715, 5634440, 10126298, 718641, 3255672, 3651984, 10957282, 3517752, 16082696, 3914064, 5884872, 5896520, 6146952, 13989640, 10433864, 2037994, 16071048, 1242801, 5630408, 3343851, 8324393, 13087074, 3647896, 7533960, 7849352, 4445091, 3909976, 15852872, 5666696, 3372880, 6154568, 13759816, 16333128, 3634960, 11145715, 7529928, 8111432, 13973960, 7671713, 5928776, 415730, 452410, 16114952, 5662664, 15118642, 3352440, 8058120, 14021896, 5949384, 7816648, 3614520, 387562, 14549738, 3900715, 6211464, 14498120, 6186824, 15816584, 7832993, 5349288, 2352483, 10871266, 8316168, 16135560, 8340808, 10388378, 5478312, 12972386, 13719496, 16058777, 16397640, 5873448, 14038472, 727020, 15061298, 15848840, 16340744, 16123289, 391594, 11630472, 6002472, 646625, 687001, 10042312, 14562632, 10304392, 11626440, 1220506, 970641, 13751752, 6758892, 3554768, 5888456, 11145659, 6150536, 10989986, 4078928, 14505736, 1957025, 518938, 1735321, 1756881, 7698824, 2323811, 16373000, 7933793, 12154632, 993769, 11662728, 13021498, 780129, 15834000, 11345824, 14517090, 1744666, 5920712, 4387747, 3619280, 7960904, 15898512, 6182792, 7694792, 2042089, 11658696, 682969, 12412680, 4143440, 1566369, 8095073, 14537992, 3550680, 7949256, 11507104]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok2 : checkList chunk2 30640 52601 = true := rfl
set_option maxRecDepth 4096 in
private lemma len2 : chunk2.length = 252 := rfl
private lemma dets2 : HasDetsIn 30640 52601 252 := len2 ▸ checkList_sound chunk2 30640 52601 ok2
set_option maxRecDepth 4096 in
private def chunk3 : List ℕ := [4074840, 8211336, 16074632, 8218952, 12186888, 13961689, 12138952, 1993369, 924602, 16358160, 12401032, 2977632, 10139080, 10401160, 16336712, 16089906, 3615192, 10875298, 16422672, 12964154, 456498, 14026201, 772009, 13977544, 3501792, 4139352, 7671265, 12444936, 9805712, 16106888, 7763336, 12132064, 16320857, 9934736, 10067792, 1820329, 14501704, 13736912, 7800289, 1285018, 490266, 419706, 8025416, 9248680, 7759304, 16368968, 16385369, 2969456, 751457, 13801424, 1710842, 14009800, 10196816, 4130091, 12293344, 719257, 12203464, 3493616, 12465544, 3268496, 8283464, 9795464, 8046024, 1537697, 9409960, 8308104, 1809178, 3792656, 1035153, 14533960, 5348840, 6791596, 1767577, 7408569, 14523152, 9791432, 10057544, 2981216, 7952840, 956858, 1821393, 970193, 5445608, 8214920, 14587664, 3505376, 7505337, 15151402, 9114091, 924658, 2980656, 715225, 10315592, 3638691, 2018513, 641977, 9827720, 6135080, 2976568, 3242736, 10034920, 3238648, 16352042, 9929458, 11243827, 1220058, 3138912, 6231848, 1224601, 9823688, 10089800, 9146795, 2025625, 11345376, 1690297, 1748761, 3663072, 10196200, 3397520, 1743098, 8195425, 2968952, 7408625, 8827378, 694204, 946001, 10347848, 3921680, 2006298, 11474400, 3130736, 14485849, 3493112, 1470161, 1972978, 8017352, 8279432, 7505393, 3654896, 8324449, 12142536, 14550361, 12404616, 9805264, 739305, 15065386, 13992762, 11211067, 5868513, 9902032, 928697, 4412219, 423794, 10329424, 5933025, 956914, 2049705, 514458, 8770034, 3077424, 6130593, 10049480, 3110240, 3073336, 1714937, 12393696, 12174792, 642033, 10311560, 3339504, 1002449, 12436872, 10426192, 3335416, 9896698, 1252314, 3900771, 6195105, 3634400, 3256232, 3268048, 776097, 15155546, 8827322, 481754, 2050769, 13705048, 9248232, 3780392, 4054288, 12522720, 1952433, 1289113, 420826, 694260, 10081736, 1813273, 11633650, 2038554, 1824417, 13967128, 10343816, 3097976, 9377256, 10191594, 13866328, 517930, 2005234, 13087018, 949585, 15098202, 3622136, 1473745, 14128408, 3605987, 3385256, 8769978, 15796081, 960953, 3909416, 4444979, 3364816, 15828337, 15801688, 7932729, 10296552, 1747193, 928753, 5605817, 4151056, 424858, 5638073, 14517034, 11633594, 1977073, 7016940, 8029497, 1224153, 16063768, 15930712, 10425576, 3311035, 2010393, 4383547, 12972330, 16192792, 3771362, 7049644, 13698937, 489258, 8002512, 10961370]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok3 : checkList chunk3 52601 77080 = true := rfl
set_option maxRecDepth 4096 in
private lemma len3 : chunk3.length = 252 := rfl
private lemma dets3 : HasDetsIn 52601 77080 252 := len3 ▸ checkList_sound chunk3 52601 77080 ok3
set_option maxRecDepth 4096 in
private def chunk4 : List ℕ := [13731193, 8264592, 8034768, 4033442, 8296848, 743393, 10420970, 5605873, 3835874, 8860138, 5638129, 8194865, 10904026, 13091162, 3311091, 961009, 941969, 5867897, 2053793, 649593, 4097954, 5900153, 5611424, 4130147, 8291633, 1728209, 2009329, 1256409, 513954, 5873504, 706489, 5740448, 1435833, 16058161, 2042649, 15539104, 13005146, 16090417, 653681, 3255784, 10030041, 6002528, 654241, 4042024, 1754809, 481250, 1042769, 15635872, 1439921, 10126809, 4387635, 8774122, 2973600, 1566929, 10292121, 3508666, 9081331, 1228689, 1702561, 12157922, 3759840, 1752849, 6758780, 10388889, 13961017, 3540922, 3352552, 13993273, 6130033, 4138792, 6162289, 650209, 10994074, 16325344, 2969512, 7570346, 3526544, 8892842, 3788624, 706545, 13442016, 15796137, 3755752, 16422112, 1960609, 1014097, 15828393, 3275664, 6791540, 3508722, 10908058, 1538257, 3799824, 13538784, 3835195, 2016945, 5473195, 9081275, 941521, 12420002, 3770746, 3540978, 15538544, 7537642, 1989841, 3134880, 518490, 5348280, 3803002, 3655568, 9146739, 15603056, 5412792, 3917648, 8778154, 3340176, 3921120, 13441400, 1293201, 419818, 3864336, 14490336, 1817361, 5872440, 13505912, 5610976, 3271632, 5440491, 5936952, 681849, 3130792, 5905368, 4057872, 6167448, 14587104, 5937624, 12190458, 16062704, 5707744, 6199704, 6135136, 7413616, 4097331, 13699049, 1228241, 2973152, 3917032, 1468089, 16127216, 13731305, 6231904, 2014481, 7832482, 13965560, 7675696, 12452594, 9113979, 685937, 4021472, 4032882, 7574896, 423850, 14030072, 6984180, 3336144, 15634850, 489818, 12126681, 1472177, 3526096, 7836976, 5348336, 4065138, 4122384, 4050256, 1038737, 5412848, 9247672, 12191193, 5735331, 1154930, 1824977, 12388761, 2969064, 15896986, 453082, 7799778, 11607960, 9344440, 6134576, 1417010, 12453273, 4449123, 4017384, 6199088, 10957114, 11769240, 15667554, 4420451, 3622864, 7413112, 1260497, 4147024, 12132120, 7570290, 5702627, 3102176, 3239768, 3501848, 2046737, 10033912, 645561, 6984124, 7675192, 3518368, 13537762, 4150496, 3780448, 7542136, 10989874, 9247728, 15929690, 12293400, 457114, 10130680, 517986, 1693881, 7804216, 9344496, 5473139, 16095632, 10871098, 16320297, 13799898, 718753, 16127888, 7049588, 3098088, 16352553, 1154426, 1006033, 3816400, 16357712, 4078480, 3647392, 16389968, 4146408, 1416506, 1767073, 3909472, 2054353, 3243352]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok4 : checkList chunk4 77080 107739 = true := rfl
set_option maxRecDepth 4096 in
private lemma len4 : chunk4.length = 252 := rfl
private lemma dets4 : HasDetsIn 77080 107739 252 := len4 ▸ checkList_sound chunk4 77080 107739 ok4
set_option maxRecDepth 4096 in
private def chunk5 : List ℕ := [3848656, 4110736, 3505432, 13603170, 10296048, 10875186, 645617, 714721, 8860026, 7537530, 5868009, 10392816, 5900265, 7016828, 11607512, 3401048, 13865306, 6130089, 489314, 1956017, 10126074, 3663128, 13998544, 2025121, 1159025, 6162345, 1421105, 14030800, 16058273, 11736536, 5440379, 10388210, 8892786, 14522704, 653737, 16090529, 1449882, 14554960, 12393752, 1711962, 452578, 1702057, 3255224, 14485289, 8774010, 876337, 3779384, 1138417, 12522776, 14517545, 11601849, 3372376, 4449067, 3634456, 11634105, 15538600, 677817, 3517920, 3319736, 649705, 2980768, 4042080, 4420395, 15603112, 3843896, 8778098, 1726137, 3767008, 456610, 1158521, 3812312, 1960105, 4074392, 11601905, 1420601, 11634161, 13961185, 3844568, 4106648, 3770858, 10066896, 13993441, 880425, 10328976, 8094562, 3614688, 7932897, 3227504, 1142505, 4138848, 10131408, 875833, 3489584, 3255280, 10393488, 16320353, 4032938, 1137913, 949137, 3803114, 16324840, 4041520, 16352609, 8029665, 8194977, 15159578, 1283954, 1735377, 16389352, 677873, 4065194, 13441512, 2976736, 5997411, 15130906, 8291745, 1546034, 3319792, 3077536, 13506024, 4106032, 4025056, 7413672, 1988273, 15122674, 3863776, 945105, 2980208, 1449434, 1453977, 1993425, 15094002, 7574952, 3504368, 1716057, 15602090, 2976120, 1546650, 7937832, 1973594, 7832370, 685993, 3500280, 3388784, 884009, 15801240, 3650864, 1808730, 1146089, 11344312, 3227000, 3489080, 8099112, 14489832, 1251194, 1734313, 11408824, 15898008, 2968504, 7504882, 8323938, 16126362, 14554344, 3073504, 1513274, 5735219, 3754744, 14485345, 16325400, 3044720, 981393, 13025530, 4121824, 14517601, 15667498, 681961, 3568880, 3040632, 12157754, 1767633, 16422168, 5407731, 6226787, 12996858, 3564792, 7504826, 12126009, 12130552, 3235736, 13505002, 11344368, 12158265, 1992361, 12419890, 13095194, 3759896, 7670201, 1154986, 12195064, 977361, 13704152, 11408880, 7799610, 3356024, 7734713, 13037850, 2968560, 3618104, 3065272, 16191770, 1288049, 2025681, 5407675, 13800920, 1550129, 1679146, 4016880, 3851512, 8094506, 14029274, 9772952, 3835363, 14490392, 5702459, 12388145, 7413224, 7670257, 13603114, 10035032, 12420401, 9934232, 1458065, 12392688, 8868314, 1513946, 14587160, 1720145, 4097443, 7734769, 1453529, 5997355, 7542248, 12457200, 1977689, 8839642, 10196312, 11473378, 2038106, 1550745, 8199464, 11506082, 1812825]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok5 : checkList chunk5 107739 139724 = true := rfl
set_option maxRecDepth 4096 in
private lemma len5 : chunk5.length = 252 := rfl
private lemma dets5 : HasDetsIn 107739 139724 252 := len5 ▸ checkList_sound chunk5 107739 139724 ok5
set_option maxRecDepth 4096 in
private def chunk6 : List ℕ := [3397016, 3065328, 7932281, 3921176, 1255289, 14127386, 1517369, 8328488, 4113648, 11735514, 7996793, 11768218, 872305, 12163536, 3537296, 12425616, 3799376, 12195792, 3235288, 12457872, 1396465, 1175377, 4021528, 9798642, 1437457, 15155434, 8323882, 3569552, 8029154, 3831632, 8194417, 472444, 1159081, 1683241, 8258929, 15098090, 1154538, 8901018, 9772504, 6226731, 476539, 9798586, 3540411, 5932003, 3533264, 8843674, 10296664, 1457617, 9901528, 4057424, 1981777, 1940778, 871801, 1178961, 1395961, 10425688, 505204, 880481, 8291234, 1441041, 3565520, 3227560, 3364312, 1518041, 4089680, 1404641, 2042201, 10060778, 3751720, 4150552, 2980264, 3540467, 3787728, 4049808, 509299, 439740, 3766504, 6194083, 1554833, 1816913, 13091050, 7675808, 443835, 3802491, 15602034, 3852240, 4114320, 15634738, 7937888, 7837088, 10322858, 1284010, 884065, 3044776, 13005034, 3388840, 879417, 8099168, 1408225, 3913000, 1141497, 6734322, 3831016, 883505, 2976232, 439796, 1808170, 1145585, 6705650, 4024552, 16388442, 1158633, 2972088, 1944873, 16421146, 443891, 4064627, 3758328, 6734266, 3242904, 1522129, 1037617, 3040744, 2046289, 3767064, 1171345, 1299697, 5872608, 3227112, 6134688, 6705594, 1695505, 7932393, 5937120, 4013352, 4089064, 6199200, 3036600, 7996905, 8194473, 2972144, 3822840, 3493784, 3755864, 8258985, 4020464, 13537594, 7675360, 12126177, 13504890, 1004857, 12158433, 9766841, 1266937, 1417122, 9799097, 8199520, 15159522, 3238872, 7804384, 12388257, 1251306, 3339672, 4025112, 1679202, 1288105, 12420513, 3863832, 15130850, 3356136, 1812265, 5609912, 8328544, 3036656, 7412664, 5642168, 4142376, 5871992, 9766897, 2037546, 1041705, 4084976, 5904248, 1021300, 1303785, 9799153, 7509432, 14553434, 14586138, 7936824, 872361, 3655064, 1170897, 3917144, 8033592, 1658601, 1957137, 480571, 876449, 10060666, 3335640, 4121880, 10028921, 6767082, 7412720, 1662689, 5609968, 10061177, 10322802, 5642224, 988540, 1013033, 6134128, 7509488, 1304401, 1275113, 3493336, 1566481, 6166384, 3791312, 4053392, 4017496, 8198960, 6709738, 13095138, 3802603, 1153978, 505260, 15929578, 8295728, 513331, 3823568, 4085648, 10961146, 7734258, 13037794, 4064683, 472556, 10291057, 8028986, 16191714, 10323313, 1421217, 3489696, 1678138, 1683297, 3751776, 1416674, 509355, 4633076, 1255401, 1275729]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok6 : checkList chunk6 139724 182467 = true := rfl
set_option maxRecDepth 4096 in
private lemma len6 : chunk6.length = 252 := rfl
private lemma dets6 : HasDetsIn 139724 182467 252 := len6 ▸ checkList_sound chunk6 139724 182467 ok6
set_option maxRecDepth 4096 in
private def chunk7 : List ℕ := [8291122, 1537809, 2041641, 476651, 5637107, 1940834, 10903802, 5931835, 15831466, 7734202, 10993906, 6799786, 3622360, 16093602, 4146520, 6193971, 871913, 13865194, 415163, 1154034, 5637051, 16062872, 1920233, 1429393, 876001, 1691473, 3779552, 14127330, 4041632, 6713770, 4633020, 10907890, 16127384, 1924321, 3650976, 16324952, 1940274, 3913056, 7996394, 1033585, 16389464, 1557745, 3844064, 4106144, 11002138, 10973466, 5899243, 415219, 13734378, 1711066, 1546146, 1973146, 13996514, 1158073, 1808226, 1682233, 13965784, 8258474, 3516856, 3778936, 1000825, 11505970, 3489248, 14030296, 4013408, 1524985, 1420769, 14489944, 3549112, 1944929, 3811192, 1300369, 1218490, 10029033, 6161323, 1824529, 14554456, 10061289, 1428945, 3226552, 11407858, 10291113, 1953105, 1742650, 8905050, 3750712, 10323369, 8876378, 1743322, 976185, 2005402, 1130353, 1238265, 6771170, 1392433, 11473210, 1158129, 12292378, 1142617, 980273, 3516912, 1404697, 1944369, 1242353, 4041072, 6742498, 3618272, 4142432, 3549168, 1021356, 1178513, 4073328, 1041761, 12194266, 1702673, 1218546, 3323320, 1565921, 11407802, 3226608, 3847480, 9408938, 4012848, 9376234, 6766970, 1267665, 1513442, 2004786, 12521754, 4665836, 2053905, 15800176, 15896818, 1550241, 1715161, 1977241, 1812321, 1174481, 2037602, 15832432, 1146201, 451899, 1408281, 1960721, 1129849, 16062256, 1391929, 1719249, 1981329, 6709626, 16094512, 10034136, 9933210, 1013089, 10296216, 9900506, 6799730, 5872104, 16421090, 13703032, 12456346, 6803874, 6134184, 1537249, 5904360, 13735288, 3323376, 6166440, 7996282, 10130904, 10392984, 1222585, 4109616, 13965112, 6746530, 1746745, 419195, 13997368, 8258418, 6713714, 5899131, 1747417, 2009497, 988652, 6161267, 15831410, 1751505, 2013585, 4698540, 883617, 1222641, 871353, 16355682, 13799674, 2008881, 1669857, 1657593, 455987, 1558417, 1820497, 1517537, 2041697, 14586082, 1033641, 423283, 879585, 1819881, 871409, 1927905, 1919729, 3504536, 3766616, 878969, 883057, 1037729, 1403129, 1407217, 1138585, 1243025, 1662745, 1823969, 1767185, 1283443, 1525713, 2049873, 13734266, 1545523, 3569048, 3831128, 15800232, 1238993, 15832488, 3500504, 14520674, 4024664, 2025233, 9408882, 1130409, 1654569, 1000937, 12130776, 12392856, 16324392, 3779048, 4041128, 2049257, 12195288, 1250683, 4637171, 16356648, 12457368, 1512763]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok7 : checkList chunk7 182467 232196 = true := rfl
set_option maxRecDepth 4096 in
private lemma len7 : chunk7.length = 252 := rfl
private lemma dets7 : HasDetsIn 182467 232196 252 := len7 ▸ checkList_sound chunk7 182467 232196 ok7
set_option maxRecDepth 4096 in
private def chunk8 : List ℕ := [3811304, 4073384, 4608499, 9343474, 7936992, 1005025, 3565016, 955836, 8199072, 4089176, 10195290, 11002082, 9376122, 10973410, 2053345, 8033760, 16126194, 8295840, 13703144, 8868090, 1138137, 4665724, 5181932, 5214636, 13735400, 4637115, 1924377, 16388330, 8839418, 4608443, 10129882, 3754968, 4017048, 9343418, 517419, 14489384, 14521640, 513443, 955892, 480739, 3241840, 8900850, 3503920, 10424666, 4698484, 11768050, 1291633, 419307, 1553713, 13164256, 8843506, 3237752, 3499832, 15260896, 1129961, 11071200, 3274096, 3536176, 1916201, 12292322, 10391962, 3851736, 4113816, 13426336, 11074784, 488747, 16093490, 3270008, 3532088, 11333280, 15522976, 11735290, 7674296, 423339, 16355626, 1258873, 7738808, 7936376, 14029050, 1520953, 11336864, 11605944, 11638200, 8000888, 14553322, 12521698, 12130104, 6771002, 12162360, 883113, 15264480, 7674352, 13171424, 1303897, 6742330, 1669353, 1565977, 11606000, 7738864, 968121, 8198512, 11638256, 874937, 1678306, 16062368, 1690577, 1952657, 1940386, 1754361, 8263024, 13164312, 16094624, 1396633, 15526560, 1661177, 1658713, 13433504, 4669931, 6803762, 16324448, 15260952, 12392240, 11071256, 16356704, 12424496, 6807906, 1283499, 6779234, 943481, 879081, 6746418, 947569, 1275225, 11074840, 13160168, 1467641, 1537305, 4612587, 1440145, 1471729, 980385, 1927401, 1702225, 13996346, 1807659, 1766625, 15256808, 968177, 874993, 13688472, 14520618, 2016497, 1923313, 13422248, 8974056, 1415610, 15785112, 11595416, 13965280, 1392545, 11637234, 1677690, 1654625, 15518888, 13997536, 3750880, 4012960, 8977640, 1436113, 13357792, 11599000, 976353, 1960273, 1145753, 9236136, 5214580, 14489440, 15264536, 1669913, 15422176, 13171480, 2024673, 14521696, 12161506, 4702635, 9239720, 5149172, 11264736, 3758552, 4020632, 13619872, 3241896, 3766056, 1396185, 15684256, 8904938, 11236064, 8876266, 1920345, 1415666, 1682401, 11637178, 1944481, 3847648, 4109728, 4616619, 11526816, 1141721, 1939826, 1250795, 5181820, 3274152, 452067, 15788696, 1927961, 13695640, 3798312, 11498144, 517475, 12423586, 3823064, 4085144, 5149116, 1742818, 2004898, 2037035, 1447866, 15393504, 1709946, 13300448, 1291689, 1472401, 3237864, 13426448, 1734481, 1815849, 4024104, 456099, 15523088, 1419705, 3488184, 1681785, 3750264, 11333392, 15655584, 1392097, 11063024, 13357848, 1916257, 13562528, 1299865, 13688528]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok8 : checkList chunk8 232196 272626 = true := rfl
set_option maxRecDepth 4096 in
private lemma len8 : chunk8.length = 252 := rfl
private lemma dets8 : HasDetsIn 232196 272626 252 := len8 ▸ checkList_sound chunk8 232196 272626 ok8
set_option maxRecDepth 4096 in
private def chunk9 : List ℕ := [1755089, 2017169, 488803, 1824025, 3270120, 11336976, 15422232, 8969968, 15785168, 4056360, 11595472, 13353704, 1468369, 15263976, 1447922, 13170920, 1992529, 11325104, 11264792, 13160280, 1129401, 11599056, 15418088, 3552696, 1972082, 1653561, 3814776, 9232048, 15256920, 11236120, 3488240, 11062520, 7936488, 13615784, 4012400, 15526056, 8198568, 13882008, 13433000, 6807850, 1419761, 6779178, 15526672, 1943921, 8001000, 13433616, 15946392, 15680168, 8263080, 8974168, 8969464, 3233720, 9167592, 11324600, 11788952, 3757880, 8977752, 15788752, 15393560, 13695696, 4674019, 4669819, 3552752, 13300504, 1129457, 9231544, 9138920, 1746913, 2008993, 11760280, 4076912, 1451961, 15256304, 1915697, 1714041, 13946520, 1258985, 3265976, 9429672, 4645347, 1267161, 947625, 939449, 3790136, 2045225, 2053401, 16043160, 1733865, 1725689, 9401000, 1694161, 4612475, 1956241, 3233776, 9760408, 15518384, 8977136, 4020016, 13159160, 1545635, 4702579, 15917720, 9763992, 13824664, 1807715, 3266032, 943593, 9239216, 4052272, 939505, 1452017, 3504032, 13421240, 8973048, 1976177, 3766112, 1991913, 1987825, 4616563, 13619984, 9235128, 4706723, 3536288, 15259888, 3798368, 11256560, 15684368, 15264088, 13171032, 9770936, 4649379, 9803192, 15360744, 11073776, 1217979, 13882064, 13267688, 10033016, 11526928, 13422416, 15946448, 15521968, 10065272, 9163504, 11518640, 13353816, 15519056, 11498256, 13162744, 1742139, 3500000, 15418200, 11335856, 11789008, 15622824, 4024160, 13529768, 11223800, 11069688, 1677802, 9425584, 1939882, 11760336, 1512931, 9770992, 9236304, 13946576, 9803248, 13424824, 1726417, 1988497, 15655696, 3532256, 2037091, 9239888, 13562640, 16050328, 10295152, 16043216, 4056416, 1218035, 13957272, 9130744, 11485880, 11331768, 10327408, 1557913, 15385328, 13156136, 1819993, 9933042, 15917776, 9167704, 9760464, 11063192, 13824720, 12130272, 12392352, 15252776, 14140056, 2004275, 12162528, 10195178, 9392824, 12424608, 9139032, 1553825, 9764048, 1815905, 8970136, 16204440, 15647408, 1242521, 13288184, 1766681, 13680296, 3750376, 4012456, 9106160, 6876968, 9900282, 13550264, 9953944, 15776936, 11062744, 1710058, 12194042, 1972138, 6880552, 12456178, 10424554, 13156192, 1238489, 15256472, 9368240, 9925272, 2024729, 9102072, 15526224, 12111512, 13433168, 8969688, 15356656, 15252832, 3814888, 4076968, 1226169, 10018456, 7401128, 1525209, 1750329, 2049369]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok9 : checkList chunk9 272626 308670 = true := rfl
set_option maxRecDepth 4096 in
private lemma len9 : chunk9.length = 252 := rfl
private lemma dets9 : HasDetsIn 272626 308670 252 := len9 ▸ checkList_sound chunk9 272626 308670 ok9
set_option maxRecDepth 4096 in
private def chunk10 : List ℕ := [1681897, 1943977, 15360856, 9364152, 13267800, 7404712, 8977304, 15618736, 11170544, 16050384, 13957328, 13259512, 13159384, 13615952, 1521121, 6877024, 2045281, 15680336, 13942432, 11432624, 12373144, 11166456, 6880608, 1226225, 13521592, 15260056, 16039072, 2012465, 16304792, 10280088, 8973272, 14140112, 16147096, 13349672, 11073944, 14054040, 11428536, 16204496, 15414056, 10025624, 7573930, 7663264, 9429840, 11325328, 11058992, 11256728, 9401168, 7836066, 7541226, 1714153, 1976233, 13162968, 7666848, 9232272, 14469784, 1407385, 7803362, 1669465, 11069912, 9954000, 10033128, 13873832, 10295208, 9163672, 10065384, 10327464, 9925328, 16308376, 15938216, 3491768, 10283672, 6872880, 3753848, 12111568, 12161338, 12423474, 11583152, 13349728, 15518608, 12122264, 11324880, 11058488, 10018512, 15385496, 1657817, 1919897, 11224024, 15414112, 3524024, 3786104, 15622992, 9231824, 7070504, 1403353, 13529936, 1927513, 12305048, 7397040, 3491824, 7041832, 14473368, 9130968, 9239440, 4015984, 15252272, 6872376, 10211992, 13421520, 12380312, 11582648, 16304848, 12373200, 16147152, 13288408, 14054096, 7594664, 3524080, 14135968, 4048240, 9106328, 15522192, 10280144, 16200352, 15356824, 7565992, 13155128, 4673851, 15263528, 10025680, 7396536, 9235408, 16433816, 13170472, 11336080, 12534424, 15776432, 4645179, 3758048, 4020128, 6880048, 7070560, 11059104, 14469840, 9802226, 11170712, 9102296, 10441368, 7041888, 13425104, 16308432, 11252528, 10129658, 10064362, 5476779, 10391794, 3790304, 4052384, 13259736, 13679288, 11518864, 10283728, 4706611, 11332048, 5444075, 15787688, 12122320, 5738915, 13694632, 6875960, 10154648, 14598808, 15263584, 1144689, 7404208, 1406769, 13170528, 6872992, 5706211, 4649267, 1653729, 7856800, 1915809, 1140601, 11166680, 13680464, 1402681, 16405144, 9425808, 9802170, 15777104, 11776688, 7828128, 13942544, 14473424, 11058656, 11219768, 7573874, 15647632, 10326442, 12107424, 7400120, 16039184, 12305104, 15252384, 10412696, 12380368, 12219032, 11486160, 7066416, 4710755, 4682083, 15381296, 8098146, 10212048, 16049824, 13956768, 14570136, 7921312, 7401296, 6872544, 9393104, 11743928, 13550544, 7663376, 16433872, 7404880, 7590576, 12477080, 7541114, 9368464, 13155296, 15618960, 7666960, 13284152, 12534480, 15328040, 7033656, 13234984, 6880160, 12369056, 15905456, 8961904, 16300704, 10441424, 8327522, 1391033, 11432848, 1653113, 11252640, 14598864, 9364432, 6868848]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok10 : checkList chunk10 308670 350793 = true := rfl
set_option maxRecDepth 4096 in
private lemma len10 : chunk10.length = 252 := rfl
private lemma dets10 : HasDetsIn 308670 350793 252 := len10 ▸ checkList_sound chunk10 308670 350793 ok10
set_option maxRecDepth 4096 in
private def chunk11 : List ℕ := [15259440, 10154704, 8182944, 7557816, 3753960, 4016040, 13521872, 7508466, 13808312, 16405200, 15852200, 1471897, 13759144, 7009072, 1733977, 6876128, 15328096, 11073328, 13235040, 3786216, 4048296, 7928480, 8961400, 9748144, 11428816, 8032738, 1661401, 1923481, 12219088, 14465696, 1391089, 1176945, 13162296, 1742307, 1439025, 1915249, 13874000, 2004387, 10412752, 1172857, 7004984, 15783600, 8961960, 7655088, 15938384, 7508410, 1434937, 7533232, 6868344, 15381408, 11069240, 11219936, 14136080, 14570192, 1467865, 7066528, 11597488, 1992025, 16200464, 12300960, 5476723, 6868904, 8294818, 8186528, 16114336, 12477136, 14021280, 1447355, 9747640, 7529144, 13686456, 1754585, 2016665, 1709435, 6000995, 1144745, 11593400, 1668905, 7654584, 13284320, 15259552, 15787856, 10010280, 13694800, 8961512, 8114848, 7033824, 5443963, 16049936, 12530336, 11073440, 13956880, 16429728, 7835954, 1447411, 15251824, 7917224, 4710699, 7594832, 9155440, 4682027, 11583376, 15323952, 6868456, 8098090, 10064250, 1971571, 7856912, 10326386, 7566160, 7009184, 6230371, 1140713, 7828240, 13162464, 1926953, 12107536, 5411315, 11137840, 13154680, 11069408, 7062384, 7397264, 13226808, 14594720, 16307872, 10271912, 8344224, 7803194, 9122680, 15848112, 1136569, 5935587, 9941680, 6879600, 1750497, 2012577, 15776656, 13414184, 15251880, 16038064, 1660729, 12121760, 11582928, 7005152, 7921424, 11133752, 8327466, 8178856, 15510824, 9155496, 5411259, 8057504, 11662000, 13676264, 16300816, 12369168, 7848624, 13750968, 15772904, 7029624, 6875512, 1455545, 1717625, 1136625, 13940920, 6197667, 14472864, 7665840, 7396816, 1922865, 9908920, 13679568, 11657912, 13154792, 12379808, 15324064, 7062440, 7404432, 6879656, 15852368, 8315552, 8183056, 13414240, 13759312, 1177001, 16300200, 15348592, 15255408, 1701161, 14465808, 16114448, 9122792, 7928592, 5041960, 10203816, 15510880, 11137952, 7815864, 7661752, 14021392, 1455601, 1979761, 5304040, 5045544, 1653225, 1915305, 11776912, 13938400, 5738803, 13226976, 7400400, 8976240, 5307624, 6875624, 13251448, 8110760, 16035040, 6000939, 13158264, 7927976, 7029736, 1725913, 1987993, 1172969, 12301072, 16372384, 11133920, 14465192, 15255464, 8186640, 1959209, 1406881, 15348648, 16134832, 1668961, 13607720, 16041648, 15905680, 10433192, 15672104, 8972152, 1168825, 12186272, 5042016, 15783824, 1692985, 13869800, 5706043, 11744208, 9762480, 8976296]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok11 : checkList chunk11 350793 388761 = true := rfl
set_option maxRecDepth 4096 in
private lemma len11 : chunk11.length = 252 := rfl
private lemma dets11 : HasDetsIn 350793 388761 252 := len11 ▸ checkList_sound chunk11 350793 388761 ok11
set_option maxRecDepth 4096 in
private def chunk12 : List ℕ := [6976368, 15934184, 5045600, 16429840, 7590800, 8186024, 11597712, 6230315, 14037688, 5566176, 13944504, 7737842, 14537376, 8340136, 16307984, 13158376, 15421721, 12530448, 13251560, 1402849, 7999978, 1709547, 8114960, 1927009, 5569760, 1971627, 13808592, 15393049, 8960952, 1168881, 12121872, 12444320, 6972280, 9758392, 1955121, 16303784, 13676376, 15319920, 13686736, 13607776, 16396968, 8961008, 15683857, 13357337, 7762608, 15773016, 8972264, 13938456, 15672160, 11317040, 15655185, 6867896, 11593680, 7737786, 14594832, 13299993, 16035096, 6976424, 7558096, 10024616, 6867952, 14472976, 8262058, 11579120, 13619473, 7533456, 14131936, 9748368, 15417689, 13222776, 12379920, 13562129, 7758520, 16196320, 8344336, 10010448, 9040752, 14468776, 15319976, 10009272, 8057616, 14561960, 7655312, 11057592, 16106160, 15360345, 15679825, 13353305, 5235496, 7917392, 10271408, 11316536, 6972392, 11057648, 7916216, 10282664, 5037872, 7529424, 8024744, 5304152, 5497576, 15622481, 5206824, 15848336, 9036664, 8178352, 11578616, 5566232, 15421665, 13267289, 5299952, 1439137, 13615441, 5307736, 1701217, 9747920, 15510320, 5468904, 6871480, 15392993, 14009016, 8315664, 9826992, 5569816, 9040808, 13222888, 8032570, 8294706, 10272080, 6871536, 16372496, 13529425, 11662224, 13357281, 15772400, 5640691, 15384985, 7654864, 16368296, 12105912, 13299937, 15356313, 5902827, 8282792, 1717737, 16038288, 1979817, 13869912, 9089976, 8179024, 5037368, 15945937, 13751248, 1394617, 12186384, 9822904, 13413176, 1656697, 15934296, 5235552, 12368048, 15647121, 16300368, 15917265, 14131992, 1435105, 9090032, 11510576, 5299448, 1959265, 9036776, 11317152, 15618449, 16196376, 5206880, 7919800, 11658192, 13675256, 5640635, 11264281, 13881553, 11235609, 13287897, 14537488, 5759712, 11772656, 10089128, 8181936, 6996920, 13824209, 13259225, 6164907, 5045040, 5731040, 14533288, 1394673, 13941200, 1918833, 6996976, 12444432, 11526417, 13550033, 11497745, 9941904, 7666064, 11154360, 5307120, 11061176, 12103392, 10138296, 13521361, 14465360, 7928144, 10203984, 11477816, 11154416, 11061232, 8968120, 10400432, 10347176, 5040952, 15417577, 15639344, 8968176, 11316704, 11739896, 5037984, 15510432, 16041872, 8045240, 7848848, 5303032, 16303952, 7662032, 7999866, 15901424, 8110928, 8262002, 15360233, 13353193, 8307376, 9909200, 8186192, 15683745, 6968248, 15525160, 5824224, 13432104, 5231408, 12202680, 9762704, 5935419]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok12 : checkList chunk12 388761 421545 = true := rfl
set_option maxRecDepth 4096 in
private lemma len12 : chunk12.length = 252 := rfl
private lemma dets12 : HasDetsIn 388761 421545 252 := len12 ▸ checkList_sound chunk12 388761 421545 ok12
set_option maxRecDepth 4096 in
private def chunk13 : List ℕ := [6197555, 10433360, 12109496, 16135056, 11264225, 13542200, 15655073, 11235553, 6968304, 12365024, 16296672, 10024784, 13267177, 5497688, 5493488, 12464816, 15945881, 10016440, 15787240, 12371632, 16397136, 13619361, 13694184, 13944784, 16203985, 13413344, 5759768, 1426873, 11579288, 13804280, 15917209, 1660897, 1688953, 1922977, 5469016, 11510688, 10278576, 7816144, 11256217, 13562017, 5037536, 14468944, 5731096, 16146641, 15525216, 13881497, 13432160, 8340304, 14139601, 12103448, 11223513, 9758672, 15413601, 11788497, 13824153, 11759825, 8016568, 5045152, 5198648, 11170201, 14037968, 11518353, 11125688, 10282832, 14053585, 1426929, 8278704, 6085856, 5460728, 11166169, 14461664, 1951089, 12296928, 14562128, 16049376, 9219952, 11125744, 11485649, 13956320, 13349217, 11432337, 5831392, 9032632, 15772568, 15639456, 15327585, 11578840, 11428305, 16106384, 11477984, 5300120, 7762832, 15937873, 5174064, 9032688, 9744112, 8024912, 16368464, 5041120, 5436144, 15384817, 5824280, 16296728, 15557416, 13464360, 12365080, 15413545, 13234529, 13873489, 15679657, 15356145, 5902715, 9167193, 5033840, 9138521, 6164851, 15851857, 15787352, 12174008, 13694296, 9219448, 15819496, 16425696, 5169976, 13726440, 12526304, 6089440, 16049432, 9220008, 7758800, 12436144, 13675480, 13349161, 13542368, 9827216, 5231520, 13956376, 1656809, 1918889, 14009296, 13615273, 15622313, 5558000, 10080952, 5432056, 9429329, 9400657, 8282960, 10089296, 13758801, 15557472, 11526305, 16203929, 11772824, 11497633, 13464416, 15380897, 14533456, 15327529, 5299672, 10343088, 9743608, 13287673, 14461720, 10009552, 13529257, 10271632, 5307288, 6017760, 11788441, 16146585, 16199953, 1693153, 16433361, 1955233, 13259001, 11759769, 14139545, 12296984, 6085912, 10006248, 5033336, 16404689, 13234473, 16081632, 15323553, 9823184, 14590688, 5831448, 13988576, 9163161, 7916496, 5033896, 8178576, 14053529, 14135569, 15905169, 10347344, 9105817, 9413488, 5557496, 16113937, 15901592, 13283809, 9130457, 5198816, 12106192, 9219560, 12368272, 9425297, 15521072, 9101785, 11740120, 15509872, 15847825, 5303256, 9367953, 5820136, 5174176, 16425752, 14598353, 9937648, 9392593, 14020881, 11334960, 13226465, 15783152, 14569681, 9363921, 6247136, 15819608, 12526360, 6089496, 13726552, 13808081, 7920080, 11597040, 16034032, 8182160, 16081688, 10267880, 11256049, 5960416, 13988632, 9380728, 13804504, 13423928, 5033448, 13412728, 15646897, 5493656, 9413544]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok13 : checkList chunk13 421545 451805 = true := rfl
set_option maxRecDepth 4096 in
private lemma len13 : chunk13.length = 252 := rfl
private lemma dets13 : HasDetsIn 421545 451805 252 := len13 ▸ checkList_sound chunk13 421545 451805 ok13
set_option maxRecDepth 4096 in
private def chunk14 : List ℕ := [13750737, 9167081, 9138409, 11330872, 15509928, 5170144, 15618225, 11170033, 13686008, 1689065, 1951145, 11223289, 6017816, 14590744, 9904888, 5227376, 15380785, 11592952, 13936888, 6081768, 15521184, 5044592, 12109776, 12371856, 10138576, 11165945, 10400656, 16433305, 10199784, 6218464, 5751536, 11252129, 10016720, 11335072, 13549753, 16404633, 10278800, 16296168, 15553328, 5568752, 12304593, 15323441, 9953489, 15606640, 9924817, 13521081, 5460952, 13412840, 11219425, 12202960, 9380840, 12465040, 12218577, 15815408, 5436312, 16307424, 5194616, 5040504, 8045520, 9744280, 11367216, 8307600, 6247192, 13283641, 12533969, 13424096, 11137441, 10006360, 16429329, 11776401, 5227432, 12121312, 5960472, 16130800, 15348137, 5044648, 14598297, 11629296, 5718776, 5564664, 13456184, 11331040, 12476625, 14569625, 13509496, 11133409, 16371985, 15319465, 11743697, 10429160, 14461160, 13226297, 15606696, 15783320, 11363128, 13718264, 6013672, 11661713, 5830888, 5432280, 9162993, 5558168, 8016848, 15937705, 11518129, 8278928, 14472416, 11597208, 15553440, 11625208, 5820248, 14033656, 9105649, 9429161, 11657681, 16307480, 13251049, 16134545, 16199841, 9400489, 6218520, 12379360, 9743832, 5040616, 14594321, 13873321, 9130233, 12174288, 16105873, 10267992, 12436368, 5194728, 12121368, 11432113, 15348081, 11485369, 13222377, 16392936, 11367328, 14135457, 9101561, 11252017, 14536977, 13686232, 15851689, 9953433, 13509608, 9924761, 12304537, 10081232, 15319409, 10343312, 6088936, 16339680, 16113825, 11428025, 16034200, 11593176, 5141360, 6243048, 13456352, 14037457, 10211537, 13758633, 12218521, 5557720, 14472472, 16296280, 11219257, 12153568, 9937816, 10154193, 14020769, 14008785, 12533913, 6081880, 12379416, 5665520, 11363296, 11137329, 10199896, 16396625, 14557928, 13250937, 15815576, 10440913, 12476569, 5137272, 10412241, 16367953, 12300561, 15517040, 14504672, 9219000, 13222265, 13937112, 11133241, 16339736, 11629464, 5141416, 9219056, 5661432, 12411616, 14461272, 9425073, 12185873, 15671649, 9237872, 16041200, 9905112, 12153624, 12529937, 5568920, 13718488, 9367729, 10005240, 15517096, 5831000, 5927656, 10429272, 14561617, 13419896, 15933785, 13607265, 9392313, 5032888, 5751704, 10267376, 16130968, 9762032, 14532945, 11625432, 6013784, 12443921, 9363641, 5137384, 15904945, 14504728, 5032944, 11315640, 10211481, 16393048, 13869401, 9237928, 9233784, 11315696, 13944056, 10154137, 5819128, 16303336, 12411672, 5564888]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok14 : checkList chunk14 451805 489096 = true := rfl
set_option maxRecDepth 4096 in
private lemma len14 : chunk14.length = 252 := rfl
private lemma dets14 : HasDetsIn 451805 489096 252 := len14 ▸ checkList_sound chunk14 451805 489096 ok14
set_option maxRecDepth 4096 in
private def chunk15 : List ℕ := [16429217, 15556961, 15671593, 15847601, 6185704, 13420008, 6081264, 6089048, 15549296, 10440857, 15819097, 9757944, 12101880, 10412185, 10024168, 7070049, 14033880, 13463905, 7041377, 16371873, 13607209, 9348024, 5719000, 13807801, 12364016, 16195865, 9233896, 14558040, 13726041, 6243160, 9348080, 16073456, 5036472, 9154985, 15549352, 9270128, 14468328, 5036528, 14594209, 13452152, 14131481, 13750457, 10134264, 7384944, 7594321, 15556905, 7565649, 9122281, 7069993, 5822712, 7041321, 7647024, 10282216, 9794288, 10396400, 14536865, 11412408, 6084848, 9040297, 13976312, 15638945, 16041368, 16081177, 13463849, 16335592, 5291888, 9270184, 11412464, 9266040, 11776177, 5665688, 9154929, 9941393, 16303448, 5553968, 13452264, 15901081, 5927768, 9036265, 5161912, 13988121, 7066017, 9762200, 12300449, 5161968, 9790200, 12198648, 9908689, 15933673, 7856401, 7384440, 7827729, 7008673, 10024280, 9826705, 11743417, 10056424, 7385000, 9122169, 15552929, 12460784, 7646520, 7033313, 16195809, 5948152, 13541857, 11661489, 11153905, 9040241, 13944280, 9266152, 13869289, 7004641, 15815065, 5661656, 14500584, 7909160, 9822673, 6210288, 5291384, 11153849, 12529825, 13803993, 14468440, 14131425, 7590289, 6185816, 5291944, 12185761, 11125233, 5553464, 10203473, 7532945, 9758168, 11657401, 11125177, 5816104, 9036153, 7557585, 10005464, 10267544, 16134321, 16073624, 10282328, 10314472, 5133240, 7528913, 15818985, 13455841, 7578480, 16396457, 12443809, 10088785, 16081121, 16335704, 5133296, 7840560, 13717977, 12202449, 16105649, 10432849, 7384552, 7647136, 13725929, 16367785, 7065905, 5919480, 12173777, 15638833, 12464529, 7909216, 13988065, 7008561, 8170792, 11510177, 12102104, 6181616, 9794456, 12435857, 12364184, 5819352, 10346833, 6081432, 5291496, 5485424, 5554080, 10056536, 14037177, 13976536, 7033145, 5747504, 5816160, 11772313, 7545720, 6077736, 14561449, 14500696, 7578536, 7004473, 16425241, 11477473, 11322808, 7807800, 14008505, 11322864, 9089521, 15552817, 14532777, 9229752, 8102696, 11739609, 9089465, 8114449, 13541689, 9229808, 7646688, 9790424, 7061929, 11366817, 7594153, 8057105, 7565481, 8170848, 10314584, 10134488, 5822936, 5452664, 10396568, 6085016, 9032177, 12109048, 16339225, 7856289, 11628953, 7827617, 5485480, 5714744, 15771504, 12371184, 6975913, 9032121, 7029225, 5553632, 10015992, 8343825, 11362785, 6077792, 16033584, 6009640, 10278128, 8315153, 14590233]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok15 : checkList chunk15 489096 527369 = true := rfl
set_option maxRecDepth 4096 in
private lemma len15 : chunk15.length = 252 := rfl
private lemma dets15 : HasDetsIn 489096 527369 252 := len15 ▸ checkList_sound chunk15 489096 527369 ok15
set_option maxRecDepth 4096 in
private def chunk16 : List ℕ := [7545832, 11624921, 10138065, 15606185, 7840672, 6971881, 7061873, 12198872, 13455673, 12460952, 15900913, 7848337, 8102752, 10400145, 11510065, 8332072, 10080721, 11355064, 15771560, 7762321, 16130457, 6975857, 16425185, 13674360, 11355120, 7815633, 10342801, 14504217, 7029113, 15548841, 13936440, 9262008, 5452776, 5948376, 6210456, 5747616, 16295720, 7758289, 9262064, 13509097, 5306224, 11477305, 6009696, 12296473, 15814897, 6971769, 16073113, 6239016, 5568304, 12141304, 15606129, 8110417, 13803769, 15836016, 7807968, 9941169, 12403440, 16339169, 16098096, 10048248, 11366705, 14033369, 8332128, 16033696, 10203305, 8024401, 13674472, 10310384, 14590177, 13451753, 16295776, 7590065, 12525849, 16392537, 5302136, 8339793, 5919704, 15548785, 5306280, 6181784, 9908409, 12153113, 14460712, 7532721, 5564216, 13976025, 15836072, 9826481, 5714912, 13738872, 8282449, 8114337, 11362617, 12109272, 13717753, 5830440, 10432681, 12371352, 11772145, 10088617, 6239072, 7557305, 15775088, 13508985, 14000952, 8056993, 16335193, 10016216, 10278296, 16360232, 14504161, 7528633, 16037168, 13936608, 12296417, 9822393, 12411161, 8343713, 14460768, 10346665, 8315041, 5302248, 5568416, 11739385, 6996465, 15775144, 14557529, 13451641, 5830496, 16098208, 13738984, 6996409, 6967793, 7402864, 13677944, 6088488, 5370736, 16360288, 6967737, 7664944, 7383992, 12525793, 16299304, 11628785, 13940024, 5632816, 14525224, 7384048, 14500185, 12153057, 7908152, 15807344, 12141528, 12202169, 5290936, 12403608, 12464305, 16037280, 7402920, 8170288, 5564384, 16069424, 8045009, 13678056, 7398776, 5290992, 16299360, 11624697, 5366648, 6088544, 5815096, 12173497, 14001120, 10048472, 8016337, 5370792, 12435633, 10310552, 7660856, 7927080, 8307089, 5628728, 6077232, 8278417, 14525280, 9413033, 12411105, 5894952, 15807400, 14464296, 16130289, 16392425, 13710200, 7665056, 7848113, 16331560, 13972280, 7398888, 9937305, 13940192, 7927136, 9380329, 8110249, 7435120, 5366760, 14464352, 5632928, 7697200, 16072945, 7762097, 8185128, 7513016, 9412977, 5895008, 16069536, 16335081, 7815353, 8024233, 6153000, 9269673, 9904601, 7513072, 13710312, 10137785, 10399921, 16331616, 8037176, 14033145, 8339625, 7435176, 7661024, 7758009, 14557417, 8299312, 9793945, 7431032, 14496552, 7908320, 8185184, 8170400, 8282281, 9265641, 7693112, 10199385, 10080441, 5419960, 10342577, 7959336, 9380217, 11577272, 5628896, 5420016]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok16 : checkList chunk16 527369 571560 = true := rfl
set_option maxRecDepth 4096 in
private lemma len16 : chunk16.length = 252 := rfl
private lemma dets16 : HasDetsIn 527369 571560 252 := len16 ▸ checkList_sound chunk16 527369 571560 ok16
set_option maxRecDepth 4096 in
private def chunk17 : List ℕ := [11577328, 5944120, 13975801, 6153056, 9789913, 13972448, 5815264, 6077344, 9269617, 14500073, 12101432, 6206256, 14496608, 7697312, 12363568, 7431144, 7959392, 10428761, 10056025, 8217384, 11411953, 9265529, 5298104, 11411897, 5298160, 5822264, 7693280, 11641784, 5235041, 10314073, 6084400, 5206369, 12198361, 8217440, 8037344, 11354609, 11641840, 8299424, 12460441, 5497177, 5468505, 11354553, 12165944, 9937137, 12428080, 15835561, 12101600, 12141017, 12363680, 5234985, 10199273, 5206313, 16097697, 12403097, 5944288, 6206368, 15806889, 11580856, 8044729, 16069025, 8306865, 11580912, 5759257, 5730585, 9904377, 8016057, 8278193, 9347569, 12105016, 10428649, 9347513, 12367152, 5362616, 13738473, 9793777, 7394744, 15835505, 5822432, 6084512, 14000609, 10055913, 5362672, 7394800, 5886776, 7918904, 13709801, 16359777, 10133977, 5497065, 15806833, 6148912, 5468393, 13971937, 8181040, 12166112, 12428192, 5231009, 5759201, 10396057, 9261553, 5730529, 16331105, 9789689, 5173665, 9261497, 11613112, 10313961, 5493145, 11613168, 5198305, 5435801, 10047961, 12137272, 12105184, 13738361, 5169633, 16097585, 12367264, 10310041, 12399408, 5460441, 7645624, 16359721, 5431769, 7907704, 14524769, 7645680, 13709689, 16068913, 7427000, 16331049, 8169840, 7427056, 7919072, 8181152, 5552568, 5230897, 14496097, 7951160, 5814648, 5552624, 5886944, 6149024, 5173553, 8213296, 12198137, 12460273, 6076784, 14000441, 5198137, 6017305, 14524713, 12137440, 7907816, 12399520, 8169896, 5169465, 5959961, 13971769, 12140793, 12402929, 14496041, 9742264, 7742392, 5814760, 6076840, 9742320, 10004344, 6246681, 5492977, 8004472, 7742448, 6218009, 10266480, 5435633, 8266608, 7951328, 8213408, 6017249, 10133753, 10395889, 5959905, 5649336, 5460217, 5556152, 5226921, 5911416, 5818232, 5649392, 5556208, 5431545, 6173552, 10004456, 6080368, 10266536, 6246625, 5140905, 8004584, 8266664, 5751193, 6217953, 5194217, 9806776, 5226865, 10047737, 10309873, 9806832, 10068856, 5665177, 5136873, 10330992, 5718489, 5140849, 5818344, 6080424, 5911528, 6173608, 5194105, 6013273, 5661145, 9745848, 5927257, 5136761, 10068968, 9745904, 10331048, 10007928, 5620664, 10270064, 5882744, 7652792, 5620720, 6242649, 7578025, 7652848, 7914872, 6144880, 8177008, 7840161, 6185305, 11641329, 10008040, 11641273, 10270120, 12165601, 11612657, 7545321, 5751025, 7577969, 12427681, 7914984, 5882856]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok17 : checkList chunk17 571560 644241 = true := rfl
set_option maxRecDepth 4096 in
private lemma len17 : chunk17.length = 252 := rfl
private lemma dets17 : HasDetsIn 571560 644241 252 := len17 ▸ checkList_sound chunk17 571560 644241 ok17
set_option maxRecDepth 4096 in
private def chunk18 : List ℕ := [7807457, 11612601, 8177064, 6144936, 6013161, 9778104, 12136929, 9778160, 7434665, 10040184, 5665009, 12399009, 8102241, 7696801, 10302320, 5927145, 5718265, 7685048, 7685104, 7947128, 7545209, 6242537, 7430633, 8209264, 7840049, 5660921, 7692769, 7434609, 10040296, 10302376, 8102185, 6185193, 8331617, 7958881, 5161457, 5161401, 5132785, 7947240, 8209320, 5132729, 7807289, 7430521, 12165433, 12427569, 5947865, 8331561, 7696689, 5919193, 6209945, 8216929, 7958825, 6181273, 12136761, 12398897, 7692601, 8216873, 5484969, 5747105, 7512561, 7512505, 5947641, 6209777, 5484913, 5918969, 8036833, 5452265, 5370281, 6181105, 5632417, 8298913, 5714401, 6009185, 7426545, 5366249, 7426489, 5370225, 7950817, 5452153, 5628385, 5746993, 8212897, 5894497, 6009129, 6238561, 5366137, 5632305, 5714233, 5894441, 8036665, 8298801, 6152545, 6238505, 9806321, 10068457, 9806265, 5628217, 10330537, 9777649, 10039785, 6152489, 9777593, 7950649, 8212785, 10301865, 10068345, 10330481, 10039673, 10301809, 5419505, 5419449, 5943777, 5362161, 6205857, 7741937, 5362105, 7741881, 8004073, 5886433, 8266153, 6148513, 7684593, 7946729, 7684537, 8208809, 8003961, 8266097, 5943609, 6205745, 5886265, 6148401, 7946617, 8208753, 5648881, 5648825, 5911017, 5620209, 6173097, 5620153, 5882345, 6144425, 5910905, 6173041, 5882233, 6144369, 734076, 766836, 738171, 770931, 1024884, 992124, 1037106, 1004346, 701372, 1299186, 742203, 1266426, 766892, 701428, 774963, 1033074, 734188, 705467, 1000314, 770987, 705523, 738283, 1557234, 1024940, 1524474, 1041194, 992236, 2798068, 975674, 2830828, 1303274, 1012522, 2798012, 979762, 713531, 1237754, 1033130, 2863532, 1274602, 1241842, 676795, 717619, 676851, 1000426, 680827, 1819370, 3088876, 3121580, 959420, 1037218, 1041250, 684915, 959476, 2830716, 1287027, 2048746, 2863476, 1004514, 1012578, 1549107, 775075, 742371, 1565410, 1823458, 1254267, 1291122, 779051, 1536738, 967610, 1516347, 1553202, 2052834, 3121524, 750379, 967666, 680939, 1258362, 942970, 947058, 3088764, 684971, 2802163, 3056116, 1520442, 2834923, 1753850, 2802107, 2773491, 3056060, 1467130, 1287083, 1471218, 979874, 2867627, 975842, 2773435, 2015986, 2777579, 713699, 1811243, 1291178, 779107, 717731, 2781611, 1766114, 1254379, 2024162, 2839011]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok18 : checkList chunk18 644241 963823 = true := rfl
set_option maxRecDepth 4096 in
private lemma len18 : chunk18.length = 252 := rfl
private lemma dets18 : HasDetsIn 644241 963823 252 := len18 ▸ checkList_sound chunk18 644241 963823 ok18
set_option maxRecDepth 4096 in
private def chunk19 : List ℕ := [750435, 947114, 938938, 1815338, 1299354, 1303386, 2834811, 943082, 2810339, 938994, 2867571, 2040619, 1565466, 1258474, 2871715, 1266650, 1274714, 1823514, 1536794, 1733354, 1725178, 2814371, 2777467, 2044714, 1549219, 2052890, 2781555, 1991402, 1557402, 1987314, 1811299, 1819482, 1553314, 1524698, 1815394, 1516515, 2048858, 1242010, 1237978, 2040675, 1520610, 1766170, 2024218, 2044770, 2838843, 1221563, 2871603, 2810171, 3101154, 1221619, 3133858, 1745723, 3072482, 1225658, 2814259, 3076514, 3363290, 3383723, 2007859, 3395994, 1225714, 3334618, 1749818, 3129770, 3351019, 3097066, 3645859, 2875747, 2847075, 3338650, 3613155, 2011954, 3137890, 3039722, 3043754, 3109218, 1471386, 3654042, 3621338, 1733466, 1467354, 3383667, 3129714, 3400026, 3371354, 1754074, 1991514, 2016154, 3096954, 2875691, 3563994, 3568026, 2847019, 1176434, 3133746, 3350907, 3100986, 3137834, 3907939, 1438514, 1172346, 3109162, 3043698, 3076402, 3064306, 3072314, 1434426, 3039610, 3064250, 3916122, 3035634, 4137315, 3035578, 3662106, 4145498, 3633434, 3920154, 3645747, 3830106, 4149530, 1725402, 1176490, 1987482, 3862810, 3907883, 3850714, 1745891, 4088154, 4120858, 2007971, 3612987, 3822042, 4112794, 1700650, 3318259, 1172458, 4084122, 4137259, 3318203, 1749986, 2012066, 3395826, 3387818, 3363066, 1958698, 3399914, 3842531, 3371242, 3649954, 3355114, 3338482, 3334394, 3662050, 4104611, 3633378, 3920098, 3617250, 1438626, 4149474, 3862754, 3653874, 1700706, 1168314, 4120802, 3387762, 3273130, 3621114, 1434594, 3916010, 1168370, 3535266, 3269098, 1692474, 1958754, 1450939, 4145386, 3355002, 3567858, 3531234, 3912034, 1954610, 1713019, 3563770, 1450995, 3829994, 1975155, 1455034, 4088042, 3273074, 4141410, 1717114, 3649842, 1455090, 1979250, 3268986, 3797346, 3911978, 3617082, 3842363, 4104499, 4055394, 4141354, 3850490, 4112626, 3322354, 1713131, 3535154, 1975211, 3821818, 4083954, 3322298, 3797290, 3531066, 3846626, 3547635, 1717226, 1979306, 3265010, 4055338, 4108706, 1692642, 3547579, 3809771, 1954722, 3264954, 4071851, 3789282, 4051362, 1426362, 1688442, 1426418, 1950578, 3809659, 4071795, 3846458, 4108594, 1688554, 1950634, 3789114, 4051250, 3551730, 3551674, 3813866, 3523058, 4075946, 3523002, 3785194, 4047274, 3813754, 4075890, 3785082, 4047218]
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private lemma ok19 : checkList chunk19 963823 1044316 = true := rfl
set_option maxRecDepth 4096 in
private lemma len19 : chunk19.length = 252 := rfl
private lemma dets19 : HasDetsIn 963823 1044316 252 := len19 ▸ checkList_sound chunk19 963823 1044316 ok19

/-!
## Part 4: Assembly of the disproof
-/

private lemma all_dets : HasDetsIn 0 1044316 5040 := by
  have h := dets0
  have h := hasDetsIn_merge h dets1
  have h := hasDetsIn_merge h dets2
  have h := hasDetsIn_merge h dets3
  have h := hasDetsIn_merge h dets4
  have h := hasDetsIn_merge h dets5
  have h := hasDetsIn_merge h dets6
  have h := hasDetsIn_merge h dets7
  have h := hasDetsIn_merge h dets8
  have h := hasDetsIn_merge h dets9
  have h := hasDetsIn_merge h dets10
  have h := hasDetsIn_merge h dets11
  have h := hasDetsIn_merge h dets12
  have h := hasDetsIn_merge h dets13
  have h := hasDetsIn_merge h dets14
  have h := hasDetsIn_merge h dets15
  have h := hasDetsIn_merge h dets16
  have h := hasDetsIn_merge h dets17
  have h := hasDetsIn_merge h dets18
  have h := hasDetsIn_merge h dets19
  exact h

private lemma a316601_posDetSet_card : (posDetSet a316601).card = 5040 := by
  obtain ⟨_, S, hsub, hcard, _⟩ := all_dets
  have hge : 5040 ≤ (posDetSet a316601).card := hcard ▸ Finset.card_le_card hsub
  exact le_antisymm (card_posDetSet_le a316601) hge

private lemma a316601_detSet_card : (detSet a316601).card = 10080 := by
  have h2 := two_mul_card_posDetSet_le a316601
  rw [a316601_posDetSet_card] at h2
  exact le_antisymm (card_detSet_le a316601) (by omega)

private lemma sup_lt : ¬ (Finset.univ.sup a301372 ≤ Finset.univ.sup a316601) := by
  decide

theorem main_disproof :
    ¬ (∀ a : Fin 9 → ℕ, (detSet a).card = 10080 → (posDetSet a).card = 5040 →
      Finset.univ.sup a301372 ≤ Finset.univ.sup a) := by
  intro h
  exact sup_lt (h a316601 a316601_detSet_card a316601_posDetSet_card)

end OMA.P_oeis_a301757

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301757.main) :=
  OMA.P_oeis_a301757.main_disproof
